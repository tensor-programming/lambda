//! Internal IR type-checker and self-validator.
//!
//! Runs automatically at the end of [`crate::lift_wasm`] so malformed IR—such as
//! unbound variables, mismatched types, missing `can_trap`/`uses_effects`/`uses_fuel`
//! flags, or invalid struct/variant/continuation references—is caught before any backend
//! emits code.

use std::collections::HashMap;

use crate::error::TranspileError;
use crate::ir::{Expr, IntWidth, Module, StructDef, Ty, UnOp, VariantDef};

/// Validates structural invariants, static types, effect flags, trap flags, and fuel flags of `module`.
///
/// # Errors
/// Returns [`TranspileError::InvalidIr`] if any invariant is violated.
pub fn validate_module(module: &Module) -> Result<(), TranspileError> {
    let mut structs: HashMap<&str, &StructDef> = HashMap::with_capacity(module.structs.len());
    for st in &module.structs {
        if structs.insert(st.name.as_str(), st).is_some() {
            return Err(TranspileError::InvalidIr(format!(
                "duplicate struct definition '{}'",
                st.name
            )));
        }
    }

    let mut variants: HashMap<&str, &VariantDef> = HashMap::with_capacity(module.variants.len());
    for v in &module.variants {
        if structs.contains_key(v.name.as_str()) {
            return Err(TranspileError::InvalidIr(format!(
                "type name '{}' collides between struct and variant",
                v.name
            )));
        }
        if variants.insert(v.name.as_str(), v).is_some() {
            return Err(TranspileError::InvalidIr(format!(
                "duplicate variant definition '{}'",
                v.name
            )));
        }
    }

    for st in &module.structs {
        for field in &st.fields {
            check_ty_exists(&field.ty, &structs, &variants)?;
        }
    }
    for v in &module.variants {
        for case in &v.cases {
            if let Some(pty) = &case.payload {
                check_ty_exists(pty, &structs, &variants)?;
            }
        }
    }

    let mut effects: EffectsMap<'_> = HashMap::with_capacity(module.effects.len());
    for eff in &module.effects {
        if effects
            .insert(eff.name.as_str(), (&eff.params, &eff.result))
            .is_some()
        {
            return Err(TranspileError::InvalidIr(format!(
                "duplicate effect declaration '{}'",
                eff.name
            )));
        }
        for (_, pty) in &eff.params {
            check_ty_exists(pty, &structs, &variants)?;
        }
        check_ty_exists(&eff.result, &structs, &variants)?;
    }

    let mut funcs: HashMap<&str, FuncSigRef<'_>> = HashMap::with_capacity(module.functions.len());
    for func in &module.functions {
        if funcs
            .insert(
                func.name.as_str(),
                FuncSigRef {
                    params: &func.params,
                    result: &func.result,
                    uses_effects: func.uses_effects,
                    can_trap: func.can_trap,
                    uses_fuel: func.uses_fuel,
                },
            )
            .is_some()
        {
            return Err(TranspileError::InvalidIr(format!(
                "duplicate function definition '{}'",
                func.name
            )));
        }
        for (_, pty) in &func.params {
            check_ty_exists(pty, &structs, &variants)?;
        }
        check_ty_exists(&func.result, &structs, &variants)?;
    }

    for (export_name, internal_name) in &module.exports {
        if !funcs.contains_key(internal_name.as_str()) {
            return Err(TranspileError::InvalidIr(format!(
                "export '{export_name}' references unknown function '{internal_name}'"
            )));
        }
    }

    for func in &module.functions {
        let mut vars: HashMap<&str, Ty> = HashMap::with_capacity(func.params.len());
        for (pname, pty) in &func.params {
            if vars.insert(pname.as_str(), pty.clone()).is_some() {
                return Err(TranspileError::InvalidIr(format!(
                    "function '{}' has duplicate parameter '{pname}'",
                    func.name
                )));
            }
        }

        if func.uses_fuel && !func.can_trap {
            return Err(TranspileError::InvalidIr(format!(
                "function '{}' has uses_fuel = true without can_trap = true",
                func.name
            )));
        }

        let mut env = CheckEnv {
            func_name: &func.name,
            uses_effects: func.uses_effects,
            can_trap: func.can_trap,
            uses_fuel: func.uses_fuel,
            structs: &structs,
            variants: &variants,
            effects: &effects,
            funcs: &funcs,
            vars,
            conts: HashMap::new(),
            loops: HashMap::new(),
        };

        let body_ty = if func.can_trap {
            env.check_monadic(&func.body)?
        } else {
            env.check_pure(&func.body)?
        };
        if body_ty != func.result {
            return Err(TranspileError::InvalidIr(format!(
                "function '{}' body has type {body_ty:?}, expected {:?}",
                func.name, func.result
            )));
        }
    }

    Ok(())
}

fn check_ty_exists(
    ty: &Ty,
    structs: &HashMap<&str, &StructDef>,
    variants: &HashMap<&str, &VariantDef>,
) -> Result<(), TranspileError> {
    match ty {
        Ty::Struct(name) => {
            if !structs.contains_key(name.as_str()) {
                return Err(TranspileError::InvalidIr(format!(
                    "unknown struct type '{name}'"
                )));
            }
        }
        Ty::Variant(name) => {
            if !variants.contains_key(name.as_str()) {
                return Err(TranspileError::InvalidIr(format!(
                    "unknown variant type '{name}'"
                )));
            }
        }
        Ty::Array(inner) | Ty::Option(inner) => check_ty_exists(inner, structs, variants)?,
        Ty::Result { ok, err } => {
            check_ty_exists(ok, structs, variants)?;
            check_ty_exists(err, structs, variants)?;
        }
        Ty::I32 | Ty::I64 | Ty::Bool | Ty::Unit | Ty::String => {}
    }
    Ok(())
}

struct FuncSigRef<'a> {
    params: &'a [(String, Ty)],
    result: &'a Ty,
    uses_effects: bool,
    can_trap: bool,
    uses_fuel: bool,
}

type EffectsMap<'a> = HashMap<&'a str, (&'a [(String, Ty)], &'a Ty)>;

struct CheckEnv<'a> {
    func_name: &'a str,
    uses_effects: bool,
    can_trap: bool,
    uses_fuel: bool,
    structs: &'a HashMap<&'a str, &'a StructDef>,
    variants: &'a HashMap<&'a str, &'a VariantDef>,
    effects: &'a EffectsMap<'a>,
    funcs: &'a HashMap<&'a str, FuncSigRef<'a>>,
    vars: HashMap<&'a str, Ty>,
    conts: EffectsMap<'a>,
    loops: EffectsMap<'a>,
}

impl<'a> CheckEnv<'a> {
    fn err(&self, msg: impl std::fmt::Display) -> TranspileError {
        TranspileError::InvalidIr(format!("in function '{}': {msg}", self.func_name))
    }

    fn check_pure(&mut self, expr: &'a Expr) -> Result<Ty, TranspileError> {
        match expr {
            Expr::IntLit { width, .. } => Ok(match width {
                IntWidth::I32 => Ty::I32,
                IntWidth::I64 => Ty::I64,
            }),
            Expr::Unit => Ok(Ty::Unit),
            Expr::None { elem_ty } => {
                check_ty_exists(elem_ty, self.structs, self.variants)?;
                Ok(Ty::Option(Box::new(elem_ty.clone())))
            }
            Expr::Some(inner) => {
                let ity = self.check_pure(inner)?;
                Ok(Ty::Option(Box::new(ity)))
            }
            Expr::IsNull(target) => {
                let tty = self.check_pure(target)?;
                if !matches!(tty, Ty::Option(_)) {
                    return Err(self.err(format!("is_null expects Option, got {tty:?}")));
                }
                Ok(Ty::I32)
            }
            Expr::Var(name) => self
                .vars
                .get(name.as_str())
                .cloned()
                .ok_or_else(|| self.err(format!("unbound variable '{name}'"))),
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                check_ty_exists(ty, self.structs, self.variants)?;
                let vty = self.check_pure(value)?;
                if vty != *ty {
                    return Err(self.err(format!(
                        "let binding '{name}' has value type {vty:?}, declared {ty:?}"
                    )));
                }
                let prev = self.vars.insert(name.as_str(), ty.clone());
                let bty = self.check_pure(body)?;
                restore_map(&mut self.vars, name.as_str(), prev);
                Ok(bty)
            }
            Expr::BinOp {
                op,
                width,
                lhs,
                rhs,
            } => {
                if op.can_trap() {
                    return Err(self.err(format!(
                        "trapping operator {op:?} appears in pure position"
                    )));
                }
                self.check_binop_args(*op, *width, lhs, rhs)
            }
            Expr::UnOp { op, operand } => self.check_unop(*op, operand),
            Expr::ArrayNew { elem_ty, init, len } => {
                check_ty_exists(elem_ty, self.structs, self.variants)?;
                let ity = self.check_pure(init)?;
                let lty = self.check_pure(len)?;
                if ity != *elem_ty || lty != Ty::I32 {
                    return Err(self.err(format!(
                        "array.new received ({ity:?}, {lty:?}), expected ({elem_ty:?}, I32)"
                    )));
                }
                Ok(Ty::Array(Box::new(elem_ty.clone())))
            }
            Expr::ArrayNewFixed { elem_ty, elements } => {
                check_ty_exists(elem_ty, self.structs, self.variants)?;
                for (i, el) in elements.iter().enumerate() {
                    let ety = self.check_pure(el)?;
                    if ety != *elem_ty {
                        return Err(self.err(format!(
                            "array.new_fixed element {i} has type {ety:?}, expected {elem_ty:?}"
                        )));
                    }
                }
                Ok(Ty::Array(Box::new(elem_ty.clone())))
            }
            Expr::ArrayLen { array } => {
                let aty = self.check_pure(array)?;
                if !matches!(aty, Ty::Array(_)) {
                    return Err(self.err(format!("array.len expects Array, got {aty:?}")));
                }
                Ok(Ty::I32)
            }
            Expr::VariantNew {
                variant_name,
                case_name,
                payload,
            } => {
                let vdef = self
                    .variants
                    .get(variant_name.as_str())
                    .ok_or_else(|| self.err(format!("unknown variant '{variant_name}'")))?;
                let case = vdef
                    .cases
                    .iter()
                    .find(|c| c.name == *case_name)
                    .ok_or_else(|| {
                        self.err(format!(
                            "unknown case '{case_name}' on variant '{variant_name}'"
                        ))
                    })?;
                match (&case.payload, payload) {
                    (Some(expected), Some(p)) => {
                        let pty = self.check_pure(p)?;
                        if pty != *expected {
                            return Err(self.err(format!(
                                "variant {variant_name}.{case_name} payload has type {pty:?}, expected {expected:?}"
                            )));
                        }
                    }
                    (None, None) => {}
                    _ => {
                        return Err(self.err(format!(
                            "variant {variant_name}.{case_name} payload arity mismatch"
                        )));
                    }
                }
                Ok(Ty::Variant(variant_name.clone()))
            }
            Expr::VariantTest {
                variant_name,
                case_name,
                target,
            } => {
                self.check_variant_case_exists(variant_name, case_name)?;
                let tty = self.check_pure(target)?;
                if !matches!(&tty, Ty::Variant(v) if v == variant_name) {
                    return Err(self.err(format!(
                        "variant test expects Variant({variant_name}), got {tty:?}"
                    )));
                }
                Ok(Ty::I32)
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let cty = self.check_pure(cond)?;
                if cty != Ty::I32 {
                    return Err(self.err(format!("if condition has type {cty:?}, expected I32")));
                }
                let tty = self.check_pure(then_branch)?;
                let ety = self.check_pure(else_branch)?;
                if tty != *result_ty || ety != *result_ty {
                    return Err(self.err(format!(
                        "if branches have types ({tty:?}, {ety:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::MatchOption {
                scrutinee,
                none_branch,
                some_var,
                some_ty,
                some_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let sty = self.check_pure(scrutinee)?;
                if !matches!(&sty, Ty::Option(inner) if inner.as_ref() == some_ty) {
                    return Err(self.err(format!(
                        "match_option scrutinee has type {sty:?}, expected Option({some_ty:?})"
                    )));
                }
                let nty = self.check_pure(none_branch)?;
                let prev = self.vars.insert(some_var.as_str(), some_ty.clone());
                let bty = self.check_pure(some_branch)?;
                restore_map(&mut self.vars, some_var.as_str(), prev);
                if nty != *result_ty || bty != *result_ty {
                    return Err(self.err(format!(
                        "match_option branches have types ({nty:?}, {bty:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::MatchVariantCase {
                variant_name,
                case_name,
                scrutinee,
                bind_var,
                bind_ty,
                matched_branch,
                fallback_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                self.check_variant_case_payload(variant_name, case_name, bind_ty)?;
                let sty = self.check_pure(scrutinee)?;
                if !matches!(&sty, Ty::Variant(v) if v == variant_name) {
                    return Err(self.err(format!(
                        "match_variant scrutinee has type {sty:?}, expected Variant({variant_name})"
                    )));
                }
                let prev = self.vars.insert(bind_var.as_str(), bind_ty.clone());
                let mty = self.check_pure(matched_branch)?;
                restore_map(&mut self.vars, bind_var.as_str(), prev);
                let fty = self.check_pure(fallback_branch)?;
                if mty != *result_ty || fty != *result_ty {
                    return Err(self.err(format!(
                        "match_variant branches have types ({mty:?}, {fty:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::Switch {
                scrutinee,
                cases,
                default,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let sty = self.check_pure(scrutinee)?;
                if sty != Ty::I32 {
                    return Err(self.err(format!(
                        "switch scrutinee has type {sty:?}, expected I32"
                    )));
                }
                for (i, case) in cases.iter().enumerate() {
                    let cty = self.check_pure(case)?;
                    if cty != *result_ty {
                        return Err(self.err(format!(
                            "switch case {i} has type {cty:?}, expected {result_ty:?}"
                        )));
                    }
                }
                let dty = self.check_pure(default)?;
                if dty != *result_ty {
                    return Err(self.err(format!(
                        "switch default has type {dty:?}, expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::LetFun {
                name,
                params,
                ret_ty,
                fun_body,
                body,
            } => {
                check_ty_exists(ret_ty, self.structs, self.variants)?;
                let mut prev_vars = Vec::with_capacity(params.len());
                for (pname, pty) in params {
                    check_ty_exists(pty, self.structs, self.variants)?;
                    prev_vars.push((pname.as_str(), self.vars.insert(pname.as_str(), pty.clone())));
                }
                let fty = self.check_pure(fun_body)?;
                for (pname, prev) in prev_vars.into_iter().rev() {
                    restore_map(&mut self.vars, pname, prev);
                }
                if fty != *ret_ty {
                    return Err(self.err(format!(
                        "continuation '{name}' body has type {fty:?}, expected {ret_ty:?}"
                    )));
                }
                let prev_cont = self.conts.insert(name.as_str(), (params.as_slice(), ret_ty));
                let bty = self.check_pure(body)?;
                restore_map(&mut self.conts, name.as_str(), prev_cont);
                Ok(bty)
            }
            Expr::CallCont { cont, args } => self.check_call_cont(cont, args),
            Expr::StructNew {
                struct_name,
                fields,
            } => self.check_struct_new(struct_name, fields),
            Expr::StructGet {
                struct_name,
                field_name,
                target,
            } => self.check_struct_get(struct_name, field_name, target),
            Expr::Call { func, args } => {
                let sig = self
                    .funcs
                    .get(func.as_str())
                    .ok_or_else(|| self.err(format!("call to unknown function '{func}'")))?;
                if sig.uses_effects && !self.uses_effects {
                    return Err(self.err(format!(
                        "non-effectful function calls effectful function '{func}'"
                    )));
                }
                if sig.uses_fuel && !self.uses_fuel {
                    return Err(self.err(format!(
                        "non-fuel function calls fueled function '{func}'"
                    )));
                }
                if sig.can_trap {
                    return Err(self.err(format!(
                        "call to trapping function '{func}' appears in pure position"
                    )));
                }
                self.check_args(func, sig.params, args)?;
                Ok(sig.result.clone())
            }
            Expr::EffectCall { effect, args } => {
                if !self.uses_effects {
                    return Err(self.err(format!(
                        "non-effectful function invokes effect '{effect}'"
                    )));
                }
                let (params, result) = self
                    .effects
                    .get(effect.as_str())
                    .ok_or_else(|| self.err(format!("unknown effect '{effect}'")))?;
                self.check_args(effect, params, args)?;
                Ok((*result).clone())
            }
            Expr::Trap { .. } => Err(self.err("trap appears in non-trapping position")),
            Expr::Ok(_) => Err(self.err("ok wrapper appears in non-trapping position")),
            Expr::TryLet { .. } => Err(self.err("try-let appears in non-trapping position")),
            Expr::ArrayGet { .. }
            | Expr::UnwrapNonNull { .. }
            | Expr::VariantCast { .. } => {
                Err(self.err("trapping gc op appears in non-trapping position"))
            }
            Expr::LetFix { .. } | Expr::CallLoop { .. } => {
                Err(self.err("loop construct appears in non-trapping position"))
            }
        }
    }

    fn check_monadic(&mut self, expr: &'a Expr) -> Result<Ty, TranspileError> {
        debug_assert!(self.can_trap);
        match expr {
            Expr::Trap { ty, .. } => {
                check_ty_exists(ty, self.structs, self.variants)?;
                Ok(ty.clone())
            }
            Expr::Ok(inner) => self.check_pure(inner),
            Expr::ArrayGet {
                elem_ty,
                array,
                index,
            } => {
                check_ty_exists(elem_ty, self.structs, self.variants)?;
                let aty = self.check_pure(array)?;
                let ity = self.check_pure(index)?;
                if !matches!(&aty, Ty::Array(inner) if inner.as_ref() == elem_ty) || ity != Ty::I32
                {
                    return Err(self.err(format!(
                        "array.get received ({aty:?}, {ity:?}), expected (Array({elem_ty:?}), I32)"
                    )));
                }
                Ok(elem_ty.clone())
            }
            Expr::UnwrapNonNull { elem_ty, target } => {
                check_ty_exists(elem_ty, self.structs, self.variants)?;
                let tty = self.check_pure(target)?;
                if !matches!(&tty, Ty::Option(inner) if inner.as_ref() == elem_ty) {
                    return Err(self.err(format!(
                        "ref.as_non_null received {tty:?}, expected Option({elem_ty:?})"
                    )));
                }
                Ok(elem_ty.clone())
            }
            Expr::VariantCast {
                variant_name,
                case_name,
                target,
                result_ty,
            } => {
                self.check_variant_case_payload(variant_name, case_name, result_ty)?;
                let tty = self.check_pure(target)?;
                if !matches!(&tty, Ty::Variant(v) if v == variant_name) {
                    return Err(self.err(format!(
                        "variant cast received {tty:?}, expected Variant({variant_name})"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::TryLet {
                name,
                ty,
                value,
                body,
            } => {
                check_ty_exists(ty, self.structs, self.variants)?;
                let vty = self.check_monadic(value)?;
                if vty != *ty {
                    return Err(self.err(format!(
                        "try-let binding '{name}' has value type WasmRes {vty:?}, declared WasmRes {ty:?}"
                    )));
                }
                let prev = self.vars.insert(name.as_str(), ty.clone());
                let bty = self.check_monadic(body)?;
                restore_map(&mut self.vars, name.as_str(), prev);
                Ok(bty)
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                check_ty_exists(ty, self.structs, self.variants)?;
                let vty = self.check_pure(value)?;
                if vty != *ty {
                    return Err(self.err(format!(
                        "let binding '{name}' has value type {vty:?}, declared {ty:?}"
                    )));
                }
                let prev = self.vars.insert(name.as_str(), ty.clone());
                let bty = self.check_monadic(body)?;
                restore_map(&mut self.vars, name.as_str(), prev);
                Ok(bty)
            }
            Expr::BinOp {
                op,
                width,
                lhs,
                rhs,
            } => {
                if !op.can_trap() {
                    return Err(self.err(format!(
                        "non-trapping operator {op:?} appears in monadic position without Ok"
                    )));
                }
                self.check_binop_args(*op, *width, lhs, rhs)
            }
            Expr::Call { func, args } => {
                let sig = self
                    .funcs
                    .get(func.as_str())
                    .ok_or_else(|| self.err(format!("call to unknown function '{func}'")))?;
                if sig.uses_effects && !self.uses_effects {
                    return Err(self.err(format!(
                        "non-effectful function calls effectful function '{func}'"
                    )));
                }
                if sig.uses_fuel && !self.uses_fuel {
                    return Err(self.err(format!(
                        "non-fuel function calls fueled function '{func}'"
                    )));
                }
                if !sig.can_trap {
                    return Err(self.err(format!(
                        "call to non-trapping function '{func}' appears in monadic position without Ok"
                    )));
                }
                self.check_args(func, sig.params, args)?;
                Ok(sig.result.clone())
            }
            Expr::CallCont { cont, args } => self.check_call_cont(cont, args),
            Expr::CallLoop { loop_name, args } => self.check_call_loop(loop_name, args),
            Expr::If {
                cond,
                then_branch,
                else_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let cty = self.check_pure(cond)?;
                if cty != Ty::I32 {
                    return Err(self.err(format!("if condition has type {cty:?}, expected I32")));
                }
                let tty = self.check_monadic(then_branch)?;
                let ety = self.check_monadic(else_branch)?;
                if tty != *result_ty || ety != *result_ty {
                    return Err(self.err(format!(
                        "monadic if branches have types ({tty:?}, {ety:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::MatchOption {
                scrutinee,
                none_branch,
                some_var,
                some_ty,
                some_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let sty = self.check_pure(scrutinee)?;
                if !matches!(&sty, Ty::Option(inner) if inner.as_ref() == some_ty) {
                    return Err(self.err(format!(
                        "monadic match_option scrutinee has type {sty:?}, expected Option({some_ty:?})"
                    )));
                }
                let nty = self.check_monadic(none_branch)?;
                let prev = self.vars.insert(some_var.as_str(), some_ty.clone());
                let bty = self.check_monadic(some_branch)?;
                restore_map(&mut self.vars, some_var.as_str(), prev);
                if nty != *result_ty || bty != *result_ty {
                    return Err(self.err(format!(
                        "monadic match_option branches have types ({nty:?}, {bty:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::MatchVariantCase {
                variant_name,
                case_name,
                scrutinee,
                bind_var,
                bind_ty,
                matched_branch,
                fallback_branch,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                self.check_variant_case_payload(variant_name, case_name, bind_ty)?;
                let sty = self.check_pure(scrutinee)?;
                if !matches!(&sty, Ty::Variant(v) if v == variant_name) {
                    return Err(self.err(format!(
                        "monadic match_variant scrutinee has type {sty:?}, expected Variant({variant_name})"
                    )));
                }
                let prev = self.vars.insert(bind_var.as_str(), bind_ty.clone());
                let mty = self.check_monadic(matched_branch)?;
                restore_map(&mut self.vars, bind_var.as_str(), prev);
                let fty = self.check_monadic(fallback_branch)?;
                if mty != *result_ty || fty != *result_ty {
                    return Err(self.err(format!(
                        "monadic match_variant branches have types ({mty:?}, {fty:?}), expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::Switch {
                scrutinee,
                cases,
                default,
                result_ty,
            } => {
                check_ty_exists(result_ty, self.structs, self.variants)?;
                let sty = self.check_pure(scrutinee)?;
                if sty != Ty::I32 {
                    return Err(self.err(format!(
                        "switch scrutinee has type {sty:?}, expected I32"
                    )));
                }
                for (i, case) in cases.iter().enumerate() {
                    let cty = self.check_monadic(case)?;
                    if cty != *result_ty {
                        return Err(self.err(format!(
                            "monadic switch case {i} has type {cty:?}, expected {result_ty:?}"
                        )));
                    }
                }
                let dty = self.check_monadic(default)?;
                if dty != *result_ty {
                    return Err(self.err(format!(
                        "monadic switch default has type {dty:?}, expected {result_ty:?}"
                    )));
                }
                Ok(result_ty.clone())
            }
            Expr::LetFun {
                name,
                params,
                ret_ty,
                fun_body,
                body,
            } => {
                check_ty_exists(ret_ty, self.structs, self.variants)?;
                let mut prev_vars = Vec::with_capacity(params.len());
                for (pname, pty) in params {
                    check_ty_exists(pty, self.structs, self.variants)?;
                    prev_vars.push((pname.as_str(), self.vars.insert(pname.as_str(), pty.clone())));
                }
                let fty = self.check_monadic(fun_body)?;
                for (pname, prev) in prev_vars.into_iter().rev() {
                    restore_map(&mut self.vars, pname, prev);
                }
                if fty != *ret_ty {
                    return Err(self.err(format!(
                        "monadic continuation '{name}' body has type {fty:?}, expected {ret_ty:?}"
                    )));
                }
                let prev_cont = self.conts.insert(name.as_str(), (params.as_slice(), ret_ty));
                let bty = self.check_monadic(body)?;
                restore_map(&mut self.conts, name.as_str(), prev_cont);
                Ok(bty)
            }
            Expr::LetFix {
                name,
                params,
                ret_ty,
                loop_body,
                body,
                ..
            } => {
                if !self.uses_fuel {
                    return Err(self.err(format!(
                        "loop '{name}' appears in function without uses_fuel = true"
                    )));
                }
                check_ty_exists(ret_ty, self.structs, self.variants)?;
                for (_, pty) in params {
                    check_ty_exists(pty, self.structs, self.variants)?;
                }
                let prev_loop = self.loops.insert(name.as_str(), (params.as_slice(), ret_ty));
                let mut prev_vars = Vec::with_capacity(params.len());
                for (pname, pty) in params {
                    prev_vars.push((pname.as_str(), self.vars.insert(pname.as_str(), pty.clone())));
                }
                let fty = self.check_monadic(loop_body)?;
                for (pname, prev) in prev_vars.into_iter().rev() {
                    restore_map(&mut self.vars, pname, prev);
                }
                if fty != *ret_ty {
                    restore_map(&mut self.loops, name.as_str(), prev_loop);
                    return Err(self.err(format!(
                        "loop '{name}' body has type {fty:?}, expected {ret_ty:?}"
                    )));
                }
                let bty = self.check_monadic(body)?;
                restore_map(&mut self.loops, name.as_str(), prev_loop);
                Ok(bty)
            }
            Expr::IntLit { .. }
            | Expr::Var(_)
            | Expr::UnOp { .. }
            | Expr::StructNew { .. }
            | Expr::StructGet { .. }
            | Expr::ArrayNew { .. }
            | Expr::ArrayNewFixed { .. }
            | Expr::ArrayLen { .. }
            | Expr::None { .. }
            | Expr::Some(_)
            | Expr::IsNull(_)
            | Expr::VariantNew { .. }
            | Expr::VariantTest { .. }
            | Expr::EffectCall { .. }
            | Expr::Unit => Err(self.err(format!(
                "pure expression {expr:?} appears in monadic position without Ok"
            ))),
        }
    }

    fn check_variant_case_exists(
        &self,
        variant_name: &str,
        case_name: &str,
    ) -> Result<(), TranspileError> {
        let vdef = self
            .variants
            .get(variant_name)
            .ok_or_else(|| self.err(format!("unknown variant '{variant_name}'")))?;
        if !vdef.cases.iter().any(|c| c.name == case_name) {
            return Err(self.err(format!(
                "unknown case '{case_name}' on variant '{variant_name}'"
            )));
        }
        Ok(())
    }

    fn check_variant_case_payload(
        &self,
        variant_name: &str,
        case_name: &str,
        expected: &Ty,
    ) -> Result<(), TranspileError> {
        let vdef = self
            .variants
            .get(variant_name)
            .ok_or_else(|| self.err(format!("unknown variant '{variant_name}'")))?;
        let case = vdef
            .cases
            .iter()
            .find(|c| c.name == case_name)
            .ok_or_else(|| {
                self.err(format!(
                    "unknown case '{case_name}' on variant '{variant_name}'"
                ))
            })?;
        match &case.payload {
            Some(pty) if pty == expected => Ok(()),
            other => Err(self.err(format!(
                "variant {variant_name}.{case_name} payload is {other:?}, expected Some({expected:?})"
            ))),
        }
    }

    fn check_binop_args(
        &mut self,
        op: crate::ir::BinOp,
        width: IntWidth,
        lhs: &'a Expr,
        rhs: &'a Expr,
    ) -> Result<Ty, TranspileError> {
        let expected = match width {
            IntWidth::I32 => Ty::I32,
            IntWidth::I64 => Ty::I64,
        };
        let lty = self.check_pure(lhs)?;
        let rty = self.check_pure(rhs)?;
        if lty != expected || rty != expected {
            return Err(self.err(format!(
                "operator {op:?} at {width:?} received ({lty:?}, {rty:?}), expected ({expected:?}, {expected:?})"
            )));
        }
        Ok(op.result_ty(width))
    }

    fn check_unop(&mut self, op: UnOp, operand: &'a Expr) -> Result<Ty, TranspileError> {
        let expected = match op {
            UnOp::Eqz(w)
            | UnOp::Clz(w)
            | UnOp::Ctz(w)
            | UnOp::Popcnt(w)
            | UnOp::Extend8S(w)
            | UnOp::Extend16S(w) => match w {
                IntWidth::I32 => Ty::I32,
                IntWidth::I64 => Ty::I64,
            },
            UnOp::WrapI64 | UnOp::Extend32S => Ty::I64,
            UnOp::ExtendI32S | UnOp::ExtendI32U => Ty::I32,
        };
        let oty = self.check_pure(operand)?;
        if oty != expected {
            return Err(self.err(format!(
                "unary operator {op:?} received {oty:?}, expected {expected:?}"
            )));
        }
        Ok(op.result_ty())
    }

    fn check_struct_new(
        &mut self,
        struct_name: &str,
        fields: &'a [Expr],
    ) -> Result<Ty, TranspileError> {
        let sdef = self
            .structs
            .get(struct_name)
            .ok_or_else(|| self.err(format!("unknown struct '{struct_name}'")))?;
        if fields.len() != sdef.fields.len() {
            return Err(self.err(format!(
                "struct '{struct_name}' expects {} fields, got {}",
                sdef.fields.len(),
                fields.len()
            )));
        }
        for (expr, fdef) in fields.iter().zip(&sdef.fields) {
            let fty = self.check_pure(expr)?;
            if fty != fdef.ty {
                return Err(self.err(format!(
                    "struct '{struct_name}' field '{}' has type {fty:?}, expected {:?}",
                    fdef.name, fdef.ty
                )));
            }
        }
        Ok(Ty::Struct(struct_name.to_string()))
    }

    fn check_struct_get(
        &mut self,
        struct_name: &str,
        field_name: &str,
        target: &'a Expr,
    ) -> Result<Ty, TranspileError> {
        let sdef = self
            .structs
            .get(struct_name)
            .ok_or_else(|| self.err(format!("unknown struct '{struct_name}'")))?;
        let t_ty = self.check_pure(target)?;
        if !matches!(&t_ty, Ty::Struct(s) if s == struct_name) {
            return Err(self.err(format!(
                "struct.get {struct_name}.{field_name} target has type {t_ty:?}"
            )));
        }
        let fdef = sdef
            .fields
            .iter()
            .find(|f| f.name == field_name)
            .ok_or_else(|| {
                self.err(format!(
                    "unknown field '{field_name}' on struct '{struct_name}'"
                ))
            })?;
        Ok(fdef.ty.clone())
    }

    fn check_args(
        &mut self,
        callee: &str,
        params: &[(String, Ty)],
        args: &'a [Expr],
    ) -> Result<(), TranspileError> {
        if params.len() != args.len() {
            return Err(self.err(format!(
                "call to '{callee}' expects {} args, got {}",
                params.len(),
                args.len()
            )));
        }
        for ((pname, pty), arg) in params.iter().zip(args) {
            let aty = self.check_pure(arg)?;
            if aty != *pty {
                return Err(self.err(format!(
                    "call to '{callee}' param '{pname}' has type {aty:?}, expected {pty:?}"
                )));
            }
        }
        Ok(())
    }

    fn check_call_cont(&mut self, cont: &str, args: &'a [Expr]) -> Result<Ty, TranspileError> {
        let &(params, ret_ty) = self
            .conts
            .get(cont)
            .ok_or_else(|| self.err(format!("jump to unknown continuation '{cont}'")))?;
        if params.len() != args.len() {
            return Err(self.err(format!(
                "continuation '{cont}' expects {} args, got {}",
                params.len(),
                args.len()
            )));
        }
        for (i, ((_, pty), arg)) in params.iter().zip(args).enumerate() {
            let aty = self.check_pure(arg)?;
            if aty != *pty {
                return Err(self.err(format!(
                    "continuation '{cont}' arg {i} has type {aty:?}, expected {pty:?}"
                )));
            }
        }
        Ok(ret_ty.clone())
    }

    fn check_call_loop(&mut self, loop_name: &str, args: &'a [Expr]) -> Result<Ty, TranspileError> {
        let &(params, ret_ty) = self
            .loops
            .get(loop_name)
            .ok_or_else(|| self.err(format!("jump to unknown loop '{loop_name}'")))?;
        if params.len() != args.len() {
            return Err(self.err(format!(
                "loop '{loop_name}' expects {} args, got {}",
                params.len(),
                args.len()
            )));
        }
        for (i, ((_, pty), arg)) in params.iter().zip(args).enumerate() {
            let aty = self.check_pure(arg)?;
            if aty != *pty {
                return Err(self.err(format!(
                    "loop '{loop_name}' arg {i} has type {aty:?}, expected {pty:?}"
                )));
            }
        }
        Ok(ret_ty.clone())
    }
}

fn restore_map<'a, V>(map: &mut HashMap<&'a str, V>, key: &'a str, prev: Option<V>) {
    if let Some(v) = prev {
        map.insert(key, v);
    } else {
        map.remove(key);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{BinOp, EffectDecl, FieldDef, FuncDef, TrapKind};

    fn simple_module(func: FuncDef) -> Module {
        Module {
            structs: vec![StructDef {
                name: "Point".to_string(),
                fields: vec![FieldDef {
                    name: "x".to_string(),
                    ty: Ty::I32,
                }],
                is_recursive: false,
            }],
            variants: vec![],
            effects: vec![EffectDecl {
                module: "env".to_string(),
                name: "ping".to_string(),
                params: vec![],
                result: Ty::I32,
                contract: None,
            }],
            functions: vec![func],
            exports: vec![],
        }
    }

    #[test]
    fn accepts_valid_pure_module() {
        let m = simple_module(FuncDef {
            name: "id".to_string(),
            params: vec![("x".to_string(), Ty::I32)],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::Var("x".to_string()),
        });
        assert!(validate_module(&m).is_ok());
    }

    #[test]
    fn rejects_unbound_variable() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::Var("missing".to_string()),
        });
        let err = validate_module(&m).expect_err("must reject unbound var");
        assert!(err.to_string().contains("unbound variable"));
    }

    #[test]
    fn rejects_binop_width_mismatch() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![("x".to_string(), Ty::I64)],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::BinOp {
                op: BinOp::Add,
                width: IntWidth::I32,
                lhs: Box::new(Expr::Var("x".to_string())),
                rhs: Box::new(Expr::IntLit {
                    width: IntWidth::I32,
                    value: 1,
                }),
            },
        });
        let err = validate_module(&m).expect_err("must reject width mismatch");
        assert!(err.to_string().contains("received"));
    }

    #[test]
    fn rejects_missing_can_trap_flag() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::Trap {
                kind: TrapKind::Unreachable,
                ty: Ty::I32,
            },
        });
        let err = validate_module(&m).expect_err("must reject trap without flag");
        assert!(err.to_string().contains("trap appears in non-trapping"));
    }

    #[test]
    fn rejects_missing_uses_effects_flag() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::EffectCall {
                effect: "ping".to_string(),
                args: vec![],
            },
        });
        let err = validate_module(&m).expect_err("must reject effect without flag");
        assert!(err.to_string().contains("non-effectful function"));
    }

    #[test]
    fn rejects_unknown_struct_field() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![("p".to_string(), Ty::Struct("Point".to_string()))],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::StructGet {
                struct_name: "Point".to_string(),
                field_name: "y".to_string(),
                target: Box::new(Expr::Var("p".to_string())),
            },
        });
        let err = validate_module(&m).expect_err("must reject unknown field");
        assert!(err.to_string().contains("unknown field"));
    }

    #[test]
    fn rejects_mismatched_if_branches() {
        let m = simple_module(FuncDef {
            name: "bad".to_string(),
            params: vec![],
            result: Ty::I32,
            uses_effects: false,
            can_trap: false,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::If {
                cond: Box::new(Expr::IntLit {
                    width: IntWidth::I32,
                    value: 1,
                }),
                then_branch: Box::new(Expr::IntLit {
                    width: IntWidth::I32,
                    value: 1,
                }),
                else_branch: Box::new(Expr::IntLit {
                    width: IntWidth::I64,
                    value: 2,
                }),
                result_ty: Ty::I32,
            },
        });
        let err = validate_module(&m).expect_err("must reject branch mismatch");
        assert!(err.to_string().contains("if branches"));
    }
}
