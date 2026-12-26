//! Homoiconic, strongly-typed Lisp-like S-expression emitter for the IR.

use std::fmt::{self, Write};

use crate::ir::{BinOp, Expr, IntWidth, Module, TrapKind, Ty, UnOp};

struct SexpTy<'a>(&'a Ty);

impl fmt::Display for SexpTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Ty::I32 => f.write_str("i32"),
            Ty::I64 => f.write_str("i64"),
            Ty::Bool => f.write_str("bool"),
            Ty::Unit => f.write_str("unit"),
            Ty::String => f.write_str("string"),
            Ty::Array(elem) => write!(f, "(array {})", Self(elem)),
            Ty::Option(inner) => write!(f, "(option {})", Self(inner)),
            Ty::Result { ok, err } => write!(f, "(result {} {})", Self(ok), Self(err)),
            Ty::Struct(name) => write!(f, "(ref {name})"),
            Ty::Variant(name) => write!(f, "(variant-ref {name})"),
        }
    }
}

/// Emits `module` as a typed Lisp-like S-expression string.
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), lambda::TranspileError> {
/// let wat = r#"(module (func (export "id") (param i32) (result i32) (local.get 0)))"#;
/// let module = lambda::lift_wat(wat)?;
/// assert!(lambda::emit_sexp(&module).contains("(def id"));
/// # Ok(())
/// # }
/// ```
#[must_use]
pub fn emit_sexp(module: &Module) -> String {
    let mut out = String::with_capacity(256 + module.functions.len() * 256);
    let _ = writeln!(out, "(module");

    for st in &module.structs {
        let tag = if st.is_recursive { "struct-rec" } else { "struct" };
        let _ = write!(out, "  ({tag} {}", st.name);
        for field in &st.fields {
            let _ = write!(out, " ({} {})", field.name, ty_sexp(&field.ty));
        }
        let _ = writeln!(out, ")");
    }

    for var in &module.variants {
        let _ = write!(out, "  (variant {}", var.name);
        for case in &var.cases {
            if let Some(payload) = &case.payload {
                let _ = write!(out, " ({} {})", case.name, ty_sexp(payload));
            } else {
                let _ = write!(out, " ({})", case.name);
            }
        }
        let _ = writeln!(out, ")");
    }

    for eff in &module.effects {
        let _ = write!(out, "  (effect {}/{} (", eff.module, eff.name);
        for (i, (pname, pty)) in eff.params.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            let _ = write!(out, "({pname} {})", ty_sexp(pty));
        }
        if let Some(contract) = &eff.contract {
            let _ = writeln!(out, ") {}", ty_sexp(&eff.result));
            for req in &contract.requires {
                let _ = writeln!(out, "    (requires {req:?})");
            }
            for (binder, ens) in &contract.ensures {
                let _ = writeln!(out, "    (ensures ({binder}) {ens:?})");
            }
            let _ = writeln!(out, "  )");
        } else {
            let _ = writeln!(out, ") {})", ty_sexp(&eff.result));
        }
    }

    for func in &module.functions {
        let tag = match (func.uses_effects, func.can_trap) {
            (false, false) => "def",
            (true, false) => "def-eff",
            (false, true) => "def-trap",
            (true, true) => "def-eff-trap",
        };
        let _ = write!(out, "  ({tag} {} (", func.name);
        for (i, (pname, pty)) in func.params.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            let _ = write!(out, "({pname} {})", ty_sexp(pty));
        }
        if func.can_trap {
            let _ = writeln!(out, ") (res {})", ty_sexp(&func.result));
        } else {
            let _ = writeln!(out, ") {}", ty_sexp(&func.result));
        }
        write_expr(&mut out, &func.body, 4);
        let _ = writeln!(out, ")");
    }

    for (export_name, internal_name) in &module.exports {
        let _ = writeln!(out, "  (export \"{export_name}\" {internal_name})");
    }

    out.push(')');
    out.push('\n');
    out
}

fn ty_sexp(ty: &Ty) -> SexpTy<'_> {
    SexpTy(ty)
}

fn width_prefix(width: IntWidth) -> &'static str {
    match width {
        IntWidth::I32 => "i32",
        IntWidth::I64 => "i64",
    }
}

fn binop_name(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::DivS => "div_s",
        BinOp::DivU => "div_u",
        BinOp::RemS => "rem_s",
        BinOp::RemU => "rem_u",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Xor => "xor",
        BinOp::Shl => "shl",
        BinOp::ShrS => "shr_s",
        BinOp::ShrU => "shr_u",
        BinOp::Rotl => "rotl",
        BinOp::Rotr => "rotr",
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
        BinOp::LtS => "lt_s",
        BinOp::LeS => "le_s",
        BinOp::GtS => "gt_s",
        BinOp::GeS => "ge_s",
        BinOp::LtU => "lt_u",
        BinOp::LeU => "le_u",
        BinOp::GtU => "gt_u",
        BinOp::GeU => "ge_u",
    }
}

fn indent(out: &mut String, spaces: usize) {
    for _ in 0..spaces {
        out.push(' ');
    }
}

fn write_expr(out: &mut String, expr: &Expr, spaces: usize) {
    indent(out, spaces);
    match expr {
        Expr::IntLit { width, value } => {
            let _ = write!(out, "({}.const {value})", width_prefix(*width));
        }
        Expr::Var(name) => out.push_str(name),
        Expr::Let {
            name,
            ty,
            value,
            body,
        } => {
            let _ = writeln!(out, "(let ({name} {})", ty_sexp(ty));
            write_expr(out, value, spaces + 2);
            out.push('\n');
            write_expr(out, body, spaces + 2);
            out.push(')');
        }
        Expr::BinOp {
            op,
            width,
            lhs,
            rhs,
        } => {
            let _ = write!(out, "({}.{} ", width_prefix(*width), binop_name(*op));
            write_expr(out, lhs, 0);
            out.push(' ');
            write_expr(out, rhs, 0);
            out.push(')');
        }
        Expr::UnOp { op, operand } => {
            let name = match op {
                UnOp::Eqz(IntWidth::I32) => "i32.eqz",
                UnOp::Eqz(IntWidth::I64) => "i64.eqz",
                UnOp::Clz(IntWidth::I32) => "i32.clz",
                UnOp::Clz(IntWidth::I64) => "i64.clz",
                UnOp::Ctz(IntWidth::I32) => "i32.ctz",
                UnOp::Ctz(IntWidth::I64) => "i64.ctz",
                UnOp::Popcnt(IntWidth::I32) => "i32.popcnt",
                UnOp::Popcnt(IntWidth::I64) => "i64.popcnt",
                UnOp::WrapI64 => "i32.wrap_i64",
                UnOp::ExtendI32S => "i64.extend_i32_s",
                UnOp::ExtendI32U => "i64.extend_i32_u",
                UnOp::Extend8S(IntWidth::I32) => "i32.extend8_s",
                UnOp::Extend8S(IntWidth::I64) => "i64.extend8_s",
                UnOp::Extend16S(IntWidth::I32) => "i32.extend16_s",
                UnOp::Extend16S(IntWidth::I64) => "i64.extend16_s",
                UnOp::Extend32S => "i64.extend32_s",
            };
            let _ = write!(out, "({name} ");
            write_expr(out, operand, 0);
            out.push(')');
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            result_ty,
        } => {
            let _ = writeln!(out, "(if (result {})", ty_sexp(result_ty));
            write_expr(out, cond, spaces + 2);
            out.push('\n');
            write_expr(out, then_branch, spaces + 2);
            out.push('\n');
            write_expr(out, else_branch, spaces + 2);
            out.push(')');
        }
        Expr::StructNew {
            struct_name,
            fields,
        } => {
            let _ = write!(out, "(struct.new {struct_name}");
            for field in fields {
                out.push(' ');
                write_expr(out, field, 0);
            }
            out.push(')');
        }
        Expr::StructGet {
            struct_name,
            field_name,
            target,
        } => {
            let _ = write!(out, "(struct.get {struct_name}.{field_name} ");
            write_expr(out, target, 0);
            out.push(')');
        }
        Expr::ArrayNew { elem_ty, init, len } => {
            let _ = write!(out, "(array.new {} ", ty_sexp(elem_ty));
            write_expr(out, init, 0);
            out.push(' ');
            write_expr(out, len, 0);
            out.push(')');
        }
        Expr::ArrayNewFixed { elem_ty, elements } => {
            let _ = write!(out, "(array.new_fixed {}", ty_sexp(elem_ty));
            for elem in elements {
                out.push(' ');
                write_expr(out, elem, 0);
            }
            out.push(')');
        }
        Expr::ArrayGet {
            elem_ty,
            array,
            index,
        } => {
            let _ = write!(out, "(array.get {} ", ty_sexp(elem_ty));
            write_expr(out, array, 0);
            out.push(' ');
            write_expr(out, index, 0);
            out.push(')');
        }
        Expr::ArrayLen { array } => {
            out.push_str("(array.len ");
            write_expr(out, array, 0);
            out.push(')');
        }
        Expr::None { elem_ty } => {
            let _ = write!(out, "(none {})", ty_sexp(elem_ty));
        }
        Expr::Some(inner) => {
            out.push_str("(some ");
            write_expr(out, inner, 0);
            out.push(')');
        }
        Expr::IsNull(target) => {
            out.push_str("(is-null ");
            write_expr(out, target, 0);
            out.push(')');
        }
        Expr::UnwrapNonNull { elem_ty, target } => {
            let _ = write!(out, "(unwrap-non-null {} ", ty_sexp(elem_ty));
            write_expr(out, target, 0);
            out.push(')');
        }
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_var,
            some_ty,
            some_branch,
            result_ty,
        } => {
            let _ = write!(out, "(match-option (result {}) ", ty_sexp(result_ty));
            write_expr(out, scrutinee, 0);
            out.push('\n');
            indent(out, spaces + 2);
            out.push_str("(none ");
            write_expr(out, none_branch, 0);
            out.push_str(")\n");
            indent(out, spaces + 2);
            let _ = write!(out, "(some ({some_var} {}) ", ty_sexp(some_ty));
            write_expr(out, some_branch, 0);
            out.push_str("))");
        }
        Expr::VariantNew {
            variant_name,
            case_name,
            payload,
        } => {
            let _ = write!(out, "(variant.new {variant_name}.{case_name}");
            if let Some(p) = payload {
                out.push(' ');
                write_expr(out, p, 0);
            }
            out.push(')');
        }
        Expr::VariantTest {
            variant_name,
            case_name,
            target,
        } => {
            let _ = write!(out, "(variant.test {variant_name}.{case_name} ");
            write_expr(out, target, 0);
            out.push(')');
        }
        Expr::VariantCast {
            variant_name,
            case_name,
            target,
            result_ty,
        } => {
            let _ = write!(
                out,
                "(variant.cast {variant_name}.{case_name} {} ",
                ty_sexp(result_ty)
            );
            write_expr(out, target, 0);
            out.push(')');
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
            let _ = write!(
                out,
                "(match-variant (result {}) {variant_name}.{case_name} ",
                ty_sexp(result_ty)
            );
            write_expr(out, scrutinee, 0);
            out.push('\n');
            indent(out, spaces + 2);
            let _ = write!(out, "({case_name} ({bind_var} {}) ", ty_sexp(bind_ty));
            write_expr(out, matched_branch, 0);
            out.push_str(")\n");
            indent(out, spaces + 2);
            out.push_str("(default ");
            write_expr(out, fallback_branch, 0);
            out.push_str("))");
        }
        Expr::Call { func, args } => {
            let _ = write!(out, "(call {func}");
            for arg in args {
                out.push(' ');
                write_expr(out, arg, 0);
            }
            out.push(')');
        }
        Expr::EffectCall { effect, args } => {
            let _ = write!(out, "(effect-call {effect}");
            for arg in args {
                out.push(' ');
                write_expr(out, arg, 0);
            }
            out.push(')');
        }
        Expr::Trap { kind, .. } => match kind {
            TrapKind::Unreachable => out.push_str("(trap unreachable)"),
            TrapKind::OutOfFuel => out.push_str("(trap out_of_fuel)"),
            TrapKind::OutOfBounds => out.push_str("(trap out_of_bounds)"),
            TrapKind::NullRef => out.push_str("(trap null_ref)"),
            TrapKind::CastFailure => out.push_str("(trap cast_failure)"),
        },
        Expr::Ok(inner) => {
            out.push_str("(ok ");
            write_expr(out, inner, 0);
            out.push(')');
        }
        Expr::TryLet {
            name,
            ty,
            value,
            body,
        } => {
            let _ = writeln!(out, "(try-let ({name} {})", ty_sexp(ty));
            write_expr(out, value, spaces + 2);
            out.push('\n');
            write_expr(out, body, spaces + 2);
            out.push(')');
        }
        Expr::LetFun {
            name,
            params,
            ret_ty,
            fun_body,
            body,
        } => {
            let _ = write!(out, "(let-cont ({name} (");
            for (i, (pname, pty)) in params.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "({pname} {})", ty_sexp(pty));
            }
            let _ = writeln!(out, ") {})", ty_sexp(ret_ty));
            write_expr(out, fun_body, spaces + 2);
            out.push('\n');
            write_expr(out, body, spaces + 2);
            out.push(')');
        }
        Expr::CallCont { cont, args } => {
            let _ = write!(out, "(jump {cont}");
            for arg in args {
                out.push(' ');
                write_expr(out, arg, 0);
            }
            out.push(')');
        }
        Expr::LetFix {
            name,
            fuel_param,
            params,
            ret_ty,
            loop_body,
            body,
        } => {
            let _ = write!(out, "(let-fix ({name} {fuel_param} (");
            for (i, (pname, pty)) in params.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "({pname} {})", ty_sexp(pty));
            }
            let _ = writeln!(out, ") (res {}))", ty_sexp(ret_ty));
            write_expr(out, loop_body, spaces + 2);
            out.push('\n');
            write_expr(out, body, spaces + 2);
            out.push(')');
        }
        Expr::CallLoop { loop_name, args } => {
            let _ = write!(out, "(jump-loop {loop_name}");
            for arg in args {
                out.push(' ');
                write_expr(out, arg, 0);
            }
            out.push(')');
        }
        Expr::Switch {
            scrutinee,
            cases,
            default,
            result_ty,
        } => {
            let _ = write!(out, "(switch (result {}) ", ty_sexp(result_ty));
            write_expr(out, scrutinee, 0);
            for (idx, case) in cases.iter().enumerate() {
                out.push('\n');
                indent(out, spaces + 2);
                let _ = write!(out, "({idx} ");
                write_expr(out, case, 0);
                out.push(')');
            }
            out.push('\n');
            indent(out, spaces + 2);
            out.push_str("(default ");
            write_expr(out, default, 0);
            out.push_str("))");
        }
        Expr::Unit => out.push_str("()"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::FuncDef;

    #[test]
    fn emits_all_four_func_tags() {
        let mk = |name: &str, eff: bool, trap: bool| FuncDef {
            name: name.to_string(),
            params: vec![],
            result: Ty::I32,
            uses_effects: eff,
            can_trap: trap,
            uses_fuel: false,
            is_recursive: false,
            body: Expr::IntLit {
                width: IntWidth::I32,
                value: 0,
            },
        };
        let m = Module {
            structs: vec![],
            variants: vec![],
            effects: vec![],
            functions: vec![
                mk("f_pure", false, false),
                mk("f_eff", true, false),
                mk("f_trap", false, true),
                mk("f_eff_trap", true, true),
            ],
            exports: vec![],
        };
        let sexp = emit_sexp(&m);
        assert!(sexp.contains("(def f_pure () i32"));
        assert!(sexp.contains("(def-eff f_eff () i32"));
        assert!(sexp.contains("(def-trap f_trap () (res i32)"));
        assert!(sexp.contains("(def-eff-trap f_eff_trap () (res i32)"));
    }
}
