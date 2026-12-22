//! WebAssembly (Core + WasmGC) to strongly-typed functional IR lifter.
//!
//! Strictly fail-closed: unsupported instructions (such as linear memory ops,
//! mutable globals, loops, arbitrary branches, or indirect calls) return
//! [`TranspileError::Unsupported`] rather than approximating semantics.

use std::collections::{HashMap, HashSet};

use wasmparser::{
    BinaryReader, BlockType, CompositeInnerType, FieldType, Name, NameSectionReader, Operator,
    Parser, Payload, RefType, StorageType, TypeRef, ValType, Validator, WasmFeatures,
};

use crate::error::TranspileError;
use crate::ir::{
    BinOp, EffectDecl, Expr, FieldDef, FuncDef, IntWidth, Module, StructDef, TrapKind, Ty, UnOp,
};

/// Parses WebAssembly text format (`.wat`) and lifts it into the typed IR.
///
/// # Errors
/// Returns [`TranspileError::WatParse`] if the `.wat` syntax is invalid, or any error
/// from [`lift_wasm`].
pub fn lift_wat(source: &str) -> Result<Module, TranspileError> {
    let bytes = wat::parse_str(source)?;
    lift_wasm(&bytes)
}

/// Validates WebAssembly binary bytes (`.wasm`) and lifts them into the typed IR.
///
/// # Errors
/// Returns [`TranspileError::WasmParse`] if validation or parsing fails,
/// [`TranspileError::Unsupported`] for constructs outside the supported pure/WasmGC subset,
/// or [`TranspileError::InvalidIr`] for malformed internal lifting state.
pub fn lift_wasm(bytes: &[u8]) -> Result<Module, TranspileError> {
    let features = WasmFeatures::WASM3 | WasmFeatures::GC | WasmFeatures::FUNCTION_REFERENCES;
    Validator::new_with_features(features).validate_all(bytes)?;

    let names = collect_names(bytes)?;
    let mut ctx = ModuleContext::new(names);

    let mut code_bodies = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        match payload? {
            Payload::TypeSection(reader) => {
                for rec_group in reader {
                    for sub_type in rec_group?.types() {
                        let type_idx = ctx.types.len() as u32;
                        match &sub_type.composite_type.inner {
                            CompositeInnerType::Func(func_ty) => {
                                let params = func_ty
                                    .params()
                                    .iter()
                                    .map(|vt| ctx.lift_val_type(*vt))
                                    .collect::<Result<Vec<_>, _>>()?;
                                let result = lift_results(func_ty.results(), &ctx)?;
                                ctx.types.push(TypeEntry::Func(FuncSig { params, result }));
                            }
                            CompositeInnerType::Struct(struct_ty) => {
                                let sname = ctx
                                    .names
                                    .types
                                    .get(&type_idx)
                                    .cloned()
                                    .unwrap_or_else(|| format!("Type{type_idx}"));
                                let mut fields = Vec::with_capacity(struct_ty.fields.len());
                                for (fidx, field) in struct_ty.fields.iter().enumerate() {
                                    let fty = lift_field_type(field, &ctx)?;
                                    let fname = ctx
                                        .names
                                        .fields
                                        .get(&(type_idx, fidx as u32))
                                        .cloned()
                                        .unwrap_or_else(|| format!("f{fidx}"));
                                    fields.push(FieldDef { name: fname, ty: fty });
                                }
                                let def = StructDef {
                                    name: sname.clone(),
                                    fields,
                                };
                                ctx.types.push(TypeEntry::Struct(def.clone()));
                                ctx.structs.push(def);
                            }
                            CompositeInnerType::Array(_) => {
                                return Err(TranspileError::Unsupported {
                                    feature: "wasmgc-array",
                                    detail: format!("array type at index {type_idx}"),
                                });
                            }
                            CompositeInnerType::Cont(_) => {
                                return Err(TranspileError::Unsupported {
                                    feature: "wasm-continuations",
                                    detail: format!("continuation type at index {type_idx}"),
                                });
                            }
                        }
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader {
                    let import = import?;
                    match import.ty {
                        TypeRef::Func(type_idx) => {
                            let sig = ctx.func_sig(type_idx)?.clone();
                            let func_idx = ctx.all_funcs.len() as u32;
                            let name = ctx
                                .names
                                .functions
                                .get(&func_idx)
                                .cloned()
                                .unwrap_or_else(|| import.name.to_string());
                            let params = sig
                                .params
                                .iter()
                                .enumerate()
                                .map(|(i, ty)| (format!("p{i}"), ty.clone()))
                                .collect();
                            let eff = EffectDecl {
                                module: import.module.to_string(),
                                name: name.clone(),
                                params,
                                result: sig.result.clone(),
                            };
                            ctx.effects.push(eff);
                            ctx.all_funcs.push(FuncEntry {
                                name,
                                sig,
                                kind: FuncKind::Effect,
                            });
                        }
                        other => {
                            return Err(TranspileError::Unsupported {
                                feature: "non-function-import",
                                detail: format!("{}::{}: {other:?}", import.module, import.name),
                            });
                        }
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for type_idx in reader {
                    let type_idx = type_idx?;
                    let sig = ctx.func_sig(type_idx)?.clone();
                    let func_idx = ctx.all_funcs.len() as u32;
                    let name = ctx
                        .names
                        .functions
                        .get(&func_idx)
                        .cloned()
                        .unwrap_or_else(|| format!("func_{func_idx}"));
                    ctx.local_func_indices.push(func_idx);
                    ctx.all_funcs.push(FuncEntry {
                        name,
                        sig,
                        kind: FuncKind::Internal,
                    });
                }
            }
            Payload::ExportSection(reader) => {
                for export in reader {
                    let export = export?;
                    if matches!(export.kind, wasmparser::ExternalKind::Func) {
                        let entry = ctx.all_funcs.get_mut(export.index as usize).ok_or_else(
                            || TranspileError::InvalidIr(format!("unknown export func {}", export.index)),
                        )?;
                        if !ctx.names.functions.contains_key(&export.index) {
                            entry.name = export.name.to_string();
                        }
                        ctx.exports.push((export.name.to_string(), entry.name.clone()));
                    }
                }
            }
            Payload::MemorySection(_) => {
                return Err(TranspileError::Unsupported {
                    feature: "linear-memory",
                    detail: "memory section is rejected in the pure/WasmGC subset".to_string(),
                });
            }
            Payload::GlobalSection(_) => {
                return Err(TranspileError::Unsupported {
                    feature: "globals",
                    detail: "global section is not yet supported".to_string(),
                });
            }
            Payload::CodeSectionEntry(body) => {
                code_bodies.push(body);
            }
            _ => {}
        }
    }

    // Wait: struct fields may reference later types inside the same rec group or forward references.
    // Our first pass converts `Type(idx)` refs using `ctx.names.types` directly in `lift_val_type`.

    if code_bodies.len() != ctx.local_func_indices.len() {
        return Err(TranspileError::InvalidIr(
            "code section count does not match function section count".to_string(),
        ));
    }

    let mut functions = Vec::with_capacity(code_bodies.len());
    for (body, func_idx) in code_bodies.into_iter().zip(ctx.local_func_indices.iter().copied()) {
        let func = lift_function(func_idx, body, &ctx)?;
        functions.push(func);
    }

    propagate_effects(&mut functions);
    propagate_traps(&mut functions);
    lower_traps(&mut functions);

    Ok(Module {
        structs: ctx.structs,
        effects: ctx.effects,
        functions,
        exports: ctx.exports,
    })
}

#[derive(Default)]
struct WasmNames {
    functions: HashMap<u32, String>,
    locals: HashMap<(u32, u32), String>,
    types: HashMap<u32, String>,
    fields: HashMap<(u32, u32), String>,
}

fn collect_names(bytes: &[u8]) -> Result<WasmNames, TranspileError> {
    let mut names = WasmNames::default();
    for payload in Parser::new(0).parse_all(bytes) {
        if let Payload::CustomSection(section) = payload?
            && section.name() == "name"
        {
            let reader = NameSectionReader::new(BinaryReader::new(
                section.data(),
                section.data_offset(),
            ));
            for name in reader {
                match name? {
                    Name::Function(map) => {
                        for item in map {
                            let item = item?;
                            names.functions.insert(item.index, item.name.to_string());
                        }
                    }
                    Name::Local(indirect) => {
                        for func in indirect {
                            let func = func?;
                            for item in func.names {
                                let item = item?;
                                names
                                    .locals
                                    .insert((func.index, item.index), item.name.to_string());
                            }
                        }
                    }
                    Name::Type(map) => {
                        for item in map {
                            let item = item?;
                            names.types.insert(item.index, item.name.to_string());
                        }
                    }
                    Name::Field(indirect) => {
                        for ty in indirect {
                            let ty = ty?;
                            for item in ty.names {
                                let item = item?;
                                names
                                    .fields
                                    .insert((ty.index, item.index), item.name.to_string());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(names)
}

#[derive(Debug, Clone)]
struct FuncSig {
    params: Vec<Ty>,
    result: Ty,
}

#[derive(Debug, Clone)]
enum TypeEntry {
    Func(FuncSig),
    Struct(StructDef),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FuncKind {
    Effect,
    Internal,
}

#[derive(Debug, Clone)]
struct FuncEntry {
    name: String,
    sig: FuncSig,
    kind: FuncKind,
}

struct ModuleContext {
    names: WasmNames,
    types: Vec<TypeEntry>,
    structs: Vec<StructDef>,
    effects: Vec<EffectDecl>,
    all_funcs: Vec<FuncEntry>,
    local_func_indices: Vec<u32>,
    exports: Vec<(String, String)>,
}

impl ModuleContext {
    fn new(names: WasmNames) -> Self {
        Self {
            names,
            types: Vec::new(),
            structs: Vec::new(),
            effects: Vec::new(),
            all_funcs: Vec::new(),
            local_func_indices: Vec::new(),
            exports: Vec::new(),
        }
    }

    fn func_sig(&self, type_idx: u32) -> Result<&FuncSig, TranspileError> {
        match self.types.get(type_idx as usize) {
            Some(TypeEntry::Func(sig)) => Ok(sig),
            Some(TypeEntry::Struct(_)) => Err(TranspileError::InvalidIr(format!(
                "type {type_idx} is a struct, expected function"
            ))),
            None => Err(TranspileError::InvalidIr(format!(
                "unknown type index {type_idx}"
            ))),
        }
    }

    fn struct_def(&self, type_idx: u32) -> Result<&StructDef, TranspileError> {
        match self.types.get(type_idx as usize) {
            Some(TypeEntry::Struct(def)) => Ok(def),
            Some(TypeEntry::Func(_)) => Err(TranspileError::InvalidIr(format!(
                "type {type_idx} is a function, expected struct"
            ))),
            None => Err(TranspileError::InvalidIr(format!(
                "unknown type index {type_idx}"
            ))),
        }
    }

    fn lift_val_type(&self, vt: ValType) -> Result<Ty, TranspileError> {
        match vt {
            ValType::I32 => Ok(Ty::I32),
            ValType::I64 => Ok(Ty::I64),
            ValType::Ref(ref_ty) => self.lift_ref_type(ref_ty),
            other => Err(TranspileError::Unsupported {
                feature: "val-type",
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lift_ref_type(&self, ref_ty: RefType) -> Result<Ty, TranspileError> {
        if let Some(idx) = ref_ty.type_index() {
            let idx = idx
                .as_module_index()
                .ok_or_else(|| TranspileError::Unsupported {
                    feature: "rec-group-ref",
                    detail: format!("{ref_ty:?}"),
                })?;
            let sname = self
                .names
                .types
                .get(&idx)
                .cloned()
                .unwrap_or_else(|| format!("Type{idx}"));
            Ok(Ty::Struct(sname))
        } else {
            Err(TranspileError::Unsupported {
                feature: "ref-type",
                detail: format!("{ref_ty:?}"),
            })
        }
    }
}

fn lift_results(results: &[ValType], ctx: &ModuleContext) -> Result<Ty, TranspileError> {
    match results {
        [] => Ok(Ty::Unit),
        [single] => ctx.lift_val_type(*single),
        many => Err(TranspileError::Unsupported {
            feature: "multi-value",
            detail: format!("{} return values", many.len()),
        }),
    }
}

fn lift_field_type(field: &FieldType, ctx: &ModuleContext) -> Result<Ty, TranspileError> {
    if field.mutable {
        return Err(TranspileError::Unsupported {
            feature: "mutable-struct-field",
            detail: "mutable WasmGC struct fields are rejected in the pure subset".to_string(),
        });
    }
    match field.element_type {
        StorageType::Val(vt) => ctx.lift_val_type(vt),
        StorageType::I8 | StorageType::I16 => Err(TranspileError::Unsupported {
            feature: "packed-struct-field",
            detail: format!("{:?}", field.element_type),
        }),
    }
}

struct BlockFrame {
    kind: FrameKind,
    result_ty: Ty,
    stack: Vec<(Expr, Ty)>,
    bindings: Vec<(String, Ty, Expr)>,
    locals: Vec<(Expr, Ty)>,
    local_writes: HashSet<u32>,
    /// Locals mutated inside a child `if`/`else` branch that have not been overwritten
    /// in this frame yet. Reading one returns `Unsupported` (fail-closed).
    poisoned_locals: HashSet<u32>,
    /// Whether an `unreachable` instruction was reached in the current branch.
    unreachable: bool,
    /// Nesting depth of dead structured blocks skipped after `unreachable`.
    dead_depth: usize,
}

enum FrameKind {
    Func,
    If(Box<IfFrame>),
}

struct IfFrame {
    cond: Expr,
    pre_locals: Vec<(Expr, Ty)>,
    then_expr: Option<Expr>,
    then_writes: HashSet<u32>,
}

fn is_trivial(expr: &Expr) -> bool {
    matches!(expr, Expr::Var(_) | Expr::IntLit { .. } | Expr::Unit)
}

fn fold_bindings(bindings: Vec<(String, Ty, Expr)>, tail: Expr) -> Expr {
    bindings
        .into_iter()
        .rev()
        .fold(tail, |body, (name, ty, value)| Expr::Let {
            name,
            ty,
            value: Box::new(value),
            body: Box::new(body),
        })
}

fn lift_function(
    func_idx: u32,
    body: wasmparser::FunctionBody<'_>,
    ctx: &ModuleContext,
) -> Result<FuncDef, TranspileError> {
    let entry = ctx
        .all_funcs
        .get(func_idx as usize)
        .ok_or_else(|| TranspileError::InvalidIr(format!("unknown function {func_idx}")))?;

    let mut params = Vec::with_capacity(entry.sig.params.len());
    let mut locals = Vec::with_capacity(entry.sig.params.len());
    for (i, pty) in entry.sig.params.iter().enumerate() {
        let pname = ctx
            .names
            .locals
            .get(&(func_idx, i as u32))
            .cloned()
            .unwrap_or_else(|| format!("p{i}"));
        params.push((pname.clone(), pty.clone()));
        locals.push((Expr::Var(pname), pty.clone()));
    }

    for local in body.get_locals_reader()? {
        let (count, vt) = local?;
        let ty = ctx.lift_val_type(vt)?;
        let default = match ty {
            Ty::I32 => Expr::IntLit {
                width: IntWidth::I32,
                value: 0,
            },
            Ty::I64 => Expr::IntLit {
                width: IntWidth::I64,
                value: 0,
            },
            Ty::Bool | Ty::Unit => Expr::Unit,
            Ty::Struct(_) => Expr::Unit,
        };
        for _ in 0..count {
            locals.push((default.clone(), ty.clone()));
        }
    }

    let mut frames = vec![BlockFrame {
        kind: FrameKind::Func,
        result_ty: entry.sig.result.clone(),
        stack: Vec::new(),
        bindings: Vec::new(),
        locals,
        local_writes: HashSet::new(),
        poisoned_locals: HashSet::new(),
        unreachable: false,
        dead_depth: 0,
    }];
    let mut fresh_counter: usize = 0;
    let mut uses_effects = false;
    let mut can_trap = false;

    let mut next_fresh = |prefix: &str| {
        let id = fresh_counter;
        fresh_counter += 1;
        format!("{prefix}_{id}")
    };

    let mut ops = body.get_operators_reader()?;
    while !ops.eof() {
        let op = ops.read()?;
        // Skip unreachable dead code while keeping structured block/if/else/end balanced.
        if current_frame_mut(&mut frames)?.unreachable {
            let frame = current_frame_mut(&mut frames)?;
            match op {
                Operator::If { .. } | Operator::Block { .. } | Operator::Loop { .. } => {
                    frame.dead_depth += 1;
                    continue;
                }
                Operator::Else if frame.dead_depth == 0 => {
                    // Fall through to normal Else handling below.
                }
                Operator::End if frame.dead_depth > 0 => {
                    frame.dead_depth -= 1;
                    continue;
                }
                Operator::End => {
                    // Fall through to normal End handling below.
                }
                _ => continue,
            }
        }
        match op {
            Operator::Nop => {}
            Operator::Unreachable => {
                can_trap = true;
                let frame = current_frame_mut(&mut frames)?;
                frame.unreachable = true;
                frame.dead_depth = 0;
            }
            Operator::Drop => {
                let frame = current_frame_mut(&mut frames)?;
                let (expr, ty) = pop_stack(frame)?;
                if let Expr::Var(ref name) = expr {
                    if let Some(last) = frame.bindings.last_mut()
                        && last.0 == *name
                        && !last.0.starts_with('_')
                    {
                        last.0 = format!("_{name}");
                    }
                } else if !is_trivial(&expr) {
                    let name = next_fresh("_drop");
                    frame.bindings.push((name, ty, expr));
                }
            }
            Operator::LocalGet { local_index } => {
                let frame = current_frame_mut(&mut frames)?;
                if frame.poisoned_locals.contains(&local_index) {
                    return Err(TranspileError::Unsupported {
                        feature: "branch-local-mutation",
                        detail: format!(
                            "local {local_index} was mutated inside an if/else branch and read afterwards"
                        ),
                    });
                }
                let val = frame
                    .locals
                    .get(local_index as usize)
                    .cloned()
                    .ok_or_else(|| TranspileError::InvalidIr(format!("unknown local {local_index}")))?;
                frame.stack.push(val);
            }
            Operator::LocalSet { local_index } => {
                let frame = current_frame_mut(&mut frames)?;
                let (expr, ty) = pop_stack(frame)?;
                let bound = if is_trivial(&expr) {
                    expr
                } else {
                    let base = ctx
                        .names
                        .locals
                        .get(&(func_idx, local_index))
                        .cloned()
                        .unwrap_or_else(|| format!("l{local_index}"));
                    let name = next_fresh(&base);
                    frame.bindings.push((name.clone(), ty.clone(), expr));
                    Expr::Var(name)
                };
                if let Some(slot) = frame.locals.get_mut(local_index as usize) {
                    *slot = (bound, ty);
                } else {
                    return Err(TranspileError::InvalidIr(format!("unknown local {local_index}")));
                }
                frame.local_writes.insert(local_index);
                frame.poisoned_locals.remove(&local_index);
            }
            Operator::LocalTee { local_index } => {
                let frame = current_frame_mut(&mut frames)?;
                let (expr, ty) = pop_stack(frame)?;
                let bound = if is_trivial(&expr) {
                    expr
                } else {
                    let base = ctx
                        .names
                        .locals
                        .get(&(func_idx, local_index))
                        .cloned()
                        .unwrap_or_else(|| format!("l{local_index}"));
                    let name = next_fresh(&base);
                    frame.bindings.push((name.clone(), ty.clone(), expr));
                    Expr::Var(name)
                };
                if let Some(slot) = frame.locals.get_mut(local_index as usize) {
                    *slot = (bound.clone(), ty.clone());
                } else {
                    return Err(TranspileError::InvalidIr(format!("unknown local {local_index}")));
                }
                frame.local_writes.insert(local_index);
                frame.poisoned_locals.remove(&local_index);
                frame.stack.push((bound, ty));
            }
            Operator::I32Const { value } => {
                current_frame_mut(&mut frames)?.stack.push((
                    Expr::IntLit {
                        width: IntWidth::I32,
                        value: i64::from(value),
                    },
                    Ty::I32,
                ));
            }
            Operator::I64Const { value } => {
                current_frame_mut(&mut frames)?.stack.push((
                    Expr::IntLit {
                        width: IntWidth::I64,
                        value,
                    },
                    Ty::I64,
                ));
            }
            Operator::I32Add => push_binop(&mut frames, BinOp::Add, IntWidth::I32)?,
            Operator::I32Sub => push_binop(&mut frames, BinOp::Sub, IntWidth::I32)?,
            Operator::I32Mul => push_binop(&mut frames, BinOp::Mul, IntWidth::I32)?,
            Operator::I32DivS => {
                can_trap = true;
                push_binop(&mut frames, BinOp::DivS, IntWidth::I32)?;
            }
            Operator::I32DivU => {
                can_trap = true;
                push_binop(&mut frames, BinOp::DivU, IntWidth::I32)?;
            }
            Operator::I32RemS => {
                can_trap = true;
                push_binop(&mut frames, BinOp::RemS, IntWidth::I32)?;
            }
            Operator::I32RemU => {
                can_trap = true;
                push_binop(&mut frames, BinOp::RemU, IntWidth::I32)?;
            }
            Operator::I32And => push_binop(&mut frames, BinOp::And, IntWidth::I32)?,
            Operator::I32Or => push_binop(&mut frames, BinOp::Or, IntWidth::I32)?,
            Operator::I32Xor => push_binop(&mut frames, BinOp::Xor, IntWidth::I32)?,
            Operator::I32Shl => push_binop(&mut frames, BinOp::Shl, IntWidth::I32)?,
            Operator::I32ShrS => push_binop(&mut frames, BinOp::ShrS, IntWidth::I32)?,
            Operator::I32ShrU => push_binop(&mut frames, BinOp::ShrU, IntWidth::I32)?,
            Operator::I32Rotl => push_binop(&mut frames, BinOp::Rotl, IntWidth::I32)?,
            Operator::I32Rotr => push_binop(&mut frames, BinOp::Rotr, IntWidth::I32)?,
            Operator::I32Eq => push_binop(&mut frames, BinOp::Eq, IntWidth::I32)?,
            Operator::I32Ne => push_binop(&mut frames, BinOp::Ne, IntWidth::I32)?,
            Operator::I32LtS => push_binop(&mut frames, BinOp::LtS, IntWidth::I32)?,
            Operator::I32LeS => push_binop(&mut frames, BinOp::LeS, IntWidth::I32)?,
            Operator::I32GtS => push_binop(&mut frames, BinOp::GtS, IntWidth::I32)?,
            Operator::I32GeS => push_binop(&mut frames, BinOp::GeS, IntWidth::I32)?,
            Operator::I32LtU => push_binop(&mut frames, BinOp::LtU, IntWidth::I32)?,
            Operator::I32LeU => push_binop(&mut frames, BinOp::LeU, IntWidth::I32)?,
            Operator::I32GtU => push_binop(&mut frames, BinOp::GtU, IntWidth::I32)?,
            Operator::I32GeU => push_binop(&mut frames, BinOp::GeU, IntWidth::I32)?,
            Operator::I32Eqz => push_unop(&mut frames, UnOp::Eqz(IntWidth::I32))?,
            Operator::I32Clz => push_unop(&mut frames, UnOp::Clz(IntWidth::I32))?,
            Operator::I32Ctz => push_unop(&mut frames, UnOp::Ctz(IntWidth::I32))?,
            Operator::I32Popcnt => push_unop(&mut frames, UnOp::Popcnt(IntWidth::I32))?,

            Operator::I64Add => push_binop(&mut frames, BinOp::Add, IntWidth::I64)?,
            Operator::I64Sub => push_binop(&mut frames, BinOp::Sub, IntWidth::I64)?,
            Operator::I64Mul => push_binop(&mut frames, BinOp::Mul, IntWidth::I64)?,
            Operator::I64DivS => {
                can_trap = true;
                push_binop(&mut frames, BinOp::DivS, IntWidth::I64)?;
            }
            Operator::I64DivU => {
                can_trap = true;
                push_binop(&mut frames, BinOp::DivU, IntWidth::I64)?;
            }
            Operator::I64RemS => {
                can_trap = true;
                push_binop(&mut frames, BinOp::RemS, IntWidth::I64)?;
            }
            Operator::I64RemU => {
                can_trap = true;
                push_binop(&mut frames, BinOp::RemU, IntWidth::I64)?;
            }
            Operator::I64And => push_binop(&mut frames, BinOp::And, IntWidth::I64)?,
            Operator::I64Or => push_binop(&mut frames, BinOp::Or, IntWidth::I64)?,
            Operator::I64Xor => push_binop(&mut frames, BinOp::Xor, IntWidth::I64)?,
            Operator::I64Shl => push_binop(&mut frames, BinOp::Shl, IntWidth::I64)?,
            Operator::I64ShrS => push_binop(&mut frames, BinOp::ShrS, IntWidth::I64)?,
            Operator::I64ShrU => push_binop(&mut frames, BinOp::ShrU, IntWidth::I64)?,
            Operator::I64Rotl => push_binop(&mut frames, BinOp::Rotl, IntWidth::I64)?,
            Operator::I64Rotr => push_binop(&mut frames, BinOp::Rotr, IntWidth::I64)?,
            Operator::I64Eq => push_binop(&mut frames, BinOp::Eq, IntWidth::I64)?,
            Operator::I64Ne => push_binop(&mut frames, BinOp::Ne, IntWidth::I64)?,
            Operator::I64LtS => push_binop(&mut frames, BinOp::LtS, IntWidth::I64)?,
            Operator::I64LeS => push_binop(&mut frames, BinOp::LeS, IntWidth::I64)?,
            Operator::I64GtS => push_binop(&mut frames, BinOp::GtS, IntWidth::I64)?,
            Operator::I64GeS => push_binop(&mut frames, BinOp::GeS, IntWidth::I64)?,
            Operator::I64LtU => push_binop(&mut frames, BinOp::LtU, IntWidth::I64)?,
            Operator::I64LeU => push_binop(&mut frames, BinOp::LeU, IntWidth::I64)?,
            Operator::I64GtU => push_binop(&mut frames, BinOp::GtU, IntWidth::I64)?,
            Operator::I64GeU => push_binop(&mut frames, BinOp::GeU, IntWidth::I64)?,
            Operator::I64Eqz => push_unop(&mut frames, UnOp::Eqz(IntWidth::I64))?,
            Operator::I64Clz => push_unop(&mut frames, UnOp::Clz(IntWidth::I64))?,
            Operator::I64Ctz => push_unop(&mut frames, UnOp::Ctz(IntWidth::I64))?,
            Operator::I64Popcnt => push_unop(&mut frames, UnOp::Popcnt(IntWidth::I64))?,

            Operator::I32WrapI64 => push_unop(&mut frames, UnOp::WrapI64)?,
            Operator::I64ExtendI32S => push_unop(&mut frames, UnOp::ExtendI32S)?,
            Operator::I64ExtendI32U => push_unop(&mut frames, UnOp::ExtendI32U)?,
            Operator::I32Extend8S => push_unop(&mut frames, UnOp::Extend8S(IntWidth::I32))?,
            Operator::I32Extend16S => push_unop(&mut frames, UnOp::Extend16S(IntWidth::I32))?,
            Operator::I64Extend8S => push_unop(&mut frames, UnOp::Extend8S(IntWidth::I64))?,
            Operator::I64Extend16S => push_unop(&mut frames, UnOp::Extend16S(IntWidth::I64))?,
            Operator::I64Extend32S => push_unop(&mut frames, UnOp::Extend32S)?,

            Operator::Select | Operator::TypedSelect { .. } => {
                let frame = current_frame_mut(&mut frames)?;
                let (cond, _) = pop_stack(frame)?;
                let (else_branch, else_ty) = pop_stack(frame)?;
                let (then_branch, _) = pop_stack(frame)?;
                frame.stack.push((
                    Expr::If {
                        cond: Box::new(cond),
                        then_branch: Box::new(then_branch),
                        else_branch: Box::new(else_branch),
                        result_ty: else_ty.clone(),
                    },
                    else_ty,
                ));
            }

            Operator::If { blockty } => {
                let result_ty = lift_block_type(blockty, ctx)?;
                let outer = current_frame_mut(&mut frames)?;
                let (cond, _) = pop_stack(outer)?;
                let pre_locals = outer.locals.clone();
                let pre_poisoned = outer.poisoned_locals.clone();
                frames.push(BlockFrame {
                    kind: FrameKind::If(Box::new(IfFrame {
                        cond,
                        pre_locals: pre_locals.clone(),
                        then_expr: None,
                        then_writes: HashSet::new(),
                    })),
                    result_ty,
                    stack: Vec::new(),
                    bindings: Vec::new(),
                    locals: pre_locals,
                    local_writes: HashSet::new(),
                    poisoned_locals: pre_poisoned,
                    unreachable: false,
                    dead_depth: 0,
                });
            }
            Operator::Else => {
                let frame = current_frame_mut(&mut frames)?;
                let then_val = if frame.unreachable {
                    Expr::Trap {
                        kind: TrapKind::Unreachable,
                        ty: frame.result_ty.clone(),
                    }
                } else {
                    pop_branch_result(frame)?
                };
                let then_bindings = std::mem::take(&mut frame.bindings);
                let then_expr = fold_bindings(then_bindings, then_val);
                let writes = std::mem::take(&mut frame.local_writes);
                frame.stack.clear();
                frame.unreachable = false;
                frame.dead_depth = 0;
                match &mut frame.kind {
                    FrameKind::If(if_frame) => {
                        if_frame.then_expr = Some(then_expr);
                        if_frame.then_writes = writes;
                        frame.locals = if_frame.pre_locals.clone();
                    }
                    FrameKind::Func => {
                        return Err(TranspileError::InvalidIr(
                            "unexpected else outside if block".to_string(),
                        ));
                    }
                }
            }
            Operator::End => {
                let frame = frames
                    .pop()
                    .ok_or_else(|| TranspileError::InvalidIr("unmatched end".to_string()))?;
                match frame.kind {
                    FrameKind::Func => {
                        let tail = if frame.unreachable {
                            Expr::Trap {
                                kind: TrapKind::Unreachable,
                                ty: frame.result_ty.clone(),
                            }
                        } else {
                            pop_result_from_vec(frame.stack, &frame.result_ty)?
                        };
                        let body = fold_bindings(frame.bindings, tail);
                        return Ok(FuncDef {
                            name: entry.name.clone(),
                            params,
                            result: entry.sig.result.clone(),
                            uses_effects,
                            can_trap,
                            body,
                        });
                    }
                    FrameKind::If(if_frame) => {
                        let IfFrame {
                            cond,
                            then_expr,
                            then_writes,
                            ..
                        } = *if_frame;
                        let tail = if frame.unreachable {
                            Expr::Trap {
                                kind: TrapKind::Unreachable,
                                ty: frame.result_ty.clone(),
                            }
                        } else {
                            pop_result_from_vec(frame.stack, &frame.result_ty)?
                        };
                        let (then_body, else_body) = match then_expr {
                            Some(t) => (t, fold_bindings(frame.bindings, tail)),
                            None => (fold_bindings(frame.bindings, tail), Expr::Unit),
                        };
                        let if_expr = Expr::If {
                            cond: Box::new(cond),
                            then_branch: Box::new(then_body),
                            else_branch: Box::new(else_body),
                            result_ty: frame.result_ty.clone(),
                        };
                        let outer = current_frame_mut(&mut frames)?;
                        outer.poisoned_locals.extend(then_writes);
                        outer.poisoned_locals.extend(frame.local_writes);
                        if !matches!(frame.result_ty, Ty::Unit) {
                            outer.stack.push((if_expr, frame.result_ty));
                        }
                    }
                }
            }

            Operator::StructNew { struct_type_index } => {
                let sdef = ctx.struct_def(struct_type_index)?;
                let frame = current_frame_mut(&mut frames)?;
                let mut fields = Vec::with_capacity(sdef.fields.len());
                for _ in 0..sdef.fields.len() {
                    let (expr, _) = pop_stack(frame)?;
                    fields.push(expr);
                }
                fields.reverse();
                frame.stack.push((
                    Expr::StructNew {
                        struct_name: sdef.name.clone(),
                        fields,
                    },
                    Ty::Struct(sdef.name.clone()),
                ));
            }
            Operator::StructGet {
                struct_type_index,
                field_index,
            } => {
                let sdef = ctx.struct_def(struct_type_index)?;
                let fdef = sdef.fields.get(field_index as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!(
                        "unknown field {field_index} on struct {}",
                        sdef.name
                    ))
                })?;
                let frame = current_frame_mut(&mut frames)?;
                let (target, _) = pop_stack(frame)?;
                frame.stack.push((
                    Expr::StructGet {
                        struct_name: sdef.name.clone(),
                        field_name: fdef.name.clone(),
                        target: Box::new(target),
                    },
                    fdef.ty.clone(),
                ));
            }

            Operator::Call { function_index } => {
                let callee = ctx.all_funcs.get(function_index as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!("unknown call target {function_index}"))
                })?;
                let frame = current_frame_mut(&mut frames)?;
                let mut args = Vec::with_capacity(callee.sig.params.len());
                for _ in 0..callee.sig.params.len() {
                    let (arg, _) = pop_stack(frame)?;
                    args.push(arg);
                }
                args.reverse();
                let call_expr = match callee.kind {
                    FuncKind::Effect => {
                        uses_effects = true;
                        Expr::EffectCall {
                            effect: callee.name.clone(),
                            args,
                        }
                    }
                    FuncKind::Internal => Expr::Call {
                        func: callee.name.clone(),
                        args,
                    },
                };
                if matches!(callee.sig.result, Ty::Unit) {
                    let name = next_fresh("_eff");
                    frame.bindings.push((name, Ty::Unit, call_expr));
                } else if callee.kind == FuncKind::Effect {
                    let name = next_fresh("res");
                    frame
                        .bindings
                        .push((name.clone(), callee.sig.result.clone(), call_expr));
                    frame
                        .stack
                        .push((Expr::Var(name), callee.sig.result.clone()));
                } else {
                    frame.stack.push((call_expr, callee.sig.result.clone()));
                }
            }

            other => {
                return Err(TranspileError::Unsupported {
                    feature: operator_category(&other),
                    detail: format!("{other:?}"),
                });
            }
        }
    }

    Err(TranspileError::InvalidIr(format!(
        "unexpected end of function body for '{}'",
        entry.name
    )))
}

fn current_frame_mut(frames: &mut [BlockFrame]) -> Result<&mut BlockFrame, TranspileError> {
    frames
        .last_mut()
        .ok_or_else(|| TranspileError::InvalidIr("empty block stack".to_string()))
}

fn pop_stack(frame: &mut BlockFrame) -> Result<(Expr, Ty), TranspileError> {
    frame
        .stack
        .pop()
        .ok_or_else(|| TranspileError::InvalidIr("value stack underflow".to_string()))
}

fn pop_branch_result(frame: &mut BlockFrame) -> Result<Expr, TranspileError> {
    if matches!(frame.result_ty, Ty::Unit) {
        Ok(Expr::Unit)
    } else {
        Ok(pop_stack(frame)?.0)
    }
}

fn pop_result_from_vec(mut stack: Vec<(Expr, Ty)>, expected: &Ty) -> Result<Expr, TranspileError> {
    if matches!(expected, Ty::Unit) {
        Ok(Expr::Unit)
    } else {
        stack
            .pop()
            .map(|(e, _)| e)
            .ok_or_else(|| TranspileError::InvalidIr("missing block result value".to_string()))
    }
}

fn push_binop(frames: &mut [BlockFrame], op: BinOp, width: IntWidth) -> Result<(), TranspileError> {
    let frame = current_frame_mut(frames)?;
    let (rhs, _) = pop_stack(frame)?;
    let (lhs, _) = pop_stack(frame)?;
    let result_ty = op.result_ty(width);
    frame.stack.push((
        Expr::BinOp {
            op,
            width,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        result_ty,
    ));
    Ok(())
}

fn push_unop(frames: &mut [BlockFrame], op: UnOp) -> Result<(), TranspileError> {
    let frame = current_frame_mut(frames)?;
    let (operand, _) = pop_stack(frame)?;
    let result_ty = op.result_ty();
    frame.stack.push((
        Expr::UnOp {
            op,
            operand: Box::new(operand),
        },
        result_ty,
    ));
    Ok(())
}

fn lift_block_type(blockty: BlockType, ctx: &ModuleContext) -> Result<Ty, TranspileError> {
    match blockty {
        BlockType::Empty => Ok(Ty::Unit),
        BlockType::Type(vt) => ctx.lift_val_type(vt),
        BlockType::FuncType(type_idx) => Err(TranspileError::Unsupported {
            feature: "block-func-type",
            detail: format!("type index {type_idx}"),
        }),
    }
}

fn operator_category(op: &Operator<'_>) -> &'static str {
    match op {
        Operator::I32Load { .. }
        | Operator::I64Load { .. }
        | Operator::I32Store { .. }
        | Operator::I64Store { .. }
        | Operator::MemorySize { .. }
        | Operator::MemoryGrow { .. }
        | Operator::MemoryCopy { .. }
        | Operator::MemoryFill { .. } => "linear-memory",
        Operator::Loop { .. } => "loop",
        Operator::Br { .. } | Operator::BrIf { .. } | Operator::BrTable { .. } => "branch",
        Operator::CallIndirect { .. } => "indirect-call",
        Operator::GlobalGet { .. } | Operator::GlobalSet { .. } => "globals",
        Operator::StructSet { .. } => "mutable-struct-field",
        Operator::ArrayNew { .. }
        | Operator::ArrayGet { .. }
        | Operator::ArraySet { .. }
        | Operator::ArrayLen => "wasmgc-array",
        _ => "instruction",
    }
}

/// Fixed-point propagation of `uses_effects` across internal function calls.
fn propagate_effects(functions: &mut [FuncDef]) {
    let mut effectful: HashSet<String> = functions
        .iter()
        .filter(|f| f.uses_effects)
        .map(|f| f.name.clone())
        .collect();

    loop {
        let mut changed = false;
        for func in functions.iter_mut() {
            if !func.uses_effects && expr_calls_any(&func.body, &effectful) {
                func.uses_effects = true;
                effectful.insert(func.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn expr_calls_any(expr: &Expr, targets: &HashSet<String>) -> bool {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } => false,
        Expr::EffectCall { .. } => true,
        Expr::Call { func, args } => {
            targets.contains(func) || args.iter().any(|a| expr_calls_any(a, targets))
        }
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any(value, targets) || expr_calls_any(body, targets)
        }
        Expr::BinOp { lhs, rhs, .. } => {
            expr_calls_any(lhs, targets) || expr_calls_any(rhs, targets)
        }
        Expr::UnOp { operand, .. } => expr_calls_any(operand, targets),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_calls_any(cond, targets)
                || expr_calls_any(then_branch, targets)
                || expr_calls_any(else_branch, targets)
        }
        Expr::StructNew { fields, .. } => fields.iter().any(|f| expr_calls_any(f, targets)),
        Expr::StructGet { target, .. } => expr_calls_any(target, targets),
        Expr::Ok(inner) => expr_calls_any(inner, targets),
    }
}

/// Fixed-point propagation of `can_trap` across internal function calls.
fn propagate_traps(functions: &mut [FuncDef]) {
    let mut trapping: HashSet<String> = functions
        .iter()
        .filter(|f| f.can_trap)
        .map(|f| f.name.clone())
        .collect();

    loop {
        let mut changed = false;
        for func in functions.iter_mut() {
            if !func.can_trap && expr_calls_any_trap(&func.body, &trapping) {
                func.can_trap = true;
                trapping.insert(func.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn expr_calls_any_trap(expr: &Expr, trapping: &HashSet<String>) -> bool {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit => false,
        Expr::Trap { .. } => true,
        Expr::BinOp { op, lhs, rhs, .. } => {
            op.can_trap()
                || expr_calls_any_trap(lhs, trapping)
                || expr_calls_any_trap(rhs, trapping)
        }
        Expr::Call { func, args } => {
            trapping.contains(func) || args.iter().any(|a| expr_calls_any_trap(a, trapping))
        }
        Expr::EffectCall { args, .. } => args.iter().any(|a| expr_calls_any_trap(a, trapping)),
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any_trap(value, trapping) || expr_calls_any_trap(body, trapping)
        }
        Expr::UnOp { operand, .. } => expr_calls_any_trap(operand, trapping),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_calls_any_trap(cond, trapping)
                || expr_calls_any_trap(then_branch, trapping)
                || expr_calls_any_trap(else_branch, trapping)
        }
        Expr::StructNew { fields, .. } => fields.iter().any(|f| expr_calls_any_trap(f, trapping)),
        Expr::StructGet { target, .. } => expr_calls_any_trap(target, trapping),
        Expr::Ok(inner) => expr_calls_any_trap(inner, trapping),
    }
}

/// Lowers every function with `can_trap == true` into explicit `WasmRes` monadic form.
/// Non-trapping functions are left completely untouched.
fn lower_traps(functions: &mut [FuncDef]) {
    let trapping_funcs: HashSet<String> = functions
        .iter()
        .filter(|f| f.can_trap)
        .map(|f| f.name.clone())
        .collect();
    let func_ret_tys: HashMap<String, Ty> = functions
        .iter()
        .map(|f| (f.name.clone(), f.result.clone()))
        .collect();

    for func in functions.iter_mut() {
        if !func.can_trap {
            continue;
        }
        let mut ctx = TrapLowerCtx {
            trapping_funcs: &trapping_funcs,
            func_ret_tys: &func_ret_tys,
            counter: 0,
        };
        let old_body = std::mem::replace(&mut func.body, Expr::Unit);
        func.body = ctx.lower_monadic(old_body);
    }
}

struct TrapLowerCtx<'a> {
    trapping_funcs: &'a HashSet<String>,
    func_ret_tys: &'a HashMap<String, Ty>,
    counter: usize,
}

impl TrapLowerCtx<'_> {
    fn fresh(&mut self) -> String {
        let id = self.counter;
        self.counter += 1;
        format!("_try_{id}")
    }

    fn is_direct_monadic(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Trap { .. } | Expr::Ok(_) | Expr::TryLet { .. } => true,
            Expr::BinOp { op, .. } => op.can_trap(),
            Expr::Call { func, .. } => self.trapping_funcs.contains(func),
            _ => false,
        }
    }

    /// Lowers an expression in tail position so its result has type `WasmRes T`.
    fn lower_monadic(&mut self, expr: Expr) -> Expr {
        match expr {
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                let mut binds = Vec::new();
                let value = *value;
                if self.is_direct_monadic(&value) {
                    // Hoist any trapping subexpressions inside the direct monadic value's args,
                    // then reuse `name` directly for the `TryLet` binding.
                    let mon_val = self.lower_direct_monadic_args(value, &mut binds);
                    let mon_body = self.lower_monadic(*body);
                    let tail = Expr::TryLet {
                        name,
                        ty,
                        value: Box::new(mon_val),
                        body: Box::new(mon_body),
                    };
                    wrap_try_binds(binds, tail)
                } else {
                    let pure_val = self.lower_pure(value, &mut binds);
                    let mon_body = self.lower_monadic(*body);
                    let tail = Expr::Let {
                        name,
                        ty,
                        value: Box::new(pure_val),
                        body: Box::new(mon_body),
                    };
                    wrap_try_binds(binds, tail)
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                result_ty,
            } => {
                let mut binds = Vec::new();
                let pure_cond = self.lower_pure(*cond, &mut binds);
                let mon_then = self.lower_monadic(*then_branch);
                let mon_else = self.lower_monadic(*else_branch);
                let tail = Expr::If {
                    cond: Box::new(pure_cond),
                    then_branch: Box::new(mon_then),
                    else_branch: Box::new(mon_else),
                    result_ty,
                };
                wrap_try_binds(binds, tail)
            }
            Expr::Trap { .. } => expr,
            other if self.is_direct_monadic(&other) => {
                let mut binds = Vec::new();
                let mon = self.lower_direct_monadic_args(other, &mut binds);
                wrap_try_binds(binds, mon)
            }
            other => {
                let mut binds = Vec::new();
                let pure = self.lower_pure(other, &mut binds);
                wrap_try_binds(binds, Expr::Ok(Box::new(pure)))
            }
        }
    }

    fn lower_direct_monadic_args(
        &mut self,
        expr: Expr,
        binds: &mut Vec<(String, Ty, Expr)>,
    ) -> Expr {
        match expr {
            Expr::BinOp {
                op,
                width,
                lhs,
                rhs,
            } => {
                let lhs = self.lower_pure(*lhs, binds);
                let rhs = self.lower_pure(*rhs, binds);
                Expr::BinOp {
                    op,
                    width,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                }
            }
            Expr::Call { func, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::Call { func, args }
            }
            other => other,
        }
    }

    /// Lowers an expression in value position, hoisting any trapping subexpressions into `binds`.
    fn lower_pure(&mut self, expr: Expr, binds: &mut Vec<(String, Ty, Expr)>) -> Expr {
        match expr {
            Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit => expr,
            Expr::BinOp {
                op,
                width,
                lhs,
                rhs,
            } => {
                let lhs = self.lower_pure(*lhs, binds);
                let rhs = self.lower_pure(*rhs, binds);
                let node = Expr::BinOp {
                    op,
                    width,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
                if op.can_trap() {
                    let name = self.fresh();
                    let ty = op.result_ty(width);
                    binds.push((name.clone(), ty, node));
                    Expr::Var(name)
                } else {
                    node
                }
            }
            Expr::UnOp { op, operand } => {
                let operand = self.lower_pure(*operand, binds);
                Expr::UnOp {
                    op,
                    operand: Box::new(operand),
                }
            }
            Expr::Call { func, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                let is_trapping = self.trapping_funcs.contains(&func);
                let ret_ty = self.func_ret_tys.get(&func).cloned().unwrap_or(Ty::Unit);
                let node = Expr::Call { func, args };
                if is_trapping {
                    let name = self.fresh();
                    binds.push((name.clone(), ret_ty, node));
                    Expr::Var(name)
                } else {
                    node
                }
            }
            Expr::EffectCall { effect, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::EffectCall { effect, args }
            }
            Expr::StructNew {
                struct_name,
                fields,
            } => {
                let fields = fields
                    .into_iter()
                    .map(|f| self.lower_pure(f, binds))
                    .collect();
                Expr::StructNew {
                    struct_name,
                    fields,
                }
            }
            Expr::StructGet {
                struct_name,
                field_name,
                target,
            } => {
                let target = self.lower_pure(*target, binds);
                Expr::StructGet {
                    struct_name,
                    field_name,
                    target: Box::new(target),
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                result_ty,
            } => {
                if expr_calls_any_trap(&then_branch, self.trapping_funcs)
                    || expr_calls_any_trap(&else_branch, self.trapping_funcs)
                {
                    let cond = self.lower_pure(*cond, binds);
                    let mon_then = self.lower_monadic(*then_branch);
                    let mon_else = self.lower_monadic(*else_branch);
                    let name = self.fresh();
                    let if_node = Expr::If {
                        cond: Box::new(cond),
                        then_branch: Box::new(mon_then),
                        else_branch: Box::new(mon_else),
                        result_ty: result_ty.clone(),
                    };
                    binds.push((name.clone(), result_ty, if_node));
                    Expr::Var(name)
                } else {
                    let cond = self.lower_pure(*cond, binds);
                    Expr::If {
                        cond: Box::new(cond),
                        then_branch,
                        else_branch,
                        result_ty,
                    }
                }
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                let val_expr = self.lower_pure(*value, binds);
                let body_expr = self.lower_pure(*body, binds);
                Expr::Let {
                    name,
                    ty,
                    value: Box::new(val_expr),
                    body: Box::new(body_expr),
                }
            }
            Expr::Trap { kind, ty } => {
                let name = self.fresh();
                binds.push((
                    name.clone(),
                    ty.clone(),
                    Expr::Trap { kind, ty },
                ));
                Expr::Var(name)
            }
            Expr::Ok(inner) => self.lower_pure(*inner, binds),
            Expr::TryLet { .. } => expr,
        }
    }
}

fn wrap_try_binds(binds: Vec<(String, Ty, Expr)>, tail: Expr) -> Expr {
    binds
        .into_iter()
        .rev()
        .fold(tail, |body, (name, ty, value)| Expr::TryLet {
            name,
            ty,
            value: Box::new(value),
            body: Box::new(body),
        })
}
