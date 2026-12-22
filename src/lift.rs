//! WebAssembly (Core + WasmGC) to strongly-typed functional IR lifter.
//!
//! Strictly fail-closed: unsupported instructions (such as linear memory ops,
//! mutable globals, or indirect calls) return [`TranspileError::Unsupported`]
//! rather than approximating semantics.
//!
//! Structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table`,
//! `return`), live-out local mutations across branches, and direct/mutual recursion
//! are lowered via join-point continuation-passing style (`LetFun` / `CallCont`)
//! and fuel-bounded fixed points (`LetFix` / `CallLoop` / `Fixpoint`).
//! Straight-line `if`/`else` blocks with no branches and no live-out local mutations
//! stay in direct style.

use std::collections::{BTreeSet, HashMap, HashSet};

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
                            || {
                                TranspileError::InvalidIr(format!(
                                    "unknown export func {}",
                                    export.index
                                ))
                            },
                        )?;
                        if !ctx.names.functions.contains_key(&export.index) {
                            entry.name = export.name.to_string();
                        }
                        ctx.exports
                            .push((export.name.to_string(), entry.name.clone()));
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

    if code_bodies.len() != ctx.local_func_indices.len() {
        return Err(TranspileError::InvalidIr(
            "code section count does not match function section count".to_string(),
        ));
    }

    let mut functions = Vec::with_capacity(code_bodies.len());
    for (body, func_idx) in code_bodies
        .into_iter()
        .zip(ctx.local_func_indices.iter().copied())
    {
        let func = lift_function(func_idx, body, &ctx)?;
        functions.push(func);
    }

    propagate_effects(&mut functions);
    detect_recursion(&mut functions);
    propagate_fuel(&mut functions);
    propagate_traps(&mut functions);
    lower_traps(&mut functions);

    let module = Module {
        structs: ctx.structs,
        effects: ctx.effects,
        functions,
        exports: ctx.exports,
    };
    crate::check::validate_module(&module)?;
    Ok(module)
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

// ---------------------------------------------------------------------------
// Pass 1: Parse flat Wasm operators into a structured statement tree.
// ---------------------------------------------------------------------------

enum Stmt<'a> {
    Op(Operator<'a>),
    BrTable {
        targets: Vec<u32>,
        default: u32,
    },
    Block {
        result_ty: Ty,
        body: Vec<Stmt<'a>>,
    },
    Loop {
        result_ty: Ty,
        body: Vec<Stmt<'a>>,
    },
    If {
        result_ty: Ty,
        then_body: Vec<Stmt<'a>>,
        else_body: Vec<Stmt<'a>>,
    },
}

enum OpenBlock<'a> {
    Func {
        stmts: Vec<Stmt<'a>>,
    },
    Block {
        result_ty: Ty,
        stmts: Vec<Stmt<'a>>,
    },
    Loop {
        result_ty: Ty,
        stmts: Vec<Stmt<'a>>,
    },
    If {
        result_ty: Ty,
        then_stmts: Vec<Stmt<'a>>,
        else_stmts: Option<Vec<Stmt<'a>>>,
    },
}

impl<'a> OpenBlock<'a> {
    fn current_stmts_mut(&mut self) -> &mut Vec<Stmt<'a>> {
        match self {
            Self::Func { stmts } | Self::Block { stmts, .. } | Self::Loop { stmts, .. } => stmts,
            Self::If {
                then_stmts,
                else_stmts: None,
                ..
            } => then_stmts,
            Self::If {
                else_stmts: Some(stmts),
                ..
            } => stmts,
        }
    }
}

fn parse_stmts<'a>(
    body: &wasmparser::FunctionBody<'a>,
    ctx: &ModuleContext,
) -> Result<Vec<Stmt<'a>>, TranspileError> {
    let mut stack = vec![OpenBlock::Func { stmts: Vec::new() }];
    let mut ops = body.get_operators_reader()?;

    while !ops.eof() {
        let op = ops.read()?;
        match op {
            Operator::Block { blockty } => {
                let result_ty = lift_block_type(blockty, ctx)?;
                stack.push(OpenBlock::Block {
                    result_ty,
                    stmts: Vec::new(),
                });
            }
            Operator::If { blockty } => {
                let result_ty = lift_block_type(blockty, ctx)?;
                stack.push(OpenBlock::If {
                    result_ty,
                    then_stmts: Vec::new(),
                    else_stmts: None,
                });
            }
            Operator::Loop { blockty } => {
                let result_ty = lift_block_type(blockty, ctx)?;
                stack.push(OpenBlock::Loop {
                    result_ty,
                    stmts: Vec::new(),
                });
            }
            Operator::Else => match stack.last_mut() {
                Some(OpenBlock::If { else_stmts, .. }) if else_stmts.is_none() => {
                    *else_stmts = Some(Vec::new());
                }
                _ => {
                    return Err(TranspileError::InvalidIr(
                        "unexpected else outside if block".to_string(),
                    ));
                }
            },
            Operator::End => {
                let closed = stack
                    .pop()
                    .ok_or_else(|| TranspileError::InvalidIr("unmatched end".to_string()))?;
                match closed {
                    OpenBlock::Func { stmts } => return Ok(stmts),
                    OpenBlock::Block { result_ty, stmts } => {
                        let parent = stack.last_mut().ok_or_else(|| {
                            TranspileError::InvalidIr("empty block stack".to_string())
                        })?;
                        parent.current_stmts_mut().push(Stmt::Block {
                            result_ty,
                            body: stmts,
                        });
                    }
                    OpenBlock::Loop { result_ty, stmts } => {
                        let parent = stack.last_mut().ok_or_else(|| {
                            TranspileError::InvalidIr("empty block stack".to_string())
                        })?;
                        parent.current_stmts_mut().push(Stmt::Loop {
                            result_ty,
                            body: stmts,
                        });
                    }
                    OpenBlock::If {
                        result_ty,
                        then_stmts,
                        else_stmts,
                    } => {
                        let parent = stack.last_mut().ok_or_else(|| {
                            TranspileError::InvalidIr("empty block stack".to_string())
                        })?;
                        parent.current_stmts_mut().push(Stmt::If {
                            result_ty,
                            then_body: then_stmts,
                            else_body: else_stmts.unwrap_or_default(),
                        });
                    }
                }
            }
            Operator::BrTable { targets } => {
                let mut case_depths = Vec::new();
                for t in targets.targets() {
                    case_depths.push(t?);
                }
                let default = targets.default();
                let parent = stack
                    .last_mut()
                    .ok_or_else(|| TranspileError::InvalidIr("empty block stack".to_string()))?;
                parent.current_stmts_mut().push(Stmt::BrTable {
                    targets: case_depths,
                    default,
                });
            }
            other => {
                let parent = stack
                    .last_mut()
                    .ok_or_else(|| TranspileError::InvalidIr("empty block stack".to_string()))?;
                parent.current_stmts_mut().push(Stmt::Op(other));
            }
        }
    }

    Err(TranspileError::InvalidIr(
        "unexpected end of function body".to_string(),
    ))
}

fn stmts_have_branch(stmts: &[Stmt<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::BrTable { .. } => return true,
            Stmt::Op(Operator::Br { .. } | Operator::BrIf { .. } | Operator::Return) => {
                return true;
            }
            Stmt::Op(_) => {}
            Stmt::Block { body, .. } | Stmt::Loop { body, .. } => {
                if stmts_have_branch(body) {
                    return true;
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_branch(then_body) || stmts_have_branch(else_body) {
                    return true;
                }
            }
        }
    }
    false
}

fn stmts_have_loop(stmts: &[Stmt<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Loop { .. } => return true,
            Stmt::Block { body, .. } => {
                if stmts_have_loop(body) {
                    return true;
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_loop(then_body) || stmts_have_loop(else_body) {
                    return true;
                }
            }
            Stmt::Op(_) | Stmt::BrTable { .. } => {}
        }
    }
    false
}

fn collect_local_writes(stmts: &[Stmt<'_>], out: &mut BTreeSet<u32>) {
    for stmt in stmts {
        match stmt {
            Stmt::Op(
                Operator::LocalSet { local_index } | Operator::LocalTee { local_index },
            ) => {
                out.insert(*local_index);
            }
            Stmt::Op(_) | Stmt::BrTable { .. } => {}
            Stmt::Block { body, .. } | Stmt::Loop { body, .. } => collect_local_writes(body, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_writes(then_body, out);
                collect_local_writes(else_body, out);
            }
        }
    }
}

fn collect_local_reads(stmts: &[Stmt<'_>], out: &mut HashSet<u32>) {
    for stmt in stmts {
        match stmt {
            Stmt::Op(Operator::LocalGet { local_index }) => {
                out.insert(*local_index);
            }
            Stmt::Op(_) | Stmt::BrTable { .. } => {}
            Stmt::Block { body, .. } | Stmt::Loop { body, .. } => collect_local_reads(body, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_reads(then_body, out);
                collect_local_reads(else_body, out);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Recursive join-point CPS lifter over structured statements.
// ---------------------------------------------------------------------------

struct ContinuationSetup {
    name: String,
    params: Vec<(String, Ty)>,
    rest_state: LiftState,
}

#[derive(Clone)]
struct LiftState {
    stack: Vec<(Expr, Ty)>,
    locals: Vec<(Expr, Ty)>,
}

#[derive(Clone)]
enum BranchTarget {
    Return {
        result_ty: Ty,
    },
    Cont {
        name: String,
        result_ty: Ty,
        mutated_locals: Vec<u32>,
    },
    Loop {
        name: String,
        carried_locals: Vec<u32>,
    },
}

impl BranchTarget {
    fn branch_result_ty(&self) -> &Ty {
        match self {
            Self::Return { result_ty } | Self::Cont { result_ty, .. } => result_ty,
            Self::Loop { .. } => &Ty::Unit,
        }
    }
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
            Ty::Bool | Ty::Unit | Ty::Struct(_) => Expr::Unit,
        };
        for _ in 0..count {
            locals.push((default.clone(), ty.clone()));
        }
    }

    let stmts = parse_stmts(&body, ctx)?;
    let mut lifter = FuncLifter {
        func_idx,
        func_ret_ty: entry.sig.result.clone(),
        ctx,
        fresh_counter: 0,
        uses_effects: false,
        can_trap: false,
        uses_fuel: false,
    };

    let init_state = LiftState {
        stack: Vec::new(),
        locals,
    };
    let ret_target = BranchTarget::Return {
        result_ty: entry.sig.result.clone(),
    };
    let targets = vec![ret_target.clone()];
    let outer_reads = HashSet::new();
    let body_expr = lifter.lift_stmts(&stmts, init_state, &targets, &ret_target, &outer_reads)?;

    Ok(FuncDef {
        name: entry.name.clone(),
        params,
        result: entry.sig.result.clone(),
        uses_effects: lifter.uses_effects,
        can_trap: lifter.can_trap,
        uses_fuel: lifter.uses_fuel,
        is_recursive: false,
        body: body_expr,
    })
}

struct FuncLifter<'a> {
    func_idx: u32,
    func_ret_ty: Ty,
    ctx: &'a ModuleContext,
    fresh_counter: usize,
    uses_effects: bool,
    can_trap: bool,
    uses_fuel: bool,
}

impl FuncLifter<'_> {
    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        format!("{prefix}_{id}")
    }

    fn local_base_name(&self, local_index: u32) -> String {
        self.ctx
            .names
            .locals
            .get(&(self.func_idx, local_index))
            .cloned()
            .unwrap_or_else(|| format!("l{local_index}"))
    }

    fn bind_if_nontrivial(
        &mut self,
        expr: Expr,
        ty: Ty,
        prefix: &str,
        binds: &mut Vec<(String, Ty, Expr)>,
    ) -> Expr {
        if is_trivial(&expr) {
            expr
        } else {
            let name = self.fresh(prefix);
            binds.push((name.clone(), ty, expr));
            Expr::Var(name)
        }
    }

    fn bind_stack_nontrivial(
        &mut self,
        stack: &mut [(Expr, Ty)],
        binds: &mut Vec<(String, Ty, Expr)>,
    ) {
        for (expr, ty) in stack.iter_mut() {
            if !is_trivial(expr) {
                let name = self.fresh("_s");
                let old = std::mem::replace(expr, Expr::Var(name.clone()));
                binds.push((name, ty.clone(), old));
            }
        }
    }

    fn resolve_target(
        targets: &[BranchTarget],
        relative_depth: u32,
    ) -> Result<&BranchTarget, TranspileError> {
        let idx = targets
            .len()
            .checked_sub(1)
            .and_then(|top| top.checked_sub(relative_depth as usize))
            .ok_or_else(|| {
                TranspileError::InvalidIr(format!(
                    "branch depth {relative_depth} exceeds target stack ({})",
                    targets.len()
                ))
            })?;
        Ok(&targets[idx])
    }

    fn emit_jump(target: &BranchTarget, value: Option<Expr>, locals: &[(Expr, Ty)]) -> Expr {
        match target {
            BranchTarget::Return { result_ty } => {
                if matches!(result_ty, Ty::Unit) {
                    Expr::Unit
                } else {
                    value.unwrap_or(Expr::Unit)
                }
            }
            BranchTarget::Cont {
                name,
                result_ty,
                mutated_locals,
            } => {
                let mut args = Vec::new();
                if !matches!(result_ty, Ty::Unit)
                    && let Some(v) = value
                {
                    args.push(v);
                }
                for &l_idx in mutated_locals {
                    if let Some((expr, _)) = locals.get(l_idx as usize) {
                        args.push(expr.clone());
                    }
                }
                if args.is_empty() {
                    args.push(Expr::Unit);
                }
                Expr::CallCont {
                    cont: name.clone(),
                    args,
                }
            }
            BranchTarget::Loop {
                name,
                carried_locals,
            } => {
                let mut args = Vec::new();
                for &l_idx in carried_locals {
                    if let Some((expr, _)) = locals.get(l_idx as usize) {
                        args.push(expr.clone());
                    }
                }
                if args.is_empty() {
                    args.push(Expr::Unit);
                }
                Expr::CallLoop {
                    loop_name: name.clone(),
                    args,
                }
            }
        }
    }

    fn lift_stmts(
        &mut self,
        stmts: &[Stmt<'_>],
        mut state: LiftState,
        targets: &[BranchTarget],
        fallthrough: &BranchTarget,
        outer_reads: &HashSet<u32>,
    ) -> Result<Expr, TranspileError> {
        let mut binds: Vec<(String, Ty, Expr)> = Vec::new();
        let mut idx = 0;

        while idx < stmts.len() {
            let stmt = &stmts[idx];
            let rest = &stmts[idx + 1..];

            match stmt {
                Stmt::Block { result_ty, body } => {
                    let expr = self.lift_block(
                        result_ty,
                        body,
                        rest,
                        state,
                        targets,
                        fallthrough,
                        outer_reads,
                    )?;
                    return Ok(fold_bindings(binds, expr));
                }
                Stmt::Loop { result_ty, body } => {
                    let expr = self.lift_loop(
                        result_ty,
                        body,
                        rest,
                        state,
                        targets,
                        fallthrough,
                        outer_reads,
                    )?;
                    return Ok(fold_bindings(binds, expr));
                }
                Stmt::If {
                    result_ty,
                    then_body,
                    else_body,
                } => {
                    let (cond, _) = pop_val(&mut state.stack)?;

                    // Check whether we can stay in clean direct style (no branches, no loops, no live-out mutations).
                    let mut live_reads = outer_reads.clone();
                    collect_local_reads(rest, &mut live_reads);
                    let mut writes = BTreeSet::new();
                    collect_local_writes(then_body, &mut writes);
                    collect_local_writes(else_body, &mut writes);
                    let mutates_live = writes.iter().any(|l| live_reads.contains(l));

                    if !stmts_have_branch(then_body)
                        && !stmts_have_branch(else_body)
                        && !stmts_have_loop(then_body)
                        && !stmts_have_loop(else_body)
                        && !mutates_live
                    {
                        let then_expr = self.lift_direct_branch(then_body, result_ty, &state.locals)?;
                        let else_expr = self.lift_direct_branch(else_body, result_ty, &state.locals)?;
                        let if_expr = Expr::If {
                            cond: Box::new(cond),
                            then_branch: Box::new(then_expr),
                            else_branch: Box::new(else_expr),
                            result_ty: result_ty.clone(),
                        };
                        if !matches!(result_ty, Ty::Unit) {
                            state.stack.push((if_expr, result_ty.clone()));
                        }
                        idx += 1;
                        continue;
                    }

                    // CPS join-point path for branching, looping, or live-out local-mutating `if`.
                    let expr = self.lift_if_cps(
                        cond,
                        result_ty,
                        then_body,
                        else_body,
                        rest,
                        state,
                        targets,
                        fallthrough,
                        outer_reads,
                        writes,
                        &live_reads,
                        &mut binds,
                    )?;
                    return Ok(fold_bindings(binds, expr));
                }
                Stmt::BrTable {
                    targets: case_depths,
                    default,
                } => {
                    let (scrutinee, scrutinee_ty) = pop_val(&mut state.stack)?;
                    let default_target = Self::resolve_target(targets, *default)?;
                    let branch_val = if matches!(default_target.branch_result_ty(), Ty::Unit) {
                        None
                    } else {
                        let (v, vty) = pop_val(&mut state.stack)?;
                        let v_bound = self.bind_if_nontrivial(v, vty, "_bv", &mut binds);
                        Some(v_bound)
                    };
                    let mut cases = Vec::with_capacity(case_depths.len());
                    for &d in case_depths {
                        let t = Self::resolve_target(targets, d)?;
                        cases.push(Self::emit_jump(t, branch_val.clone(), &state.locals));
                    }
                    let default_expr =
                        Self::emit_jump(default_target, branch_val, &state.locals);
                    let expr = if cases.is_empty() {
                        if !is_trivial(&scrutinee) {
                            let drop_name = self.fresh("_drop");
                            binds.push((drop_name, scrutinee_ty, scrutinee));
                        }
                        default_expr
                    } else {
                        Expr::Switch {
                            scrutinee: Box::new(scrutinee),
                            cases,
                            default: Box::new(default_expr),
                            result_ty: self.func_ret_ty.clone(),
                        }
                    };
                    return Ok(fold_bindings(binds, expr));
                }
                Stmt::Op(op) => match op {
                    Operator::Unreachable => {
                        self.can_trap = true;
                        return Ok(fold_bindings(
                            binds,
                            Expr::Trap {
                                kind: TrapKind::Unreachable,
                                ty: self.func_ret_ty.clone(),
                            },
                        ));
                    }
                    Operator::Return => {
                        let ret_target = &targets[0];
                        let val = if matches!(ret_target.branch_result_ty(), Ty::Unit) {
                            None
                        } else {
                            Some(pop_val(&mut state.stack)?.0)
                        };
                        return Ok(fold_bindings(
                            binds,
                            Self::emit_jump(ret_target, val, &state.locals),
                        ));
                    }
                    Operator::Br { relative_depth } => {
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let val = if matches!(target.branch_result_ty(), Ty::Unit) {
                            None
                        } else {
                            Some(pop_val(&mut state.stack)?.0)
                        };
                        return Ok(fold_bindings(
                            binds,
                            Self::emit_jump(target, val, &state.locals),
                        ));
                    }
                    Operator::BrIf { relative_depth } => {
                        let (cond, _) = pop_val(&mut state.stack)?;
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let branch_val = if matches!(target.branch_result_ty(), Ty::Unit) {
                            None
                        } else {
                            let (v, vty) = pop_val(&mut state.stack)?;
                            let v_bound = self.bind_if_nontrivial(v, vty.clone(), "_bv", &mut binds);
                            state.stack.push((v_bound.clone(), vty));
                            Some(v_bound)
                        };
                        let then_expr = Self::emit_jump(target, branch_val, &state.locals);
                        let else_expr =
                            self.lift_stmts(rest, state, targets, fallthrough, outer_reads)?;
                        let if_expr = Expr::If {
                            cond: Box::new(cond),
                            then_branch: Box::new(then_expr),
                            else_branch: Box::new(else_expr),
                            result_ty: self.func_ret_ty.clone(),
                        };
                        return Ok(fold_bindings(binds, if_expr));
                    }
                    other => {
                        self.step_simple_op(other, &mut state, &mut binds)?;
                    }
                },
            }

            idx += 1;
        }

        // Implicit fallthrough at end of slice jumps to `fallthrough`.
        let val = if matches!(fallthrough.branch_result_ty(), Ty::Unit) {
            None
        } else {
            Some(pop_val(&mut state.stack)?.0)
        };
        Ok(fold_bindings(
            binds,
            Self::emit_jump(fallthrough, val, &state.locals),
        ))
    }

    fn lift_direct_branch(
        &mut self,
        stmts: &[Stmt<'_>],
        result_ty: &Ty,
        locals: &[(Expr, Ty)],
    ) -> Result<Expr, TranspileError> {
        let state = LiftState {
            stack: Vec::new(),
            locals: locals.to_vec(),
        };
        let ret_target = BranchTarget::Return {
            result_ty: result_ty.clone(),
        };
        let targets = vec![ret_target.clone()];
        let saved_ret_ty = std::mem::replace(&mut self.func_ret_ty, result_ty.clone());
        let outer_reads = HashSet::new();
        let res = self.lift_stmts(stmts, state, &targets, &ret_target, &outer_reads);
        self.func_ret_ty = saved_ret_ty;
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_block(
        &mut self,
        result_ty: &Ty,
        body: &[Stmt<'_>],
        rest: &[Stmt<'_>],
        mut state: LiftState,
        targets: &[BranchTarget],
        fallthrough: &BranchTarget,
        outer_reads: &HashSet<u32>,
    ) -> Result<Expr, TranspileError> {
        let mut pre_binds = Vec::new();
        self.bind_stack_nontrivial(&mut state.stack, &mut pre_binds);

        let mut live_reads = outer_reads.clone();
        collect_local_reads(rest, &mut live_reads);
        let mut writes = BTreeSet::new();
        collect_local_writes(body, &mut writes);
        let live_mutated: Vec<u32> = writes
            .into_iter()
            .filter(|l| live_reads.contains(l))
            .collect();

        // Tail-position optimization: alias fallthrough target directly when nothing follows.
        if rest.is_empty()
            && state.stack.is_empty()
            && live_mutated.is_empty()
            && fallthrough.branch_result_ty() == result_ty
        {
            let inner_state = LiftState {
                stack: Vec::new(),
                locals: state.locals,
            };
            let mut inner_targets = targets.to_vec();
            inner_targets.push(fallthrough.clone());
            let expr =
                self.lift_stmts(body, inner_state, &inner_targets, fallthrough, &live_reads)?;
            return Ok(fold_bindings(pre_binds, expr));
        }

        let cont = self.make_continuation(result_ty, &live_mutated, &state)?;
        let cont_body =
            self.lift_stmts(rest, cont.rest_state, targets, fallthrough, outer_reads)?;

        let cont_target = BranchTarget::Cont {
            name: cont.name.clone(),
            result_ty: result_ty.clone(),
            mutated_locals: live_mutated,
        };
        let mut inner_targets = targets.to_vec();
        inner_targets.push(cont_target.clone());
        let inner_state = LiftState {
            stack: Vec::new(),
            locals: state.locals,
        };
        let lifted_body =
            self.lift_stmts(body, inner_state, &inner_targets, &cont_target, &live_reads)?;

        let expr = finalize_cont(
            cont.name,
            cont.params,
            self.func_ret_ty.clone(),
            cont_body,
            lifted_body,
        );
        Ok(fold_bindings(pre_binds, expr))
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_loop(
        &mut self,
        result_ty: &Ty,
        body: &[Stmt<'_>],
        rest: &[Stmt<'_>],
        mut state: LiftState,
        targets: &[BranchTarget],
        fallthrough: &BranchTarget,
        outer_reads: &HashSet<u32>,
    ) -> Result<Expr, TranspileError> {
        self.uses_fuel = true;
        self.can_trap = true;

        let mut pre_binds = Vec::new();
        self.bind_stack_nontrivial(&mut state.stack, &mut pre_binds);

        let mut live_reads = outer_reads.clone();
        collect_local_reads(rest, &mut live_reads);
        let mut body_reads = HashSet::new();
        collect_local_reads(body, &mut body_reads);
        let mut writes = BTreeSet::new();
        collect_local_writes(body, &mut writes);

        let live_mutated: Vec<u32> = writes
            .iter()
            .copied()
            .filter(|l| live_reads.contains(l))
            .collect();
        let carried_locals: Vec<u32> = writes
            .into_iter()
            .filter(|l| body_reads.contains(l) || live_reads.contains(l))
            .collect();

        // Build post-loop continuation (or alias `fallthrough` directly in tail position).
        let (exit_cont, exit_target) = if rest.is_empty()
            && state.stack.is_empty()
            && live_mutated.is_empty()
            && fallthrough.branch_result_ty() == result_ty
        {
            (None, fallthrough.clone())
        } else {
            let cont = self.make_continuation(result_ty, &live_mutated, &state)?;
            let cont_body =
                self.lift_stmts(rest, cont.rest_state, targets, fallthrough, outer_reads)?;
            let target = BranchTarget::Cont {
                name: cont.name.clone(),
                result_ty: result_ty.clone(),
                mutated_locals: live_mutated,
            };
            (Some((cont.name, cont.params, cont_body)), target)
        };

        let loop_name = self.fresh("loop");
        let fuel_param = self.fresh("fuel");

        let mut loop_params = Vec::with_capacity(carried_locals.len().max(1));
        let mut init_args = Vec::with_capacity(carried_locals.len().max(1));
        let mut loop_locals = state.locals.clone();

        for &l_idx in &carried_locals {
            let (init_expr, lty) = state
                .locals
                .get(l_idx as usize)
                .cloned()
                .ok_or_else(|| TranspileError::InvalidIr(format!("unknown local {l_idx}")))?;
            let base = self.local_base_name(l_idx);
            let p_name = self.fresh(&base);
            loop_params.push((p_name.clone(), lty.clone()));
            init_args.push(init_expr);
            loop_locals[l_idx as usize] = (Expr::Var(p_name), lty);
        }
        if loop_params.is_empty() {
            loop_params.push(("_u".to_string(), Ty::Unit));
            init_args.push(Expr::Unit);
        }

        let loop_target = BranchTarget::Loop {
            name: loop_name.clone(),
            carried_locals,
        };
        let mut inner_targets = targets.to_vec();
        inner_targets.push(loop_target);
        let loop_state = LiftState {
            stack: Vec::new(),
            locals: loop_locals,
        };
        let mut inner_reads = live_reads;
        inner_reads.extend(body_reads);
        let loop_body =
            self.lift_stmts(body, loop_state, &inner_targets, &exit_target, &inner_reads)?;

        let let_fix = Expr::LetFix {
            name: loop_name.clone(),
            fuel_param,
            params: loop_params,
            ret_ty: self.func_ret_ty.clone(),
            loop_body: Box::new(loop_body),
            body: Box::new(Expr::CallLoop {
                loop_name,
                args: init_args,
            }),
        };

        let expr = match exit_cont {
            None => let_fix,
            Some((k_name, k_params, k_body)) => {
                finalize_cont(k_name, k_params, self.func_ret_ty.clone(), k_body, let_fix)
            }
        };
        Ok(fold_bindings(pre_binds, expr))
    }

    #[allow(clippy::too_many_arguments)]
    fn lift_if_cps(
        &mut self,
        cond: Expr,
        result_ty: &Ty,
        then_body: &[Stmt<'_>],
        else_body: &[Stmt<'_>],
        rest: &[Stmt<'_>],
        mut state: LiftState,
        targets: &[BranchTarget],
        fallthrough: &BranchTarget,
        outer_reads: &HashSet<u32>,
        writes: BTreeSet<u32>,
        live_reads: &HashSet<u32>,
        pre_binds: &mut Vec<(String, Ty, Expr)>,
    ) -> Result<Expr, TranspileError> {
        self.bind_stack_nontrivial(&mut state.stack, pre_binds);

        let live_mutated: Vec<u32> = writes
            .into_iter()
            .filter(|l| live_reads.contains(l))
            .collect();

        let cont = self.make_continuation(result_ty, &live_mutated, &state)?;
        let cont_body =
            self.lift_stmts(rest, cont.rest_state, targets, fallthrough, outer_reads)?;

        let cont_target = BranchTarget::Cont {
            name: cont.name.clone(),
            result_ty: result_ty.clone(),
            mutated_locals: live_mutated,
        };
        let mut inner_targets = targets.to_vec();
        inner_targets.push(cont_target.clone());
        let then_state = LiftState {
            stack: Vec::new(),
            locals: state.locals.clone(),
        };
        let else_state = LiftState {
            stack: Vec::new(),
            locals: state.locals,
        };
        let then_expr =
            self.lift_stmts(then_body, then_state, &inner_targets, &cont_target, live_reads)?;
        let else_expr =
            self.lift_stmts(else_body, else_state, &inner_targets, &cont_target, live_reads)?;

        let if_expr = Expr::If {
            cond: Box::new(cond),
            then_branch: Box::new(then_expr),
            else_branch: Box::new(else_expr),
            result_ty: self.func_ret_ty.clone(),
        };
        Ok(finalize_cont(
            cont.name,
            cont.params,
            self.func_ret_ty.clone(),
            cont_body,
            if_expr,
        ))
    }

    fn make_continuation(
        &mut self,
        result_ty: &Ty,
        live_mutated: &[u32],
        state: &LiftState,
    ) -> Result<ContinuationSetup, TranspileError> {
        let k_name = self.fresh("k");
        let mut k_params = Vec::new();
        let mut rest_stack = state.stack.clone();
        let mut rest_locals = state.locals.clone();

        if !matches!(result_ty, Ty::Unit) {
            let r_name = self.fresh("_r");
            k_params.push((r_name.clone(), result_ty.clone()));
            rest_stack.push((Expr::Var(r_name), result_ty.clone()));
        }
        for &l_idx in live_mutated {
            let (_, lty) = state
                .locals
                .get(l_idx as usize)
                .cloned()
                .ok_or_else(|| TranspileError::InvalidIr(format!("unknown local {l_idx}")))?;
            let base = self.local_base_name(l_idx);
            let m_name = self.fresh(&base);
            k_params.push((m_name.clone(), lty.clone()));
            rest_locals[l_idx as usize] = (Expr::Var(m_name), lty);
        }
        if k_params.is_empty() {
            k_params.push(("_u".to_string(), Ty::Unit));
        }

        Ok(ContinuationSetup {
            name: k_name,
            params: k_params,
            rest_state: LiftState {
                stack: rest_stack,
                locals: rest_locals,
            },
        })
    }

    fn step_simple_op(
        &mut self,
        op: &Operator<'_>,
        state: &mut LiftState,
        binds: &mut Vec<(String, Ty, Expr)>,
    ) -> Result<(), TranspileError> {
        match op {
            Operator::Nop => {}
            Operator::Drop => {
                let (expr, ty) = pop_val(&mut state.stack)?;
                if let Expr::Var(ref name) = expr {
                    if let Some(last) = binds.last_mut()
                        && last.0 == *name
                        && !last.0.starts_with('_')
                    {
                        last.0 = format!("_{name}");
                    }
                } else if !is_trivial(&expr) {
                    let name = self.fresh("_drop");
                    binds.push((name, ty, expr));
                }
            }
            Operator::LocalGet { local_index } => {
                let val = state
                    .locals
                    .get(*local_index as usize)
                    .cloned()
                    .ok_or_else(|| {
                        TranspileError::InvalidIr(format!("unknown local {local_index}"))
                    })?;
                state.stack.push(val);
            }
            Operator::LocalSet { local_index } => {
                let (expr, ty) = pop_val(&mut state.stack)?;
                let base = self.local_base_name(*local_index);
                let bound = self.bind_if_nontrivial(expr, ty.clone(), &base, binds);
                let slot = state.locals.get_mut(*local_index as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!("unknown local {local_index}"))
                })?;
                *slot = (bound, ty);
            }
            Operator::LocalTee { local_index } => {
                let (expr, ty) = pop_val(&mut state.stack)?;
                let base = self.local_base_name(*local_index);
                let bound = self.bind_if_nontrivial(expr, ty.clone(), &base, binds);
                let slot = state.locals.get_mut(*local_index as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!("unknown local {local_index}"))
                })?;
                *slot = (bound.clone(), ty.clone());
                state.stack.push((bound, ty));
            }
            Operator::I32Const { value } => {
                state.stack.push((
                    Expr::IntLit {
                        width: IntWidth::I32,
                        value: i64::from(*value),
                    },
                    Ty::I32,
                ));
            }
            Operator::I64Const { value } => {
                state.stack.push((
                    Expr::IntLit {
                        width: IntWidth::I64,
                        value: *value,
                    },
                    Ty::I64,
                ));
            }
            Operator::I32Add => push_binop(&mut state.stack, BinOp::Add, IntWidth::I32)?,
            Operator::I32Sub => push_binop(&mut state.stack, BinOp::Sub, IntWidth::I32)?,
            Operator::I32Mul => push_binop(&mut state.stack, BinOp::Mul, IntWidth::I32)?,
            Operator::I32DivS => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::DivS, IntWidth::I32)?;
            }
            Operator::I32DivU => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::DivU, IntWidth::I32)?;
            }
            Operator::I32RemS => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::RemS, IntWidth::I32)?;
            }
            Operator::I32RemU => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::RemU, IntWidth::I32)?;
            }
            Operator::I32And => push_binop(&mut state.stack, BinOp::And, IntWidth::I32)?,
            Operator::I32Or => push_binop(&mut state.stack, BinOp::Or, IntWidth::I32)?,
            Operator::I32Xor => push_binop(&mut state.stack, BinOp::Xor, IntWidth::I32)?,
            Operator::I32Shl => push_binop(&mut state.stack, BinOp::Shl, IntWidth::I32)?,
            Operator::I32ShrS => push_binop(&mut state.stack, BinOp::ShrS, IntWidth::I32)?,
            Operator::I32ShrU => push_binop(&mut state.stack, BinOp::ShrU, IntWidth::I32)?,
            Operator::I32Rotl => push_binop(&mut state.stack, BinOp::Rotl, IntWidth::I32)?,
            Operator::I32Rotr => push_binop(&mut state.stack, BinOp::Rotr, IntWidth::I32)?,
            Operator::I32Eq => push_binop(&mut state.stack, BinOp::Eq, IntWidth::I32)?,
            Operator::I32Ne => push_binop(&mut state.stack, BinOp::Ne, IntWidth::I32)?,
            Operator::I32LtS => push_binop(&mut state.stack, BinOp::LtS, IntWidth::I32)?,
            Operator::I32LeS => push_binop(&mut state.stack, BinOp::LeS, IntWidth::I32)?,
            Operator::I32GtS => push_binop(&mut state.stack, BinOp::GtS, IntWidth::I32)?,
            Operator::I32GeS => push_binop(&mut state.stack, BinOp::GeS, IntWidth::I32)?,
            Operator::I32LtU => push_binop(&mut state.stack, BinOp::LtU, IntWidth::I32)?,
            Operator::I32LeU => push_binop(&mut state.stack, BinOp::LeU, IntWidth::I32)?,
            Operator::I32GtU => push_binop(&mut state.stack, BinOp::GtU, IntWidth::I32)?,
            Operator::I32GeU => push_binop(&mut state.stack, BinOp::GeU, IntWidth::I32)?,
            Operator::I32Eqz => push_unop(&mut state.stack, UnOp::Eqz(IntWidth::I32))?,
            Operator::I32Clz => push_unop(&mut state.stack, UnOp::Clz(IntWidth::I32))?,
            Operator::I32Ctz => push_unop(&mut state.stack, UnOp::Ctz(IntWidth::I32))?,
            Operator::I32Popcnt => push_unop(&mut state.stack, UnOp::Popcnt(IntWidth::I32))?,

            Operator::I64Add => push_binop(&mut state.stack, BinOp::Add, IntWidth::I64)?,
            Operator::I64Sub => push_binop(&mut state.stack, BinOp::Sub, IntWidth::I64)?,
            Operator::I64Mul => push_binop(&mut state.stack, BinOp::Mul, IntWidth::I64)?,
            Operator::I64DivS => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::DivS, IntWidth::I64)?;
            }
            Operator::I64DivU => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::DivU, IntWidth::I64)?;
            }
            Operator::I64RemS => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::RemS, IntWidth::I64)?;
            }
            Operator::I64RemU => {
                self.can_trap = true;
                push_binop(&mut state.stack, BinOp::RemU, IntWidth::I64)?;
            }
            Operator::I64And => push_binop(&mut state.stack, BinOp::And, IntWidth::I64)?,
            Operator::I64Or => push_binop(&mut state.stack, BinOp::Or, IntWidth::I64)?,
            Operator::I64Xor => push_binop(&mut state.stack, BinOp::Xor, IntWidth::I64)?,
            Operator::I64Shl => push_binop(&mut state.stack, BinOp::Shl, IntWidth::I64)?,
            Operator::I64ShrS => push_binop(&mut state.stack, BinOp::ShrS, IntWidth::I64)?,
            Operator::I64ShrU => push_binop(&mut state.stack, BinOp::ShrU, IntWidth::I64)?,
            Operator::I64Rotl => push_binop(&mut state.stack, BinOp::Rotl, IntWidth::I64)?,
            Operator::I64Rotr => push_binop(&mut state.stack, BinOp::Rotr, IntWidth::I64)?,
            Operator::I64Eq => push_binop(&mut state.stack, BinOp::Eq, IntWidth::I64)?,
            Operator::I64Ne => push_binop(&mut state.stack, BinOp::Ne, IntWidth::I64)?,
            Operator::I64LtS => push_binop(&mut state.stack, BinOp::LtS, IntWidth::I64)?,
            Operator::I64LeS => push_binop(&mut state.stack, BinOp::LeS, IntWidth::I64)?,
            Operator::I64GtS => push_binop(&mut state.stack, BinOp::GtS, IntWidth::I64)?,
            Operator::I64GeS => push_binop(&mut state.stack, BinOp::GeS, IntWidth::I64)?,
            Operator::I64LtU => push_binop(&mut state.stack, BinOp::LtU, IntWidth::I64)?,
            Operator::I64LeU => push_binop(&mut state.stack, BinOp::LeU, IntWidth::I64)?,
            Operator::I64GtU => push_binop(&mut state.stack, BinOp::GtU, IntWidth::I64)?,
            Operator::I64GeU => push_binop(&mut state.stack, BinOp::GeU, IntWidth::I64)?,
            Operator::I64Eqz => push_unop(&mut state.stack, UnOp::Eqz(IntWidth::I64))?,
            Operator::I64Clz => push_unop(&mut state.stack, UnOp::Clz(IntWidth::I64))?,
            Operator::I64Ctz => push_unop(&mut state.stack, UnOp::Ctz(IntWidth::I64))?,
            Operator::I64Popcnt => push_unop(&mut state.stack, UnOp::Popcnt(IntWidth::I64))?,

            Operator::I32WrapI64 => push_unop(&mut state.stack, UnOp::WrapI64)?,
            Operator::I64ExtendI32S => push_unop(&mut state.stack, UnOp::ExtendI32S)?,
            Operator::I64ExtendI32U => push_unop(&mut state.stack, UnOp::ExtendI32U)?,
            Operator::I32Extend8S => push_unop(&mut state.stack, UnOp::Extend8S(IntWidth::I32))?,
            Operator::I32Extend16S => push_unop(&mut state.stack, UnOp::Extend16S(IntWidth::I32))?,
            Operator::I64Extend8S => push_unop(&mut state.stack, UnOp::Extend8S(IntWidth::I64))?,
            Operator::I64Extend16S => push_unop(&mut state.stack, UnOp::Extend16S(IntWidth::I64))?,
            Operator::I64Extend32S => push_unop(&mut state.stack, UnOp::Extend32S)?,

            Operator::Select | Operator::TypedSelect { .. } => {
                let (cond, _) = pop_val(&mut state.stack)?;
                let (else_branch, else_ty) = pop_val(&mut state.stack)?;
                let (then_branch, _) = pop_val(&mut state.stack)?;
                state.stack.push((
                    Expr::If {
                        cond: Box::new(cond),
                        then_branch: Box::new(then_branch),
                        else_branch: Box::new(else_branch),
                        result_ty: else_ty.clone(),
                    },
                    else_ty,
                ));
            }

            Operator::StructNew { struct_type_index } => {
                let sdef = self.ctx.struct_def(*struct_type_index)?;
                let mut fields = Vec::with_capacity(sdef.fields.len());
                for _ in 0..sdef.fields.len() {
                    fields.push(pop_val(&mut state.stack)?.0);
                }
                fields.reverse();
                state.stack.push((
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
                let sdef = self.ctx.struct_def(*struct_type_index)?;
                let fdef = sdef.fields.get(*field_index as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!(
                        "unknown field {field_index} on struct {}",
                        sdef.name
                    ))
                })?;
                let (target, _) = pop_val(&mut state.stack)?;
                state.stack.push((
                    Expr::StructGet {
                        struct_name: sdef.name.clone(),
                        field_name: fdef.name.clone(),
                        target: Box::new(target),
                    },
                    fdef.ty.clone(),
                ));
            }

            Operator::Call { function_index } => {
                let callee = self
                    .ctx
                    .all_funcs
                    .get(*function_index as usize)
                    .ok_or_else(|| {
                        TranspileError::InvalidIr(format!("unknown call target {function_index}"))
                    })?;
                let mut args = Vec::with_capacity(callee.sig.params.len());
                for _ in 0..callee.sig.params.len() {
                    args.push(pop_val(&mut state.stack)?.0);
                }
                args.reverse();
                let call_expr = match callee.kind {
                    FuncKind::Effect => {
                        self.uses_effects = true;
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
                    let name = self.fresh("_eff");
                    binds.push((name, Ty::Unit, call_expr));
                } else if callee.kind == FuncKind::Effect {
                    let name = self.fresh("res");
                    binds.push((name.clone(), callee.sig.result.clone(), call_expr));
                    state
                        .stack
                        .push((Expr::Var(name), callee.sig.result.clone()));
                } else {
                    state.stack.push((call_expr, callee.sig.result.clone()));
                }
            }

            other => {
                return Err(TranspileError::Unsupported {
                    feature: operator_category(other),
                    detail: format!("{other:?}"),
                });
            }
        }
        Ok(())
    }
}

/// Drops dead continuations, inlines single-use continuations, and emits `LetFun` otherwise.
fn finalize_cont(
    name: String,
    params: Vec<(String, Ty)>,
    ret_ty: Ty,
    cont_body: Expr,
    body: Expr,
) -> Expr {
    match count_cont_calls(&body, &name) {
        0 => body,
        1 => inline_single_cont(body, &name, &params, cont_body),
        _ => Expr::LetFun {
            name,
            params,
            ret_ty,
            fun_body: Box::new(cont_body),
            body: Box::new(body),
        },
    }
}

fn count_cont_calls(expr: &Expr, target: &str) -> usize {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } => 0,
        Expr::CallCont { cont, args } => {
            usize::from(cont == target)
                + args.iter().map(|a| count_cont_calls(a, target)).sum::<usize>()
        }
        Expr::Call { args, .. } | Expr::EffectCall { args, .. } => {
            args.iter().map(|a| count_cont_calls(a, target)).sum()
        }
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            count_cont_calls(value, target) + count_cont_calls(body, target)
        }
        Expr::LetFun { fun_body, body, .. } => {
            count_cont_calls(fun_body, target) + count_cont_calls(body, target)
        }
        Expr::LetFix {
            loop_body, body, ..
        } => count_cont_calls(loop_body, target) + count_cont_calls(body, target),
        Expr::CallLoop { args, .. } => args.iter().map(|a| count_cont_calls(a, target)).sum(),
        Expr::BinOp { lhs, rhs, .. } => {
            count_cont_calls(lhs, target) + count_cont_calls(rhs, target)
        }
        Expr::UnOp { operand, .. } | Expr::Ok(operand) => count_cont_calls(operand, target),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            count_cont_calls(cond, target)
                + count_cont_calls(then_branch, target)
                + count_cont_calls(else_branch, target)
        }
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            count_cont_calls(scrutinee, target)
                + cases
                    .iter()
                    .map(|c| count_cont_calls(c, target))
                    .sum::<usize>()
                + count_cont_calls(default, target)
        }
        Expr::StructNew { fields, .. } => {
            fields.iter().map(|f| count_cont_calls(f, target)).sum()
        }
        Expr::StructGet { target: t, .. } => count_cont_calls(t, target),
    }
}

fn inline_single_cont(
    expr: Expr,
    target: &str,
    params: &[(String, Ty)],
    cont_body: Expr,
) -> Expr {
    match expr {
        Expr::CallCont { cont, args } if cont == target => {
            let binds: Vec<(String, Ty, Expr)> = params
                .iter()
                .zip(args)
                .filter(|((_, ty), _)| !matches!(ty, Ty::Unit))
                .map(|((pname, pty), arg)| (pname.clone(), pty.clone(), arg))
                .collect();
            fold_bindings(binds, cont_body)
        }
        Expr::Let {
            name,
            ty,
            value,
            body,
        } => {
            if count_cont_calls(&value, target) == 1 {
                Expr::Let {
                    name,
                    ty,
                    value: Box::new(inline_single_cont(*value, target, params, cont_body)),
                    body,
                }
            } else {
                Expr::Let {
                    name,
                    ty,
                    value,
                    body: Box::new(inline_single_cont(*body, target, params, cont_body)),
                }
            }
        }
        Expr::LetFun {
            name,
            params: fp,
            ret_ty,
            fun_body,
            body,
        } => {
            if count_cont_calls(&fun_body, target) == 1 {
                Expr::LetFun {
                    name,
                    params: fp,
                    ret_ty,
                    fun_body: Box::new(inline_single_cont(*fun_body, target, params, cont_body)),
                    body,
                }
            } else {
                Expr::LetFun {
                    name,
                    params: fp,
                    ret_ty,
                    fun_body,
                    body: Box::new(inline_single_cont(*body, target, params, cont_body)),
                }
            }
        }
        Expr::LetFix {
            name,
            fuel_param,
            params: lp,
            ret_ty,
            loop_body,
            body,
        } => {
            if count_cont_calls(&loop_body, target) == 1 {
                Expr::LetFix {
                    name,
                    fuel_param,
                    params: lp,
                    ret_ty,
                    loop_body: Box::new(inline_single_cont(*loop_body, target, params, cont_body)),
                    body,
                }
            } else {
                Expr::LetFix {
                    name,
                    fuel_param,
                    params: lp,
                    ret_ty,
                    loop_body,
                    body: Box::new(inline_single_cont(*body, target, params, cont_body)),
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            result_ty,
        } => {
            if count_cont_calls(&then_branch, target) == 1 {
                Expr::If {
                    cond,
                    then_branch: Box::new(inline_single_cont(
                        *then_branch,
                        target,
                        params,
                        cont_body,
                    )),
                    else_branch,
                    result_ty,
                }
            } else {
                Expr::If {
                    cond,
                    then_branch,
                    else_branch: Box::new(inline_single_cont(
                        *else_branch,
                        target,
                        params,
                        cont_body,
                    )),
                    result_ty,
                }
            }
        }
        Expr::Switch {
            scrutinee,
            mut cases,
            default,
            result_ty,
        } => {
            if let Some(pos) = cases.iter().position(|c| count_cont_calls(c, target) == 1) {
                let c = std::mem::replace(&mut cases[pos], Expr::Unit);
                cases[pos] = inline_single_cont(c, target, params, cont_body);
                Expr::Switch {
                    scrutinee,
                    cases,
                    default,
                    result_ty,
                }
            } else {
                Expr::Switch {
                    scrutinee,
                    cases,
                    default: Box::new(inline_single_cont(*default, target, params, cont_body)),
                    result_ty,
                }
            }
        }
        other => other,
    }
}

fn pop_val(stack: &mut Vec<(Expr, Ty)>) -> Result<(Expr, Ty), TranspileError> {
    stack
        .pop()
        .ok_or_else(|| TranspileError::InvalidIr("value stack underflow".to_string()))
}

fn push_binop(
    stack: &mut Vec<(Expr, Ty)>,
    op: BinOp,
    width: IntWidth,
) -> Result<(), TranspileError> {
    let (rhs, _) = pop_val(stack)?;
    let (lhs, _) = pop_val(stack)?;
    let result_ty = op.result_ty(width);
    stack.push((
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

fn push_unop(stack: &mut Vec<(Expr, Ty)>, op: UnOp) -> Result<(), TranspileError> {
    let (operand, _) = pop_val(stack)?;
    let result_ty = op.result_ty();
    stack.push((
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

// ---------------------------------------------------------------------------
// Pass 3: Effect propagation, trap propagation, and monadic trap lowering.
// ---------------------------------------------------------------------------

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
        Expr::CallCont { args, .. } | Expr::CallLoop { args, .. } => {
            args.iter().any(|a| expr_calls_any(a, targets))
        }
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any(value, targets) || expr_calls_any(body, targets)
        }
        Expr::LetFun { fun_body, body, .. } => {
            expr_calls_any(fun_body, targets) || expr_calls_any(body, targets)
        }
        Expr::LetFix {
            loop_body, body, ..
        } => expr_calls_any(loop_body, targets) || expr_calls_any(body, targets),
        Expr::BinOp { lhs, rhs, .. } => {
            expr_calls_any(lhs, targets) || expr_calls_any(rhs, targets)
        }
        Expr::UnOp { operand, .. } | Expr::Ok(operand) => expr_calls_any(operand, targets),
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
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            expr_calls_any(scrutinee, targets)
                || cases.iter().any(|c| expr_calls_any(c, targets))
                || expr_calls_any(default, targets)
        }
        Expr::StructNew { fields, .. } => fields.iter().any(|f| expr_calls_any(f, targets)),
        Expr::StructGet { target, .. } => expr_calls_any(target, targets),
    }
}

/// Collects all module-level functions directly called inside `expr`.
fn collect_direct_calls(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } => {}
        Expr::Call { func, args } => {
            out.insert(func.clone());
            for a in args {
                collect_direct_calls(a, out);
            }
        }
        Expr::CallCont { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::EffectCall { args, .. } => {
            for a in args {
                collect_direct_calls(a, out);
            }
        }
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            collect_direct_calls(value, out);
            collect_direct_calls(body, out);
        }
        Expr::LetFun { fun_body, body, .. } => {
            collect_direct_calls(fun_body, out);
            collect_direct_calls(body, out);
        }
        Expr::LetFix {
            loop_body, body, ..
        } => {
            collect_direct_calls(loop_body, out);
            collect_direct_calls(body, out);
        }
        Expr::BinOp { lhs, rhs, .. } => {
            collect_direct_calls(lhs, out);
            collect_direct_calls(rhs, out);
        }
        Expr::UnOp { operand, .. } | Expr::Ok(operand) => collect_direct_calls(operand, out),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_direct_calls(cond, out);
            collect_direct_calls(then_branch, out);
            collect_direct_calls(else_branch, out);
        }
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            collect_direct_calls(scrutinee, out);
            for c in cases {
                collect_direct_calls(c, out);
            }
            collect_direct_calls(default, out);
        }
        Expr::StructNew { fields, .. } => {
            for f in fields {
                collect_direct_calls(f, out);
            }
        }
        Expr::StructGet { target, .. } => collect_direct_calls(target, out),
    }
}

/// Detects direct and mutual recursion via call-graph reachability.
/// Marks every function in a cycle with `is_recursive = true`, `uses_fuel = true`, `can_trap = true`.
fn detect_recursion(functions: &mut [FuncDef]) {
    let mut call_graph: HashMap<String, HashSet<String>> = HashMap::with_capacity(functions.len());
    for func in functions.iter() {
        let mut callees = HashSet::new();
        collect_direct_calls(&func.body, &mut callees);
        call_graph.insert(func.name.clone(), callees);
    }

    for func in functions.iter_mut() {
        let mut visited = HashSet::new();
        let mut stack: Vec<String> = call_graph
            .get(&func.name)
            .into_iter()
            .flatten()
            .cloned()
            .collect();
        let mut recursive = false;
        while let Some(node) = stack.pop() {
            if node == func.name {
                recursive = true;
                break;
            }
            if visited.insert(node.clone())
                && let Some(next) = call_graph.get(&node)
            {
                for n in next {
                    stack.push(n.clone());
                }
            }
        }
        if recursive {
            func.is_recursive = true;
            func.uses_fuel = true;
            func.can_trap = true;
        }
    }
}

/// Fixed-point propagation of `uses_fuel` (and implied `can_trap`) across internal calls.
fn propagate_fuel(functions: &mut [FuncDef]) {
    let mut fueled: HashSet<String> = functions
        .iter()
        .filter(|f| f.uses_fuel)
        .map(|f| f.name.clone())
        .collect();

    loop {
        let mut changed = false;
        for func in functions.iter_mut() {
            if !func.uses_fuel && expr_calls_any_named(&func.body, &fueled) {
                func.uses_fuel = true;
                func.can_trap = true;
                fueled.insert(func.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn expr_calls_any_named(expr: &Expr, targets: &HashSet<String>) -> bool {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } => false,
        Expr::Call { func, args } => {
            targets.contains(func) || args.iter().any(|a| expr_calls_any_named(a, targets))
        }
        Expr::CallCont { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::EffectCall { args, .. } => args.iter().any(|a| expr_calls_any_named(a, targets)),
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any_named(value, targets) || expr_calls_any_named(body, targets)
        }
        Expr::LetFun { fun_body, body, .. } => {
            expr_calls_any_named(fun_body, targets) || expr_calls_any_named(body, targets)
        }
        Expr::LetFix {
            loop_body, body, ..
        } => expr_calls_any_named(loop_body, targets) || expr_calls_any_named(body, targets),
        Expr::BinOp { lhs, rhs, .. } => {
            expr_calls_any_named(lhs, targets) || expr_calls_any_named(rhs, targets)
        }
        Expr::UnOp { operand, .. } | Expr::Ok(operand) => expr_calls_any_named(operand, targets),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_calls_any_named(cond, targets)
                || expr_calls_any_named(then_branch, targets)
                || expr_calls_any_named(else_branch, targets)
        }
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            expr_calls_any_named(scrutinee, targets)
                || cases.iter().any(|c| expr_calls_any_named(c, targets))
                || expr_calls_any_named(default, targets)
        }
        Expr::StructNew { fields, .. } => fields.iter().any(|f| expr_calls_any_named(f, targets)),
        Expr::StructGet { target, .. } => expr_calls_any_named(target, targets),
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
        Expr::CallCont { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::EffectCall { args, .. } => {
            args.iter().any(|a| expr_calls_any_trap(a, trapping))
        }
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any_trap(value, trapping) || expr_calls_any_trap(body, trapping)
        }
        Expr::LetFun { fun_body, body, .. } => {
            expr_calls_any_trap(fun_body, trapping) || expr_calls_any_trap(body, trapping)
        }
        Expr::LetFix {
            loop_body, body, ..
        } => expr_calls_any_trap(loop_body, trapping) || expr_calls_any_trap(body, trapping),
        Expr::UnOp { operand, .. } | Expr::Ok(operand) => expr_calls_any_trap(operand, trapping),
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
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            expr_calls_any_trap(scrutinee, trapping)
                || cases.iter().any(|c| expr_calls_any_trap(c, trapping))
                || expr_calls_any_trap(default, trapping)
        }
        Expr::StructNew { fields, .. } => fields.iter().any(|f| expr_calls_any_trap(f, trapping)),
        Expr::StructGet { target, .. } => expr_calls_any_trap(target, trapping),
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
            Expr::Trap { .. }
            | Expr::Ok(_)
            | Expr::TryLet { .. }
            | Expr::CallCont { .. }
            | Expr::CallLoop { .. } => true,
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
            Expr::LetFun {
                name,
                params,
                ret_ty,
                fun_body,
                body,
            } => {
                let fun_body = self.lower_monadic(*fun_body);
                let body = self.lower_monadic(*body);
                Expr::LetFun {
                    name,
                    params,
                    ret_ty,
                    fun_body: Box::new(fun_body),
                    body: Box::new(body),
                }
            }
            Expr::LetFix {
                name,
                fuel_param,
                params,
                ret_ty,
                loop_body,
                body,
            } => {
                let loop_body = self.lower_monadic(*loop_body);
                let body = self.lower_monadic(*body);
                Expr::LetFix {
                    name,
                    fuel_param,
                    params,
                    ret_ty,
                    loop_body: Box::new(loop_body),
                    body: Box::new(body),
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
            Expr::Switch {
                scrutinee,
                cases,
                default,
                result_ty,
            } => {
                let mut binds = Vec::new();
                let pure_scrut = self.lower_pure(*scrutinee, &mut binds);
                let mon_cases = cases.into_iter().map(|c| self.lower_monadic(c)).collect();
                let mon_default = self.lower_monadic(*default);
                let tail = Expr::Switch {
                    scrutinee: Box::new(pure_scrut),
                    cases: mon_cases,
                    default: Box::new(mon_default),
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
            Expr::CallCont { cont, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::CallCont { cont, args }
            }
            Expr::CallLoop { loop_name, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::CallLoop { loop_name, args }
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
            Expr::CallCont { cont, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::CallCont { cont, args }
            }
            Expr::CallLoop { loop_name, args } => {
                let args = args
                    .into_iter()
                    .map(|a| self.lower_pure(a, binds))
                    .collect();
                Expr::CallLoop { loop_name, args }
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
                binds.push((name.clone(), ty.clone(), Expr::Trap { kind, ty }));
                Expr::Var(name)
            }
            Expr::Ok(inner) => self.lower_pure(*inner, binds),
            Expr::TryLet { .. }
            | Expr::LetFun { .. }
            | Expr::LetFix { .. }
            | Expr::Switch { .. } => expr,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unsupported_wasm_features_fail_closed() {
        let global_wat = "(module (global (mut i32) (i32.const 0)))";
        assert!(matches!(
            lift_wat(global_wat),
            Err(TranspileError::Unsupported { feature: "globals", .. })
        ));

        let mut_struct_wat = "(module (type $S (struct (field (mut i32)))))";
        assert!(matches!(
            lift_wat(mut_struct_wat),
            Err(TranspileError::Unsupported { feature: "mutable-struct-field", .. })
        ));

        let mem_import_wat = r#"(module (import "env" "mem" (memory 1)))"#;
        assert!(matches!(
            lift_wat(mem_import_wat),
            Err(TranspileError::Unsupported { feature: "non-function-import", .. })
        ));

        let array_wat = "(module (type $A (array i32)))";
        assert!(matches!(
            lift_wat(array_wat),
            Err(TranspileError::Unsupported { feature: "wasmgc-array", .. })
        ));

        let multi_val_wat = "(module (func (result i32 i32) (i32.const 1) (i32.const 2)))";
        assert!(matches!(
            lift_wat(multi_val_wat),
            Err(TranspileError::Unsupported { feature: "multi-value", .. })
        ));
    }

    #[test]
    fn finalize_cont_eliminates_dead_and_inlines_single_use() {
        let dead = finalize_cont(
            "k_0".to_string(),
            vec![("x".to_string(), Ty::I32)],
            Ty::I32,
            Expr::Var("x".to_string()),
            Expr::IntLit {
                width: IntWidth::I32,
                value: 7,
            },
        );
        assert!(matches!(dead, Expr::IntLit { value: 7, .. }));

        let single = finalize_cont(
            "k_0".to_string(),
            vec![("x".to_string(), Ty::I32)],
            Ty::I32,
            Expr::BinOp {
                op: BinOp::Add,
                width: IntWidth::I32,
                lhs: Box::new(Expr::Var("x".to_string())),
                rhs: Box::new(Expr::IntLit {
                    width: IntWidth::I32,
                    value: 1,
                }),
            },
            Expr::CallCont {
                cont: "k_0".to_string(),
                args: vec![Expr::IntLit {
                    width: IntWidth::I32,
                    value: 41,
                }],
            },
        );
        assert!(matches!(single, Expr::Let { .. }));
    }

    #[test]
    fn lifted_examples_pass_self_validation() {
        for wat in [
            include_str!("../examples/bank.wat"),
            include_str!("../examples/bv_ops.wat"),
            include_str!("../examples/traps_and_conv.wat"),
            include_str!("../examples/control_flow.wat"),
        ] {
            let module = lift_wat(wat).expect("example should lift and self-validate");
            crate::check::validate_module(&module).expect("re-validation should pass");
        }
    }
}
