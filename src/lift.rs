//! WebAssembly (Core + WasmGC) to strongly-typed functional IR lifter.
//!
//! Strictly fail-closed: unsupported instructions (such as linear memory ops,
//! mutable globals, mutable arrays, complex multi-level subtyping, or indirect calls)
//! return [`TranspileError::Unsupported`] rather than approximating semantics.
//!
//! Supports:
//! - Immutable WasmGC `struct`, `array`, recursive type groups (`rec`),
//!   nullable references (`(ref null $T)` -> `option`), and 1-level empty-base
//!   subtype hierarchies (lifted to algebraic `VariantDef` tagged unions).
//! - Structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table`,
//!   `br_on_null`, `br_on_non_null`, `br_on_cast`, `return`), live-out local mutations,
//!   and direct/mutual recursion via join-point CPS and fuel-bounded fixed points.
//! - Collision-free, keyword-escaped identifiers via [`NameScope`].

use std::collections::{BTreeSet, HashMap, HashSet};

use wasmparser::{
    BinaryReader, BlockType, CompositeInnerType, FieldType, HeapType, Name, NameSectionReader,
    Operator, Parser, Payload, RefType, StorageType, TypeRef, ValType, Validator, WasmFeatures,
};

use crate::error::TranspileError;
use crate::ir::{
    BinOp, EffectDecl, Expr, FieldDef, FuncDef, IntWidth, Module, NameScope, StructDef, TrapKind,
    Ty, UnOp, VariantCase, VariantDef,
};

/// Parses WebAssembly text format (`.wat`) and lifts it into the typed IR.
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), lambda::TranspileError> {
/// let wat = r#"(module (func (export "inc") (param i32) (result i32)
///   (i32.add (local.get 0) (i32.const 1))))"#;
/// let module = lambda::lift_wat(wat)?;
/// assert_eq!(module.functions.len(), 1);
/// # Ok(())
/// # }
/// ```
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

    let mut raw_types: Vec<RawTypeDef> = Vec::new();
    let mut raw_imports: Vec<(String, String, u32)> = Vec::new();
    let mut raw_local_funcs: Vec<u32> = Vec::new();
    let mut raw_exports: Vec<(String, u32)> = Vec::new();
    let mut code_bodies = Vec::new();

    for payload in Parser::new(0).parse_all(bytes) {
        match payload? {
            Payload::TypeSection(reader) => {
                for rec_group in reader {
                    for sub_type in rec_group?.types() {
                        let super_idx = match sub_type.supertype_idx {
                            Some(pidx) => {
                                Some(pidx.as_module_index().ok_or_else(|| {
                                    TranspileError::Unsupported {
                                        feature: "complex-subtyping",
                                        detail: format!("non-module supertype {pidx:?}"),
                                    }
                                })?)
                            }
                            None => None,
                        };
                        let kind = match &sub_type.composite_type.inner {
                            CompositeInnerType::Func(func_ty) => RawTypeKind::Func {
                                params: func_ty.params().to_vec(),
                                results: func_ty.results().to_vec(),
                            },
                            CompositeInnerType::Struct(struct_ty) => RawTypeKind::Struct {
                                fields: struct_ty.fields.to_vec(),
                            },
                            CompositeInnerType::Array(array_ty) => RawTypeKind::Array {
                                element: array_ty.0,
                            },
                            CompositeInnerType::Cont(_) => {
                                let type_idx = raw_types.len();
                                return Err(TranspileError::Unsupported {
                                    feature: "wasm-continuations",
                                    detail: format!("continuation type at index {type_idx}"),
                                });
                            }
                        };
                        raw_types.push(RawTypeDef {
                            supertype: super_idx,
                            kind,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader {
                    let import = import?;
                    match import.ty {
                        TypeRef::Func(type_idx) => {
                            raw_imports.push((
                                import.module.to_string(),
                                import.name.to_string(),
                                type_idx,
                            ));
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
                    raw_local_funcs.push(type_idx?);
                }
            }
            Payload::ExportSection(reader) => {
                for export in reader {
                    let export = export?;
                    if matches!(export.kind, wasmparser::ExternalKind::Func) {
                        raw_exports.push((export.name.to_string(), export.index));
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

    // Two-pass resolution over TypeSection (handles `rec` groups, arrays, and 1-level variants).
    ctx.resolve_types(&raw_types)?;

    // Register imports and local functions with collision-free sanitized names.
    for (i, (module_name, imp_name, type_idx)) in raw_imports.into_iter().enumerate() {
        let sig = ctx.func_sig(type_idx)?.clone();
        let func_idx = i as u32;
        let raw_name = ctx
            .names
            .functions
            .get(&func_idx)
            .cloned()
            .unwrap_or(imp_name);
        let name = ctx.func_scope.fresh_unique(&raw_name);
        let params = sig
            .params
            .iter()
            .enumerate()
            .map(|(p, ty)| (format!("p{p}"), ty.clone()))
            .collect();
        ctx.effects.push(EffectDecl {
            module: module_name,
            name: name.clone(),
            params,
            result: sig.result.clone(),
            contract: None,
        });
        ctx.all_funcs.push(FuncEntry {
            name,
            sig,
            kind: FuncKind::Effect,
        });
    }

    let import_count = ctx.all_funcs.len() as u32;
    let export_names_by_idx: HashMap<u32, String> = raw_exports
        .iter()
        .map(|(name, idx)| (*idx, name.clone()))
        .collect();

    for (offset, type_idx) in raw_local_funcs.into_iter().enumerate() {
        let sig = ctx.func_sig(type_idx)?.clone();
        let func_idx = import_count + offset as u32;
        let raw_name = ctx
            .names
            .functions
            .get(&func_idx)
            .cloned()
            .or_else(|| export_names_by_idx.get(&func_idx).cloned())
            .unwrap_or_else(|| format!("func_{func_idx}"));
        let name = ctx.func_scope.fresh_unique(&raw_name);
        ctx.local_func_indices.push(func_idx);
        ctx.all_funcs.push(FuncEntry {
            name,
            sig,
            kind: FuncKind::Internal,
        });
    }

    for (export_name, func_idx) in raw_exports {
        let entry = ctx
            .all_funcs
            .get(func_idx as usize)
            .ok_or_else(|| TranspileError::InvalidIr(format!("unknown export func {func_idx}")))?;
        ctx.exports.push((export_name, entry.name.clone()));
    }

    if code_bodies.len() != ctx.local_func_indices.len() {
        return Err(TranspileError::InvalidIr(
            "code section count does not match function section count".to_string(),
        ));
    }

    let mut functions = Vec::with_capacity(code_bodies.len());
    let mut scopes = Vec::with_capacity(code_bodies.len());
    for (body, func_idx) in code_bodies
        .iter()
        .zip(ctx.local_func_indices.iter().copied())
    {
        let mut names = NameScope::new();
        functions.push(lift_function(func_idx, body, &ctx, &mut names)?);
        scopes.push(names);
    }

    propagate_effects(&mut functions);
    detect_recursion(&mut functions);
    propagate_fuel(&mut functions);
    propagate_traps(&mut functions);
    lower_traps(&mut functions, scopes);

    let module = Module {
        structs: ctx.structs,
        variants: ctx.variants,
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

struct RawTypeDef {
    supertype: Option<u32>,
    kind: RawTypeKind,
}

enum RawTypeKind {
    Func {
        params: Vec<ValType>,
        results: Vec<ValType>,
    },
    Struct {
        fields: Vec<FieldType>,
    },
    Array {
        element: FieldType,
    },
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
    Array(Ty),
    Variant(VariantDef),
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
    type_scope: NameScope,
    field_scope: NameScope,
    func_scope: NameScope,
    types: Vec<TypeEntry>,
    structs: Vec<StructDef>,
    variants: Vec<VariantDef>,
    /// Maps a concrete subtype struct IR name to its parent variant IR name.
    struct_to_variant: HashMap<String, String>,
    effects: Vec<EffectDecl>,
    all_funcs: Vec<FuncEntry>,
    local_func_indices: Vec<u32>,
    exports: Vec<(String, String)>,
}

impl ModuleContext {
    fn new(names: WasmNames) -> Self {
        Self {
            names,
            type_scope: NameScope::new(),
            field_scope: NameScope::new(),
            func_scope: NameScope::new(),
            types: Vec::new(),
            structs: Vec::new(),
            variants: Vec::new(),
            struct_to_variant: HashMap::new(),
            effects: Vec::new(),
            all_funcs: Vec::new(),
            local_func_indices: Vec::new(),
            exports: Vec::new(),
        }
    }

    fn resolve_types(&mut self, raw_types: &[RawTypeDef]) -> Result<(), TranspileError> {
        // Identify 1-level empty-base variant families.
        let mut variant_children: HashMap<u32, Vec<u32>> = HashMap::new();
        for (idx, rdef) in raw_types.iter().enumerate() {
            if let Some(sup) = rdef.supertype {
                let sup_def = raw_types.get(sup as usize).ok_or_else(|| {
                    TranspileError::InvalidIr(format!("unknown supertype index {sup}"))
                })?;
                if sup_def.supertype.is_some() {
                    return Err(TranspileError::Unsupported {
                        feature: "complex-subtyping",
                        detail: format!("multi-level subtype hierarchy at type {idx}"),
                    });
                }
                match (&sup_def.kind, &rdef.kind) {
                    (RawTypeKind::Struct { fields }, RawTypeKind::Struct { .. })
                        if fields.is_empty() =>
                    {
                        variant_children.entry(sup).or_default().push(idx as u32);
                    }
                    _ => {
                        return Err(TranspileError::Unsupported {
                            feature: "complex-subtyping",
                            detail: format!(
                                "only empty base structs with concrete struct subtypes are supported (type {idx})"
                            ),
                        });
                    }
                }
            }
        }

        // Pass 1: assign collision-free IR names for all struct/variant types.
        let mut type_ir_names: Vec<Option<String>> = vec![None; raw_types.len()];
        for (idx, rdef) in raw_types.iter().enumerate() {
            if matches!(rdef.kind, RawTypeKind::Struct { .. }) {
                let raw_name = self
                    .names
                    .types
                    .get(&(idx as u32))
                    .cloned()
                    .unwrap_or_else(|| format!("Type{idx}"));
                type_ir_names[idx] = Some(self.type_scope.fresh_unique(&raw_name));
            }
        }

        // Also record struct -> variant parent mapping before lifting fields.
        for (&base_idx, children) in &variant_children {
            let base_name = type_ir_names[base_idx as usize]
                .clone()
                .expect("variant base has name");
            for &child_idx in children {
                let child_name = type_ir_names[child_idx as usize]
                    .clone()
                    .expect("variant child has name");
                self.struct_to_variant
                    .insert(child_name, base_name.clone());
            }
        }

        // Precompute Array element IR types (arrays may reference structs/variants by index).
        let is_variant_base = |idx: u32| variant_children.contains_key(&idx);

        let lift_vt = |vt: ValType| -> Result<Ty, TranspileError> {
            match vt {
                ValType::I32 => Ok(Ty::I32),
                ValType::I64 => Ok(Ty::I64),
                ValType::Ref(ref_ty) => lift_ref_using_table(
                    ref_ty,
                    raw_types,
                    &type_ir_names,
                    &is_variant_base,
                ),
                other => Err(TranspileError::Unsupported {
                    feature: "val-type",
                    detail: format!("{other:?}"),
                }),
            }
        };

        let lift_field = |field: &FieldType| -> Result<Ty, TranspileError> {
            if field.mutable {
                return Err(TranspileError::Unsupported {
                    feature: "mutable-struct-field",
                    detail: "mutable WasmGC struct/array fields are rejected in the pure subset"
                        .to_string(),
                });
            }
            match field.element_type {
                StorageType::Val(vt) => lift_vt(vt),
                StorageType::I8 | StorageType::I16 => Err(TranspileError::Unsupported {
                    feature: "packed-struct-field",
                    detail: format!("{:?}", field.element_type),
                }),
            }
        };

        // Pass 2: materialize all TypeEntry items.
        let mut type_entries = Vec::with_capacity(raw_types.len());
        for (idx, rdef) in raw_types.iter().enumerate() {
            match &rdef.kind {
                RawTypeKind::Func { params, results } => {
                    let p = params
                        .iter()
                        .map(|vt| lift_vt(*vt))
                        .collect::<Result<Vec<_>, _>>()?;
                    let r = match results.as_slice() {
                        [] => Ty::Unit,
                        [single] => lift_vt(*single)?,
                        many => {
                            return Err(TranspileError::Unsupported {
                                feature: "multi-value",
                                detail: format!("{} return values", many.len()),
                            });
                        }
                    };
                    type_entries.push(TypeEntry::Func(FuncSig { params: p, result: r }));
                }
                RawTypeKind::Array { element } => {
                    let elem_ty = lift_field(element)?;
                    type_entries.push(TypeEntry::Array(elem_ty));
                }
                RawTypeKind::Struct { fields } => {
                    let ir_name = type_ir_names[idx].clone().expect("struct has name");
                    if let Some(children) = variant_children.get(&(idx as u32)) {
                        let cases = children
                            .iter()
                            .map(|&child_idx| {
                                let child_name = type_ir_names[child_idx as usize]
                                    .clone()
                                    .expect("child has name");
                                VariantCase {
                                    name: child_name.clone(),
                                    payload: Some(Ty::Struct(child_name)),
                                }
                            })
                            .collect();
                        let vdef = VariantDef {
                            name: ir_name,
                            cases,
                        };
                        self.variants.push(vdef.clone());
                        type_entries.push(TypeEntry::Variant(vdef));
                    } else {
                        let mut ir_fields = Vec::with_capacity(fields.len());
                        for (fidx, field) in fields.iter().enumerate() {
                            let fty = lift_field(field)?;
                            let raw_fname = self
                                .names
                                .fields
                                .get(&(idx as u32, fidx as u32))
                                .cloned()
                                .unwrap_or_else(|| format!("f{fidx}"));
                            let fname = self.field_scope.fresh_unique(&raw_fname);
                            ir_fields.push(FieldDef {
                                name: fname,
                                ty: fty,
                            });
                        }
                        let sdef = StructDef {
                            name: ir_name,
                            fields: ir_fields,
                            is_recursive: false,
                        };
                        self.structs.push(sdef.clone());
                        type_entries.push(TypeEntry::Struct(sdef));
                    }
                }
            }
        }

        // Detect recursive structs (direct or mutual via Struct/Array/Option/Variant).
        let struct_map: HashMap<&str, &StructDef> = self
            .structs
            .iter()
            .map(|s| (s.name.as_str(), s))
            .collect();
        let variant_map: HashMap<&str, &VariantDef> = self
            .variants
            .iter()
            .map(|v| (v.name.as_str(), v))
            .collect();
        let rec_flags: Vec<bool> = self
            .structs
            .iter()
            .map(|st| struct_is_recursive(&st.name, &struct_map, &variant_map))
            .collect();
        for (st, is_rec) in self.structs.iter_mut().zip(rec_flags) {
            st.is_recursive = is_rec;
        }
        // Keep `type_entries` structs synchronized with `is_recursive`.
        let rec_names: HashSet<&str> = self
            .structs
            .iter()
            .filter(|s| s.is_recursive)
            .map(|s| s.name.as_str())
            .collect();
        for entry in &mut type_entries {
            if let TypeEntry::Struct(s) = entry
                && rec_names.contains(s.name.as_str())
            {
                s.is_recursive = true;
            }
        }

        self.types = type_entries;
        Ok(())
    }

    fn func_sig(&self, type_idx: u32) -> Result<&FuncSig, TranspileError> {
        match self.types.get(type_idx as usize) {
            Some(TypeEntry::Func(sig)) => Ok(sig),
            Some(_) => Err(TranspileError::InvalidIr(format!(
                "type {type_idx} is not a function"
            ))),
            None => Err(TranspileError::InvalidIr(format!(
                "unknown type index {type_idx}"
            ))),
        }
    }

    fn struct_def(&self, type_idx: u32) -> Result<&StructDef, TranspileError> {
        match self.types.get(type_idx as usize) {
            Some(TypeEntry::Struct(def)) => Ok(def),
            Some(_) => Err(TranspileError::InvalidIr(format!(
                "type {type_idx} is not a struct"
            ))),
            None => Err(TranspileError::InvalidIr(format!(
                "unknown type index {type_idx}"
            ))),
        }
    }

    fn array_elem_ty(&self, type_idx: u32) -> Result<&Ty, TranspileError> {
        match self.types.get(type_idx as usize) {
            Some(TypeEntry::Array(ty)) => Ok(ty),
            Some(_) => Err(TranspileError::InvalidIr(format!(
                "type {type_idx} is not an array"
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
        let base = self.lift_heap_type(ref_ty.heap_type())?;
        if ref_ty.is_nullable() {
            Ok(Ty::Option(Box::new(base)))
        } else {
            Ok(base)
        }
    }

    fn lift_heap_type(&self, hty: HeapType) -> Result<Ty, TranspileError> {
        match hty {
            HeapType::Concrete(idx) => {
                let idx = idx
                    .as_module_index()
                    .ok_or_else(|| TranspileError::Unsupported {
                        feature: "rec-group-ref",
                        detail: format!("{hty:?}"),
                    })?;
                match self.types.get(idx as usize) {
                    Some(TypeEntry::Struct(s)) => Ok(Ty::Struct(s.name.clone())),
                    Some(TypeEntry::Array(elem)) => Ok(Ty::Array(Box::new(elem.clone()))),
                    Some(TypeEntry::Variant(v)) => Ok(Ty::Variant(v.name.clone())),
                    Some(TypeEntry::Func(_)) => Err(TranspileError::Unsupported {
                        feature: "funcref",
                        detail: format!("function reference at type {idx}"),
                    }),
                    None => Err(TranspileError::InvalidIr(format!(
                        "unknown type index {idx}"
                    ))),
                }
            }
            HeapType::Abstract { .. } => Err(TranspileError::Unsupported {
                feature: "ref-type",
                detail: format!("{hty:?}"),
            }),
        }
    }

    /// Implicitly coerces `expr` from `actual` to `expected` for WasmGC subtyping
    /// (`T <: option<T>`, `Sub <: Variant`, `Sub <: option<Variant>`).
    fn coerce(&self, expr: Expr, actual: &Ty, expected: &Ty) -> Expr {
        if actual == expected {
            return expr;
        }
        match (actual, expected) {
            (a, Ty::Option(inner)) => {
                if a == inner.as_ref() {
                    Expr::Some(Box::new(expr))
                } else if let (Ty::Struct(sub), Ty::Variant(base)) = (a, inner.as_ref())
                    && self.struct_to_variant.get(sub).is_some_and(|v| v == base)
                {
                    Expr::Some(Box::new(Expr::VariantNew {
                        variant_name: base.clone(),
                        case_name: sub.clone(),
                        payload: Some(Box::new(expr)),
                    }))
                } else {
                    expr
                }
            }
            (Ty::Struct(sub), Ty::Variant(base))
                if self.struct_to_variant.get(sub).is_some_and(|v| v == base) =>
            {
                Expr::VariantNew {
                    variant_name: base.clone(),
                    case_name: sub.clone(),
                    payload: Some(Box::new(expr)),
                }
            }
            _ => expr,
        }
    }
}

fn lift_ref_using_table(
    ref_ty: RefType,
    raw_types: &[RawTypeDef],
    type_ir_names: &[Option<String>],
    is_variant_base: &impl Fn(u32) -> bool,
) -> Result<Ty, TranspileError> {
    let idx = ref_ty
        .type_index()
        .and_then(|i| i.as_module_index())
        .ok_or_else(|| TranspileError::Unsupported {
            feature: "ref-type",
            detail: format!("{ref_ty:?}"),
        })?;
    let base = match raw_types.get(idx as usize) {
        Some(RawTypeDef {
            kind: RawTypeKind::Struct { .. },
            ..
        }) => {
            let name = type_ir_names[idx as usize]
                .clone()
                .expect("BUG: Pass 1 assigns an IR name to every RawTypeKind::Struct");
            if is_variant_base(idx) {
                Ty::Variant(name)
            } else {
                Ty::Struct(name)
            }
        }
        Some(RawTypeDef {
            kind: RawTypeKind::Array { element },
            ..
        }) => {
            if element.mutable {
                return Err(TranspileError::Unsupported {
                    feature: "mutable-struct-field",
                    detail: "mutable WasmGC array fields are rejected in the pure subset"
                        .to_string(),
                });
            }
            let elem_ty = match element.element_type {
                StorageType::Val(ValType::I32) => Ty::I32,
                StorageType::Val(ValType::I64) => Ty::I64,
                StorageType::Val(ValType::Ref(inner_ref)) => {
                    lift_ref_using_table(inner_ref, raw_types, type_ir_names, is_variant_base)?
                }
                other => {
                    return Err(TranspileError::Unsupported {
                        feature: "array-elem-type",
                        detail: format!("{other:?}"),
                    });
                }
            };
            Ty::Array(Box::new(elem_ty))
        }
        Some(RawTypeDef {
            kind: RawTypeKind::Func { .. },
            ..
        }) => {
            return Err(TranspileError::Unsupported {
                feature: "funcref",
                detail: format!("function reference at type {idx}"),
            });
        }
        None => {
            return Err(TranspileError::InvalidIr(format!(
                "unknown type index {idx}"
            )));
        }
    };
    if ref_ty.is_nullable() {
        Ok(Ty::Option(Box::new(base)))
    } else {
        Ok(base)
    }
}

#[derive(Hash, PartialEq, Eq)]
enum VisitKey<'a> {
    Struct(&'a str),
    Variant(&'a str),
}

fn struct_is_recursive<'a>(
    target: &str,
    structs: &HashMap<&'a str, &'a StructDef>,
    variants: &HashMap<&'a str, &'a VariantDef>,
) -> bool {
    let mut visited = HashSet::new();
    let Some(start) = structs.get(target) else {
        return false;
    };
    start
        .fields
        .iter()
        .any(|f| ty_reaches(&f.ty, target, structs, variants, &mut visited))
}

fn ty_reaches<'a>(
    ty: &'a Ty,
    target: &str,
    structs: &HashMap<&'a str, &'a StructDef>,
    variants: &HashMap<&'a str, &'a VariantDef>,
    visited: &mut HashSet<VisitKey<'a>>,
) -> bool {
    match ty {
        Ty::Struct(name) => {
            if name == target {
                return true;
            }
            if !visited.insert(VisitKey::Struct(name.as_str())) {
                return false;
            }
            structs.get(name.as_str()).is_some_and(|s| {
                s.fields
                    .iter()
                    .any(|f| ty_reaches(&f.ty, target, structs, variants, visited))
            })
        }
        Ty::Variant(name) => {
            if !visited.insert(VisitKey::Variant(name.as_str())) {
                return false;
            }
            variants.get(name.as_str()).is_some_and(|v| {
                v.cases
                    .iter()
                    .filter_map(|c| c.payload.as_ref())
                    .any(|pt| ty_reaches(pt, target, structs, variants, visited))
            })
        }
        Ty::Array(inner) | Ty::Option(inner) => ty_reaches(inner, target, structs, variants, visited),
        Ty::Result { ok, err } => {
            ty_reaches(ok, target, structs, variants, visited)
                || ty_reaches(err, target, structs, variants, visited)
        }
        Ty::I32 | Ty::I64 | Ty::Bool | Ty::Unit | Ty::String => false,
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
            Self::Func { stmts }
            | Self::Block { stmts, .. }
            | Self::Loop { stmts, .. }
            | Self::If {
                else_stmts: Some(stmts),
                ..
            } => stmts,
            Self::If {
                then_stmts,
                else_stmts: None,
                ..
            } => then_stmts,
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
            Operator::Loop { blockty } => {
                let result_ty = lift_block_type(blockty, ctx)?;
                stack.push(OpenBlock::Loop {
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
            Stmt::BrTable { .. }
            | Stmt::Op(
                Operator::Br { .. }
                | Operator::BrIf { .. }
                | Operator::BrOnNull { .. }
                | Operator::BrOnNonNull { .. }
                | Operator::BrOnCast { .. }
                | Operator::BrOnCastFail { .. }
                | Operator::Return,
            ) => return true,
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
    matches!(
        expr,
        Expr::Var(_) | Expr::IntLit { .. } | Expr::Unit | Expr::None { .. }
    )
}

fn fold_bindings(bindings: Vec<(String, Ty, Expr)>, tail: Expr) -> Expr {
    bindings
        .into_iter()
        .rev()
        .fold(tail, |body, (name, ty, value)| {
            // A tail call or trapping operation needs no identity binding.
            if matches!(&body, Expr::Var(var) if *var == name) {
                return value;
            }
            Expr::Let {
                name,
                ty,
                value: Box::new(value),
                body: Box::new(body),
            }
        })
}

fn lift_function(
    func_idx: u32,
    body: &wasmparser::FunctionBody<'_>,
    ctx: &ModuleContext,
    names: &mut NameScope,
) -> Result<FuncDef, TranspileError> {
    let entry = ctx
        .all_funcs
        .get(func_idx as usize)
        .ok_or_else(|| TranspileError::InvalidIr(format!("unknown function {func_idx}")))?;

    let mut params = Vec::with_capacity(entry.sig.params.len());
    let mut locals = Vec::with_capacity(entry.sig.params.len());
    for (i, pty) in entry.sig.params.iter().enumerate() {
        let raw_pname = ctx
            .names
            .locals
            .get(&(func_idx, i as u32))
            .cloned()
            .unwrap_or_else(|| format!("p{i}"));
        let pname = names.fresh_unique(&raw_pname);
        params.push((pname.clone(), pty.clone()));
        locals.push((Expr::Var(pname), pty.clone()));
    }

    for local in body.get_locals_reader()? {
        let (count, vt) = local?;
        let ty = ctx.lift_val_type(vt)?;
        let default = match &ty {
            Ty::I32 => Expr::IntLit {
                width: IntWidth::I32,
                value: 0,
            },
            Ty::I64 => Expr::IntLit {
                width: IntWidth::I64,
                value: 0,
            },
            Ty::Option(inner) => Expr::None {
                elem_ty: (**inner).clone(),
            },
            Ty::Bool | Ty::Unit | Ty::String | Ty::Array(_) | Ty::Result { .. }
            | Ty::Struct(_) | Ty::Variant(_) => Expr::Unit,
        };
        for _ in 0..count {
            locals.push((default.clone(), ty.clone()));
        }
    }

    let stmts = parse_stmts(body, ctx)?;
    let mut lifter = FuncLifter {
        func_idx,
        func_ret_ty: entry.sig.result.clone(),
        ctx,
        names,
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
    names: &'a mut NameScope,
    fresh_counter: usize,
    uses_effects: bool,
    can_trap: bool,
    uses_fuel: bool,
}

impl FuncLifter<'_> {
    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        let base = crate::ir::sanitize_ident(prefix);
        self.names.fresh_unique(&format!("{base}_{id}"))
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

    fn emit_jump(
        &self,
        target: &BranchTarget,
        value: Option<(Expr, Ty)>,
        locals: &[(Expr, Ty)],
    ) -> Expr {
        match target {
            BranchTarget::Return { result_ty } => {
                if matches!(result_ty, Ty::Unit) {
                    Expr::Unit
                } else if let Some((v, vty)) = value {
                    self.ctx.coerce(v, &vty, result_ty)
                } else {
                    Expr::Unit
                }
            }
            BranchTarget::Cont {
                name,
                result_ty,
                mutated_locals,
            } => {
                let mut args = Vec::new();
                if !matches!(result_ty, Ty::Unit)
                    && let Some((v, vty)) = value
                {
                    args.push(self.ctx.coerce(v, &vty, result_ty));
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

                    let mut live_reads = outer_reads.clone();
                    collect_local_reads(rest, &mut live_reads);
                    let mut writes = BTreeSet::new();
                    collect_local_writes(then_body, &mut writes);
                    collect_local_writes(else_body, &mut writes);
                    let mutates_live = writes.iter().any(|l| live_reads.contains(l));

                    // Only a tail value can safely stay as an expression. Otherwise
                    // run the chosen arm before continuing, even for a void if.
                    if rest.is_empty()
                        && matches!(fallthrough, BranchTarget::Return { result_ty: ty } if ty == result_ty)
                        && !stmts_have_branch(then_body)
                        && !stmts_have_branch(else_body)
                        && !stmts_have_loop(then_body)
                        && !stmts_have_loop(else_body)
                        && !mutates_live
                    {
                        let then_expr =
                            self.lift_direct_branch(then_body, result_ty, &state.locals)?;
                        let else_expr =
                            self.lift_direct_branch(else_body, result_ty, &state.locals)?;
                        let if_expr = Expr::If {
                            cond: Box::new(cond),
                            then_branch: Box::new(then_expr),
                            else_branch: Box::new(else_expr),
                            result_ty: result_ty.clone(),
                        };
                        return Ok(fold_bindings(binds, if_expr));
                    }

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
                        let v_bound = self.bind_if_nontrivial(v, vty.clone(), "_bv", &mut binds);
                        Some((v_bound, vty))
                    };
                    let mut cases = Vec::with_capacity(case_depths.len());
                    for &d in case_depths {
                        let t = Self::resolve_target(targets, d)?;
                        cases.push(self.emit_jump(t, branch_val.clone(), &state.locals));
                    }
                    let default_expr =
                        self.emit_jump(default_target, branch_val, &state.locals);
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
                            Some(pop_val(&mut state.stack)?)
                        };
                        return Ok(fold_bindings(
                            binds,
                            self.emit_jump(ret_target, val, &state.locals),
                        ));
                    }
                    Operator::Br { relative_depth } => {
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let val = if matches!(target.branch_result_ty(), Ty::Unit) {
                            None
                        } else {
                            Some(pop_val(&mut state.stack)?)
                        };
                        return Ok(fold_bindings(
                            binds,
                            self.emit_jump(target, val, &state.locals),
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
                            state.stack.push((v_bound.clone(), vty.clone()));
                            Some((v_bound, vty))
                        };
                        let then_expr = self.emit_jump(target, branch_val, &state.locals);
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
                    Operator::BrOnNull { relative_depth } => {
                        let (scrutinee, scrut_ty) = pop_val(&mut state.stack)?;
                        let Ty::Option(inner_ty) = scrut_ty else {
                            return Err(TranspileError::InvalidIr(format!(
                                "br_on_null expects Option type, got {scrut_ty:?}"
                            )));
                        };
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let some_var = self.fresh("_nn");
                        let none_branch = self.emit_jump(target, None, &state.locals);
                        state.stack.push((Expr::Var(some_var.clone()), (*inner_ty).clone()));
                        let some_branch =
                            self.lift_stmts(rest, state, targets, fallthrough, outer_reads)?;
                        return Ok(fold_bindings(
                            binds,
                            Expr::MatchOption {
                                scrutinee: Box::new(scrutinee),
                                none_branch: Box::new(none_branch),
                                some_var,
                                some_ty: *inner_ty,
                                some_branch: Box::new(some_branch),
                                result_ty: self.func_ret_ty.clone(),
                            },
                        ));
                    }
                    Operator::BrOnNonNull { relative_depth } => {
                        let (scrutinee, scrut_ty) = pop_val(&mut state.stack)?;
                        let Ty::Option(inner_ty) = scrut_ty else {
                            return Err(TranspileError::InvalidIr(format!(
                                "br_on_non_null expects Option type, got {scrut_ty:?}"
                            )));
                        };
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let some_var = self.fresh("_nn");
                        let some_branch = self.emit_jump(
                            target,
                            Some((Expr::Var(some_var.clone()), (*inner_ty).clone())),
                            &state.locals,
                        );
                        let none_branch =
                            self.lift_stmts(rest, state, targets, fallthrough, outer_reads)?;
                        return Ok(fold_bindings(
                            binds,
                            Expr::MatchOption {
                                scrutinee: Box::new(scrutinee),
                                none_branch: Box::new(none_branch),
                                some_var,
                                some_ty: *inner_ty,
                                some_branch: Box::new(some_branch),
                                result_ty: self.func_ret_ty.clone(),
                            },
                        ));
                    }
                    Operator::BrOnCast {
                        relative_depth,
                        to_ref_type,
                        ..
                    } => {
                        let (scrutinee, scrut_ty) = pop_val(&mut state.stack)?;
                        let to_ty = self.ctx.lift_ref_type(*to_ref_type)?;
                        let scrut_bound =
                            self.bind_if_nontrivial(scrutinee, scrut_ty.clone(), "_cast", &mut binds);
                        let target = Self::resolve_target(targets, *relative_depth)?;
                        let bind_var = self.fresh("_sub");
                        let (variant_name, case_name, bind_ty) =
                            self.extract_variant_cast(&scrut_ty, &to_ty)?;
                        let matched_branch = self.emit_jump(
                            target,
                            Some((Expr::Var(bind_var.clone()), bind_ty.clone())),
                            &state.locals,
                        );
                        state.stack.push((scrut_bound.clone(), scrut_ty.clone()));
                        let fallback_branch =
                            self.lift_stmts(rest, state, targets, fallthrough, outer_reads)?;
                        let expr = if matches!(scrut_ty, Ty::Option(_)) {
                            let inner_var = self.fresh("_nv");
                            Expr::MatchOption {
                                scrutinee: Box::new(scrut_bound),
                                none_branch: Box::new(fallback_branch.clone()),
                                some_var: inner_var.clone(),
                                some_ty: Ty::Variant(variant_name.clone()),
                                some_branch: Box::new(Expr::MatchVariantCase {
                                    variant_name,
                                    case_name,
                                    scrutinee: Box::new(Expr::Var(inner_var)),
                                    bind_var,
                                    bind_ty,
                                    matched_branch: Box::new(matched_branch),
                                    fallback_branch: Box::new(fallback_branch),
                                    result_ty: self.func_ret_ty.clone(),
                                }),
                                result_ty: self.func_ret_ty.clone(),
                            }
                        } else {
                            Expr::MatchVariantCase {
                                variant_name,
                                case_name,
                                scrutinee: Box::new(scrut_bound),
                                bind_var,
                                bind_ty,
                                matched_branch: Box::new(matched_branch),
                                fallback_branch: Box::new(fallback_branch),
                                result_ty: self.func_ret_ty.clone(),
                            }
                        };
                        return Ok(fold_bindings(binds, expr));
                    }
                    other => {
                        self.step_simple_op(other, rest.first(), &mut state, &mut binds)?;
                    }
                },
            }

            idx += 1;
        }

        let val = if matches!(fallthrough.branch_result_ty(), Ty::Unit) {
            None
        } else {
            Some(pop_val(&mut state.stack)?)
        };
        Ok(fold_bindings(
            binds,
            self.emit_jump(fallthrough, val, &state.locals),
        ))
    }

    fn extract_variant_cast(
        &self,
        scrut_ty: &Ty,
        to_ty: &Ty,
    ) -> Result<(String, String, Ty), TranspileError> {
        let base_ty = match scrut_ty {
            Ty::Option(inner) => inner.as_ref(),
            other => other,
        };
        let target_ty = match to_ty {
            Ty::Option(inner) => inner.as_ref(),
            other => other,
        };
        match (base_ty, target_ty) {
            (Ty::Variant(vname), Ty::Struct(sub))
                if self.ctx.struct_to_variant.get(sub).is_some_and(|v| v == vname) =>
            {
                Ok((vname.clone(), sub.clone(), Ty::Struct(sub.clone())))
            }
            _ => Err(TranspileError::Unsupported {
                feature: "complex-subtyping",
                detail: format!("unsupported cast from {scrut_ty:?} to {to_ty:?}"),
            }),
        }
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

    #[expect(
        clippy::too_many_arguments,
        reason = "block lifting threads continuation targets, fallthrough, and liveness sets"
    )]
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

    #[expect(
        clippy::too_many_arguments,
        reason = "loop lifting threads continuation targets, fallthrough, and liveness sets"
    )]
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
            loop_params.push((self.fresh("_u"), Ty::Unit));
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

    #[expect(
        clippy::too_many_arguments,
        reason = "CPS if-lifting threads condition, branches, continuation targets, and liveness sets"
    )]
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
            k_params.push((self.fresh("_u"), Ty::Unit));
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
        next: Option<&Stmt<'_>>,
        state: &mut LiftState,
        binds: &mut Vec<(String, Ty, Expr)>,
    ) -> Result<(), TranspileError> {
        let mut may_trap = false;
        match op {
            Operator::Nop => {}
            Operator::Drop => {
                let (expr, ty) = pop_val(&mut state.stack)?;
                if !is_trivial(&expr) {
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
                let slot_ty = state
                    .locals
                    .get(*local_index as usize)
                    .map(|(_, t)| t.clone())
                    .ok_or_else(|| {
                        TranspileError::InvalidIr(format!("unknown local {local_index}"))
                    })?;
                let coerced = self.ctx.coerce(expr, &ty, &slot_ty);
                let base = self.local_base_name(*local_index);
                let bound = self.bind_if_nontrivial(coerced, slot_ty.clone(), &base, binds);
                state.locals[*local_index as usize] = (bound, slot_ty);
            }
            Operator::LocalTee { local_index } => {
                let (expr, ty) = pop_val(&mut state.stack)?;
                let slot_ty = state
                    .locals
                    .get(*local_index as usize)
                    .map(|(_, t)| t.clone())
                    .ok_or_else(|| {
                        TranspileError::InvalidIr(format!("unknown local {local_index}"))
                    })?;
                let coerced = self.ctx.coerce(expr, &ty, &slot_ty);
                let base = self.local_base_name(*local_index);
                let bound = self.bind_if_nontrivial(coerced, slot_ty.clone(), &base, binds);
                state.locals[*local_index as usize] = (bound.clone(), slot_ty.clone());
                state.stack.push((bound, slot_ty));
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
                may_trap = true;
                push_binop(&mut state.stack, BinOp::DivS, IntWidth::I32)?;
            }
            Operator::I32DivU => {
                may_trap = true;
                push_binop(&mut state.stack, BinOp::DivU, IntWidth::I32)?;
            }
            Operator::I32RemS => {
                may_trap = true;
                push_binop(&mut state.stack, BinOp::RemS, IntWidth::I32)?;
            }
            Operator::I32RemU => {
                may_trap = true;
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
                may_trap = true;
                push_binop(&mut state.stack, BinOp::DivS, IntWidth::I64)?;
            }
            Operator::I64DivU => {
                may_trap = true;
                push_binop(&mut state.stack, BinOp::DivU, IntWidth::I64)?;
            }
            Operator::I64RemS => {
                may_trap = true;
                push_binop(&mut state.stack, BinOp::RemS, IntWidth::I64)?;
            }
            Operator::I64RemU => {
                may_trap = true;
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
                for fdef in sdef.fields.iter().rev() {
                    let (expr, ety) = pop_val(&mut state.stack)?;
                    fields.push(self.ctx.coerce(expr, &ety, &fdef.ty));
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
                let (target, target_ty) = pop_val(&mut state.stack)?;
                let target = if let Ty::Option(inner) = target_ty {
                    may_trap = true;
                    Expr::UnwrapNonNull {
                        elem_ty: *inner,
                        target: Box::new(target),
                    }
                } else {
                    target
                };
                state.stack.push((
                    Expr::StructGet {
                        struct_name: sdef.name.clone(),
                        field_name: fdef.name.clone(),
                        target: Box::new(target),
                    },
                    fdef.ty.clone(),
                ));
            }

            Operator::ArrayNew { array_type_index } => {
                let elem_ty = self.ctx.array_elem_ty(*array_type_index)?.clone();
                let (len, _) = pop_val(&mut state.stack)?;
                let (init, init_ty) = pop_val(&mut state.stack)?;
                let init = self.ctx.coerce(init, &init_ty, &elem_ty);
                state.stack.push((
                    Expr::ArrayNew {
                        elem_ty: elem_ty.clone(),
                        init: Box::new(init),
                        len: Box::new(len),
                    },
                    Ty::Array(Box::new(elem_ty)),
                ));
            }
            Operator::ArrayNewDefault { array_type_index } => {
                let elem_ty = self.ctx.array_elem_ty(*array_type_index)?.clone();
                let (len, _) = pop_val(&mut state.stack)?;
                let init = match &elem_ty {
                    Ty::I32 => Expr::IntLit {
                        width: IntWidth::I32,
                        value: 0,
                    },
                    Ty::I64 => Expr::IntLit {
                        width: IntWidth::I64,
                        value: 0,
                    },
                    Ty::Option(inner) => Expr::None {
                        elem_ty: (**inner).clone(),
                    },
                    other => {
                        return Err(TranspileError::Unsupported {
                            feature: "array-new-default",
                            detail: format!("no default value for array element type {other:?}"),
                        });
                    }
                };
                state.stack.push((
                    Expr::ArrayNew {
                        elem_ty: elem_ty.clone(),
                        init: Box::new(init),
                        len: Box::new(len),
                    },
                    Ty::Array(Box::new(elem_ty)),
                ));
            }
            Operator::ArrayNewFixed {
                array_type_index,
                array_size,
            } => {
                let elem_ty = self.ctx.array_elem_ty(*array_type_index)?.clone();
                let mut elements = Vec::with_capacity(*array_size as usize);
                for _ in 0..*array_size {
                    let (el, ety) = pop_val(&mut state.stack)?;
                    elements.push(self.ctx.coerce(el, &ety, &elem_ty));
                }
                elements.reverse();
                state.stack.push((
                    Expr::ArrayNewFixed {
                        elem_ty: elem_ty.clone(),
                        elements,
                    },
                    Ty::Array(Box::new(elem_ty)),
                ));
            }
            Operator::ArrayGet { array_type_index } => {
                may_trap = true;
                let elem_ty = self.ctx.array_elem_ty(*array_type_index)?.clone();
                let (index, _) = pop_val(&mut state.stack)?;
                let (array, array_ty) = pop_val(&mut state.stack)?;
                let array = if let Ty::Option(inner) = array_ty {
                    Expr::UnwrapNonNull {
                        elem_ty: *inner,
                        target: Box::new(array),
                    }
                } else {
                    array
                };
                state.stack.push((
                    Expr::ArrayGet {
                        elem_ty: elem_ty.clone(),
                        array: Box::new(array),
                        index: Box::new(index),
                    },
                    elem_ty,
                ));
            }
            Operator::ArrayLen => {
                let (array, array_ty) = pop_val(&mut state.stack)?;
                let array = if let Ty::Option(inner) = array_ty {
                    may_trap = true;
                    Expr::UnwrapNonNull {
                        elem_ty: *inner,
                        target: Box::new(array),
                    }
                } else {
                    array
                };
                state.stack.push((
                    Expr::ArrayLen {
                        array: Box::new(array),
                    },
                    Ty::I32,
                ));
            }

            Operator::RefNull { hty } => {
                let elem_ty = self.ctx.lift_heap_type(*hty)?;
                state.stack.push((
                    Expr::None {
                        elem_ty: elem_ty.clone(),
                    },
                    Ty::Option(Box::new(elem_ty)),
                ));
            }
            Operator::RefIsNull => {
                let (target, _) = pop_val(&mut state.stack)?;
                state
                    .stack
                    .push((Expr::IsNull(Box::new(target)), Ty::I32));
            }
            Operator::RefAsNonNull => {
                may_trap = true;
                let (target, target_ty) = pop_val(&mut state.stack)?;
                let Ty::Option(inner) = target_ty else {
                    return Err(TranspileError::InvalidIr(format!(
                        "ref.as_non_null expects Option type, got {target_ty:?}"
                    )));
                };
                state.stack.push((
                    Expr::UnwrapNonNull {
                        elem_ty: (*inner).clone(),
                        target: Box::new(target),
                    },
                    *inner,
                ));
            }
            Operator::RefTestNonNull { hty } => {
                let target_ty = self.ctx.lift_heap_type(*hty)?;
                let (scrutinee, scrut_ty) = pop_val(&mut state.stack)?;
                let (variant_name, case_name, _) =
                    self.extract_variant_cast(&scrut_ty, &target_ty)?;
                let expr = if matches!(scrut_ty, Ty::Option(_)) {
                    let v = self.fresh("_nv");
                    Expr::MatchOption {
                        scrutinee: Box::new(scrutinee),
                        none_branch: Box::new(Expr::IntLit {
                            width: IntWidth::I32,
                            value: 0,
                        }),
                        some_var: v.clone(),
                        some_ty: Ty::Variant(variant_name.clone()),
                        some_branch: Box::new(Expr::VariantTest {
                            variant_name,
                            case_name,
                            target: Box::new(Expr::Var(v)),
                        }),
                        result_ty: Ty::I32,
                    }
                } else {
                    Expr::VariantTest {
                        variant_name,
                        case_name,
                        target: Box::new(scrutinee),
                    }
                };
                state.stack.push((expr, Ty::I32));
            }
            Operator::RefCastNonNull { hty } => {
                may_trap = true;
                let target_ty = self.ctx.lift_heap_type(*hty)?;
                let (scrutinee, scrut_ty) = pop_val(&mut state.stack)?;
                let (variant_name, case_name, res_ty) =
                    self.extract_variant_cast(&scrut_ty, &target_ty)?;
                let target = if let Ty::Option(inner) = scrut_ty {
                    Expr::UnwrapNonNull {
                        elem_ty: *inner,
                        target: Box::new(scrutinee),
                    }
                } else {
                    scrutinee
                };
                state.stack.push((
                    Expr::VariantCast {
                        variant_name,
                        case_name,
                        target: Box::new(target),
                        result_ty: res_ty.clone(),
                    },
                    res_ty,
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
                for pty in callee.sig.params.iter().rev() {
                    let (arg, aty) = pop_val(&mut state.stack)?;
                    args.push(self.ctx.coerce(arg, &aty, pty));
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
                } else {
                    // An internal call can also reach the host or trap. Its
                    // transitive properties are not known until after lifting.
                    let dropped = matches!(next, Some(Stmt::Op(Operator::Drop)));
                    let prefix = if dropped { "_res" } else { "res" };
                    let ty = callee.sig.result.clone();
                    let value = self.bind_if_nontrivial(call_expr, ty.clone(), prefix, binds);
                    state.stack.push((value, ty));
                }
            }

            other => {
                return Err(TranspileError::Unsupported {
                    feature: operator_category(other),
                    detail: format!("{other:?}"),
                });
            }
        }
        // Wasm evaluates instructions before select or a jump can discard
        // their results. Keep only the computed value on the operand stack.
        if may_trap {
            self.can_trap = true;
            let (expr, ty) = pop_val(&mut state.stack)?;
            let value = self.bind_if_nontrivial(expr, ty.clone(), "_val", binds);
            state.stack.push((value, ty));
        }
        Ok(())
    }
}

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
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } | Expr::None { .. } => {
            0
        }
        Expr::CallCont { cont, args } => {
            usize::from(cont == target)
                + args.iter().map(|a| count_cont_calls(a, target)).sum::<usize>()
        }
        Expr::Call { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::EffectCall { args, .. }
        | Expr::ArrayNewFixed { elements: args, .. } => {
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
        Expr::BinOp { lhs, rhs, .. }
        | Expr::ArrayNew {
            init: lhs,
            len: rhs,
            ..
        }
        | Expr::ArrayGet {
            array: lhs,
            index: rhs,
            ..
        } => count_cont_calls(lhs, target) + count_cont_calls(rhs, target),
        Expr::UnOp { operand, .. }
        | Expr::Ok(operand)
        | Expr::ArrayLen { array: operand }
        | Expr::Some(operand)
        | Expr::IsNull(operand)
        | Expr::UnwrapNonNull {
            target: operand, ..
        }
        | Expr::VariantTest {
            target: operand, ..
        }
        | Expr::VariantCast {
            target: operand, ..
        } => count_cont_calls(operand, target),
        Expr::VariantNew { payload, .. } => payload
            .as_ref()
            .map_or(0, |p| count_cont_calls(p, target)),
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
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_branch,
            ..
        } => {
            count_cont_calls(scrutinee, target)
                + count_cont_calls(none_branch, target)
                + count_cont_calls(some_branch, target)
        }
        Expr::MatchVariantCase {
            scrutinee,
            matched_branch,
            fallback_branch,
            ..
        } => {
            count_cont_calls(scrutinee, target)
                + count_cont_calls(matched_branch, target)
                + count_cont_calls(fallback_branch, target)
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
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_var,
            some_ty,
            some_branch,
            result_ty,
        } => {
            if count_cont_calls(&none_branch, target) == 1 {
                Expr::MatchOption {
                    scrutinee,
                    none_branch: Box::new(inline_single_cont(
                        *none_branch,
                        target,
                        params,
                        cont_body,
                    )),
                    some_var,
                    some_ty,
                    some_branch,
                    result_ty,
                }
            } else {
                Expr::MatchOption {
                    scrutinee,
                    none_branch,
                    some_var,
                    some_ty,
                    some_branch: Box::new(inline_single_cont(
                        *some_branch,
                        target,
                        params,
                        cont_body,
                    )),
                    result_ty,
                }
            }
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
            if count_cont_calls(&matched_branch, target) == 1 {
                Expr::MatchVariantCase {
                    variant_name,
                    case_name,
                    scrutinee,
                    bind_var,
                    bind_ty,
                    matched_branch: Box::new(inline_single_cont(
                        *matched_branch,
                        target,
                        params,
                        cont_body,
                    )),
                    fallback_branch,
                    result_ty,
                }
            } else {
                Expr::MatchVariantCase {
                    variant_name,
                    case_name,
                    scrutinee,
                    bind_var,
                    bind_ty,
                    matched_branch,
                    fallback_branch: Box::new(inline_single_cont(
                        *fallback_branch,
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
        Operator::CallIndirect { .. } => "indirect-call",
        Operator::GlobalGet { .. } | Operator::GlobalSet { .. } => "globals",
        Operator::StructSet { .. } | Operator::ArraySet { .. } => "mutable-gc-field",
        Operator::ArrayCopy { .. }
        | Operator::ArrayFill { .. }
        | Operator::ArrayGetS { .. }
        | Operator::ArrayGetU { .. } => "wasmgc-array-op",
        _ => "instruction",
    }
}

// ---------------------------------------------------------------------------
// Pass 3: Effect propagation, recursion/fuel detection, trap propagation & lowering.
// ---------------------------------------------------------------------------

fn propagate_effects(functions: &mut [FuncDef]) {
    let mut effectful: HashSet<String> = functions
        .iter()
        .filter(|f| f.uses_effects)
        .map(|f| f.name.clone())
        .collect();

    loop {
        let mut changed = false;
        for func in functions.iter_mut() {
            if !func.uses_effects && expr_calls_any(&func.body, &effectful, true) {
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

fn expr_calls_any(expr: &Expr, targets: &HashSet<String>, match_effects: bool) -> bool {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } | Expr::None { .. } => {
            false
        }
        Expr::EffectCall { args, .. } => {
            match_effects || args.iter().any(|a| expr_calls_any(a, targets, match_effects))
        }
        Expr::Call { func, args } => {
            targets.contains(func)
                || args
                    .iter()
                    .any(|a| expr_calls_any(a, targets, match_effects))
        }
        Expr::CallCont { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::ArrayNewFixed { elements: args, .. } => args
            .iter()
            .any(|a| expr_calls_any(a, targets, match_effects)),
        Expr::Let { value, body, .. } | Expr::TryLet { value, body, .. } => {
            expr_calls_any(value, targets, match_effects)
                || expr_calls_any(body, targets, match_effects)
        }
        Expr::LetFun { fun_body, body, .. } => {
            expr_calls_any(fun_body, targets, match_effects)
                || expr_calls_any(body, targets, match_effects)
        }
        Expr::LetFix {
            loop_body, body, ..
        } => {
            expr_calls_any(loop_body, targets, match_effects)
                || expr_calls_any(body, targets, match_effects)
        }
        Expr::BinOp { lhs, rhs, .. }
        | Expr::ArrayNew {
            init: lhs,
            len: rhs,
            ..
        }
        | Expr::ArrayGet {
            array: lhs,
            index: rhs,
            ..
        } => {
            expr_calls_any(lhs, targets, match_effects)
                || expr_calls_any(rhs, targets, match_effects)
        }
        Expr::UnOp { operand, .. }
        | Expr::Ok(operand)
        | Expr::ArrayLen { array: operand }
        | Expr::Some(operand)
        | Expr::IsNull(operand)
        | Expr::UnwrapNonNull {
            target: operand, ..
        }
        | Expr::VariantTest {
            target: operand, ..
        }
        | Expr::VariantCast {
            target: operand, ..
        } => expr_calls_any(operand, targets, match_effects),
        Expr::VariantNew { payload, .. } => payload
            .as_ref()
            .is_some_and(|p| expr_calls_any(p, targets, match_effects)),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_calls_any(cond, targets, match_effects)
                || expr_calls_any(then_branch, targets, match_effects)
                || expr_calls_any(else_branch, targets, match_effects)
        }
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_branch,
            ..
        } => {
            expr_calls_any(scrutinee, targets, match_effects)
                || expr_calls_any(none_branch, targets, match_effects)
                || expr_calls_any(some_branch, targets, match_effects)
        }
        Expr::MatchVariantCase {
            scrutinee,
            matched_branch,
            fallback_branch,
            ..
        } => {
            expr_calls_any(scrutinee, targets, match_effects)
                || expr_calls_any(matched_branch, targets, match_effects)
                || expr_calls_any(fallback_branch, targets, match_effects)
        }
        Expr::Switch {
            scrutinee,
            cases,
            default,
            ..
        } => {
            expr_calls_any(scrutinee, targets, match_effects)
                || cases
                    .iter()
                    .any(|c| expr_calls_any(c, targets, match_effects))
                || expr_calls_any(default, targets, match_effects)
        }
        Expr::StructNew { fields, .. } => fields
            .iter()
            .any(|f| expr_calls_any(f, targets, match_effects)),
        Expr::StructGet { target, .. } => expr_calls_any(target, targets, match_effects),
    }
}

fn collect_direct_calls(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::Trap { .. } | Expr::None { .. } => {}
        Expr::Call { func, args } => {
            out.insert(func.clone());
            for a in args {
                collect_direct_calls(a, out);
            }
        }
        Expr::CallCont { args, .. }
        | Expr::CallLoop { args, .. }
        | Expr::EffectCall { args, .. }
        | Expr::ArrayNewFixed { elements: args, .. } => {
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
        Expr::BinOp { lhs, rhs, .. }
        | Expr::ArrayNew {
            init: lhs,
            len: rhs,
            ..
        }
        | Expr::ArrayGet {
            array: lhs,
            index: rhs,
            ..
        } => {
            collect_direct_calls(lhs, out);
            collect_direct_calls(rhs, out);
        }
        Expr::UnOp { operand, .. }
        | Expr::Ok(operand)
        | Expr::ArrayLen { array: operand }
        | Expr::Some(operand)
        | Expr::IsNull(operand)
        | Expr::UnwrapNonNull {
            target: operand, ..
        }
        | Expr::VariantTest {
            target: operand, ..
        }
        | Expr::VariantCast {
            target: operand, ..
        } => collect_direct_calls(operand, out),
        Expr::VariantNew { payload, .. } => {
            if let Some(p) = payload {
                collect_direct_calls(p, out);
            }
        }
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
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_branch,
            ..
        } => {
            collect_direct_calls(scrutinee, out);
            collect_direct_calls(none_branch, out);
            collect_direct_calls(some_branch, out);
        }
        Expr::MatchVariantCase {
            scrutinee,
            matched_branch,
            fallback_branch,
            ..
        } => {
            collect_direct_calls(scrutinee, out);
            collect_direct_calls(matched_branch, out);
            collect_direct_calls(fallback_branch, out);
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

fn detect_recursion(functions: &mut [FuncDef]) {
    let name_to_idx: HashMap<&str, usize> = functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    let mut callees = HashSet::new();
    for func in functions.iter() {
        callees.clear();
        collect_direct_calls(&func.body, &mut callees);
        adj.push(
            callees
                .iter()
                .filter_map(|name| name_to_idx.get(name.as_str()).copied())
                .collect(),
        );
    }

    let mut visited = vec![false; functions.len()];
    let mut stack = Vec::new();
    for (start, func) in functions.iter_mut().enumerate() {
        visited.fill(false);
        stack.clear();
        stack.extend_from_slice(&adj[start]);
        let mut recursive = false;
        while let Some(node) = stack.pop() {
            if node == start {
                recursive = true;
                break;
            }
            if !visited[node] {
                visited[node] = true;
                stack.extend_from_slice(&adj[node]);
            }
        }
        if recursive {
            func.is_recursive = true;
            func.uses_fuel = true;
            func.can_trap = true;
        }
    }
}

fn propagate_fuel(functions: &mut [FuncDef]) {
    let mut fueled: HashSet<String> = functions
        .iter()
        .filter(|f| f.uses_fuel)
        .map(|f| f.name.clone())
        .collect();

    loop {
        let mut changed = false;
        for func in functions.iter_mut() {
            if !func.uses_fuel && expr_calls_any(&func.body, &fueled, false) {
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
        Expr::IntLit { .. } | Expr::Var(_) | Expr::Unit | Expr::None { .. } => false,
        Expr::Trap { .. }
        | Expr::ArrayGet { .. }
        | Expr::UnwrapNonNull { .. }
        | Expr::VariantCast { .. } => true,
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
        | Expr::EffectCall { args, .. }
        | Expr::ArrayNewFixed { elements: args, .. } => {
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
        Expr::ArrayNew { init, len, .. } => {
            expr_calls_any_trap(init, trapping) || expr_calls_any_trap(len, trapping)
        }
        Expr::UnOp { operand, .. }
        | Expr::Ok(operand)
        | Expr::ArrayLen { array: operand }
        | Expr::Some(operand)
        | Expr::IsNull(operand)
        | Expr::VariantTest {
            target: operand, ..
        } => expr_calls_any_trap(operand, trapping),
        Expr::VariantNew { payload, .. } => payload
            .as_ref()
            .is_some_and(|p| expr_calls_any_trap(p, trapping)),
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
        Expr::MatchOption {
            scrutinee,
            none_branch,
            some_branch,
            ..
        } => {
            expr_calls_any_trap(scrutinee, trapping)
                || expr_calls_any_trap(none_branch, trapping)
                || expr_calls_any_trap(some_branch, trapping)
        }
        Expr::MatchVariantCase {
            scrutinee,
            matched_branch,
            fallback_branch,
            ..
        } => {
            expr_calls_any_trap(scrutinee, trapping)
                || expr_calls_any_trap(matched_branch, trapping)
                || expr_calls_any_trap(fallback_branch, trapping)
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

fn lower_traps(functions: &mut [FuncDef], scopes: Vec<NameScope>) {
    let trapping_funcs: HashSet<String> = functions
        .iter()
        .filter(|f| f.can_trap)
        .map(|f| f.name.clone())
        .collect();
    let func_ret_tys: HashMap<String, Ty> = functions
        .iter()
        .map(|f| (f.name.clone(), f.result.clone()))
        .collect();

    for (func, names) in functions.iter_mut().zip(scopes) {
        if !func.can_trap {
            continue;
        }
        let mut ctx = TrapLowerCtx {
            trapping_funcs: &trapping_funcs,
            func_ret_tys: &func_ret_tys,
            names,
            counter: 0,
        };
        let old_body = std::mem::replace(&mut func.body, Expr::Unit);
        func.body = ctx.lower_monadic(old_body);
    }
}

struct TrapLowerCtx<'a> {
    trapping_funcs: &'a HashSet<String>,
    func_ret_tys: &'a HashMap<String, Ty>,
    names: NameScope,
    counter: usize,
}

impl TrapLowerCtx<'_> {
    fn fresh(&mut self) -> String {
        let id = self.counter;
        self.counter += 1;
        self.names.fresh_unique(&format!("_try_{id}"))
    }

    fn is_direct_monadic(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Trap { .. }
            | Expr::Ok(_)
            | Expr::TryLet { .. }
            | Expr::CallCont { .. }
            | Expr::CallLoop { .. }
            | Expr::ArrayGet { .. }
            | Expr::UnwrapNonNull { .. }
            | Expr::VariantCast { .. } => true,
            Expr::BinOp { op, .. } => op.can_trap(),
            Expr::Call { func, .. } => self.trapping_funcs.contains(func),
            _ => false,
        }
    }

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
            Expr::MatchOption {
                scrutinee,
                none_branch,
                some_var,
                some_ty,
                some_branch,
                result_ty,
            } => {
                let mut binds = Vec::new();
                let pure_scrut = self.lower_pure(*scrutinee, &mut binds);
                let mon_none = self.lower_monadic(*none_branch);
                let mon_some = self.lower_monadic(*some_branch);
                let tail = Expr::MatchOption {
                    scrutinee: Box::new(pure_scrut),
                    none_branch: Box::new(mon_none),
                    some_var,
                    some_ty,
                    some_branch: Box::new(mon_some),
                    result_ty,
                };
                wrap_try_binds(binds, tail)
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
                let mut binds = Vec::new();
                let pure_scrut = self.lower_pure(*scrutinee, &mut binds);
                let mon_matched = self.lower_monadic(*matched_branch);
                let mon_fallback = self.lower_monadic(*fallback_branch);
                let tail = Expr::MatchVariantCase {
                    variant_name,
                    case_name,
                    scrutinee: Box::new(pure_scrut),
                    bind_var,
                    bind_ty,
                    matched_branch: Box::new(mon_matched),
                    fallback_branch: Box::new(mon_fallback),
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
            Expr::ArrayGet {
                elem_ty,
                array,
                index,
            } => {
                let array = self.lower_pure(*array, binds);
                let index = self.lower_pure(*index, binds);
                Expr::ArrayGet {
                    elem_ty,
                    array: Box::new(array),
                    index: Box::new(index),
                }
            }
            Expr::UnwrapNonNull { elem_ty, target } => {
                let target = self.lower_pure(*target, binds);
                Expr::UnwrapNonNull {
                    elem_ty,
                    target: Box::new(target),
                }
            }
            Expr::VariantCast {
                variant_name,
                case_name,
                target,
                result_ty,
            } => {
                let target = self.lower_pure(*target, binds);
                Expr::VariantCast {
                    variant_name,
                    case_name,
                    target: Box::new(target),
                    result_ty,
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

    fn lower_pure(&mut self, expr: Expr, binds: &mut Vec<(String, Ty, Expr)>) -> Expr {
        match expr {
            Expr::IntLit { .. }
            | Expr::Var(_)
            | Expr::Unit
            | Expr::None { .. }
            | Expr::TryLet { .. }
            | Expr::LetFun { .. }
            | Expr::LetFix { .. }
            | Expr::Switch { .. } => expr,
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
            Expr::ArrayNew { elem_ty, init, len } => {
                let init = self.lower_pure(*init, binds);
                let len = self.lower_pure(*len, binds);
                Expr::ArrayNew {
                    elem_ty,
                    init: Box::new(init),
                    len: Box::new(len),
                }
            }
            Expr::ArrayNewFixed { elem_ty, elements } => {
                let elements = elements
                    .into_iter()
                    .map(|e| self.lower_pure(e, binds))
                    .collect();
                Expr::ArrayNewFixed { elem_ty, elements }
            }
            Expr::ArrayGet {
                elem_ty,
                array,
                index,
            } => {
                let array = self.lower_pure(*array, binds);
                let index = self.lower_pure(*index, binds);
                let name = self.fresh();
                binds.push((
                    name.clone(),
                    elem_ty.clone(),
                    Expr::ArrayGet {
                        elem_ty,
                        array: Box::new(array),
                        index: Box::new(index),
                    },
                ));
                Expr::Var(name)
            }
            Expr::ArrayLen { array } => {
                let array = self.lower_pure(*array, binds);
                Expr::ArrayLen {
                    array: Box::new(array),
                }
            }
            Expr::Some(inner) => Expr::Some(Box::new(self.lower_pure(*inner, binds))),
            Expr::IsNull(inner) => Expr::IsNull(Box::new(self.lower_pure(*inner, binds))),
            Expr::UnwrapNonNull { elem_ty, target } => {
                let target = self.lower_pure(*target, binds);
                let name = self.fresh();
                binds.push((
                    name.clone(),
                    elem_ty.clone(),
                    Expr::UnwrapNonNull {
                        elem_ty,
                        target: Box::new(target),
                    },
                ));
                Expr::Var(name)
            }
            Expr::VariantNew {
                variant_name,
                case_name,
                payload,
            } => Expr::VariantNew {
                variant_name,
                case_name,
                payload: payload.map(|p| Box::new(self.lower_pure(*p, binds))),
            },
            Expr::VariantTest {
                variant_name,
                case_name,
                target,
            } => Expr::VariantTest {
                variant_name,
                case_name,
                target: Box::new(self.lower_pure(*target, binds)),
            },
            Expr::VariantCast {
                variant_name,
                case_name,
                target,
                result_ty,
            } => {
                let target = self.lower_pure(*target, binds);
                let name = self.fresh();
                binds.push((
                    name.clone(),
                    result_ty.clone(),
                    Expr::VariantCast {
                        variant_name,
                        case_name,
                        target: Box::new(target),
                        result_ty,
                    },
                ));
                Expr::Var(name)
            }
            Expr::UnOp { op, operand } => Expr::UnOp {
                op,
                operand: Box::new(self.lower_pure(*operand, binds)),
            },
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
            Expr::MatchOption {
                scrutinee,
                none_branch,
                some_var,
                some_ty,
                some_branch,
                result_ty,
            } => {
                if expr_calls_any_trap(&none_branch, self.trapping_funcs)
                    || expr_calls_any_trap(&some_branch, self.trapping_funcs)
                {
                    let scrutinee = self.lower_pure(*scrutinee, binds);
                    let mon_none = self.lower_monadic(*none_branch);
                    let mon_some = self.lower_monadic(*some_branch);
                    let name = self.fresh();
                    binds.push((
                        name.clone(),
                        result_ty.clone(),
                        Expr::MatchOption {
                            scrutinee: Box::new(scrutinee),
                            none_branch: Box::new(mon_none),
                            some_var,
                            some_ty,
                            some_branch: Box::new(mon_some),
                            result_ty,
                        },
                    ));
                    Expr::Var(name)
                } else {
                    let scrutinee = self.lower_pure(*scrutinee, binds);
                    Expr::MatchOption {
                        scrutinee: Box::new(scrutinee),
                        none_branch,
                        some_var,
                        some_ty,
                        some_branch,
                        result_ty,
                    }
                }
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
                if expr_calls_any_trap(&matched_branch, self.trapping_funcs)
                    || expr_calls_any_trap(&fallback_branch, self.trapping_funcs)
                {
                    let scrutinee = self.lower_pure(*scrutinee, binds);
                    let mon_m = self.lower_monadic(*matched_branch);
                    let mon_f = self.lower_monadic(*fallback_branch);
                    let name = self.fresh();
                    binds.push((
                        name.clone(),
                        result_ty.clone(),
                        Expr::MatchVariantCase {
                            variant_name,
                            case_name,
                            scrutinee: Box::new(scrutinee),
                            bind_var,
                            bind_ty,
                            matched_branch: Box::new(mon_m),
                            fallback_branch: Box::new(mon_f),
                            result_ty,
                        },
                    ));
                    Expr::Var(name)
                } else {
                    let scrutinee = self.lower_pure(*scrutinee, binds);
                    Expr::MatchVariantCase {
                        variant_name,
                        case_name,
                        scrutinee: Box::new(scrutinee),
                        bind_var,
                        bind_ty,
                        matched_branch,
                        fallback_branch,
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

        let mut_array_wat = "(module (type $A (array (mut i32))))";
        assert!(matches!(
            lift_wat(mut_array_wat),
            Err(TranspileError::Unsupported { feature: "mutable-struct-field", .. })
        ));

        let mem_import_wat = r#"(module (import "env" "mem" (memory 1)))"#;
        assert!(matches!(
            lift_wat(mem_import_wat),
            Err(TranspileError::Unsupported { feature: "non-function-import", .. })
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
            include_str!("../examples/loops.wat"),
        ] {
            let module = lift_wat(wat).expect("example should lift and self-validate");
            crate::check::validate_module(&module).expect("re-validation should pass");
        }
    }
}
