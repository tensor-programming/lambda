//! Zero-dependency WebAssembly Component Model (WIT) metadata parser.
//!
//! Lifts `record`, `variant`, `enum`, `type` aliases, and `interface` function
//! signatures (`bool`, ints, `string`, `option<T>`, `result<T, E>`, `list<T>`)
//! into strongly-typed IR definitions ready for Rocq/Coq emission.

use std::collections::{HashMap, HashSet};

use crate::error::TranspileError;
use crate::ir::{EffectDecl, FieldDef, Module, NameScope, StructDef, Ty, VariantCase, VariantDef};

/// Parses a standalone `.wit` document into a validated [`Module`] containing
/// its records, variants, and interface functions (as [`EffectDecl`]s).
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), lambda::TranspileError> {
/// let module = lambda::parse_wit("interface demo { ping: func(x: u32) -> bool; }")?;
/// assert_eq!(module.effects.len(), 1);
/// # Ok(())
/// # }
/// ```
///
/// # Errors
/// Returns [`TranspileError::InvalidIr`] on syntax errors, duplicate type names, or unknown type references.
pub fn parse_wit(source: &str) -> Result<Module, TranspileError> {
    let mut module = Module::default();
    merge_wit(&mut module, source)?;
    crate::check::validate_module(&module)?;
    Ok(module)
}

/// Parses WIT definitions and merges them into an existing [`Module`].
///
/// Identifiers are sanitized and disambiguated via [`NameScope`] so WIT records,
/// variants, fields, and functions never collide with existing module items or
/// reserved Rocq/Lean keywords.
///
/// # Errors
/// Returns [`TranspileError::InvalidIr`] on syntax errors or unknown type references.
pub fn merge_wit(module: &mut Module, source: &str) -> Result<(), TranspileError> {
    let tokens = tokenize(source)?;
    let mut parser = WitParser {
        tokens: tokens.into_iter().peekable(),
        raw_items: Vec::new(),
    };
    parser.parse_document()?;

    let mut type_scope = NameScope::new();
    let mut field_scope = NameScope::new();
    let mut eff_scope = NameScope::new();

    for st in &module.structs {
        type_scope.fresh_unique(&st.name);
        for f in &st.fields {
            field_scope.fresh_unique(&f.name);
        }
    }
    for v in &module.variants {
        type_scope.fresh_unique(&v.name);
    }
    for f in &module.functions {
        eff_scope.fresh_unique(&f.name);
    }
    for e in &module.effects {
        eff_scope.fresh_unique(&e.name);
    }

    // Pass 1: register raw type names -> sanitized IR names (reject duplicates fail-closed).
    let mut raw_types: HashMap<String, WitRawKind> = HashMap::new();
    let mut alias_order: Vec<String> = Vec::new();
    for item in &parser.raw_items {
        match item {
            RawItem::Record { name, .. } => {
                if raw_types.contains_key(name) {
                    return Err(TranspileError::InvalidIr(format!(
                        "duplicate wit type '{name}'"
                    )));
                }
                let ir_name = type_scope.fresh_unique(name);
                raw_types.insert(name.clone(), WitRawKind::Record(ir_name));
            }
            RawItem::Variant { name, .. } | RawItem::Enum { name, .. } => {
                if raw_types.contains_key(name) {
                    return Err(TranspileError::InvalidIr(format!(
                        "duplicate wit type '{name}'"
                    )));
                }
                let ir_name = type_scope.fresh_unique(name);
                raw_types.insert(name.clone(), WitRawKind::Variant(ir_name));
            }
            RawItem::TypeAlias { name, ty } => {
                if raw_types.contains_key(name) {
                    return Err(TranspileError::InvalidIr(format!(
                        "duplicate wit type '{name}'"
                    )));
                }
                raw_types.insert(name.clone(), WitRawKind::Alias(ty.clone()));
                alias_order.push(name.clone());
            }
            RawItem::Func { .. } => {}
        }
    }

    let resolve_ty = |raw: &RawTy| -> Result<Ty, TranspileError> {
        let mut visiting = HashSet::new();
        resolve_raw_ty(raw, &raw_types, &mut visiting)
    };

    // Pass 2: materialize records, variants, and interface functions.
    let mut new_structs = Vec::new();
    let mut new_variants = Vec::new();
    for item in &parser.raw_items {
        match item {
            RawItem::Record { name, fields } => {
                let Some(WitRawKind::Record(ir_name)) = raw_types.get(name) else {
                    return Err(TranspileError::InvalidIr(format!(
                        "missing wit record registration for '{name}'"
                    )));
                };
                let mut ir_fields = Vec::with_capacity(fields.len());
                for (fname, fty) in fields {
                    ir_fields.push(FieldDef {
                        name: field_scope.fresh_unique(fname),
                        ty: resolve_ty(fty)?,
                    });
                }
                new_structs.push(StructDef {
                    name: ir_name.clone(),
                    fields: ir_fields,
                    is_recursive: false,
                });
            }
            RawItem::Variant { name, cases } => {
                let Some(WitRawKind::Variant(ir_name)) = raw_types.get(name) else {
                    return Err(TranspileError::InvalidIr(format!(
                        "missing wit variant registration for '{name}'"
                    )));
                };
                let mut case_scope = NameScope::new();
                let mut ir_cases = Vec::with_capacity(cases.len());
                for (cname, payload) in cases {
                    let c_ir = case_scope.fresh_unique(cname);
                    let p_ty = payload.as_ref().map(resolve_ty).transpose()?;
                    ir_cases.push(VariantCase {
                        name: c_ir,
                        payload: p_ty,
                    });
                }
                new_variants.push(VariantDef {
                    name: ir_name.clone(),
                    cases: ir_cases,
                });
            }
            RawItem::Enum { name, cases } => {
                let Some(WitRawKind::Variant(ir_name)) = raw_types.get(name) else {
                    return Err(TranspileError::InvalidIr(format!(
                        "missing wit enum registration for '{name}'"
                    )));
                };
                let mut case_scope = NameScope::new();
                let ir_cases = cases
                    .iter()
                    .map(|c| VariantCase {
                        name: case_scope.fresh_unique(c),
                        payload: None,
                    })
                    .collect();
                new_variants.push(VariantDef {
                    name: ir_name.clone(),
                    cases: ir_cases,
                });
            }
            RawItem::Func {
                interface,
                name,
                params,
                result,
            } => {
                let mut param_scope = NameScope::new();
                let mut ir_params = Vec::with_capacity(params.len());
                for (pname, pty) in params {
                    ir_params.push((param_scope.fresh_unique(pname), resolve_ty(pty)?));
                }
                let ir_ret = match result {
                    Some(rt) => resolve_ty(rt)?,
                    None => Ty::Unit,
                };
                module.effects.push(EffectDecl {
                    module: interface.clone(),
                    name: eff_scope.fresh_unique(name),
                    params: ir_params,
                    result: ir_ret,
                    contract: None,
                });
            }
            RawItem::TypeAlias { .. } => {}
        }
    }

    // Validate all type aliases eagerly so broken aliases fail fast.
    for alias in alias_order {
        if let Some(WitRawKind::Alias(raw)) = raw_types.get(&alias) {
            let _ = resolve_ty(raw)?;
        }
    }

    // Detect recursive records/variants using O(1) map lookups and zero-alloc visit keys.
    let struct_map: HashMap<&str, &StructDef> = new_structs
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let variant_map: HashMap<&str, &VariantDef> = new_variants
        .iter()
        .map(|v| (v.name.as_str(), v))
        .collect();
    let recursive_flags: Vec<bool> = new_structs
        .iter()
        .map(|st| {
            st.fields
                .iter()
                .any(|f| ty_refs_struct(&f.ty, &st.name, &struct_map, &variant_map))
        })
        .collect();
    for (st, is_rec) in new_structs.iter_mut().zip(recursive_flags) {
        st.is_recursive = is_rec;
    }

    module.structs.extend(new_structs);
    module.variants.extend(new_variants);
    Ok(())
}

#[derive(Hash, PartialEq, Eq)]
enum VisitKey<'a> {
    Struct(&'a str),
    Variant(&'a str),
}

fn ty_refs_struct<'a>(
    ty: &'a Ty,
    target: &str,
    structs: &HashMap<&'a str, &'a StructDef>,
    variants: &HashMap<&'a str, &'a VariantDef>,
) -> bool {
    let mut visited = HashSet::new();
    ty_reaches(ty, target, structs, variants, &mut visited)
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
        Ty::Array(inner) | Ty::Option(inner) => {
            ty_reaches(inner, target, structs, variants, visited)
        }
        Ty::Result { ok, err } => {
            ty_reaches(ok, target, structs, variants, visited)
                || ty_reaches(err, target, structs, variants, visited)
        }
        Ty::I32 | Ty::I64 | Ty::Bool | Ty::Unit | Ty::String => false,
    }
}

#[derive(Debug, Clone)]
enum RawTy {
    Named(String),
    Option(Box<RawTy>),
    List(Box<RawTy>),
    Result {
        ok: Box<RawTy>,
        err: Box<RawTy>,
    },
    Unit,
}

enum RawItem {
    Record {
        name: String,
        fields: Vec<(String, RawTy)>,
    },
    Variant {
        name: String,
        cases: Vec<(String, Option<RawTy>)>,
    },
    Enum {
        name: String,
        cases: Vec<String>,
    },
    TypeAlias {
        name: String,
        ty: RawTy,
    },
    Func {
        interface: String,
        name: String,
        params: Vec<(String, RawTy)>,
        result: Option<RawTy>,
    },
}

enum WitRawKind {
    Record(String),
    Variant(String),
    Alias(RawTy),
}

fn resolve_raw_ty(
    raw: &RawTy,
    raw_types: &HashMap<String, WitRawKind>,
    visiting: &mut HashSet<String>,
) -> Result<Ty, TranspileError> {
    match raw {
        RawTy::Unit => Ok(Ty::Unit),
        RawTy::Option(inner) => Ok(Ty::Option(Box::new(resolve_raw_ty(
            inner, raw_types, visiting,
        )?))),
        RawTy::List(inner) => Ok(Ty::Array(Box::new(resolve_raw_ty(
            inner, raw_types, visiting,
        )?))),
        RawTy::Result { ok, err } => Ok(Ty::Result {
            ok: Box::new(resolve_raw_ty(ok, raw_types, visiting)?),
            err: Box::new(resolve_raw_ty(err, raw_types, visiting)?),
        }),
        RawTy::Named(name) => match name.as_str() {
            "bool" | "u8" | "u16" | "u32" | "s8" | "s16" | "s32" => Ok(Ty::I32),
            "u64" | "s64" => Ok(Ty::I64),
            "string" => Ok(Ty::String),
            "_" => Ok(Ty::Unit),
            other => {
                let entry = raw_types.get(other).ok_or_else(|| {
                    TranspileError::InvalidIr(format!("unknown wit type '{other}'"))
                })?;
                match entry {
                    WitRawKind::Record(ir_name) => Ok(Ty::Struct(ir_name.clone())),
                    WitRawKind::Variant(ir_name) => Ok(Ty::Variant(ir_name.clone())),
                    WitRawKind::Alias(target) => {
                        if !visiting.insert(other.to_string()) {
                            return Err(TranspileError::InvalidIr(format!(
                                "cyclic wit type alias '{other}'"
                            )));
                        }
                        let ty = resolve_raw_ty(target, raw_types, visiting)?;
                        visiting.remove(other);
                        Ok(ty)
                    }
                }
            }
        },
    }
}

// Cleanly avoid the duplicate local `RawKind` above by wrapping in a small module helper.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LAngle,
    RAngle,
    Colon,
    Semi,
    Comma,
    Eq,
    Arrow,
}

fn tokenize(source: &str) -> Result<Vec<Tok>, TranspileError> {
    let mut tokens = Vec::new();
    let bytes = source.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if ch == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i += 2;
            continue;
        }
        match ch {
            '{' => {
                tokens.push(Tok::LBrace);
                i += 1;
            }
            '}' => {
                tokens.push(Tok::RBrace);
                i += 1;
            }
            '(' => {
                tokens.push(Tok::LParen);
                i += 1;
            }
            ')' => {
                tokens.push(Tok::RParen);
                i += 1;
            }
            '<' => {
                tokens.push(Tok::LAngle);
                i += 1;
            }
            '>' => {
                tokens.push(Tok::RAngle);
                i += 1;
            }
            ':' => {
                tokens.push(Tok::Colon);
                i += 1;
            }
            ';' => {
                tokens.push(Tok::Semi);
                i += 1;
            }
            ',' => {
                tokens.push(Tok::Comma);
                i += 1;
            }
            '=' => {
                tokens.push(Tok::Eq);
                i += 1;
            }
            '-' if i + 1 < bytes.len() && bytes[i + 1] == b'>' => {
                tokens.push(Tok::Arrow);
                i += 2;
            }
            c if c.is_ascii_alphanumeric() || c == '_' || c == '%' || c == '@' || c == '.' => {
                let start = i;
                while i < bytes.len() {
                    let next = bytes[i] as char;
                    if next.is_ascii_alphanumeric()
                        || next == '-'
                        || next == '_'
                        || next == '@'
                        || next == '.'
                    {
                        i += 1;
                    } else {
                        break;
                    }
                }
                tokens.push(Tok::Ident(source[start..i].to_string()));
            }
            other => {
                return Err(TranspileError::InvalidIr(format!(
                    "unexpected character '{other}' in wit source"
                )));
            }
        }
    }
    Ok(tokens)
}

struct WitParser {
    tokens: std::iter::Peekable<std::vec::IntoIter<Tok>>,
    raw_items: Vec<RawItem>,
}

impl WitParser {
    fn peek(&mut self) -> Option<&Tok> {
        self.tokens.peek()
    }

    fn next(&mut self) -> Result<Tok, TranspileError> {
        self.tokens
            .next()
            .ok_or_else(|| TranspileError::InvalidIr("unexpected end of wit input".to_string()))
    }

    fn expect(&mut self, expected: &Tok) -> Result<(), TranspileError> {
        let got = self.next()?;
        if &got == expected {
            Ok(())
        } else {
            Err(TranspileError::InvalidIr(format!(
                "wit syntax error: expected {expected:?}, got {got:?}"
            )))
        }
    }

    fn expect_ident(&mut self) -> Result<String, TranspileError> {
        match self.next()? {
            Tok::Ident(s) => Ok(s),
            other => Err(TranspileError::InvalidIr(format!(
                "wit syntax error: expected identifier, got {other:?}"
            ))),
        }
    }

    fn parse_document(&mut self) -> Result<(), TranspileError> {
        while let Some(tok) = self.peek() {
            match tok {
                Tok::Ident(kw) if kw == "package" => {
                    for t in self.tokens.by_ref() {
                        if matches!(t, Tok::Semi) {
                            break;
                        }
                    }
                }
                Tok::Ident(kw) if kw == "interface" => {
                    let _ = self.tokens.next();
                    let iface_name = self.expect_ident()?;
                    self.expect(&Tok::LBrace)?;
                    while !matches!(self.peek(), Some(Tok::RBrace)) {
                        self.parse_item(&iface_name)?;
                    }
                    self.expect(&Tok::RBrace)?;
                }
                _ => {
                    self.parse_item("wit")?;
                }
            }
        }
        Ok(())
    }

    fn parse_item(&mut self, interface: &str) -> Result<(), TranspileError> {
        let head = self.expect_ident()?;
        match head.as_str() {
            "record" => {
                let name = self.expect_ident()?;
                self.expect(&Tok::LBrace)?;
                let mut fields = Vec::new();
                while !matches!(self.peek(), Some(Tok::RBrace)) {
                    let fname = self.expect_ident()?;
                    self.expect(&Tok::Colon)?;
                    let fty = self.parse_ty()?;
                    fields.push((fname, fty));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        let _ = self.tokens.next();
                    }
                }
                self.expect(&Tok::RBrace)?;
                self.raw_items.push(RawItem::Record { name, fields });
            }
            "variant" => {
                let name = self.expect_ident()?;
                self.expect(&Tok::LBrace)?;
                let mut cases = Vec::new();
                while !matches!(self.peek(), Some(Tok::RBrace)) {
                    let cname = self.expect_ident()?;
                    let payload = if matches!(self.peek(), Some(Tok::LParen)) {
                        let _ = self.tokens.next();
                        let ty = self.parse_ty()?;
                        self.expect(&Tok::RParen)?;
                        Some(ty)
                    } else {
                        None
                    };
                    cases.push((cname, payload));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        let _ = self.tokens.next();
                    }
                }
                self.expect(&Tok::RBrace)?;
                self.raw_items.push(RawItem::Variant { name, cases });
            }
            "enum" => {
                let name = self.expect_ident()?;
                self.expect(&Tok::LBrace)?;
                let mut cases = Vec::new();
                while !matches!(self.peek(), Some(Tok::RBrace)) {
                    cases.push(self.expect_ident()?);
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        let _ = self.tokens.next();
                    }
                }
                self.expect(&Tok::RBrace)?;
                self.raw_items.push(RawItem::Enum { name, cases });
            }
            "type" => {
                let name = self.expect_ident()?;
                self.expect(&Tok::Eq)?;
                let ty = self.parse_ty()?;
                self.expect(&Tok::Semi)?;
                self.raw_items.push(RawItem::TypeAlias { name, ty });
            }
            _ => {
                self.expect(&Tok::Colon)?;
                let kw = self.expect_ident()?;
                if kw != "func" {
                    return Err(TranspileError::InvalidIr(format!(
                        "wit syntax error: expected 'func' after '{head}:', got '{kw}'"
                    )));
                }
                self.expect(&Tok::LParen)?;
                let mut params = Vec::new();
                while !matches!(self.peek(), Some(Tok::RParen)) {
                    let pname = self.expect_ident()?;
                    self.expect(&Tok::Colon)?;
                    let pty = self.parse_ty()?;
                    params.push((pname, pty));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        let _ = self.tokens.next();
                    }
                }
                self.expect(&Tok::RParen)?;
                let result = if matches!(self.peek(), Some(Tok::Arrow)) {
                    let _ = self.tokens.next();
                    Some(self.parse_ty()?)
                } else {
                    None
                };
                self.expect(&Tok::Semi)?;
                self.raw_items.push(RawItem::Func {
                    interface: interface.to_string(),
                    name: head,
                    params,
                    result,
                });
            }
        }
        Ok(())
    }

    fn parse_ty(&mut self) -> Result<RawTy, TranspileError> {
        let name = self.expect_ident()?;
        match name.as_str() {
            "option" => {
                self.expect(&Tok::LAngle)?;
                let inner = self.parse_ty()?;
                self.expect(&Tok::RAngle)?;
                Ok(RawTy::Option(Box::new(inner)))
            }
            "list" => {
                self.expect(&Tok::LAngle)?;
                let inner = self.parse_ty()?;
                self.expect(&Tok::RAngle)?;
                Ok(RawTy::List(Box::new(inner)))
            }
            "result" => {
                if !matches!(self.peek(), Some(Tok::LAngle)) {
                    return Ok(RawTy::Result {
                        ok: Box::new(RawTy::Unit),
                        err: Box::new(RawTy::Unit),
                    });
                }
                let _ = self.tokens.next();
                let first = self.parse_ty()?;
                let second = if matches!(self.peek(), Some(Tok::Comma)) {
                    let _ = self.tokens.next();
                    self.parse_ty()?
                } else {
                    RawTy::Unit
                };
                self.expect(&Tok::RAngle)?;
                Ok(RawTy::Result {
                    ok: Box::new(first),
                    err: Box::new(second),
                })
            }
            _ => Ok(RawTy::Named(name)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_wit_records_variants_enums_and_funcs() {
        let wit = r#"
            package demo:ledger@0.1.0;

            // Business domain types
            interface ledger {
                enum status { active, frozen, closed }
                variant tx-error {
                    insufficient-funds(u64),
                    account-closed,
                }
                record account-info {
                    owner: string,
                    balance: u64,
                    status: status,
                    tags: list<u32>,
                    note: option<string>,
                }
                type tx-result = result<u64, tx-error>;
                transfer: func(from: u64, to: u64, amt: u64) -> tx-result;
                audit: func(msg: string);
            }
        "#;
        let m = parse_wit(wit).expect("wit should parse and validate");
        assert_eq!(m.structs.len(), 1);
        assert_eq!(m.structs[0].name, "account_info");
        assert_eq!(m.variants.len(), 2);
        assert_eq!(m.effects.len(), 2);
        assert_eq!(m.effects[0].name, "transfer");
        assert!(matches!(m.effects[0].result, Ty::Result { .. }));
        assert_eq!(m.effects[1].result, Ty::Unit);
    }

    #[test]
    fn rejects_unknown_and_cyclic_wit_types() {
        let unknown = "interface x { f: func(a: nope); }";
        assert!(parse_wit(unknown).is_err());

        let cyclic = "interface x { type a = b; type b = a; }";
        assert!(parse_wit(cyclic).is_err());

        let dup = "interface x { record foo { a: u32 } enum foo { bar } }";
        assert!(parse_wit(dup).is_err());
    }
}
