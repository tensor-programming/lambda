//! Zero-dependency parser for effect contract specifications (`.contracts`).
//!
//! Attaches formal pre- and post-conditions (`requires:` / `ensures(ret):`) to
//! [`EffectDecl`](crate::ir::EffectDecl) entries in a [`Module`], emitted as an
//! `EffectsContract` record in Rocq/Coq.
//!
//! # Grammar
//!
//! ```text
//! // Line comments start with `//`
//! effect db.load_account(id) {
//!   requires: bv_unsigned id <> 0;
//!   ensures(acct): bv_signed (balance acct) >= 0;
//! }
//! ```
//!
//! - Effect targets may be qualified (`module.name`) or unqualified (`name`).
//! - Multiple `requires:` and `ensures(ret):` clauses per effect are combined with `/\`.
//! - In `--effects stateful` mode, `s_in` and `s_out` are bound automatically in
//!   the generated `EffectsContract` propositions.

use crate::error::TranspileError;
use crate::ir::{EffectContract, Module, sanitize_ident};

/// Single parsed contract specification targeting one host effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedContract {
    /// Optional Wasm import module qualifier (e.g., `Some("db")` in `db.load_account`).
    pub module: Option<String>,
    /// Effect function name (e.g., `"load_account"`).
    pub name: String,
    /// Parsed pre/post-condition contract.
    pub contract: EffectContract,
}

/// Parses a `.contracts` specification string into a list of [`ParsedContract`]s.
///
/// # Errors
/// Returns [`TranspileError::InvalidIr`] on syntax errors or empty contract blocks.
pub fn parse_contracts(src: &str) -> Result<Vec<ParsedContract>, TranspileError> {
    let cleaned = strip_line_comments(src);
    let mut p = Parser::new(&cleaned);
    let mut out = Vec::new();
    while !p.is_eof() {
        out.push(p.parse_effect_block()?);
    }
    Ok(out)
}

/// Parses `contracts_src` and attaches each contract to its matching [`EffectDecl`](crate::ir::EffectDecl)
/// in `module`.
///
/// Fails closed if a contract targets an unknown effect, has an ambiguous unqualified name,
/// duplicates an existing contract, or mismatches the effect's parameter arity.
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), lambda::TranspileError> {
/// let wat = r#"(module (import "env" "get" (func (param i32) (result i32))))"#;
/// let mut module = lambda::lift_wat(wat)?;
/// lambda::apply_contracts(&mut module, "effect env.get(x) { ensures(r): bv_signed r >= 0; }")?;
/// assert!(module.effects[0].contract.is_some());
/// # Ok(())
/// # }
/// ```
///
/// # Errors
/// Returns [`TranspileError::InvalidIr`] if parsing or validation fails.
pub fn apply_contracts(module: &mut Module, contracts_src: &str) -> Result<(), TranspileError> {
    let parsed = parse_contracts(contracts_src)?;
    for item in parsed {
        let mut matches: Vec<usize> = Vec::new();
        for (idx, eff) in module.effects.iter().enumerate() {
            let name_ok = eff.name == item.name || eff.name == sanitize_ident(&item.name);
            let mod_ok = item
                .module
                .as_ref()
                .is_none_or(|m| eff.module == *m || eff.module == sanitize_ident(m));
            if name_ok && mod_ok {
                matches.push(idx);
            }
        }
        let target_idx = match matches.as_slice() {
            [] => {
                let target = match &item.module {
                    Some(m) => format!("{m}.{}", item.name),
                    None => item.name.clone(),
                };
                return Err(TranspileError::InvalidIr(format!(
                    "contract targets unknown effect '{target}'"
                )));
            }
            [only] => *only,
            _ => {
                return Err(TranspileError::InvalidIr(format!(
                    "ambiguous effect name '{}' in contract (qualify as module.name)",
                    item.name
                )));
            }
        };

        let eff = &mut module.effects[target_idx];
        if eff.contract.is_some() {
            return Err(TranspileError::InvalidIr(format!(
                "duplicate contract for effect '{}.{}'",
                eff.module, eff.name
            )));
        }
        if item.contract.param_names.len() != eff.params.len() {
            return Err(TranspileError::InvalidIr(format!(
                "contract for '{}.{}' declares {} parameter(s), but effect takes {}",
                eff.module,
                eff.name,
                item.contract.param_names.len(),
                eff.params.len()
            )));
        }
        eff.contract = Some(item.contract);
    }
    Ok(())
}

fn strip_line_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = match line.find("//") {
            Some(idx) => &line[..idx],
            None => line,
        };
        out.push_str(trimmed);
        out.push('\n');
    }
    out
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        let mut p = Self { src, pos: 0 };
        p.skip_ws();
        p
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn consume_char(&mut self, expected: char) -> Result<(), TranspileError> {
        self.skip_ws();
        if self.rest().starts_with(expected) {
            self.pos += expected.len_utf8();
            self.skip_ws();
            Ok(())
        } else {
            Err(TranspileError::InvalidIr(format!(
                "contract syntax error: expected '{expected}' near '{}'",
                self.preview()
            )))
        }
    }

    fn peek_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn preview(&self) -> &str {
        let end = self.rest().floor_char_boundary(32);
        self.rest()[..end].trim()
    }

    fn parse_ident(&mut self) -> Result<String, TranspileError> {
        self.skip_ws();
        let start = self.pos;
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(TranspileError::InvalidIr(format!(
                "contract syntax error: expected identifier near '{}'",
                self.preview()
            )));
        }
        let ident = self.src[start..self.pos].to_string();
        self.skip_ws();
        Ok(ident)
    }

    fn parse_until_semicolon(&mut self) -> Result<String, TranspileError> {
        self.skip_ws();
        let start = self.pos;
        let mut depth = 0usize;
        while let Some(ch) = self.rest().chars().next() {
            match ch {
                '(' => {
                    depth += 1;
                    self.pos += 1;
                }
                ')' => {
                    depth = depth.saturating_sub(1);
                    self.pos += 1;
                }
                ';' if depth == 0 => {
                    let body = self.src[start..self.pos].trim().to_string();
                    self.pos += 1;
                    self.skip_ws();
                    if body.is_empty() {
                        return Err(TranspileError::InvalidIr(
                            "contract syntax error: empty proposition before ';'".to_string(),
                        ));
                    }
                    return Ok(body);
                }
                _ => {
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(TranspileError::InvalidIr(
            "contract syntax error: unterminated clause (missing ';')".to_string(),
        ))
    }

    fn parse_effect_block(&mut self) -> Result<ParsedContract, TranspileError> {
        let kw = self.parse_ident()?;
        if kw != "effect" {
            return Err(TranspileError::InvalidIr(format!(
                "contract syntax error: expected 'effect', found '{kw}'"
            )));
        }

        let first = self.parse_ident()?;
        let (module, name) = if self.peek_char() == Some('.') {
            self.consume_char('.')?;
            let second = self.parse_ident()?;
            (Some(first), second)
        } else {
            (None, first)
        };

        self.consume_char('(')?;
        let mut param_names = Vec::new();
        if self.peek_char() != Some(')') {
            loop {
                param_names.push(sanitize_ident(&self.parse_ident()?));
                if self.peek_char() == Some(',') {
                    self.consume_char(',')?;
                } else {
                    break;
                }
            }
        }
        self.consume_char(')')?;
        self.consume_char('{')?;

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        while self.peek_char() != Some('}') {
            if self.is_eof() {
                return Err(TranspileError::InvalidIr(format!(
                    "contract syntax error: unterminated block for effect '{name}'"
                )));
            }
            let clause = self.parse_ident()?;
            match clause.as_str() {
                "requires" => {
                    self.consume_char(':')?;
                    let prop = self.parse_until_semicolon()?;
                    requires.push(prop);
                }
                "ensures" => {
                    self.consume_char('(')?;
                    let binder = sanitize_ident(&self.parse_ident()?);
                    self.consume_char(')')?;
                    self.consume_char(':')?;
                    let prop = self.parse_until_semicolon()?;
                    ensures.push((binder, prop));
                }
                other => {
                    return Err(TranspileError::InvalidIr(format!(
                        "contract syntax error: expected 'requires' or 'ensures', found '{other}'"
                    )));
                }
            }
        }
        self.consume_char('}')?;

        if requires.is_empty() && ensures.is_empty() {
            return Err(TranspileError::InvalidIr(format!(
                "contract for effect '{name}' must specify at least one requires/ensures clause"
            )));
        }

        Ok(ParsedContract {
            module,
            name,
            contract: EffectContract {
                param_names,
                requires,
                ensures,
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift_wat;

    const BANK_WAT: &str = include_str!("../examples/bank.wat");

    #[test]
    fn parses_and_applies_effect_contracts() {
        let spec = r#"
            // Banking effect contracts
            effect db.load_account(id) {
              requires: bv_unsigned id <> 0;
              ensures(acct): bv_signed (balance acct) >= 0;
            }
            effect save_balance(id, new_bal) {
              requires: bv_signed new_bal >= 0;
              ensures(ok): bv_unsigned ok = 1;
            }
        "#;

        let mut module = lift_wat(BANK_WAT).expect("bank.wat should lift");
        apply_contracts(&mut module, spec).expect("contracts should apply");

        let load = module.effects[0].contract.as_ref().expect("load contract");
        assert_eq!(load.param_names, vec!["id"]);
        assert_eq!(load.requires, vec!["bv_unsigned id <> 0"]);
        assert_eq!(
            load.ensures,
            vec![("acct".to_string(), "bv_signed (balance acct) >= 0".to_string())]
        );

        let save = module.effects[1].contract.as_ref().expect("save contract");
        assert_eq!(save.param_names, vec!["id", "new_bal"]);
    }

    #[test]
    fn rejects_unknown_effect_and_arity_mismatch() {
        let mut module = lift_wat(BANK_WAT).expect("bank.wat should lift");

        let unknown = "effect db.missing(x) { ensures(r): True; }";
        assert!(apply_contracts(&mut module, unknown).is_err());

        let bad_arity = "effect db.load_account(a, b) { ensures(r): True; }";
        assert!(apply_contracts(&mut module, bad_arity).is_err());

        let empty_block = "effect db.load_account(id) { }";
        assert!(apply_contracts(&mut module, empty_block).is_err());

        // Multi-byte UTF-8 characters straddling byte 32 must return Err, never panic.
        let utf8_err = "effect db.load_account(id) { requires: ∀ x, x ≠ 0 ∧ x ≤ 10 → x ≥ 0";
        assert!(apply_contracts(&mut module, utf8_err).is_err());
    }
}
