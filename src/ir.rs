//! Strongly-typed functional intermediate representation (IR).
//!
//! Designed as a small, pure, homoiconic core that emits cleanly to S-expressions,
//! Lean 4, and Rocq (Coq).

use std::collections::HashSet;

/// Bit width of an integer scalar operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntWidth {
    /// 32-bit integer.
    I32,
    /// 64-bit integer.
    I64,
}

/// Static type in the functional IR.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// 32-bit integer scalar.
    I32,
    /// 64-bit integer scalar.
    I64,
    /// Boolean value (reserved for future typed boolean operations).
    Bool,
    /// Unit type for void-returning functions.
    Unit,
    /// UTF-8 string type (Component Model / WIT `string`).
    String,
    /// Immutable WasmGC array / WIT `list<T>`.
    Array(Box<Ty>),
    /// Nullable WasmGC reference `(ref null $T)` / WIT `option<T>`.
    Option(Box<Ty>),
    /// Component Model / WIT `result<T, E>` (distinct from the `WasmRes` trap monad).
    Result {
        /// Success payload type.
        ok: Box<Ty>,
        /// Error payload type.
        err: Box<Ty>,
    },
    /// Named WasmGC struct type.
    Struct(String),
    /// Named variant / tagged union type (WasmGC subtype family or WIT `variant`/`enum`).
    Variant(String),
}

impl Ty {
    /// Returns the integer width if this type is an integer scalar.
    #[must_use]
    pub const fn int_width(&self) -> Option<IntWidth> {
        match self {
            Self::I32 => Some(IntWidth::I32),
            Self::I64 => Some(IntWidth::I64),
            Self::Bool
            | Self::Unit
            | Self::String
            | Self::Array(_)
            | Self::Option(_)
            | Self::Result { .. }
            | Self::Struct(_)
            | Self::Variant(_) => None,
        }
    }
}

/// Field declaration inside a [`StructDef`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDef {
    /// Field name.
    pub name: String,
    /// Field type.
    pub ty: Ty,
}

/// Algebraic product (struct) type definition lifted from WasmGC or WIT `record`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    /// Canonical struct name.
    pub name: String,
    /// Ordered list of fields.
    pub fields: Vec<FieldDef>,
    /// Whether this struct participates in a recursive type cycle (emitted as `Inductive` in Rocq).
    pub is_recursive: bool,
}

/// Single arm inside a [`VariantDef`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantCase {
    /// Case name (for WasmGC subtype variants, matches the subtype struct name).
    pub name: String,
    /// Optional payload type (`None` for unit/enum cases).
    pub payload: Option<Ty>,
}

/// Tagged union / sum type definition lifted from a WasmGC subtype hierarchy or WIT `variant`/`enum`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantDef {
    /// Canonical variant name.
    pub name: String,
    /// Ordered list of cases.
    pub cases: Vec<VariantCase>,
}

/// Specification contract attached to an [`EffectDecl`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectContract {
    /// Parameter names bound in the contract's `requires` / `ensures` formulas.
    pub param_names: Vec<String>,
    /// Precondition propositions (Rocq/Coq `Prop` expressions).
    pub requires: Vec<String>,
    /// Postcondition propositions as `(result_binder, prop_expr)` pairs.
    pub ensures: Vec<(String, String)>,
}

/// External effect declaration lifted from a WebAssembly function import.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDecl {
    /// Wasm import module name (e.g., `"db"`).
    pub module: String,
    /// Wasm import field name (e.g., `"load_account"`).
    pub name: String,
    /// Parameter names and types.
    pub params: Vec<(String, Ty)>,
    /// Return type.
    pub result: Ty,
    /// Optional pre/post-condition contract attached via `--contracts`.
    pub contract: Option<EffectContract>,
}

/// Binary arithmetic, bitwise, or comparison operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// Signed/wrapping addition.
    Add,
    /// Signed/wrapping subtraction.
    Sub,
    /// Signed/wrapping multiplication.
    Mul,
    /// Signed truncating division.
    DivS,
    /// Unsigned division.
    DivU,
    /// Signed truncating remainder.
    RemS,
    /// Unsigned remainder.
    RemU,
    /// Bitwise AND.
    And,
    /// Bitwise OR.
    Or,
    /// Bitwise XOR.
    Xor,
    /// Shift left (shift count modulo bit width).
    Shl,
    /// Arithmetic (signed) shift right (shift count modulo bit width).
    ShrS,
    /// Logical (unsigned) shift right (shift count modulo bit width).
    ShrU,
    /// Rotate left (count modulo bit width).
    Rotl,
    /// Rotate right (count modulo bit width).
    Rotr,
    /// Equality comparison (`0` or `1`).
    Eq,
    /// Inequality comparison (`0` or `1`).
    Ne,
    /// Signed less-than comparison (`0` or `1`).
    LtS,
    /// Signed less-than-or-equal comparison (`0` or `1`).
    LeS,
    /// Signed greater-than comparison (`0` or `1`).
    GtS,
    /// Signed greater-than-or-equal comparison (`0` or `1`).
    GeS,
    /// Unsigned less-than comparison (`0` or `1`).
    LtU,
    /// Unsigned less-than-or-equal comparison (`0` or `1`).
    LeU,
    /// Unsigned greater-than comparison (`0` or `1`).
    GtU,
    /// Unsigned greater-than-or-equal comparison (`0` or `1`).
    GeU,
}

impl BinOp {
    /// Returns `true` if the operator produces an `i32` boolean (`0` or `1`).
    #[must_use]
    pub const fn is_comparison(self) -> bool {
        matches!(
            self,
            Self::Eq
                | Self::Ne
                | Self::LtS
                | Self::LeS
                | Self::GtS
                | Self::GeS
                | Self::LtU
                | Self::LeU
                | Self::GtU
                | Self::GeU
        )
    }

    /// Returns `true` if the operator can trap at runtime (division/remainder by zero or `INT_MIN / -1`).
    #[must_use]
    pub const fn can_trap(self) -> bool {
        matches!(self, Self::DivS | Self::DivU | Self::RemS | Self::RemU)
    }

    /// Returns the result type of applying this binary operator at `width`.
    #[must_use]
    pub const fn result_ty(self, width: IntWidth) -> Ty {
        if self.is_comparison() {
            Ty::I32
        } else {
            match width {
                IntWidth::I32 => Ty::I32,
                IntWidth::I64 => Ty::I64,
            }
        }
    }
}

/// Unary operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// Compare integer operand against zero (`0` or `1` as `i32`).
    Eqz(IntWidth),
    /// Count leading zero bits.
    Clz(IntWidth),
    /// Count trailing zero bits.
    Ctz(IntWidth),
    /// Count set (1) bits.
    Popcnt(IntWidth),
    /// Wrap `i64` to `i32` (low 32 bits).
    WrapI64,
    /// Sign-extend `i32` to `i64`.
    ExtendI32S,
    /// Zero-extend `i32` to `i64`.
    ExtendI32U,
    /// Sign-extend low 8 bits within an `i32` or `i64`.
    Extend8S(IntWidth),
    /// Sign-extend low 16 bits within an `i32` or `i64`.
    Extend16S(IntWidth),
    /// Sign-extend low 32 bits within an `i64`.
    Extend32S,
}

impl UnOp {
    /// Returns the static result type produced by this unary operator.
    #[must_use]
    pub const fn result_ty(self) -> Ty {
        match self {
            Self::Eqz(_) | Self::WrapI64 => Ty::I32,
            Self::ExtendI32S | Self::ExtendI32U | Self::Extend32S => Ty::I64,
            Self::Clz(w)
            | Self::Ctz(w)
            | Self::Popcnt(w)
            | Self::Extend8S(w)
            | Self::Extend16S(w) => match w {
                IntWidth::I32 => Ty::I32,
                IntWidth::I64 => Ty::I64,
            },
        }
    }
}

/// Kind of explicit trap raised by an [`Expr::Trap`] node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TrapKind {
    /// WebAssembly `unreachable` instruction.
    Unreachable,
    /// Fuel exhausted in a loop or recursive function.
    OutOfFuel,
    /// Array access index out of bounds.
    OutOfBounds,
    /// Dereference of a null WasmGC reference.
    NullRef,
    /// Failed WasmGC subtype cast (`ref.cast`).
    CastFailure,
}

/// Pure, strongly-typed functional expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    /// Integer literal with its source Wasm width.
    IntLit {
        /// Bit width.
        width: IntWidth,
        /// Signed integer value.
        value: i64,
    },
    /// Variable reference.
    Var(String),
    /// Immutable let-binding.
    Let {
        /// Bound variable name.
        name: String,
        /// Static type of the bound expression.
        ty: Ty,
        /// Bound value expression.
        value: Box<Expr>,
        /// Body expression where `name` is in scope.
        body: Box<Expr>,
    },
    /// Binary integer operation.
    BinOp {
        /// Operator kind.
        op: BinOp,
        /// Operand integer width.
        width: IntWidth,
        /// Left-hand operand.
        lhs: Box<Expr>,
        /// Right-hand operand.
        rhs: Box<Expr>,
    },
    /// Unary integer operation.
    UnOp {
        /// Operator kind.
        op: UnOp,
        /// Operand expression.
        operand: Box<Expr>,
    },
    /// Conditional expression (`cond != 0`).
    If {
        /// Condition expression (`i32`, non-zero means true).
        cond: Box<Expr>,
        /// Branch evaluated when `cond != 0`.
        then_branch: Box<Expr>,
        /// Branch evaluated when `cond == 0`.
        else_branch: Box<Expr>,
        /// Static result type of both branches.
        result_ty: Ty,
    },
    /// Construct a WasmGC struct value.
    StructNew {
        /// Struct type name.
        struct_name: String,
        /// Field values in declaration order.
        fields: Vec<Expr>,
    },
    /// Read a field from a WasmGC struct value.
    StructGet {
        /// Struct type name.
        struct_name: String,
        /// Field name.
        field_name: String,
        /// Struct value expression.
        target: Box<Expr>,
    },
    /// Allocate an immutable WasmGC array filled with `init` of length `len`.
    ArrayNew {
        /// Element type.
        elem_ty: Ty,
        /// Repeated initial element value.
        init: Box<Expr>,
        /// Length (`i32`, unsigned).
        len: Box<Expr>,
    },
    /// Allocate an immutable WasmGC array from fixed element expressions.
    ArrayNewFixed {
        /// Element type.
        elem_ty: Ty,
        /// Ordered element expressions.
        elements: Vec<Expr>,
    },
    /// Read an element from an immutable WasmGC array (traps with `OutOfBounds` if `index >= len`).
    ArrayGet {
        /// Element type.
        elem_ty: Ty,
        /// Array expression.
        array: Box<Expr>,
        /// Index expression (`i32`, unsigned).
        index: Box<Expr>,
    },
    /// Length of an immutable WasmGC array (`i32`).
    ArrayLen {
        /// Array expression.
        array: Box<Expr>,
    },
    /// Typed null reference (`None : option elem_ty`).
    None {
        /// Underlying non-null element type.
        elem_ty: Ty,
    },
    /// Wrap a non-null value as nullable (`Some v`).
    Some(Box<Expr>),
    /// Returns `1` (`i32`) if the nullable reference is null, else `0`.
    IsNull(Box<Expr>),
    /// Unwrap a nullable reference (traps with `NullRef` if `None`).
    UnwrapNonNull {
        /// Underlying non-null element type.
        elem_ty: Ty,
        /// Nullable reference expression.
        target: Box<Expr>,
    },
    /// Pattern match on a nullable reference (`option`).
    MatchOption {
        /// Nullable reference scrutinee.
        scrutinee: Box<Expr>,
        /// Branch evaluated when `None`.
        none_branch: Box<Expr>,
        /// Bound variable name for the unwrapped value when `Some`.
        some_var: String,
        /// Unwrapped value type.
        some_ty: Ty,
        /// Branch evaluated when `Some`.
        some_branch: Box<Expr>,
        /// Unwrapped result type of both branches.
        result_ty: Ty,
    },
    /// Construct a variant value (`Variant_Case` or `Variant_Case payload`).
    VariantNew {
        /// Variant type name.
        variant_name: String,
        /// Case name.
        case_name: String,
        /// Optional payload expression.
        payload: Option<Box<Expr>>,
    },
    /// Test whether a variant value matches `case_name` (`1` or `0` as `i32`).
    VariantTest {
        /// Variant type name.
        variant_name: String,
        /// Target case name.
        case_name: String,
        /// Variant value expression.
        target: Box<Expr>,
    },
    /// Downcast a variant value to `case_name` (traps with `CastFailure` if mismatched).
    VariantCast {
        /// Variant type name.
        variant_name: String,
        /// Target case name.
        case_name: String,
        /// Variant value expression.
        target: Box<Expr>,
        /// Payload type of `case_name`.
        result_ty: Ty,
    },
    /// Pattern match a single case of a variant (`br_on_cast`).
    MatchVariantCase {
        /// Variant type name.
        variant_name: String,
        /// Target case name.
        case_name: String,
        /// Variant value scrutinee.
        scrutinee: Box<Expr>,
        /// Bound variable name for the downcast payload on match.
        bind_var: String,
        /// Payload type of `case_name`.
        bind_ty: Ty,
        /// Branch evaluated when `scrutinee` matches `case_name`.
        matched_branch: Box<Expr>,
        /// Branch evaluated otherwise.
        fallback_branch: Box<Expr>,
        /// Unwrapped result type of both branches.
        result_ty: Ty,
    },
    /// Call an internal module function.
    Call {
        /// Callee function name.
        func: String,
        /// Argument expressions.
        args: Vec<Expr>,
    },
    /// Call an imported host effect function.
    EffectCall {
        /// Effect name matching [`EffectDecl::name`].
        effect: String,
        /// Argument expressions.
        args: Vec<Expr>,
    },
    /// Explicit runtime trap (emitted inside the `WasmRes` trap monad).
    Trap {
        /// Trap kind.
        kind: TrapKind,
        /// Phantom result type expected by the enclosing context.
        ty: Ty,
    },
    /// Successful value wrapped in the `WasmRes` trap monad.
    Ok(Box<Expr>),
    /// Monadic bind over a trapping expression (`wasm_bind value (fun name : ty => body)`).
    TryLet {
        /// Bound variable name.
        name: String,
        /// Static type of the unwrapped value.
        ty: Ty,
        /// Monadic (`WasmRes ty`) expression.
        value: Box<Expr>,
        /// Continuation returning a `WasmRes` expression.
        body: Box<Expr>,
    },
    /// Local join-point continuation (`let name (p0 : T0) ... : ret_ty := fun_body in body`).
    LetFun {
        /// Continuation identifier.
        name: String,
        /// Typed parameters (always non-empty; uses `("_u", Ty::Unit)` when carrying no values).
        params: Vec<(String, Ty)>,
        /// Unwrapped return type of the continuation body (emitted as `WasmRes ret_ty` when `can_trap`).
        ret_ty: Ty,
        /// Continuation body.
        fun_body: Box<Expr>,
        /// Expression in which `name` is in scope.
        body: Box<Expr>,
    },
    /// Jump to a local join-point continuation bound by [`Expr::LetFun`].
    CallCont {
        /// Continuation identifier.
        cont: String,
        /// Argument expressions.
        args: Vec<Expr>,
    },
    /// Local fuel-bounded loop (`let fix name (fuel : nat) (p0 : T0) ... : WasmRes ret_ty := ... in body`).
    LetFix {
        /// Loop identifier.
        name: String,
        /// Decremented fuel variable name in scope inside `loop_body`.
        fuel_param: String,
        /// Loop-carried state parameters (always non-empty).
        params: Vec<(String, Ty)>,
        /// Unwrapped result type (loop always returns `WasmRes ret_ty`).
        ret_ty: Ty,
        /// Body of one loop iteration (runs under `S fuel_param`).
        loop_body: Box<Expr>,
        /// Continuation expression in which `name` is in scope.
        body: Box<Expr>,
    },
    /// Jump into or back-edge to a local loop bound by [`Expr::LetFix`].
    CallLoop {
        /// Target loop identifier.
        loop_name: String,
        /// Loop-carried argument expressions.
        args: Vec<Expr>,
    },
    /// Multi-way integer dispatch lowered from `br_table`.
    Switch {
        /// Integer scrutinee expression.
        scrutinee: Box<Expr>,
        /// Case expressions indexed by `0, 1, ..., cases.len() - 1`.
        cases: Vec<Expr>,
        /// Default case expression.
        default: Box<Expr>,
        /// Unwrapped result type of every arm.
        result_ty: Ty,
    },
    /// Unit literal.
    Unit,
}

/// Function definition lifted from a WebAssembly function body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncDef {
    /// Canonical function name.
    pub name: String,
    /// Parameter names and types.
    pub params: Vec<(String, Ty)>,
    /// Return type (unwrapped; if `can_trap` is `true`, emitted as `WasmRes <result>`).
    pub result: Ty,
    /// Whether this function directly or transitively invokes any [`EffectDecl`].
    pub uses_effects: bool,
    /// Whether this function can directly or transitively trap at runtime.
    pub can_trap: bool,
    /// Whether this function requires a fuel parameter (loops, recursion, or transitive calls).
    pub uses_fuel: bool,
    /// Whether this function participates in a direct or mutual recursion cycle.
    pub is_recursive: bool,
    /// Pure functional body (effects are explicit `EffectCall` nodes; traps use `TryLet`/`Ok`/`Trap`).
    pub body: Expr,
}

/// Complete lifted module.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Module {
    /// Lifted WasmGC struct / WIT `record` definitions.
    pub structs: Vec<StructDef>,
    /// Lifted WasmGC subtype variant / WIT `variant` & `enum` definitions.
    pub variants: Vec<VariantDef>,
    /// Lifted imported host effects / WIT interface functions.
    pub effects: Vec<EffectDecl>,
    /// Lifted local functions.
    pub functions: Vec<FuncDef>,
    /// Exported `(export_name, internal_func_name)` pairs.
    pub exports: Vec<(String, String)>,
}

/// Reserved Rocq/Coq, Lean 4, and prelude identifiers escaped by [`sanitize_ident`].
// Sorted alphabetically so `RESERVED_IDENTS.binary_search` runs in O(log n).
const RESERVED_IDENTS: &[&str] = &[
    "Axiom", "Check", "Compute", "Definition", "Effects", "EffectsContract", "End", "Err", "Eval",
    "Fixpoint", "From", "IF", "Import", "Inductive", "Lemma", "Module", "None", "Ok", "Open",
    "Parameter", "Print", "Proof", "Prop", "Qed", "Record", "Require", "Scope", "Section", "Set",
    "Some", "Sort", "StateM", "StateResM", "Theorem", "Trap", "Type", "Variable", "WasmI32",
    "WasmI64", "WasmRes", "WitErr", "WitOk", "WitResult", "abbrev", "as", "at", "axiom", "bool",
    "break", "by", "class", "cofix", "continue", "def", "do", "eff", "else", "end", "exists",
    "exists2", "false", "fix", "for", "forall", "from", "fuel", "fuel_rec", "fun", "have", "if",
    "import", "in", "inductive", "instance", "lemma", "let", "list", "match", "mod", "mut",
    "namespace", "nat", "opaque", "open", "option", "partial", "private", "protected", "return",
    "show", "string", "structure", "then", "theorem", "true", "unit", "unsafe", "using", "where",
    "while", "with",
];

/// Sanitizes a Wasm/WIT identifier and escapes reserved Rocq, Lean 4, and prelude names.
///
/// # Examples
///
/// ```
/// assert_eq!(lambda::ir::sanitize_ident("foo-bar"), "foo_bar");
/// assert_eq!(lambda::ir::sanitize_ident("match"), "w_match");
/// ```
#[must_use]
pub fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for (idx, ch) in raw.chars().enumerate() {
        let valid = ch.is_ascii_alphanumeric() || ch == '_';
        if valid {
            if idx == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        return "_unnamed".to_string();
    }
    if RESERVED_IDENTS.binary_search(&out.as_str()).is_ok() {
        format!("w_{out}")
    } else {
        out
    }
}

/// Allocates collision-free sanitized identifiers within a single namespace.
#[derive(Debug, Default)]
pub struct NameScope {
    used: HashSet<String>,
}

impl NameScope {
    /// Creates an empty identifier scope.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Sanitizes `raw` and appends `_1`, `_2`, ... if the sanitized name is already taken.
    pub fn fresh_unique(&mut self, raw: &str) -> String {
        let base = sanitize_ident(raw);
        if self.used.insert(base.clone()) {
            return base;
        }
        let mut suffix = 1usize;
        loop {
            let candidate = format!("{base}_{suffix}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
            suffix += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_ident_normalizes_and_escapes_keywords() {
        assert!(RESERVED_IDENTS.is_sorted(), "RESERVED_IDENTS must stay sorted for binary_search");
        assert_eq!(sanitize_ident("can_withdraw"), "can_withdraw");
        assert_eq!(sanitize_ident("db/load-account.v1"), "db_load_account_v1");
        assert_eq!(sanitize_ident("0abc"), "_0abc");
        assert_eq!(sanitize_ident(""), "_unnamed");
        assert_eq!(sanitize_ident("match"), "w_match");
        assert_eq!(sanitize_ident("end"), "w_end");
        assert_eq!(sanitize_ident("Definition"), "w_Definition");
        assert_eq!(sanitize_ident("theorem"), "w_theorem");
        assert_eq!(sanitize_ident("WasmI32"), "w_WasmI32");
        assert_eq!(sanitize_ident("fuel"), "w_fuel");
    }

    #[test]
    fn name_scope_disambiguates_collisions() {
        let mut scope = NameScope::new();
        assert_eq!(scope.fresh_unique("foo-bar"), "foo_bar");
        assert_eq!(scope.fresh_unique("foo_bar"), "foo_bar_1");
        assert_eq!(scope.fresh_unique("foo.bar"), "foo_bar_2");
        assert_eq!(scope.fresh_unique("match"), "w_match");
        assert_eq!(scope.fresh_unique("w_match"), "w_match_1");
    }

    #[test]
    fn binop_and_unop_metadata_is_exact() {
        assert!(BinOp::DivS.can_trap());
        assert!(BinOp::DivU.can_trap());
        assert!(BinOp::RemS.can_trap());
        assert!(BinOp::RemU.can_trap());
        assert!(!BinOp::Add.can_trap());
        assert!(!BinOp::Rotl.can_trap());

        assert!(BinOp::LtU.is_comparison());
        assert!(BinOp::GeS.is_comparison());
        assert!(!BinOp::Shl.is_comparison());
        assert_eq!(BinOp::LtU.result_ty(IntWidth::I64), Ty::I32);
        assert_eq!(BinOp::Add.result_ty(IntWidth::I64), Ty::I64);

        assert_eq!(UnOp::WrapI64.result_ty(), Ty::I32);
        assert_eq!(UnOp::ExtendI32S.result_ty(), Ty::I64);
        assert_eq!(UnOp::ExtendI32U.result_ty(), Ty::I64);
        assert_eq!(UnOp::Extend32S.result_ty(), Ty::I64);
        assert_eq!(UnOp::Clz(IntWidth::I32).result_ty(), Ty::I32);
        assert_eq!(UnOp::Popcnt(IntWidth::I64).result_ty(), Ty::I64);

        assert_eq!(Ty::I32.int_width(), Some(IntWidth::I32));
        assert_eq!(Ty::I64.int_width(), Some(IntWidth::I64));
        assert_eq!(Ty::Unit.int_width(), None);
        assert_eq!(Ty::String.int_width(), None);
        assert_eq!(Ty::Struct("A".to_string()).int_width(), None);
        assert_eq!(Ty::Variant("V".to_string()).int_width(), None);
    }
}
