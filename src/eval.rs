//! Pure-Rust exact WebAssembly-semantics evaluator for the typed IR.
//!
//! Used for differential testing against real WebAssembly engines (e.g., V8/Node)
//! and against the generated Rocq/Coq formalization (`WasmBV.v`).

use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use thiserror::Error;

use crate::ir::{BinOp, Expr, IntWidth, Module, TrapKind, UnOp};

/// Runtime value produced by evaluating an IR expression.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Value {
    /// 32-bit WebAssembly integer (interpreted as signed or unsigned bit pattern).
    I32(i32),
    /// 64-bit WebAssembly integer (interpreted as signed or unsigned bit pattern).
    I64(i64),
    /// Boolean value.
    Bool(bool),
    /// Unit value.
    Unit,
    /// UTF-8 string value (WIT).
    String(String),
    /// Immutable WasmGC array / WIT `list<T>`.
    Array(Vec<Value>),
    /// Nullable WasmGC reference / WIT `option<T>`.
    Option(Option<Box<Value>>),
    /// Tagged union / variant value.
    Variant {
        /// Variant type name.
        variant: String,
        /// Case name.
        case: String,
        /// Optional payload value.
        payload: Option<Box<Value>>,
    },
    /// Immutable WasmGC struct instance.
    Struct {
        /// Struct type name.
        name: String,
        /// Ordered `(field_name, value)` pairs.
        fields: Vec<(String, Value)>,
    },
}

/// WebAssembly runtime trap raised during evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum EvalTrap {
    /// Integer division or remainder by zero.
    DivByZero,
    /// Signed integer division overflow (`INT_MIN / -1`).
    IntOverflow,
    /// Explicit `unreachable` instruction.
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

impl fmt::Display for EvalTrap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::DivByZero => "division by zero",
            Self::IntOverflow => "integer overflow",
            Self::Unreachable => "unreachable",
            Self::OutOfFuel => "out of fuel",
            Self::OutOfBounds => "index out of bounds",
            Self::NullRef => "null reference",
            Self::CastFailure => "cast failure",
        };
        f.write_str(msg)
    }
}

/// Default fuel used by [`eval_pure`] and [`eval_with_effects`].
pub const DEFAULT_FUEL: usize = 10_000;

/// Error returned by [`eval_pure`] or [`eval_with_effects`].
#[derive(Debug, Clone, Error, PartialEq, Eq)]
#[non_exhaustive]
pub enum EvalError {
    /// The evaluated WebAssembly code trapped.
    #[error("wasm trap: {0}")]
    Trap(EvalTrap),

    /// Requested function does not exist in the module.
    #[error("unknown function '{0}'")]
    UnknownFunction(String),

    /// Encountered an effect call without a handler.
    #[error("unhandled effect '{0}'")]
    UnhandledEffect(String),

    /// Value did not match the expected runtime type.
    #[error("type mismatch: {0}")]
    TypeMismatch(String),

    /// Variable or continuation was not bound in scope.
    #[error("unbound identifier '{0}'")]
    UnboundVar(String),
}

/// Evaluates a pure (non-effectful) function in `module`.
///
/// # Examples
///
/// ```
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// use lambda::eval::{Value, eval_pure};
///
/// let wat = r#"(module (func (export "add") (param i32 i32) (result i32)
///   (i32.add (local.get 0) (local.get 1))))"#;
/// let module = lambda::lift_wat(wat)?;
/// let out = eval_pure(&module, "add", &[Value::I32(2), Value::I32(3)])?;
/// assert_eq!(out, Value::I32(5));
/// # Ok(())
/// # }
/// ```
///
/// # Errors
/// Returns [`EvalError::Trap`] if execution traps, [`EvalError::UnhandledEffect`] if the
/// function attempts a host effect, [`EvalError::UnknownFunction`] if `func_name` is missing,
/// [`EvalError::TypeMismatch`] on argument/runtime type mismatch, or [`EvalError::UnboundVar`]
/// on malformed IR.
pub fn eval_pure(module: &Module, func_name: &str, args: &[Value]) -> Result<Value, EvalError> {
    eval_with_effects_and_fuel(module, func_name, args, DEFAULT_FUEL, &mut |name, _| {
        Err(EvalError::UnhandledEffect(name.to_string()))
    })
}

/// Evaluates a pure (non-effectful) function in `module` with an explicit fuel bound.
///
/// # Errors
/// Returns [`EvalError::Trap`] (including [`EvalTrap::OutOfFuel`]) if execution traps,
/// [`EvalError::UnhandledEffect`] if a host effect is invoked, [`EvalError::UnknownFunction`]
/// if `func_name` is missing, [`EvalError::TypeMismatch`] on type mismatch, or
/// [`EvalError::UnboundVar`] on malformed IR.
pub fn eval_pure_with_fuel(
    module: &Module,
    func_name: &str,
    args: &[Value],
    fuel: usize,
) -> Result<Value, EvalError> {
    eval_with_effects_and_fuel(module, func_name, args, fuel, &mut |name, _| {
        Err(EvalError::UnhandledEffect(name.to_string()))
    })
}

/// Evaluates a function in `module`, dispatching imported host effects to `on_effect`.
///
/// # Errors
/// Returns [`EvalError::Trap`] if execution traps, propagates any error returned by `on_effect`,
/// or returns [`EvalError::UnknownFunction`], [`EvalError::TypeMismatch`], or
/// [`EvalError::UnboundVar`] on invalid calls or malformed IR.
pub fn eval_with_effects<F>(
    module: &Module,
    func_name: &str,
    args: &[Value],
    on_effect: &mut F,
) -> Result<Value, EvalError>
where
    F: FnMut(&str, &[Value]) -> Result<Value, EvalError>,
{
    eval_with_effects_and_fuel(module, func_name, args, DEFAULT_FUEL, on_effect)
}

/// Evaluates a function in `module` with explicit fuel and effect handler.
///
/// # Errors
/// Returns [`EvalError::Trap`] (including [`EvalTrap::OutOfFuel`]) if execution traps,
/// propagates errors from `on_effect`, or returns [`EvalError::UnknownFunction`],
/// [`EvalError::TypeMismatch`], or [`EvalError::UnboundVar`].
pub fn eval_with_effects_and_fuel<F>(
    module: &Module,
    func_name: &str,
    args: &[Value],
    fuel: usize,
    on_effect: &mut F,
) -> Result<Value, EvalError>
where
    F: FnMut(&str, &[Value]) -> Result<Value, EvalError>,
{
    let mut env = EvalEnv {
        module,
        on_effect,
    };
    env.call_func(func_name, args, fuel)
}

type VarEnv = Rc<HashMap<String, Value>>;
type ContEnv<'a> = Rc<HashMap<String, Rc<ContClosure<'a>>>>;
type LoopEnv<'a> = Rc<HashMap<String, Rc<LoopClosure<'a>>>>;

#[derive(Clone)]
struct ContClosure<'a> {
    params: Vec<String>,
    body: &'a Expr,
    captured_vars: VarEnv,
    captured_conts: ContEnv<'a>,
    captured_loops: LoopEnv<'a>,
}

#[derive(Clone)]
struct LoopClosure<'a> {
    name: String,
    params: Vec<String>,
    body: &'a Expr,
    captured_vars: VarEnv,
    captured_conts: ContEnv<'a>,
    captured_loops: LoopEnv<'a>,
}

struct EvalEnv<'m, 'f, F> {
    module: &'m Module,
    on_effect: &'f mut F,
}

impl<'m, F> EvalEnv<'m, '_, F>
where
    F: FnMut(&str, &[Value]) -> Result<Value, EvalError>,
{
    fn call_func(
        &mut self,
        func_name: &str,
        args: &[Value],
        fuel: usize,
    ) -> Result<Value, EvalError> {
        let func = self
            .module
            .functions
            .iter()
            .find(|f| f.name == func_name)
            .ok_or_else(|| EvalError::UnknownFunction(func_name.to_string()))?;
        if func.params.len() != args.len() {
            return Err(EvalError::TypeMismatch(format!(
                "function '{func_name}' expects {} args, got {}",
                func.params.len(),
                args.len()
            )));
        }
        let next_fuel = if func.is_recursive {
            if fuel == 0 {
                return Err(EvalError::Trap(EvalTrap::OutOfFuel));
            }
            fuel - 1
        } else {
            fuel
        };
        let mut vars = HashMap::with_capacity(func.params.len());
        for ((pname, _), val) in func.params.iter().zip(args) {
            vars.insert(pname.clone(), val.clone());
        }
        let vars = Rc::new(vars);
        let conts = Rc::new(HashMap::new());
        let loops = Rc::new(HashMap::new());
        self.eval_expr(&func.body, &vars, &conts, &loops, next_fuel, next_fuel)
    }

    fn eval_expr(
        &mut self,
        expr: &'m Expr,
        vars: &VarEnv,
        conts: &ContEnv<'m>,
        loops: &LoopEnv<'m>,
        fuel: usize,
        rec_fuel: usize,
    ) -> Result<Value, EvalError> {
        let mut cur_expr = expr;
        let mut cur_vars = Rc::clone(vars);
        let mut cur_conts = Rc::clone(conts);
        let mut cur_loops = Rc::clone(loops);
        let mut cur_fuel = fuel;

        loop {
            match cur_expr {
                Expr::IntLit { width, value } => {
                    return Ok(match width {
                        IntWidth::I32 => Value::I32(*value as i32),
                        IntWidth::I64 => Value::I64(*value),
                    });
                }
                Expr::Unit => return Ok(Value::Unit),
                Expr::Var(name) => {
                    return cur_vars
                        .get(name)
                        .cloned()
                        .ok_or_else(|| EvalError::UnboundVar(name.clone()));
                }
                Expr::Let {
                    name, value, body, ..
                }
                | Expr::TryLet {
                    name, value, body, ..
                } => {
                    let v = self.eval_expr(
                        value,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    Rc::make_mut(&mut cur_vars).insert(name.clone(), v);
                    cur_expr = body;
                }
                Expr::Ok(inner) => {
                    cur_expr = inner;
                }
                Expr::Trap { kind, .. } => {
                    return match kind {
                        TrapKind::Unreachable => Err(EvalError::Trap(EvalTrap::Unreachable)),
                        TrapKind::OutOfFuel => Err(EvalError::Trap(EvalTrap::OutOfFuel)),
                        TrapKind::OutOfBounds => Err(EvalError::Trap(EvalTrap::OutOfBounds)),
                        TrapKind::NullRef => Err(EvalError::Trap(EvalTrap::NullRef)),
                        TrapKind::CastFailure => Err(EvalError::Trap(EvalTrap::CastFailure)),
                    };
                }
                Expr::None { .. } => return Ok(Value::Option(None)),
                Expr::Some(inner) => {
                    return Ok(Value::Option(Some(Box::new(self.eval_expr(
                        inner,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?))));
                }
                Expr::IsNull(target) => {
                    return match self.eval_expr(
                        target,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Option(None) => Ok(Value::I32(1)),
                        Value::Option(Some(_)) => Ok(Value::I32(0)),
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected option, got {other:?}"
                        ))),
                    };
                }
                Expr::UnwrapNonNull { target, .. } => {
                    return match self.eval_expr(
                        target,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Option(Some(v)) => Ok(*v),
                        Value::Option(None) => Err(EvalError::Trap(EvalTrap::NullRef)),
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected option, got {other:?}"
                        ))),
                    };
                }
                Expr::ArrayNew { init, len, .. } => {
                    let val = self.eval_expr(
                        init,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    let n = as_i32(self.eval_expr(
                        len,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?)? as u32 as usize;
                    return Ok(Value::Array(vec![val; n]));
                }
                Expr::ArrayNewFixed { elements, .. } => {
                    let mut out = Vec::with_capacity(elements.len());
                    for el in elements {
                        out.push(self.eval_expr(
                            el,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?);
                    }
                    return Ok(Value::Array(out));
                }
                Expr::ArrayGet { array, index, .. } => {
                    let arr = self.eval_expr(
                        array,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    let idx = as_i32(self.eval_expr(
                        index,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?)? as u32 as usize;
                    return match arr {
                        Value::Array(items) => items
                            .get(idx)
                            .cloned()
                            .ok_or(EvalError::Trap(EvalTrap::OutOfBounds)),
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected array, got {other:?}"
                        ))),
                    };
                }
                Expr::ArrayLen { array } => {
                    return match self.eval_expr(
                        array,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Array(items) => {
                            let len = u32::try_from(items.len()).map_err(|_| {
                                EvalError::TypeMismatch(format!(
                                    "array length {} exceeds u32::MAX",
                                    items.len()
                                ))
                            })?;
                            Ok(Value::I32(len as i32))
                        }
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected array, got {other:?}"
                        ))),
                    };
                }
                Expr::MatchOption {
                    scrutinee,
                    none_branch,
                    some_var,
                    some_branch,
                    ..
                } => match self.eval_expr(
                    scrutinee,
                    &cur_vars,
                    &cur_conts,
                    &cur_loops,
                    cur_fuel,
                    rec_fuel,
                )? {
                    Value::Option(None) => {
                        cur_expr = none_branch;
                    }
                    Value::Option(Some(v)) => {
                        Rc::make_mut(&mut cur_vars).insert(some_var.clone(), *v);
                        cur_expr = some_branch;
                    }
                    other => {
                        return Err(EvalError::TypeMismatch(format!(
                            "expected option, got {other:?}"
                        )));
                    }
                },
                Expr::VariantNew {
                    variant_name,
                    case_name,
                    payload,
                } => {
                    let payload_val = match payload {
                        Some(p) => Some(Box::new(self.eval_expr(
                            p,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?)),
                        None => None,
                    };
                    return Ok(Value::Variant {
                        variant: variant_name.clone(),
                        case: case_name.clone(),
                        payload: payload_val,
                    });
                }
                Expr::VariantTest {
                    variant_name,
                    case_name,
                    target,
                } => {
                    return match self.eval_expr(
                        target,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Variant { variant, case, .. } if variant == *variant_name => {
                            Ok(Value::I32(i32::from(case == *case_name)))
                        }
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected variant '{variant_name}', got {other:?}"
                        ))),
                    };
                }
                Expr::VariantCast {
                    variant_name,
                    case_name,
                    target,
                    ..
                } => {
                    return match self.eval_expr(
                        target,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Variant {
                            variant,
                            case,
                            payload,
                        } if variant == *variant_name => {
                            if case == *case_name {
                                Ok(payload.map_or(Value::Unit, |p| *p))
                            } else {
                                Err(EvalError::Trap(EvalTrap::CastFailure))
                            }
                        }
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected variant '{variant_name}', got {other:?}"
                        ))),
                    };
                }
                Expr::MatchVariantCase {
                    variant_name,
                    case_name,
                    scrutinee,
                    bind_var,
                    matched_branch,
                    fallback_branch,
                    ..
                } => match self.eval_expr(
                    scrutinee,
                    &cur_vars,
                    &cur_conts,
                    &cur_loops,
                    cur_fuel,
                    rec_fuel,
                )? {
                    Value::Variant {
                        variant,
                        case,
                        payload,
                    } if variant == *variant_name => {
                        if case == *case_name {
                            Rc::make_mut(&mut cur_vars)
                                .insert(bind_var.clone(), payload.map_or(Value::Unit, |p| *p));
                            cur_expr = matched_branch;
                        } else {
                            cur_expr = fallback_branch;
                        }
                    }
                    other => {
                        return Err(EvalError::TypeMismatch(format!(
                            "expected variant '{variant_name}', got {other:?}"
                        )));
                    }
                },
                Expr::BinOp {
                    op,
                    width,
                    lhs,
                    rhs,
                } => {
                    let l = self.eval_expr(
                        lhs,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    let r = self.eval_expr(
                        rhs,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    return eval_binop(*op, *width, l, r);
                }
                Expr::UnOp { op, operand } => {
                    let v = self.eval_expr(
                        operand,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?;
                    return eval_unop(*op, v);
                }
                Expr::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    let c = as_i32(self.eval_expr(
                        cond,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?)?;
                    cur_expr = if c != 0 { then_branch } else { else_branch };
                }
                Expr::Switch {
                    scrutinee,
                    cases,
                    default,
                    ..
                } => {
                    let idx = as_i32(self.eval_expr(
                        scrutinee,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )?)? as u32 as usize;
                    cur_expr = cases.get(idx).map_or(default.as_ref(), |c| c);
                }
                Expr::LetFun {
                    name,
                    params,
                    fun_body,
                    body,
                    ..
                } => {
                    let closure = Rc::new(ContClosure {
                        params: params.iter().map(|(n, _)| n.clone()).collect(),
                        body: fun_body,
                        captured_vars: Rc::clone(&cur_vars),
                        captured_conts: Rc::clone(&cur_conts),
                        captured_loops: Rc::clone(&cur_loops),
                    });
                    Rc::make_mut(&mut cur_conts).insert(name.clone(), closure);
                    cur_expr = body;
                }
                Expr::CallCont { cont, args } => {
                    let closure = cur_conts
                        .get(cont)
                        .map(Rc::clone)
                        .ok_or_else(|| EvalError::UnboundVar(cont.clone()))?;
                    if closure.params.len() != args.len() {
                        return Err(EvalError::TypeMismatch(format!(
                            "continuation '{cont}' expects {} args, got {}",
                            closure.params.len(),
                            args.len()
                        )));
                    }
                    let mut c_vars = Rc::clone(&closure.captured_vars);
                    for (pname, arg) in closure.params.iter().zip(args) {
                        let val = self.eval_expr(
                            arg,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?;
                        Rc::make_mut(&mut c_vars).insert(pname.clone(), val);
                    }
                    cur_expr = closure.body;
                    cur_vars = c_vars;
                    cur_conts = Rc::clone(&closure.captured_conts);
                    cur_loops = Rc::clone(&closure.captured_loops);
                }
                Expr::LetFix {
                    name,
                    params,
                    loop_body,
                    body,
                    ..
                } => {
                    let closure = Rc::new(LoopClosure {
                        name: name.clone(),
                        params: params.iter().map(|(n, _)| n.clone()).collect(),
                        body: loop_body,
                        captured_vars: Rc::clone(&cur_vars),
                        captured_conts: Rc::clone(&cur_conts),
                        captured_loops: Rc::clone(&cur_loops),
                    });
                    Rc::make_mut(&mut cur_loops).insert(name.clone(), closure);
                    cur_expr = body;
                }
                Expr::CallLoop { loop_name, args } => {
                    if cur_fuel == 0 {
                        return Err(EvalError::Trap(EvalTrap::OutOfFuel));
                    }
                    let closure = cur_loops
                        .get(loop_name)
                        .map(Rc::clone)
                        .ok_or_else(|| EvalError::UnboundVar(loop_name.clone()))?;
                    if closure.params.len() != args.len() {
                        return Err(EvalError::TypeMismatch(format!(
                            "loop '{loop_name}' expects {} args, got {}",
                            closure.params.len(),
                            args.len()
                        )));
                    }
                    let mut l_vars = Rc::clone(&closure.captured_vars);
                    for (pname, arg) in closure.params.iter().zip(args) {
                        let val = self.eval_expr(
                            arg,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?;
                        Rc::make_mut(&mut l_vars).insert(pname.clone(), val);
                    }
                    let mut l_loops = Rc::clone(&closure.captured_loops);
                    Rc::make_mut(&mut l_loops).insert(closure.name.clone(), Rc::clone(&closure));
                    cur_expr = closure.body;
                    cur_vars = l_vars;
                    cur_conts = Rc::clone(&closure.captured_conts);
                    cur_loops = l_loops;
                    cur_fuel -= 1;
                }
                Expr::StructNew {
                    struct_name,
                    fields,
                } => {
                    let sdef = self
                        .module
                        .structs
                        .iter()
                        .find(|s| s.name == *struct_name)
                        .ok_or_else(|| {
                            EvalError::TypeMismatch(format!("unknown struct '{struct_name}'"))
                        })?;
                    let mut out = Vec::with_capacity(fields.len());
                    for (fdef, fexpr) in sdef.fields.iter().zip(fields) {
                        out.push((
                            fdef.name.clone(),
                            self.eval_expr(
                                fexpr,
                                &cur_vars,
                                &cur_conts,
                                &cur_loops,
                                cur_fuel,
                                rec_fuel,
                            )?,
                        ));
                    }
                    return Ok(Value::Struct {
                        name: struct_name.clone(),
                        fields: out,
                    });
                }
                Expr::StructGet {
                    struct_name,
                    field_name,
                    target,
                } => {
                    return match self.eval_expr(
                        target,
                        &cur_vars,
                        &cur_conts,
                        &cur_loops,
                        cur_fuel,
                        rec_fuel,
                    )? {
                        Value::Struct { name, fields } if name == *struct_name => fields
                            .into_iter()
                            .find_map(|(n, v)| (n == *field_name).then_some(v))
                            .ok_or_else(|| {
                                EvalError::TypeMismatch(format!(
                                    "unknown field '{field_name}' on '{struct_name}'"
                                ))
                            }),
                        other => Err(EvalError::TypeMismatch(format!(
                            "expected struct '{struct_name}', got {other:?}"
                        ))),
                    };
                }
                Expr::Call { func, args } => {
                    let mut vals = Vec::with_capacity(args.len());
                    for arg in args {
                        vals.push(self.eval_expr(
                            arg,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?);
                    }
                    return self.call_func(func, &vals, rec_fuel);
                }
                Expr::EffectCall { effect, args } => {
                    let mut vals = Vec::with_capacity(args.len());
                    for arg in args {
                        vals.push(self.eval_expr(
                            arg,
                            &cur_vars,
                            &cur_conts,
                            &cur_loops,
                            cur_fuel,
                            rec_fuel,
                        )?);
                    }
                    return (self.on_effect)(effect, &vals);
                }
            }
        }
    }
}

fn as_i32(v: Value) -> Result<i32, EvalError> {
    match v {
        Value::I32(n) => Ok(n),
        other => Err(EvalError::TypeMismatch(format!("expected i32, got {other:?}"))),
    }
}

fn as_i64(v: Value) -> Result<i64, EvalError> {
    match v {
        Value::I64(n) => Ok(n),
        other => Err(EvalError::TypeMismatch(format!("expected i64, got {other:?}"))),
    }
}

fn eval_binop(op: BinOp, width: IntWidth, lhs: Value, rhs: Value) -> Result<Value, EvalError> {
    match width {
        IntWidth::I32 => {
            let a = as_i32(lhs)?;
            let b = as_i32(rhs)?;
            let v = match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::DivS => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    if a == i32::MIN && b == -1 {
                        return Err(EvalError::Trap(EvalTrap::IntOverflow));
                    }
                    a.wrapping_div(b)
                }
                BinOp::DivU => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    ((a as u32) / (b as u32)) as i32
                }
                BinOp::RemS => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    a.wrapping_rem(b)
                }
                BinOp::RemU => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    ((a as u32) % (b as u32)) as i32
                }
                BinOp::And => a & b,
                BinOp::Or => a | b,
                BinOp::Xor => a ^ b,
                BinOp::Shl => a.wrapping_shl(b as u32),
                BinOp::ShrS => a.wrapping_shr(b as u32),
                BinOp::ShrU => ((a as u32).wrapping_shr(b as u32)) as i32,
                BinOp::Rotl => a.rotate_left((b as u32) & 31),
                BinOp::Rotr => a.rotate_right((b as u32) & 31),
                BinOp::Eq => i32::from(a == b),
                BinOp::Ne => i32::from(a != b),
                BinOp::LtS => i32::from(a < b),
                BinOp::LeS => i32::from(a <= b),
                BinOp::GtS => i32::from(a > b),
                BinOp::GeS => i32::from(a >= b),
                BinOp::LtU => i32::from((a as u32) < (b as u32)),
                BinOp::LeU => i32::from((a as u32) <= (b as u32)),
                BinOp::GtU => i32::from((a as u32) > (b as u32)),
                BinOp::GeU => i32::from((a as u32) >= (b as u32)),
            };
            Ok(Value::I32(v))
        }
        IntWidth::I64 => {
            let a = as_i64(lhs)?;
            let b = as_i64(rhs)?;
            match op {
                BinOp::Add => Ok(Value::I64(a.wrapping_add(b))),
                BinOp::Sub => Ok(Value::I64(a.wrapping_sub(b))),
                BinOp::Mul => Ok(Value::I64(a.wrapping_mul(b))),
                BinOp::DivS => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    if a == i64::MIN && b == -1 {
                        return Err(EvalError::Trap(EvalTrap::IntOverflow));
                    }
                    Ok(Value::I64(a.wrapping_div(b)))
                }
                BinOp::DivU => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    Ok(Value::I64(((a as u64) / (b as u64)) as i64))
                }
                BinOp::RemS => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    Ok(Value::I64(a.wrapping_rem(b)))
                }
                BinOp::RemU => {
                    if b == 0 {
                        return Err(EvalError::Trap(EvalTrap::DivByZero));
                    }
                    Ok(Value::I64(((a as u64) % (b as u64)) as i64))
                }
                BinOp::And => Ok(Value::I64(a & b)),
                BinOp::Or => Ok(Value::I64(a | b)),
                BinOp::Xor => Ok(Value::I64(a ^ b)),
                BinOp::Shl => Ok(Value::I64(a.wrapping_shl(b as u32))),
                BinOp::ShrS => Ok(Value::I64(a.wrapping_shr(b as u32))),
                BinOp::ShrU => Ok(Value::I64(((a as u64).wrapping_shr(b as u32)) as i64)),
                BinOp::Rotl => Ok(Value::I64(a.rotate_left((b as u32) & 63))),
                BinOp::Rotr => Ok(Value::I64(a.rotate_right((b as u32) & 63))),
                BinOp::Eq => Ok(Value::I32(i32::from(a == b))),
                BinOp::Ne => Ok(Value::I32(i32::from(a != b))),
                BinOp::LtS => Ok(Value::I32(i32::from(a < b))),
                BinOp::LeS => Ok(Value::I32(i32::from(a <= b))),
                BinOp::GtS => Ok(Value::I32(i32::from(a > b))),
                BinOp::GeS => Ok(Value::I32(i32::from(a >= b))),
                BinOp::LtU => Ok(Value::I32(i32::from((a as u64) < (b as u64)))),
                BinOp::LeU => Ok(Value::I32(i32::from((a as u64) <= (b as u64)))),
                BinOp::GtU => Ok(Value::I32(i32::from((a as u64) > (b as u64)))),
                BinOp::GeU => Ok(Value::I32(i32::from((a as u64) >= (b as u64)))),
            }
        }
    }
}

fn eval_unop(op: UnOp, operand: Value) -> Result<Value, EvalError> {
    match op {
        UnOp::Eqz(IntWidth::I32) => Ok(Value::I32(i32::from(as_i32(operand)? == 0))),
        UnOp::Eqz(IntWidth::I64) => Ok(Value::I32(i32::from(as_i64(operand)? == 0))),
        UnOp::Clz(IntWidth::I32) => Ok(Value::I32(as_i32(operand)?.leading_zeros() as i32)),
        UnOp::Clz(IntWidth::I64) => Ok(Value::I64(i64::from(as_i64(operand)?.leading_zeros()))),
        UnOp::Ctz(IntWidth::I32) => Ok(Value::I32(as_i32(operand)?.trailing_zeros() as i32)),
        UnOp::Ctz(IntWidth::I64) => Ok(Value::I64(i64::from(as_i64(operand)?.trailing_zeros()))),
        UnOp::Popcnt(IntWidth::I32) => Ok(Value::I32(as_i32(operand)?.count_ones() as i32)),
        UnOp::Popcnt(IntWidth::I64) => Ok(Value::I64(i64::from(as_i64(operand)?.count_ones()))),
        UnOp::WrapI64 => Ok(Value::I32(as_i64(operand)? as i32)),
        UnOp::ExtendI32S => Ok(Value::I64(i64::from(as_i32(operand)?))),
        UnOp::ExtendI32U => Ok(Value::I64(i64::from(as_i32(operand)? as u32))),
        UnOp::Extend8S(IntWidth::I32) => Ok(Value::I32(i32::from(as_i32(operand)? as i8))),
        UnOp::Extend16S(IntWidth::I32) => Ok(Value::I32(i32::from(as_i32(operand)? as i16))),
        UnOp::Extend8S(IntWidth::I64) => Ok(Value::I64(i64::from(as_i64(operand)? as i8))),
        UnOp::Extend16S(IntWidth::I64) => Ok(Value::I64(i64::from(as_i64(operand)? as i16))),
        UnOp::Extend32S => Ok(Value::I64(i64::from(as_i64(operand)? as i32))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::lift_wat;

    #[test]
    fn evaluates_wrapping_shifts_rotates_and_traps() {
        let m = lift_wat(include_str!("../examples/traps_and_conv.wat")).unwrap();
        assert_eq!(
            eval_pure(&m, "checked_div_s", &[Value::I32(10), Value::I32(0)]),
            Err(EvalError::Trap(EvalTrap::DivByZero))
        );
        assert_eq!(
            eval_pure(&m, "checked_div_s", &[Value::I32(i32::MIN), Value::I32(-1)]),
            Err(EvalError::Trap(EvalTrap::IntOverflow))
        );
        assert_eq!(
            eval_pure(&m, "checked_rem_s", &[Value::I32(i32::MIN), Value::I32(-1)]),
            Ok(Value::I32(0))
        );
        assert_eq!(
            eval_pure(&m, "rotl_i32", &[Value::I32(i32::MIN), Value::I32(1)]),
            Ok(Value::I32(1))
        );
        assert_eq!(
            eval_pure(&m, "rotr_i32", &[Value::I32(1), Value::I32(1)]),
            Ok(Value::I32(i32::MIN))
        );
        assert_eq!(
            eval_pure(&m, "clz_i32", &[Value::I32(1)]),
            Ok(Value::I32(31))
        );
        assert_eq!(
            eval_pure(&m, "ctz_i32", &[Value::I32(8)]),
            Ok(Value::I32(3))
        );
        assert_eq!(
            eval_pure(&m, "popcnt_i32", &[Value::I32(0xff)]),
            Ok(Value::I32(8))
        );
        assert_eq!(
            eval_pure(&m, "sign_ext8", &[Value::I32(0xff)]),
            Ok(Value::I32(-1))
        );
        assert_eq!(
            eval_pure(&m, "require_nonneg", &[Value::I32(-5)]),
            Err(EvalError::Trap(EvalTrap::Unreachable))
        );
    }

    #[test]
    fn evaluates_control_flow_and_effects() {
        let bank = lift_wat(include_str!("../examples/bank.wat")).unwrap();
        let mut mock = |eff: &str, args: &[Value]| -> Result<Value, EvalError> {
            match eff {
                "load_account" => Ok(Value::Struct {
                    name: "Account".to_string(),
                    fields: vec![
                        ("balance".to_string(), Value::I64(500)),
                        ("active".to_string(), Value::I32(1)),
                    ],
                }),
                "save_balance" => {
                    assert_eq!(args.len(), 2);
                    Ok(Value::I32(1))
                }
                other => Err(EvalError::UnhandledEffect(other.to_string())),
            }
        };
        assert_eq!(
            eval_with_effects(&bank, "withdraw", &[Value::I64(1), Value::I64(120)], &mut mock),
            Ok(Value::I64(380))
        );
        assert_eq!(
            eval_with_effects(&bank, "withdraw", &[Value::I64(1), Value::I64(999)], &mut mock),
            Ok(Value::I64(-1))
        );
        assert!(matches!(
            eval_pure(&bank, "withdraw", &[Value::I64(1), Value::I64(10)]),
            Err(EvalError::UnhandledEffect(name)) if name == "load_account"
        ));
    }
}
