//! `lambda`: prototype WebAssembly (Core + WasmGC) to strongly-typed functional IR transpiler.
//!
//! Lifts pure and explicitly-effectful Wasm/WasmGC modules into a small, strongly-typed,
//! Lisp-like functional IR and emits Lean 4 and Rocq (Coq) definitions for formal verification.

pub mod check;
pub mod emit;
pub mod error;
pub mod eval;
pub mod ir;
pub mod lift;
pub mod wit;

pub use check::validate_module;
pub use emit::{emit_lean, emit_rocq, emit_rocq_standalone, emit_sexp};
pub use error::TranspileError;
pub use ir::Module;
pub use lift::{lift_wasm, lift_wat};
pub use wit::{merge_wit, parse_wit};
