//! Code generators targeting S-expressions, Lean 4, and Rocq (Coq).

pub mod lean;
pub mod rocq;
pub mod sexp;

pub use lean::emit_lean;
pub use rocq::{emit_rocq, emit_rocq_standalone};
pub use sexp::emit_sexp;
