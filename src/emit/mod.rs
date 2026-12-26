//! Code generators targeting S-expressions, Lean 4, and Rocq (Coq).

pub mod lean;
pub mod rocq;
pub mod sexp;

pub use lean::emit_lean;
pub use rocq::{
    EffectEncoding, ParseEffectEncodingError, RocqOptions, emit_rocq, emit_rocq_standalone,
    emit_rocq_with_options,
};
pub use sexp::emit_sexp;
