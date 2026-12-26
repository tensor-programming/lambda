//! Error types for WebAssembly lifting and transpilation.

use thiserror::Error;

/// Errors produced when parsing, validating, or lifting WebAssembly into the typed IR.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum TranspileError {
    /// Failed to parse WebAssembly text format (`.wat`).
    #[error("wat parse error: {0}")]
    WatParse(#[from] wat::Error),

    /// Failed to parse or validate WebAssembly binary format (`.wasm`).
    #[error("wasm parse error: {0}")]
    WasmParse(#[from] wasmparser::BinaryReaderError),

    /// Encountered a WebAssembly feature outside the supported pure/WasmGC subset.
    #[error("unsupported wasm feature '{feature}': {detail}")]
    Unsupported {
        /// Short category name for the unsupported feature.
        feature: &'static str,
        /// Specific instruction, import, or type detail.
        detail: String,
    },

    /// Encountered an internal inconsistency or malformed stack/type state while lifting.
    #[error("invalid ir state: {0}")]
    InvalidIr(String),
}
