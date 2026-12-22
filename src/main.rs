use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use lambda::{emit_lean, emit_rocq, emit_sexp, lift_wasm, lift_wat};

enum Target {
    Sexp,
    Lean,
    Rocq,
    All,
}

fn main() -> ExitCode {
    if let Err(msg) = run() {
        eprintln!("error: {msg}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        return Err("usage: lambda <input.wat|input.wasm> [--target sexp|lean|rocq|all] [-o <out_dir>]".to_string());
    }

    let mut input: Option<PathBuf> = None;
    let mut target = Target::All;
    let mut out_dir: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| "missing value for --target".to_string())?;
                target = match value.as_str() {
                    "sexp" => Target::Sexp,
                    "lean" => Target::Lean,
                    "rocq" | "coq" => Target::Rocq,
                    "all" => Target::All,
                    other => return Err(format!("unknown target '{other}' (expected sexp|lean|rocq|all)")),
                };
            }
            "-o" | "--out-dir" => {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| "missing value for -o".to_string())?;
                out_dir = Some(PathBuf::from(value));
            }
            other if input.is_none() => input = Some(PathBuf::from(other)),
            other => return Err(format!("unexpected argument '{other}'")),
        }
        i += 1;
    }

    let input_path = input.ok_or_else(|| "missing input file path".to_string())?;
    let module = match input_path.extension().and_then(|e| e.to_str()) {
        Some("wasm") => {
            let bytes = fs::read(&input_path)
                .map_err(|e| format!("failed to read '{}': {e}", input_path.display()))?;
            lift_wasm(&bytes).map_err(|e| e.to_string())?
        }
        _ => {
            let src = fs::read_to_string(&input_path)
                .map_err(|e| format!("failed to read '{}': {e}", input_path.display()))?;
            lift_wat(&src).map_err(|e| e.to_string())?
        }
    };

    let stem = input_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    match (target, out_dir) {
        (Target::Sexp, None) => print!("{}", emit_sexp(&module)),
        (Target::Lean, None) => print!("{}", emit_lean(&module)),
        (Target::Rocq, None) => print!("{}", emit_rocq(&module)),
        (Target::All, None) => {
            println!(";; === S-expression IR ===");
            println!("{}", emit_sexp(&module));
            println!("-- === Lean 4 ===");
            println!("{}", emit_lean(&module));
            println!("(* === Rocq / Coq === *)");
            println!("{}", emit_rocq(&module));
        }
        (t, Some(dir)) => {
            fs::create_dir_all(&dir)
                .map_err(|e| format!("failed to create '{}': {e}", dir.display()))?;
            if matches!(t, Target::Sexp | Target::All) {
                write_file(&dir, stem, "sexp", &emit_sexp(&module))?;
            }
            if matches!(t, Target::Lean | Target::All) {
                write_file(&dir, stem, "lean", &emit_lean(&module))?;
            }
            if matches!(t, Target::Rocq | Target::All) {
                write_file(&dir, "WasmBV", "v", lambda::emit::rocq::ROCQ_PRELUDE)?;
                write_file(&dir, stem, "v", &emit_rocq(&module))?;
            }
        }
    }

    Ok(())
}

fn write_file(dir: &Path, stem: &str, ext: &str, contents: &str) -> Result<(), String> {
    let path = dir.join(format!("{stem}.{ext}"));
    fs::write(&path, contents)
        .map_err(|e| format!("failed to write '{}': {e}", path.display()))
}
