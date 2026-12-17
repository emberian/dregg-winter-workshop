//! Package the checked Osaka experiment with its trusted local WASM build.
#[path = "capture_history/archive.rs"]
mod archive;
use archive::Result;
use base64::{engine::general_purpose::STANDARD, Engine};
use std::{env, fs, io::Write, path::Path};

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [capture, wasm, output] = args.as_slice() else {
        return Err("pack_history CAPTURE WASM NEW_OUTPUT".into());
    };
    let bytes = fs::read(wasm)?;
    if !bytes.starts_with(b"\0asm\x01\0\0\0") {
        return Err("expected a WebAssembly module".into());
    }
    let archive = archive::checked(Path::new(capture))?
        .into_iter()
        .map(|(k, v)| format!(r#""{k}": "{}""#, STANDARD.encode(v)))
        .collect::<Vec<_>>()
        .join(", ");
    let html = include_str!("history.html")
        .replace("/*ARCHIVE*/", &format!("{{{archive}}}"))
        .replace("/*WASM*/", &format!(r#""{}""#, STANDARD.encode(bytes)));
    fs::File::create_new(output)?.write_all(html.as_bytes())?;
    Ok(())
}
