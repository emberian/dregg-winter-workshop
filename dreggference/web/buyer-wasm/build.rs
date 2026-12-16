// Keep generated Rust under Cargo's OUT_DIR. Never modify the native node.
use std::{env, path::Path, process::Command};

fn main() {
    let node = Path::new("../../crates/dreggference-node")
        .canonicalize()
        .expect("missing dreggference-node source");
    for dir in ["src", "examples"] {
        println!("cargo:rerun-if-changed={}", node.join(dir).display());
    }
    println!("cargo:rerun-if-changed=source.py");
    for script in ["buyer.py", "engine.py"] {
        println!("cargo:rerun-if-changed={script}");
        let status = Command::new("python3")
            .arg(script)
            .arg(node.join("src"))
            .arg(env::var_os("OUT_DIR").unwrap())
            .status()
            .expect("python3 required to assemble buyer modules");
        assert!(status.success(), "could not generate from {script}");
    }
    // ML-DSA verification, model state and packed sketches need more than
    // wasm-ld's default stack. No new shared-memory/thread imports.
    println!("cargo:rustc-link-arg=-zstack-size=16777216");
}
