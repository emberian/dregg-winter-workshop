//! Compile the word decisions of Authmesh from
//! panzk/lean/PanZk/Authmesh/Decision.lean. The unboxed exports need no Lean
//! runtime. There is no Rust copy of any of them, so a host without the
//! pinned toolchain cannot build.
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

/// Each export with the C prototype the Rust declares. The C compiler
/// compares these with the prototypes Lean wrote.
const EXPORTS: [(&str, &str); 12] = [
    ("dww_authmesh_covers", "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
    (
        "dww_authmesh_narrows",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
    ),
    ("dww_authmesh_permits", "uint8_t %(uint64_t,uint64_t)"),
    ("dww_authmesh_live", "uint8_t %(uint64_t,uint64_t)"),
    ("dww_authmesh_slice_fits", "uint8_t %(uint64_t,uint64_t)"),
    (
        "dww_authmesh_attenuates",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
    ),
    (
        "dww_authmesh_discharges",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_acts_for",
        "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_acts_for_self",
        "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint8_t,uint8_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_gate_frame",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t)",
    ),
    ("dww_authmesh_debit", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
    ("dww_authmesh_charge_fits", "uint8_t %(uint64_t,uint64_t,uint64_t)"),
];

fn run(command: &mut Command) -> Vec<u8> {
    let output = command
        .output()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(
        output.status.success(),
        "{command:?} failed: {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn main() {
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../panzk/lean");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let module = "PanZk/Authmesh/Decision.lean";
    for input in [module, "lean-toolchain"] {
        println!("cargo:rerun-if-changed={}", lean.join(input).display());
    }
    println!("cargo:rerun-if-changed=build.rs");
    let version = format!(
        "+{}",
        fs::read_to_string(lean.join("lean-toolchain"))
            .unwrap()
            .trim()
    );
    // The file imports nothing and is a few hundred lines. Bound it anyway.
    run(Command::new("lean")
        .current_dir(&lean)
        .arg(&version)
        .args(["-M", "4096", "-j1", "-c"])
        .arg(out.join("Decision.c"))
        .arg(module));

    let mut shim = String::from("#include \"Decision.c\"\n");
    for (name, prototype) in EXPORTS {
        shim.push_str("extern ");
        shim.push_str(&prototype.replace('%', name));
        shim.push_str(";\n");
    }
    fs::write(out.join("authmesh.c"), shim).unwrap();

    let wasm = env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "wasm32";
    let (mut cc, ar) = if wasm {
        // The toolchain's own clang, for code generation and for the unboxed
        // primitives of lean.h. No WASI libc.
        let prefix = run(Command::new("lean").args([&version, "--print-prefix"]));
        let root = PathBuf::from(String::from_utf8(prefix).unwrap().trim());
        let mut clang = Command::new(root.join("bin/clang"));
        clang
            .args(["--target=wasm32-unknown-unknown", "-ffreestanding", "-I"])
            .arg(root.join("include/clang"))
            .arg("-I")
            .arg(root.join("include"));
        (clang, root.join("bin/llvm-ar"))
    } else {
        let mut leanc = Command::new("leanc");
        leanc.args([&version, "-fPIC"]);
        (leanc, PathBuf::from("ar"))
    };
    run(cc.current_dir(&out).args([
        "-O2",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
        "authmesh.c",
        "-o",
        "authmesh.o",
    ]));
    // Drop Lean's boxed wrappers and module initializer, which refer to the
    // runtime. Darwin's linker and wasm's discard them at the final link.
    let object = if env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux" {
        let mut ld = Command::new("ld");
        ld.current_dir(&out).args(["-r", "--gc-sections"]);
        for (name, _) in EXPORTS {
            ld.arg(format!("--undefined={name}"));
        }
        run(ld.args(["authmesh.o", "-o", "unboxed.o"]));
        "unboxed.o"
    } else {
        "authmesh.o"
    };
    let archive = out.join("libauthmesh_decision.a");
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new(ar)
        .current_dir(&out)
        .args(["rcs", "libauthmesh_decision.a", object]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=authmesh_decision");
}
