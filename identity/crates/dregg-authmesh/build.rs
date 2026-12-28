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
const EXPORTS: [(&str, &str); 19] = [
    (
        "dww_authmesh_covers",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t)",
    ),
    (
        "dww_authmesh_narrows",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t)",
    ),
    ("dww_authmesh_permits", "uint8_t %(uint64_t,uint64_t)"),
    ("dww_authmesh_live", "uint8_t %(uint64_t,uint64_t)"),
    ("dww_authmesh_slice_fits", "uint8_t %(uint64_t,uint64_t)"),
    (
        "dww_authmesh_attenuates",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
    ),
    (
        "dww_authmesh_discharges",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_acts_for",
        "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_acts_for_self",
        "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_gate_frame",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t)",
    ),
    ("dww_authmesh_gate_requires_ops", "uint8_t %(uint64_t)"),
    ("dww_authmesh_debit", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
    ("dww_authmesh_charge_fits", "uint8_t %(uint64_t,uint64_t,uint64_t)"),
    (
        "dww_authmesh_spend_admits",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t)",
    ),
    (
        "dww_authmesh_spend_clause",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t)",
    ),
    (
        "dww_authmesh_delegate_slot",
        "uint8_t %(uint8_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t)",
    ),
    (
        "dww_authmesh_invoke_slot",
        "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
    ),
    (
        "dww_authmesh_mount",
        "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,\
         uint64_t,uint64_t,uint64_t)",
    ),
    ("dww_authmesh_route", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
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
    let lean = Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../../panzk/lean");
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
    let solana = env::var("CARGO_CFG_TARGET_OS").unwrap() == "solana";
    let lean_prefix = || {
        let prefix = run(Command::new("lean").args([&version, "--print-prefix"]));
        PathBuf::from(String::from_utf8(prefix).unwrap().trim())
    };
    // The linker that drops Lean's boxed wrappers and module initializer, which refer to the
    // runtime: GNU ld on Linux, the platform-tools lld for SBF. Darwin's linker and wasm's
    // discard them at the final link.
    let (mut cc, ar, gc_ld) = if wasm {
        // The toolchain's own clang, for code generation and for the unboxed
        // primitives of lean.h. No WASI libc.
        let root = lean_prefix();
        let mut clang = Command::new(root.join("bin/clang"));
        clang
            .args(["--target=wasm32-unknown-unknown", "-ffreestanding", "-I"])
            .arg(root.join("include/clang"))
            .arg("-I")
            .arg(root.join("include"));
        // The object takes the wasm features the Rust target enables. A shared-memory module
        // (the -threads targets) links only objects built with atomics and bulk memory, and
        // rustc does not list atomics in CARGO_CFG_TARGET_FEATURE, so the target name says it.
        let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
        for feature in features.split(',') {
            if matches!(feature, "bulk-memory" | "mutable-globals" | "simd128") {
                clang.arg(format!("-m{feature}"));
            }
        }
        if env::var("TARGET").unwrap().ends_with("-threads") {
            clang.args(["-matomics", "-mbulk-memory"]);
        }
        (clang, root.join("bin/llvm-ar"), None)
    } else if solana {
        // The platform-tools clang that built the rustc cargo-build-sbf runs, with Lean's own
        // headers and no libc. lean.h asks for math.h only for float helpers that the
        // decisions never call; a stub names the three classifiers it uses.
        let llvm = platform_tools_llvm();
        let stub = out.join("sbf-include");
        fs::create_dir_all(&stub).unwrap();
        fs::write(
            stub.join("math.h"),
            "#define isnan(x) __builtin_isnan(x)\n#define isinf(x) __builtin_isinf(x)\n#define signbit(x) __builtin_signbit(x)\n",
        )
        .unwrap();
        let root = lean_prefix();
        let mut clang = Command::new(llvm.join("clang"));
        clang
            .args(["--target=sbf", "-nostdinc", "-ffreestanding", "-fno-builtin", "-isystem"])
            .arg(&stub)
            .arg("-isystem")
            .arg(root.join("include/clang"))
            .arg("-I")
            .arg(root.join("include"));
        (clang, llvm.join("llvm-ar"), Some(llvm.join("ld.lld")))
    } else {
        let mut leanc = Command::new("leanc");
        leanc.args([&version, "-fPIC"]);
        let linux = env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux";
        (leanc, PathBuf::from("ar"), linux.then(|| PathBuf::from("ld")))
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
    let object = match gc_ld {
        Some(ld) => {
            let mut ld = Command::new(ld);
            ld.current_dir(&out).args(["-r", "--gc-sections"]);
            for (name, _) in EXPORTS {
                ld.arg(format!("--undefined={name}"));
            }
            run(ld.args(["authmesh.o", "-o", "unboxed.o"]));
            "unboxed.o"
        }
        None => "authmesh.o",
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

/// The `llvm/bin` directory of the Solana platform tools that cargo-build-sbf builds with: from
/// `CC_sbf_solana_solana` or `CC` when it sets them, else beside its `rustc`
/// (`<platform-tools>/rust/bin/rustc`).
fn platform_tools_llvm() -> PathBuf {
    for var in ["CC_sbf_solana_solana", "CC_sbpf_solana_solana", "CC"] {
        println!("cargo:rerun-if-env-changed={var}");
        if let Some(cc) = env::var_os(var) {
            let cc = PathBuf::from(cc);
            if cc.file_name().is_some_and(|n| n.to_string_lossy().starts_with("clang")) {
                return cc.parent().unwrap().to_path_buf();
            }
        }
    }
    let rustc = env::var_os("RUSTC").expect("cargo sets RUSTC");
    let sysroot = run(Command::new(&rustc).args(["--print", "sysroot"]));
    let sysroot = PathBuf::from(String::from_utf8(sysroot).unwrap().trim());
    let llvm = sysroot.parent().map(|p| p.join("llvm/bin"));
    match llvm {
        Some(llvm) if llvm.join("clang").exists() => llvm,
        _ => panic!("no platform-tools clang beside the rustc sysroot {}; build with cargo-build-sbf", sysroot.display()),
    }
}
