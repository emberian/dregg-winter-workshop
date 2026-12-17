//! Build-script helper: compile one Lean module's unboxed scalar exports to C and link them into
//! the crate being built, for the host, for wasm32 or for Solana SBF.
//!
//! The exports must take and return only fixed-width scalars, so the object needs no Lean
//! runtime. The C compiler checks each prototype the Rust side declares against the one Lean
//! wrote. Lean's boxed wrappers and module initializer refer to the runtime; a relocatable link
//! with `--gc-sections` drops them on Linux and SBF, and the final link drops them on Darwin and
//! wasm32. The recipe is dregg-authmesh's (identity/crates/dregg-authmesh/build.rs).
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

/// Run `command`, panic with its stderr on failure, return its stdout.
pub fn run(command: &mut Command) -> Vec<u8> {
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

/// `+<toolchain>` from the project's `lean-toolchain`.
pub fn toolchain(project: &Path) -> String {
    format!(
        "+{}",
        fs::read_to_string(project.join("lean-toolchain"))
            .unwrap()
            .trim()
    )
}

/// Compile `module` (a path relative to `project`, a file that imports nothing beyond the
/// prelude) to C, build it for the target of this build script with the prototypes in
/// `exports` (`%` stands for the name), and link it as `lib_name`.
pub fn link(project: &Path, module: &str, exports: &[(&str, &str)], lib_name: &str) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for input in [module, "lean-toolchain"] {
        println!("cargo:rerun-if-changed={}", project.join(input).display());
    }
    let version = toolchain(project);
    let c = format!("{lib_name}_lean.c");
    run(Command::new("lean")
        .current_dir(project)
        .arg(&version)
        .args(["-M", "4096", "-j1", "-c"])
        .arg(out.join(&c))
        .arg(module));

    let mut shim = format!("#include \"{c}\"\n");
    for (name, prototype) in exports {
        shim.push_str("extern ");
        shim.push_str(&prototype.replace('%', name));
        shim.push_str(";\n");
    }
    let shim_c = format!("{lib_name}.c");
    fs::write(out.join(&shim_c), shim).unwrap();

    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let lean_prefix = || {
        let prefix = run(Command::new("lean").args([&version, "--print-prefix"]));
        PathBuf::from(String::from_utf8(prefix).unwrap().trim())
    };
    let (mut cc, ar, gc_ld) = if arch == "wasm32" {
        // The toolchain's own clang, for code generation and for the unboxed primitives of
        // lean.h. No WASI libc.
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
    } else if os == "solana" {
        // The platform-tools clang of the rustc cargo-build-sbf runs, with Lean's headers and no
        // libc. lean.h asks math.h only for float helpers no scalar decision calls.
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
        clang.arg("--target=sbf");
        // `sbpfv3-solana-solana` (cargo-build-sbf --arch v3) needs objects of the same SBPF
        // version as the program it links into.
        let target = env::var("TARGET").unwrap();
        if let Some(cpu) = target.strip_prefix("sbpf").and_then(|t| t.split('-').next()) {
            if !cpu.is_empty() {
                clang.arg(format!("-mcpu={cpu}"));
            }
        }
        clang
            .args(["-nostdinc", "-ffreestanding", "-fno-builtin", "-isystem"])
            .arg(&stub)
            .arg("-isystem")
            .arg(root.join("include/clang"))
            .arg("-I")
            .arg(root.join("include"));
        (clang, llvm.join("llvm-ar"), Some(llvm.join("ld.lld")))
    } else {
        let mut leanc = Command::new("leanc");
        leanc.args([&version, "-fPIC"]);
        (leanc, PathBuf::from("ar"), (os == "linux").then(|| PathBuf::from("ld")))
    };
    let object = format!("{lib_name}.o");
    run(cc.current_dir(&out).args(["-O2", "-ffunction-sections", "-fdata-sections", "-c"]).arg(&shim_c).arg("-o").arg(&object));
    let object = match gc_ld {
        Some(ld) => {
            let unboxed = format!("{lib_name}_unboxed.o");
            let mut ld = Command::new(ld);
            ld.current_dir(&out).args(["-r", "--gc-sections"]);
            for (name, _) in exports {
                ld.arg(format!("--undefined={name}"));
            }
            run(ld.arg(&object).arg("-o").arg(&unboxed));
            unboxed
        }
        None => object,
    };
    let archive = out.join(format!("lib{lib_name}.a"));
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new(ar)
        .current_dir(&out)
        .arg("rcs")
        .arg(&archive)
        .arg(&object));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static={lib_name}");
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
    match sysroot.parent().map(|p| p.join("llvm/bin")) {
        Some(llvm) if llvm.join("clang").exists() => llvm,
        _ => panic!(
            "no platform-tools clang beside the rustc sysroot {}; build with cargo-build-sbf",
            sysroot.display()
        ),
    }
}
