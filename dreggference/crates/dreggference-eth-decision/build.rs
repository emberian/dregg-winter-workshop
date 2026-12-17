// Compile only the unboxed Lean export `dww_eth_observed` from
// Dreggference/Finality/Scalar.lean. The native host, the browser's wasm32
// and the SBF program all run Lean's C output, with no Lean runtime: a
// partial link keeps that one function and drops Lean's boxed wrappers and
// initializers. There is no fallback decision.
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn run(command: &mut Command) {
    let status = command
        .status()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(status.success(), "{command:?} failed: {status}");
}

fn lean_prefix(version: &str) -> PathBuf {
    let prefix = Command::new("lean")
        .args([version, "--print-prefix"])
        .output()
        .expect("find Lean toolchain");
    assert!(prefix.status.success(), "lean --print-prefix failed");
    PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim())
}

/// The platform-tools LLVM beside the rustc that cargo-build-sbf runs.
fn sbf_llvm() -> PathBuf {
    if let Some(dir) = env::var_os("SBF_LLVM_BIN") {
        return dir.into();
    }
    let rustc = PathBuf::from(env::var_os("RUSTC").expect("RUSTC"));
    let rustc = fs::canonicalize(&rustc).unwrap_or(rustc);
    let tools = rustc
        .ancestors()
        .find(|p| p.join("llvm/bin/clang").exists())
        .expect("platform-tools llvm/bin/clang beside the SBF rustc; set SBF_LLVM_BIN");
    tools.join("llvm/bin")
}

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let lean = manifest.join("../../lean");
    let src = "Dreggference/Finality/Scalar.lean";
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    println!("cargo:rerun-if-changed={}", lean.join(src).display());
    println!("cargo:rerun-if-changed={}", lean.join("lean-toolchain").display());
    println!("cargo:rerun-if-changed=sbf/math.h");
    println!("cargo:rerun-if-env-changed=SBF_LLVM_BIN");
    let version = format!(
        "+{}",
        fs::read_to_string(lean.join("lean-toolchain")).unwrap().trim()
    );
    let c = out.join("Scalar.c");
    run(Command::new("lean")
        .current_dir(&lean)
        .args([&version, "-c"])
        .arg(&c)
        .arg(src));
    // Have the C compiler check our declaration against Lean's own.
    fs::write(
        out.join("decision.c"),
        concat!(
            "#include \"Scalar.c\"\n",
            "extern uint8_t dww_eth_observed(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,",
            "uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t);\n"
        ),
    )
    .unwrap();
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let prefix = lean_prefix(&version);
    let (mut cc, linker, ar): (Command, Option<PathBuf>, PathBuf) = if os == "solana" {
        let llvm = sbf_llvm();
        let mut clang = Command::new(llvm.join("clang"));
        clang.arg("--target=sbf");
        let target = env::var("TARGET").unwrap();
        if let Some(cpu) = target.strip_prefix("sbpf").and_then(|t| t.split('-').next()) {
            if !cpu.is_empty() {
                clang.arg(format!("-mcpu={cpu}"));
            }
        }
        clang
            .args(["-ffreestanding", "-fno-builtin", "-I"])
            .arg(manifest.join("sbf"))
            .arg("-I")
            .arg(prefix.join("include"));
        (clang, Some(llvm.join("ld.lld")), llvm.join("llvm-ar"))
    } else if arch == "wasm32" {
        let mut clang = Command::new(prefix.join("bin/clang"));
        clang
            .args(["--target=wasm32-unknown-unknown", "-ffreestanding", "-I"])
            .arg(prefix.join("include/clang"))
            .arg("-I")
            .arg(prefix.join("include"));
        (clang, None, prefix.join("bin/llvm-ar"))
    } else {
        let mut leanc = Command::new("leanc");
        leanc.args([&version, "-fPIC"]);
        let gnu = (os == "linux").then(|| PathBuf::from("ld"));
        (leanc, gnu, PathBuf::from("ar"))
    };
    run(cc.current_dir(&out).args([
        "-O2",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
        "decision.c",
        "-o",
        "decision.o",
    ]));
    // Keep only the export. Darwin's linker and wasm rust-lld drop the rest
    // at final link time.
    let object = match linker {
        Some(ld) => {
            run(Command::new(ld).current_dir(&out).args([
                "-r",
                "--gc-sections",
                "--undefined=dww_eth_observed",
                "decision.o",
                "-o",
                "unboxed.o",
            ]));
            "unboxed.o"
        }
        None => "decision.o",
    };
    let archive = out.join("libdww_eth_finality.a");
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new(ar)
        .current_dir(&out)
        .args(["rcs", "libdww_eth_finality.a", object]));
    assert!(Path::new(&archive).exists());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=dww_eth_finality");
}
