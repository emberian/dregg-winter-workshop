// Compile only the unboxed Lean export. The native writer runs without
// a Lean VM or dynamic runtime. There is no fallback decision.
use std::{env, fs, path::PathBuf, process::Command};
fn run(command: &mut Command) {
    let status = command
        .status()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(status.success(), "{command:?} failed: {status}");
}
fn main() {
    let wasm = env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "wasm32";
    if wasm && env::var_os("CARGO_FEATURE_BROWSER_FINALITY").is_none() {
        return;
    }
    let dir = PathBuf::from("../dreggference/lean");
    let src = "Dreggference/Finality/Scalar.lean";
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    println!("cargo:rerun-if-changed={}", dir.join(src).display());
    println!(
        "cargo:rerun-if-changed={}",
        dir.join("lean-toolchain").display()
    );
    let version = format!(
        "+{}",
        fs::read_to_string(dir.join("lean-toolchain"))
            .unwrap()
            .trim()
    );
    let c = out.join("Scalar.c");
    run(Command::new("lean")
        .current_dir(&dir)
        .args([&version, "-j2", "-c"])
        .arg(&c)
        .arg(src));
    // Compile the whole output, without parsing generated functions. Have
    // the C compiler check our expected ABI against Lean's own declaration.
    fs::write(
        out.join("decision.c"),
        concat!(
            "#include \"Scalar.c\"\n",
            "extern uint8_t dww_eth_observed(uint64_t,uint64_t,uint64_t,uint8_t,",
            "uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t);\n"
        ),
    )
    .unwrap();
    let (mut cc, ar) = if wasm {
        // Use the same toolchain for code generation and the unboxed
        // primitives in lean.h. No WASI libc or copied decision logic.
        let prefix = Command::new("lean")
            .args([&version, "--print-prefix"])
            .output()
            .expect("find Lean toolchain");
        assert!(prefix.status.success(), "lean --print-prefix failed");
        let root = PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim());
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
        "decision.c",
        "-o",
        "decision.o",
    ]));
    // Discard Lean's unused boxed wrappers and initialization sections.
    // Darwin's native linker and wasm rust-lld do this at final link time.
    let object = if env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux" {
        run(Command::new("ld").current_dir(&out).args([
            "-r",
            "--gc-sections",
            "--undefined=dww_eth_observed",
            "decision.o",
            "-o",
            "unboxed.o",
        ]));
        "unboxed.o"
    } else {
        "decision.o"
    };
    let archive = out.join("libfinality.a");
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new(ar)
        .current_dir(&out)
        .args(["rcs", "libfinality.a", object]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=finality");
}
