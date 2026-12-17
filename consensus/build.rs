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
    if env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "wasm32" {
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
    run(Command::new("leanc").current_dir(&out).args([
        &version,
        "-O2",
        "-fPIC",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
        "decision.c",
        "-o",
        "decision.o",
    ]));
    // Discard Lean's unused boxed wrappers and initialization sections.
    // Darwin's native linker removes dead sections at final link time.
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
    run(Command::new("ar")
        .current_dir(&out)
        .args(["rcs", "libfinality.a", object]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=finality");
}
