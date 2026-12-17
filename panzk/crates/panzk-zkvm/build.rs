// Compile the CommonsMind keeper-step decisions, and under lean-native the
// certificate kernels with their accelerator laws.
// No Lake build, workspace writes or dependencies on a user's cached oleans.
use std::{env, fs, path::PathBuf, process::Command};

const COMMONS_MIND: &str = "PanZk/Bushel/CommonsMindDecide.lean";
// The C compiler compares these with Lean's own declarations.
const COMMONS_MIND_ABI: &str = "\
#include \"CommonsMindDecide.c\"
extern uint8_t dww_cm_spend(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t dww_cm_spent_after(uint64_t,uint64_t);
extern uint64_t dww_cm_free_after(uint64_t,uint64_t);
extern uint8_t dww_cm_mail(uint64_t,uint64_t,uint64_t);
extern uint64_t dww_cm_mail_after(uint64_t,uint64_t);
extern uint8_t dww_cm_open_envelope(uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t);
extern uint8_t dww_cm_open_worker(uint64_t,uint64_t,uint8_t);
extern uint8_t dww_cm_open_receipt(uint64_t,uint64_t,uint64_t,uint64_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t);
";
const COMMONS_MIND_EXPORTS: [&str; 8] = [
    "dww_cm_spend",
    "dww_cm_spent_after",
    "dww_cm_free_after",
    "dww_cm_mail",
    "dww_cm_mail_after",
    "dww_cm_open_envelope",
    "dww_cm_open_worker",
    "dww_cm_open_receipt",
];

/// commons_mind.rs has no copy of the treasury, mail-gas or open-weights
/// acceptance rules: it links the unboxed exports of this one Lean file,
/// which imports nothing and needs no Lean runtime. A host without the
/// pinned toolchain cannot build the `full` feature.
fn commons_mind_decisions(root: &PathBuf, out: &PathBuf) {
    let lean = root.join("../../lean");
    for input in [COMMONS_MIND, "lean-toolchain"] {
        println!("cargo:rerun-if-changed={}", lean.join(input).display());
    }
    let version = format!(
        "+{}",
        fs::read_to_string(lean.join("lean-toolchain"))
            .unwrap()
            .trim()
    );
    run(Command::new("lean")
        .current_dir(&lean)
        .arg(&version)
        .args(["-M", "4096", "-j1", "-o"])
        .arg(out.join("CommonsMindDecide.olean"))
        .arg("-c")
        .arg(out.join("CommonsMindDecide.c"))
        .arg(COMMONS_MIND));
    fs::write(out.join("commons_mind_decide.c"), COMMONS_MIND_ABI).unwrap();
    run(Command::new("leanc").current_dir(out).arg(&version).args([
        "-fPIC",
        "-O2",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
        "commons_mind_decide.c",
        "-o",
        "commons_mind_decide.o",
    ]));
    // Drop Lean's boxed wrappers and module initializer, which refer to the
    // runtime. Darwin's linker discards them at the final link.
    let object = if env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux" {
        let mut ld = Command::new("ld");
        ld.current_dir(out).args(["-r", "--gc-sections"]);
        for name in COMMONS_MIND_EXPORTS {
            ld.arg(format!("--undefined={name}"));
        }
        run(ld.args(["commons_mind_decide.o", "-o", "commons_mind_unboxed.o"]));
        "commons_mind_unboxed.o"
    } else {
        "commons_mind_decide.o"
    };
    let archive = out.join("libcommons_mind_decide.a");
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new("ar")
        .current_dir(out)
        .args(["rcs", "libcommons_mind_decide.a", object]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=commons_mind_decide");
}

fn run(cmd: &mut Command) {
    assert!(
        cmd.status()
            .unwrap_or_else(|e| panic!("{cmd:?}: {e}"))
            .success(),
        "{cmd:?}"
    );
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if env::var_os("CARGO_FEATURE_FULL").is_some() {
        commons_mind_decisions(
            &PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()),
            &PathBuf::from(env::var_os("OUT_DIR").unwrap()),
        );
    }
    if env::var_os("CARGO_FEATURE_LEAN_NATIVE").is_none() {
        return;
    }
    assert_eq!(
        env::var("HOST"),
        env::var("TARGET"),
        "lean-native requires a native build"
    );
    assert_eq!(env::var("CARGO_CFG_TARGET_ENDIAN").unwrap(), "little");
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let lean = root.join("../../lean").canonicalize().unwrap();
    let dsig = root.join("../../../dsig-v2/lean").canonicalize().unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    println!(
        "cargo:rerun-if-changed={}",
        lean.join("lean-toolchain").display()
    );
    println!("cargo:rerun-if-changed=src/zolean/bridge.c");
    let p = Command::new("lean")
        .current_dir(&lean)
        .arg("--print-prefix")
        .output()
        .expect("lean-native needs Lean via elan");
    assert!(p.status.success(), "{}", String::from_utf8_lossy(&p.stderr));
    let prefix = PathBuf::from(String::from_utf8(p.stdout).unwrap().trim());
    let mut files = vec![root.join("src/zolean/bridge.c")];
    for name in [
        "Dsig/Emit/TurboShake",
        "PanZk/Native/Words",
        "PanZk/Native/Levels",
        "PanZk/Native/Exprs",
        "PanZk/Native/Hol",
    ] {
        let base = if name.starts_with("Dsig") {
            &dsig
        } else {
            &lean
        };
        let src = base.join(name).with_extension("lean");
        println!("cargo:rerun-if-changed={}", src.display());
        let obj = out.join(name).with_extension("olean");
        fs::create_dir_all(obj.parent().unwrap()).unwrap();
        let c = obj.with_extension("c");
        run(Command::new(prefix.join("bin/lean"))
            .current_dir(&out)
            .env("LEAN_PATH", &out)
            .args(["-j2", "-R"])
            .arg(base)
            .arg("-o")
            .arg(obj)
            .arg("-c")
            .arg(&c)
            .arg(src));
        files.push(c);
    }
    for law in ["WordLaws", "Projection", "Feedback"] {
        let src = lean.join(format!("PanZk/Native/{law}.lean"));
        println!("cargo:rerun-if-changed={}", src.display());
        run(Command::new(prefix.join("bin/lean"))
            .current_dir(&out)
            .env("LEAN_PATH", &out)
            .args(["-j2", "-R"])
            .arg(&lean)
            .arg(src));
    }
    let mut ar = Command::new("ar");
    ar.current_dir(&out).args(["rcs", "libpanzk_native.a"]);
    for file in files {
        let obj = out.join(file.file_stem().unwrap()).with_extension("o");
        run(Command::new("cc")
            .args(["-O3", "-fPIC", "-DNDEBUG", "-I"])
            .arg(prefix.join("include"))
            .arg("-c")
            .arg(file)
            .arg("-o")
            .arg(&obj));
        ar.arg(obj);
    }
    run(&mut ar);
    for path in [out, prefix.join("lib/lean"), prefix.join("lib")] {
        println!("cargo:rustc-link-search=native={}", path.display());
    }
    println!("cargo:rustc-link-lib=static=panzk_native");
    for lib in ["Init", "leanrt", "gmp", "uv", "cadical"] {
        println!("cargo:rustc-link-lib=static:-bundle={lib}");
    }
    println!(
        "cargo:rustc-link-lib={}",
        if env::var("CARGO_CFG_TARGET_OS").unwrap() == "macos" {
            "c++"
        } else {
            "stdc++"
        }
    );
}
