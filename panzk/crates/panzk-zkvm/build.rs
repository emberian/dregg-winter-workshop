// Compile the certificate kernels and check the accelerator laws.
// No Lake build, workspace writes or dependencies on a user's cached oleans.
use std::{env, fs, path::PathBuf, process::Command};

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
