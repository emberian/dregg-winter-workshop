//! Compiles the compute shaders of `shaders/` to SPIR-V under `OUT_DIR/shaders`, where `spirv!` in
//! `src/lib.rs` embeds them. The compiler is the glslang release that `shaders/GLSLANG_VERSION` names:
//! another release writes different (equally valid) modules, so without that release the build stops.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{exit, Command};

fn main() {
    let shaders = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("shaders");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("shaders");
    // The directory covers every source, every include and the pin, and a source added or removed.
    println!("cargo:rerun-if-changed=shaders");
    println!("cargo:rerun-if-env-changed=GLSLANG");

    let pin = read(&shaders.join("GLSLANG_VERSION"));
    let glslang = find_glslang(pin.trim());
    // A module whose source is gone must not stay behind for `spirv!` to find.
    let _ = fs::remove_dir_all(&out);
    fs::create_dir_all(&out).unwrap_or_else(|e| fail(&format!("{}: {e}", out.display())));

    let mut sources: Vec<PathBuf> = fs::read_dir(&shaders)
        .unwrap_or_else(|e| fail(&format!("{}: {e}", shaders.display())))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|x| x == "comp"))
        .collect();
    sources.sort();
    for src in &sources {
        let name = src.file_stem().unwrap().to_str().unwrap();
        let compile = |module: &str, defines: &[&str]| {
            let mut include = OsString::from("-I");
            include.push(&shaders);
            let module = out.join(format!("{module}.spv"));
            let run = Command::new(&glslang)
                .args(["-V", "--target-env", "vulkan1.2"])
                .arg(include)
                .args(defines)
                .arg(src)
                .arg("-o")
                .arg(&module)
                .output()
                .unwrap_or_else(|e| fail(&format!("{}: {e}", glslang.display())));
            if !run.status.success() {
                fail(&format!(
                    "glslang did not compile {} to {}:\n{}{}",
                    src.display(),
                    module.display(),
                    String::from_utf8_lossy(&run.stdout),
                    String::from_utf8_lossy(&run.stderr)
                ));
            }
        };
        // The sidecar's prime-field kernels: one module per field (shaders/include/montfp.glsl).
        if name.starts_with("sidecar_") && name != "sidecar_node" && name != "sidecar_xof" {
            compile(&format!("{name}_fp25519"), &["-DFIELD_FP25519=1"]);
            compile(&format!("{name}_bls381"), &["-DFIELD_BLS381=1"]);
            continue;
        }
        compile(name, &[]);
        if name == "merkle_leaf" || name == "merkle_node" {
            compile(&format!("salted_{name}"), &["-DTREE_SALTED=1"]);
        }
        // The binary trees' Keccak-256 suite, a chain's native hash.
        if name == "bin_merkle_leaf" || name == "bin_merkle_node" {
            compile(&format!("{name}_keccak"), &["-DTREE_KECCAK=1"]);
        }
        // A kernel written for both challenge fields (it includes include/bx_width.glsl): GF(2^320)
        // above, GF(2^192) here.
        if read(src).lines().any(|line| line.starts_with("#include \"include/bx_width.glsl\"")) {
            compile(&format!("{name}_192"), &["-DBX_LIMBS=3"]);
        }
    }
}

/// The glslang executable whose `--version` opens with the line `pin`: the first such among the entries
/// of the environment variable `GLSLANG` (a list in the syntax of `PATH`, because the crates of one
/// workspace may pin different releases), then `glslang` and `glslangValidator` in each `PATH` directory.
fn find_glslang(pin: &str) -> PathBuf {
    let mut candidates: Vec<PathBuf> = env::var_os("GLSLANG").map(|list| env::split_paths(&list).collect()).unwrap_or_default();
    for dir in env::split_paths(&env::var_os("PATH").unwrap_or_default()) {
        for name in ["glslang", "glslangValidator"] {
            candidates.push(dir.join(format!("{name}{}", env::consts::EXE_SUFFIX)));
        }
    }
    let mut others = String::new();
    let mut tried = Vec::new();
    for exe in candidates.iter().filter(|exe| exe.is_file()) {
        if tried.contains(&exe) {
            continue;
        }
        tried.push(exe);
        let version = Command::new(exe)
            .arg("--version")
            .output()
            .ok()
            .and_then(|run| String::from_utf8_lossy(&run.stdout).lines().next().map(|line| line.trim().to_owned()));
        if version.as_deref() == Some(pin) {
            return exe.clone();
        }
        others.push_str(&format!("\n  {}: {}", exe.display(), version.as_deref().unwrap_or("no version")));
    }
    let release = pin.rsplit(':').next().unwrap_or(pin);
    fail(&format!(
        "dsig-vulkan compiles its shaders with glslang {release} (shaders/GLSLANG_VERSION: `{pin}`), and another \
         release writes different SPIR-V. Found in GLSLANG and on PATH:{}\n\
         Set GLSLANG to the `glslang` executable of that release (several executables, separated as in PATH, \
         when crates pin different releases), or put it on PATH.\n\
         https://github.com/KhronosGroup/glslang/releases/tag/{release} has the release: its binaries where it \
         carries them, otherwise build the tag (`cmake -B build -DCMAKE_BUILD_TYPE=Release -DENABLE_OPT=OFF \
         -DBUILD_TESTING=OFF && cmake --build build --target glslang-standalone` leaves \
         build/StandAlone/glslang).",
        if others.is_empty() { " no glslang" } else { others.as_str() }
    ))
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())))
}

fn fail(message: &str) -> ! {
    eprintln!("error: {message}");
    exit(1)
}
