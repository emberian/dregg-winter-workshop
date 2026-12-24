// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compiles the compute shaders of `shaders/fhe` and `shaders/stream` to SPIR-V under `OUT_DIR/shaders`,
//! where `spirv!` in `src/lib.rs` embeds them. The compilers are the glslang release that
//! `shaders/GLSLANG_VERSION` names and the glslc (shaderc) build that `shaders/GLSLC_VERSION` names: other
//! releases write different (equally valid) modules, so without those two the build stops. Without the feature
//! `gpu` there is nothing to compile.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{exit, Command};

/// `(N, LOGN, WGS)` of the block kernels `q_mask` and `q_rows`: one module per ring degree.
const STREAM_DEGREES: [(u32, u32, u32); 3] = [(256, 8, 256), (2048, 11, 256), (4096, 12, 512)];

fn main() {
    if env::var_os("CARGO_FEATURE_GPU").is_none() {
        println!("cargo:rerun-if-changed=build.rs");
        return;
    }
    let shaders = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("shaders");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("shaders");
    // The two directories cover every source and include, and a source added or removed.
    for input in ["shaders/fhe", "shaders/stream", "shaders/GLSLANG_VERSION", "shaders/GLSLC_VERSION"] {
        println!("cargo:rerun-if-changed={input}");
    }
    println!("cargo:rerun-if-env-changed=GLSLANG");
    println!("cargo:rerun-if-env-changed=GLSLC");

    let glslang = find_glslang(read(&shaders.join("GLSLANG_VERSION")).trim());
    let glslc = find_glslc(read(&shaders.join("GLSLC_VERSION")).trim());
    // A module whose source is gone must not stay behind for `spirv!` to find.
    let _ = fs::remove_dir_all(&out);
    for dir in ["fhe", "stream"] {
        fs::create_dir_all(out.join(dir)).unwrap_or_else(|e| fail(&format!("{}: {e}", out.join(dir).display())));
    }

    // shaders/fhe: SPIR-V 1.5 for Vulkan 1.2, one module per source.
    let fhe = shaders.join("fhe");
    let mut sources: Vec<PathBuf> = fs::read_dir(&fhe)
        .unwrap_or_else(|e| fail(&format!("{}: {e}", fhe.display())))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|x| x == "comp"))
        .collect();
    sources.sort();
    for src in &sources {
        let module = out.join("fhe").join(src.file_name().unwrap()).with_extension("spv");
        run(Command::new(&glslang).args(["-V", "--target-env", "vulkan1.2"]).arg(include(&fhe)), src, &module);
    }

    // shaders/stream: the block kernels, optimised by glslc; the scan kernel in its two forms by glslang
    // (the Rust side loads `scan_dot` where the device has `shaderIntegerDotProduct`, else `scan_mad`).
    let stream = shaders.join("stream");
    let glslc_flags = ["-fshader-stage=compute", "--target-env=vulkan1.2", "-O"];
    for (n, logn, wgs) in STREAM_DEGREES {
        for kernel in ["q_mask", "q_rows"] {
            run(
                Command::new(&glslc).args(glslc_flags).arg(include(&stream)).args([
                    format!("-DN={n}"),
                    format!("-DLOGN={logn}"),
                    format!("-DWGS={wgs}"),
                ]),
                &stream.join(format!("{kernel}.comp")),
                &out.join(format!("stream/{kernel}_n{n}.spv")),
            );
        }
    }
    run(
        Command::new(&glslc).args(glslc_flags).arg(include(&stream)),
        &stream.join("q_transpose.comp"),
        &out.join("stream/q_transpose.spv"),
    );
    for (module, defines) in [("scan_dot", &["-DUSE_DOT"][..]), ("scan_mad", &[][..])] {
        run(
            Command::new(&glslang).args(["-V", "--target-env", "vulkan1.3"]).arg(include(&stream)).args(defines),
            &stream.join("scan.comp"),
            &out.join(format!("stream/{module}.spv")),
        );
    }
}

fn include(dir: &Path) -> OsString {
    let mut flag = OsString::from("-I");
    flag.push(dir);
    flag
}

/// Runs `compiler <src> -o <module>`.
fn run(compiler: &mut Command, src: &Path, module: &Path) {
    let done = compiler
        .arg(src)
        .arg("-o")
        .arg(module)
        .output()
        .unwrap_or_else(|e| fail(&format!("{}: {e}", compiler.get_program().to_string_lossy())));
    if !done.status.success() {
        fail(&format!(
            "{} did not compile {} to {}:\n{}{}",
            compiler.get_program().to_string_lossy(),
            src.display(),
            module.display(),
            String::from_utf8_lossy(&done.stdout),
            String::from_utf8_lossy(&done.stderr)
        ));
    }
}

/// The executables to try for one compiler: the entries of the environment variable `var` (a list in the
/// syntax of `PATH`, because the crates of one workspace may pin different releases), then each of `names`
/// in each `PATH` directory. Each comes with the output of its `--version` (`None` when it did not run).
fn candidates(var: &str, names: &[&str]) -> Vec<(PathBuf, Option<String>)> {
    let mut found: Vec<PathBuf> = env::var_os(var).map(|list| env::split_paths(&list).collect()).unwrap_or_default();
    for dir in env::split_paths(&env::var_os("PATH").unwrap_or_default()) {
        for name in names {
            found.push(dir.join(format!("{name}{}", env::consts::EXE_SUFFIX)));
        }
    }
    let mut tried = Vec::new();
    found.retain(|exe| exe.is_file() && !tried.contains(exe) && {
        tried.push(exe.clone());
        true
    });
    found
        .into_iter()
        .map(|exe| {
            let version = Command::new(&exe).arg("--version").output().ok().map(|run| String::from_utf8_lossy(&run.stdout).into_owned());
            (exe, version)
        })
        .collect()
}

fn listed(others: &[String]) -> String {
    if others.is_empty() {
        " none".to_owned()
    } else {
        others.iter().map(|other| format!("\n  {other}")).collect()
    }
}

/// The glslang executable whose `--version` opens with the line `pin`.
fn find_glslang(pin: &str) -> PathBuf {
    let mut others = Vec::new();
    for (exe, version) in candidates("GLSLANG", &["glslang", "glslangValidator"]) {
        let line = version.as_deref().and_then(|v| v.lines().next()).map(str::trim);
        if line == Some(pin) {
            return exe;
        }
        others.push(format!("{}: {}", exe.display(), line.unwrap_or("no version")));
    }
    let release = pin.rsplit(':').next().unwrap_or(pin);
    fail(&format!(
        "dark-pouw compiles its shaders with glslang {release} (shaders/GLSLANG_VERSION: `{pin}`), and another \
         release writes different SPIR-V. Found in GLSLANG and on PATH:{}\n\
         Set GLSLANG to the `glslang` executable of that release (several executables, separated as in PATH, \
         when crates pin different releases), or put it on PATH.\n\
         https://github.com/KhronosGroup/glslang/releases/tag/{release} has the release: its binaries where it \
         carries them, otherwise build the tag (`cmake -B build -DCMAKE_BUILD_TYPE=Release -DENABLE_OPT=OFF \
         -DBUILD_TESTING=OFF && cmake --build build --target glslang-standalone` leaves \
         build/StandAlone/glslang).",
        listed(&others)
    ))
}

/// The first two words of each of the first three lines of `glslc --version`: shaderc's release and the
/// SPIRV-Tools and glslang it was built from. What follows them on a line differs between builds of one
/// source (`unknown hash, <date>` from a tarball).
fn glslc_identity(version: &str) -> Vec<String> {
    version.lines().take(3).map(|line| line.split_whitespace().take(2).collect::<Vec<_>>().join(" ")).collect()
}

/// The glslc executable whose `--version` names the three components of `pin` (`shaders/GLSLC_VERSION`).
fn find_glslc(pin: &str) -> PathBuf {
    let want = glslc_identity(pin);
    let mut others = Vec::new();
    for (exe, version) in candidates("GLSLC", &["glslc"]) {
        let identity = version.as_deref().map(glslc_identity);
        if identity.as_ref() == Some(&want) {
            return exe;
        }
        let identity = identity.filter(|id| !id.is_empty()).map_or("no version".to_owned(), |id| id.join(", "));
        others.push(format!("{}: {identity}", exe.display()));
    }
    let release = want.first().and_then(|line| line.split(' ').nth(1)).unwrap_or(pin);
    fail(&format!(
        "dark-pouw compiles its block kernels with glslc of {} (shaders/GLSLC_VERSION), and another build \
         writes different SPIR-V. Found in GLSLC and on PATH:{}\n\
         Set GLSLC to that `glslc` executable, or put it on PATH.\n\
         glslc is shaderc's compiler: https://github.com/google/shaderc at tag {release}, built with the \
         SPIRV-Tools and glslang its DEPS file names; the LunarG Vulkan SDK made from those releases ships it \
         as bin/glslc.",
        want.join(", "),
        listed(&others)
    ))
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())))
}

fn fail(message: &str) -> ! {
    eprintln!("error: {message}");
    exit(1)
}
