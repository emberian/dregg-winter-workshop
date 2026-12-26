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

/// `lean -c` on `module`, once for each content of the file and toolchain in a target directory: the
/// file imports nothing beyond the prelude, so these two decide the C. Every feature set of a crate
/// has a build script run of its own, and compiling its receivers takes minutes on a busy machine.
/// An entry of `<profile directory>/lean-c` holds the source and the toolchain it was made from, which
/// are compared whole, so the name's hash only finds it.
fn lean_to_c(project: &Path, module: &str, version: &str, c: &Path) {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let source = fs::read(project.join(module)).unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    // OUT_DIR is <profile directory>/build/<package>-<hash>/out
    let store = out.ancestors().nth(3).unwrap().join("lean-c");
    let mut hasher = DefaultHasher::new();
    (&source, version).hash(&mut hasher);
    let entry = store.join(format!("{:016x}", hasher.finish()));
    let made_from = |name: &str, bytes: &[u8]| fs::read(entry.join(name)).is_ok_and(|kept| kept == bytes);
    if made_from("source.lean", &source) && made_from("toolchain", version.as_bytes()) {
        fs::copy(entry.join("out.c"), c).unwrap();
        return;
    }
    run(Command::new("lean")
        .current_dir(project)
        .arg(version)
        .args(["-M", "4096", "-j1", "-c"])
        .arg(c)
        .arg(module));
    // Whole or not at all: another build script may be making the same entry.
    let new = store.join(format!("new-{}-{:016x}", std::process::id(), hasher.finish()));
    fs::create_dir_all(&new).unwrap();
    fs::copy(c, new.join("out.c")).unwrap();
    fs::write(new.join("source.lean"), &source).unwrap();
    fs::write(new.join("toolchain"), version).unwrap();
    if fs::rename(&new, &entry).is_err() {
        fs::remove_dir_all(&new).unwrap();
    }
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
    lean_to_c(project, module, &version, &out.join(&c));

    let lean_prefix = || {
        let prefix = run(Command::new("lean").args([&version, "--print-prefix"]));
        PathBuf::from(String::from_utf8(prefix).unwrap().trim())
    };
    let source = fs::read_to_string(out.join(&c)).unwrap();
    let header = fs::read_to_string(lean_prefix().join("include/lean/lean.h")).unwrap();
    if let Err(calls) = runtime_free(&source, &header, exports) {
        panic!("{module}: the code its exports reach calls the Lean runtime or uses boxed values: {calls:?}");
    }

    let msvc = env::var("CARGO_CFG_TARGET_ENV").is_ok_and(|e| e == "msvc");
    let mut shim = if msvc {
        // COFF has no equivalent of our relocatable ld --gc-sections step. Make the
        // generated helpers private so clang can discard the unused boxed wrappers and
        // initializer before linking. Keep the exact same C bodies and prototype checks.
        let mut text = String::with_capacity(source.len());
        for line in source.split_inclusive('\n') {
            if let Some(decl) = line.strip_prefix("LEAN_EXPORT ") {
                let name = decl.split_once('(').and_then(|(head, _)| head.rsplit([' ', '*']).next());
                if !exports.iter().any(|&(export, _)| Some(export) == name) {
                    text.push_str("static ");
                }
                text.push_str(decl);
            } else {
                text.push_str(line);
            }
        }
        text.push('\n');
        text
    } else {
        format!("#include \"{c}\"\n")
    };
    for (name, prototype) in exports {
        shim.push_str("extern ");
        shim.push_str(&prototype.replace('%', name));
        shim.push_str(";\n");
    }
    let shim_c = format!("{lib_name}.c");
    fs::write(out.join(&shim_c), shim).unwrap();

    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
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
    } else if msvc {
        // leanc and ar default to the host ABI. Use the pinned toolchain's clang
        // and freestanding headers to produce a COFF object for Cargo's target.
        let root = lean_prefix();
        let mut clang = Command::new(root.join("bin/clang"));
        clang
            .arg(format!("--target={}", env::var("TARGET").unwrap()))
            .args(["-ffreestanding", "-nostdinc", "-DNDEBUG", "-isystem"])
            .arg(root.join("include/clang"))
            .arg("-I")
            .arg(root.join("include"));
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
    let archive = out.join(if msvc { format!("{lib_name}.lib") } else { format!("lib{lib_name}.a") });
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    let mut ar = Command::new(ar);
    if msvc {
        ar.arg("--format=coff");
    }
    run(ar.current_dir(&out).arg("rcs").arg(&archive).arg(&object));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static={lib_name}");
}

/// The functions `lean -c` defined in `source`, by name, with their bodies: a definition starts
/// at a line `LEAN_EXPORT …(…) {` or `static …(…) {` and runs until its braces close (the
/// generated code is not indented).
fn definitions(source: &str) -> std::collections::HashMap<&str, &str> {
    let mut defs = std::collections::HashMap::new();
    let mut lines = source.split_inclusive('\n');
    let mut offset = 0;
    while let Some(line) = lines.next() {
        offset += line.len();
        let head = line.trim_end();
        if !(head.starts_with("LEAN_EXPORT ") || head.starts_with("static ")) || !head.ends_with('{') || head.contains('=') {
            continue;
        }
        let Some(open) = head.find('(') else { continue };
        let name = head[..open].rsplit([' ', '*']).next().unwrap_or("");
        let body_start = offset;
        let mut depth = 1i64;
        for line in lines.by_ref() {
            offset += line.len();
            depth += line.matches('{').count() as i64 - line.matches('}').count() as i64;
            if depth <= 0 {
                break;
            }
        }
        if !name.is_empty() {
            defs.insert(name, &source[body_start..offset]);
        }
    }
    defs
}

/// The identifiers called in `body`: a name followed by `(`.
fn callees(body: &str) -> impl Iterator<Item = &str> {
    let bytes = body.as_bytes();
    let ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    (0..bytes.len()).filter_map(move |i| {
        if bytes[i] != b'(' {
            return None;
        }
        let mut j = i;
        while j > 0 && ident(bytes[j - 1]) {
            j -= 1;
        }
        (j < i && (j == 0 || !ident(bytes[j - 1]))).then(|| &body[j..i])
    })
}

/// **The code the exports reach needs no Lean runtime.** From each export, through every call to
/// a function `lean -c` wrote (`l_…`), no function uses a boxed `lean_object` or reads a global
/// the module initializer sets (a closed term lifted out, such as a `UInt64` power, computed by
/// `l_UInt64_pow` at initialization), every `l_…` callee is defined in `source` (not in the
/// runtime's library), and every `lean_…` callee is a `static inline` scalar helper of `lean.h`. The `Err` names what breaks it.
pub fn runtime_free(source: &str, header: &str, exports: &[(&str, &str)]) -> Result<(), Vec<String>> {
    let defs = definitions(source);
    let inline: std::collections::HashSet<&str> = header
        .lines()
        .filter_map(|l| l.strip_prefix("static inline "))
        .filter_map(|l| l.find('(').map(|p| l[..p].rsplit([' ', '*']).next().unwrap_or("")))
        .collect();
    // Globals the module initializer fills (`static T l_…;`, a closed term `lean -c` lifted out):
    // without the runtime's initialization they are never set.
    let lifted: Vec<&str> = source
        .lines()
        .filter_map(|l| l.strip_prefix("static "))
        .filter(|l| l.ends_with(';') && !l.contains('(') && !l.contains('=') && !l.starts_with("const "))
        .filter_map(|l| l.trim_end_matches(';').rsplit([' ', '*']).next())
        .collect();
    let mut bad = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<&str> = exports.iter().map(|(name, _)| *name).collect();
    while let Some(f) = stack.pop() {
        if !seen.insert(f) {
            continue;
        }
        let Some(body) = defs.get(f) else {
            bad.push(format!("{f} is not defined in the module"));
            continue;
        };
        if body.contains("lean_object") {
            bad.push(format!("{f} uses boxed values"));
        }
        for global in &lifted {
            if body.match_indices(global).any(|(i, _)| {
                let next = body.as_bytes().get(i + global.len()).copied().unwrap_or(b' ');
                !(next.is_ascii_alphanumeric() || next == b'_')
            }) {
                bad.push(format!("{f} reads {global}, which the module initializer sets"));
            }
        }
        for callee in callees(body) {
            if callee.starts_with("l_") {
                stack.push(callee);
            } else if callee.starts_with("lean_") && !inline.contains(callee) {
                bad.push(format!("{f} calls {callee}"));
            }
        }
    }
    if bad.is_empty() { Ok(()) } else { Err(bad) }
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
