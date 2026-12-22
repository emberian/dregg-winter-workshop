// Compile the CommonsMind keeper-step decisions, and under lean-native the
// certificate kernels with their accelerator laws.
// No Lake build, workspace writes or dependencies on a user's cached oleans.
use std::{
    collections::HashMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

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

/// Run `jobs` at most `NUM_JOBS` at a time.
fn run_all(jobs: Vec<Command>) {
    let width = env::var("NUM_JOBS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(4usize)
        .max(1);
    let mut jobs = jobs.into_iter();
    loop {
        let wave: Vec<Command> = jobs.by_ref().take(width).collect();
        if wave.is_empty() {
            return;
        }
        std::thread::scope(|s| {
            for mut cmd in wave {
                s.spawn(move || run(&mut cmd));
            }
        });
    }
}

/// The modules a Lean source imports, from its header (comments and blank lines skipped, up to
/// the first other line).
fn imports(src: &str) -> Vec<String> {
    let (mut out, mut comment) = (Vec::new(), false);
    for line in src.lines().map(str::trim) {
        if comment {
            comment = !line.contains("-/");
        } else if line.starts_with("/-") {
            comment = !line.contains("-/");
        } else if let Some(rest) = line
            .strip_prefix("import ")
            .or_else(|| line.strip_prefix("public import "))
        {
            out.extend(rest.split_whitespace().map(String::from));
        } else if !line.is_empty() && !line.starts_with("--") {
            break;
        }
    }
    out
}

/// The slot receiver's two entries, `Solana.SlotReceive` and `PanZk.Solana.BankOpenKey`
/// (`solana_slot`), and their import closure under the panzk and dsig sources, compiled to C in `out` level by level (a module after its imports).
/// The toolchain's own libraries (`Init`, `Std`, `Lean`) are linked from its archives. Returns the C
/// files.
fn slot_receiver(prefix: &Path, roots: [&Path; 2], out: &Path) -> Vec<PathBuf> {
    let mut level: HashMap<String, usize> = HashMap::new();
    let mut found: Vec<(String, PathBuf)> = Vec::new();
    fn visit(
        m: &str,
        roots: [&Path; 2],
        level: &mut HashMap<String, usize>,
        found: &mut Vec<(String, PathBuf)>,
    ) -> usize {
        if let Some(&l) = level.get(m) {
            return l;
        }
        if ["Init", "Std", "Lean"]
            .iter()
            .any(|t| m == *t || m.starts_with(&format!("{t}.")))
        {
            return 0;
        }
        let rel = PathBuf::from(m.replace('.', "/")).with_extension("lean");
        let base = roots
            .into_iter()
            .find(|r| r.join(&rel).is_file())
            .unwrap_or_else(|| panic!("module {m} under neither Lean source root"));
        let src = fs::read_to_string(base.join(&rel)).unwrap();
        let l = 1 + imports(&src)
            .iter()
            .map(|i| visit(i, roots, level, found))
            .max()
            .unwrap_or(0);
        level.insert(m.to_string(), l);
        found.push((m.to_string(), base.to_path_buf()));
        l
    }
    for m in ["Solana.SlotReceive", "PanZk.Solana.BankOpenKey", "Solana.SpanReceive"] {
        visit(m, roots, &mut level, &mut found);
    }
    let top = found.iter().map(|(m, _)| level[m]).max().unwrap_or(0);
    let mut cfiles = Vec::new();
    for l in 1..=top {
        let mut wave = Vec::new();
        for (m, base) in found.iter().filter(|(m, _)| level[m] == l) {
            let rel = PathBuf::from(m.replace('.', "/"));
            let src = base.join(&rel).with_extension("lean");
            println!("cargo:rerun-if-changed={}", src.display());
            let olean = out.join(&rel).with_extension("olean");
            fs::create_dir_all(olean.parent().unwrap()).unwrap();
            let c = olean.with_extension("c");
            let mut cmd = Command::new(prefix.join("bin/lean"));
            cmd.current_dir(out)
                .env("LEAN_PATH", out)
                .args(["-M", "8000", "-j2", "-R"])
                .arg(base)
                .arg("-o")
                .arg(&olean)
                .arg("-c")
                .arg(&c)
                .arg(src);
            wave.push(cmd);
            cfiles.push(c);
        }
        run_all(wave);
    }
    cfiles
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
    // The slot receiver imports `Std` and, through `Dsig.Tactics.StdAxioms`, `Lean`, which with
    // Lean's kernel (`leancpp`) refer to each other: the linker (lld on x86_64 Linux, ld64 on
    // macOS) resolves their archives in any order.
    let slot = env::var_os("CARGO_FEATURE_FULL").is_some();
    if slot {
        println!("cargo:rerun-if-changed=src/solana_slot/bridge.c");
        files.push(root.join("src/solana_slot/bridge.c"));
        files.extend(slot_receiver(&prefix, [&lean, &dsig], &out));
    }
    let mut ar = Command::new("ar");
    ar.current_dir(&out).args(["rcs", "libpanzk_native.a"]);
    let mut cc = Vec::new();
    for file in files {
        let rel = file
            .strip_prefix(&out)
            .or_else(|_| file.strip_prefix(&root))
            .unwrap();
        let obj = out.join(rel.to_string_lossy().replace('/', "_")).with_extension("o");
        let mut cmd = Command::new("cc");
        cmd.args(["-O3", "-fPIC", "-DNDEBUG", "-I"])
            .arg(prefix.join("include"))
            .arg("-c")
            .arg(file)
            .arg("-o")
            .arg(&obj);
        cc.push(cmd);
        ar.arg(obj);
    }
    run_all(cc);
    run(&mut ar);
    for path in [out, prefix.join("lib/lean"), prefix.join("lib")] {
        println!("cargo:rustc-link-search=native={}", path.display());
    }
    println!("cargo:rustc-link-lib=static=panzk_native");
    if slot {
        // `crypto`: the toolchain's OpenSSL, which the runtime's `openssl.cpp` asks for once the
        // `Lean` package is linked.
        for lib in ["leancpp", "Lean", "Std", "crypto"] {
            println!("cargo:rustc-link-lib=static:-bundle={lib}");
        }
    }
    for lib in ["Init", "leanrt", "gmp", "uv", "cadical"] {
        println!("cargo:rustc-link-lib=static:-bundle={lib}");
    }
    // Lean's C++ libraries are built against libc++: the system's on macOS, the toolchain's own
    // (`lib/libc++.a`, `libc++abi.a`) elsewhere, as Lean links its own executables.
    if env::var("CARGO_CFG_TARGET_OS").unwrap() == "macos" {
        println!("cargo:rustc-link-lib=c++");
    } else {
        for lib in ["c++", "c++abi"] {
            println!("cargo:rustc-link-lib=static:-bundle={lib}");
        }
    }
}
