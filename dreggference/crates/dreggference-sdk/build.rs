//! Compile the local ledger's capacity, purchase and admission decisions
//! from dreggference/lean/Dreggference/D12Room.lean and print its size
//! limits. The unboxed exports need no Lean runtime. There is no Rust copy
//! of any of these rules, so a host without the pinned toolchain cannot
//! build. Also check Dreggference/D12Ledger.lean, the ledger whose appends
//! those decisions admit, and print the transitions of D12LedgerVectors.lean
//! for the test `d12_ledger_replays_lean_vectors`.
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

const EXPORTS: [&str; 5] = [
    "dww_d12_room",
    "dww_d12_split",
    "dww_d12_onward",
    "dww_d12_credit",
    "dww_d12_debit",
];

fn run(command: &mut Command) -> Vec<u8> {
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

fn main() {
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let module = "Dreggference/D12Room.lean";
    let printer = "D12RoomRust.lean";
    let ledger = "Dreggference/D12Ledger.lean";
    let vectors = "D12LedgerVectors.lean";
    for input in [module, printer, ledger, vectors, "lean-toolchain"] {
        println!("cargo:rerun-if-changed={}", lean.join(input).display());
    }
    println!("cargo:rerun-if-changed=build.rs");
    let version = format!(
        "+{}",
        fs::read_to_string(lean.join("lean-toolchain"))
            .unwrap()
            .trim()
    );
    // Both files are a few hundred lines over the prelude. Bound them anyway.
    let limits = ["-M", "4096", "-j1"];
    fs::create_dir_all(out.join("Dreggference")).unwrap();
    run(Command::new("lean")
        .current_dir(&lean)
        .arg(&version)
        .args(limits)
        .arg("-o")
        .arg(out.join("Dreggference/D12Room.olean"))
        .arg("-c")
        .arg(out.join("D12Room.c"))
        .arg(module));
    let bounds = run(Command::new("lean")
        .current_dir(&lean)
        .env("LEAN_PATH", &out)
        .arg(&version)
        .args(limits)
        .args(["--run", printer]));
    fs::write(out.join("d12_room.rs"), bounds).unwrap();
    run(Command::new("lean")
        .current_dir(&lean)
        .env("LEAN_PATH", &out)
        .arg(&version)
        .args(limits)
        .arg("-o")
        .arg(out.join("Dreggference/D12Ledger.olean"))
        .arg(ledger));
    let transitions = run(Command::new("lean")
        .current_dir(&lean)
        .env("LEAN_PATH", &out)
        .arg(&version)
        .args(limits)
        .args(["--run", vectors]));
    fs::write(out.join("d12_vectors.txt"), transitions).unwrap();

    // Compile the whole output and let the C compiler compare the ABI the
    // Rust declares with Lean's own declarations.
    fs::write(
        out.join("room.c"),
        concat!(
            "#include \"D12Room.c\"\n",
            "extern uint8_t dww_d12_room(uint64_t,uint64_t,uint64_t,uint64_t);\n",
            "extern uint64_t dww_d12_split(uint64_t,uint64_t);\n",
            "extern uint64_t dww_d12_onward(uint64_t,uint64_t,uint64_t);\n",
            "extern uint8_t dww_d12_credit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n",
            "extern uint8_t dww_d12_debit(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,",
            "uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n"
        ),
    )
    .unwrap();
    run(Command::new("leanc").current_dir(&out).arg(&version).args([
        "-fPIC",
        "-O2",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
        "room.c",
        "-o",
        "room.o",
    ]));
    // Drop Lean's boxed wrappers and module initializer, which refer to the
    // runtime. Darwin's linker discards them at the final link.
    let object = if env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux" {
        let mut ld = Command::new("ld");
        ld.current_dir(&out).args(["-r", "--gc-sections"]);
        for name in EXPORTS {
            ld.arg(format!("--undefined={name}"));
        }
        run(ld.args(["room.o", "-o", "unboxed.o"]));
        "unboxed.o"
    } else {
        "room.o"
    };
    let archive = out.join("libd12room.a");
    if archive.exists() {
        fs::remove_file(&archive).unwrap();
    }
    run(Command::new("ar")
        .current_dir(&out)
        .args(["rcs", "libd12room.a", object]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=d12room");
}
