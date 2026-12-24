//! Compile the local ledger's capacity, purchase and admission decisions
//! from dreggference/lean/Dreggference/D12Room.lean and print its size
//! limits. The unboxed exports need no Lean runtime. There is no Rust copy
//! of any of these rules, so a host without the pinned toolchain cannot
//! build. Everything Lean here is a target of the dreggference Lake
//! project: the C of `Dreggference.D12Room`, the printer `d12-room-rust`,
//! and `d12-ledger-vectors`, which elaborates Dreggference/D12Ledger.lean
//! and prints the transitions the test `d12_ledger_replays_lean_vectors`
//! replays.
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

const EXPORTS: [&str; 5] = [
    "dww_d12_room",
    "dww_d12_split",
    "dww_d12_onward",
    "dww_d12_step",
    "dww_d12_auction",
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
    let lean = Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for input in [
        "Dreggference/D12Room.lean",
        "D12RoomRust.lean",
        "Dreggference/D12Ledger.lean",
        "D12LedgerVectors.lean",
        "lakefile.toml",
        "lean-toolchain",
    ] {
        println!("cargo:rerun-if-changed={}", lean.join(input).display());
    }
    println!("cargo:rerun-if-changed=build.rs");
    let version = format!(
        "+{}",
        fs::read_to_string(lean.join("lean-toolchain"))
            .unwrap()
            .trim()
    );
    // The C of D12Room and both printers are targets of the dreggference
    // Lake project. Building them elaborates D12Ledger, whose theorems the
    // vectors import, and nothing outside Init.
    run(Command::new("lake").current_dir(&lean).args([
        "build",
        "Dreggference.D12Room:c",
        "d12-room-rust",
        "d12-ledger-vectors",
    ]));
    let build = lean.join(".lake/build");
    let bounds = run(&mut Command::new(build.join("bin/d12-room-rust")));
    fs::write(out.join("d12_room.rs"), bounds).unwrap();
    let transitions = run(&mut Command::new(build.join("bin/d12-ledger-vectors")));
    fs::write(out.join("d12_vectors.txt"), transitions).unwrap();
    // Lake may keep its outputs read-only and a copy has the mode of its source, so the copy of an
    // earlier run in this OUT_DIR is removed and not written over.
    let room = out.join("D12Room.c");
    if room.exists() {
        fs::remove_file(&room).unwrap();
    }
    fs::copy(build.join("ir/Dreggference/D12Room.c"), &room).unwrap();

    // Compile the whole output and let the C compiler compare the ABI the
    // Rust declares with Lean's own declarations.
    fs::write(
        out.join("room.c"),
        concat!(
            "#include \"D12Room.c\"\n",
            "extern uint8_t dww_d12_room(uint64_t,uint64_t,uint64_t,uint64_t);\n",
            "extern uint64_t dww_d12_split(uint64_t,uint64_t);\n",
            "extern uint64_t dww_d12_onward(uint64_t,uint64_t,uint64_t);\n",
            "extern uint8_t dww_d12_step(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,",
            "uint8_t,uint8_t,uint8_t,uint8_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n",
            "extern uint8_t dww_d12_auction(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,",
            "uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n"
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
