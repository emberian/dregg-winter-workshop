<!-- LLMs: do not edit! the human text block! -->
a messy winter workshop that definitely isn't Santa's
<!-- ok now go with your slop: -->

# Dregg Winter Workshop

[DreggOS Manual (PDF)](docs/manual/dregg-manual.pdf) · [Follow a stipend through the system](docs/manual/one-turn.md) · [Workshop handoff, December 15](docs/notes/workshop-2026-12-15.md)

Unified R&D workshop for post-quantum custody, zero-knowledge spines, and confidential inference.

Each flagship research repository lives in its own top-level directory with full Git commit history preserved (`git subtree`), wired together into a single Cargo workspace (`resolver = "3"`, 66 workspace member crates), plus deterministic standalone export tooling (`scripts/release_over_wall.py`) for over-the-wall per-repository releases.

## Workshop Layout

| Directory | Domain | Upstream Repository | Edition |
| :--- | :--- | :--- | :---: |
| [`dsig-v2/`](dsig-v2/) | Zero-knowledge cryptographic spine: `Fp61`/quintic/binary fields, WHIR, Ring71/OuterLab lattice PCS, Circle-P256, Keccak-GKR, Twist, Catena, Dark-Coord, and Lean 4 soundness proofs | `emberian/dsig-v2` | 2024 |
| [`qsag/`](qsag/) | Zero-dependency `#![no_std]` post-quantum threshold hash signatures (FIPS 205 SLH-DSA, Corduroy, FrontierSumFts, Hem K-to-1 WHIR aggregation, zk-Hem v2 ownership migration, Aeneas/Lean 4 proofs, Solana SBF treasury) | `emberian/qsag` | 2024 |
| [`panzk/`](panzk/) | Semantic zkVM, VOLE-in-the-head (`panzk-voleith`), GF(2) XOR-AND spine coprocessor (`panzk-xorand`), zero-knowledge WebAuthn passkeys (`panzk-passkey` + WASM), and post-quantum zkTLS (`panzk-zktls`) | `emberian/panzk` | 2024 |
| [`hfhss/`](hfhss/) | Confidential AI & Dark Proofs of Useful Work: `#![no_std]` `hfhss-wire`, Prime-Ozaki-II Matrix-FHE, 3-custodian active MPC (`dark-3pc-core`, `dark-nonlin`, `dark-ram`, `dark-pcg-custody`), Zero-Custodian RLWE/StreamReinsPIRe, and BN254 witness encryption (`witness-enc`) | `emberian/hfhss` | 2021 |
| [`dreggference/`](dreggference/) | Verifiable confidential AI network: zero-alloc Pinocchio Solana SBF programs (`dreggference-program`, `dreggference-col-dispute`), `dreggference-wire`, client SDK, and networked inference worker (`dreggference-node`) | `emberian/dreggference` | 2021 |
| [`dragons-breath/`](dragons-breath/) | Tensor droplet computing over M31 (`#![no_std]`), slashable condensers, TEE triad, dead-drop PIR, and WebAssembly Studio (`dragons-breath-wasm`) | `emberian/dragons-breath` | 2021 |
| [`keygate/`](keygate/) | Capability-membrane and streaming secret custody broker, deterministic Solana dCBOR signing policy engine, and Angelic certificate integration | `emberian/keygate` | 2021 |
| [`aikwua/`](aikwua/) | Anti-kleptographic post-quantum meter telemetry with hiding zero-knowledge cumulative state-chain proofs over `dsig-v2` | `emberian/aikwua` | 2024 |
| [`dark-pouw/`](dark-pouw/) | Native C++ / Metal / Vulkan / GLSL worker, LPN-PoUW mining & settlement kernels, StreamReinsPIRe GPU packing, and split client/worker transport extracted from `tools/dark-pouw` | `emberian/llama-dark-pouw` (`tools/dark-pouw`) | C++17 |

## Topological Dependency Graph

```text
qsag (standalone zero-dep Rust + Aeneas/Lean + Solana SBF)

dsig-v2
 ├──▶ panzk ─────────┐
 ├──▶ keygate        ├──▶ hfhss (+ dark-pouw C++/GPU) ──▶ dreggference
 ├──▶ aikwua         │
 └──▶ dragons-breath ┘
```

## Building & Checking

Check all 66 workspace member crates at once from the root:

```bash
cargo check --workspace
```

Standalone `#![no_std]` Solana SBF programs and formal extraction crates are kept in `[workspace].exclude` so their zero-allocator feature sets remain isolated from host `std` feature unification:

```bash
cargo check --manifest-path dreggference/crates/dreggference-program/Cargo.toml
cargo check --manifest-path dreggference/crates/dreggference-col-dispute/Cargo.toml
cargo check --manifest-path qsag/crates/qsag-solana-sbf/Cargo.toml
```

Research crates that no workspace member depends on are archived the same way: listed in `[workspace].exclude`, left in place and buildable on their own. [docs/ARCHIVED_CRATES.md](docs/ARCHIVED_CRATES.md) lists them, why each was archived and what covers the same ground:

```bash
cargo test --locked --release --manifest-path hfhss/crates/witness-enc/Cargo.toml
```

## Over-the-Wall Standalone Releases

Each subrepo retains its original standalone workspace manifest as `<subrepo>/Cargo.standalone.toml`. Use [`scripts/release_over_wall.py`](scripts/release_over_wall.py) to inspect the topological release order, validate cross-subrepo dependencies, or materialize a standalone subrepo tree with `Cargo.standalone.toml` restored to `Cargo.toml` and internal `{ workspace = true }` dependencies rewritten back to pinned `git = "https://github.com/emberian/<dep>.git", rev = "<sha>"` specifications:

```bash
python3 scripts/release_over_wall.py --list
python3 scripts/release_over_wall.py --check dreggference
python3 scripts/release_over_wall.py --export dreggference --out-dir /tmp/dreggference-release
```

## License

Licensed under `AGPL-3.0-or-later` (see [`LICENSE`](LICENSE)). Revisions before 2026-12-17 were published under `Apache-2.0 OR MIT`; the subprojects' `LICENSE-APACHE` and `LICENSE-MIT` files keep those texts for the material published under them, including the paper archives.
