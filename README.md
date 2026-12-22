<!-- LLMs: do not edit! the human text block! -->
a messy winter workshop that definitely isn't Santa's
<!-- ok now go with your slop: -->

# Dregg Winter Workshop

[DreggOS Manual (PDF)](docs/manual/dregg-manual.pdf) · [Follow a stipend through the system](docs/manual/one-turn.md) · [Live demo](https://fi-demo.dregg.pro/) · [Operations log](docs/notes/fi-operations.md) · [Working rules for agents](AGENTS.md)

A research monorepo for a post-quantum proof system and the things built on it: private payments settled on Solana and Ethereum, proofs about other chains' programs and consensus, delegated authority, notary-witnessed web calls, an agent runtime, and verifiable inference.

It is a workshop. Parts run on public testnets, parts are theorems waiting for their first run, and parts are research that nothing depends on. This file says which is which as of 17 December 2026.

## How it is built

- **Lean first.** Circuits, verifier pieces, admission rules and authorization decisions are written in Lean 4 with their theorems, then emitted or compiled. Rust loads what Lean emits and keeps no second copy. Where a theorem is still about a model, or rests on an assumption, the assumption has a name.
- **Hash-based and transparent throughout.** The main prover works over binary fields (64-bit words, 320-bit challenges) with a hash-based opening. There is no trusted setup and no pairing-based wrapper at the end of a recursion.
- **No fixed instruction set at the core.** A statement is a Lean relation compiled to a circuit. Programs of other machines (EVM, Solana sBPF) are lifted from their deployed bytes to relations, with theorems against formal semantics of those machines.
- **Hiding by default** for small proofs, with an exact check before release.

```text
 applications   payments · authorization · witnessed calls · agent runtime · inference
 statements     Lean decisions compiled to C · SemVM books · lifted EVM and sBPF programs
                other chains' consensus (Solana banks, Ethereum light client)
 recursion      the cycle: nodes verify whole child proofs, trees via joins, ~350 KB receipts
 circuit form   Lean circuits with coprocessor calls, uniform blocks, verified passes
 prover         one committed bit table + coprocessors (Keccak, batched hash templates,
                integer multiply, lookups, read/write memory), each argued by sum-check
 fields         GF(2^64) words, GF(2^320) challenges, hash-based opening
                + a native prime-field prover for curve work, linked by a MAC
```

## What is here

| Area | Where | State |
| :--- | :--- | :--- |
| Binary-field prover and its coprocessors | [`dsig-v2/crates/dsig-binfield`](dsig-v2/crates/dsig-binfield), [`dsig-slab`](dsig-v2/crates/dsig-slab), [`dsig-twist`](dsig-v2/crates/dsig-twist) | Runs. Hiding mode runs. |
| Circuit form and verified passes | [`dsig-v2/lean/Dsig/Compiler`](dsig-v2/lean/Dsig/Compiler) | Calls, uniform blocks, a checked run order, lookups; passes proved sound and complete. |
| Recursion (chains and trees of proofs) | [`dsig-v2/crates/dsig-sheetpan`](dsig-v2/crates/dsig-sheetpan), [`panzk/lean/PanZk/Zkvm`](panzk/lean/PanZk/Zkvm) | Runs: steps, two-child joins, a shared-opening join. Soundness is a Lean theorem with two of six premises still assumed. |
| The verifier as one Lean definition | [`dsig-v2/lean/Dsig/Verifier`](dsig-v2/lean/Dsig/Verifier) | Started. The native verifier is still hand-written Rust; the wiring kernels are Lean, proved, and linked behind a feature. |
| Semantic zkVM | [`panzk/crates/panzk-zkvm`](panzk/crates/panzk-zkvm) | Runs. Books of Lean-compiled regions; batched turns measured. |
| Native-field prover (P-256, secp256k1, Ed25519, BLS12-381) | [`dsig-v2/crates/dsig-sidecar`](dsig-v2/crates/dsig-sidecar), [`dsig-v2/lean/Dsig/Sidecar`](dsig-v2/lean/Dsig/Sidecar) | P-256 and secp256k1 run on Lean-emitted circuits. BLS12-381 has its Lean circuit and soundness theorem; its first measured run is in progress. |
| Private payments | [`dreggference/crates/dreggference-p3`](dreggference/crates/dreggference-p3), [`dreggference/`](dreggference/) | Deployed on Solana Devnet and Sepolia. The on-chain payment proofs are Plonky3-based; the EVM verifier is authored in Lean with theorems about its deployed bytes. |
| EVM programs as proofs | [`dreggference/lean/Dreggference/Evm`](dreggference/lean/Dreggference/Evm) | Lifts deployed bytecode along executions against the Jaune semantics. One mainnet block replays; most of its gas lifts; circuits for arithmetic and calls are landing. |
| Solana programs and consensus as proofs | [`solana-lift/`](solana-lift/), [`panzk/lean/PanZk/Solana`](panzk/lean/PanZk/Solana), [`dreggference/lean/Dreggference/Finality`](dreggference/lean/Dreggference/Finality) | A bank transition proves in under a second. Token transfers are tied by theorem to a formal runtime model, one of them a real mainnet transaction. General transaction execution is being designed and measured. |
| Ethereum light client | [`dreggference/lean/Dreggference/Finality`](dreggference/lean/Dreggference/Finality) | Lean statement and circuits; six recorded mainnet periods satisfy them. BLS is the open hypothesis. |
| Authorization (Authmesh) | [`identity/crates/dregg-authmesh`](identity/crates/dregg-authmesh), [`panzk/lean/PanZk/Authmesh`](panzk/lean/PanZk/Authmesh) | One verifier; every decision compiled from Lean. |
| Witnessed calls and tool calls | [`panzk/lean/PanZk/WitnessedCall`](panzk/lean/PanZk/WitnessedCall), [`panzk/lean/PanZk/ToolCall`](panzk/lean/PanZk/ToolCall), [`keygate/`](keygate/) | A notary-witnessed HTTPS call proves. An agent's episode of calls under a grant runs end to end; folding it into one sealed transcript is in progress. |
| Agent runtime (Bushel, Lair) | [`panzk/lean/PanZk/Bushel`](panzk/lean/PanZk/Bushel), [`panzk/crates/panzk-zkvm`](panzk/crates/panzk-zkvm) | The live path is Rust. Cells and classes are moving into Lean: escrow, capability and voice classes exist with their theorems. |
| Verifiable inference | [`dsig-v2/lean/Dsig/Infer`](dsig-v2/lean/Dsig/Infer), [`dsig-v2/crates/dsig-hypergraph`](dsig-v2/crates/dsig-hypergraph) | A small model's token block folds into one receipt. The reference arithmetic for a real model is being chosen from measurements. |
| Confidential inference, custody, transport | [`hfhss/`](hfhss/), [`qsag/`](qsag/), [`onion/`](onion/), [`tee-verify/`](tee-verify/), [`dragons-breath/`](dragons-breath/), [`aikwua/`](aikwua/), [`dark-pouw/`](dark-pouw/) | Research lines, some archived. See each directory and [`docs/ARCHIVED_CRATES.md`](docs/ARCHIVED_CRATES.md). |

## Measured

Taken on 17 December 2026 on shared, loaded machines. Sizes are exact; times are indicative. Each figure's source says how it was taken.

| What | Figure | Source |
| :--- | :--- | :--- |
| One recursion step | about 0.5 s at 16 threads; receipts about 350 KB; tens of ms to verify | [`docs/notes/cycle-budget.md`](docs/notes/cycle-budget.md) |
| A Solana bank transition (test-chain capture, 11 account changes) | 0.43 s on one core, 31 ms to verify | `panzk-zkvm` test `solana_lattice_term` |
| Batched escrow turns in the semantic zkVM | 344 bytes per call at 720 calls in one hiding proof | [`panzk/docs/WORKLOADS.md`](panzk/docs/WORKLOADS.md) |
| Eight WETH9 transfers as one statement | 481 ms, 253 KB | `dreggference-sdk` test `evm_weth9_transfer` |
| A notary-witnessed call | 1.07 s, 616 KB, hiding | `panzk-zkvm` test `witnessed_call_records` |
| A P-256 signature (passkey) | about 22 ms, 70,890 bytes | `dsig-sidecar` |
| Payment verification on Ethereum | about 11.1M gas (transfer), 9.7M gas (withdrawal) | [`dreggference/crates/dreggference-p3/osaka.json`](dreggference/crates/dreggference-p3/osaka.json) |

## What is assumed

- **Recursion.** `CycleSound.Residual` has six fields; `base`, `step`, `join` and `shared` are theorems, `resolve` and `resolve2` are assumed.
- **The opening.** Its soundness statement takes a proximity hypothesis by name. Fiat–Shamir is not yet a stated hypothesis: the statements count over uniform coins.
- **The native verifier** is hand-written Rust described by Lean models, except where the table above says otherwise.
- **Hiding of the on-chain payment proofs** is checked before each release and measured, not proved.
- **Other chains.** Statements about Solana and Ethereum name what they assume of those chains (honest-stake bounds, unforgeable votes, hash hardness as an explicit alternative in each theorem).
- **Much of the newest work is typechecked and not yet run.** Commit subjects say what each change makes true; they do not say it has been tested.

## Layout

| Directory | Holds |
| :--- | :--- |
| [`dsig-v2/`](dsig-v2/) | The proof system: fields, prover, recursion, native-field prover, and their Lean (`lean/`, plus `lean-real/` with Mathlib) |
| [`panzk/`](panzk/) | Semantic zkVM, passkeys, witnessed calls, the runtime, and the Lean for them and for Solana circuits |
| [`dreggference/`](dreggference/) | Payments, Solana programs, the network node, SDK and web app; Lean for the EVM verifier, the EVM lifter and finality |
| [`solana-lift/`](solana-lift/) | Lean tying lifted Solana programs to a formal runtime model |
| [`consensus/`](consensus/) | The ordered ledger with Lean-compiled admission, and capture tools for chain data |
| [`identity/`](identity/), [`keygate/`](keygate/), [`onion/`](onion/), [`tee-verify/`](tee-verify/) | Authorization and keys, the secrets broker, transport, attestation |
| [`qsag/`](qsag/), [`hfhss/`](hfhss/), [`dark-pouw/`](dark-pouw/), [`dragons-breath/`](dragons-breath/), [`aikwua/`](aikwua/) | Threshold hash signatures and custody; confidential inference; GPU worker; tensor computing; meter telemetry |
| [`veil/`](veil/), [`activities/`](activities/) | Protocol models and Lean-generated program logic |
| [`docs/`](docs/) | The Manual, notes, design foundations, the map, papers |
| [`scripts/`](scripts/) | Emit, check and release tooling |

Sibling repositories this one builds against: [`emberian/trjitt`](https://github.com/emberian/trjitt) (Solana bytecode semantics, lifter and compiler in Lean), [`emberian/jaune`](https://github.com/emberian/jaune) (EVM semantics in Lean), [`emberian/pqtlsn`](https://github.com/emberian/pqtlsn) (the notary).

## Building

Toolchains: Rust 1.99.1 ([`rust-toolchain.toml`](rust-toolchain.toml)) and Lean `v4.37.0-rc2` through `elan`. Some crates compile Lean to C in their build scripts, so both are needed.

Compiled shaders are not in Git either: the build scripts of `dsig-vulkan` and `dark-pouw` compile their GLSL with pinned compiler releases, glslang 14.3.0 and 16.6.0 (each crate's `shaders/GLSLANG_VERSION`) and, for `dark-pouw`, the glslc of shaderc v2026.4 (`shaders/GLSLC_VERSION`). They look in the environment variables `GLSLANG` and `GLSLC` (lists in `PATH` syntax), then on `PATH`, and stop with the release they need when it is not there: another release writes different SPIR-V.

Generated artifacts (circuits, books, descriptors, wasm) are not in Git. Emit them once after cloning, then check:

```bash
scripts/emit-all
cargo check --locked --workspace
```

The workspace has 77 member crates. Programs for Solana and a few formal-extraction crates sit in `[workspace].exclude` and are checked by manifest path:

```bash
cargo check --manifest-path dreggference/crates/dreggference-program/Cargo.toml
cargo check --manifest-path qsag/crates/qsag-solana-sbf/Cargo.toml
```

Run tests narrowly, by crate and filter. Several suites are measurements that take minutes and gigabytes.

There are 18 Lake projects (`dsig-v2/lean`, `panzk/lean`, `dreggference/lean`, `solana-lift/lean` and others). Check a file with a memory limit; a few modules still exceed the budget of 2 GB and one minute:

```bash
cd panzk/lean && lake env lean -M 8000 PanZk/Zkvm/CycleSound.lean
```

History was rewritten on 2026-12-17 to remove generated artifacts. [`AGENTS.md`](AGENTS.md) says how to translate an older commit hash.

## Standalone releases

Each subproject keeps its standalone manifest as `<subproject>/Cargo.standalone.toml`. [`scripts/release_over_wall.py`](scripts/release_over_wall.py) lists the release order, checks cross-project dependencies, and exports one subproject as its own tree:

```bash
python3 scripts/release_over_wall.py --list
python3 scripts/release_over_wall.py --export dreggference --out-dir /tmp/dreggference-release
```

## License

Licensed under `AGPL-3.0-or-later` (see [`LICENSE`](LICENSE)).
