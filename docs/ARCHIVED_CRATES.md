# Archived research crates

The umbrella workspace exists to build the shipped binaries, their SDKs and what those reach. A
crate that no other member depends on, in any dependency kind, contributes compile time,
`cargo metadata` surface and lockfile entries to every `--workspace` command without informing a
shipped path. Such an island is **archived**: it moves from `[workspace] members` to
`[workspace] exclude` in the root `Cargo.toml`, next to the standalone SBF programs and the
validation harnesses. Its sources stay where they are; only its membership changes.

## How membership was decided

Every `Cargo.toml` in the tree, members and excluded crates alike, is parsed and a
reverse-dependency index is built from it, covering normal, build and dev dependencies and the
`[target.'cfg(...)']` tables. A crate is archived only when that index has no entry for it **and**
a repository-wide text search finds no script, workflow or build file that builds it from the
workspace root.

## Archived

| Crate | What it is | Why archived | What covers the same ground |
| :--- | :--- | :--- | :--- |
| `hfhss/crates/witness-enc` | Witness encryption to Boolean quadratic systems on BN254 (Praxis), with SHA-256, XOR-AND, Merkle-escrow and Datalog relation front ends | No member depends on it. It is the only pairing-based curve stack in a tree whose proof systems are built on `Fp61`, binary fields and lattices, and it carries its own SHA-256 | Nothing in the workspace consumes witness encryption, so nothing supersedes it. Its one workshop dependency, `panzk-xorand`, is live through `panzk-passkey` |
| `aikwua/crates/aikwua-telemetry` | Hiding zero-knowledge cumulative state-chain proofs of anti-kleptographic post-quantum meter telemetry over `dsig-v2` | No member depends on it. It is a self-contained demonstration with its own Lean root (`aikwua/lean`) | Nothing supersedes it: the `aikwua` subrepository is its own product and keeps the crate as a member of its standalone manifest |

Effect on the umbrella: `witness-enc` and `aikwua-telemetry` are out of the root member list; `dsig-catena`, `dsig-hypergraph` and `dsig-sheetpan` stay in it.

## Building an archived crate

Each archived manifest is self-contained: nothing in it is inherited from the root workspace, and
the crate names its workshop dependencies by relative path. Each carries its own `Cargo.lock`,
holding exactly the versions the umbrella pinned when it was archived, so build with `--locked`:

```bash
cargo test --locked --release --manifest-path hfhss/crates/witness-enc/Cargo.toml
cargo test --locked --release --manifest-path aikwua/crates/aikwua-telemetry/Cargo.toml
```

`witness-enc` is pairing-heavy; `--release` keeps its tests in the order of time the umbrella's optimized test profile gave them.

To bring one back, move its path from `exclude` to `members` and restore the fields it inherited
(`version.workspace`, `lints.workspace`, `{ workspace = true }` dependencies); the subrepository's
`Cargo.standalone.toml` lists what those were.

## Checked and kept

- `hfhss/crates/dark-fhe-active`, the three-process harness of the actively secure threshold Matrix-LWE
  in `dark_pouw::coheld5`, was archived on 8 December and is a member again: it has no lockfile of its
  own, and `cargo test -p dark-fhe-active` at the root is its command. No other member depends on it.
- `dsig-v2/crates/dsig-calltree` is not an island: `dsig-satkat` (the `satkat-write` tooling
  binary) depends on it as a normal dependency. It stays a member.
- `aikwua/probe/we/pir-scan` (package `pir-scan`) was already excluded before this pass.
- `aikwua-probe`, `aikwua-we` and `aikwua-pir-scan` are not crates of this tree; `aikwua` contains
  the single crate `aikwua-telemetry` plus the excluded `probe/` probe.

## Standalone subrepositories are unaffected

`<subrepo>/Cargo.standalone.toml` decides what each subrepository builds on its own, and those
files are unchanged: `hfhss` and `aikwua` still list their archived crates as members.
The archive applies to the umbrella only. `scripts/release_over_wall.py` resolves the archived
manifests' relative paths into sibling subrepositories exactly as it resolves
`{ workspace = true }` entries, so a standalone export still pins them.
