# dsig-v2

Proof systems, and the circuits that they prove. Circuits, constraint systems and verifiers are written in Lean 4 with their soundness; the Rust here proves, and follows the Lean where it checks. The prover that the rest of the workshop uses is over `GF(2^64)` with challenges in `GF(2^320)`, and opens its commitments with hashes.

## What is where

| Crates | |
|---|---|
| `dsig-field`, `dsig-binfield` | The fields, TurboSHAKE256, Merkle trees, transcripts, dCBOR; the binary fields, packed bit tables and their opening (`BinPcs`) |
| `dsig-slab` | One committed bit table shared by any number of provers: layout, claims, wiring, one batched opening, circuits of words |
| `dsig-keccak-gkr`, `dsig-twist`, `dsig-ring-switch` | Keccak, read/write memory, and openings between two characteristics |
| `dsig-sheetpan` | Proofs that verify proofs, along a chain |
| `dsig-whir`, `dsig-lastproof`, `dsig-piop` | Proofs over prime fields: WHIR, the last proof before Solana, the interpreter of descriptors |
| `dsig-sidecar`, `dsig-curves` | Curve relations in the curve's own field, linked to the binary prover, and inside it |
| `dsig-lattice-pcs`, `dsig-compress` | Lattice commitments, and an outer proof of an opening |
| `dsig-mldsa`, `dsig-realcrypto`, `dsig-agg` | ML-DSA, ML-KEM, SHA-256, AES, P-256 with circuit traces; batches of signatures |
| `dsig-catena`, `dsig-hypergraph` | Catena kernels as circuits; open hypergraphs, e-graphs and tensors |
| `dsig-certs`, `dsig-calltree`, `dsig-satkat`, `dsig-projection` | Certificates with checkers, receipts of call trees, Lean against Rust on every descriptor, products of matrices |
| `dsig-dark-coord` | Private coordination among custodians |
| `dsig-vulkan` | The kernels on a graphics card |
| `solana-squared-sbf`, `solana-crossing`, `solana-squared-caller-sbf`, `crossing-counter-sbf` | [Solana²](../docs/guide/README.md)'s program on Solana, what a program links to let its accounts cross, and two programs that use them |
| `dsig-solana-wire`, `dsig-solana-accounts`, `dsig-solana-sbf` | What the programs on Solana share, and a verifier of word circuits there |
| `lean-c-link` | Links compiled Lean into a crate, for the host, wasm32 or Solana |

| Lean | |
|---|---|
| [`lean/Dsig`](lean/Dsig) | Everything but what needs Mathlib. The table at the top of [`AGENTS.md`](../AGENTS.md) goes through its directories |
| [`lean-real`](lean-real), [`lean-proximity`](lean-proximity) | Over Mathlib: curve groups, and the bounds on proximity that the opening's soundness rests on |

## Read on

* [How the workshop's layers fit together](../README.md), and what each rests on.
* [`GROUNDING.md`](GROUNDING.md): what may be said of a proof here. [`notes/theorem-chain.md`](notes/theorem-chain.md): from the end theorems down.
* [What compiled Lean takes from Rust on trust](../docs/notes/compiled-lean-trust.md), generated and checked.
* [Where a proof's bytes go](../docs/notes/proof-size.md), with measurements.

[`AGENTS.md`](../AGENTS.md) says how to emit the generated files, without which nothing here builds, and how to check a change.

## License

[AGPL-3.0-or-later](../LICENSE).
