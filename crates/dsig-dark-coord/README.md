# `dsig-dark-coord`: dark batch clearing and dispatch among three custodians

`dsig-dark-coord` runs market mechanisms whose inputs no single party sees, and proves the
outcome publicly. It is built on `dsig-field` (`p61 = 2^61 - 2^54 + 1`, `Ext5`), `dsig-whir`
and the Lean-emitted circuits loaded by `tape_loader`.

## What is built

1. **Collaborative 3-custodian Spartan + Libra + WHIR prover (`src/proof.rs`).** The custodians
   hold additive shares of the R1CS witness over `Fp`, commit jointly to one combined-leaf
   Reed-Solomon codeword with correlated zero-sum masks, and run Libra-masked outer and inner
   Spartan sumchecks, then WHIR folding and Octopus-deduplicated Merkle openings. No custodian
   reconstructs the joint witness. Roles run as separate processes over Unix domain sockets
   (`dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles`).
2. **Commitments (`src/poseidon2.rs`).** Inputs and settlement notes are sealed with width-16
   Poseidon2 over `Fp` into a 50-byte digest: six canonical `Fp` limbs plus a 16-bit
   TurboSHAKE256 tag. The round constants and permutation are checked against the Lean
   permutation through the Lean-emitted KAT.
3. **Dark frequent batch auction (`src/dark_fba.rs`).** Each trader secret-shares a bounded order
   histogram across the custodians next to a sealed input commitment. Local aggregation sends no
   bytes between custodians; the MPC crossing opens only the clearing tuple `(tick*, volume*)` and
   gives each owner private pro-rata fill shares. Without the joint proof, an owner checking only its own receipt
   cannot rule out feasible-looking clearings that violate global crossing optimality. The test
   `residual_trust_forged_clearing_rejected_across_1125_candidates` enumerates alternative
   `(tick, volume, fill)` outcomes on a crossed three-order book and completes the clearing R1CS
   tape for each: exactly one (the canonical clearing) completes, and more than 50 feasible-looking
   ones are rejected. It checks the relation the proof attests, not the collaborative prover; its
   name and comment say 1,125 candidates, but its loops visit fewer, and the count is not pinned. The clearing R1CS tape is generated and proved sound in Lean
   (`compileClearingR1cs_sound`) and loaded pinned (`load_pinned_clearing_tape`).
4. **Dark dispatch with unit commitment (`src/dark_dispatch.rs`).** Each provider solves a
   three-period, two-bus unit-commitment problem with minimum output and up/down times, computes
   its backward Bellman table privately, and certifies a lower bound on its cost that holds even
   when its submitted plan has a positive duality gap. The aggregate balance proof opens only the
   aggregate primal-dual gap. Both relations are Lean-emitted circuits
   (`dark-dispatch/local/v1`, `dark-dispatch/balance/v1`) loaded by pin.

The mechanism reveals `(tick*, volume*)` and each owner's own fill by design.

## Targets

- **Malicious-secure custody.** Confidentiality and correctness of the MPC hold today against one
  passively corrupt custodian (1-of-3 semi-honest replicated shares). The target is security
  against one actively corrupt custodian: MAC'd multiplication triples checked by sacrifice, and
  a DKG for the custodian keys, with a tooth in which a custodian that deviates in a
  multiplication is caught.
- **Every relation emitted from Lean.** The batch-auction relation, the Poseidon2 seal rows and the
  gadgets are still written in Rust (`proof.rs` `Tape`, `gadgets.rs`, `BatchRelation::synthesize`;
  items M1-M4 of [`notes/law1-inventory.md`](../../notes/law1-inventory.md)).
- **Dispatch at real sizes.** The dispatch circuits are fixed at three periods and two buses.
- **Settlement privacy.** Which accounts settle, fee payment and submission timing are not hidden
  by fixed-size note commitments; that needs a shielded settlement pool and relayer.

## Measured benchmarks (`i9-12900`, 22 worker threads, `--release`, 128-bit QROM at `t = 2^64`)

Measured at `778259c` (2026-11-28). The prover has changed since (`325884f`, `0f02e0d`,
`5bfbd2c` refactor `proof.rs`), so these numbers are not current; a re-measurement at the current
commit is queued.

Command: `cargo run --release -p dsig-dark-coord --example bench_dark_coord` (`K = 64` price ticks):

| Traders (`N`) | Price Ticks (`K`) | Local Reduce Wire Bytes | MPC Crossing (`ms`) | Collaborative Prove + Verify (`s`) | Proof Payload (`B` / `KiB`) |
|---:|---:|---:|---:|---:|---:|
| `64` | `64` | `0` | `61.2` | `3.716` | `241,391 B` (`235.7 KiB`) |
| `256` | `64` | `0` | `126.5` | `7.825` | `298,909 B` (`291.9 KiB`) |
| `1,024` | `64` | `0` | `571.3` | `15.855` | `356,615 B` (`348.3 KiB`) |

## License

Dual-licensed under `MIT OR Apache-2.0`.
