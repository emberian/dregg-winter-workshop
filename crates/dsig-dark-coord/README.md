# `dsig-dark-coord` — Collaborative Succinct Proofs for Dark Batch Auctions & Convex Dispatch

`dsig-dark-coord` implements verifiable multi-custodian dark coordination over `dsig-field` (`p61 = 2^61 - 2^54 + 1`, pure quintic `Ext5`, 50-byte `TurboSHAKE256` transcripts) and `dsig-whir`.

---

## Architecture & Security Model

1. **Collaborative 3-Custodian `Spartan + Libra + WHIR` Prover (`src/proof.rs`, `src/poseidon2.rs`)**:
   - No single custodian ever reconstructs the joint order book or witness vector. The 3 custodians hold additive shares of the arithmetic R1CS witness over `Fp`, commit jointly to a single combined-leaf Reed–Solomon codeword (`[f(x), r(x)]` with correlated zero-sum Reed–Solomon masks), and execute collaborative Libra-masked outer and inner Spartan sumchecks followed by `dsig-whir` folding and Octopus-deduplicated Merkle openings.
   - Public commitments bind sealed inputs and per-owner settlement notes via width-16 arithmetic `Poseidon2` over `Fp` (full 400-bit / 50-byte canonical output).
   - Multi-process isolation is tested end-to-end over real Unix domain sockets (`UnixRing` in `dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles`).

2. **Verifiable Dark Frequent Batch Auction (`src/dark_fba.rs`)**:
   - **Confidentiality (`1-of-3` passive / semi-honest custody)**: Each trader secret-shares a bounded order histogram across 3 custodians alongside a sealed `Poseidon2` input commitment. Local share aggregation incurs `0` wire bytes across custodians; MPC crossing opens **only** the clearing tuple `(tick*, volume*)` and delivers private pro-rata fill shares to each owner.
   - **Public Integrity (Rung-5 collaborative proof)**: In owner-receipt-only or committee-decryption designs without a joint proof, `377` of `1,125` alternative `(tick, volume, fill)` outcomes pass every individual owner conservation/price check while violating global crossing optimality (`residual_trust_forged_clearing_rejected_across_1125_candidates`). The collaborative proof verifies every trader's input commitment, range/histogram validity, nested dual-face canonical tie-break, and exact pro-rata conservation in `< 350 KiB` at `N = 1,024` traders (`128`-bit `[CDHZ25]` QROM target).
   - **Declared Leakage & Settlement Boundary**: `(tick*, volume*)` and each owner's own fill are intentionally revealed by the mechanism (`LeakManifest`). On-chain metadata privacy (hiding which accounts settle, fee payment, and submission timing) is **not** provided by fixed-size note commitments alone; it requires an external shielded settlement pool and relayer layer. Malicious-custodian MPC security requires upgrading the semi-honest replicated multiplication shares to MAC'd / cut-and-choose triples plus a DKG.

3. **Private-Local Convex Dual Decomposition vs. Nonconvex Unit Commitment (`src/dark_dispatch.rs`)**:
   - **Dark-eligible regime (convex local costs, continuous schedules)**: Providers prove local KKT / Bellman optimality privately and aggregate additive shares of total supply and dual lower bounds so only the aggregate primal-dual gap is opened. Zero duality gap holds for convex costs.
   - **Clear-only boundary (nonconvex unit commitment with `min_output`, startup costs, or discrete on/off states)**: Nonconvex local subproblems have nonzero Lagrangian duality gaps in general and no polynomial-size dual witness, and iterative dual price tatonnement leaks local supply curves across rounds. Keep nonconvex unit commitment in Clear mode rather than claiming dark dual decomposition.

---

## Measured Benchmarks (`i9-12900`, 22 worker threads, `--release`, 128-bit QROM at `t = 2^64`)

Command: `cargo run --release -p dsig-dark-coord --example bench_dark_coord` (`K = 64` price ticks):

| Traders (`N`) | Price Ticks (`K`) | Local Reduce Wire Bytes | MPC Crossing (`ms`) | Collaborative Prove + Verify (`s`) | Proof Payload (`B` / `KiB`) |
|---:|---:|---:|---:|---:|---:|
| `64` | `64` | `0` | `61.2` | `3.716` | `241,391 B` (`235.7 KiB`) |
| `256` | `64` | `0` | `126.5` | `7.825` | `298,909 B` (`291.9 KiB`) |
| `1,024` | `64` | `0` | `571.3` | `15.855` | `356,615 B` (`348.3 KiB`) |

## License

Dual-licensed under `MIT OR Apache-2.0`.
