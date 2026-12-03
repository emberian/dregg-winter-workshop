# `dsig-dark-coord`: dark batch clearing and dispatch among three custodians

`dsig-dark-coord` runs market mechanisms whose inputs no single party sees, and proves the
outcome publicly. It is built on `dsig-field` (`p61 = 2^61 - 2^54 + 1`, `Ext5`), `dsig-whir`
and the Lean-emitted circuits loaded by `tape_loader`.

`evaluate_role` is the distributed clearing path. The separate `clear_ext5_fba` entry point keeps all three views in one process, checks Ext5 MAC and sacrifice residuals, and emits a Solana-compatible Farkas certificate. The simulator reports the phase of an integrity failure.

## What is built

1. **Actively-secure collaborative 3-custodian Spartan + Libra + WHIR prover (`src/proof.rs`, `src/committee.rs`).** The custodians
   hold replicated additive shares of the R1CS witness over `Fp`, run witness completion and preflight
   inside `Checked` (sacrificed-triple verification before any opening), derive replicated round-0
   mask polynomials from pairwise shared tape seeds, verify every linear and WHIR opening via
   replicated view-chain comparison (`open_replicated_words` / `open_replicated_ext5`), and verify
   all `sc1` quadratic `Ext5` inner products before opening via a 304-bit random linear mask check
   (`verified_dot_ext5_batch`, formalized in `Dsig.DarkCoord.CollabProverPrivacy`). No single
   custodian reconstructs the joint witness or extracts peers' private inputs before abort. Roles
   run as separate processes over Unix domain sockets
   (`dark_fba::isolated_roles::public_proof_from_three_independent_socket_roles`,
   `dark_fba::isolated_roles::active_tamper_in_collaborative_prover_aborts_before_producing_proof`).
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

   **Admission by sketch.** A slot's cell vector `x` must be `qty e_index` for its sealed word.
   The custodians check the total `Σ x = qty` and the first moment `Σ k x_k = qty index`
   (converted once each to the boolean domain), and three one-hot sketches
   `s_j^2 - z t_j = -Σ_{a<b} x_a x_b (r_ja - r_jb)^2` under challenge rows drawn after the
   admission log closes. Each sketch vanishes on a vector with two or more nonzero cells with
   probability at most `2/p`, plus `1/p` for its mask. This costs O(1) MPC multiplications per
   order, independent of the price grid: 90,335 nonlinear gates for the 64-order bench book
   (pinned by `admission_gate_count_of_the_bench_book`), about 1,417 per order and mostly
   the Poseidon2 seal check, against 552,902 (8,639 per order) for the per-cell check it
   replaced (measured at `8d66f89~1`). The falsifiers: an order split into two half-orders keeps
   both moments and is refused only by the sketch (with the sketch dropped, the book clears
   volume 2 instead of 3); a one-hot vector at the wrong tick is refused only by the first
   moment; at a sell at tick 0 only the total binds the quantity.
4. **Security against one actively deviating custodian (`src/active.rs`).** `evaluate_role`
   (and `evaluate_active` in process) runs the evaluation through `Checked`. It records every
   word `AND` and `Fp` product and verifies them before every opening, and at least every
   `2^16` products, with sacrificed triples. The triples come from the same semi-honest
   multiplication; coins opened after they are fixed permute them; `B` are opened and checked
   in the clear (cut and choose); the rest form `max(m, 4096)` buckets whose heads are checked
   against every member; the `q`-th product is checked with the head of bucket `q`. Every
   opening, in `Checked` and in the plain engines, completes the missing component from one
   holder and compares it against the other holder's hash chain. A deviation escapes only if
   the erroneous triples miss the opened ones and form whole buckets, with probability
   `C(M, k) / C(MB + B, kB)` maximised over `k`; `bucket_size` picks `B` for at most `2^-160` per chunk. A shared budget of `2^32` chunks
   bounds the failure probability per checked evaluation by `2^-128`, and an exhaustive enumeration checks the formula. The falsifiers (simulated
   deviations): a flipped bit in one `AND` message from each custodian, an error in one triple,
   an offset `Fp` product, a lie in a forwarded component, and one error added to every
   multiplication, which only the opened triples refuse. Each is refused, and accepted with the
   matching check dropped. A lie in the masks opening stops the run before the dependent
   opening (which would carry `δ b_0`); with that comparison dropped the run is still refused,
   but only after the dependent opening has happened. On the auction, a one-bit deviation in a crossing gate makes the semi-honest
   evaluation open a wrong clearing, and the active one refuses it.
5. **Dark dispatch with unit commitment (`src/dark_dispatch.rs`).** Each provider solves a
   three-period, two-bus unit-commitment problem with minimum output and up/down times, computes
   its backward Bellman table privately, and certifies a lower bound on its cost that holds even
   when its submitted plan has a positive duality gap. The aggregate balance proof opens only the
   aggregate primal-dual gap. Both relations are Lean-emitted circuits
   (`dark-dispatch/local/v1`, `dark-dispatch/balance/v1`) loaded by pin.
6. **Dark Coarse Correlated Equilibrium (`CCE`) mediator (`src/cce.rs`).** For any $N$-player
   finite game (`FiniteGame` or `Polymatrix`), `CceCert` locks a joint distribution $\sigma$ over a
   support with exact integer simplex and zero coarse-regret checks, an exact rational primal-dual
   `LpCertificate`, and an integer Farkas lock verified by `dsig_certs::lrat_farkas::check_farkas_unsat`
   (formalized in `Dsig.DarkCoord.CceSound`). `CceMediator::sample_dark_role` draws a single joint
   action $a \sim \sigma$ inside 3-custodian `Checked` replicated MPC (oblivious prefix-sum CDF
   selection + per-player one-time-pad delivery `a_i ^ pad_i`) so every player learns only their own
   recommendation, no single custodian learns any player's action, and any single-custodian gate or
   opening tamper aborts before ciphertexts are revealed.

The mechanism reveals `(tick*, volume*)` and each owner's own fill by design.

### Who learns what (batch auction, one corrupt custodian)

- **Submission.** Each custodian receives its two components of the order's cells and words.
  They are uniform given the third, so a custodian learns nothing about the order.
- **Admission.** Opened: the sketch challenge coins (public randomness), the masked
  boolean-to-field conversions of the seal check (uniform), six masked seal differences per
  order (zero for a correct seal, uniform otherwise), the bit "every moment matches", and `ρ (s_j^2 - z t_j)` per slot (zero for a well-formed slot, and for a
  malformed one a uniform value that depends only on the malformed slot).
- **Verification (`Checked`).** Opened: permutation coins, the opened triples (discarded
  random values), and `ρ, σ` (a product input or a triple value masked by a triple value used
  once). The checks are zero unless a custodian deviated, and then they are that custodian's
  own error.
- **Crossing and settlement.** Opened: `(tick*, volume*)` and one one-time-padded note per slot
  (padded by the owner's key, so the custodians learn nothing per order).
- **Collaborative proving (`proof.rs`).** Witness completion and preflight run under `Checked`;
  every `sc1` quadratic `Ext5` dot product runs through `verified_dot_ext5_batch` (one-time random
  mask `u`, view-checked `d = chi * a + u`, zero-residual check `chi * z + w - <d, b> == 0` over
  `|Ext5| > 2^304`) before the sumcheck evaluations are opened; and all linear, commitment, and WHIR
  openings use replicated shares checked by `compare_views`. A single deviating custodian causes an
  abort (`Error::Deviation`) without learning honest peers' shares beyond the public proof transcript.
- **Not covered.** Pairwise tape seeds are exchanged in `Role::new` over caller-authenticated
  channels (no distributed key generation / PKI setup is included). The order count, the epoch, and
  message timing are public.

## Targets

- **Setup & channel authentication.** Both evaluation (`active.rs`) and collaborative proving
  (`proof.rs`, `committee.rs`) are secure with abort against one actively deviating custodian once
  authenticated pairwise channels and tape seeds are established. No custodian key exists for a DKG
  to generate: the pairwise tape seeds are exchanged in `Role::new`, and the traders' channels to
  the custodians are the caller's.
- **Larger grids and compact submissions.** Admission is now independent of `K`, but a packet
  still carries `2K` field elements per custodian, and the pinned templates fix `K = 64`. A
  DPF-key submission (two evaluators expanding keys, resharing aggregates and per-order
  sketches to the third) would carry `O(log K)` bytes. Not built.
- **Optimization by certificate.** Running a fixed-step solver (Sinkhorn or Chambolle-Pock) in
  MPC for dispatch and accepting only a vertex with a checked duality certificate. Not built.
- **Every relation emitted from Lean.** The batch-auction relation, the Poseidon2 seal rows and the
  gadgets are still written in Rust (`proof.rs` `Tape`, `gadgets.rs`, `BatchRelation::synthesize`;
  items M1-M4 of [`notes/law1-inventory.md`](../../notes/law1-inventory.md)).
- **Dispatch at real sizes.** The dispatch circuits are fixed at three periods and two buses.
- **Settlement privacy.** Which accounts settle, fee payment and submission timing are not hidden
  by fixed-size note commitments; that needs a shielded settlement pool and relayer.

## Post-Committee Shielded Dark FBA (`src/shielded_fba.rs`)

`shielded_fba` implements Pedersen-folded `O(K = 64)` `co-LegoGroth16` over dishonest-majority
`N_c`-of-`N_c` SPDZ (`Everyday80` default: `N_c = 7`, `1`-of-`7` privacy, `80`-bit statistical
`edaBit` masking; `Standard128` reference: `N_c = 11`, `1`-of-`11` privacy, `128`-bit `edaBit`
masking; full BLS12-381 `Fr` active SPDZ MAC `< 2^-254`; Ferreira simultaneous-opening
identifiable abort):

- **Phase 1 (`0` MPC admission gates):** Traders submit `48 B` BLS12-381 `G1` Pedersen order
  commitments `C_i = q_i * G_{side,t} + r_i * H` with `GK-Admit` (`1`-of-`128` + `16`-bit strictly
  positive range proof, preventing negative mod-`r` cancellation) and pairwise-verified additive
  share commitments. Public aggregation sums `C_book = sum C_i` (`48 B`, independent of `N`).
- **Phase 2 (`O(K = 64)` `co-LegoGroth16`):** Custodians locally sum their shares (`0 B` comm) and
  prove the exact `4,676`-constraint (`2^13 = 8,192` QAP domain) Farkas crossing relation over
  BLS12-381 `Fr`, independent of `N`.
- **Phase 3 (1-tx Solana settlement, `0 B` resting-order leakage):** Emits `1,832 B` `FBVK` and
  `207 B` `dreggference-darkfba` opcode 7 instructions (`192 B` compressed `(A, B, C)` proof)
  verified by Agave 4.3.2 `sol_curve_*` syscalls (`98,786–104,559 CU`, `443–543 B` signed tx) for
  `N = 64, 256, 1,024`. Unfilled resting orders never open on Solana and roll into `epoch + 1`.
- **Formal verification (`lean/Dsig/DarkCoord/ShieldedFbaSound.lean`):** 13/13 `#audit_iacr_theorem`
  pass (`0 sorry`) covering deployed `Everyday80` and `Standard128` parameters, Pedersen no-wrap
  aggregation, `K = 64` Farkas crossing optimality with explicit witness extractor, `1`-of-`N_c`
  share privacy bijection, perfect Pedersen hiding, resting-order clearing invariance, SPDZ MAC
  uniqueness, and Ferreira identifiable abort.

Command: `cargo run --release -p dsig-dark-coord --example emit_shielded_fba`

| Tier (`N_c`) | Orders (`N`) | R1CS / Domain | Online Comm / Party | `GK-Admit` Batch Verify | SPDZ + `co-LegoGroth16` (All `N_c` Seq.) | Solana `op7` CU (Unbonded / Bonded) | Unfilled Hidden (`0 B` On-Chain) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Everyday80` (`7`) | `64` | `4,676` / `8,192` | `5.75 MiB` | `8 ms` | `1,498 ms` (`~214 ms`/party) | `98,786` / `99,452` | `31 / 64` |
| `Everyday80` (`7`) | `256` | `4,676` / `8,192` | `5.75 MiB` | `18 ms` | `1,320 ms` (`~189 ms`/party) | `103,605` / `104,559` | `121 / 256` |
| `Everyday80` (`7`) | `1,024` | `4,676` / `8,192` | `5.75 MiB` | `52 ms` | `1,395 ms` (`~199 ms`/party) | `103,605` / `104,523` | `523 / 1,024` |
| `Standard128` (`11`) | `256` | `4,676` / `8,192` | `9.74 MiB` | `19 ms` | `3,163 ms` (`~288 ms`/party) | `103,605` / `104,379` | `120 / 256` |

## Legacy Spartan+WHIR benchmarks (`i9-12900`, 22 worker threads, `--release`, 128-bit QROM at `t = 2^64`)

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
