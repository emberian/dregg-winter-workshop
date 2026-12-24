# `dsig-dark-coord`: dark batch clearing among three custodians, and dispatch among `t` of `N`

`dsig-dark-coord` runs market mechanisms whose inputs no single party sees, and proves the
outcome publicly. It is built on `dsig-field` (`p61 = 2^61 - 2^54 + 1`, `Ext5`), `dsig-whir`
and the Lean-emitted circuits loaded by `tape_loader`.

`evaluate_role` is the distributed clearing path. A book cleared in the open (`DarkFbaClearingCert::clear`) carries a Farkas certificate instead, which discloses every order.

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
2. **Commitments (`src/seal.rs`).** Inputs and settlement notes are sealed with domain-separated
   RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, `DOMAIN_LEAF = 0x1A`) into a 50-byte digest
   (unpacked as 12 `u32` + 1 `u16` canonical limbs). The seal is checked inside replicated boolean
   MPC at admission and expanded into 12-round `Keccak-p[1600, 12]` R1CS rows (`expand_seals`).
   Those rows are written in Rust. Lean proves what a seal says (`Dsig.DarkCoord.R1csBuilder.sealFromR_sound`), not that these rows say it: its
   `expandKeccakSealR` is the same program without a theorem, and nothing compares the two.
3. **Dark frequent batch auction (`src/dark_fba.rs`).** Each trader secret-shares a bounded order
   histogram across the custodians next to a sealed input commitment. Local aggregation sends no
   bytes between custodians; the MPC crossing opens only the clearing tuple `(tick*, volume*)` and
   gives each owner private pro-rata fill shares. Without the joint proof, an owner checking only its own receipt
   cannot rule out feasible-looking clearings that violate global crossing optimality. The test
   `every_forged_clearing_of_a_crossed_book_is_rejected` enumerates alternative
   `(tick, volume, fill)` outcomes on a crossed three-order book and completes the clearing R1CS
   tape for each: exactly one (the canonical clearing) completes, and more than 50 feasible-looking
   ones are rejected. It checks the relation the proof attests, not the collaborative prover. The clearing R1CS tape is generated and proved sound in Lean
   (`compileClearingR1cs_sound`) and loaded pinned (`load_pinned_clearing_tape`).

   **Admission by sketch.** A slot's cell vector `x` must be `qty e_index` for its sealed word.
   The custodians check the total `Σ x = qty` and the first moment `Σ k x_k = qty index`
   (converted once each to the boolean domain), and three one-hot sketches
   `s_j^2 - z t_j = -Σ_{a<b} x_a x_b (r_ja - r_jb)^2` under challenge rows drawn after the
   admission log closes. Each sketch vanishes on a vector with two or more nonzero cells with
   probability at most `2/p`, plus `1/p` for its mask. This costs O(1) MPC gates per
   order, independent of the price grid (pinned by `admission_gate_count_of_the_bench_book`),
   with `TurboSHAKE256` (`Keccak-p[1600, 12]`) boolean seal verification replacing algebraic sponges. The falsifiers: an order split into two half-orders keeps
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
5. **Dark dispatch with unit commitment (`src/dark_dispatch.rs`).** `T` periods and `B` buses, `t` of `N`
   custodians, and no interaction among them. A provider's plant is a table of the steps it can make and what
   its levels cost. One proof shows that its plan is legal, bounds what any of its plans could cost at the
   prices, makes a shielded note of just what the plan is paid, and seals its values in one piece for each set of
   `t - 1` custodians, held by the others. For each piece one custodian that holds it proves its sum. The
   sums add up to the demand and to the primal-dual gap, which are public. Any `t` custodians are enough whatever the
   others send, and fewer see nothing. The circuits are Lean's (`PanZk.Zkvm.DispatchCircuit`), one for each
   shape and number of pieces in `PLANS`.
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
- **What of this is a theorem.** That one opening is hidden: `replicated_dot_check_view_hiding` says it of the
  masked vector `d` of a dot-product check, and `zero_sum_mask_view_hiding` of one opening under the
  pairwise masks (`Dsig.DarkCoord.CollabProverPrivacy`). The list above is an argument over all rounds.
  No Lean statement defines what a custodian sees in a whole run of `evaluate_role` or of the prover, or
  gives a simulator for it.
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
- **Every relation emitted from Lean.** All batch-auction and clearing R1CS templates
  are emitted from Lean (`Dsig.DarkCoord.*`) and loaded by pin (`tape_loader.rs`), with compact
  `TurboSHAKE256` seals expanded deterministically into 12-round `Keccak-p[1600, 12]` rows.
- **Settlement privacy.** Which accounts settle, fee payment and submission timing are not hidden
  by fixed-size note commitments; that needs a shielded settlement pool and relayer.

## License

Licensed under `AGPL-3.0-or-later`.
