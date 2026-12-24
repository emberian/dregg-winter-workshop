# Survey lane `shared-secrecy`: private shared state (FHE, threshold, MPC, witness encryption, declassification)

Frame ingredient 4 (distributed / restricted / timed knowledge). Read 2026-12-10 by the
`shared-secrecy` lane. Every Lean statement below is quoted from source and **unchecked by me**
(I built nothing and ran nothing). [R] = read in the file; [I] = my inference.

Repos read: `breadstuffs` (fhegg-core, fhegg-fhe, fhegg-rtl, fhegg-solver, `metatheory/Bfv`,
`metatheory/Metatheory/{CommonSecret,ResharingChain,EpistemicConsensus,EpistemicDial}`,
`metatheory/Market/{RevealNothing,DarkBazaarCollectiveOpening}`, `metatheory/Dregg2/{Distributed/ThresholdDecrypt,Authority/Epistemic}`,
`federation/src/threshold_decrypt.rs`, `docs/deos/{COMMON-SECRET-EPISTEMICS,OUTPUT-BOUNDARY-MPC}.md`);
workshop (`hfhss` README, `docs/SECURITY_MODEL.md`, `crates/witness-enc`, `notes/witness-encryption.md`,
`lean/Hfhss/{ErasureHonestModel,IndCpaDAndVerifyBeforeDecrypt,ActiveFhe,ThreeCustodianNoise}`,
`panzk/crates/panzk-zkvm/src/dark_batch.rs`, `panzk/crates/panzk-zktls/src/{threshold_notary,distributed_handshake}.rs`,
`panzk/lean/PanZk/Bushel/ZkTlsProvenance.lean` §Threshold, `dsig-v2/crates/dsig-dark-coord`,
`dsig-v2/lean/Dsig/{DarkCoord/CollabProverPrivacy,Crypto/GaloisRingRlweFba}.lean`,
`lean/Spec/ThresholdQuorumPhaseSim.lean`, `qsag/lean/Qsag/Protocol/Threshold/IdealTsig.lean` (headers),
`docs/review/notes/threshold_3pc.md`); `obend/lean/Obend/Crypto/{ThresholdHashMpc,ThresholdMpcUcGames,SameOpening}.lean`;
`minidregg/Theory/{BfvSmudging,BfvLifetime,AcceptedCellEffect}.lean`, `Assurance/MpcSealedCellExecution.lean`.
Literature saved: `~/paperbin/2007-askarov-sabelfeld-gradual-release.{pdf,txt}`.

---

## 1. Inventory

### 1.1 Threshold / distributed knowledge as an epistemic object (Lean)

**`breadstuffs/metatheory/Metatheory/CommonSecret.lean`** (366 lines, 2026-06-20). The only place
in any repo where a threshold scheme is stated as an epistemic modality over a Kripke frame. It
extends `EpistemicConsensus.Frame` (`actual`, `Indist : ι → Ω → Ω → Prop`, `indist_refl`, `Alive`,
`Faulty`; `EpistemicConsensus.lean:68`).

```lean
-- CommonSecret.lean:66
structure ThresholdFrame (Ω : Type u) (ι : Type v) (S : Type u) where
  base : Frame Ω ι
  committee : ι → Prop
  ReachesThreshold : (ι → Prop) → Prop
  threshold_mono : ∀ (B B' : ι → Prop), (∀ i, B i → B' i) →
    ReachesThreshold B → ReachesThreshold B'
  committee_reaches : ReachesThreshold committee
  secret : Ω → S
  subThreshold_blind : ∀ (B : ι → Prop), (∀ i, B i → committee i) → ¬ ReachesThreshold B →
    ∀ s : S, ∃ w' : Ω, (∀ i, B i → base.Indist i w' base.actual) ∧ secret w' = s

-- :101
def DistKnowsGeK (B : ι → Prop) (φ : Frame.Prop' Ω) : Prop :=
  TF.ReachesThreshold B ∧ TF.base.DistKnows B φ TF.base.actual
-- :108
def KnowsSecret (B : ι → Prop) : Prop :=
  TF.base.DistKnows B (fun w => TF.secret w = TF.secret TF.base.actual) TF.base.actual

-- :221
theorem ThresholdFrame.threshold_jump ... (TF : ThresholdFrame Ω ι S) (B : ι → Prop)
    (hsub : ∀ i, B i → TF.committee i) (hbelow : ¬ TF.ReachesThreshold B)
    (s₀ : S) (hs₀ : s₀ ≠ TF.secret TF.base.actual)
    (recoverable : ∀ w', (∀ i, TF.committee i → TF.base.Indist i w' TF.base.actual) →
        TF.secret w' = TF.secret TF.base.actual) :
    ¬ TF.KnowsSecret B ∧ TF.KnowsSecret TF.committee
-- :333 (2-of-2 XOR non-vacuity model)
theorem genuine_common_secret :
    TF.KnowsSecret (fun _ => True) ∧ ¬ TF.KnowsSecret (fun j => j = false)
```

Also `distKnowsGeK_mono_group` (:118), `subThreshold_secret_blind` (:134),
`secret_not_everyone_knows` (:192). Design doc `docs/deos/COMMON-SECRET-EPISTEMICS.md` names the
modality `D_G^{≥K}`, calls it "the epistemic dual of common knowledge", and keeps it as a *semantic
noun*, with three product lanes it would unblock: threshold decryption of a sealed cell, sealed-bid /
commit-reveal governance, and **time-locked / dead-man's-switch secrets** ("`D_G^{≥K}` + a temporal
gate", citing Kikuchi et al., timed-release SSS). [R] Only `ResharingChain.lean` imports it [R: grep];
no Rust or product path consumes it.

**`Metatheory/ResharingChain.lean`** (617 lines). Proactive resharing as "the D-side dual of KERI
pre-rotation". `ReshareLink` (:64) pairs `pre post : ThresholdFrame Ω ι S` over a shared world space
with `secret_preserved` and a `forward_blind` field (the HJKY renewal floor, carried as a hypothesis).

```lean
-- :108
theorem reshareChain_forward_secret (B : ι → Prop) (hsub : ∀ i, B i → L.post.committee i)
    (hbelow : ¬ L.post.ReachesThreshold B)
    (s₀ : S) (hs₀ : s₀ ≠ L.pre.secret L.pre.base.actual) :
    ¬ L.PostKnowsPreSecret B
```

The file itself says the proof is "BYTE-FOR-BYTE `CommonSecret.subThreshold_secret_blind` with
`forward_blind` substituted". It also carries a prime event structure (:209) for forks of the chain.

**`Dregg2/Authority/Epistemic.lean`** (1111 lines): a *second, constructive* D_G. `Knows pocket a φ
:= ∃ w, pocket a w ∧ Discharged φ w`; D_G is welded to `Distributed/ThresholdDecrypt.lean`'s
GF(256) Shamir: `threshold_gate_is_D` (:549) and `no_single_member_knows` (:555), both on a golden
2-of-3 instance; C_G is welded to finality (`finality_is_common`, :660). [R]

**`Dregg2/Distributed/ThresholdDecrypt.lean`** (374 lines): Lean port of the federation scheme.

```lean
-- :186
theorem shamir_below_t_undetermined
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → F)
    (hinj : Set.InjOn x S) (h0 : ∀ i ∈ S, x i ≠ 0)
    (vals : ι → F) (s₀ s₁ : F) :
    ∃ f₀ f₁ : Polynomial F,
      (∀ i ∈ S, f₀.eval (x i) = vals i) ∧ (∀ i ∈ S, f₁.eval (x i) = vals i)
      ∧ f₀.eval 0 - f₁.eval 0 = s₀ - s₁
```

### 1.2 Threshold FHE (fhEgg): executable, measured, partly proved

**Code.** `fhegg-core/src/threshold.rs` (1688 lines, wasm-clean): n-of-n collective BFV keygen
over fhe.rs `mbfv` (Mouchet et al. 2020/304), **own** smudged partial decryption because fhe.rs's
share noise is an upstream `TODO this should be exponential in ciphertext noise!` (doc :22-27),
combine delegating the final rounding to fhe.rs (`combine`, :1003). Pins:

```rust
// fhegg-core/src/threshold.rs
pub const MIN_SMUDGE_BITS: u32 = 80;          // pinned to Bfv.Smudging.smudgeBits
pub const MAX_SMUDGE_BITS_TOTAL: u32 = 84;    // deployed_smudged_decrypt_exact
```

`fhegg-fhe/src/threshold/` adds `quorum.rs` (6088 lines: t<n bivariate-VSS DKG, Lagrange opening,
ZK decrypt-share certificate; doc: "**not yet malicious-secure BFV DKG**"), `distributed.rs`
(parties as separate processes, semi-honest, PQ-hybrid sealed envelopes), `distributed_relin.rs`
(relinearization **cannot** run on Lagrange custody rows — three stated reasons — so it runs
n-of-n on the additive-of-dealers structure), `relin.rs` (honest n-of-n mbfv relin, "not yet
formalized in Lean"), `relying_party.rs`, `supervisor.rs`. Also `joint_beacon.rs` (commit-reveal
beacon), `dealerless_preprocessing.rs` (FHTRI005: threshold-BFV triple generation, "terminates at
`AwaitingCrossTermProvider`"), `boundary.rs` + `mpc.rs` (output-boundary MPC), `order_ingress.rs`.
git log 2026-07-24..08-08 shows the custody story hardening step by step: smudge floor enforced
running, share binding, acceptance gates for collective key and relin key, parties as separate
processes ("the shared address space was the whole threshold claim").

**Lean, `metatheory/Bfv/Smudging.lean`** (557 lines; ported verbatim to
`minidregg/Theory/BfvSmudging.lean`, sha pinned in its header):

```lean
-- :261
theorem partial_decrypt_hides (S : ℕ) (pub e₁ e₂ B : ℤ)
    (h₁ : |e₁| ≤ B) (h₂ : |e₂| ≤ B) :
    sd S (pub + e₁) (pub + e₂) ≤ 2 * (B : ℚ) / (2 * (S : ℚ) + 1)
-- :295
theorem share_simulatable (S : ℕ) (pub e B : ℤ) (h : |e| ≤ B) :
    sd S (pub + e) pub ≤ (B : ℚ) / (2 * (S : ℚ) + 1)
-- :309
theorem smudge_too_small_leaks (S : ℕ) (c₁ c₂ : ℤ) (h : 2 * (S : ℤ) + 1 ≤ |c₁ - c₂|) :
    sd S c₁ c₂ = 1
-- :355
theorem deployed_smudge_hides (pub e₁ e₂ : ℤ)
    (h₁ : |e₁| ≤ deployedCtNoise) (h₂ : |e₂| ≤ deployedCtNoise) :
    sd smudgeBound (pub + e₁) (pub + e₂) ≤ 1 / 2 ^ 48
-- :370
theorem deployed_smudged_decrypt_exact (m : ℕ) (e u : ℤ)
    (hm : m < fheRs4096.t) (he : |e| ≤ deployedCtNoise)
    (hu : |u| ≤ (maxPartiesPinned : ℤ) * (smudgeBound : ℤ)) :
    decryptPhase fheRs4096 ((fheRs4096.Δ : ℤ) * m + (e + u)) = m
-- :442  (fields: transcriptDistance, stepDistance, hybrid_le, step_le ≤ 2^-48; "No field asserts independence")
structure TranscriptHybridLedger (degree parties sessions : ℕ)
-- :495
theorem deployed_transcript_hides_of_hybrid {degree parties sessions : ℕ}
    (L : TranscriptHybridLedger degree parties sessions)
    (hdegree : degree ≤ 4096) (hparties : parties ≤ maxPartiesPinned) :
    L.transcriptDistance ≤ (sessions : ℚ) / 2 ^ 32
-- :527
theorem deployed_composition_vacuous_at_2pow32 :
    transcriptAdvBudget 4096 maxPartiesPinned (2 ^ 32) = 1
```

The header names the model gaps: scalar (not ring) share, the `known + secret + u` reduction is "a
MODEL step, not a theorem", no UC proof, RLWE hardness never a Lean statement. Consumers:
`Market/DarkBazaarCollectiveOpening.lean` (imports it: `CollectiveOpensTo`,
`collective_decrypt_unique`, `CoalitionViewHides` instantiated from `deployed_smudge_hides`, and
failing sides `single_tampered_share_breaks_opening`, `coalition_decoder_recovers_book`), and the
Rust constant pin above.

**`minidregg/Theory/BfvLifetime.lean`** (520 lines) turns smudging into a *release precondition*:

```lean
-- :439
structure ReleaseWindow (P : Params) (parties secbits S B : ℕ) : Prop where
  floods : 2 ^ secbits * (2 * B) ≤ 2 * S + 1
  clears : MiniMargin P (B + parties * S)
-- :469  (flooding is necessary, not just sufficient)
theorem hiding_requires_radius (S secbits B : ℕ) (hs : 1 ≤ secbits) (pub : ℤ)
    (h : Smudging.sd S (pub + B) (pub + -(B : ℤ)) ≤ 1 / (2 : ℚ) ^ secbits) :
    2 ^ secbits * (2 * B) ≤ 2 * S + 1
-- :507
theorem no_release_window_depth_one (S : ℕ) (pub : ℤ)
    (h : Smudging.sd S (pub + (lifetimeNoise fheRs4096 4096 0 freshNoise 1 : ℕ))
      (pub + -((lifetimeNoise fheRs4096 4096 0 freshNoise 1 : ℕ) : ℤ)) ≤ 1 / (2 : ℚ) ^ 48) :
    ¬ MiniMargin fheRs4096 (lifetimeNoise fheRs4096 4096 0 freshNoise 1 + 1 * S)
```

i.e. on the deployed degree-4096 chain, worst-case, **no smudge radius both hides a depth-1 mux
output at 48 bits and still decrypts**: threshold release is only available for low-noise
(depth-0) ciphertexts. Its native consumer (`native/fhe-bend`) was deleted 2026-10-04 (header).

**Other smudging models** (the same bound, re-proved four more times):
`obend/.../SameOpening.lean:55` `thresholdSmudge_tvDist_le` and `:70`
`thresholdSmudgeBatch_tvDist_le` (`Q / 2^secBits`, over `uniformVecDist`, i.e. a product of
independent smudges); `hfhss/lean/Hfhss/ActiveFhe.lean:1257` `uniform_smudging_tvd_le`,
`:1295` `deployed_40bit_smudging_qpt6_noise`; `dsig-v2/lean/Dsig/Crypto/GaloisRingRlweFba.lean`
(Irwin–Hall smudging, `honest_smudge_projection_fits_window`, `rlwe128_batch_smudge_budget_exact`).

**Measured envelopes** (fhegg-fhe; all rows correctness-checked against plaintext):

| what | host | number | source |
|---|---|---|---|
| all-TFHE no-viewer uniform-price clear, current circuit | 24-core Ryzen, CPU, contended | N=8/K=16 24 s; 32/64 116.5 s; 128/64 297.9 s; 32/256 528.4 s; 512/256 ~76 min extrapolated | `MEASURED-ENVELOPE.md:123-131` |
| TFHE per-op (FheUint32) | same | `ge` 161.8 ms, select 114.2 ms, add 281.0 ms, sum-512 33.5 ms/input | `:99-106` |
| 12→24 cores | hbox | 0.96–1.21× (1.64× extrapolated at 512/256); single op saturates at 8 threads | `HBOX-24CORE-ENVELOPE.md:289-357` |
| BFV additive fold vs TFHE fold | Apple Silicon CPU | 0.0003–0.0054 s vs 67–616 s (115,000–228,000×); e2e 4.9×→51.2× | `ADDITIVE-FOLD-ENVELOPE.md:449-454` |
| output-boundary MPC (mask, threshold decrypt, a2b, MPC crossing) | M2 Max | AGG→p* 16.9–75.6 ms | `docs/deos/OUTPUT-BOUNDARY-MPC.md` §7.5 |
| BFV→TFHE scheme switch | — | **not implemented, not measured** (named residual) | `ADDITIVE-FOLD-ENVELOPE.md:479-490` |

**fhegg-rtl**: a Lean netlist DSL → Verilog with `fullAdder_realizes` and golden models for the
mint-safe accumulator and NTT butterfly; README: "scaffolding + a seed example — NOT the FPGA
accelerator". No secrecy content. **fhegg-solver**: plaintext untrusted clearing solvers plus
verified certificates ("the solver sees everything — privacy is the later STARK-ZK/FHE stage");
no secrecy content either.

### 1.3 hfhss (workshop): custodial secrecy for encrypted inference

- **Smudging-free threshold decryption** (`crates/dark-pouw/src/threshold_decrypt.rs`,
  `threshold_service.rs`): three custodian daemons, X448/Ed448 handshake, AES-256-GCM-SIV, rounding
  inside two-plane Ext2 MPC (ePrint 2025/1781) so no raw phase or noise is ever opened; durable
  single-use nonces, a 65,536-row per-key ledger, and **key retirement on any abort after key use**.
  Measured: 21.6 s for 8 rows of 5120×17408 on loopback (`SECURITY_MODEL.md:193`). Security: ≤1
  corrupt custodian; "no UC proof". Review notes (`docs/review/notes/threshold_3pc.md`, F3) found
  the final `[m]` is opened to all three custodians *before* its own MAC check, so a tampering
  evaluator learns the plaintext and can then abort.
- **Verify-before-decrypt** (`lean/Hfhss/IndCpaDAndVerifyBeforeDecrypt.lean`, 1293 lines): the
  accept/reject bit of decryption is itself a knowledge channel. `approx_decryption_recovers_sk_equation`,
  `rlwe_single_query_sk_recovery`, `unverified_malformed_ct_leaks_noise_threshold`,
  `verify_before_decrypt_blocks_malformed_ct_oracle` (forged `Y*` reaches `dec` on ≤ `1/(p61^5·m61^3)`
  of probe tuples), `post_settle_mutation_bypasses_verify_before_decrypt` (tooth).
- **3-of-3 / N-of-N erasure** (`lean/Hfhss/ErasureHonestModel.lean`, 2779 lines;
  `crates/dark-pcg-custody/src/erasure_attestation.rs`): *forgetting* as a protocol. Revocation maps
  `oldLive i ↦ oldLive i - t i + rho i` under zero-sum refresh. Key statement (:2166):

  ```lean
  theorem one_honest_custodian_erasure_it_unrecoverable {n : Nat}
      (h : Fin n) (oldLive rho : Fin n → Fp61)
      (hρ : @reconN Fp61 fp61CommRing n rho = fp61Field.zero) (tgt tgt' : Fp61) :
      ... ∧ (∀ D : CorruptExceptOneErasureView n → Bool,
        finCount (p61 ^ (n - 1)) (fun idx => ... D (buildCorruptExceptOneView h oldLive rho (sharingFromCorrupt h tgt u))) =
        finCount (p61 ^ (n - 1)) (fun idx => ... D (buildCorruptExceptOneView h (retargetOldLive h tgt tgt' oldLive) rho
            (sharingFromCorrupt h tgt' u)))) ∧ ...
  ```

  with tightness teeth `corrupt_except_one_view_plus_honest_pre_share_determines_target`,
  `all_corrupt_snapshots_recover_target`, `unsigned_erasure_receipt_forgeable`. The receipt (1,072 B when this was written)
  is checked on Solana SBF at 183,271 CU (README table). `SECURITY_MODEL.md:106`: "No cryptographic
  protocol can prove that a single dishonest machine did not copy its own RAM"; the guarantee is
  1-of-N honest deletion.
- **Helper-assisted lookups** (`half_server_fhe.rs`): explicitly *statistical* noise channel,
  `< 2^-19.4` per lookup, request refused past accumulated `2^-8` (README "Assumptions"), a leakage
  budget enforced at runtime.
- **Witness encryption** (`crates/witness-enc`, 3517 lines Rust): Praxis (ePrint 2026/2971) BQS
  WE on BN254, front ends for SHA-256 preimages, panzk XOR-AND circuits, an **escrow** statement
  ("a leaf under this meter-signed root is a batch outside aikwua's envelope"), and positive Datalog
  (`horn`). Lean: `lean/WitnessEnc/XorAndBqs.lean` `toBqs_sound` (one direction only). README:
  "Not post-quantum ... escrow per-epoch symmetric keys ... assume that every ciphertext will
  eventually be read"; a malformed ciphertext can make decryption success depend on chosen witness
  bits, so "treat the outcome of decrypting an untrusted ciphertext ... as revealing your witness".
  Measurements: "pending the box run" (`notes/witness-encryption.md`). Toy-parameter tests only.

### 1.4 Workshop dark batches and threshold notaries

- **`dsig-v2/crates/dsig-dark-coord`** (18k lines): three custodians, replicated additive shares,
  dark frequent batch auction (`dark_fba.rs`) opening only `(tick*, volume*)` plus per-owner fill
  shares, actively-secure collaborative Spartan+Libra+WHIR prover for one deviator, sacrificed-triple
  checks (failure ≤ 2^-128 per checked evaluation, README). 90,335 nonlinear gates for a 64-order
  book. Lean `Dsig/DarkCoord/CollabProverPrivacy.lean`: **per-round** view hiding
  (`replicated_dot_check_view_hiding`, `zero_sum_mask_view_hiding`) and teeth
  (`reused_mask_u_reveals_secret_vector`), not a full simulator.
- **`panzk/crates/panzk-zkvm/src/dark_batch.rs`** (374 lines): settles a `BatchCoReceipt` against a
  verified dark-FBA outcome; doc :22-24: "orders that do not settle are never opened ... A settling
  owner reveals its own order (side, limit tick, quantity) and fill". Selective, owner-driven
  declassification.
- **`panzk-zktls/src/threshold_notary.rs`** (1502 lines) + `distributed_handshake.rs` (1260): a
  `(t, n)` **deferred-decryption** notary. The committee *is* the TLS client (dealerless
  X25519MLKEM768 handshake on shares), the handshake secret is Shamir-reshared over GF(2^8), and a
  member releases its share only after signing the wire transcript; single-exchange sessions only.
  Formal model `PanZk/Bushel/ZkTlsProvenance.lean` §Threshold:

  ```lean
  -- :757-770, inside `structure Protocol`
  --  * `deferred`: an honest member releases its share only after signing, so at relay time the
  --    adversary holds only corrupt members' shares.
    corrupt_lt : W.corrupt.length < W.threshold
    deferred : ∀ seq r, ∀ i ∈ W.earlyShares seq r, i ∈ W.corrupt
  -- :831
  theorem threshold_discharge_provenance {P : Prims} {n : Nat} (W : World P n) (c : Caveat P n)
      (t : Transcript P n) (hproto : Protocol W) (hthr : c.threshold = W.threshold)
      (hpin : ∀ i, c.keyHash i = P.hashKey (W.keys i)) (hacc : accepts c t = true) :
      SigForgery W ∨ KeyHashCollision W ∨ RecordCollision P ∨ ProofForgery P ∨ ShtsSecondPreimage W ∨
        CtxtForgery W ∨ ((∃ pt, W.serverSent t.msg.responseSeq t.response pt ∧ ...) ∧ ...)
  -- :978
  theorem tooth_without_deferred_release_a_fabricated_response_is_accepted : ...
  ```

  `World.earlyShares : Nat → Record → List (Fin n)` is "the members whose shares the adversary
  held when `r` was relayed": a *who-holds-what-at-which-event* function.
- **`lean/Spec/ThresholdQuorumPhaseSim.lean`** (239 lines): a real simulation theorem for the
  `(t, N, e)` Shamir decryption quorum:

  ```lean
  -- :161
  theorem threshold_quorum_phase_simulation ... (L : F → Fin m → F) (sk : F) :
      Function.LeftInverse (simCoinMapInv ...) (simCoinMap α cor slot L sk) ∧
      Function.RightInverse (simCoinMapInv ...) (simCoinMap α cor slot L sk) ∧
      (∀ (cts : Fin q → F × F) (ρ : Coins F t q e),
        realView α cor slot L sk cts ρ = simView α cor slot cts (phase sk cts) (simCoinMap α cor slot L sk ρ)) ∧
      (∀ (A : ThrView F t N q m → Bool) cts ρ,
        A (realView α cor slot L sk cts ρ) = reductionB α cor slot A cts (phase sk cts) (simCoinMap α cor slot L sk ρ))
  ```

  The coalition's view is a bijective re-coding of `(ct, U = exact phase)`: the protocol reveals
  *exactly* the phases (noise included). Header: one NTT slot; the slot-wise lift is not formalized.
- **`dsig-v2/lean/Dsig/Crypto/GaloisRingRlweFba.lean`** (1861 lines): Shamir over `GR(2^128,5)`
  (plain `Z_{2^128}` cannot interpolate: `even_diff_no_inverse_mod_pow2`), and
  `raw_partial_decrypt_two_queries_recover_share` (two chosen ciphertexts pin a share), the reason
  decryption accepts only an `AdmittedBatch`.
- **Threshold signatures** (∀-side, "act without knowing", noted for completeness):
  `dsig-agg/src/threshold.rs` (2-of-3 leanSPHINCS by hash-only MPC, semi-honest, trusted dealer);
  `qsag` (`IdealTsig.lean`: sk-free F_TSIG with identifiable abort,
  `tsigSimulator_view_bijection_indep_of_secret`, `protocol_realizes_idealTsig_id_abort`);
  `obend/.../ThresholdHashMpc.lean` (`thresholdSign_eq_singleSign`,
  `proactive_refresh_preserves_secret_and_pk`, `dkg_reed_solomon_consistency_sound`) and
  `ThresholdMpcUcGames.lean` (`pad_bijection_masked_openings_uniform`, `full_collusion_breaks_hiding`,
  `ucRealizes_iff_eufCma`, `uc_composition_theorem`).

### 1.5 Declassification as a modelled act

| where | shape | depth |
|---|---|---|
| `minidregg/Theory/AcceptedCellEffect.lean:79` | `inductive DisclosureDecision | sealed | reveal (release) (authorization : ReleaseAuthorization release) | declassify (authority) (release) (authorization)`; default `.sealed` | typed authority, used by BFV/MPC cell assurance modules; `MpcSealedCellExecution.lean` proves `accepted_has_no_declassification_authority` (release carriers are `PEmpty`). No knowledge semantics. |
| `breadstuffs/metatheory/Metatheory/EpistemicDial.lean:63` | `Dial = acceptanceOnly < selective < fullDisclosure`; `DiscloseAt.leaked : Dial → I` monotone, acceptance invariant across the dial | a static chain of disclosure positions; no transition between them |
| `Market/RevealNothing.lean:194` | `RevealBundle.reveal_law : ∀ c, view c = sim (Q c)`; `same_leakage_indistinguishable` (:227) | leakage functor `Q` = the declassification policy; the law is a *field* (the real AIR was deleted, header) |
| `OUTPUT-BOUNDARY-MPC.md` §7.5, `fhegg-fhe/src/boundary.rs` | **mask, then decrypt**: open `y = x + Σr_i` (an exact one-time pad, `pad_is_exact_and_secret_independent`), derive shares locally, MPC opens only `(p*, V*)` | executable, measured 17–76 ms |
| `panzk dark_batch.rs` | settling owner opens own order; unsettled orders never opened | executable |
| `hfhss` `ErasureHonestModel` | anti-declassification: a secret leaves the world | proved (finite counting) + receipts on SBF |

---

## 2. Map onto the frame

### Modalities

- **D_G (distributed knowledge).** Realized three ways. (a) Kripke `D_G^{≥K}`
  (`CommonSecret`): definitions + theorems, crypto floor as a hypothesis field, toy model only [R].
  (b) Constructive pockets (`Dregg2.Authority.Epistemic`): D_G = a pooled verifying witness, on a
  golden 2-of-3 instance [R]. (c) Engineering: every threshold/MPC system above is D_G in practice
  (fhegg BFV custody, hfhss custodians, dsig-dark-coord, panzk notary), executable and in several
  cases measured, but **none of them states its guarantee in the epistemic vocabulary** [R]; they
  state it as view bijections or statistical distance. [I] (a) and (b) disagree on what "knows"
  means: (b) says a member does not know the secret because its pocket contains no verifying
  witness, which is a syntactic fact true even of a member who *could* compute the secret; (a) is
  the information-theoretic reading. The frame should pick (a) for secrecy and (b) for authority.
- **Restricted knowledge.** Encryption under a collective key (fhegg), under client keys (hfhss),
  under a statement (witness encryption). Executable everywhere; the Lean side models hiding only
  as statistical distance of one scalar share or as view bijections [R].
- **K_a from a proof (transfer).** Present indirectly: verify-before-decrypt
  (`IndCpaDAndVerifyBeforeDecrypt`) makes a *public* proof the precondition of a *private*
  decryption. [I] This is the frame's K_a (transferable) gating a restricted-to-D transition.
- **C φ.** Not in this area, except `Dregg2.Authority.Epistemic.finality_is_common` and
  CommonSecret's claim that `D_G^{≥K}` is "the dual of C_G" [R].
- **Knowledge at a time.** No time-lock encryption, no VDF, anywhere (grep across all four repos:
  VDF appears only as a bullet in `breadstuffs/plans/trustless-intent-solving.md:294`; the
  "timelock" in `panzk/.../CommonsMindModel.lean` is a governance delay in eras, not cryptographic)
  [R]. What exists is *ordering-gated* release: federation threshold decrypt "after consensus
  ordering" (`federation/src/threshold_decrypt.rs:1-22`), the panzk notary's `deferred` release
  after transcript signing, commit-reveal (`joint_beacon.rs`, which names last-revealer abort bias
  as unremoved), and a verified drand round ("unpredictable until the round matures",
  `dreggnet-offerings/src/daily_descent.rs:12`) [R].
- **DEL / actions changing knowledge.** Nothing is *stated* as DEL [R]. But the code base is full
  of knowledge-changing actions with precise pre/postconditions [I]:

  | action | DEL reading [I] | artifact |
  |---|---|---|
  | threshold partial decryption + combine | public announcement of `f(secret)` whose precondition is a quorum | fhegg `combine`; `ThresholdQuorumPhaseSim` proves the announcement is *exactly* the phase `U` |
  | smudged share | semi-private announcement whose content is noise-flooded; leaks ≤ 2^-48 per coordinate | `Bfv.Smudging` |
  | mask-then-decrypt | an announcement of `x + r` (uninformative) followed by local updates that turn R into D | `boundary.rs` |
  | MPC output | public announcement of `f(x)` only (`p*`, `V*`) | `mpc.rs`, `dark_fba.rs` |
  | resharing | an epoch-change action after which old views are uninformative | `ResharingChain` |
  | erasure | the *inverse* of an announcement: a fact leaves the group's distributed knowledge if one member deletes | `ErasureHonestModel` |
  | witness encryption | a conditional private announcement: whoever comes to know `w` comes to know `m` | `witness-enc` |
  | decryption accept/reject | an *unintended* private announcement of one bit of `sk` (reaction attack) | `IndCpaDAndVerifyBeforeDecrypt`, `GaloisRingRlweFba.raw_partial_decrypt_*`, WE README |
  | deferred share release | a temporally ordered announcement whose security is *the order* | `ZkTlsProvenance.Threshold.deferred` |

### Indistinguishability and simulation (how secrecy is actually stated)

Three forms recur [R]: (1) **exact view bijection on the hidden coins** (perfect secrecy):
`ThresholdQuorumPhaseSim`, `IdealTsig.tsigSimulator_view_bijection_indep_of_secret`, obend
`pad_bijection_masked_openings_uniform`, `CollabProverPrivacy.zero_sum_mask_view_hiding`,
`ErasureHonestModel` (equal `finCount` for every distinguisher), `Dregg2 shamir_below_t_undetermined`;
(2) **statistical distance of a smudged scalar** (`Bfv.Smudging`, obend `SameOpening`, hfhss
`ActiveFhe`, dsig `GaloisRingRlweFba`); (3) **simulator through a leakage function**
(`RevealNothing` `View = Sim ∘ Q`). [I] In epistemic terms: (1) says the coalition's accessibility
relation after the protocol equals its relation after a public announcement of the leakage; (2) is
the probabilistic-epistemic version with an ε; (3) names the leakage. Form (3) plus form (1) is
exactly Askarov–Sabelfeld's knowledge-based security ("knowledge is the set of secrets consistent
with the observations"), which no file cites.

### Structural rules [I]

Secrecy is **consumed**: each decryption session spends `2^-32` of the smudging ledger
(`deployed_max_transcript_budget_eq`), the ledger becomes vacuous at `2^32` sessions; hfhss persists
`RowLedger` sample caps and durable single-use nonces, retires keys on abort; the helper channel
refuses past `2^-8` accumulated leakage; fhegg quorum parties refuse a repeat opening of the same
ciphertext; witness-enc says escrow per-epoch keys because every ciphertext will eventually be
read. So a key's secrecy is an **affine resource with a quantitative grade** (a leakage budget), and
key use cannot be duplicated (no contraction of a nonce). Knowledge, once announced, cannot be
weakened away except by the erasure protocol, whose cost is 1-of-N honest deletion (and a physical
caveat: RAM snapshots). This matches frame §2 ("weakening costs") at the information level.

### Ingredients

- **4 (knowledge)**: central; see above.
- **3 (state and time)**: epochs (resharing, per-epoch WE keys, session nonces, crs-epoch),
  ordering-gated release; no clocks.
- **6 (authority)**: declassification as authority (`DisclosureDecision.declassify` needs a
  `DeclassificationAuthority`); release-only-after-signing (notary).
- **7 (physics)**: erasure's honest boundary (RAM snapshot) and metadata leakage (lengths, timing:
  `SECURITY_MODEL.md` §4) are physical limits on restricted knowledge.
- **8 (economics)**: last-revealer abort bias (beacon) and "a corrupt custodian can always force an
  abort" are liveness losses priced elsewhere (bonds/slashing named, not built).
- **9 (meaning)**: the leakage functor `Q` is the human-legible statement of *what is revealed*.
- **5 (availability)**: key retirement on one dropped link (review F1) is an availability attack on
  secrecy infrastructure.

---

## 3. Fits and starts

1. **The "hide by a bijection on the hidden randomness" lemma is proved at least seven times, never
   shared** [R]: CommonSecret (as a hypothesis field), Dregg2 `shamir_below_t_undetermined`, obend
   `pad_bijection_masked_openings_uniform`, qsag `tsigSimulator_view_bijection_indep_of_secret`,
   workshop `threshold_quorum_phase_simulation`, dsig `zero_sum_mask_view_hiding`, hfhss
   `uniform_zero_sum_refresh_hides_target_share`. Each over its own field type class
   (`LawfulCommRing`, Mathlib `Polynomial F`, `FieldOps`, `Fp61`). [I] And CommonSecret's
   `subThreshold_blind` field is exactly what any of them would discharge for its frame; nobody
   connected them, so the epistemic module stays a toy and the crypto modules stay non-epistemic.
2. **Smudging is proved five times with different quantifier shapes** [R]: breadstuffs/minidregg
   (scalar, *refuses* independence, a `TranscriptHybridLedger` obligation), obend (`Q / 2^secBits`
   over a product of independent uniforms, so independence is built into the distribution),
   hfhss ActiveFhe (40-bit, `shiftMass`), dsig GaloisRingRlweFba (Irwin–Hall, window fit),
   minidregg BfvLifetime (release window). [I] The obend batch bound silently assumes what the
   breadstuffs ledger explicitly refuses to assume; a synthesis should adopt the ledger's honesty.
3. **Three answers to "how do you open a threshold ciphertext without leaking the noise"** [R]:
   smudge (fhegg, 80-bit, proved window), round inside MPC so no phase is opened (hfhss, "smudging-free",
   ePrint 2025/1781), and reveal the exact phase and reduce to phase-revealing RLWE (workshop
   `ThresholdQuorumPhaseSim`, deferring smudging to GaloisRingRlweFba). minidregg's
   `no_release_window_depth_one` shows smudging fails past depth 0 on the shared parameter set, which
   [I] argues for the hfhss route for anything that was multiplied.
4. **Two unrelated things are called "threshold decrypt"** [R]: the federation's symmetric Shamir
   key over GF(256) and BFV partial decryption. `OUTPUT-BOUNDARY-MPC.md` §7.5 records an earlier
   claim that one could be pointed at the other as "a CATEGORY ERROR". Worse [R]:
   `federation/src/threshold_decrypt.rs:39-45` hands submitters the raw epoch key
   (`encryption_key: [u8; 32]`, "distributed to submitters via discovery"), so [I] every submitter
   can read every other turn of the epoch before ordering. And a "decryption share" for one
   ciphertext is the validator's raw key share (`produce_decryption_share`, :419-428:
   `share: key_share.share`), which `combine_shares` (:439) interpolates back into the epoch key, so
   anyone who sees `t` shares for *one* turn holds the key for *every* turn of the epoch.
   The "privacy until consensus orders them" property that `Dregg2/Distributed/ThresholdDecrypt.lean`
   ports does not hold at the knowledge level for this prototype.
5. **Time-locked secrets: named three times, built zero times** [R]: COMMON-SECRET-EPISTEMICS
   ("KEEP as a forward lane"), `trustless-intent-solving.md` (VDF timestamps), and the frame itself.
   What got built instead is ordering-gated and signature-gated release.
6. **n-of-n vs t-of-n**: fhegg kept relinearization n-of-n because Lagrange custody rows provably
   cannot carry it (`distributed_relin.rs` doc); the "t<n" committee is therefore t<n for
   decryption and n-of-n for multiplication keys [R]. dsig-agg and the federation keep a trusted
   dealer [R]. The DKG / dealerless story is complete only in panzk's notary and hfhss's PCG
   custody.
7. **Abandoned / corrected directions** [R]: the FheUint16 envelope and sum-of-crossing-bits rule
   (superseded 2026-07-17, kept as a marked table); "addition is µs" refuted for TFHE and recovered
   by BFV; the CHIMERA/PEGASUS scheme switch replaced by mask-then-decrypt; the in-process committee
   replaced by separate processes; semi-honest `JointRoundParams::round_entry` twins deleted in
   hfhss; `RevealNothing`'s concrete AIR deleted (`3ec27de26`), leaving the law as a field; minidregg's
   native FHE consumer deleted 2026-10-04.

### Contradictions with the frame

- The frame lists D_G and restricted knowledge as modalities. The code treats **the transitions
  between them** as the primitives (encrypt: K→R; share: K→D; mask-then-decrypt: R→D; MPC output:
  D→public f; threshold decrypt: R→public; resharing: D_n→D_{n+1}; erasure: D→nothing; WE: R→K
  conditional on K w). [I] The frame is a list of states; the systems are a calculus of moves.
- The frame says "a ZK proof is an announcement that reveals only its truth". In this area the
  decryption verdict is an announcement nobody intended (reaction attacks); the code treats
  *acceptance itself* as leakage to be gated (verify-before-decrypt, admitted batches). [I] DEL
  must model the observer's view of the *protocol's control flow*, not only of messages.
- `D_G^{≥K}` is presented as the dual of C_G. [I] In the code, the operational dual of common
  knowledge is closer to **erasure**: C_G is what finality makes undeniable; erasure is what a
  1-of-N honest deletion makes unrecoverable.

---

## 4. Gaps

**Predicted by the frame, absent:**
- **A dynamic epistemic logic of any kind.** All epistemic files are static frames at one `actual`
  world. No update operator, no product update, no action model. ResharingChain's pre/post frames
  are the nearest thing (two frames, a link), and `ZkTlsProvenance.earlyShares` is the nearest
  thing to a knowledge-at-event function.
- **Time-lock encryption, VDFs, timed-release SSS.** None.
- **Epistemic statements of the real protocols.** No theorem says "after fhegg's opening the
  committee's distributed knowledge is exactly `{p*, V*}`", though `ThresholdQuorumPhaseSim` and
  `RevealNothing` are one translation away from it.
- **Composition of secrecy across sessions** beyond the union-bound ledger. The ledger's
  `TranscriptHybridLedger` is an explicit undischarged obligation; no adaptive-conditioning theorem
  exists for the RLWE/RNS transcript.
- **Malicious security for BFV threshold DKG and relin** (named in `quorum.rs`, `relin.rs`); **UC
  for the networked hfhss daemon** (named); **the converse of `toBqs_sound`** and WE measurements.

**What this area has that the frame lacks:**
- **Quantitative / graded knowledge.** Secrecy here is measured in bits spent per announcement
  (`2^-48` per coordinate, `sessions / 2^32`, the `2^-8` helper cap). The frame's modalities are
  Boolean; the systems need *probabilistic* epistemic logic with a leakage budget, i.e. a graded
  modality whose grade is consumed (QTT-like, but over a real-valued semiring). This also gives
  frame §2 a concrete instance: a key is an affine resource whose grade is its remaining leakage
  budget.
- **Forgetting.** Erasure (D→∅ with a 1-of-N honesty condition and a physical-snapshot caveat) is a
  knowledge-*removing* action the frame does not list. DEL is usually monotone in information;
  here the group's distributed knowledge shrinks.
- **The reaction channel.** Accept/reject, abort, timing and lengths are announcements. The frame
  needs an explicit "observable control flow" component of every agent's view.
- **Conditional knowledge transfer** (witness encryption): `K_x w → K_x m`. Not a modality in the
  frame; closest is a conditional announcement or an epistemic implication relativized to a
  statement.
- **Release windows as preconditions.** minidregg's `ReleaseWindow` is literally the precondition
  of a public announcement, and it is *sometimes empty* (`no_release_window_depth_one`). DEL
  preconditions are usually truth conditions; here they are noise budgets.

---

## 5. The three most important things a synthesis should take from this area

1. **The modalities are connected by a small set of protocol moves, and those moves are already
   built and partly proved; they are the DEL actions.** Encrypt (K→R), share (K→D),
   mask-then-decrypt (R→D, executable and measured at 17–76 ms in `fhegg-fhe/src/boundary.rs`),
   MPC output (D→announcement of `f`), threshold decrypt (R→announcement, with
   `lean/Spec/ThresholdQuorumPhaseSim.lean` proving the coalition's view is a bijective re-coding of
   the announced phases), resharing (`Metatheory/ResharingChain.lean`), erasure (D→∅,
   `hfhss/lean/Hfhss/ErasureHonestModel.lean`), and witness encryption (R→K conditional on knowing a
   witness, `hfhss/crates/witness-enc`). A logic of the world computer should take these as its
   action models and state each one's postcondition as "the view equals the view after announcing
   leakage `Q`". The one module that already speaks epistemic language
   (`breadstuffs/metatheory/Metatheory/CommonSecret.lean`, `D_G^{≥K}`) carries its crypto floor
   `subThreshold_blind` as an undischarged field, and at least seven separately proved
   view-bijection lemmas in the other repos are exactly what would discharge it. Unifying them is
   the cheapest real step toward the frame's hypothesis.
2. **Secret knowledge here is quantitative and consumable, so the logic must be graded.** Every
   serious artifact meters leakage: `Bfv.Smudging` spends `2^-32` per full decrypt and becomes
   vacuous at `2^32` sessions (`deployed_composition_vacuous_at_2pow32`), and it refuses to assume
   independence (`TranscriptHybridLedger` is an explicit obligation). minidregg's `ReleaseWindow`
   shows the precondition for announcing can be *empty* (`no_release_window_depth_one`: no smudge
   both hides a depth-1 output at 48 bits and decrypts). hfhss persists sample caps, burns nonces,
   retires keys on abort, and caps helper leakage at `2^-8`. The frame's Boolean K/D/C must become a
   probabilistic or graded modality whose grade is a leakage budget. That is an affine resource,
   which places secrecy on the frame's structural-rule ladder, and it also covers forgetting
   (erasure), which ordinary DEL lacks.
3. **"When" is implemented as *order* and *quorum*, never as a clock, and the security argument is
   the order.** No time-lock or VDF exists anywhere. Timed knowledge is built from ordering-gated
   release: the federation's decrypt-after-consensus, the panzk notary's `deferred` release
   (`PanZk/Bushel/ZkTlsProvenance.lean`, `Protocol.deferred` over `earlyShares seq r`, with the tooth
   `tooth_without_deferred_release_a_fabricated_response_is_accepted`), commit-reveal with
   acknowledged last-revealer bias (`fhegg-fhe/src/joint_beacon.rs`), drand round maturation, and
   per-epoch keys under the assumption that every ciphertext is eventually read (witness-enc). The
   order is also where things break: the federation prototype gives submitters the raw epoch key
   (`federation/src/threshold_decrypt.rs:39-45`) and publishes raw key shares as "decryption
   shares" (:419-428), so pre-ordering secrecy is void in practice and one opened turn opens the
   whole epoch; and hfhss opens the final plaintext to custodians before its MAC check
   (`docs/review/notes/threshold_3pc.md` F3). A temporal-epistemic layer should model "who held which
   shares at which event" as `earlyShares` does, and it should treat a *release-after-commit*
   ordering as the primitive that buys timed knowledge.
