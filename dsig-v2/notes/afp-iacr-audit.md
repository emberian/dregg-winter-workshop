# AFP-Grade Tactics & IACR Actual-Construction Soundness Audit

Audit and proof-engineering closure over `lean/Dsig/` (`leanprover/lean4:v4.36.0`, zero external dependencies) targeting:

1. A reusable, kernel-checked Lean 4 custom tactic & metaprogramming suite (`lean/Dsig/Tactics/`).
2. Closing real actual-construction soundness gaps against deployed Rust verifiers and pinned circuit descriptors (`SampleInBall` 2-block pulls in ML-DSA-65, commit `3752663` 3-commitment staggered `352 KB` linked P-256 WHIR opening & `>= 128`-bit QROM security, and end-to-end composed soundness of the deployed `p256_ecdsa_a_linked` descriptor).
3. Enforcing zero `sorry`, zero `admit`, zero `native_decide` (`Lean.ofReduceBool`), zero custom `axiom`s, and compile-time `P → P` vacuity checks via `#guard_msgs`-pinned `#audit_iacr_theorems`.

---

## 1. Custom Lean 4 Tactic & Metaprogramming Suite (`lean/Dsig/Tactics/`)

All tactics operate directly over the repository's zero-dependency algebra hierarchy (`CommRingOps`, `LawfulCommRing`, `LawfulIntegralDomain`, `LawfulField`, covering `Fp61`, `Ext5`, `BinExt320`, `GF2_64`, `K m`, and `Int`) and exact rational arithmetic (`Dsig.ConcreteSecurity.Frac`), without Mathlib or compiler-trust axioms.

| Module | LOC | `lake env lean` | Capabilities |
|---|---:|---:|---|
| `lean/Dsig/Tactics/FieldAlg.lean` | 851 | 2.43s | Reflective multivariate polynomial normalizer (`field_alg`) with single-argument structural recursion so kernel `Eq.refl` reduces normalized forms directly; integral-domain / field cancellation (`field_cancel` for `a * b = a * c` and `a * b = 0` under `a ≠ 0`). |
| `lean/Dsig/Tactics/SoundnessBound.lean` | 300 | 1.32s | Compositional RBR / Schwartz–Zippel / QROM union-bound tactics (`rbr_bound`, `qrom_bound`, `sz_frac_le`) combining monotonicity lemmas (`Frac.add_le_add`, `Frac.mul_le_mul`, `Frac.max_le_iff`, `sz_frac_le`) with kernel-checked rational arithmetic (`decide +kernel`) under reducible transparency. |
| `lean/Dsig/Tactics/AxiomAudit.lean` | 207 | 1.12s | Compile-time `#audit_iacr_theorem` and `#audit_iacr_theorems` commands in `MetaM` that hard-fail on non-`.thmInfo` declarations, `sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler`, axioms outside `{propext, Classical.choice, Quot.sound}`, `True` conclusions, `False` premises, `P → P` / conjunctive vacuity, and direct hypothesis-projection proof bodies; includes negative `#guard_msgs (error)` self-tests. |
| `lean/Dsig/Tactics.lean` | 17 | 0.87s | Umbrella export of `FieldAlg`, `SoundnessBound`, and `AxiomAudit`. |

---

## 2. Refactoring Results: Before/After Build Timings & LOC

Single-file elaboration + kernel type-checking timings measured identically before and after refactoring via `/usr/bin/time -p lake env lean <file>` on the same Linux build host (warm `.lake/build` cache):

| Module | LOC (Before → After) | Wall Time (Before → After) | CPU User Time (Before → After) | Summary of Refactoring |
|---|---:|---:|---:|---|
| `Dsig/Spine/Batch.lean` | 1518 → 1572 (+54) | **15.52s → 3.05s (5.09× faster)** | **17.71s → 5.08s (3.49× faster)** | Replaced 99-point brute-force enumerators with 4 endpoint checks + monotonicity proofs (`rbr_bound`); replaced 7 manual ring `rw` walls with `field_alg`; replaced `forged_leaf_rejected_by_binpcs`'s 13.76s `decide +kernel` over `BinExt320` with a `<10ms` algebraic proof via `mle_const_zero` + `field_alg` + `packBits_testBit`; pinned `#audit_iacr_theorems`. |
| `Dsig/Crypto/OuterLabSound.lean` | 2281 → 2247 (-34) | 4.57s → 4.95s | 9.70s → 10.19s | Collapsed 11 multi-step manual ring `rw` walls (`buildNextLane_dot_sub_rhs_eq_rlc` all 4 branches, `rdot_head_comb`, `folded_dot_expand_gen`, `rdot_sq_eq_sum_plus_diag`, `folded_linear_poly_identity`, `foldResidualQuadPoly_eval`, `phi71_trace_zero_projection_identity`, Cauchy-Schwarz `eL`/`eM`/`eR`) to 1-line `field_alg` calls. |
| `Dsig/Piop/PiopZkSoundMain.lean` | 3248 → 3249 (+1) | 3.58s → 4.29s | 12.86s → 13.24s | Replaced manual ring normalizations in `evalTerms_mulTerms`, `evalMle_mulTerms`, `cubeSum_invTerms`, `evalMle_invTerms` with `field_alg`. |
| `Dsig/Emit/Relations.lean` | 3415 → 3411 (-4) | 10.22s → 11.67s | 19.54s → 22.25s | Replaced manual ring cancellation/normalization in `dfa_gate_zero_of_one`, `kripkeMu_descent_core`, and `hTauEq` with `field_alg`. |
| `Dsig/Emit/MlDsa/SoundSib.lean` | 336 → 535 (+199) | 1.85s → 3.04s | 3.54s → 5.61s | Closed `sib_fold_from_kout` directly against emitted `st_b0..7` and `p_sp_sign` pulls (eliminating open `hB`/`hS` assumptions), added concrete sign-pull falsifier, fixed `List.take_succ` deprecation, pinned `#audit_iacr_theorems`. |
| `Dsig/Emit/MlDsa65Sound.lean` | 446 → 311 (-135) | — → 6.53s | — → 7.65s | Removed duplicated byte/sign pull glue now proved inside `SoundSib.lean`; delegates directly to `sib_fold_from_kout`; pinned `#audit_iacr_theorems`. |
| `Dsig/Crypto/JointP256Opening.lean` *(new)* | 741 | 3.26s | 3.74s | Full algebraic + concrete-security verification of commit `3752663` 3-commitment staggered linked P-256 WHIR opening (`352 KB` joint and legacy split-batch schedules). |
| `Dsig/Emit/P256/EcdsaLinkedSound.lean` *(new)* | 1117 | 10.10s | 12.58s | Full end-to-end composed soundness (`p256EcdsaALinked_sound`) of the deployed `p256_ecdsa_a_linked` descriptor (`3752663`). |

**Umbrella verification:** Full `lake build +Dsig` (all 234 imported modules, 569 jobs, including all new and refactored modules) completed with exit code `0` and zero warnings in any new or modified file.

*(Note: `Dsig/Piop/PiopZkKat.lean` is intentionally omitted from `Dsig.lean` because it depends on `PiopZkKatData.lean`, a generated file emitted on demand by `crates/dsig-piop/tests/piop_zk_verifier_kat.rs`.)*

---

## 3. Actual-Construction Soundness Gaps Closed

### 3.1 `SampleInBall` 2-Block Pull Closure (`lean/Dsig/Emit/MlDsa/SoundSib.lean`)

* **Gap found:** `SoundSib.lean::sib_fold` previously took `hB` (candidate bytes in `st` match the SHAKE256 byte stream) and `hS` (signs in `sp` match the SHAKE256 sign bits) as external hypotheses, leaving the actual emitted `st_b0..7` and `p_sp_sign` LogUp pulls duplicated outside `SoundSib.lean` in `MlDsa65Sound.lean`.
* **Closure:** Moved `packNat`, `packL_eval`, `find_st_ba`, `find_sp_sa`, `st_byte_bit`, `sp_sign_bit`, `st_byte_val`, and `sp_sign_val` directly into `SoundSib.lean` and proved **`sib_fold_from_kout`**: from `Sat DS pub wit` and the 272-byte `kout` bit stream alone, the 2-block `SampleInBall` fold over `s.drop 8` equals `⟨256, sibSeq pub wit tau⟩`.
* **Falsifier:** `sib_omitted_sign_pull_changes_challenge` exhibits two 272-byte streams differing only in sign bit `0` whose first accepted `SampleInBall` step flips coefficient `0` from `1` to `q - 1`, showing that omitting `p_sp_sign` allows challenge forgery.
* **Net cleanup:** `MlDsa65Sound.lean` shrank by 135 LOC (446 → 311) by calling `sib_fold_from_kout` directly.

### 3.2 Commit `3752663` Joint 3-Commitment Linked P-256 Opening (`lean/Dsig/Crypto/JointP256Opening.lean`)

Audited commit `3752663` (`crates/dsig-piop/src/zk.rs`, `crates/dsig-whir/src/pair.rs`, `crates/dsig-whir/src/schedule.rs`, `crates/dsig-realcrypto/src/p256_link.rs`), which compressed the linked P-256 proof to `352 KB` by merging `(batch, psi, rem)` into a single 3-commitment staggered WHIR opening (`PairParams::staggered(21, 19, Some(14))`, `grind = 16`, `merge_g_round = 2`) while retaining the legacy split-batch verifier path (`PairParams::staggered(20, 20, Some(18))`, `merge_g_round = 1`):

* **Algebraic stacking & Schwartz–Zippel soundness:**
  * `mle_stackPoly`, `innerProd_stack`: exact multilinear evaluation of `stack_pair(f, g)` (`pair.rs`) at `(r, x)`.
  * `stack_batch_bad_le_one`, `three_commit_joint_stack_sound`: if any of the 3 committed tables `(A, B, rem)` violates its claimed evaluation, at most `1` stacking challenge (`gamma_ab` or `gamma_rem`) per merge step preserves the combined claim; `unconstrained_third_commit_forges_claim` witnesses forgery if `rem` is dropped.
  * `joint_vs_legacy_mode_disjoint`: structural proof that the `zk.rs:2529-2534` joint-mode tag (`joint_opening_commit.is_some()` vs. legacy `rem_opening.is_some()`) partitions verifier acceptance cleanly with zero cross-mode ambiguity.
  * `joint_three_layout_claims_sound`: lifts 3-layout `BatchedOpening` (`batch` / `psi` / `rem`) into per-layout claim extraction.
* **Concrete `≥ 128`-bit QROM security over deployed `3752663` schedules:**
  * `p256LinkedJoint_checked`, `p256LinkedJoint_terms_le`, `p256LinkedJoint_rbr` (`≤ 2^-264`), **`p256LinkedJoint_qrom128`** (`≤ 2^-128` at `2^64` quantum queries) for `p256LinkedJointSchedule` (`na=21, nb=19, nrem=14, mr=2, k=46, grind=16`).
  * `p256LinkedLegacy_checked`, `p256LinkedLegacy_rbr` (`≤ 2^-264`), **`p256LinkedLegacy_qrom128`** (`≤ 2^-128`) for `p256LinkedLegacySchedule` (`na=20, nb=20, nrem=18, mr=1, k=47, grind=16`).
  * Tightness falsifiers: `p256LinkedJoint_rem_and_G_queries_tight` (dropping 1 query in `rem0` or any shared `G_0..G_3` round fails `staggeredCheck`, while `a0`/`b0` carry intentional `+1`-bit headroom from `build_commit_sched`), `p256LinkedJoint_fails_at_129_bits`, `p256LinkedJoint_fails_as_uniqueDecoding`.
* **Rust-to-Lean concrete parameter cross-check (`crates/dsig-whir/tests/lean_concrete_security.rs`):**
  * Added `staggered_line` and `lean_staggered_p256_lines_match_the_calculator` comparing Rust's live `PairParams::staggered` calculator byte-for-byte against the `#guard_msgs`-pinned `whir-staggered` lines in `JointP256Opening.lean`:
    * `p256_linked_joint`: `regime=JL na=21 nb=19 nrem=14 zk=1 ooda=2 oodb=2 oodr=2 g_ood=1 mr=2 final=8/134 k=46 rbr_sixteenths=4230 a0=5:25:2101696:132:74 b0=3:25:525080:89:128 rem0=3:21:17056:74:52 rounds=3:24:131356:74:1:86,3:23:16420:59:1:171,3:22:4264:52:1:128,2:19:533:51:0:48 grind=16`
    * `p256_linked_legacy`: `regime=JL na=20 nb=20 nrem=18 zk=1 ooda=2 oodb=2 oodr=2 g_ood=1 mr=1 final=8/130 k=47 rbr_sixteenths=4229 a0=4:24:1050816:130:52 b0=4:24:1050816:130:52 rem0=4:21:265040:171:20 rounds=3:23:131352:87:1:74,3:22:33130:73:1:52,3:21:4142:57:1:73,2:20:518:47:0:83 grind=16`

### 3.3 Composed End-to-End Soundness of `p256_ecdsa_a_linked` (`lean/Dsig/Emit/P256/EcdsaLinkedSound.lean`)

* **Gap found:** `p256EcdsaDescriptorALinked` (pinned under TurboSHAKE digest `91bc87e8...` and cached as `p256_ecdsa_a_linked.ir` in commit `3752663`) previously had separate soundness theorems for its standalone ECDSA sub-descriptor (`p256EcdsaAShared_sound`) and standalone Phase-2 link sub-descriptor (`Link.link_sound_r3`), with no Lean theorem proving that `SatEval p256EcdsaDescriptorALinked` jointly enforces both on the *same* 768-bit `(qx, qy, e)` interface via `ifaceCheck` and the committed-interface column layout (`"z0"` preprocessed zeros).
* **Closure:** Proved:
  1. `linkSatEval_of_linked`: projects `SatEval p256EcdsaDescriptorALinked pub w` onto `SatEval (Link.linkDescriptor 3) pub (linkWitOf w)`.
  2. `ecdsaSat_of_linked`: proves unconditional function-level column agreement across all four ECDSA tables (`ec`, `fin`, `key`, `rng`) — including `"z0"`, where `.preprocessedValues "z0" [0, 0]` evaluates to `Fp61.ofNat 0` on every row, matching missing-column lookup on `p256EcdsaDescriptorAShared` — yielding `Sat p256EcdsaDescriptorAShared (linkedPubOf pub w) w`.
  3. `iface_limbs_eq`: proves that `ifaceCheck` enforces exact equality between `link.limb[0..96]` and `key.qx_l0..31[0]`, `key.qy_l0..31[0]`, `fin.e_l0..31[0]`.
  4. **`p256EcdsaALinked_sound`** (apex composed theorem): from `SatEval p256EcdsaDescriptorALinked pub w` and Phase-2 MAC challenges `A` / revealed MACs `M`, derives valid 256-bit bounds `< 2^256`, FIPS 186-5 `ecdsaP256Verify (linkedQx w, linkedQy w) (linkedE w) sigR sigS = true`, bit-valued link masks, `M r = Link.mac (A r) (Link.limbBlock w) (Link.maskOf w r)` for all `r < 3`, and exact 128-bit split identities `limbBlock 2k + 2^128 · limbBlock (2k+1) = {qx, qy, e}`.

---

## 4. Pinned `#audit_iacr_theorems` Verification Results

Every apex theorem below is checked at compile time via `#guard_msgs in #audit_iacr_theorems [...]` (hard-failing on `sorryAx`, `Lean.ofReduceBool`, non-standard axioms, or `P → P` vacuity):

```text
-- Dsig/Crypto/JointP256Opening.lean
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.mle_stackPoly | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.innerProd_stack | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.stack_batch_bad_le_one | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.three_commit_joint_stack_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_vs_legacy_mode_disjoint | axioms: [none] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_three_layout_claims_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_checked | axioms: [propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_terms_le | axioms: [propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rbr | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedLegacy_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rem_and_G_queries_tight | axioms: [propext] | vacuity: clean | named_hyps: [none]

-- Dsig/Emit/P256/EcdsaLinkedSound.lean
[IACR-AUDIT PASS] Dsig.Emit.P256.linkSatEval_of_linked | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.P256.ecdsaSat_of_linked | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.P256.iface_limbs_eq | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.P256.p256EcdsaALinked_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]

-- Dsig/Emit/MlDsa/SoundSib.lean & Dsig/Emit/MlDsa65Sound.lean
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.st_byte_bit | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sp_sign_bit | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.st_byte_val | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sp_sign_val | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sib_fold_from_kout | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.sib_omitted_sign_pull_changes_challenge | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65_sound_witness | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]

-- Dsig/Spine/Batch.lean
[IACR-AUDIT PASS] Dsig.Spine.deployed_binPcs_qrom128_sound | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.deployed_binPcs_classical128_sound | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.infeasible_binPcs_qrom128_from_60 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
```

---

## 5. Rust Verification Cross-Checks

Executed locally against the updated workspace:

* `cargo test -p dsig-whir --test lean_concrete_security`: **3 passed, 0 failed** (`lean_staggered_p256_lines_match_the_calculator`, `lean_pair_lines_match_the_calculator`, `lean_shipped_and_regime_lines_match_the_calculator`).
* `cargo test -p dsig-realcrypto --lib pinned::tests`: **2 passed, 0 failed** (`compiled_circuit_caches_match_validated_descriptors`, `rejects_corrupted_circuit_cache_file`).
* `cargo test -p dsig-realcrypto --test p256_link composed_p256_ecdsa_a_linked_verifies_and_rejects_interface_mismatch`: **1 passed, 0 failed** (18.18s; live end-to-end prove/verify of `p256_ecdsa_a_linked` + rejection of tampered MAC, tampered external commitment, and 1-bit interface mismatch).

---

## 6. Explicit Remaining Assumptions & Open Boundaries

To maintain full transparency against the `notes/theorem-chain.md` bar:

1. **Named literature hypotheses in `JointP256Opening.lean`:** `p256LinkedJoint_qrom128` and `p256LinkedLegacy_qrom128` explicitly take as typed premises `DKT26_Thm5_12_JohnsonLinear_Preprint` (Johnson linear-`n` list-decoding proximity bound, preprint), `StaggeredProofOfWork_RbrTerms_AsAnalysed` (staggered 3-commitment WHIR RBR terms with `grind` bits of PoW), and `StaggeredQromEnvelope` (`[CDHZ25]` QROM Fiat–Shamir envelope). All three are surfaced by `#audit_iacr_theorems` and checked jointly satisfiable (`staggered_hypotheses_consistent`).
2. **Rust-to-Lean verifier refinement:** As documented in `notes/theorem-chain.md`, `dsig-piop::verify_zk` and `dsig-whir::pair::verify_pair_with_rem` are cross-checked against Lean via deterministic KATs and pinned schedule strings rather than mechanically refined from Rust MIR to Lean.
3. **Zero-knowledge composition:** End-to-end distributional HVZK/ZK composition across the full hiding PIOP + staggered WHIR transcript remains open outside the component sumcheck/GKR/masking theorems.
