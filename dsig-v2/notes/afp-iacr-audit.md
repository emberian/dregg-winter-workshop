# AFP-Grade Tactics & IACR Actual-Construction Soundness Audit

Audit and proof-engineering closure over `lean/Dsig/` (`leanprover/lean4:v4.36.0`, zero external dependencies) targeting:

1. A reusable, kernel-checked Lean 4 custom tactic & metaprogramming suite (`lean/Dsig/Tactics/`).
2. Closing real actual-construction soundness gaps against deployed Rust verifiers and pinned circuit descriptors (`SampleInBall` 2-block pulls in ML-DSA-65).

The audit's sections on the `F_p` linked P-256 opening (`JointP256Opening.lean`, `EcdsaLinkedSound.lean`, `p256_ecdsa_a_linked`) were removed when that construction was retired; the passkey's P-256 half is `dsig-sidecar`'s linked proof (`Dsig.Sidecar.P256.p256Sidecar_sound`).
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

**Umbrella verification:** Full `lake build +Dsig` (all 234 imported modules, 569 jobs, including all new and refactored modules) completed with exit code `0` and zero warnings in any new or modified file.

*(Note: `Dsig/Piop/PiopZkKat.lean` is intentionally omitted from `Dsig.lean` because it depends on `PiopZkKatData.lean`, a generated file emitted on demand by `crates/dsig-piop/tests/piop_zk_verifier_kat.rs`.)*

---

## 3. Actual-Construction Soundness Gaps Closed

### 3.1 `SampleInBall` 2-Block Pull Closure (`lean/Dsig/Emit/MlDsa/SoundSib.lean`)

* **Gap found:** `SoundSib.lean::sib_fold` previously took `hB` (candidate bytes in `st` match the SHAKE256 byte stream) and `hS` (signs in `sp` match the SHAKE256 sign bits) as external hypotheses, leaving the actual emitted `st_b0..7` and `p_sp_sign` LogUp pulls duplicated outside `SoundSib.lean` in `MlDsa65Sound.lean`.
* **Closure:** Moved `packNat`, `packL_eval`, `find_st_ba`, `find_sp_sa`, `st_byte_bit`, `sp_sign_bit`, `st_byte_val`, and `sp_sign_val` directly into `SoundSib.lean` and proved **`sib_fold_from_kout`**: from `Sat DS pub wit` and the 272-byte `kout` bit stream alone, the 2-block `SampleInBall` fold over `s.drop 8` equals `⟨256, sibSeq pub wit tau⟩`.
* **Falsifier:** `sib_omitted_sign_pull_changes_challenge` exhibits two 272-byte streams differing only in sign bit `0` whose first accepted `SampleInBall` step flips coefficient `0` from `1` to `q - 1`, showing that omitting `p_sp_sign` allows challenge forgery.
* **Net cleanup:** `MlDsa65Sound.lean` shrank by 135 LOC (446 → 311) by calling `sib_fold_from_kout` directly.

---

## 4. Pinned `#audit_iacr_theorems` Verification Results

Every apex theorem below is checked at compile time via `#guard_msgs in #audit_iacr_theorems [...]` (hard-failing on `sorryAx`, `Lean.ofReduceBool`, non-standard axioms, or `P → P` vacuity):

```text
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
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_qrom128_sound | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_classical128_sound | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.infeasible_binPcs_qrom128_from_60 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [none]
```

---

## 5. Rust Verification Cross-Checks

Executed locally against the updated workspace:

* `cargo test -p dsig-whir --test lean_concrete_security`: **passed** (`lean_pair_lines_match_the_calculator`, `lean_shipped_and_regime_lines_match_the_calculator`).
* `cargo test -p dsig-realcrypto --lib pinned::tests`: **2 passed, 0 failed** (`compiled_circuit_caches_match_validated_descriptors`, `rejects_corrupted_circuit_cache_file`).

---

## 6. Explicit Remaining Assumptions & Open Boundaries

To maintain full transparency against the `notes/theorem-chain.md` bar:

1. **Rust-to-Lean verifier refinement:** As documented in `notes/theorem-chain.md`, `dsig-piop::verify_zk` and `dsig-whir::pair::verify_pair_with_rem` are cross-checked against Lean via deterministic KATs and pinned schedule strings rather than mechanically refined from Rust MIR to Lean.
2. **Zero-knowledge composition:** End-to-end distributional HVZK/ZK composition across the full hiding PIOP + staggered WHIR transcript remains open outside the component sumcheck/GKR/masking theorems.
