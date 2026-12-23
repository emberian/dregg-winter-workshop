-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.ConstructionS

/-!
# Construction S Succinct Block-Opening & Batch-`Void` Proof (`research/srpw/src/succinct.rs`)

Mechanization of the algebraic and soundness obligations underlying the non-zero-knowledge
interleaved-RS / Ligero block-opening and batch-`Void` proof in `research/srpw/src/succinct.rs`:

1. **Exact zero-slack degree-9 range characterization (`degree9Poly_eq_zero_iff`, `degree9_range_iff`):**
   - Over any integral domain (`LawfulIntegralDomain R`),
     `P_9(v) = v * (v^2 - 1) * (v^2 - 4) * (v^2 - 9) * (v^2 - 16) = 0 ↔ v ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`.
   - Over any prime field `ℤ_q` with `q > 9` (including all Construction S primes
     `33,550,337`, `67,104,769`, `134,176,769`), `poly9Mod q v = 0` holds for `v < q` iff
     `v ∈ {q - 4, q - 3, q - 2, q - 1, 0, 1, 2, 3, 4}`, all 9 residues are pairwise distinct,
     and `v = 5` / `v = q - 5` are rejected.
   - Exact base-9 Voronoi decomposition soundness (`base9Range_sound`), showing signed digits in
     `[-4, 4]` with cap constraint `d_cap - d_a = is_narrow` prove exact membership in `[0, U]`
     with zero wraparound modulo `q`.

2. **False-`Void` impossibility (`compress1_exact_recovery`, `succinct_void_never_convicts_valid`):**
   - For any odd prime modulus `q = 4 * M + 1` (`M ≥ 1`), `compress_1` recovers every wrap bit
     `b ∈ {0, 1}` deterministically whenever the wrap noise satisfies `-(M - 1) ≤ err ≤ M`
     (in particular `|err| < q / 4`).
   - Whenever a ciphertext `ct` is produced by deterministic encryption of a degree-`< t` `tape`
     polynomial under authentic public keys `u_1..u_N` within the `< q / 4` wrap noise bound,
     every `t`-subset `S` of authentic short keys reconstructs that unique `tape` identically
     and matches `ct` on all `N` seats, making every `VoidRefutationWitness` unsatisfiable.

3. **Exact rational proximity-column and stage-1 soundness `< 2^-128`
   (`rate32_query_soundness_lt_2_neg_128`, `succinct_tiers_soundness_lt_2_neg_128`):**
   - For the deployed rate-`1/32` parameter family `(N_code = 32 * ell, ell, Q_col = 134)`,
     the unique-decoding passing ceiling satisfies `passingCols (32 * ell) ell * 64 = 33 * (32 * ell)`,
     and `33^134 * 2^128 < 64^134`, giving exact rational query soundness
     `(P / N_code)^134 < 2^-128` for every even `ell ≥ 2` and all four tiers
     `(32768, 1024, 134)`, `(65536, 2048, 134)`, `(131072, 4096, 134)`, `(262144, 8192, 134)`,
     together with stage-1 `GF(q^6)` challenge soundness `N_code * 2^128 < q^6`.
   - Sharpness `#tooth` falsifier: `Q_col = 133` violates `2^-128` (`33^133 * 2^128 > 64^133`).

4. **Exact Voronoi intervals and in-proof wrap equations (`compress1_interval_exact`,
   `reconcile_interval_exact`, `rom_compact_wrap_equation_pins_seed`, `ramp_wrap_equation_pins_bit`):**
   - `compress1Interval` and `reconcileInterval` mirror `compress1_interval` and `reconcile_interval`
     of `research/srpw/src/succinct.rs`. For `q = 4 * M + 1` (`compress_1`) and `q = 32 * k + 1`
     (`reconcileOpenB2C1`), a canonical residue decodes to the claimed bit / 2-bit seed chunk if and
     only if it lies in the cyclic interval `[start, start + width - is_narrow]`. The intervals of
     one hint abut and their sizes sum to `q` (`reconcileInterval_partition`, checked on the three
     deployed primes by `reconcileInterval_partition_deployed`), so every residue is provable for
     exactly one seed (`rom_compact_evidence_seed_exists`, `rom_compact_evidence_seed_unique`).
   - Digits in `[-4, 4]`, the cap equation and the wrap equation modulo `q` force the receiver's
     decoding to equal the claimed value: the digit sum never reaches `q`, so nothing wraps.
   - `#tooth` falsifiers: the interval ends are sharp to one residue and the cap equation is needed
     (`tooth_rom_compact_boundary_residue_decodes_neighbour`); the digit system needs
     `q ≡ 1 (mod 32)` (`tooth_base9_cap_overshoots_when_q_not_1_mod_32`).

5. **False-`Void` impossibility for `Mode::RomCompact` (`rom_compact_void_never_convicts_valid`):**
   - `RomCompactModel` describes the `(B = 2, C = 1)` reconciliation wrap: hint bits on the wire,
     seed chunks extracted by `reconcileSeal`, shares masked by a random-oracle value of the seeds.
     Its one assumption is the per-coordinate noise bound `16 * |e| ≤ q - 7`.
   - From `reconcile_B2_C1_exact_recovery`, every authentic key reconciles the sender's seeds
     (`rom_compact_seed_recovery`) and decrypts its share (`rom_compact_decrypt_seat`), so the model
     is a `DetEncModel` with a proved `decrypt_within_bound`, every `t`-subset reconstructs the tape
     and no `VoidRefutationWitness` exists.
   - Concrete `Fp61` instance at `q = 33,550,337` with noise at `±emax`
     (`rom_compact_void_fp61_witness`); at `emax + 1` seed recovery, decryption and reconstruction
     fail (`tooth_rom_compact_noise_bound_is_load_bearing`,
     `rom_compact_out_of_bound_key_breaks_reconstruction`).
-/

namespace PanZk.Bushel.SuccinctOpening

set_option autoImplicit false

open Dsig.Piop
open CommRingOps
open PanZk.Bushel.ConstructionS

/-! ## 1. Exact Degree-9 Range Polynomial (`∏_{b=-4}^4 (v - b) = 0 ↔ v ∈ [-4..4]`) -/

/-- Ring literal aliases for `2, 3, 4, 9, 16`. -/
def rTwo {R : Type} [CommRingOps R] : R := add one one
def rThree {R : Type} [CommRingOps R] : R := add rTwo one
def rFour {R : Type} [CommRingOps R] : R := add rThree one
def rNine {R : Type} [CommRingOps R] : R := mul rThree rThree
def rSixteen {R : Type} [CommRingOps R] : R := mul rFour rFour

/-- Difference-of-squares identity `v^2 - c^2 = (v - c) * (v + c)` in any `LawfulCommRing`. -/
theorem sq_sub_sq {R : Type} [LawfulCommRing R] (v c : R) :
    sub (mul v v) (mul c c) = mul (sub v c) (add v c) := by
  rw [LawfulCommRing.left_distrib (sub v c) v c,
      LawfulCommRing.sub_mul v c v,
      LawfulCommRing.sub_mul v c c,
      LawfulCommRing.mul_comm c v,
      LawfulCommRing.sub_eq_add_neg (mul v v) (mul v c),
      LawfulCommRing.sub_eq_add_neg (mul v c) (mul c c),
      LawfulCommRing.add_assoc (mul v v) (neg (mul v c)) (add (mul v c) (neg (mul c c))),
      ← LawfulCommRing.add_assoc (neg (mul v c)) (mul v c) (neg (mul c c)),
      LawfulCommRing.add_left_neg (mul v c),
      LawfulCommRing.zero_add,
      ← LawfulCommRing.sub_eq_add_neg]

/-- The exact degree-9 range polynomial evaluated in `src/succinct.rs::poly9`:
`P_9(v) = v * ((v^2 - 1) * (v^2 - 4)) * ((v^2 - 9) * (v^2 - 16))`. -/
def degree9Poly {R : Type} [CommRingOps R] (v : R) : R :=
  let v2 := mul v v
  let p12 := mul (sub v2 one) (sub v2 rFour)
  let p34 := mul (sub v2 rNine) (sub v2 rSixteen)
  mul v (mul p12 p34)

/-- Complete linear factorization `P_9(v) = ∏_{b ∈ [-4..4]} (v - b)` in any `LawfulCommRing`. -/
def degree9Factored {R : Type} [CommRingOps R] (v : R) : R :=
  mul v
    (mul
      (mul (mul (sub v one) (add v one)) (mul (sub v rTwo) (add v rTwo)))
      (mul (mul (sub v rThree) (add v rThree)) (mul (sub v rFour) (add v rFour))))

theorem rTwo_mul_rTwo {R : Type} [LawfulCommRing R] : mul (rTwo : R) rTwo = rFour := by
  unfold rFour rThree rTwo
  rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_one, ← LawfulCommRing.add_assoc]

theorem degree9Poly_eq_factored {R : Type} [LawfulCommRing R] (v : R) :
    degree9Poly v = degree9Factored v := by
  dsimp only [degree9Poly, degree9Factored, rNine, rSixteen]
  have h1 : sub (mul v v) one = mul (sub v one) (add v one) := by
    rw [← LawfulCommRing.mul_one (one : R), sq_sub_sq v one, LawfulCommRing.mul_one]
  have h2 : sub (mul v v) rFour = mul (sub v rTwo) (add v rTwo) := by
    rw [← rTwo_mul_rTwo, sq_sub_sq v rTwo]
  rw [h1, h2, sq_sub_sq v rThree, sq_sub_sq v rFour]

private theorem add_eq_zero_iff_eq_neg {R : Type} [LawfulCommRing R] (v c : R) :
    add v c = zero ↔ v = neg c := by
  constructor
  · intro h
    have h1 := congrArg (fun z => add z (neg c)) h
    rw [LawfulCommRing.add_assoc, LawfulCommRing.add_right_neg,
        LawfulCommRing.add_zero, LawfulCommRing.zero_add] at h1
    exact h1
  · intro h
    rw [h, LawfulCommRing.add_left_neg]

/-- **Integral-domain degree-9 range characterization**:
Over any `LawfulIntegralDomain R`, `degree9Poly v = 0` iff `v ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`. -/
theorem degree9Poly_eq_zero_iff {R : Type} [LawfulIntegralDomain R] (v : R) :
    degree9Poly v = zero ↔
      v = neg rFour ∨ v = neg rThree ∨ v = neg rTwo ∨ v = neg one ∨
      v = zero ∨ v = one ∨ v = rTwo ∨ v = rThree ∨ v = rFour := by
  rw [degree9Poly_eq_factored]
  dsimp only [degree9Factored]
  simp only [LawfulIntegralDomain.mul_eq_zero_iff, LawfulIntegralDomain.sub_eq_zero_iff,
    add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rcases h with h0 | ((h1 | h2) | (h3 | h4))
    · exact .inr (.inr (.inr (.inr (.inl h0))))
    · rcases h1 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
      · exact .inr (.inr (.inr (.inl hm)))
    · rcases h2 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
      · exact .inr (.inr (.inl hm))
    · rcases h3 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
      · exact .inr (.inl hm)
    · rcases h4 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
      · exact .inl hm
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inl (.inr (.inr h)))
    · exact .inr (.inl (.inl (.inr h)))
    · exact .inl h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))

/-- Canonical modular evaluation of `P_9(v) = ∏_{b = -4}^4 (v - b) mod q` over `ℤ_q` (`v < q`). -/
def poly9Mod (q v : Nat) : Nat :=
  let v2 := (v * v) % q
  let t1 := (v2 + q - 1 % q) % q
  let t2 := (v2 + q - 4 % q) % q
  let t3 := (v2 + q - 9 % q) % q
  let t4 := (v2 + q - 16 % q) % q
  (v * (((t1 * t2) % q) * ((t3 * t4) % q) % q)) % q

private theorem nat_sub_mod_eq_zero_iff {q a b : Nat} (ha : a < q) (hb : b < q) :
    (a + q - b) % q = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases hab : b ≤ a
    · have h1 : a + q - b = (a - b) + q := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - b < q)] at h
      omega
    · have hlt : a + q - b < q := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
  · intro h
    subst h
    rw [Nat.add_sub_cancel_left, Nat.mod_self]

private theorem sq_mod_eq_iff_prime {q v c : Nat} (hq : 9 < q)
    (hprime : ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b)
    (hv : v < q) (hc : c ≤ 4) (hc_pos : 0 < c) :
    ((v * v) % q + q - (c * c) % q) % q = 0 ↔ v = c ∨ v = q - c := by
  have hcong : ((v * v) % q + q - (c * c) % q) % q = 0 ↔ q ∣ (v + c) * (v + q - c) := by
    have hmul_eq : (v + c) * (v + q - c) + c * c = v * v + q * (v + c) := by
      have hle : c ≤ v + q := by omega
      have h1 : (v + c) * (v + q - c) + (v + c) * c = (v + c) * (v + q) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h2 : (v + c) * (v + q) = v * v + q * (v + c) + v * c := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm c v,
            Nat.mul_comm v q, Nat.mul_comm c q, Nat.mul_add q v c]
        omega
      have h3 : (v + c) * c = v * c + c * c := Nat.add_mul v c c
      omega
    have hmod_lhs : ((v * v) % q + q - (c * c) % q) % q = 0 ↔ (v * v) % q = (c * c) % q :=
      nat_sub_mod_eq_zero_iff (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [hmod_lhs]
    constructor
    · intro hmod
      have hm1 := congrArg (· % q) hmul_eq
      rw [Nat.add_mod, Nat.add_mod (v * v), Nat.mul_mod_right, Nat.add_zero,
          Nat.mod_mod, hmod] at hm1
      have hzero : ((v + c) * (v + q - c)) % q = 0 := by
        have hr : ((v + c) * (v + q - c)) % q < q := Nat.mod_lt _ (by omega)
        have hs : (c * c) % q < q := Nat.mod_lt _ (by omega)
        by_cases hrs : ((v + c) * (v + q - c)) % q + (c * c) % q < q
        · rw [Nat.mod_eq_of_lt hrs] at hm1; omega
        · have hsub : (((v + c) * (v + q - c)) % q + (c * c) % q) % q =
              ((v + c) * (v + q - c)) % q + (c * c) % q - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hm1; omega
      exact Nat.dvd_of_mod_eq_zero hzero
    · intro hdvd
      have hm1 := congrArg (· % q) hmul_eq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod,
          Nat.add_mod (v * v), Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hm1
      exact hm1.symm
  rw [hcong]
  constructor
  · intro hdvd
    rcases hprime _ _ hdvd with h1 | h2
    · right
      obtain ⟨k, hk⟩ := h1
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ m =>
          cases m with
          | zero => rfl
          | succ n =>
            have hge : 2 * q ≤ q * (n + 1 + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            omega
      rw [hk1, Nat.mul_one] at hk
      omega
    · left
      obtain ⟨k, hk⟩ := h2
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ m =>
          cases m with
          | zero => rfl
          | succ n =>
            have hge : 2 * q ≤ q * (n + 1 + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            omega
      rw [hk1, Nat.mul_one] at hk
      omega
  · intro h
    rcases h with rfl | rfl
    · refine ⟨v + v, ?_⟩
      have hsub : v + q - v = q := by omega
      rw [hsub, Nat.mul_comm]
    · refine ⟨q - c + q - c, ?_⟩
      have hadd : q - c + c = q := by omega
      rw [hadd]

/-- **Obligation 1 (`degree9_range_iff`):**
Over any prime modulus `q > 9` (represented canonically on `ZMod q = {0, ..., q - 1}`),
the degree-9 range polynomial `∏_{b ∈ [-4..4]} (v - b) ≡ 0 (mod q)` holds if and only if
`v ∈ {q - 4, q - 3, q - 2, q - 1, 0, 1, 2, 3, 4}` (the exact canonical residues of `{-4..4}`). -/
theorem degree9_range_iff {q v : Nat} (hq : 9 < q)
    (hprime : ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b) (hv : v < q) :
    poly9Mod q v = 0 ↔
      v = q - 4 ∨ v = q - 3 ∨ v = q - 2 ∨ v = q - 1 ∨
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
  dsimp only [poly9Mod]
  have hmod_mul_zero : ∀ a b : Nat, (a * b) % q = 0 ↔ a % q = 0 ∨ b % q = 0 := by
    intro a b
    constructor
    · intro h
      have hdvd := Nat.dvd_of_mod_eq_zero h
      rcases hprime a b hdvd with ha | hb
      · exact .inl (Nat.mod_eq_zero_of_dvd ha)
      · exact .inr (Nat.mod_eq_zero_of_dvd hb)
    · intro h
      rw [Nat.mul_mod]
      rcases h with ha | hb
      · rw [ha, Nat.zero_mul, Nat.zero_mod]
      · rw [hb, Nat.mul_zero, Nat.zero_mod]
  rw [hmod_mul_zero, Nat.mod_mod, hmod_mul_zero, Nat.mod_mod, Nat.mod_mod,
      hmod_mul_zero, hmod_mul_zero]
  simp only [Nat.mod_mod]
  rw [Nat.mod_eq_of_lt hv]
  have h1 : ((v * v) % q + q - 1 % q) % q = 0 ↔ v = 1 ∨ v = q - 1 :=
    sq_mod_eq_iff_prime (c := 1) hq hprime hv (by decide) (by decide)
  have h2 : ((v * v) % q + q - 4 % q) % q = 0 ↔ v = 2 ∨ v = q - 2 :=
    sq_mod_eq_iff_prime (c := 2) hq hprime hv (by decide) (by decide)
  have h3 : ((v * v) % q + q - 9 % q) % q = 0 ↔ v = 3 ∨ v = q - 3 :=
    sq_mod_eq_iff_prime (c := 3) hq hprime hv (by decide) (by decide)
  have h4 : ((v * v) % q + q - 16 % q) % q = 0 ↔ v = 4 ∨ v = q - 4 :=
    sq_mod_eq_iff_prime (c := 4) hq hprime hv (by decide) (by decide)
  rw [h1, h2, h3, h4]
  constructor
  · intro h
    rcases h with h0 | ((h1 | h2) | (h3 | h4))
    · exact .inr (.inr (.inr (.inr (.inl h0))))
    · rcases h1 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
      · exact .inr (.inr (.inr (.inl hm)))
    · rcases h2 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
      · exact .inr (.inr (.inl hm))
    · rcases h3 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
      · exact .inr (.inl hm)
    · rcases h4 with hp | hm
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
      · exact .inl hm
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inl (.inr (.inr h)))
    · exact .inr (.inl (.inl (.inr h)))
    · exact .inl h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))

/-- For every `q > 9`, the 9 canonical residues `{q - 4, ..., q - 1, 0, 1, 2, 3, 4}` are pairwise
distinct and exclude `5` and `q - 5`. -/
theorem degree9_residues_distinct_and_reject_5 {q : Nat} (hq : 9 < q) :
    let rs := [q - 4, q - 3, q - 2, q - 1, 0, 1, 2, 3, 4]
    rs.Nodup ∧ 5 ∉ rs ∧ (q - 5) ∉ rs := by
  dsimp only
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or]
  refine ⟨?_, ?_, ?_⟩ <;> repeat' apply And.intro
  all_goals omega

/-- All three Construction S NTT primes accept `{-4..4}` and reject `±5` under `poly9Mod`. -/
theorem srpw_primes_degree9_check :
    let qs := [33550337, 67104769, 134176769]
    qs.all (fun q =>
      [q - 4, q - 3, q - 2, q - 1, 0, 1, 2, 3, 4].all (fun v => poly9Mod q v == 0) &&
      poly9Mod q 5 != 0 && poly9Mod q (q - 5) != 0) = true := by
  decide

/-- **Falsifier (`#tooth`):** Over a composite modulus (`q = 15 > 9`, violating primality),
out-of-range value `v = 5 ∉ {11, 12, 13, 14, 0, 1, 2, 3, 4}` satisfies `poly9Mod 15 5 = 0`
because `5 * (25 - 1) * (25 - 4) = 5 * 24 * 21 ≡ 0 (mod 15)`, breaking zero-slack soundness. -/
#tooth tooth_composite_modulus_admits_norm5_poly9 :
    poly9Mod 15 5 = 0 ∧ 5 ∉ [15 - 4, 15 - 3, 15 - 2, 15 - 1, 0, 1, 2, 3, 4] := by
  decide

/-! ### 1B. Exact Base-9 Voronoi Range Decomposition Soundness -/

/-- Weighted sum of shifted digits `∑ w_k * (d_k + 4)` for `d_k ∈ [-4, 4]`. -/
def base9Eval (weights : List Nat) (digits : List Int) : Nat :=
  (weights.zip digits).foldl (fun acc (w, d) => acc + w * (d + 4).toNat) 0

private theorem foldl_base9_bound :
    ∀ (pairs : List (Nat × Int)) (init : Nat),
      (∀ p ∈ pairs, -4 ≤ p.2 ∧ p.2 ≤ 4) →
      pairs.foldl (fun acc (w, d) => acc + w * (d + 4).toNat) init ≤
        init + 8 * (pairs.map Prod.fst).sum
  | [], init, _ => by simp
  | (w, d) :: rest, init, h => by
    have hd := h (w, d) List.mem_cons_self
    have hrest := foldl_base9_bound rest (init + w * (d + 4).toNat)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hdigit : (d + 4).toNat ≤ 8 := by omega
    have hmul : w * (d + 4).toNat ≤ 8 * w := by
      rw [Nat.mul_comm 8 w]
      exact Nat.mul_le_mul_left w hdigit
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hdist : 8 * (w + (rest.map Prod.fst).sum) = 8 * w + 8 * (rest.map Prod.fst).sum :=
      Nat.mul_add 8 w _
    calc rest.foldl (fun acc (w, d) => acc + w * (d + 4).toNat) (init + w * (d + 4).toNat)
        ≤ (init + w * (d + 4).toNat) + 8 * (rest.map Prod.fst).sum := hrest
      _ ≤ (init + 8 * w) + 8 * (rest.map Prod.fst).sum :=
          Nat.add_le_add_right (Nat.add_le_add_left hmul init) _
      _ = init + (8 * w + 8 * (rest.map Prod.fst).sum) := Nat.add_assoc _ _ _
      _ = init + 8 * (w + (rest.map Prod.fst).sum) := by rw [← hdist]

/-- **Base-9 unified Voronoi interval soundness (`base9Range_sound`):**
If every witness digit `d_k, d_a, d_cap` satisfies `-4 ≤ d ≤ 4` (enforced by `degree9_range_iff`)
and `d_cap - d_a = is_narrow` (`is_narrow ∈ {0, 1}`), then
`x = base9Eval weights digits + (d_a + 4).toNat` satisfies the exact integer bound
`x ≤ 8 * weights.sum + 8 - is_narrow` (no overflow modulo `q` whenever `U < q`). -/
theorem base9Range_sound (weights : List Nat) (digits : List Int) (d_a d_cap : Int) (is_narrow : Nat)
    (hlen : digits.length = weights.length)
    (hdig : ∀ d ∈ digits, -4 ≤ d ∧ d ≤ 4)
    (hda : -4 ≤ d_a ∧ d_a ≤ 4) (hdcap : -4 ≤ d_cap ∧ d_cap ≤ 4)
    (hcap : d_cap - d_a = (is_narrow : Int)) (hnar : is_narrow ≤ 1) :
    base9Eval weights digits + (d_a + 4).toNat ≤ 8 * weights.sum + 8 - is_narrow := by
  have hzip_fst : (weights.zip digits).map Prod.fst = weights := by
    clear hdig
    induction weights generalizing digits with
    | nil => cases digits <;> rfl
    | cons w ws ih =>
      cases digits with
      | nil => simp at hlen
      | cons d ds => simp [ih ds (Nat.succ.inj hlen)]
  have hzip_in : ∀ p ∈ weights.zip digits, -4 ≤ p.2 ∧ p.2 ≤ 4 := by
    intro p hp
    exact hdig p.2 (List.of_mem_zip hp).2
  have hb := foldl_base9_bound (weights.zip digits) 0 hzip_in
  rw [hzip_fst, Nat.zero_add] at hb
  change base9Eval weights digits ≤ 8 * weights.sum at hb
  have hda_bound : (d_a + 4).toNat ≤ 8 - is_narrow := by
    have _ := hda.1
    omega
  omega

/-! ## 2. Exact `compress_1` Recovery & False-`Void` Impossibility (`succinct_void_never_convicts_valid`) -/

/-- Exact 1-bit compression matching `research/srpw/src/wire.rs::compress(x, q, 1)`. -/
def compress1 (q : Nat) (x : Int) : Nat :=
  let r : Nat := (x % (q : Int)).toNat
  ((2 * r + q / 2) / q) % 2

/-- **Deterministic `< q / 4` wrap-bit recovery (`compress1_exact_recovery`):**
For any prime modulus `q = 4 * M + 1` (`M ≥ 1`), any transmitted bit `b ∈ {0, 1}`, and any signed
wrap noise `err : Int` with `-(M - 1 : Int) ≤ err ∧ err ≤ (M : Int)` (in particular every
`|err| < M`, strictly inside `< q / 4`), decoding `compress1 q ((2 * M * b : Int) + err)` recovers
`b` with probability `1`. -/
theorem compress1_exact_recovery {M b : Nat} {err : Int}
    (hM : 1 ≤ M) (hb : b = 0 ∨ b = 1)
    (hlo : -((M - 1 : Nat) : Int) ≤ err) (hhi : err ≤ (M : Int)) :
    compress1 (4 * M + 1) (((2 * M * b : Nat) : Int) + err) = b := by
  dsimp only [compress1]
  have hhalf : (4 * M + 1) / 2 = 2 * M := by omega
  rw [hhalf]
  rcases hb with rfl | rfl
  · simp only [Nat.mul_zero, Int.natCast_zero, Int.zero_add]
    by_cases herr : 0 ≤ err
    · have hmod : err % ((4 * M + 1 : Nat) : Int) = err := Int.emod_eq_of_lt herr (by omega)
      rw [hmod]
      have hnum : 2 * err.toNat + 2 * M < 4 * M + 1 := by omega
      rw [Nat.div_eq_zero_iff.mpr (.inr hnum)]
    · have hadd : (err + ((4 * M + 1 : Nat) : Int)) % ((4 * M + 1 : Nat) : Int) =
          err + ((4 * M + 1 : Nat) : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      have hmod : err % ((4 * M + 1 : Nat) : Int) = err + ((4 * M + 1 : Nat) : Int) := by
        rw [← Int.add_emod_right, hadd]
      rw [hmod]
      have hr_lo : 3 * M + 2 ≤ (err + ((4 * M + 1 : Nat) : Int)).toNat := by omega
      have hr_hi : (err + ((4 * M + 1 : Nat) : Int)).toNat ≤ 4 * M := by omega
      have hdiv : (2 * (err + ((4 * M + 1 : Nat) : Int)).toNat + 2 * M) / (4 * M + 1) = 2 := by
        apply Nat.le_antisymm
        · have : 2 * (err + ((4 * M + 1 : Nat) : Int)).toNat + 2 * M < 3 * (4 * M + 1) := by omega
          have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * M + 1)).mpr this
          omega
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * M + 1)).mpr (by omega)
      rw [hdiv]
  · simp only [Nat.mul_one]
    have hnonneg : 0 ≤ ((2 * M : Nat) : Int) + err := by omega
    have hlt_q : ((2 * M : Nat) : Int) + err < ((4 * M + 1 : Nat) : Int) := by omega
    rw [Int.emod_eq_of_lt hnonneg hlt_q]
    have hr_lo : M + 1 ≤ (((2 * M : Nat) : Int) + err).toNat := by omega
    have hr_hi : (((2 * M : Nat) : Int) + err).toNat ≤ 3 * M := by omega
    have hdiv : (2 * (((2 * M : Nat) : Int) + err).toNat + 2 * M) / (4 * M + 1) = 1 := by
      apply Nat.le_antisymm
      · have : 2 * (((2 * M : Nat) : Int) + err).toNat + 2 * M < 2 * (4 * M + 1) := by omega
        have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * M + 1)).mpr this
        omega
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * M + 1)).mpr (by omega)
    rw [hdiv]

/-- Abstract deterministic block-ciphertext model over a share field `F` (e.g. `GF(2^16)` or `Fp61`)
and committee abscissas `memberPts` (`|memberPts| = N`, pairwise distinct):
- `detEncrypt` deterministically maps a degree-`< t` `tape` (`tape.coeffs.length = t`) to a
  ciphertext `ct` whose `N` seat wraps encode the `N` evaluations `tape.eval α_i`.
- Under any authentic short key `(z_i, z'_i)` (`A^T z_i + z'_i = u_i`, `‖z_i‖_∞, ‖z'_i‖_∞ ≤ 4`),
  decrypting seat `i` of `detEncrypt tape` incurs wrap noise within the `< q / 4` bound and
  therefore recovers the exact share `tape.eval α_i`. -/
structure DetEncModel (F Key Ct : Type) [CommRingOps F] where
  memberPts : List F
  memberPts_nodup : memberPts.Nodup
  t : Nat
  isAuthenticShortKey : Nat → Key → Prop
  detEncrypt : UniPoly F → Ct
  decryptSeat : Ct → Nat → Key → F
  /-- Soundness of `< q / 4` wrap decryption (lifted from `compress1_exact_recovery` /
  `reconcile_B2_C1_exact_recovery` across all bits of seat `i`'s share):
  for any valid degree-`< t` tape and any authentic short key of seat `i < N`,
  decrypting `detEncrypt tape` at seat `i` recovers `tape.eval (memberPts[i])`. -/
  decrypt_within_bound :
    ∀ (tape : UniPoly F) (i : Nat) (k : Key) (hi : i < memberPts.length),
      tape.coeffs.length = t →
      isAuthenticShortKey i k →
      decryptSeat (detEncrypt tape) i k = tape.eval (memberPts[i]'hi)

/-- Reconstruct the unique candidate `tape` polynomial of length `t` from a `t`-subset of
`(seatIndex, key)` pairs using exact Newton interpolation over `F`. -/
def reconstructTape {F Key Ct : Type} [LawfulField F]
    (M : DetEncModel F Key Ct) (ct : Ct) (subset : List (Nat × Key)) : UniPoly F :=
  let pairs : List (F × F) := subset.filterMap fun (i, k) =>
    match M.memberPts[i]? with
    | some α => some (α, M.decryptSeat ct i k)
    | none => none
  newtonInterp pairs

/-- A succinct `Void` refutation witness for ciphertext `ct`:
`t` pairwise-distinct authentic seats `S` (`|S| = t`, each `< N` with an authentic short key)
whose uniquely reconstructed degree-`< t` `tape_cand` **fails** deterministic re-encryption
(`M.detEncrypt tape_cand ≠ ct`). -/
structure VoidRefutationWitness {F Key Ct : Type} [LawfulField F]
    (M : DetEncModel F Key Ct) (ct : Ct) where
  subset : List (Nat × Key)
  card_eq : subset.length = M.t
  seats_nodup : (subset.map Prod.fst).Nodup
  seats_authentic : ∀ p ∈ subset, p.1 < M.memberPts.length ∧ M.isAuthenticShortKey p.1 p.2
  reencrypt_mismatch : M.detEncrypt (reconstructTape M ct subset) ≠ ct

private theorem filterMap_subset_eq {F Key Ct : Type} [CommRingOps F]
    (M : DetEncModel F Key Ct) (tape : UniPoly F) (ht : tape.coeffs.length = M.t) :
    ∀ (sub : List (Nat × Key)),
      (∀ p ∈ sub, p.1 < M.memberPts.length ∧ M.isAuthenticShortKey p.1 p.2) →
      (sub.filterMap fun (i, k) =>
        match M.memberPts[i]? with
        | some α => some (α, M.decryptSeat (M.detEncrypt tape) i k)
        | none => none) =
      (sub.filterMap fun p => M.memberPts[p.1]?).map (fun α => (α, tape.eval α))
  | [], _ => rfl
  | (i, k) :: rest, hauth => by
    have hi_k := hauth (i, k) List.mem_cons_self
    have hi : i < M.memberPts.length := hi_k.1
    have hget : M.memberPts[i]? = some (M.memberPts[i]'hi) := List.getElem?_eq_getElem hi
    have hdec := M.decrypt_within_bound tape i k hi ht hi_k.2
    simp only [List.filterMap_cons, hget, List.map_cons, hdec]
    exact congrArg (List.cons _)
      (filterMap_subset_eq M tape ht rest (fun p hp => hauth p (List.mem_cons_of_mem _ hp)))

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hmem : (x :: xs)[j' + 1]'hj ∈ xs := List.getElem_mem _
        rw [← heq] at hmem
        exact hnd.1 hmem
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hmem : (x :: xs)[i' + 1]'hi ∈ xs := List.getElem_mem _
        rw [heq] at hmem
        exact hnd.1 hmem
      | succ j' =>
        exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) heq)

private theorem openedPts_props {F Key : Type} {pts : List F} (hnd_pts : pts.Nodup) :
    ∀ {sub : List (Nat × Key)},
      (∀ p ∈ sub, p.1 < pts.length) →
      (sub.map Prod.fst).Nodup →
      let xs := sub.filterMap fun p => pts[p.1]?
      xs.length = sub.length ∧ xs.Nodup
  | [], _, _ => ⟨rfl, List.Pairwise.nil⟩
  | (i, k) :: rest, hlt, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hi : i < pts.length := hlt (i, k) List.mem_cons_self
    have hget : pts[i]? = some (pts[i]'hi) := List.getElem?_eq_getElem hi
    obtain ⟨hlen_r, hnd_r⟩ :=
      openedPts_props hnd_pts (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) hnd.2
    simp only [List.filterMap_cons, hget, List.length_cons, List.nodup_cons]
    refine ⟨congrArg Nat.succ hlen_r, ?_, hnd_r⟩
    intro hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨p, hp_mem, hp_get⟩ := hmem
    have hp_lt : p.1 < pts.length := hlt p (List.mem_cons_of_mem _ hp_mem)
    rw [List.getElem?_eq_getElem hp_lt] at hp_get
    have heq_elem : pts[p.1]'hp_lt = pts[i]'hi := Option.some.inj hp_get
    have heq_idx : p.1 = i := nodup_getElem_inj hnd_pts hp_lt hi heq_elem
    exact hnd.1 (heq_idx ▸ List.mem_map.mpr ⟨p, hp_mem, rfl⟩)

/-- **Unique tape reconstruction across all `C(N, t)` authentic `t`-subsets:**
Every `t`-subset `S` of authentic short keys reconstructs `tape` identically on `M.detEncrypt tape`. -/
theorem reconstructTape_valid_eq {F Key Ct : Type} [LawfulField F] [DecidableEq F]
    (M : DetEncModel F Key Ct) (tape : UniPoly F) (ht : tape.coeffs.length = M.t)
    (subset : List (Nat × Key)) (hcard : subset.length = M.t)
    (hnd : (subset.map Prod.fst).Nodup)
    (hauth : ∀ p ∈ subset, p.1 < M.memberPts.length ∧ M.isAuthenticShortKey p.1 p.2) :
    reconstructTape M (M.detEncrypt tape) subset = tape := by
  unfold reconstructTape
  rw [filterMap_subset_eq M tape ht subset hauth]
  obtain ⟨hlen_xs, hnd_xs⟩ :=
    openedPts_props M.memberPts_nodup (fun p hp => (hauth p hp).1) hnd
  have hlen : tape.coeffs.length = (subset.filterMap fun p => M.memberPts[p.1]?).length := by
    rw [ht, ← hcard, hlen_xs]
  exact newtonInterp_eval_self tape _ hnd_xs hlen

/-- **Obligation 2 (`succinct_void_never_convicts_valid`):**
When `ct = M.detEncrypt tape` is produced by deterministic encryption of a degree-`< t` `tape`
under authentic `u_1..u_N` within the `< q / 4` wrap noise bound, EVERY `t`-subset `S` of authentic
short keys reconstructs that unique `tape` and matches `ct` identically across all `N` seats, so
**no `VoidRefutationWitness` can exist** (`VoidRefutationWitness M (M.detEncrypt tape) → False`). -/
theorem succinct_void_never_convicts_valid {F Key Ct : Type} [LawfulField F] [DecidableEq F]
    (M : DetEncModel F Key Ct) (tape : UniPoly F) (ht : tape.coeffs.length = M.t) :
    VoidRefutationWitness M (M.detEncrypt tape) → False := by
  intro w
  have hrec := reconstructTape_valid_eq M tape ht w.subset w.card_eq w.seats_nodup w.seats_authentic
  exact w.reencrypt_mismatch (congrArg M.detEncrypt hrec)

/-- **Concrete non-vacuous `Fp61` witness of `succinct_void_never_convicts_valid`:**
For `N = 4`, `t = 3`, authentic keys `k_i = i`, `detEncrypt P = [P(1), P(2), P(3), P(4)]`,
and concrete `tape = 5 + 7 X + 11 X^2`, two distinct `3`-subsets `{0, 1, 2}` and `{1, 2, 3}`
both reconstruct `tape` identically and no `VoidRefutationWitness` exists. -/
theorem succinct_void_fp61_witness :
    let pts : List Fp61 := [Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 3, Fp61.ofNat 4]
    let M : DetEncModel Fp61 Nat (List Fp61) := {
      memberPts := pts
      memberPts_nodup := by decide
      t := 3
      isAuthenticShortKey := fun i k => k = i
      detEncrypt := fun P => pts.map P.eval
      decryptSeat := fun ct i _ => ct.getD i zero
      decrypt_within_bound := fun tape i _ hi _ _ => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    }
    let tape : UniPoly Fp61 := ⟨[Fp61.ofNat 5, Fp61.ofNat 7, Fp61.ofNat 11]⟩
    reconstructTape M (M.detEncrypt tape) [(0, 0), (1, 1), (2, 2)] = tape ∧
    reconstructTape M (M.detEncrypt tape) [(1, 1), (2, 2), (3, 3)] = tape ∧
    (VoidRefutationWitness M (M.detEncrypt tape) → False) := by
  intro pts M tape
  refine ⟨?_, ?_, succinct_void_never_convicts_valid M tape (by decide)⟩
  · exact reconstructTape_valid_eq M tape (by decide) [(0, 0), (1, 1), (2, 2)]
      (by decide) (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩)
  · exact reconstructTape_valid_eq M tape (by decide) [(1, 1), (2, 2), (3, 3)]
      (by decide) (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩)

/-- **Falsifier (`#tooth`):** Sharpness of the `< q / 4` wrap noise bound in `compress1_exact_recovery`:
at the 25-bit Construction S prime `q = 33,550,337` (`M = 8,387,584`), for bit `b = 1`,
signed noise `err = -(M - 1) = -8,387,583` recovers `1`, whereas `err = -M = -8,387,584`
crosses the Voronoi boundary and decodes `0 ≠ 1`. -/
#tooth tooth_compress1_fails_at_neg_M :
    let M := 8387584
    let q := 4 * M + 1
    q = 33550337 ∧
    compress1 q (((2 * M : Nat) : Int) - ((M - 1 : Nat) : Int)) = 1 ∧
    compress1 q (((2 * M : Nat) : Int) - (M : Int)) = 0 := by
  decide

/-! ## 2B. Exact Cyclic Voronoi Intervals of `compress_1` and `reconcileOpenB2C1` -/

private theorem div_eq_iff_bounds (a n s : Nat) (hn : 0 < n) :
    a / n = s ↔ s * n ≤ a ∧ a < (s + 1) * n := by
  constructor
  · intro h
    subst h
    have h1 := Nat.div_add_mod a n
    have h2 := Nat.mod_lt a hn
    rw [Nat.mul_comm n (a / n)] at h1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hlo, hhi⟩
    apply Nat.le_antisymm
    · have hlt : a / n < s + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hhi
      omega
    · exact (Nat.le_div_iff_mul_le hn).mpr hlo

/-- Cyclic window membership without a variable modulus: for `y < q` and `start ≤ q`,
`(y - start) mod q ≤ c` iff `y` lies in `[start, start + c]` taken cyclically in `ℤ_q`. -/
private theorem cyc_window {y q start c : Nat} (hy : y < q) (hst : start ≤ q) :
    (y + q - start) % q ≤ c ↔
      (start ≤ y ∧ y - start ≤ c) ∨ (y < start ∧ y + q - start ≤ c) := by
  by_cases hsy : start ≤ y
  · have heq : y + q - start = (y - start) + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The reconciliation open always outputs a 2-bit seed chunk. -/
theorem reconcileOpenB2C1_lt_four {q : Nat} (hq : 0 < q) (y hint : Nat) :
    reconcileOpenB2C1 q y hint < 4 := by
  unfold reconcileOpenB2C1
  have hmod : (16 * (y % q) + 8 + q + 16 * q - 2 * (hint % 2) * q) % (16 * q) < 16 * q :=
    Nat.mod_lt _ (by omega)
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

/-- Exact cyclic Voronoi interval `(start, is_narrow)` of `compress1 q · = bit` for `q = 4 * M + 1`,
mirroring `compress1_interval` in `research/srpw/src/succinct.rs`. -/
def compress1Interval (M bit : Nat) : Nat × Nat :=
  if bit = 0 then (4 * M + 1 - M, 0) else (M + 1, 1)

/-- **Exact `compress_1` Voronoi interval (`compress1_interval_exact`):**
for `q = 4 * M + 1` and every canonical residue `y < q`, `compress1 q y = bit` holds if and only if
`(y - start) mod q ∈ [0, 2 * M - is_narrow]`. The two intervals have `2 * M + 1` and `2 * M`
residues: they partition `ℤ_q` with no gap and no overlap. -/
theorem compress1_interval_exact {M y bit : Nat} (hM : 1 ≤ M) (hy : y < 4 * M + 1)
    (hbit : bit ≤ 1) :
    compress1 (4 * M + 1) (y : Int) = bit ↔
      (y + (4 * M + 1) - (compress1Interval M bit).1) % (4 * M + 1) ≤
        2 * M - (compress1Interval M bit).2 := by
  have hmod : ((y : Int) % ((4 * M + 1 : Nat) : Int)).toNat = y := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast y
  have hhalf : (4 * M + 1) / 2 = 2 * M := by omega
  have hlhs : compress1 (4 * M + 1) (y : Int) = ((2 * y + 2 * M) / (4 * M + 1)) % 2 := by
    dsimp only [compress1]
    rw [hmod, hhalf]
  rw [hlhs]
  have hq : 0 < 4 * M + 1 := by omega
  have hdiv : (y ≤ M ∧ (2 * y + 2 * M) / (4 * M + 1) = 0) ∨
      (M + 1 ≤ y ∧ y ≤ 3 * M ∧ (2 * y + 2 * M) / (4 * M + 1) = 1) ∨
      (3 * M + 1 ≤ y ∧ (2 * y + 2 * M) / (4 * M + 1) = 2) := by
    by_cases h1 : y ≤ M
    · exact .inl ⟨h1, (div_eq_iff_bounds _ _ 0 hq).mpr (by omega)⟩
    · by_cases h2 : y ≤ 3 * M
      · exact .inr (.inl ⟨by omega, h2, (div_eq_iff_bounds _ _ 1 hq).mpr (by omega)⟩)
      · exact .inr (.inr ⟨by omega, (div_eq_iff_bounds _ _ 2 hq).mpr (by omega)⟩)
  have hb : bit = 0 ∨ bit = 1 := by omega
  rcases hb with rfl | rfl
  · have hint : compress1Interval M 0 = (4 * M + 1 - M, 0) := rfl
    rw [hint]
    dsimp only
    rw [cyc_window hy (by omega)]
    rcases hdiv with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [e] <;> omega
  · have hint : compress1Interval M 1 = (M + 1, 1) := rfl
    rw [hint]
    dsimp only
    rw [cyc_window hy (by omega)]
    rcases hdiv with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [e] <;> omega

/-- Exact cyclic Voronoi interval `(start, is_narrow)` of `reconcileOpenB2C1 q · hint = seed`,
mirroring `reconcile_interval` in `research/srpw/src/succinct.rs` step by step:
`c = 8 + (1 - 2 * hint) * q`, `lo_num = 4 * q * seed - c`, `hi_num = 4 * q * (seed + 1) - c - 1`,
`y_lo = ⌈lo_num / 16⌉`, `y_hi = ⌊hi_num / 16⌋` (Euclidean division), `is_narrow = 0` exactly when
`y_hi - y_lo = (q - 1) / 4`, and `start = y_lo mod q`. -/
def reconcileInterval (q hint seed : Nat) : Nat × Nat :=
  let qi : Int := (q : Int)
  let m : Int := (((q - 1) / 4 : Nat) : Int)
  let c : Int := 8 + (1 - 2 * (hint : Int)) * qi
  let loNum : Int := 4 * qi * (seed : Int) - c
  let hiNum : Int := 4 * qi * ((seed : Int) + 1) - c - 1
  let yLo : Int := (loNum + 15) / 16
  let yHi : Int := hiNum / 16
  ((yLo % qi).toNat, if yHi - yLo = m then 0 else 1)

theorem reconcileInterval_narrow_le_one (q hint seed : Nat) :
    (reconcileInterval q hint seed).2 ≤ 1 := by
  unfold reconcileInterval
  dsimp only
  split <;> omega

private theorem reconcileInterval_eq {q hint seed start narrow : Nat} (yLo yHi : Int) (j : Int)
    (hlo : (4 * (q : Int) * (seed : Int) - (8 + (1 - 2 * (hint : Int)) * (q : Int)) + 15) / 16 = yLo)
    (hhi : (4 * (q : Int) * ((seed : Int) + 1) - (8 + (1 - 2 * (hint : Int)) * (q : Int)) - 1) / 16
      = yHi)
    (hn : (if yHi - yLo = (((q - 1) / 4 : Nat) : Int) then 0 else 1) = narrow)
    (hs : yLo = (start : Int) + (q : Int) * j) (hst : start < q) :
    reconcileInterval q hint seed = (start, narrow) := by
  have hstart : (yLo % (q : Int)).toNat = start := by
    rw [hs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast start
  subst hlo hhi hn
  unfold reconcileInterval
  dsimp only
  rw [hstart]

/-- **Closed form of the eight `Mode::RomCompact` Voronoi intervals** at `q = 32 * k + 1`
(`M = (q - 1) / 4 = 8 * k`), listed as `(start, is_narrow)` for `seed = 0, 1, 2, 3`:
`hint = 0`: `(30k + 1, 1)`, `(6k, 1)`, `(14k, 0)`, `(22k + 1, 1)`;
`hint = 1`: `(2k, 1)`, `(10k, 0)`, `(18k + 1, 1)`, `(26k + 1, 1)`. -/
theorem reconcileInterval_table (k : Nat) (hk : 1 ≤ k) :
    reconcileInterval (32 * k + 1) 0 0 = (30 * k + 1, 1) ∧
    reconcileInterval (32 * k + 1) 0 1 = (6 * k, 1) ∧
    reconcileInterval (32 * k + 1) 0 2 = (14 * k, 0) ∧
    reconcileInterval (32 * k + 1) 0 3 = (22 * k + 1, 1) ∧
    reconcileInterval (32 * k + 1) 1 0 = (2 * k, 1) ∧
    reconcileInterval (32 * k + 1) 1 1 = (10 * k, 0) ∧
    reconcileInterval (32 * k + 1) 1 2 = (18 * k + 1, 1) ∧
    reconcileInterval (32 * k + 1) 1 3 = (26 * k + 1, 1) := by
  have hm : (32 * k + 1 - 1) / 4 = 8 * k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reconcileInterval_eq (-2 * (k : Int)) (6 * (k : Int) - 1) (-1)
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (6 * (k : Int)) (14 * (k : Int) - 1) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (14 * (k : Int)) (22 * (k : Int)) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (22 * (k : Int) + 1) (30 * (k : Int)) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (2 * (k : Int)) (10 * (k : Int) - 1) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (10 * (k : Int)) (18 * (k : Int)) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (18 * (k : Int) + 1) (26 * (k : Int)) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)
  · exact reconcileInterval_eq (26 * (k : Int) + 1) (34 * (k : Int)) 0
      (by omega) (by omega) (by rw [hm]; split <;> omega) (by omega) (by omega)

private theorem reconcileOpen_hint0_iff {q y s : Nat} (hq : 0 < q) (hy : y < q) :
    reconcileOpenB2C1 q y 0 = s ↔
      (16 * y + 8 < 15 * q ∧ s * (4 * q) ≤ 16 * y + 8 + q ∧ 16 * y + 8 + q < (s + 1) * (4 * q)) ∨
      (15 * q ≤ 16 * y + 8 ∧ s * (4 * q) ≤ 16 * y + 8 - 15 * q ∧
        16 * y + 8 - 15 * q < (s + 1) * (4 * q)) := by
  unfold reconcileOpenB2C1
  rw [Nat.mod_eq_of_lt hy]
  have h4q : 0 < 4 * q := by omega
  by_cases hc : 16 * y + 8 < 15 * q
  · have hmod : (16 * y + 8 + q + 16 * q - 2 * (0 % 2) * q) % (16 * q) = 16 * y + 8 + q := by
      have heq : 16 * y + 8 + q + 16 * q - 2 * (0 % 2) * q = (16 * y + 8 + q) + 16 * q := by
        simp
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, div_eq_iff_bounds _ _ s h4q]
    omega
  · have hmod : (16 * y + 8 + q + 16 * q - 2 * (0 % 2) * q) % (16 * q) = 16 * y + 8 - 15 * q := by
      have heq : 16 * y + 8 + q + 16 * q - 2 * (0 % 2) * q =
          (16 * y + 8 - 15 * q) + 16 * q * 2 := by
        simp
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, div_eq_iff_bounds _ _ s h4q]
    omega

private theorem reconcileOpen_hint1_iff {q y s : Nat} (hq : 0 < q) (hy : y < q) :
    reconcileOpenB2C1 q y 1 = s ↔
      (16 * y + 8 < q ∧ s * (4 * q) ≤ 16 * y + 8 + 15 * q ∧
        16 * y + 8 + 15 * q < (s + 1) * (4 * q)) ∨
      (q ≤ 16 * y + 8 ∧ s * (4 * q) ≤ 16 * y + 8 - q ∧ 16 * y + 8 - q < (s + 1) * (4 * q)) := by
  unfold reconcileOpenB2C1
  rw [Nat.mod_eq_of_lt hy]
  have h4q : 0 < 4 * q := by omega
  by_cases hc : 16 * y + 8 < q
  · have hmod : (16 * y + 8 + q + 16 * q - 2 * (1 % 2) * q) % (16 * q) = 16 * y + 8 + 15 * q := by
      have heq : 16 * y + 8 + q + 16 * q - 2 * (1 % 2) * q = 16 * y + 8 + 15 * q := by
        simp
        omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, div_eq_iff_bounds _ _ s h4q]
    omega
  · have hmod : (16 * y + 8 + q + 16 * q - 2 * (1 % 2) * q) % (16 * q) = 16 * y + 8 - q := by
      have heq : 16 * y + 8 + q + 16 * q - 2 * (1 % 2) * q = (16 * y + 8 - q) + 16 * q := by
        simp
        omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, div_eq_iff_bounds _ _ s h4q]
    omega

/-- **Exact `Mode::RomCompact` Voronoi interval (`reconcile_interval_exact`):**
at every modulus `q = 32 * k + 1` (all Construction S primes), for every canonical inner-product
residue `y < q`, hint bit and 2-bit seed chunk, `reconcileOpenB2C1 q y hint = seed` holds if and
only if `(y - start) mod q ∈ [0, (q - 1) / 4 - is_narrow]` for the `(start, is_narrow)` that
`reconcile_interval` computes. This is the equivalence the proof's wrap equations rely on. -/
theorem reconcile_interval_exact {k y hint seed : Nat} (hk : 1 ≤ k) (hy : y < 32 * k + 1)
    (hh : hint ≤ 1) (hs : seed ≤ 3) :
    reconcileOpenB2C1 (32 * k + 1) y hint = seed ↔
      (y + (32 * k + 1) - (reconcileInterval (32 * k + 1) hint seed).1) % (32 * k + 1) ≤
        8 * k - (reconcileInterval (32 * k + 1) hint seed).2 := by
  have hq : 0 < 32 * k + 1 := by omega
  obtain ⟨t00, t01, t02, t03, t10, t11, t12, t13⟩ := reconcileInterval_table k hk
  have hh' : hint = 0 ∨ hint = 1 := by omega
  have hs' : seed = 0 ∨ seed = 1 ∨ seed = 2 ∨ seed = 3 := by omega
  rcases hh' with rfl | rfl
  · rw [reconcileOpen_hint0_iff hq hy]
    rcases hs' with rfl | rfl | rfl | rfl
    · rw [t00]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t01]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t02]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t03]; dsimp only; rw [cyc_window hy (by omega)]; omega
  · rw [reconcileOpen_hint1_iff hq hy]
    rcases hs' with rfl | rfl | rfl | rfl
    · rw [t10]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t11]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t12]; dsimp only; rw [cyc_window hy (by omega)]; omega
    · rw [t13]; dsimp only; rw [cyc_window hy (by omega)]; omega

/-- The four `Mode::RomCompact` intervals of each hint abut cyclically and their sizes
`(q - 1) / 4 - is_narrow + 1` sum to exactly `q = 32 * k + 1`: a partition of `ℤ_q`. -/
theorem reconcileInterval_partition (k : Nat) (hk : 1 ≤ k) (hint : Nat) (hh : hint ≤ 1) :
    let q := 32 * k + 1
    let iv := fun seed => reconcileInterval q hint seed
    let size := fun seed => 8 * k - (iv seed).2 + 1
    size 0 + size 1 + size 2 + size 3 = q ∧
    ((iv 0).1 + size 0) % q = (iv 1).1 ∧
    ((iv 1).1 + size 1) % q = (iv 2).1 ∧
    ((iv 2).1 + size 2) % q = (iv 3).1 ∧
    ((iv 3).1 + size 3) % q = (iv 0).1 := by
  obtain ⟨t00, t01, t02, t03, t10, t11, t12, t13⟩ := reconcileInterval_table k hk
  have hh' : hint = 0 ∨ hint = 1 := by omega
  have hwrap : ∀ a b : Nat, a = b + (32 * k + 1) → b < 32 * k + 1 → a % (32 * k + 1) = b := by
    intro a b hab hb
    rw [hab, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  rcases hh' with rfl | rfl
  · dsimp only
    rw [t00, t01, t02, t03]
    dsimp only
    refine ⟨by omega, hwrap _ _ (by omega) (by omega), ?_, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · dsimp only
    rw [t10, t11, t12, t13]
    dsimp only
    refine ⟨by omega, ?_, ?_, ?_, hwrap _ _ (by omega) (by omega)⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- On the three deployed Construction S primes the Rust-shaped `reconcileInterval` computation
itself (not the closed form) yields, for each hint, four intervals that abut cyclically and whose
sizes sum to exactly `q`. -/
theorem reconcileInterval_partition_deployed :
    [33550337, 67104769, 134176769].all (fun q =>
      [0, 1].all (fun hint =>
        let iv := fun seed => reconcileInterval q hint seed
        let size := fun seed => (q - 1) / 4 - (iv seed).2 + 1
        size 0 + size 1 + size 2 + size 3 == q &&
        ((iv 0).1 + size 0) % q == (iv 1).1 &&
        ((iv 1).1 + size 1) % q == (iv 2).1 &&
        ((iv 2).1 + size 2) % q == (iv 3).1 &&
        ((iv 3).1 + size 3) % q == (iv 0).1)) = true := by
  decide

/-- **Falsifier (`#tooth`):** the interval ends are sharp to a single residue at the deployed 25-bit
prime `q = 33,550,337 = 32 * 1,048,448 + 1`. For `hint = 0`, `seed = 0` the interval is
`[31,453,441, 31,453,441 + 8,387,583]` (narrow): its two end residues decode to `0`, the residue
one below decodes to the neighbouring seed `3` and the residue one above to the neighbouring seed
`1`. That upper neighbour lies inside the *wide* window `≤ (q - 1) / 4`, so dropping the cap
equation `d_cap - d_a = is_narrow` would let a prover pass seed `0` for a residue that decodes
to `1`. -/
#tooth tooth_rom_compact_boundary_residue_decodes_neighbour :
    let q := 33550337
    let start := 31453441
    let width := 8387583
    reconcileInterval q 0 0 = (start, 1) ∧ (q - 1) / 4 - 1 = width ∧
    reconcileOpenB2C1 q start 0 = 0 ∧
    reconcileOpenB2C1 q (start - 1) 0 = 3 ∧
    reconcileOpenB2C1 q ((start + width) % q) 0 = 0 ∧
    reconcileOpenB2C1 q ((start + width + 1) % q) 0 = 1 ∧
    ((start + width + 1) % q + q - start) % q ≤ (q - 1) / 4 := by
  decide

/-- **Falsifier (`#tooth`):** the base-9 digit system needs `8 ∣ (q - 1) / 4`, i.e. `q ≡ 1 (mod 32)`.
At the prime `q = 17` (`(q - 1) / 4 = 4`) the interval of `hint = 0`, `seed = 1` is `{3, 4, 5, 6}`,
but even the empty weight list lets `d_a + 4` range over `[0, 7]`: residue `8` satisfies the wrap
and cap equations with `d_a = 1`, `d_cap = 2`, both in `[-4, 4]`, and decodes to seed `2`, not `1`. -/
#tooth tooth_base9_cap_overshoots_when_q_not_1_mod_32 :
    let q := 17
    let d_a : Int := 1
    let d_cap : Int := 2
    q % 32 ≠ 1 ∧ reconcileInterval q 0 1 = (3, 1) ∧
    (-4 ≤ d_a ∧ d_a ≤ 4 ∧ -4 ≤ d_cap ∧ d_cap ≤ 4) ∧
    d_cap - d_a = (((reconcileInterval q 0 1).2 : Nat) : Int) ∧
    (8 + q - (reconcileInterval q 0 1).1) % q = (base9Eval [] [] + (d_a + 4).toNat) % q ∧
    reconcileOpenB2C1 q 8 0 = 2 := by
  decide

/-! ### 2C. In-Proof Wrap Equations Pin the Decoded Bit / Seed -/

theorem compress1Interval_narrow_le_one (M bit : Nat) : (compress1Interval M bit).2 ≤ 1 := by
  unfold compress1Interval
  split
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- **Wrap-equation soundness for `Mode::RomCompact` (`rom_compact_wrap_equation_pins_seed`):**
let `q = 32 * k + 1`, let `y < q` be the canonical residue of a seat's stride-4 inner product
`⟨c_1, z⟩_{4h}`, and let `(start, is_narrow)` be the interval of the claimed `(hint, seed)`. If the
base-9 digits `d_k`, `d_a`, `d_cap` all lie in `[-4, 4]` (the degree-9 range check), the weights
satisfy `8 * Σ w_k + 8 = (q - 1) / 4`, the cap equation `d_cap - d_a = is_narrow` holds, and the
wrap equation holds in `ℤ_q`, namely `y - start ≡ Σ w_k (d_k + 4) + (d_a + 4) (mod q)`, then the
receiver's reconciliation of `y` outputs exactly the claimed `seed`. The digit sum is at most
`(q - 1) / 4 < q`, so no choice of digits wraps modulo `q`. -/
theorem rom_compact_wrap_equation_pins_seed {k y hint seed : Nat}
    (weights : List Nat) (digits : List Int) (d_a d_cap : Int)
    (hk : 1 ≤ k) (hy : y < 32 * k + 1) (hh : hint ≤ 1) (hs : seed ≤ 3)
    (hw : 8 * weights.sum + 8 = 8 * k)
    (hlen : digits.length = weights.length)
    (hdig : ∀ d ∈ digits, -4 ≤ d ∧ d ≤ 4)
    (hda : -4 ≤ d_a ∧ d_a ≤ 4) (hdcap : -4 ≤ d_cap ∧ d_cap ≤ 4)
    (hcap : d_cap - d_a = (((reconcileInterval (32 * k + 1) hint seed).2 : Nat) : Int))
    (hwrap : (y + (32 * k + 1) - (reconcileInterval (32 * k + 1) hint seed).1) % (32 * k + 1) =
      (base9Eval weights digits + (d_a + 4).toNat) % (32 * k + 1)) :
    reconcileOpenB2C1 (32 * k + 1) y hint = seed := by
  have hnar := reconcileInterval_narrow_le_one (32 * k + 1) hint seed
  have hx := base9Range_sound weights digits d_a d_cap _ hlen hdig hda hdcap hcap hnar
  rw [reconcile_interval_exact hk hy hh hs, hwrap, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Wrap-equation soundness for `Mode::Ramp` / `Mode::Exact128` / `Mode::Rom48`
(`ramp_wrap_equation_pins_bit`):** with `q = 4 * M + 1`, `w < q` the canonical residue of
`decompress(v) - ⟨c_1, z⟩_h`, weights satisfying `8 * Σ w_k + 8 = 2 * M`, digits in `[-4, 4]`, the
cap equation and the wrap equation `w - start ≡ Σ w_k (d_k + 4) + (d_a + 4) (mod q)`, the receiver's
`compress_1` of `w` is exactly the claimed bit. -/
theorem ramp_wrap_equation_pins_bit {M w bit : Nat}
    (weights : List Nat) (digits : List Int) (d_a d_cap : Int)
    (hM : 1 ≤ M) (hw : w < 4 * M + 1) (hbit : bit ≤ 1)
    (hW : 8 * weights.sum + 8 = 2 * M)
    (hlen : digits.length = weights.length)
    (hdig : ∀ d ∈ digits, -4 ≤ d ∧ d ≤ 4)
    (hda : -4 ≤ d_a ∧ d_a ≤ 4) (hdcap : -4 ≤ d_cap ∧ d_cap ≤ 4)
    (hcap : d_cap - d_a = (((compress1Interval M bit).2 : Nat) : Int))
    (hwrap : (w + (4 * M + 1) - (compress1Interval M bit).1) % (4 * M + 1) =
      (base9Eval weights digits + (d_a + 4).toNat) % (4 * M + 1)) :
    compress1 (4 * M + 1) (w : Int) = bit := by
  have hnar := compress1Interval_narrow_le_one M bit
  have hx := base9Range_sound weights digits d_a d_cap _ hlen hdig hda hdcap hcap hnar
  rw [compress1_interval_exact hM hw hbit, hwrap, Nat.mod_eq_of_lt (by omega)]
  omega

/-- No residue is provable for two different seeds: the intervals of one hint do not overlap. -/
theorem rom_compact_evidence_seed_unique {k y hint s₁ s₂ : Nat} (hk : 1 ≤ k)
    (hy : y < 32 * k + 1) (hh : hint ≤ 1) (hs₁ : s₁ ≤ 3) (hs₂ : s₂ ≤ 3)
    (h₁ : (y + (32 * k + 1) - (reconcileInterval (32 * k + 1) hint s₁).1) % (32 * k + 1) ≤
      8 * k - (reconcileInterval (32 * k + 1) hint s₁).2)
    (h₂ : (y + (32 * k + 1) - (reconcileInterval (32 * k + 1) hint s₂).1) % (32 * k + 1) ≤
      8 * k - (reconcileInterval (32 * k + 1) hint s₂).2) :
    s₁ = s₂ :=
  ((reconcile_interval_exact hk hy hh hs₁).mpr h₁).symm.trans
    ((reconcile_interval_exact hk hy hh hs₂).mpr h₂)

/-- Every residue is provable for some seed: the intervals of one hint leave no gap. -/
theorem rom_compact_evidence_seed_exists {k y hint : Nat} (hk : 1 ≤ k)
    (hy : y < 32 * k + 1) (hh : hint ≤ 1) :
    ∃ seed, seed ≤ 3 ∧
      (y + (32 * k + 1) - (reconcileInterval (32 * k + 1) hint seed).1) % (32 * k + 1) ≤
        8 * k - (reconcileInterval (32 * k + 1) hint seed).2 := by
  have hlt := reconcileOpenB2C1_lt_four (q := 32 * k + 1) (by omega) y hint
  exact ⟨_, by omega, (reconcile_interval_exact hk hy hh (by omega)).mp rfl⟩

/-- No residue is provable for both bits: the two `compress_1` intervals do not overlap. -/
theorem ramp_evidence_bit_unique {M w b₁ b₂ : Nat} (hM : 1 ≤ M) (hw : w < 4 * M + 1)
    (hb₁ : b₁ ≤ 1) (hb₂ : b₂ ≤ 1)
    (h₁ : (w + (4 * M + 1) - (compress1Interval M b₁).1) % (4 * M + 1) ≤
      2 * M - (compress1Interval M b₁).2)
    (h₂ : (w + (4 * M + 1) - (compress1Interval M b₂).1) % (4 * M + 1) ≤
      2 * M - (compress1Interval M b₂).2) :
    b₁ = b₂ :=
  ((compress1_interval_exact hM hw hb₁).mpr h₁).symm.trans
    ((compress1_interval_exact hM hw hb₂).mpr h₂)

/-! ## 2D. `Mode::RomCompact` False-`Void` Impossibility from `(B = 2, C = 1)` Reconciliation -/

/-- Model of a `Mode::RomCompact` block ciphertext over a share field `F`.

Sender side, a deterministic function of the tape polynomial: the helper `c1 tape`, per member `i`
and strided coordinate `h` the value `senderX tape i h ∈ ℤ_q` (`⟨u_i, r⟩_{4h}` plus flooding noise)
and the 3-bit dither `dither tape i h`. Member `i`'s wrap is the list of reconciliation hint bits
and the share `tape.eval α_i` masked by `mask i seeds`, where `mask` stands for the random oracle
`H_16(domain, id, i, r_i)` and `seeds` are the reconciled 2-bit chunks of `r_i`.

Receiver side: `keyDot c i k h` is the coordinate `⟨c_1, z_i⟩_{4h} mod q` computed from the
ciphertext helper `c` with key `k`.

`noise_within_bound` is the single assumption: an authentic short key reproduces each sender
coordinate up to an error `e` with `16 * |e| ≤ q - 7`. In `research/srpw/src/adaptive.rs` this fails
with probability below `2^-248` per member wrap, also for the worst admitted key. -/
structure RomCompactModel (F Key C1 : Type) where
  q : Nat
  q_ge : 17 ≤ q
  memberPts : List F
  memberPts_nodup : memberPts.Nodup
  t : Nat
  coords : Nat
  isAuthenticShortKey : Nat → Key → Prop
  c1 : UniPoly F → C1
  senderX : UniPoly F → Nat → Nat → Nat
  senderX_lt : ∀ tape i h, senderX tape i h < q
  dither : UniPoly F → Nat → Nat → Nat
  dither_lt : ∀ tape i h, dither tape i h < 8
  mask : Nat → List Nat → F
  keyDot : C1 → Nat → Key → Nat → Nat
  noise_within_bound :
    ∀ (tape : UniPoly F) (i : Nat) (k : Key) (h : Nat),
      i < memberPts.length → h < coords → tape.coeffs.length = t → isAuthenticShortKey i k →
      ∃ e : Int, -((q : Int) - 7) ≤ 16 * e ∧ 16 * e ≤ (q : Int) - 7 ∧
        keyDot (c1 tape) i k h = ((((senderX tape i h : Nat) : Int) + e) % (q : Int)).toNat

namespace RomCompactModel

variable {F Key C1 : Type}

/-- The sender's reconciled 2-bit seed chunks of member `i` (never on the wire). -/
def senderSeeds (M : RomCompactModel F Key C1) (tape : UniPoly F) (i : Nat) : List Nat :=
  (List.range M.coords).map fun h =>
    (reconcileSeal M.q 2 1 (M.senderX tape i h) (M.dither tape i h)).1

/-- The reconciliation hint bits of member `i` (on the wire). -/
def senderHints (M : RomCompactModel F Key C1) (tape : UniPoly F) (i : Nat) : List Nat :=
  (List.range M.coords).map fun h =>
    (reconcileSeal M.q 2 1 (M.senderX tape i h) (M.dither tape i h)).2

/-- The seed chunks a key holder reconciles from the helper `c` and the wire hints. -/
def keySeeds (M : RomCompactModel F Key C1) (c : C1) (hints : List Nat) (i : Nat) (k : Key) :
    List Nat :=
  (List.range M.coords).map fun h => reconcileOpenB2C1 M.q (M.keyDot c i k h) (hints.getD h 0)

/-- Deterministic encryption: the helper and, per member, the hint bits and the masked share. -/
def encrypt [CommRingOps F] (M : RomCompactModel F Key C1) (tape : UniPoly F) :
    C1 × List (List Nat × F) :=
  (M.c1 tape, (List.range M.memberPts.length).map fun i =>
    (M.senderHints tape i,
      add (M.mask i (M.senderSeeds tape i)) (tape.eval (M.memberPts.getD i zero))))

/-- Seat decryption: reconcile the seed chunks, recompute the mask, unmask the share. -/
def decryptSeat [CommRingOps F] (M : RomCompactModel F Key C1) (ct : C1 × List (List Nat × F))
    (i : Nat) (k : Key) : F :=
  match ct.2[i]? with
  | some (hints, masked) => sub masked (M.mask i (M.keySeeds ct.1 hints i k))
  | none => zero

end RomCompactModel

/-- **Seed recovery (`rom_compact_seed_recovery`):** on an honest ciphertext, every authentic short
key of seat `i` reconciles, on every strided coordinate, exactly the seed chunks the sender
extracted. Proved from `reconcile_B2_C1_exact_recovery`. -/
theorem rom_compact_seed_recovery {F Key C1 : Type} (M : RomCompactModel F Key C1)
    (tape : UniPoly F) (i : Nat) (k : Key) (hi : i < M.memberPts.length)
    (ht : tape.coeffs.length = M.t) (hauth : M.isAuthenticShortKey i k) :
    M.keySeeds (M.c1 tape) (M.senderHints tape i) i k = M.senderSeeds tape i := by
  unfold RomCompactModel.keySeeds RomCompactModel.senderSeeds
  apply List.map_congr_left
  intro h hh
  have hlt : h < M.coords := List.mem_range.mp hh
  have hhint : (M.senderHints tape i).getD h 0 =
      (reconcileSeal M.q 2 1 (M.senderX tape i h) (M.dither tape i h)).2 := by
    unfold RomCompactModel.senderHints
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  obtain ⟨e, hlo, hhi, hdot⟩ := M.noise_within_bound tape i k h hi hlt ht hauth
  rw [hhint, hdot]
  exact reconcile_B2_C1_exact_recovery M.q_ge (M.senderX_lt tape i h) (M.dither_lt tape i h)
    hlo hhi

/-- Seat decryption of an honest `Mode::RomCompact` ciphertext under an authentic short key returns
the member's share: the recovered seeds reproduce the sender's mask, which cancels. -/
theorem rom_compact_decrypt_seat {F Key C1 : Type} [LawfulCommRing F]
    (M : RomCompactModel F Key C1) (tape : UniPoly F) (i : Nat) (k : Key)
    (hi : i < M.memberPts.length) (ht : tape.coeffs.length = M.t)
    (hauth : M.isAuthenticShortKey i k) :
    M.decryptSeat (M.encrypt tape) i k = tape.eval (M.memberPts[i]'hi) := by
  have hget : (M.encrypt tape).2[i]? =
      some (M.senderHints tape i,
        add (M.mask i (M.senderSeeds tape i)) (tape.eval (M.memberPts[i]'hi))) := by
    unfold RomCompactModel.encrypt
    simp [List.getElem?_map, List.getElem?_range hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
  unfold RomCompactModel.decryptSeat
  rw [hget]
  dsimp only
  rw [show (M.encrypt tape).1 = M.c1 tape from rfl,
      rom_compact_seed_recovery M tape i k hi ht hauth,
      LawfulCommRing.sub_eq_add_neg,
      LawfulCommRing.add_comm (M.mask i (M.senderSeeds tape i)),
      LawfulCommRing.add_assoc, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]

/-- A `RomCompactModel` is a `DetEncModel` whose `decrypt_within_bound` is a theorem
(`rom_compact_decrypt_seat`), not an assumption. -/
def RomCompactModel.toDetEncModel {F Key C1 : Type} [LawfulCommRing F]
    (M : RomCompactModel F Key C1) : DetEncModel F Key (C1 × List (List Nat × F)) where
  memberPts := M.memberPts
  memberPts_nodup := M.memberPts_nodup
  t := M.t
  isAuthenticShortKey := M.isAuthenticShortKey
  detEncrypt := M.encrypt
  decryptSeat := M.decryptSeat
  decrypt_within_bound := fun tape i k hi ht hauth => rom_compact_decrypt_seat M tape i k hi ht hauth

/-- Every `t`-subset of authentic short keys reconstructs the tape of an honest `Mode::RomCompact`
ciphertext. -/
theorem rom_compact_reconstruct_eq {F Key C1 : Type} [LawfulField F] [DecidableEq F]
    (M : RomCompactModel F Key C1) (tape : UniPoly F) (ht : tape.coeffs.length = M.t)
    (subset : List (Nat × Key)) (hcard : subset.length = M.t)
    (hnd : (subset.map Prod.fst).Nodup)
    (hauth : ∀ p ∈ subset, p.1 < M.memberPts.length ∧ M.isAuthenticShortKey p.1 p.2) :
    reconstructTape M.toDetEncModel (M.encrypt tape) subset = tape :=
  reconstructTape_valid_eq M.toDetEncModel tape ht subset hcard hnd hauth

/-- **False-`Void` impossibility for `Mode::RomCompact` (`rom_compact_void_never_convicts_valid`):**
an honest `Mode::RomCompact` encryption of a degree-`< t` tape admits no `VoidRefutationWitness`,
whichever `t` authentic seats the prover selects. The only assumption is the reconciliation noise
bound of `RomCompactModel`. -/
theorem rom_compact_void_never_convicts_valid {F Key C1 : Type} [LawfulField F] [DecidableEq F]
    (M : RomCompactModel F Key C1) (tape : UniPoly F) (ht : tape.coeffs.length = M.t) :
    VoidRefutationWitness M.toDetEncModel (M.encrypt tape) → False :=
  succinct_void_never_convicts_valid M.toDetEncModel tape ht

/-- Concrete `Mode::RomCompact` instance over `Fp61` at the deployed 25-bit prime
`q = 33,550,337` (`emax = (q - 7) / 16 = 2,096,895`): `N = 4`, `t = 3`, four coordinates per member.
A key is its noise amplitude `k`, applied as `+k` on even and `-k` on odd coordinates, and is
authentic exactly when `|k| ≤ emax`. The sender coordinates and dithers depend on the tape, and
member `0`'s first coordinate is `4,193,792` with dither `0` (`8 * 4,193,792 = q - 1`), the
boundary point of `tooth_reconcile_B2_C1_fails_at_emax_plus_one`. -/
def romCompactFp61Model : RomCompactModel Fp61 Int (Nat → Nat → Nat) where
  q := 33550337
  q_ge := by decide
  memberPts := [Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 3, Fp61.ofNat 4]
  memberPts_nodup := by decide
  t := 3
  coords := 4
  isAuthenticShortKey := fun _ k => -2096895 ≤ k ∧ k ≤ 2096895
  c1 := fun tape i h =>
    (4193792 + (tape.eval (Fp61.ofNat (i + 1))).val * 9999991 * (4 * i + h)) % 33550337
  senderX := fun tape i h =>
    (4193792 + (tape.eval (Fp61.ofNat (i + 1))).val * 9999991 * (4 * i + h)) % 33550337
  senderX_lt := fun _ _ _ => Nat.mod_lt _ (by decide)
  dither := fun tape i h => ((tape.eval (Fp61.ofNat (i + 1))).val * (i + h)) % 8
  dither_lt := fun _ _ _ => Nat.mod_lt _ (by decide)
  mask := fun i seeds => Fp61.ofNat (seeds.foldl (fun acc s => 4 * acc + s) (i + 1))
  keyDot := fun c i k h =>
    ((((c i h : Nat) : Int) + (if h % 2 = 0 then k else -k)) % ((33550337 : Nat) : Int)).toNat
  noise_within_bound := by
    intro tape i k h _ _ _ hk
    refine ⟨if h % 2 = 0 then k else -k, ?_, ?_, rfl⟩
    · split <;> omega
    · split <;> omega

/-- **Concrete non-vacuous witness of `rom_compact_void_never_convicts_valid`** (`Fp61`,
`q = 33,550,337`, `tape = 5 + 7 X + 11 X^2`). The sender's seed chunks and hint bits take every
value; keys with noise amplitude exactly `±emax = ±2,096,895` reconcile the sender's seeds and
decrypt the shares by direct evaluation; two distinct `3`-subsets, each containing keys at `±emax`,
reconstruct the tape; and no `VoidRefutationWitness` exists. -/
theorem rom_compact_void_fp61_witness :
    let M := romCompactFp61Model
    let tape : UniPoly Fp61 := ⟨[Fp61.ofNat 5, Fp61.ofNat 7, Fp61.ofNat 11]⟩
    (List.range 4).map (M.senderSeeds tape) =
      [[0, 3, 3, 2], [0, 0, 3, 2], [0, 1, 2, 3], [2, 3, 0, 2]] ∧
    (List.range 4).map (M.senderHints tape) =
      [[0, 1, 0, 1], [1, 0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 0]] ∧
    M.keySeeds (M.c1 tape) (M.senderHints tape 0) 0 2096895 = M.senderSeeds tape 0 ∧
    M.keySeeds (M.c1 tape) (M.senderHints tape 3) 3 (-2096895) = M.senderSeeds tape 3 ∧
    M.decryptSeat (M.encrypt tape) 0 2096895 = tape.eval (Fp61.ofNat 1) ∧
    M.decryptSeat (M.encrypt tape) 3 (-2096895) = tape.eval (Fp61.ofNat 4) ∧
    reconstructTape M.toDetEncModel (M.encrypt tape) [(0, 2096895), (1, -2096895), (2, 17)] = tape ∧
    reconstructTape M.toDetEncModel (M.encrypt tape) [(1, 0), (2, -2096895), (3, 2096895)] = tape ∧
    (VoidRefutationWitness M.toDetEncModel (M.encrypt tape) → False) := by
  intro M tape
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    rom_compact_void_never_convicts_valid M tape (by decide)⟩
  · exact rom_compact_reconstruct_eq M tape (by decide) _ (by decide) (by decide)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, ⟨by decide, by decide⟩⟩)
  · exact rom_compact_reconstruct_eq M tape (by decide) _ (by decide) (by decide)
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, ⟨by decide, by decide⟩⟩)

/-- **Falsifier (`#tooth`):** the noise bound of `RomCompactModel` is load-bearing and sharp. In
`romCompactFp61Model`, member `0`'s first coordinate is `x = 4,193,792` with dither `0`. A key with
noise amplitude `emax = 2,096,895` reconciles the sender's seeds; amplitude `emax + 1` reconciles a
different first chunk, unmasks with a different mask and decrypts a value that is not member `0`'s
share. -/
#tooth tooth_rom_compact_noise_bound_is_load_bearing :
    let M := romCompactFp61Model
    let tape : UniPoly Fp61 := ⟨[Fp61.ofNat 5, Fp61.ofNat 7, Fp61.ofNat 11]⟩
    M.senderX tape 0 0 = 4193792 ∧ M.dither tape 0 0 = 0 ∧
    M.keySeeds (M.c1 tape) (M.senderHints tape 0) 0 2096895 = M.senderSeeds tape 0 ∧
    M.keySeeds (M.c1 tape) (M.senderHints tape 0) 0 2096896 = [1, 3, 3, 2] ∧
    M.keySeeds (M.c1 tape) (M.senderHints tape 0) 0 2096896 ≠ M.senderSeeds tape 0 ∧
    M.decryptSeat (M.encrypt tape) 0 2096896 ≠ tape.eval (Fp61.ofNat 1) := by
  decide

/-- Consequence of the falsifier above: a `3`-subset that contains the single out-of-bound key
(amplitude `emax + 1` at seat `0`) no longer reconstructs the tape. This is the event a false `Void`
needs, and `noise_within_bound` is what excludes it. -/
theorem rom_compact_out_of_bound_key_breaks_reconstruction :
    let M := romCompactFp61Model
    let tape : UniPoly Fp61 := ⟨[Fp61.ofNat 5, Fp61.ofNat 7, Fp61.ofNat 11]⟩
    reconstructTape M.toDetEncModel (M.encrypt tape) [(0, 2096896), (1, 0), (2, 0)] ≠ tape := by
  intro M tape heq
  have hpairs : reconstructTape M.toDetEncModel (M.encrypt tape) [(0, 2096896), (1, 0), (2, 0)] =
      newtonInterp [(Fp61.ofNat 1, M.decryptSeat (M.encrypt tape) 0 2096896),
        (Fp61.ofNat 2, M.decryptSeat (M.encrypt tape) 1 0),
        (Fp61.ofNat 3, M.decryptSeat (M.encrypt tape) 2 0)] := rfl
  have heval := newtonInterp_eval
    [(Fp61.ofNat 1, M.decryptSeat (M.encrypt tape) 0 2096896),
      (Fp61.ofNat 2, M.decryptSeat (M.encrypt tape) 1 0),
      (Fp61.ofNat 3, M.decryptSeat (M.encrypt tape) 2 0)] (by decide)
    (Fp61.ofNat 1, M.decryptSeat (M.encrypt tape) 0 2096896) List.mem_cons_self
  rw [← hpairs, heq] at heval
  exact absurd heval.symm (by decide)

/-! ## 3. Exact Rational Proximity-Column Soundness `< 2^-128` (`(N_code, ell, Q_col)`) -/

/-- Exact passing-column ceiling matching `SuccinctShape::passing()` in `research/srpw/src/succinct.rs`:
for unique-decoding radius `e = (N_code - ell - 1) / 2`,
`passingCols N_code ell = max(N_code - e - 1, ell - 1 + e, 9 * ell - 1)`. -/
def passingCols (n_code ell : Nat) : Nat :=
  let e := (n_code - ell - 1) / 2
  max (max (n_code - e - 1) (ell - 1 + e)) (9 * ell - 1)

/-- For every even subgroup size `ell = 2 * m` (`m ≥ 1`) at rate `1/32` (`N_code = 32 * ell`),
`passingCols (32 * ell) ell = 33 * m`, giving the exact rational ratio `P / N_code = 33 / 64`. -/
theorem rate32_passing_eq (m : Nat) (hm : 1 ≤ m) :
    passingCols (32 * (2 * m)) (2 * m) = 33 * m ∧
    passingCols (32 * (2 * m)) (2 * m) * 64 = 33 * (32 * (2 * m)) := by
  dsimp only [passingCols]
  have he : (32 * (2 * m) - 2 * m - 1) / 2 = 31 * m - 1 := by omega
  rw [he]
  have h1 : 32 * (2 * m) - (31 * m - 1) - 1 = 33 * m := by omega
  have h2 : 2 * m - 1 + (31 * m - 1) = 33 * m - 2 := by omega
  have h3 : 9 * (2 * m) - 1 = 18 * m - 1 := by omega
  rw [h1, h2, h3]
  have hmax1 : max (33 * m) (33 * m - 2) = 33 * m := Nat.max_eq_left (by omega)
  have hmax2 : max (33 * m) (18 * m - 1) = 33 * m := Nat.max_eq_left (by omega)
  rw [hmax1, hmax2]
  exact ⟨rfl, by omega⟩

/-- Exact rational base inequality `33^134 * 2^128 < 64^134`, i.e., `(33 / 64)^134 < 2^-128`. -/
theorem ratio_33_64_pow_134_lt_2_neg_128 :
    33 ^ 134 * 2 ^ 128 < 64 ^ 134 := by
  decide

/-- **Obligation 3A (`rate32_query_soundness_lt_2_neg_128`):**
For EVERY even subgroup size `ell = 2 * m` (`m ≥ 1`), setting `N_code = 32 * ell` and `Q_col = 134`
gives exact rational proximity-column soundness `P^134 / N_code^134 < 2^-128`
(equivalently `P^134 * 2^128 < N_code^134`). -/
theorem rate32_query_soundness_lt_2_neg_128 (m : Nat) (hm : 1 ≤ m) :
    (passingCols (32 * (2 * m)) (2 * m)) ^ 134 * 2 ^ 128 < (32 * (2 * m)) ^ 134 := by
  have hp := (rate32_passing_eq m hm).1
  rw [hp]
  have hbase : 33 ^ 134 * 2 ^ 128 < 64 ^ 134 := ratio_33_64_pow_134_lt_2_neg_128
  have hm_pos : 0 < m ^ 134 := Nat.pow_pos (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hbase hm_pos
  have hlhs : (33 * m) ^ 134 * 2 ^ 128 = 33 ^ 134 * 2 ^ 128 * m ^ 134 := by
    rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (m ^ 134) (2 ^ 128), ← Nat.mul_assoc]
  have hrhs : (32 * (2 * m)) ^ 134 = 64 ^ 134 * m ^ 134 := by
    rw [show 32 * (2 * m) = 64 * m by omega, Nat.mul_pow]
  rw [hlhs, hrhs]
  exact hmul

/-- **Obligation 3B (`succinct_tiers_soundness_lt_2_neg_128`):**
Exact verification of BOTH stage-2 proximity-column soundness (`P^{Q_col} * 2^128 < N_code^{Q_col}`)
AND stage-1 `GF(q^6)` challenge soundness (`N_code * 2^128 < q^6`) for all four deployed
`SuccinctShape::standard_for` committee tiers (`N ≤ 32`, `N ≤ 128`, `N ≤ 512`, `N ≤ 2,048`). -/
theorem succinct_tiers_soundness_lt_2_neg_128 :
    -- Tier 0 (N <= 32, q_25 = 33,550,337): (N_code = 32768, ell = 1024, Q_col = 134)
    ((passingCols 32768 1024) ^ 134 * 2 ^ 128 < 32768 ^ 134 ∧
      32768 * 2 ^ 128 < 33550337 ^ 6) ∧
    -- Tier 1 (N <= 128, q_25 = 33,550,337): (N_code = 65536, ell = 2048, Q_col = 134)
    ((passingCols 65536 2048) ^ 134 * 2 ^ 128 < 65536 ^ 134 ∧
      65536 * 2 ^ 128 < 33550337 ^ 6) ∧
    -- Tier 2 (N <= 512, q_26 = 67,104,769): (N_code = 131072, ell = 4096, Q_col = 134)
    ((passingCols 131072 4096) ^ 134 * 2 ^ 128 < 131072 ^ 134 ∧
      131072 * 2 ^ 128 < 67104769 ^ 6) ∧
    -- Tier 3 (N <= 2048, q_27 = 134,176,769): (N_code = 262144, ell = 8192, Q_col = 134)
    ((passingCols 262144 8192) ^ 134 * 2 ^ 128 < 262144 ^ 134 ∧
      262144 * 2 ^ 128 < 134176769 ^ 6) := by
  refine ⟨⟨rate32_query_soundness_lt_2_neg_128 512 (by decide), by decide⟩,
          ⟨rate32_query_soundness_lt_2_neg_128 1024 (by decide), by decide⟩,
          ⟨rate32_query_soundness_lt_2_neg_128 2048 (by decide), by decide⟩,
          ⟨rate32_query_soundness_lt_2_neg_128 4096 (by decide), by decide⟩⟩

/-- **Falsifier (`#tooth`):** `Q_col = 134` is exact to the single column: at `Q_col = 133`,
`(33 / 64)^133 > 2^-128` (`33^133 * 2^128 > 64^133`), missing the `2^-128` soundness target. -/
#tooth tooth_qcol_133_misses_128_bit_target :
    64 ^ 133 < 33 ^ 133 * 2 ^ 128 := by
  decide

#assert_std_axioms
  sq_sub_sq
  degree9Poly_eq_factored
  degree9Poly_eq_zero_iff
  degree9_range_iff
  degree9_residues_distinct_and_reject_5
  srpw_primes_degree9_check
  tooth_composite_modulus_admits_norm5_poly9
  base9Range_sound
  compress1_exact_recovery
  reconstructTape_valid_eq
  succinct_void_never_convicts_valid
  succinct_void_fp61_witness
  tooth_compress1_fails_at_neg_M
  reconcileOpenB2C1_lt_four
  compress1_interval_exact
  reconcileInterval_narrow_le_one
  reconcileInterval_table
  reconcile_interval_exact
  reconcileInterval_partition
  reconcileInterval_partition_deployed
  tooth_rom_compact_boundary_residue_decodes_neighbour
  tooth_base9_cap_overshoots_when_q_not_1_mod_32
  compress1Interval_narrow_le_one
  rom_compact_wrap_equation_pins_seed
  ramp_wrap_equation_pins_bit
  rom_compact_evidence_seed_unique
  rom_compact_evidence_seed_exists
  ramp_evidence_bit_unique
  rom_compact_seed_recovery
  rom_compact_decrypt_seat
  rom_compact_reconstruct_eq
  rom_compact_void_never_convicts_valid
  rom_compact_void_fp61_witness
  tooth_rom_compact_noise_bound_is_load_bearing
  rom_compact_out_of_bound_key_breaks_reconstruction
  rate32_passing_eq
  ratio_33_64_pow_134_lt_2_neg_128
  rate32_query_soundness_lt_2_neg_128
  succinct_tiers_soundness_lt_2_neg_128
  tooth_qcol_133_misses_128_bit_target

end PanZk.Bushel.SuccinctOpening
