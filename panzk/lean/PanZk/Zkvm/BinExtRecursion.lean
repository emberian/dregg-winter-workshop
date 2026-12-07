import Dsig.Piop.Core
import Dsig.Piop.TwistZeroCheck
import Dsig.BinField.BinExt
import PanZk.Zkvm.BinExtVole

/-! # `PanZk.Zkvm.BinExtRecursion` — Formal Soundness of `BinExtMulCo` Frobenius Basis Tensor & Flat Block-Wide Linear `SpineStep` IVC

Formalizes the algebraic and protocol soundness theorems backing `BinExtMulCo` over
`BinExt320 = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` (`|E| = 2^320`) and Flat Block-Wide Linear `SpineStep`
recursive IVC:

1. **512-Bit Slot Basis & Canonical Tail Uniqueness (`binExtSlot_eq_iff_bits_and_tail`):**
   - Connects the 512-bit slot basis `beta(k, j) = Y^k * X^j` (`k < 5, j < 64`, padded with `0`
     on `k ∈ {5, 6, 7}`) to `PanZk.Zkvm.BinExtVole.basis`, `fromBits`, and `embBinExt320`.
   - Proves the negative tooth `tail_unconstrained_without_pad_check`: without tail-zeroing on
     `[320, 512)`, flipping bit `320` (`k = 5, j = 0`) preserves `evalSlot` and satisfies
     `evalSlot a * evalSlot b + evalSlot c = 0` on distinct 512-bit slot segments.
   - Proves positive canonical uniqueness `binExtMul_and_tail_unique`: `evalSlot a * evalSlot b +
     evalSlot c = 0` together with `∀ t ∈ [320, 512), c t = false` uniquely determines all 512
     bits of `c`.

2. **Frobenius Automorphism `GF(2)`-Linearity, `X^(2^64) = X`, Rank-1 Basis Tensor Factorization,
   and End-to-End CSR + Outer/Inner Sumcheck Soundness:**
   - Proves `GF(2)`-linearity of squaring `sq` and iterated Frobenius `frob f x = x^(2^f)` over
     any characteristic-2 `LawfulCommRing` (`frob_sumFinR_char2`) and concretely on `BinExt320`.
   - Proves `gf2_64_frob64_id : ∀ x : GF2_64, npow x (2 ^ 64) = x` (`X^(2^64) = X`), justifying
     the `(f + u) % 64` Frobenius index wrap (`tildeBetaFrob_eq_rank1_product_mod64`).
   - Connects concrete CSR `BinExtSystem` affine forms (`evalLin`, proved via `frob_evalSlot`) to
     the prover's `(9 + s)`-variable inner sumcheck weight table `stepWeightTab`
     (`innerCubeSum_eq_folded_target`) and proves that the verifier's closed-form rank-1 + tail
     weight `evalStepWeight` equals `mle (stepWeightTab ...) ρ`
     (`mle_stepWeightTab_eq_evalStepWeight`).
   - Aligns the challenge draw order with `binext_mul.rs` (`tau_i → r_i → finals → γ → tau_tail → ρ`,
     with `γ` drawn before `tau_tail`) and proves end-to-end round-by-round soundness
     `binExtMul_end_to_end_sound_binExt320` including the `(9 + s)`-round degree-2 inner sumcheck
     error `2 * (9 + s) / 2^320` for a total error of `(4 * m + 3 * s + 29) / 2^320` down to the
     final PCS claim `mle (slotBits slots) ρ`.

3. **Flat Block-Wide Linear `SpineStep` IVC + SIMD Batch Soundness
   (`flatSpineStep_implies_chained_steps`, `missing_stepVk_pin_allows_rogue_history`,
   `flat_step_vs_binary_scan_merkle_openings`):**
   - Models `StepStmt`, `ValidBatch B StepRel prevState currentState`, and `ValidSpineStep` where
     each block verifies `1` parent proof `π_{h-1}` (`p.stepVk = self.stepVk` avoiding circular VK
     hashing) plus a `B`-lane SIMD batch of transitions `B_h`.
   - Proves `flatSpineStep_implies_chained_steps`: any valid `StepStmt` at `height = h` guarantees
     `totalTxs = (h + 1) * B` and an unbroken `(h + 1) * B`-step `StepRel` execution chain from
     `genesisState` to `currentState`.
   - Proves the negative tooth `missing_stepVk_pin_allows_rogue_history` and the algebraic IOP cost
     separation `flat_step_vs_binary_scan_merkle_openings` (`1` parent `BinPcs` opening vs
     `2 * (B - 1)` child `BinPcs` openings across `B - 1` merge proofs, e.g. `1` vs `126` at `B = 64`). -/

namespace PanZk.Zkvm.BinExtRecursion

open Dsig.Piop Dsig.BinField
open PanZk.Zkvm.VoleQs PanZk.Zkvm.BinExtVole

set_option autoImplicit false

/-! ## 1. Finite Indexed Sums/Products & `BinExt320` 512-Bit Slot Basis -/

/-- Polymorphic finite sum `∑_{i : Fin n} f i` over any `CommRingOps R`. -/
def sumFinR {R : Type} [CommRingOps R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => CommRingOps.zero
  | n + 1, f =>
    CommRingOps.add
      (sumFinR n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Polymorphic finite product `∏_{i : Fin n} f i` over any `CommRingOps R`. -/
def prodFinR {R : Type} [CommRingOps R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => CommRingOps.one
  | n + 1, f =>
    CommRingOps.mul
      (prodFinR n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite sum `∑_{i : Fin n} f i` in `BinExt320`. -/
abbrev sumFin (n : Nat) (f : Fin n → BinExt320) : BinExt320 := sumFinR n f

/-- Finite product `∏_{i : Fin n} f i` in `BinExt320`. -/
abbrev prodFin (n : Nat) (f : Fin n → BinExt320) : BinExt320 := prodFinR n f

theorem sumFinR_congr {R : Type} [CommRingOps R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i : Fin n, f i = g i) : sumFinR n f = sumFinR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinR]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem prodFinR_congr {R : Type} [CommRingOps R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i : Fin n, f i = g i) : prodFinR n f = prodFinR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinR]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFinR_eq_sumE (n : Nat) (g : Nat → BinExt320) :
    sumFinR n (fun i => g i.val) = sumE n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFinR n (fun i => g i.val) + g n = sumE n g + g n
    rw [ih]

theorem sumFinR_eq_sumE_dite (n : Nat) (f : Fin n → BinExt320) :
    sumFinR n f = sumE n (fun idx => if h : idx < n then f ⟨idx, h⟩ else 0) := by
  rw [← sumFinR_eq_sumE]
  apply sumFinR_congr
  intro i
  split
  · rfl
  · next hnot => exact absurd i.isLt hnot

/-- Base-field generator `X ∈ GF(2^64) = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)` embedded into
`BinExt320 = GF(2^64)[Y]/(Y^5 + Y^2 + 1)`. -/
def X : BinExt320 := BinExt320.ofWords 2 0 0 0 0

/-- Extension generator `Y ∈ GF(2^64)[Y]/(Y^5 + Y^2 + 1)`. -/
def Y : BinExt320 := BinExt320.Y

/-- Canonical ring embedding `GF(2^64) ↪ BinExt320`. -/
def embGF64 (w : GF2_64) : BinExt320 := red mExt (Pol.C w)

private theorem embGF64_one : embGF64 CommRingOps.one = 1 := by
  unfold embGF64
  rw [Pol.C_one, red_one]
  rfl

private theorem embGF64_mul (a b : GF2_64) :
    embGF64 (CommRingOps.mul a b) = embGF64 a * embGF64 b := by
  unfold embGF64
  rw [Pol.C_mul, red_mul]
  rfl

private theorem embGF64_npow (a : GF2_64) (j : Nat) :
    embGF64 (npow a j) = (embGF64 a) ^ j :=
  map_npow embGF64 embGF64_mul embGF64_one a j

private def singleLimb (w : GF2_64) : Nat → BinExt320
  | 0 => ⟨[w, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero], rfl⟩
  | 1 => ⟨[CommRingOps.zero, w, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero], rfl⟩
  | 2 => ⟨[CommRingOps.zero, CommRingOps.zero, w, CommRingOps.zero, CommRingOps.zero], rfl⟩
  | 3 => ⟨[CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, w, CommRingOps.zero], rfl⟩
  | _ => ⟨[CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, w], rfl⟩

private theorem embGF64_eq_singleLimb0 (w : GF2_64) : embGF64 w = singleLimb w 0 := by
  unfold embGF64
  have hpeq : Pol.C w = Pol.mk (singleLimb w 0).1 :=
    Pol.sound fun n => by
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
              cases n <;> rfl
  rw [hpeq, red_mk_val]

private theorem embGF64_X : embGF64 GF2_64.X = X := by
  rw [embGF64_eq_singleLimb0]
  apply K.ext
  have h2lt : 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (by decide : 2 ≤ 2 ^ 1)
    (Nat.pow_lt_pow_right (by decide) (by decide : 1 < 64))
  have h0lt : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have h2 : GF2_64.ofNat 2 = GF2_64.X := GF2_64.ext (Nat.mod_eq_of_lt h2lt)
  have h0 : GF2_64.ofNat 0 = CommRingOps.zero := GF2_64.ext (Nat.mod_eq_of_lt h0lt)
  change [GF2_64.X, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero] =
    [GF2_64.ofNat 2, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0]
  rw [h2, h0]

private theorem gf64_X_npow :
    ∀ (j : Nat) (hj : j < 64),
      npow GF2_64.X j = ⟨2 ^ j, Nat.pow_lt_pow_right (by omega) hj⟩
  | 0, _ => rfl
  | j + 1, hj => by
    have hj63 : j < 63 := by omega
    have hj64 : j < 64 := by omega
    rw [npow, gf64_X_npow j hj64]
    apply GF2_64.toK_inj
    rw [GF2_64.toK_mul, GF2_64.toK_X]
    change CommRingOps.mul (K.X GF64.m64) (GF64.toKN (2 ^ j)) = GF64.toKN (2 ^ (j + 1))
    rw [K.X_mul, ← GF64.toKN_mulX]
    congr 1
    unfold GF64.mulX GF64.shl64 GF64.mask64
    have hlt63 : 2 ^ j < 2 ^ 63 := Nat.pow_lt_pow_right (by omega) hj63
    have htb : (2 ^ j).testBit 63 = false := Nat.testBit_lt_two_pow hlt63
    have hshl : ((2 ^ j) <<< 1) &&& (2 ^ 64 - 1) = 2 ^ (j + 1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj)]
    rw [htb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, hshl]

private theorem zero_cons_peq_singleLimb (w : GF2_64) (k : Nat) (hk : k < 4) :
    Pol.mk (CommRingOps.zero :: (singleLimb w k).1) = Pol.mk (singleLimb w (k + 1)).1 := by
  apply Pol.sound
  intro n
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
              cases n <;> rfl

private theorem npow_Y_eq_singleLimb :
    ∀ (k : Nat), k < 5 → npow Y k = singleLimb CommRingOps.one k
  | 0, _ => embGF64_one.symm.trans (embGF64_eq_singleLimb0 CommRingOps.one)
  | k + 1, hk => by
    have hk4 : k < 4 := by omega
    rw [npow, npow_Y_eq_singleLimb k (by omega)]
    change CommRingOps.mul (red mExt Pol.X) (singleLimb CommRingOps.one k) = _
    rw [← red_mk_val mExt (singleLimb CommRingOps.one k), ← red_mul, ← Pol.mk_zero_cons,
      zero_cons_peq_singleLimb _ k hk4, red_mk_val]

private theorem smul_Y_pow (w : GF2_64) (k : Nat) (hk : k < 5) :
    (Y ^ k) * embGF64 w = singleLimb w k := by
  have hcomm : (Y ^ k) * embGF64 w = K.smul mExt w (npow Y k) := by
    change CommRingOps.mul (npow Y k) (red mExt (Pol.C w)) = K.smul mExt w (npow Y k)
    rw [LawfulCommRing.mul_comm, K.C_mul]
  rw [hcomm, npow_Y_eq_singleLimb k hk]
  have hm1 : CommRingOps.mul w CommRingOps.one = w := LawfulCommRing.mul_one w
  have hm0 : CommRingOps.mul w CommRingOps.zero = CommRingOps.zero := LawfulCommRing.mul_zero w
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · apply K.ext
    change [CommRingOps.mul w CommRingOps.one, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero] = _
    rw [hm1, hm0]; rfl
  · apply K.ext
    change [CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.one,
      CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero] = _
    rw [hm1, hm0]; rfl
  · apply K.ext
    change [CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.one, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero] = _
    rw [hm1, hm0]; rfl
  · apply K.ext
    change [CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.one,
      CommRingOps.mul w CommRingOps.zero] = _
    rw [hm1, hm0]; rfl
  · apply K.ext
    change [CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.zero, CommRingOps.mul w CommRingOps.zero,
      CommRingOps.mul w CommRingOps.one] = _
    rw [hm1, hm0]; rfl

private theorem limbOf_singleLimb (w : GF2_64) (k l : Nat) (hk : k < 5) (hl : l < 5) :
    limbOf (singleLimb w k) l = if l = k then w.val else 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  rfl

/-- Exact bridge between the monomial basis `Y^k * X^j` and `PanZk.Zkvm.BinExtVole.basis (64*k + j)`. -/
theorem pow_Y_mul_pow_X_eq_basis (k j : Nat) (hk : k < 5) (hj : j < 64) :
    Y ^ k * X ^ j = basis (64 * k + j) := by
  rw [← embGF64_X, ← embGF64_npow, gf64_X_npow j hj, smul_Y_pow _ k hk]
  apply ext_coord
  intro c hc
  rw [basis, coord_fromBits _ c hc]
  unfold coord
  have hl5 : c / 64 < 5 := by omega
  have hmod : c % 64 < 64 := Nat.mod_lt c (by omega)
  have hdivmod : 64 * (c / 64) + c % 64 = c := Nat.div_add_mod c 64
  rw [limbOf_singleLimb _ k (c / 64) hk hl5]
  by_cases hlk : c / 64 = k
  · rw [ite_eq_left hlk, Nat.testBit_two_pow]
    apply decide_eq_decide.mpr
    omega
  · rw [ite_eq_right hlk, Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm

/-- Two-dimensional `(k, j)` basis tensor for a 512-bit `BinExtMulCo` slot (`k : Fin 8`, `j : Fin 64`):
`beta k j = Y^k * X^j` on the 5 active limbs `k < 5` (`320` bits) and `0` on the 3 padding limbs
`k ∈ {5, 6, 7}` (`192` tail bits). -/
def beta (k : Fin 8) (j : Fin 64) : BinExt320 :=
  if k.val < 5 then Y ^ k.val * X ^ j.val else 0

/-- Flat 512-bit slot basis `β_b` (`b : Fin 512`): `Y^(b / 64) * X^(b % 64)` for `b < 320`, and
`0` on the high 192 padding bits `320 ≤ b < 512`. -/
def slotBasis (b : Fin 512) : BinExt320 :=
  if b.val < 320 then Y ^ (b.val / 64) * X ^ (b.val % 64) else 0

theorem slotBasis_eq_beta (b : Fin 512) :
    slotBasis b = beta ⟨b.val / 64, by omega⟩ ⟨b.val % 64, Nat.mod_lt _ (by omega)⟩ := by
  unfold slotBasis beta
  by_cases hb : b.val < 320
  · have hk : b.val / 64 < 5 := by omega
    rw [ite_eq_left hb, ite_eq_left hk]
  · have hk : ¬ b.val / 64 < 5 := by omega
    rw [ite_eq_right hb, ite_eq_right hk]

theorem beta_eq_slotBasis (k : Fin 8) (j : Fin 64) :
    beta k j = slotBasis ⟨64 * k.val + j.val, by omega⟩ := by
  rw [slotBasis_eq_beta]
  congr 1
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only; omega

theorem slotBasis_eq_voleBasis (b : Fin 512) :
    slotBasis b = if b.val < 320 then basis b.val else 0 := by
  unfold slotBasis
  by_cases hb : b.val < 320
  · rw [ite_eq_left hb, ite_eq_left hb]
    have hk : b.val / 64 < 5 := by omega
    have hj : b.val % 64 < 64 := Nat.mod_lt _ (by omega)
    rw [pow_Y_mul_pow_X_eq_basis _ _ hk hj, show 64 * (b.val / 64) + b.val % 64 = b.val by omega]
  · rw [ite_eq_right hb, ite_eq_right hb]

/-- Evaluate a 512-bit slot `s : Fin 512 → Bool` into `BinExt320` via `∑_{b : Fin 512} s(b) • β_b`. -/
def evalSlot (s : Fin 512 → Bool) : BinExt320 :=
  sumFin 512 fun b => (bit (s b) : BinExt320) * slotBasis b

/-- Canonical tail-zeroing predicate on a 512-bit slot: all 192 high bits `[320, 512)` are `false`. -/
def TailZero (s : Fin 512 → Bool) : Prop :=
  ∀ t : Fin 512, 320 ≤ t.val → s t = false

/-- Canonical 512-bit encoding of `x : BinExt320`: low 320 coordinates from `coord x`, high 192 bits `false`. -/
def canonicalSlot (x : BinExt320) : Fin 512 → Bool :=
  fun b => if b.val < 320 then coord x b.val else false

theorem evalSlot_eq_sum320 (s : Fin 512 → Bool) :
    evalSlot s = sumE 320 (fun c =>
      (bit (if h : c < 512 then s ⟨c, h⟩ else false) : BinExt320) * basis c) := by
  unfold evalSlot sumFin
  rw [sumFinR_eq_sumE_dite]
  have hcongr512 :
      sumE 512 (fun idx => if h : idx < 512 then (bit (s ⟨idx, h⟩) : BinExt320) * slotBasis ⟨idx, h⟩ else 0) =
      sumE 512 (fun idx => if h : idx < 320 then (bit (s ⟨idx, by omega⟩) : BinExt320) * basis idx else 0) := by
    apply sumE_congr
    intro idx hidx
    rw [dite_eq_left hidx, slotBasis_eq_voleBasis]
    by_cases hb : idx < 320
    · rw [ite_eq_left hb, dite_eq_left hb]
    · rw [ite_eq_right hb, dite_eq_right hb]
      grind
  rw [hcongr512]
  have hsplit : ∀ m, 320 ≤ m →
      sumE m (fun idx => if h : idx < 320 then (bit (s ⟨idx, by omega⟩) : BinExt320) * basis idx else 0) =
        sumE 320 (fun idx => if h : idx < 320 then (bit (s ⟨idx, by omega⟩) : BinExt320) * basis idx else 0) := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = 320 + d := ⟨m - 320, by omega⟩
    induction d with
    | zero => rfl
    | succ d ih =>
      have hnot : ¬ (320 + d < 320) := by omega
      rw [Nat.add_succ]
      change sumE (320 + d) (fun idx => if h : idx < 320 then (bit (s ⟨idx, by omega⟩) : BinExt320) * basis idx else 0) +
          (if h : 320 + d < 320 then (bit (s ⟨320 + d, by omega⟩) : BinExt320) * basis (320 + d) else 0) = _
      rw [dite_eq_right hnot, ih (by omega)]
      grind
  rw [hsplit 512 (by omega)]
  apply sumE_congr
  intro c hc
  have hc512 : c < 512 := by omega
  rw [dite_eq_left hc, dite_eq_left hc512]

/-- Exact bridge from `evalSlot` to `fromBits` (`from_words`). -/
theorem evalSlot_eq_fromBits (s : Fin 512 → Bool) :
    evalSlot s = fromBits (fun c => if h : c < 512 then s ⟨c, h⟩ else false) := by
  rw [evalSlot_eq_sum320]
  let g : Nat → Bool := fun c => if h : c < 512 then s ⟨c, h⟩ else false
  have h1 := sum_coord_basis (fromBits g)
  rw [← h1]
  apply sumE_congr
  intro c hc
  rw [coord_fromBits g c hc]

/-- Exact bridge from `evalSlot` on `n.testBit` to `embBinExt320 n`. -/
theorem evalSlot_testBit_eq_embBinExt320 (n : Nat) :
    evalSlot (fun b => n.testBit b.val) = embBinExt320 n := by
  rw [evalSlot_eq_fromBits]
  apply ext_coord
  intro c hc
  rw [coord_fromBits _ c hc, embBinExt320, coord_fromBits _ c hc]
  have hc512 : c < 512 := by omega
  exact dite_eq_left hc512

theorem coord_evalSlot (s : Fin 512 → Bool) (c : Nat) (hc : c < 320) :
    coord (evalSlot s) c = s ⟨c, by omega⟩ := by
  rw [evalSlot_eq_fromBits, coord_fromBits _ c hc]
  have hc512 : c < 512 := by omega
  exact dite_eq_left hc512

theorem evalSlot_canonicalSlot (x : BinExt320) :
    evalSlot (canonicalSlot x) = x := by
  apply ext_coord
  intro c hc
  rw [coord_evalSlot _ c hc]
  exact ite_eq_left hc

theorem tailZero_canonicalSlot (x : BinExt320) :
    TailZero (canonicalSlot x) := by
  intro t ht
  have hnot : ¬ t.val < 320 := by omega
  exact ite_eq_right hnot

/-- Two 512-bit slots evaluate to the same `BinExt320` element iff they agree on `[0, 320)`. -/
theorem evalSlot_eq_iff_low320_eq (s₁ s₂ : Fin 512 → Bool) :
    evalSlot s₁ = evalSlot s₂ ↔ ∀ b : Fin 512, b.val < 320 → s₁ b = s₂ b := by
  constructor
  · intro heq b hb
    have hc := congrArg (fun x => coord x b.val) heq
    rwa [coord_evalSlot s₁ b.val hb, coord_evalSlot s₂ b.val hb] at hc
  · intro hlow
    apply ext_coord
    intro c hc
    rw [coord_evalSlot s₁ c hc, coord_evalSlot s₂ c hc]
    exact hlow ⟨c, by omega⟩ hc

/-- **Canonical 512-Bit Slot Representation Equivalence (`binExtSlot_eq_iff_bits_and_tail`).**
Under the high-192-bit tail-zeroing invariant (`TailZero`), `evalSlot` is injective on all 512 bits:
two tail-zeroed 512-bit slots evaluate to the same `BinExt320` element if and only if they are
bit-for-bit identical across all 512 positions. -/
theorem binExtSlot_eq_iff_bits_and_tail (s₁ s₂ : Fin 512 → Bool)
    (ht₁ : TailZero s₁) (ht₂ : TailZero s₂) :
    evalSlot s₁ = evalSlot s₂ ↔ s₁ = s₂ := by
  rw [evalSlot_eq_iff_low320_eq]
  constructor
  · intro hlow
    funext b
    by_cases hb : b.val < 320
    · exact hlow b hb
    · have hge : 320 ≤ b.val := by omega
      rw [ht₁ b hge, ht₂ b hge]
  · intro heq b _
    rw [heq]

/-- Flip bit `320` (`k = 5, j = 0`, the first padding bit in limb 5) of a 512-bit slot. -/
def flipBit320 (s : Fin 512 → Bool) : Fin 512 → Bool :=
  fun b => if b.val = 320 then !s b else s b

theorem evalSlot_flipBit320 (s : Fin 512 → Bool) :
    evalSlot (flipBit320 s) = evalSlot s := by
  rw [evalSlot_eq_iff_low320_eq]
  intro b hb
  have hne : b.val ≠ 320 := by omega
  exact ite_eq_right hne

/-- **Negative Tooth (`tail_unconstrained_without_pad_check`).**
Without the tail-zeroing check on `[320, 512)`, flipping bit `320` (`k = 5, j = 0`) of any valid
product slot `c` preserves `evalSlot c` and continues to satisfy `evalSlot a * evalSlot b + evalSlot c = 0`,
producing two distinct 512-bit table segments (`flipBit320 c ≠ c`) for the same multiplication! -/
theorem tail_unconstrained_without_pad_check (a b c : Fin 512 → Bool)
    (hmul : evalSlot a * evalSlot b + evalSlot c = 0) :
    let b320 : Fin 512 := ⟨64 * 5 + 0, by omega⟩
    let c' := flipBit320 c
    c' b320 ≠ c b320 ∧
    c' ≠ c ∧
    evalSlot c' = evalSlot c ∧
    evalSlot a * evalSlot b + evalSlot c' = 0 := by
  intro b320 c'
  have hflipAt : c' b320 ≠ c b320 := by
    show (if (320 : Nat) = 320 then !c b320 else c b320) ≠ c b320
    cases c b320 <;> decide
  have hne : c' ≠ c := fun heq => hflipAt (congrFun heq b320)
  have heval : evalSlot c' = evalSlot c := evalSlot_flipBit320 c
  refine ⟨hflipAt, hne, heval, ?_⟩
  rw [heval]
  exact hmul

/-- Concrete unconditional witness of `tail_unconstrained_without_pad_check` on `X * Y` in `BinExt320`:
exhibits explicit `a, b, c, c' : Fin 512 → Bool` with `c ≠ c'` (differing at bit `320`) that both
satisfy `evalSlot a * evalSlot b + evalSlot c = 0` and `evalSlot a * evalSlot b + evalSlot c' = 0`. -/
theorem tail_unconstrained_concrete_witness :
    ∃ a b c c' : Fin 512 → Bool,
      c ⟨320, by omega⟩ = false ∧
      c' ⟨320, by omega⟩ = true ∧
      c ≠ c' ∧
      evalSlot a * evalSlot b + evalSlot c = 0 ∧
      evalSlot a * evalSlot b + evalSlot c' = 0 := by
  let a := canonicalSlot X
  let b := canonicalSlot Y
  let c := canonicalSlot (X * Y)
  let c' := flipBit320 c
  have hmul : evalSlot a * evalSlot b + evalSlot c = 0 := by
    rw [evalSlot_canonicalSlot, evalSlot_canonicalSlot, evalSlot_canonicalSlot]
    exact binExt_add_self (X * Y)
  have htooth := tail_unconstrained_without_pad_check a b c hmul
  refine ⟨a, b, c, c', ?_, ?_, htooth.2.1.symm, hmul, htooth.2.2.2⟩
  · show (if (320 : Nat) < 320 then coord (X * Y) 320 else false) = false
    decide
  · show (if (320 : Nat) = 320 then !(if (320 : Nat) < 320 then coord (X * Y) 320 else false)
          else (if (320 : Nat) < 320 then coord (X * Y) 320 else false)) = true
    decide

private theorem eq_of_add_eq_zero_binExt {u v : BinExt320} (h : u + v = 0) : v = u := by
  grind

/-- Exact closed-form bit characterization of `evalSlot a * evalSlot b + evalSlot c = 0` with tail-zeroing:
`c` satisfies both constraints if and only if `c = canonicalSlot (evalSlot a * evalSlot b)`. -/
theorem binExtMul_and_tail_iff_canonical (a b c : Fin 512 → Bool) :
    (evalSlot a * evalSlot b + evalSlot c = 0 ∧ ∀ t : Fin 512, 320 ≤ t.val → c t = false) ↔
      c = canonicalSlot (evalSlot a * evalSlot b) := by
  constructor
  · rintro ⟨hmul, htail⟩
    have heval : evalSlot c = evalSlot a * evalSlot b := eq_of_add_eq_zero_binExt hmul
    rw [← evalSlot_canonicalSlot (evalSlot a * evalSlot b)] at heval
    exact (binExtSlot_eq_iff_bits_and_tail c _ htail (tailZero_canonicalSlot _)).mp heval
  · rintro rfl
    refine ⟨?_, tailZero_canonicalSlot _⟩
    rw [evalSlot_canonicalSlot]
    exact binExt_add_self (evalSlot a * evalSlot b)

/-- **Positive Canonical Uniqueness (`binExtMul_and_tail_unique`).**
For ANY boolean slot assignments `a, b, c₁, c₂ : Fin 512 → Bool`, the `BinExt320` product relation
`evalSlot a * evalSlot b + evalSlot c = 0` together with the tail-zeroing constraint
`∀ t ∈ [320, 512), c t = false` uniquely determines all 512 bits of `c` (`c₁ = c₂`). -/
theorem binExtMul_and_tail_unique (a b c₁ c₂ : Fin 512 → Bool)
    (hmul₁ : evalSlot a * evalSlot b + evalSlot c₁ = 0)
    (htail₁ : ∀ t : Fin 512, 320 ≤ t.val → c₁ t = false)
    (hmul₂ : evalSlot a * evalSlot b + evalSlot c₂ = 0)
    (htail₂ : ∀ t : Fin 512, 320 ≤ t.val → c₂ t = false) :
    c₁ = c₂ := by
  have h1 := (binExtMul_and_tail_iff_canonical a b c₁).mp ⟨hmul₁, htail₁⟩
  have h2 := (binExtMul_and_tail_iff_canonical a b c₂).mp ⟨hmul₂, htail₂⟩
  exact h1.trans h2.symm

/-- Existence and uniqueness formulation of `binExtMul_and_tail_unique`. -/
theorem binExtMul_and_tail_exists_unique (a b : Fin 512 → Bool) :
    ∃ c : Fin 512 → Bool,
      (evalSlot a * evalSlot b + evalSlot c = 0 ∧ ∀ t : Fin 512, 320 ≤ t.val → c t = false) ∧
      ∀ c' : Fin 512 → Bool,
        (evalSlot a * evalSlot b + evalSlot c' = 0 ∧ ∀ t : Fin 512, 320 ≤ t.val → c' t = false) →
        c' = c := by
  refine ⟨canonicalSlot (evalSlot a * evalSlot b), ?_, ?_⟩
  · exact (binExtMul_and_tail_iff_canonical a b _).mpr rfl
  · intro c' hc'
    exact (binExtMul_and_tail_iff_canonical a b c').mp hc'

/-! ## 2. Frobenius `GF(2)`-Linearity, Rank-1 Basis Tensor Factorization & Combined Soundness -/

/-- Characteristic-2 ring predicate (`1 + 1 = 0`). -/
abbrev IsChar2Ring (R : Type) [CommRingOps R] : Prop :=
  CommRingOps.add (CommRingOps.one : R) CommRingOps.one = CommRingOps.zero

theorem binExt320_isChar2 : IsChar2Ring BinExt320 :=
  binExt_add_self CommRingOps.one

/-- Frobenius squaring `sq x = x * x`. -/
def sq {R : Type} [CommRingOps R] (x : R) : R :=
  CommRingOps.mul x x

/-- Iterated Frobenius automorphism `frob f x = x^(2^f)` (`f` squarings). -/
def frob {R : Type} [CommRingOps R] (f : Nat) (x : R) : R :=
  sqIter x f

theorem frob_eq_npow {R : Type} [LawfulCommRing R] (f : Nat) (x : R) :
    frob f x = npow x (2 ^ f) :=
  sqIter_eq x f

theorem frob_eq_pow_binExt320 (f : Nat) (x : BinExt320) :
    frob f x = x ^ (2 ^ f) :=
  sqIter_eq x f

theorem sq_zero {R : Type} [LawfulCommRing R] :
    sq (CommRingOps.zero : R) = CommRingOps.zero :=
  LawfulCommRing.zero_mul _

theorem sq_one {R : Type} [LawfulCommRing R] :
    sq (CommRingOps.one : R) = CommRingOps.one :=
  LawfulCommRing.one_mul _

theorem sq_mul {R : Type} [LawfulCommRing R] (x y : R) :
    sq (CommRingOps.mul x y) = CommRingOps.mul (sq x) (sq y) := by
  unfold sq
  rw [LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc y x y,
    LawfulCommRing.mul_comm y x, LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc]

/-- Characteristic-2 freshman's dream (`(x + y)^2 = x^2 + y^2`) over any `LawfulCommRing`. -/
theorem sq_add_char2 {R : Type} [LawfulCommRing R] (hchar2 : IsChar2Ring R) (x y : R) :
    sq (CommRingOps.add x y) = CommRingOps.add (sq x) (sq y) := by
  have hself : ∀ z : R, CommRingOps.add z z = CommRingOps.zero := fun z => by
    have h1 : CommRingOps.add z z =
        CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one) z := by
      rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul]
    rw [h1, hchar2, LawfulCommRing.zero_mul]
  unfold sq
  rw [LawfulCommRing.left_distrib, LawfulCommRing.right_distrib, LawfulCommRing.right_distrib,
    LawfulCommRing.mul_comm y x,
    LawfulCommRing.add_assoc (CommRingOps.mul x x),
    ← LawfulCommRing.add_assoc (CommRingOps.mul x y) (CommRingOps.mul x y),
    hself (CommRingOps.mul x y), LawfulCommRing.zero_add]

theorem frob_zero {R : Type} [LawfulCommRing R] :
    ∀ f : Nat, frob f (CommRingOps.zero : R) = CommRingOps.zero
  | 0 => rfl
  | f + 1 => by
    unfold frob
    rw [sqIter, LawfulCommRing.zero_mul]
    exact frob_zero f

theorem frob_one {R : Type} [LawfulCommRing R] :
    ∀ f : Nat, frob f (CommRingOps.one : R) = CommRingOps.one
  | 0 => rfl
  | f + 1 => by
    unfold frob
    rw [sqIter, LawfulCommRing.one_mul]
    exact frob_one f

theorem frob_mul {R : Type} [LawfulCommRing R] (f : Nat) :
    ∀ x y : R, frob f (CommRingOps.mul x y) = CommRingOps.mul (frob f x) (frob f y) := by
  induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro x y
    unfold frob
    rw [sqIter, sqIter, sqIter]
    change frob f (sq (CommRingOps.mul x y)) = CommRingOps.mul (frob f (sq x)) (frob f (sq y))
    rw [sq_mul, ih]

theorem frob_add_char2 {R : Type} [LawfulCommRing R] (hchar2 : IsChar2Ring R) (f : Nat) :
    ∀ x y : R, frob f (CommRingOps.add x y) = CommRingOps.add (frob f x) (frob f y) := by
  induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro x y
    unfold frob
    rw [sqIter, sqIter, sqIter]
    change frob f (sq (CommRingOps.add x y)) = CommRingOps.add (frob f (sq x)) (frob f (sq y))
    rw [sq_add_char2 hchar2, ih]

theorem frob_bitVal {R : Type} [LawfulCommRing R] (f : Nat) (b : Bool) :
    frob f (Dsig.Piop.Twist.bitVal b : R) = Dsig.Piop.Twist.bitVal b := by
  cases b
  · exact frob_zero f
  · exact frob_one f

theorem frob_bitVal_smul {R : Type} [LawfulCommRing R] (f : Nat) (b : Bool) (x : R) :
    frob f (CommRingOps.mul (Dsig.Piop.Twist.bitVal b : R) x) =
      CommRingOps.mul (Dsig.Piop.Twist.bitVal b : R) (frob f x) := by
  rw [frob_mul, frob_bitVal]

/-- **Polymorphic `GF(2)`-Linearity of Iterated Frobenius (`frob_sumFinR_char2`).**
Over ANY characteristic-2 `LawfulCommRing R`, `frob f` commutes with arbitrary `GF(2)`-linear
combinations `∑_{b < n} bit_b • β_b`. -/
theorem frob_sumFinR_char2 {R : Type} [LawfulCommRing R] (hchar2 : IsChar2Ring R) (f : Nat) :
    ∀ (n : Nat) (bits : Fin n → Bool) (β : Fin n → R),
      frob f (sumFinR n (fun b => CommRingOps.mul (Dsig.Piop.Twist.bitVal (bits b)) (β b))) =
        sumFinR n (fun b => CommRingOps.mul (Dsig.Piop.Twist.bitVal (bits b)) (frob f (β b)))
  | 0, _, _ => frob_zero f
  | n + 1, bits, β => by
    simp only [sumFinR]
    rw [frob_add_char2 hchar2,
      frob_sumFinR_char2 hchar2 f n
        (fun i => bits ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => β ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      frob_bitVal_smul]

private theorem bit_eq_bitVal_binExt320 (b : Bool) :
    (bit b : BinExt320) = Dsig.Piop.Twist.bitVal b := by
  cases b <;> rfl

/-- Concrete `GF(2)`-linearity of `frob f` over the 320-bit basis of `BinExt320`:
`frob f (∑_{b < 320} bit_b • basis b) = ∑_{b < 320} bit_b • frob f (basis b)`. -/
theorem frob_binExt320_sum320 (f : Nat) (bits : Fin 320 → Bool) :
    frob f (sumFin 320 (fun b => (bit (bits b) : BinExt320) * basis b.val)) =
      sumFin 320 (fun b => (bit (bits b) : BinExt320) * frob f (basis b.val)) := by
  simp only [bit_eq_bitVal_binExt320]
  exact frob_sumFinR_char2 binExt320_isChar2 f 320 bits (fun b => basis b.val)

/-- Concrete `GF(2)`-linearity of `frob f` on `evalSlot s` (`512`-bit slot). -/
theorem frob_evalSlot (f : Nat) (s : Fin 512 → Bool) :
    frob f (evalSlot s) = sumFin 512 (fun b => (bit (s b) : BinExt320) * frob f (slotBasis b)) := by
  unfold evalSlot
  simp only [bit_eq_bitVal_binExt320]
  exact frob_sumFinR_char2 binExt320_isChar2 f 512 s slotBasis

/-! ### Exact Rank-1 Basis Tensor Factorization (`tildeBetaFrob_eq_rank1_product`) -/

/-- Multilinear equality kernel on `d` coordinates at bit-pattern of `idx : Nat` in `BinExt320`. -/
def eqBits (d : Nat) (r : Fin d → BinExt320) (idx : Nat) : BinExt320 :=
  prodFinR d (fun u => if idx.testBit u.val then r u else 1 + r u)

/-- Multilinear equality kernel `eq_d(r, idx)` for `r : Fin d → BinExt320`, `idx : Fin (2^d)`. -/
def eqFin (d : Nat) (r : Fin d → BinExt320) (idx : Fin (2 ^ d)) : BinExt320 :=
  eqBits d r idx.val

/-- 3-variable high-limb equality kernel `eq3(ρ_hi, k)` (`k : Fin 8`). -/
abbrev eq3 (rho_hi : Fin 3 → BinExt320) (k : Fin 8) : BinExt320 :=
  eqFin 3 rho_hi k

/-- 6-variable intra-limb equality kernel `eq6(ρ_lo, j)` (`j : Fin 64`). -/
abbrev eq6 (rho_lo : Fin 6 → BinExt320) (j : Fin 64) : BinExt320 :=
  eqFin 6 rho_lo j

private theorem sumE_add_split (a : Nat) :
    ∀ (b : Nat) (g : Nat → BinExt320),
      sumE (a + b) g = sumE a g + sumE b (fun j => g (a + j))
  | 0, g => by simp [sumE]; grind
  | b + 1, g => by
    rw [Nat.add_succ, sumE, sumE_add_split a b g, sumE]
    grind

private theorem sumE_mul_right (n : Nat) (f : Nat → BinExt320) (c : BinExt320) :
    sumE n (fun i => f i * c) = sumE n f * c := by
  induction n with
  | zero => simp [sumE]; grind
  | succ n ih => simp only [sumE, ih]; grind

private theorem pow_add_binExt (z : BinExt320) (m n : Nat) :
    z ^ (m + n) = z ^ m * z ^ n :=
  npow_add z m n

private theorem mul_pow_binExt (a b : BinExt320) :
    ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => (LawfulCommRing.one_mul CommRingOps.one).symm
  | n + 1 => by
    change (a * b) * (a * b) ^ n = (a * a ^ n) * (b * b ^ n)
    rw [mul_pow_binExt a b n]
    grind

private theorem pow_mul_comm_binExt (a : BinExt320) (k n : Nat) :
    (a ^ k) ^ n = (a ^ n) ^ k := by
  induction k with
  | zero =>
    have h1 : ∀ m : Nat, (1 : BinExt320) ^ m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => change (1 : BinExt320) * (1 : BinExt320) ^ m = 1; rw [ih]; grind
    change (1 : BinExt320) ^ n = 1
    exact h1 n
  | succ k ih =>
    change (a * a ^ k) ^ n = a ^ n * (a ^ n) ^ k
    rw [mul_pow_binExt, ih]

private theorem eqBits_low_congr (d : Nat) (r : Fin d → BinExt320) {x y : Nat}
    (h : ∀ u < d, x.testBit u = y.testBit u) :
    eqBits d r x = eqBits d r y := by
  unfold eqBits
  apply prodFinR_congr
  intro u
  rw [h u.val u.isLt]

/-- General `d`-variable geometric-basis tensor identity:
`∑_{j < 2^d} eq_d(r, j) * z^j = ∏_{u : Fin d} ((1 + r u) + r u * z^(2^u))`. -/
theorem sum_eqFin_pow_eq_prod (d : Nat) (r : Fin d → BinExt320) (z : BinExt320) :
    sumFinR (2 ^ d) (fun j => eqFin d r j * z ^ j.val) =
      prodFinR d (fun u => (1 + r u) + r u * z ^ (2 ^ u.val)) := by
  suffices hE : ∀ (d : Nat) (r : Fin d → BinExt320),
      sumE (2 ^ d) (fun j => eqBits d r j * z ^ j) =
        prodFinR d (fun u => (1 + r u) + r u * z ^ (2 ^ u.val)) by
    rw [sumFinR_eq_sumE_dite, ← hE d r]
    apply sumE_congr
    intro j hj
    rw [dite_eq_left hj]
    rfl
  intro d0
  induction d0 with
  | zero =>
    intro r0
    simp only [Nat.pow_zero, sumE, eqBits, prodFinR]
    change 0 + 1 * 1 = 1
    grind
  | succ d ih =>
    intro rS
    let rInit : Fin d → BinExt320 := fun u => rS ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    let rTop : BinExt320 := rS ⟨d, Nat.lt_succ_self d⟩
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [hpow, sumE_add_split (2 ^ d) (2 ^ d)]
    have hLo : sumE (2 ^ d) (fun j => eqBits (d + 1) rS j * z ^ j) =
        sumE (2 ^ d) (fun j => eqBits d rInit j * z ^ j) * (1 + rTop) := by
      rw [← sumE_mul_right]
      apply sumE_congr
      intro j hj
      have htb : j.testBit d = false := Nat.testBit_lt_two_pow hj
      change (eqBits d rInit j * (if j.testBit d then rTop else 1 + rTop)) * z ^ j =
        (eqBits d rInit j * z ^ j) * (1 + rTop)
      rw [htb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind
    have hHi : sumE (2 ^ d) (fun m => eqBits (d + 1) rS (2 ^ d + m) * z ^ (2 ^ d + m)) =
        sumE (2 ^ d) (fun m => eqBits d rInit m * z ^ m) * (rTop * z ^ (2 ^ d)) := by
      rw [← sumE_mul_right]
      apply sumE_congr
      intro m hm
      have htb_add : ∀ u : Nat, (2 ^ d + m).testBit u =
          if u < d then m.testBit u else (1 : Nat).testBit (u - d) := fun u => by
        rw [show 2 ^ d + m = 2 ^ d * 1 + m by omega, Nat.testBit_two_pow_mul_add 1 hm]
      have htbTop : (2 ^ d + m).testBit d = true := by
        rw [htb_add d]
        have hnot : ¬ d < d := by omega
        simp [hnot]
      have hInitEq : eqBits d rInit (2 ^ d + m) = eqBits d rInit m :=
        eqBits_low_congr d rInit (fun u hu => by rw [htb_add u, ite_eq_left hu])
      change (eqBits d rInit (2 ^ d + m) * (if (2 ^ d + m).testBit d then rTop else 1 + rTop)) *
          z ^ (2 ^ d + m) =
        (eqBits d rInit m * z ^ m) * (rTop * z ^ (2 ^ d))
      rw [hInitEq, htbTop, pow_add_binExt]
      simp only [↓reduceIte]
      grind
    rw [hLo, hHi, ih rInit]
    change prodFinR d (fun u => (1 + rInit u) + rInit u * z ^ (2 ^ u.val)) * (1 + rTop) +
        prodFinR d (fun u => (1 + rInit u) + rInit u * z ^ (2 ^ u.val)) * (rTop * z ^ (2 ^ d)) =
      prodFinR d (fun u => (1 + rInit u) + rInit u * z ^ (2 ^ u.val)) * ((1 + rTop) + rTop * z ^ (2 ^ d))
    grind

private theorem sumE_8_split (g : Nat → BinExt320) :
    sumE 8 g = sumE 5 g + sumE 3 (fun j => g (5 + j)) :=
  sumE_add_split 5 3 g

/-- **Exact Rank-1 Basis Tensor Factorization (`tildeBetaFrob_eq_rank1_product`).**
For any 9-variable multilinear challenge `ρ = (ρ_lo : Fin 6 → BinExt320, ρ_hi : Fin 3 → BinExt320)`
and any Frobenius exponent `f : Nat`:
`∑_{k : Fin 8} ∑_{j : Fin 64} eq3(ρ_hi, k) * eq6(ρ_lo, j) * beta(k, j)^(2^f)`
`= (∑_{k : Fin 5} eq3(ρ_hi, k) * (Y^(2^f))^k) * ∏_{u : Fin 6} ((1 + ρ_lo u) + ρ_lo u * (X^(2^f))^(2^u))`. -/
theorem tildeBetaFrob_eq_rank1_product
    (rho_lo : Fin 6 → BinExt320) (rho_hi : Fin 3 → BinExt320) (f : Nat) :
    sumFin 8 (fun k =>
      sumFin 64 (fun j =>
        eq3 rho_hi k * eq6 rho_lo j * (beta k j) ^ (2 ^ f))) =
    (sumFin 5 (fun k => eq3 rho_hi ⟨k.val, by omega⟩ * (Y ^ (2 ^ f)) ^ k.val)) *
      prodFin 6 (fun u => (1 + rho_lo u) + rho_lo u * (X ^ (2 ^ f)) ^ (2 ^ u.val)) := by
  let xPart := prodFin 6 (fun u => (1 + rho_lo u) + rho_lo u * (X ^ (2 ^ f)) ^ (2 ^ u.val))
  have hx64 : sumFinR 64 (fun j => eq6 rho_lo j * (X ^ (2 ^ f)) ^ j.val) = xPart :=
    sum_eqFin_pow_eq_prod 6 rho_lo (X ^ (2 ^ f))
  have hzeroPow : (0 : BinExt320) ^ (2 ^ f) = 0 :=
    npow_zero_left (2 ^ f) (Nat.two_pow_pos f)
  have hInner : ∀ k : Fin 8,
      sumFin 64 (fun j => eq3 rho_hi k * eq6 rho_lo j * (beta k j) ^ (2 ^ f)) =
        if k.val < 5 then (eq3 rho_hi k * (Y ^ (2 ^ f)) ^ k.val) * xPart else 0 := by
    intro k
    unfold sumFin
    by_cases hk : k.val < 5
    · rw [ite_eq_left hk, ← hx64]
      rw [sumFinR_eq_sumE_dite, sumFinR_eq_sumE_dite, ← sumE_smul]
      apply sumE_congr
      intro j hj
      rw [dite_eq_left hj, dite_eq_left hj]
      have hbeta : (beta k ⟨j, hj⟩) ^ (2 ^ f) = (Y ^ (2 ^ f)) ^ k.val * (X ^ (2 ^ f)) ^ j := by
        unfold beta
        rw [ite_eq_left hk, mul_pow_binExt, pow_mul_comm_binExt Y k.val (2 ^ f),
          pow_mul_comm_binExt X j (2 ^ f)]
      rw [hbeta]
      grind
    · rw [ite_eq_right hk, sumFinR_eq_sumE_dite]
      apply sumE_zero
      intro j hj
      rw [dite_eq_left hj]
      have hbeta0 : (beta k ⟨j, hj⟩) ^ (2 ^ f) = 0 := by
        unfold beta
        rw [ite_eq_right hk, hzeroPow]
      rw [hbeta0]
      grind
  unfold sumFin
  rw [sumFinR_congr hInner, sumFinR_eq_sumE_dite, sumE_8_split]
  have hTail0 : sumE 3 (fun j =>
      if h : 5 + j < 8 then
        if (⟨5 + j, h⟩ : Fin 8).val < 5 then
          (eq3 rho_hi ⟨5 + j, h⟩ * (Y ^ (2 ^ f)) ^ (5 + j)) * xPart
        else 0
      else 0) = 0 := by
    apply sumE_zero
    intro j hj
    have hlt8 : 5 + j < 8 := by omega
    have hnot5 : ¬ (5 + j < 5) := by omega
    rw [dite_eq_left hlt8]
    exact ite_eq_right hnot5
  rw [hTail0]
  have hAdd0 : ∀ u : BinExt320, u + 0 = u := fun u => by grind
  rw [hAdd0, sumFinR_eq_sumE_dite, ← sumE_mul_right]
  apply sumE_congr
  intro k hk
  have hk8 : k < 8 := by omega
  rw [dite_eq_left hk8, dite_eq_left hk, ite_eq_left hk]

/-- Companion `frob f` presentation of `tildeBetaFrob_eq_rank1_product`. -/
theorem tildeBetaFrob_frob_eq_rank1_product
    (rho_lo : Fin 6 → BinExt320) (rho_hi : Fin 3 → BinExt320) (f : Nat) :
    sumFin 8 (fun k =>
      sumFin 64 (fun j =>
        eq3 rho_hi k * eq6 rho_lo j * frob f (beta k j))) =
    (sumFin 5 (fun k => eq3 rho_hi ⟨k.val, by omega⟩ * (frob f Y) ^ k.val)) *
      prodFin 6 (fun u => (1 + rho_lo u) + rho_lo u * (frob f X) ^ (2 ^ u.val)) := by
  simp only [frob_eq_pow_binExt320]
  exact tildeBetaFrob_eq_rank1_product rho_lo rho_hi f

/-! ### Base-Field Frobenius Periodicity (`X^(2^64) = X`) & `(f + u) % 64` Index Wrap -/

/-- **Fermat's Little Theorem on `GF2_64` (`gf2_64_frob64_id`).**
Every element `x ∈ GF(2^64)` satisfies `x^(2^64) = x`, justifying the `(f + u) & 63` wrap on
base-field Frobenius table lookups. -/
theorem gf2_64_frob64_id : ∀ x : GF2_64, npow x (2 ^ 64) = x := fun x => by
  rw [← GF2_64.length_elems]
  exact fermat GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems x

theorem frob_add {R : Type} [CommRingOps R] (m n : Nat) (x : R) :
    frob (m + n) x = frob n (frob m x) := by
  unfold frob
  exact (BinExt320.sqIter_add x m n).symm

theorem gf2_64_frob64 (x : GF2_64) : frob 64 x = x := by
  rw [frob_eq_npow]
  exact gf2_64_frob64_id x

theorem gf2_64_frob_mul64 (x : GF2_64) : ∀ q : Nat, frob (64 * q) x = x
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_succ, frob_add, gf2_64_frob_mul64 x q, gf2_64_frob64]

theorem gf2_64_frob_mod64 (x : GF2_64) (e : Nat) : frob e x = frob (e % 64) x := by
  calc frob e x
    _ = frob (64 * (e / 64) + e % 64) x := by rw [Nat.div_add_mod]
    _ = frob (e % 64) (frob (64 * (e / 64)) x) := frob_add (64 * (e / 64)) (e % 64) x
    _ = frob (e % 64) x := by rw [gf2_64_frob_mul64]

theorem binExt320_X_frob_mod64 (e : Nat) : frob e X = frob (e % 64) X := by
  rw [← embGF64_X, frob_eq_pow_binExt320, frob_eq_pow_binExt320,
    ← embGF64_npow, ← embGF64_npow, ← frob_eq_npow, ← frob_eq_npow,
    gf2_64_frob_mod64]

theorem binExt320_X_frob_pow2_eq_mod64 (f u : Nat) :
    (X ^ (2 ^ f)) ^ (2 ^ u) = X ^ (2 ^ ((f + u) % 64)) := by
  rw [← frob_eq_pow_binExt320, ← frob_eq_pow_binExt320, ← frob_add,
    binExt320_X_frob_mod64, frob_eq_pow_binExt320]

/-- **Rank-1 Basis Tensor Factorization with `(f + u) % 64` Wrap (`tildeBetaFrob_eq_rank1_product_mod64`).**
Matches `binext_mul.rs::tilde_beta_frob_with_eq_k5` directly, where `(X^(2^f))^(2^u)` is read
from the 64-entry table `x_frob[(f + u) & 63]`. -/
theorem tildeBetaFrob_eq_rank1_product_mod64
    (rho_lo : Fin 6 → BinExt320) (rho_hi : Fin 3 → BinExt320) (f : Nat) :
    sumFin 8 (fun k =>
      sumFin 64 (fun j =>
        eq3 rho_hi k * eq6 rho_lo j * (beta k j) ^ (2 ^ f))) =
    (sumFin 5 (fun k => eq3 rho_hi ⟨k.val, by omega⟩ * (Y ^ (2 ^ f)) ^ k.val)) *
      prodFin 6 (fun u => (1 + rho_lo u) + rho_lo u * X ^ (2 ^ ((f + u.val) % 64))) := by
  rw [tildeBetaFrob_eq_rank1_product]
  congr 1
  apply prodFinR_congr
  intro u
  rw [binExt320_X_frob_pow2_eq_mod64]

/-! ### Concrete CSR `BinExtSystem`, Inner Transpose Equivalence & End-to-End Soundness -/

section CombinedSoundness

open Dsig.Piop.Twist

/-- Degree-2 univariate polynomial `d₀ + d₁·γ + d₂·γ²` in `UniPoly R`. -/
def gammaQuadPoly {R : Type} (d₀ d₁ d₂ : R) : UniPoly R :=
  ⟨[d₀, d₁, d₂]⟩

theorem gammaQuadPoly_eval {R : Type} [LawfulCommRing R] (d₀ d₁ d₂ γ : R) :
    (gammaQuadPoly d₀ d₁ d₂).eval γ =
      CommRingOps.add d₀
        (CommRingOps.add (CommRingOps.mul γ d₁) (CommRingOps.mul (npow γ 2) d₂)) := by
  simp only [gammaQuadPoly, UniPoly.eval, UniPoly.evalCoeffs, npow,
    LawfulCommRing.mul_zero, LawfulCommRing.add_zero, LawfulCommRing.mul_one,
    LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

/-- **Degree-2 `γ`-Folding Soundness (`gammaQuadPoly_roots_le_two`).**
When `γ` is drawn before `tau_tail`, if any outer claim defect `(d₀, d₁, d₂)` is nonzero, at most
`2` challenges `γ ∈ S` satisfy `d₀ + γ·d₁ + γ²·d₂ = 0`. -/
theorem gammaQuadPoly_roots_le_two {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (d₀ d₁ d₂ : R)
    (hnz : d₀ ≠ CommRingOps.zero ∨ d₁ ≠ CommRingOps.zero ∨ d₂ ≠ CommRingOps.zero) :
    (S.filter fun γ => decide ((gammaQuadPoly d₀ d₁ d₂).eval γ = CommRingOps.zero)).length ≤ 2 := by
  have hlen : (gammaQuadPoly d₀ d₁ d₂).coeffs.length ≤ 2 + 1 := by simp [gammaQuadPoly]
  have hex : ∃ c ∈ (gammaQuadPoly d₀ d₁ d₂).coeffs, c ≠ CommRingOps.zero := by
    rcases hnz with h0 | h1 | h2
    · exact ⟨d₀, by simp [gammaQuadPoly], h0⟩
    · exact ⟨d₁, by simp [gammaQuadPoly], h1⟩
    · exact ⟨d₂, by simp [gammaQuadPoly], h2⟩
  exact schwartzZippel_roots_le_deg 2 (gammaQuadPoly d₀ d₁ d₂) S hS hlen hex

/-- Degree-3 univariate folding polynomial `d₀ + d₁·γ + d₂·γ² + d₃·γ³` in `UniPoly R`. -/
def gammaFoldPoly {R : Type} (d₀ d₁ d₂ d₃ : R) : UniPoly R :=
  ⟨[d₀, d₁, d₂, d₃]⟩

theorem gammaFoldPoly_eval {R : Type} [LawfulCommRing R] (d₀ d₁ d₂ d₃ γ : R) :
    (gammaFoldPoly d₀ d₁ d₂ d₃).eval γ =
      CommRingOps.add d₀
        (CommRingOps.add (CommRingOps.mul γ d₁)
          (CommRingOps.add (CommRingOps.mul (npow γ 2) d₂)
            (CommRingOps.mul (npow γ 3) d₃))) := by
  simp only [gammaFoldPoly, UniPoly.eval, UniPoly.evalCoeffs, npow,
    LawfulCommRing.mul_zero, LawfulCommRing.add_zero, LawfulCommRing.mul_one,
    LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

/-- **Degree-3 `(γ^3)` Folding Soundness (`gammaFoldPoly_roots_le_three`).**
Over any `LawfulIntegralDomain R`, if any of `(d₀, d₁, d₂, d₃)` is non-zero, at most `3`
challenges `γ ∈ S` cancel the folded linear combination. -/
theorem gammaFoldPoly_roots_le_three {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (d₀ d₁ d₂ d₃ : R)
    (hnz : d₀ ≠ CommRingOps.zero ∨ d₁ ≠ CommRingOps.zero ∨
           d₂ ≠ CommRingOps.zero ∨ d₃ ≠ CommRingOps.zero) :
    (S.filter fun γ => decide ((gammaFoldPoly d₀ d₁ d₂ d₃).eval γ = CommRingOps.zero)).length ≤ 3 := by
  have hlen : (gammaFoldPoly d₀ d₁ d₂ d₃).coeffs.length ≤ 3 + 1 := by simp [gammaFoldPoly]
  have hex : ∃ c ∈ (gammaFoldPoly d₀ d₁ d₂ d₃).coeffs, c ≠ CommRingOps.zero := by
    rcases hnz with h0 | h1 | h2 | h3
    · exact ⟨d₀, by simp [gammaFoldPoly], h0⟩
    · exact ⟨d₁, by simp [gammaFoldPoly], h1⟩
    · exact ⟨d₂, by simp [gammaFoldPoly], h2⟩
    · exact ⟨d₃, by simp [gammaFoldPoly], h3⟩
  exact schwartzZippel_roots_le_deg 3 (gammaFoldPoly d₀ d₁ d₂ d₃) S hS hlen hex

/-- High-192-bit tail indicator on a `(9 + s)`-variable bit-table index (`bit_in_slot = idx % 512`):
`0` on canonical limb bits `0..319`, `1` on tail padding bits `320..511`. -/
def tailMask512 {R : Type} [CommRingOps R] (idx : Nat) : R :=
  if idx % 512 < 320 then CommRingOps.zero else CommRingOps.one

/-- Masked tail-defect table on `2^s` 512-bit slots (`idx = bit_in_slot + 512 * slot_idx`). -/
def tailDefectTab {R : Type} [LawfulCommRing R] (slots : Nat → Fin 512 → Bool) (idx : Nat) : R :=
  CommRingOps.mul (tailMask512 idx)
    (bitVal (slots (idx / 512) ⟨idx % 512, Nat.mod_lt _ (by omega)⟩))

/-- The masked `(9 + s)`-variable `tailDefectTab` vanishes on `[0, 2^(9 + s))` iff every slot
`slotIdx < 2^s` satisfies `TailZero (slots slotIdx)`. -/
theorem tailDefectTab_allZero_iff {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (s : Nat) (slots : Nat → Fin 512 → Bool) :
    allZero (tailDefectTab (R := R) slots) (9 + s) = true ↔
      ∀ slotIdx < 2 ^ s, TailZero (slots slotIdx) := by
  rw [allZero_iff]
  have hpow : 2 ^ (9 + s) = 512 * 2 ^ s := by
    rw [Nat.pow_add]
  constructor
  · intro hall slotIdx hslot t ht
    have hidx : t.val + 512 * slotIdx < 2 ^ (9 + s) := by omega
    have hz := hall (t.val + 512 * slotIdx) hidx
    unfold tailDefectTab tailMask512 at hz
    have hmod : (t.val + 512 * slotIdx) % 512 = t.val := by omega
    have hdiv : (t.val + 512 * slotIdx) / 512 = slotIdx := by omega
    have hnot : ¬ ((t.val + 512 * slotIdx) % 512 < 320) := by omega
    have hfin : (⟨(t.val + 512 * slotIdx) % 512, Nat.mod_lt _ (by omega)⟩ : Fin 512) = t :=
      Fin.ext hmod
    rw [ite_eq_right hnot, LawfulCommRing.one_mul, hfin, hdiv] at hz
    cases hbt : slots slotIdx t
    · rfl
    · exfalso
      rw [hbt] at hz
      exact LawfulIntegralDomain.zero_ne_one hz.symm
  · intro htail idx hidx
    unfold tailDefectTab tailMask512
    by_cases hlow : idx % 512 < 320
    · rw [ite_eq_left hlow, LawfulCommRing.zero_mul]
    · rw [ite_eq_right hlow, LawfulCommRing.one_mul]
      have hslot : idx / 512 < 2 ^ s := by omega
      have hge : 320 ≤ (⟨idx % 512, Nat.mod_lt _ (by omega)⟩ : Fin 512).val := by
        dsimp only; omega
      rw [htail (idx / 512) hslot _ hge]
      rfl

/-- Outer degree-3 multiplication zero-check summand `eq(τ, i) * (A(i) * B(i) - C(i))` in `Term R`
form (`[eq * A * B, (-1) * eq * C]`, so over characteristic 2 it equals `eq * (A * B + C)`). -/
def outerMulTerms {R : Type} [LawfulCommRing R] (tau : List R) (A B C : Nat → R) : List (Term R) :=
  [(CommRingOps.one, [Factor.full (eqTab tau), Factor.full A, Factor.full B]),
   (CommRingOps.neg CommRingOps.one, [Factor.full (eqTab tau), Factor.full C])]

private theorem outerMulTerms_valid {R : Type} [LawfulCommRing R]
    (tau : List R) (A B C : Nat → R) : TermsValid (outerMulTerms tau A B C) := by
  intro t ht f hf
  simp only [outerMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Factor.full_valid _

private theorem outerMulTerms_deg_le_three {R : Type} [LawfulCommRing R]
    (tau : List R) (A B C : Nat → R) :
    ∀ t ∈ outerMulTerms tau A B C, ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [outerMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
  simp [termDeg, Factor.full]

private theorem outerMulTerms_cubeSum {R : Type} [LawfulCommRing R]
    (m : Nat) (tau : List R) (htau : tau.length = m) (A B C : Nat → R) :
    cubeSum (outerMulTerms tau A B C) m =
      mle (fun i => CommRingOps.sub (CommRingOps.mul (A i) (B i)) (C i)) tau := by
  unfold cubeSum
  rw [← htau, ← sum_eq_mul_eq_mle]
  apply sumTo_congr
  intro i _
  simp only [outerMulTerms, evalTerms, prodAt, Factor.full,
    LawfulCommRing.mul_one, LawfulCommRing.one_mul, LawfulCommRing.add_zero]
  rw [LawfulCommRing.neg_mul, LawfulCommRing.one_mul, ← LawfulCommRing.mul_neg,
    ← LawfulCommRing.left_distrib, ← LawfulCommRing.sub_eq_add_neg]

private theorem outerMulTerms_evalMle {R : Type} [LawfulCommRing R]
    (tau rs : List R) (A B C : Nat → R) :
    evalMle (outerMulTerms tau A B C) rs =
      CommRingOps.mul (mle (eqTab tau) rs)
        (CommRingOps.sub (CommRingOps.mul (mle A rs) (mle B rs)) (mle C rs)) := by
  simp only [outerMulTerms, evalMle, prodMle, Factor.full,
    LawfulCommRing.mul_one, LawfulCommRing.one_mul, LawfulCommRing.add_zero]
  rw [LawfulCommRing.neg_mul, LawfulCommRing.one_mul, ← LawfulCommRing.mul_neg,
    ← LawfulCommRing.left_distrib, ← LawfulCommRing.sub_eq_add_neg]

/-! #### Concrete CSR `BinExtSystem` & Exact Inner Transpose Identities -/

/-- A single CSR Frobenius term `(slot, frob)` matching `binext_mul.rs::PackedBinExtTerm`. -/
structure BinExtTerm where
  slot : Nat
  frob : Nat
  deriving DecidableEq, Repr

/-- An affine form `constVal + ∑_{t ∈ terms} X_{t.slot}^(2^{t.frob})` matching `BinExtLin`. -/
structure BinExtLin where
  constVal : BinExt320
  terms : List BinExtTerm

/-- One multiplication constraint row `A(X) * B(X) + C(X) = 0` of a CSR `BinExtSystem`. -/
structure BinExtRow where
  a : BinExtLin
  b : BinExtLin
  c : BinExtLin

/-- Validity of a CSR `BinExtSystem` on `2^m` rows and `2^s` slots: every term's slot index lies
in `[0, 2^s)`. -/
def BinExtSystemValid (rows : Nat → BinExtRow) (m s : Nat) : Prop :=
  ∀ i < 2 ^ m,
    (∀ t ∈ (rows i).a.terms, t.slot < 2 ^ s) ∧
    (∀ t ∈ (rows i).b.terms, t.slot < 2 ^ s) ∧
    (∀ t ∈ (rows i).c.terms, t.slot < 2 ^ s)

/-- Sum of Frobenius-applied slot evaluations `∑_{t ∈ ts} frob t.frob (evalSlot (slots t.slot))`. -/
def evalLinTerms (slots : Nat → Fin 512 → Bool) : List BinExtTerm → BinExt320
  | [] => 0
  | t :: ts => frob t.frob (evalSlot (slots t.slot)) + evalLinTerms slots ts

/-- Evaluate a CSR affine form `BinExtLin` on committed 512-bit slots `slots`. -/
def evalLin (slots : Nat → Fin 512 → Bool) (lin : BinExtLin) : BinExt320 :=
  lin.constVal + evalLinTerms slots lin.terms

/-- Concrete CSR row evaluations `A_i(slots)`, `B_i(slots)`, `C_i(slots)`. -/
def sysA (rows : Nat → BinExtRow) (slots : Nat → Fin 512 → Bool) (i : Nat) : BinExt320 :=
  evalLin slots (rows i).a

def sysB (rows : Nat → BinExtRow) (slots : Nat → Fin 512 → Bool) (i : Nat) : BinExt320 :=
  evalLin slots (rows i).b

def sysC (rows : Nat → BinExtRow) (slots : Nat → Fin 512 → Bool) (i : Nat) : BinExt320 :=
  evalLin slots (rows i).c

/-- Committed `(9 + s)`-variable bit table `m_seg(idx)` (`idx = b + 512 * slot`). -/
def slotBits (slots : Nat → Fin 512 → Bool) (idx : Nat) : BinExt320 :=
  bitVal (slots (idx / 512) ⟨idx % 512, Nat.mod_lt _ (by omega)⟩)

/-- Verifier's constant sum `∑_{i < 2^m} eq(r_i, i) * (ca_i + γ·cb_i + γ²·cc_i)` matching
`binext_mul.rs::compute_const_sum`. -/
def constSum (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320) (γ : BinExt320) : BinExt320 :=
  sumTo (fun i =>
    eqTab r_i i * ((rows i).a.constVal + γ * (rows i).b.constVal + γ ^ 2 * (rows i).c.constVal)) (2 ^ m)

/-- Bit-level Frobenius transpose weights for one CSR linear form `terms` at flat index
`idx = b + 512 * slot`. -/
def linWeightTab (terms : List BinExtTerm) (idx : Nat) : BinExt320 :=
  match terms with
  | [] => 0
  | t :: ts =>
    (if idx / 512 = t.slot then frob t.frob (slotBasis ⟨idx % 512, Nat.mod_lt _ (by omega)⟩) else 0) +
      linWeightTab ts idx

/-- Algebraic row-folded weight table on `2^(9 + s)` bits matching `accumulate_step_weights`. -/
def rowWeightTab (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320) (γ : BinExt320)
    (idx : Nat) : BinExt320 :=
  sumTo (fun i =>
    eqTab r_i i *
      (linWeightTab (rows i).a.terms idx +
        γ * linWeightTab (rows i).b.terms idx +
        γ ^ 2 * linWeightTab (rows i).c.terms idx)) (2 ^ m)

/-- Canonical tail-zeroing weight table `γ^3 * eq(tau_tail, idx) * tailMask512 idx`. -/
def tailWeightTab (tau_tail : List BinExt320) (γ : BinExt320) (idx : Nat) : BinExt320 :=
  γ ^ 3 * eqTab tau_tail idx * tailMask512 idx

/-- Full `(9 + s)`-variable inner sumcheck weight table `W_step(idx)` matching
`binext_mul.rs::accumulate_step_weights`. -/
def stepWeightTab (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail : List BinExt320) (idx : Nat) : BinExt320 :=
  rowWeightTab rows m r_i γ idx + tailWeightTab tau_tail γ idx

/-- Characteristic-2 `eq_eval(a, b) = ∏_u (1 + a_u + b_u)` matching `dsig_binfield::poly::eq_eval`. -/
def eqEvalChar2 : List BinExt320 → List BinExt320 → BinExt320
  | [], [] => 1
  | a :: as, b :: bs => (1 + a + b) * eqEvalChar2 as bs
  | _, _ => 1

/-- Closed-form rank-1 `tilde_beta_frob(f, rho_bit)` with `(f + u) % 64` wrap, matching
`binext_mul.rs::tilde_beta_frob_with_eq_k5`. -/
def rank1BetaFrob (rho_bit : List BinExt320) (f : Nat) : BinExt320 :=
  let rho_lo : Fin 6 → BinExt320 := fun u => rho_bit.getD u.val 0
  let rho_hi : Fin 3 → BinExt320 := fun u => rho_bit.getD (6 + u.val) 0
  (sumFin 5 (fun k => eq3 rho_hi ⟨k.val, by omega⟩ * (Y ^ (2 ^ f)) ^ k.val)) *
    prodFin 6 (fun u => (1 + rho_lo u) + rho_lo u * X ^ (2 ^ ((f + u.val) % 64)))

/-- Verifier's per-side closed-form algebraic weight `∑_{t ∈ terms} eq(rho_slot, t.slot) * rank1BetaFrob(rho_bit, t.frob)`. -/
def evalLinWeight (terms : List BinExtTerm) (rho_bit rho_slot : List BinExt320) : BinExt320 :=
  match terms with
  | [] => 0
  | t :: ts => eqTab rho_slot t.slot * rank1BetaFrob rho_bit t.frob + evalLinWeight ts rho_bit rho_slot

/-- Verifier's `O(slot_vars)` closed-form tail weight matching `binext_mul.rs:912-916`. -/
def evalTailWeight (tau_tail rho : List BinExt320) (γ : BinExt320) : BinExt320 :=
  let low6_dot := eqEvalChar2 (tau_tail.take 6) (rho.take 6)
  let tau_k := (tau_tail.drop 6).take 3
  let rho_k := (rho.drop 6).take 3
  let high3_dot :=
    eqTab tau_k 5 * eqTab rho_k 5 +
    eqTab tau_k 6 * eqTab rho_k 6 +
    eqTab tau_k 7 * eqTab rho_k 7
  let slot_dot := eqEvalChar2 (tau_tail.drop 9) (rho.drop 9)
  γ ^ 3 * slot_dot * low6_dot * high3_dot

/-- Verifier's analytical inner sumcheck weight `eval_step_weight` matching `binext_mul.rs::eval_step_weight`. -/
def evalStepWeight (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail rho : List BinExt320) : BinExt320 :=
  let rho_bit := rho.take 9
  let rho_slot := rho.drop 9
  let alg := sumTo (fun i =>
    eqTab r_i i *
      (evalLinWeight (rows i).a.terms rho_bit rho_slot +
        γ * evalLinWeight (rows i).b.terms rho_bit rho_slot +
        γ ^ 2 * evalLinWeight (rows i).c.terms rho_bit rho_slot)) (2 ^ m)
  alg + evalTailWeight tau_tail rho γ

/-- Inner `(9 + s)`-round degree-2 sumcheck summand `stepWeightTab(idx) * slotBits(idx)`. -/
def innerMulTerms (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail : List BinExt320) (slots : Nat → Fin 512 → Bool) :
    List (Term BinExt320) :=
  [(CommRingOps.one, [Factor.full (stepWeightTab rows m r_i γ tau_tail), Factor.full (slotBits slots)])]

private theorem innerMulTerms_valid (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail : List BinExt320) (slots : Nat → Fin 512 → Bool) :
    TermsValid (innerMulTerms rows m r_i γ tau_tail slots) := by
  intro t ht f hf
  simp only [innerMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

private theorem innerMulTerms_deg_le_two (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail : List BinExt320) (slots : Nat → Fin 512 → Bool) :
    ∀ t ∈ innerMulTerms rows m r_i γ tau_tail slots, ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [innerMulTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp [termDeg, Factor.full]

private theorem innerMulTerms_evalMle (rows : Nat → BinExtRow) (m : Nat) (r_i : List BinExt320)
    (γ : BinExt320) (tau_tail rho : List BinExt320) (slots : Nat → Fin 512 → Bool) :
    evalMle (innerMulTerms rows m r_i γ tau_tail slots) rho =
      mle (stepWeightTab rows m r_i γ tau_tail) rho * mle (slotBits slots) rho := by
  simp only [innerMulTerms, evalMle, prodMle, Factor.full,
    LawfulCommRing.mul_one, LawfulCommRing.one_mul, LawfulCommRing.add_zero]
  rfl

private theorem binExt_sub_eq_add (a b : BinExt320) : CommRingOps.sub a b = a + b := by
  rw [LawfulCommRing.sub_eq_add_neg, binExt_neg_eq]
  rfl

private theorem binExt_add_self_ext (a : BinExt320) : a + a = 0 :=
  binExt_add_self a

private theorem sumTo_add_ext (f g : Nat → BinExt320) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n :=
  sumTo_add f g n

private theorem sum_eq_mul_eq_mle_ext (rs : List BinExt320) (f : Nat → BinExt320) :
    sumTo (fun x => eqTab rs x * f x) (2 ^ rs.length) = mle f rs :=
  sum_eq_mul_eq_mle rs f

private theorem mul_left_comm_ext (a b c : BinExt320) : a * b * c = b * (a * c) := by grind

private theorem eqBits_congr_len {d₁ d₂ : Nat} (hd : d₁ = d₂)
    (f : Fin d₁ → BinExt320) (g : Fin d₂ → BinExt320)
    (hfg : ∀ u : Fin d₁, f u = g ⟨u.val, hd ▸ u.isLt⟩) (x : Nat) :
    eqBits d₁ f x = eqBits d₂ g x := by
  subst hd
  unfold eqBits
  exact prodFinR_congr (fun u => by rw [hfg u])

private theorem char2_folded_defect_eq_zero (fa fb fc ma mb mc cs γ mt : BinExt320)
    (h : fa + γ * fb + γ ^ 2 * fc + cs = (ma + γ * mb + γ ^ 2 * mc) + cs + γ ^ 3 * mt) :
    ((fa + ma) + γ * (fb + mb) + γ ^ 2 * (fc + mc)) + γ ^ 3 * mt = 0 := by
  have hsum : (fa + γ * fb + γ ^ 2 * fc + cs) + ((ma + γ * mb + γ ^ 2 * mc) + cs + γ ^ 3 * mt) = 0 := by
    rw [h]; exact binExt_add_self_ext _
  have hcs : cs + cs = 0 := binExt_add_self_ext cs
  grind

private theorem sumTo_eq_sumE_ext (f : Nat → BinExt320) : ∀ n, sumTo f n = sumE n f
  | 0 => rfl
  | n + 1 => by
    change sumTo f n + f n = sumE n f + f n
    rw [sumTo_eq_sumE_ext f n]

private theorem sumTo_mul_left_ext (c : BinExt320) (f : Nat → BinExt320) :
    ∀ n, sumTo (fun i => c * f i) n = c * sumTo f n
  | 0 => by change (0 : BinExt320) = c * 0; grind
  | n + 1 => by
    change sumTo (fun i => c * f i) n + c * f n = c * (sumTo f n + f n)
    rw [sumTo_mul_left_ext c f n]; grind

private theorem sumTo_mul_right_ext (f : Nat → BinExt320) (c : BinExt320) :
    ∀ n, sumTo (fun i => f i * c) n = sumTo f n * c
  | 0 => by change (0 : BinExt320) = 0 * c; grind
  | n + 1 => by
    change sumTo (fun i => f i * c) n + f n * c = (sumTo f n + f n) * c
    rw [sumTo_mul_right_ext f c n]; grind

private theorem sumTo_comm_ext (f : Nat → Nat → BinExt320) (a : Nat) :
    ∀ b, sumTo (fun i => sumTo (fun j => f i j) b) a =
      sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => by
    change sumTo (fun _ => (0 : BinExt320)) a = 0
    exact sumTo_eq_zero a (fun _ _ => rfl)
  | b + 1 => by
    have h1 : sumTo (fun i => sumTo (fun j => f i j) (b + 1)) a =
        sumTo (fun i => sumTo (fun j => f i j) b) a + sumTo (fun i => f i b) a := by
      exact sumTo_add (fun i => sumTo (fun j => f i j) b) (fun i => f i b) a
    change sumTo (fun i => sumTo (fun j => f i j) (b + 1)) a =
      sumTo (fun j => sumTo (fun i => f i j) a) b + sumTo (fun i => f i b) a
    rw [h1, sumTo_comm_ext f a b]

private theorem sumTo_add_len_ext (f : Nat → BinExt320) (a : Nat) :
    ∀ k, sumTo f (a + k) = sumTo f a + sumTo (fun j => f (a + j)) k
  | 0 => by change sumTo f a = sumTo f a + 0; grind
  | k + 1 => by
    rw [Nat.add_succ]
    change sumTo f (a + k) + f (a + k) = sumTo f a + (sumTo (fun j => f (a + j)) k + f (a + k))
    rw [sumTo_add_len_ext f a k]; grind

private theorem sumTo_mul_split_ext (f : Nat → BinExt320) (stride : Nat) :
    ∀ n, sumTo f (stride * n) = sumTo (fun q => sumTo (fun r => f (r + stride * q)) stride) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, sumTo_add_len_ext, sumTo_mul_split_ext f stride n]
    change sumTo (fun q => sumTo (fun r => f (r + stride * q)) stride) n +
        sumTo (fun j => f (stride * n + j)) stride =
      sumTo (fun q => sumTo (fun r => f (r + stride * q)) stride) n +
        sumTo (fun r => f (r + stride * n)) stride
    congr 1
    apply sumTo_congr
    intro r _
    rw [Nat.add_comm]

private theorem sumTo_ite_eq_single_ext (n k : Nat) (hk : k < n) (g : Nat → BinExt320) :
    sumTo (fun q => if q = k then g q else 0) n = g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change sumTo (fun q => if q = k then g q else 0) n + (if n = k then g n else 0) = g k
    by_cases hnk : n = k
    · subst hnk
      have hzero : sumTo (fun q => if q = n then g q else 0) n = 0 :=
        sumTo_eq_zero n (fun i hi => by rw [ite_eq_right (by omega)]; rfl)
      rw [hzero, ite_eq_left rfl]; grind
    · have hlt : k < n := by omega
      rw [ite_eq_right hnk, ih hlt]; grind

private theorem prodFinR_succ_left {R : Type} [LawfulCommRing R] :
    ∀ (d : Nat) (f : Fin (d + 1) → R),
      prodFinR (d + 1) f =
        CommRingOps.mul (f ⟨0, Nat.zero_lt_succ d⟩)
          (prodFinR d (fun u => f ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩))
  | 0, f => by
    simp only [prodFinR]
    rw [LawfulCommRing.one_mul, LawfulCommRing.mul_one]
  | d + 1, f => by
    change CommRingOps.mul
        (prodFinR (d + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) =
      CommRingOps.mul (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)
        (CommRingOps.mul
          (prodFinR d (fun u => f ⟨u.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ u.isLt)⟩))
          (f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩))
    rw [prodFinR_succ_left d (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      LawfulCommRing.mul_assoc]

private theorem eqTab_append_ext :
    ∀ (rs₁ rs₂ : List BinExt320) (x : Nat),
      eqTab (rs₁ ++ rs₂) x = eqTab rs₁ x * eqTab rs₂ (x / 2 ^ rs₁.length)
  | [], rs₂, x => by
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.div_one, eqTab]
    change eqTab rs₂ x = 1 * eqTab rs₂ x
    grind
  | r :: rs₁, rs₂, x => by
    simp only [List.cons_append, List.length_cons, eqTab]
    rw [eqTab_append_ext rs₁ rs₂ (x / 2)]
    have hdiv : (x / 2) / 2 ^ rs₁.length = x / 2 ^ (rs₁.length + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv]
    change (if x % 2 = 1 then r else CommRingOps.sub 1 r) * (eqTab rs₁ (x / 2) * eqTab rs₂ (x / 2 ^ (rs₁.length + 1))) =
      ((if x % 2 = 1 then r else CommRingOps.sub 1 r) * eqTab rs₁ (x / 2)) * eqTab rs₂ (x / 2 ^ (rs₁.length + 1))
    grind

private theorem eqTab_mod_ext :
    ∀ (rs : List BinExt320) (x : Nat), eqTab rs (x % 2 ^ rs.length) = eqTab rs x
  | [], _ => rfl
  | r :: rs, x => by
    simp only [List.length_cons, eqTab]
    have hpow : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod2 : (x % 2 ^ (rs.length + 1)) % 2 = x % 2 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdiv2 : (x % 2 ^ (rs.length + 1)) / 2 = (x / 2) % 2 ^ rs.length := by
      rw [hpow, Nat.mod_mul_right_div_self]
    congr 1
    · simp only [hmod2]
    · rw [hdiv2, eqTab_mod_ext rs (x / 2)]

private theorem eqTab_eq_eqBits_ext :
    ∀ (rs : List BinExt320) (x : Nat),
      eqTab rs x = eqBits rs.length (fun u => rs.getD u.val 0) x
  | [], _ => rfl
  | r :: rs, x => by
    simp only [List.length_cons, eqTab, eqBits]
    rw [prodFinR_succ_left]
    have h0 : (r :: rs).getD 0 0 = r := rfl
    have htb0 : x.testBit 0 = decide (x % 2 = 1) := Nat.testBit_zero x
    have hhead : (if x % 2 = 1 then r else CommRingOps.sub CommRingOps.one r) =
        (if x.testBit 0 then (r :: rs).getD 0 0 else 1 + (r :: rs).getD 0 0) := by
      rw [h0, htb0, binExt_sub_eq_add]
      by_cases hx : x % 2 = 1
      · simp [hx]
      · simp [hx]; rfl
    have htail : eqTab rs (x / 2) =
        prodFinR rs.length (fun u => if x.testBit (u.val + 1) then (r :: rs).getD (u.val + 1) 0 else 1 + (r :: rs).getD (u.val + 1) 0) := by
      rw [eqTab_eq_eqBits_ext rs (x / 2)]
      unfold eqBits
      apply prodFinR_congr
      intro u
      have htb : (x / 2).testBit u.val = x.testBit (u.val + 1) := by
        rw [Nat.testBit_div_two]
      rw [htb]
      rfl
    change CommRingOps.mul (if x % 2 = 1 then r else CommRingOps.sub CommRingOps.one r) (eqTab rs (x / 2)) = _
    rw [hhead, htail]

private theorem sumTo_eqTab_mul_eqTab :
    ∀ (a b : List BinExt320), a.length = b.length →
      sumTo (fun x => eqTab a x * eqTab b x) (2 ^ a.length) = eqEvalChar2 a b
  | [], [], _ => by
    simp only [List.length_nil, Nat.pow_zero, eqTab, eqEvalChar2]
    change (0 : BinExt320) + 1 * 1 = 1
    grind
  | x :: xs, y :: ys, h => by
    have hlen : xs.length = ys.length := by simpa using h
    simp only [List.length_cons, eqEvalChar2]
    rw [Nat.pow_succ, Nat.mul_comm, sumTo_double]
    have hEven : sumTo (fun k => eqTab (x :: xs) (2 * k) * eqTab (y :: ys) (2 * k)) (2 ^ xs.length) =
        ((1 + x) * (1 + y)) * sumTo (fun k => eqTab xs k * eqTab ys k) (2 ^ xs.length) := by
      rw [← sumTo_mul_left_ext]
      apply sumTo_congr
      intro k _
      have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      simp only [eqTab, hm, hd, show ¬ (0 : Nat) = 1 by decide, ↓reduceIte, binExt_sub_eq_add]
      change ((1 + x) * eqTab xs k) * ((1 + y) * eqTab ys k) = ((1 + x) * (1 + y)) * (eqTab xs k * eqTab ys k)
      grind
    have hOdd : sumTo (fun k => eqTab (x :: xs) (2 * k + 1) * eqTab (y :: ys) (2 * k + 1)) (2 ^ xs.length) =
        (x * y) * sumTo (fun k => eqTab xs k * eqTab ys k) (2 ^ xs.length) := by
      rw [← sumTo_mul_left_ext]
      apply sumTo_congr
      intro k _
      have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp only [eqTab, hm, hd, ↓reduceIte]
      change (x * eqTab xs k) * (y * eqTab ys k) = (x * y) * (eqTab xs k * eqTab ys k)
      grind
    change sumTo (fun k => eqTab (x :: xs) (2 * k) * eqTab (y :: ys) (2 * k)) (2 ^ xs.length) +
        sumTo (fun k => eqTab (x :: xs) (2 * k + 1) * eqTab (y :: ys) (2 * k + 1)) (2 ^ xs.length) = _
    rw [hEven, hOdd, sumTo_eqTab_mul_eqTab xs ys hlen]
    have hchar : (1 + x) * (1 + y) + x * y = (1 + x + y : BinExt320) := by
      have hxx : x * y + x * y = (0 : BinExt320) := binExt_add_self (x * y)
      grind
    grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem mle_add_ext (f g : Nat → BinExt320) (rs : List BinExt320) :
    mle (fun x => f x + g x) rs = mle f rs + mle g rs := by
  rw [← sum_eq_mul_eq_mle_ext, ← sum_eq_mul_eq_mle_ext, ← sum_eq_mul_eq_mle_ext, ← sumTo_add_ext]
  apply sumTo_congr
  intro i _
  grind

private theorem mle_smul_ext (c : BinExt320) (f : Nat → BinExt320) (rs : List BinExt320) :
    mle (fun x => c * f x) rs = c * mle f rs := by
  rw [← sum_eq_mul_eq_mle_ext, ← sum_eq_mul_eq_mle_ext, ← sumTo_mul_left_ext]
  apply sumTo_congr
  intro i _
  grind

private theorem foldLow_const_ext (c r : BinExt320) :
    foldLow (fun _ => c) r = fun _ => c := by
  funext j
  unfold foldLow
  dsimp only
  rw [binExt_sub_eq_add, binExt_add_self_ext]
  change c + r * 0 = c
  grind

private theorem mle_const_ext (c : BinExt320) : ∀ (rs : List BinExt320), mle (fun _ => c) rs = c
  | [] => rfl
  | r :: rs => by
    show mle (foldLow (fun _ => c) r) rs = c
    rw [foldLow_const_ext, mle_const_ext c rs]

/-- Single-term Frobenius transpose identity connecting `frob_evalSlot` to `linWeightTab` over `2^(9 + s)` bits. -/
private theorem sumTo_linWeightTab_mul_slotBits (s : Nat) (slots : Nat → Fin 512 → Bool) :
    ∀ (terms : List BinExtTerm), (∀ t ∈ terms, t.slot < 2 ^ s) →
      sumTo (fun idx => linWeightTab terms idx * slotBits slots idx) (2 ^ (9 + s)) =
        evalLinTerms slots terms
  | [], _ => by
    apply sumTo_eq_zero
    intro idx _
    change (0 : BinExt320) * slotBits slots idx = 0
    grind
  | t :: ts, hvalid => by
    have ht : t.slot < 2 ^ s := hvalid t (List.mem_cons_self)
    have hts : ∀ u ∈ ts, u.slot < 2 ^ s := fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
    have hsplit : sumTo (fun idx => linWeightTab (t :: ts) idx * slotBits slots idx) (2 ^ (9 + s)) =
        sumTo (fun idx =>
          (if idx / 512 = t.slot then frob t.frob (slotBasis ⟨idx % 512, Nat.mod_lt _ (by omega)⟩) else 0) *
            slotBits slots idx) (2 ^ (9 + s)) +
        sumTo (fun idx => linWeightTab ts idx * slotBits slots idx) (2 ^ (9 + s)) := by
      rw [← sumTo_add_ext]
      apply sumTo_congr
      intro idx _
      simp only [linWeightTab]
      exact LawfulCommRing.right_distrib _ _ _
    rw [hsplit, sumTo_linWeightTab_mul_slotBits s slots ts hts]
    change _ + evalLinTerms slots ts = frob t.frob (evalSlot (slots t.slot)) + evalLinTerms slots ts
    congr 1
    have hpow : 2 ^ (9 + s) = 512 * 2 ^ s := by rw [Nat.pow_add]
    rw [hpow, sumTo_mul_split_ext _ 512 (2 ^ s)]
    have hslot : sumTo (fun q =>
        sumTo (fun b =>
          (if (b + 512 * q) / 512 = t.slot then
            frob t.frob (slotBasis ⟨(b + 512 * q) % 512, Nat.mod_lt _ (by omega)⟩)
          else 0) * slotBits slots (b + 512 * q)) 512) (2 ^ s) =
        sumTo (fun q =>
          if q = t.slot then
            sumTo (fun b =>
              if hb : b < 512 then frob t.frob (slotBasis ⟨b, hb⟩) * bitVal (slots q ⟨b, hb⟩) else 0) 512
          else 0) (2 ^ s) := by
      apply sumTo_congr
      intro q _
      by_cases hq : q = t.slot
      · subst hq
        rw [ite_eq_left rfl]
        apply sumTo_congr
        intro b hb
        have hd : (b + 512 * t.slot) / 512 = t.slot := by omega
        have hm : (b + 512 * t.slot) % 512 = b := by omega
        have hfin : (⟨(b + 512 * t.slot) % 512, Nat.mod_lt _ (by omega)⟩ : Fin 512) = ⟨b, hb⟩ := Fin.ext hm
        unfold slotBits
        rw [hd, hfin, ite_eq_left rfl, dite_eq_left hb]
      · rw [ite_eq_right hq]
        apply sumTo_eq_zero
        intro b hb
        have hd : (b + 512 * q) / 512 = q := by omega
        rw [hd, ite_eq_right hq]
        change (0 : BinExt320) * _ = 0
        grind
    rw [hslot, sumTo_ite_eq_single_ext (2 ^ s) t.slot ht, frob_evalSlot]
    unfold sumFin
    rw [sumFinR_eq_sumE_dite, sumTo_eq_sumE_ext]
    apply sumE_congr
    intro b hb
    rw [dite_eq_left hb, dite_eq_left hb, bit_eq_bitVal_binExt320]
    grind

/-- **Exact Inner Sumcheck Target Identity (`innerCubeSum_eq_folded_target`).**
Connects concrete CSR `BinExtSystem` row evaluations (`sysA`, `sysB`, `sysC`) via `frob_evalSlot`
and `sum_eq_mul_eq_mle` directly to the `(9 + s)`-variable inner sumcheck cube sum:
`cubeSum (innerMulTerms rows m r_i γ tau_tail slots) (9 + s)`
`= (mle (sysA rows slots) r_i + γ·mle (sysB rows slots) r_i + γ²·mle (sysC rows slots) r_i)
   + constSum rows m r_i γ + γ³·mle (tailDefectTab slots) tau_tail`. -/
theorem innerCubeSum_eq_folded_target
    (rows : Nat → BinExtRow) (m s : Nat) (hvalid : BinExtSystemValid rows m s)
    (r_i tau_tail : List BinExt320) (hr : r_i.length = m) (htau : tau_tail.length = 9 + s)
    (γ : BinExt320) (slots : Nat → Fin 512 → Bool) :
    cubeSum (innerMulTerms rows m r_i γ tau_tail slots) (9 + s) =
      (mle (sysA rows slots) r_i + γ * mle (sysB rows slots) r_i + γ ^ 2 * mle (sysC rows slots) r_i) +
        constSum rows m r_i γ + γ ^ 3 * mle (tailDefectTab slots) tau_tail := by
  have hcube : cubeSum (innerMulTerms rows m r_i γ tau_tail slots) (9 + s) =
      sumTo (fun idx => rowWeightTab rows m r_i γ idx * slotBits slots idx) (2 ^ (9 + s)) +
      sumTo (fun idx => tailWeightTab tau_tail γ idx * slotBits slots idx) (2 ^ (9 + s)) := by
    unfold cubeSum
    rw [← sumTo_add_ext]
    apply sumTo_congr
    intro idx _
    simp only [innerMulTerms, evalTerms, prodAt, Factor.full, stepWeightTab,
      LawfulCommRing.mul_one, LawfulCommRing.one_mul, LawfulCommRing.add_zero]
    exact LawfulCommRing.right_distrib _ _ _
  rw [hcube]
  have hTail : sumTo (fun idx => tailWeightTab tau_tail γ idx * slotBits slots idx) (2 ^ (9 + s)) =
      γ ^ 3 * mle (tailDefectTab slots) tau_tail := by
    rw [← htau, ← sum_eq_mul_eq_mle, ← sumTo_mul_left_ext]
    apply sumTo_congr
    intro idx _
    unfold tailWeightTab tailDefectTab slotBits
    change (γ ^ 3 * eqTab tau_tail idx * tailMask512 idx) * _ =
      γ ^ 3 * (eqTab tau_tail idx * (tailMask512 idx * _))
    grind
  have hAlg : sumTo (fun idx => rowWeightTab rows m r_i γ idx * slotBits slots idx) (2 ^ (9 + s)) =
      (mle (sysA rows slots) r_i + γ * mle (sysB rows slots) r_i + γ ^ 2 * mle (sysC rows slots) r_i) +
        constSum rows m r_i γ := by
    have hswap : sumTo (fun idx => rowWeightTab rows m r_i γ idx * slotBits slots idx) (2 ^ (9 + s)) =
        sumTo (fun i =>
          eqTab r_i i *
            (evalLinTerms slots (rows i).a.terms +
              γ * evalLinTerms slots (rows i).b.terms +
              γ ^ 2 * evalLinTerms slots (rows i).c.terms)) (2 ^ m) := by
      have hdist : sumTo (fun idx => rowWeightTab rows m r_i γ idx * slotBits slots idx) (2 ^ (9 + s)) =
          sumTo (fun idx => sumTo (fun i =>
            eqTab r_i i *
              (linWeightTab (rows i).a.terms idx +
                γ * linWeightTab (rows i).b.terms idx +
                γ ^ 2 * linWeightTab (rows i).c.terms idx) * slotBits slots idx) (2 ^ m)) (2 ^ (9 + s)) := by
        apply sumTo_congr
        intro idx _
        unfold rowWeightTab
        rw [← sumTo_mul_right_ext]
      rw [hdist, sumTo_comm_ext]
      apply sumTo_congr
      intro i hi
      obtain ⟨ha, hb, hc⟩ := hvalid i hi
      have hrow : sumTo (fun idx =>
          eqTab r_i i *
            (linWeightTab (rows i).a.terms idx +
              γ * linWeightTab (rows i).b.terms idx +
              γ ^ 2 * linWeightTab (rows i).c.terms idx) * slotBits slots idx) (2 ^ (9 + s)) =
          eqTab r_i i * (
            sumTo (fun idx => linWeightTab (rows i).a.terms idx * slotBits slots idx) (2 ^ (9 + s)) +
            γ * sumTo (fun idx => linWeightTab (rows i).b.terms idx * slotBits slots idx) (2 ^ (9 + s)) +
            γ ^ 2 * sumTo (fun idx => linWeightTab (rows i).c.terms idx * slotBits slots idx) (2 ^ (9 + s))) := by
        rw [← sumTo_mul_left_ext γ, ← sumTo_mul_left_ext (γ ^ 2),
          ← sumTo_add_ext, ← sumTo_add_ext, ← sumTo_mul_left_ext]
        apply sumTo_congr
        intro idx _
        grind
      rw [hrow, sumTo_linWeightTab_mul_slotBits s slots _ ha,
        sumTo_linWeightTab_mul_slotBits s slots _ hb,
        sumTo_linWeightTab_mul_slotBits s slots _ hc]
    rw [hswap]
    rw [← hr, ← sum_eq_mul_eq_mle_ext r_i (sysA rows slots), ← sum_eq_mul_eq_mle_ext r_i (sysB rows slots),
      ← sum_eq_mul_eq_mle_ext r_i (sysC rows slots)]
    unfold constSum
    rw [← sumTo_mul_left_ext γ, ← sumTo_mul_left_ext (γ ^ 2), ← sumTo_add_ext, ← sumTo_add_ext, ← sumTo_add_ext]
    apply sumTo_congr
    intro i _
    unfold sysA sysB sysC evalLin
    have ha0 := binExt_add_self (rows i).a.constVal
    have hb0 := binExt_add_self (rows i).b.constVal
    have hc0 := binExt_add_self (rows i).c.constVal
    grind
  rw [hTail, hAlg]

/-- 512-bit slot basis inner product matches `rank1BetaFrob` via `tildeBetaFrob_eq_rank1_product_mod64`. -/
private theorem sumTo_eqTab512_mul_frob
    (rho_bit : List BinExt320) (hlen_bit : rho_bit.length = 9) (f : Nat) :
    sumTo (fun b => if hb : b < 512 then eqTab rho_bit b * frob f (slotBasis ⟨b, hb⟩) else 0) 512 =
      rank1BetaFrob rho_bit f := by
  let rho_lo_list := rho_bit.take 6
  let rho_hi_list := rho_bit.drop 6
  have hlen_lo : rho_lo_list.length = 6 := by simp [rho_lo_list, hlen_bit]
  have hlen_hi : rho_hi_list.length = 3 := by simp [rho_hi_list, hlen_bit]
  have hbit_split : rho_bit = rho_lo_list ++ rho_hi_list := (List.take_append_drop 6 rho_bit).symm
  let rho_lo : Fin 6 → BinExt320 := fun u => rho_bit.getD u.val 0
  let rho_hi : Fin 3 → BinExt320 := fun u => rho_bit.getD (6 + u.val) 0
  have h2d : sumTo (fun b => if hb : b < 512 then eqTab rho_bit b * frob f (slotBasis ⟨b, hb⟩) else 0) 512 =
      sumFin 8 (fun k => sumFin 64 (fun j => eq3 rho_hi k * eq6 rho_lo j * (beta k j) ^ (2 ^ f))) := by
    have hsplit512 := sumTo_mul_split_ext
      (fun b => if hb : b < 512 then eqTab rho_bit b * frob f (slotBasis ⟨b, hb⟩) else 0) 64 8
    refine hsplit512.trans ?_
    unfold sumFin
    rw [sumFinR_eq_sumE_dite, sumTo_eq_sumE_ext]
    apply sumE_congr
    intro k hk
    rw [dite_eq_left hk, sumFinR_eq_sumE_dite, sumTo_eq_sumE_ext]
    apply sumE_congr
    intro j hj
    have hb : j + 64 * k < 512 := by omega
    rw [dite_eq_left hj, dite_eq_left hb, frob_eq_pow_binExt320]
    have hbasis : slotBasis ⟨j + 64 * k, hb⟩ = beta ⟨k, hk⟩ ⟨j, hj⟩ := by
      rw [beta_eq_slotBasis]
      congr 1
      apply Fin.ext
      dsimp only; omega
    have heq_b : eqTab rho_bit (j + 64 * k) = eq3 rho_hi ⟨k, hk⟩ * eq6 rho_lo ⟨j, hj⟩ := by
      have hd : (j + 64 * k) / 64 = k := by omega
      have hm : (j + 64 * k) % 64 = j := by omega
      rw [hbit_split, eqTab_append_ext, hlen_lo, show 2 ^ 6 = 64 from rfl, hd,
        ← eqTab_mod_ext rho_lo_list (j + 64 * k), hlen_lo, show 2 ^ 6 = 64 from rfl, hm,
        eqTab_eq_eqBits_ext rho_lo_list j, eqTab_eq_eqBits_ext rho_hi_list k]
      have hlo_eq : eqBits rho_lo_list.length (fun u => rho_lo_list.getD u.val 0) j = eq6 rho_lo ⟨j, hj⟩ := by
        unfold eq6 eqFin
        exact eqBits_congr_len hlen_lo _ _ (fun u => by
          simp only [rho_lo_list, rho_lo, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (show u.val < 6 by omega)]) j
      have hhi_eq : eqBits rho_hi_list.length (fun u => rho_hi_list.getD u.val 0) k = eq3 rho_hi ⟨k, hk⟩ := by
        unfold eq3 eqFin
        exact eqBits_congr_len hlen_hi _ _ (fun u => by
          simp only [rho_hi_list, rho_hi, List.getD_eq_getElem?_getD, List.getElem?_drop]) k
      rw [hlo_eq, hhi_eq]
      exact LawfulCommRing.mul_comm _ _
    rw [hbasis, heq_b]
  exact h2d.trans (tildeBetaFrob_eq_rank1_product_mod64 rho_lo rho_hi f)

/-- Single-term MLE identity connecting `linWeightTab` to `evalLinWeight` via
`tildeBetaFrob_eq_rank1_product_mod64`. -/
private theorem sumTo_eqTab_mul_linWeightTab (s : Nat)
    (rho : List BinExt320) (hrho : rho.length = 9 + s) :
    ∀ (terms : List BinExtTerm), (∀ t ∈ terms, t.slot < 2 ^ s) →
      sumTo (fun idx => eqTab rho idx * linWeightTab terms idx) (2 ^ (9 + s)) =
        evalLinWeight terms (rho.take 9) (rho.drop 9)
  | [], _ => by
    apply sumTo_eq_zero
    intro idx _
    exact LawfulCommRing.mul_zero _
  | t :: ts, hvalid => by
    have ht : t.slot < 2 ^ s := hvalid t List.mem_cons_self
    have hts : ∀ u ∈ ts, u.slot < 2 ^ s := fun u hu => hvalid u (List.mem_cons_of_mem _ hu)
    have hsplit : sumTo (fun idx => eqTab rho idx * linWeightTab (t :: ts) idx) (2 ^ (9 + s)) =
        sumTo (fun idx =>
          eqTab rho idx *
            (if idx / 512 = t.slot then frob t.frob (slotBasis ⟨idx % 512, Nat.mod_lt _ (by omega)⟩) else 0)) (2 ^ (9 + s)) +
        sumTo (fun idx => eqTab rho idx * linWeightTab ts idx) (2 ^ (9 + s)) := by
      rw [← sumTo_add_ext]
      apply sumTo_congr
      intro idx _
      simp only [linWeightTab]
      exact LawfulCommRing.left_distrib _ _ _
    rw [hsplit, sumTo_eqTab_mul_linWeightTab s rho hrho ts hts]
    simp only [evalLinWeight]
    apply congrArg (· + evalLinWeight ts (rho.take 9) (rho.drop 9))
    let rho_bit := rho.take 9
    let rho_slot := rho.drop 9
    have hlen_bit : rho_bit.length = 9 := by simp [rho_bit, hrho]
    have hrho_split : rho = rho_bit ++ rho_slot := (List.take_append_drop 9 rho).symm
    have hpow : 2 ^ (9 + s) = 512 * 2 ^ s := by rw [Nat.pow_add]
    rw [hpow, sumTo_mul_split_ext _ 512 (2 ^ s)]
    have hslot : sumTo (fun q =>
        sumTo (fun b =>
          eqTab rho (b + 512 * q) *
            (if (b + 512 * q) / 512 = t.slot then
              frob t.frob (slotBasis ⟨(b + 512 * q) % 512, Nat.mod_lt _ (by omega)⟩)
            else 0)) 512) (2 ^ s) =
        sumTo (fun q =>
          if q = t.slot then
            eqTab rho_slot q *
              sumTo (fun b =>
                if hb : b < 512 then eqTab rho_bit b * frob t.frob (slotBasis ⟨b, hb⟩) else 0) 512
          else 0) (2 ^ s) := by
      apply sumTo_congr
      intro q _
      by_cases hq : q = t.slot
      · rw [ite_eq_left hq, ← sumTo_mul_left_ext]
        apply sumTo_congr
        intro b hb
        have hd : (b + 512 * q) / 512 = q := by omega
        have hm : (b + 512 * q) % 512 = b := by omega
        have hfin : (⟨(b + 512 * q) % 512, Nat.mod_lt _ (by omega)⟩ : Fin 512) = ⟨b, hb⟩ := Fin.ext hm
        have heq : eqTab rho (b + 512 * q) = eqTab rho_bit b * eqTab rho_slot q := by
          rw [hrho_split, eqTab_append_ext, hlen_bit,
            show 2 ^ 9 = 512 from rfl, hd, ← eqTab_mod_ext rho_bit (b + 512 * q), hlen_bit,
            show 2 ^ 9 = 512 from rfl, hm]
        rw [hd, ite_eq_left hq, hfin, dite_eq_left hb, heq]
        exact mul_left_comm_ext _ _ _
      · rw [ite_eq_right hq]
        apply sumTo_eq_zero
        intro b hb
        have hd : (b + 512 * q) / 512 = q := by omega
        rw [hd, ite_eq_right hq]
        exact LawfulCommRing.mul_zero _
    rw [hslot, sumTo_ite_eq_single_ext (2 ^ s) t.slot ht]
    exact congrArg (eqTab rho_slot t.slot * ·) (sumTo_eqTab512_mul_frob rho_bit hlen_bit t.frob)

/-- **Verifier Closed-Form Weight Equivalence (`mle_stepWeightTab_eq_evalStepWeight`).**
Proves that the multilinear extension `mle (stepWeightTab rows m r_i γ tau_tail) rho` of the
prover's `(9 + s)`-variable inner sumcheck weight table equals the verifier's `O(|terms| + s)`
closed-form `evalStepWeight rows m r_i γ tau_tail rho`, connecting `tildeBetaFrob_eq_rank1_product`,
`gf2_64_frob64_id`, and the closed-form tail weight directly into the verifier's final check. -/
theorem mle_stepWeightTab_eq_evalStepWeight
    (rows : Nat → BinExtRow) (m s : Nat) (hvalid : BinExtSystemValid rows m s)
    (r_i tau_tail rho : List BinExt320)
    (htau : tau_tail.length = 9 + s) (hrho : rho.length = 9 + s)
    (γ : BinExt320) :
    mle (stepWeightTab rows m r_i γ tau_tail) rho =
      evalStepWeight rows m r_i γ tau_tail rho := by
  rw [← sum_eq_mul_eq_mle_ext, hrho]
  have hsplit : sumTo (fun idx => eqTab rho idx * stepWeightTab rows m r_i γ tau_tail idx) (2 ^ (9 + s)) =
      sumTo (fun idx => eqTab rho idx * rowWeightTab rows m r_i γ idx) (2 ^ (9 + s)) +
      sumTo (fun idx => eqTab rho idx * tailWeightTab tau_tail γ idx) (2 ^ (9 + s)) := by
    rw [← sumTo_add_ext]
    apply sumTo_congr
    intro idx _
    unfold stepWeightTab
    grind
  rw [hsplit]
  unfold evalStepWeight
  congr 1
  · -- Algebraic CSR part
    have hdist : sumTo (fun idx => eqTab rho idx * rowWeightTab rows m r_i γ idx) (2 ^ (9 + s)) =
        sumTo (fun idx => sumTo (fun i =>
          eqTab rho idx * (eqTab r_i i *
            (linWeightTab (rows i).a.terms idx +
              γ * linWeightTab (rows i).b.terms idx +
              γ ^ 2 * linWeightTab (rows i).c.terms idx))) (2 ^ m)) (2 ^ (9 + s)) := by
      apply sumTo_congr
      intro idx _
      unfold rowWeightTab
      rw [← sumTo_mul_left_ext]
    rw [hdist, sumTo_comm_ext]
    apply sumTo_congr
    intro i hi
    obtain ⟨ha, hb, hc⟩ := hvalid i hi
    have hrow : sumTo (fun idx =>
        eqTab rho idx * (eqTab r_i i *
          (linWeightTab (rows i).a.terms idx +
            γ * linWeightTab (rows i).b.terms idx +
            γ ^ 2 * linWeightTab (rows i).c.terms idx))) (2 ^ (9 + s)) =
        eqTab r_i i * (
          sumTo (fun idx => eqTab rho idx * linWeightTab (rows i).a.terms idx) (2 ^ (9 + s)) +
          γ * sumTo (fun idx => eqTab rho idx * linWeightTab (rows i).b.terms idx) (2 ^ (9 + s)) +
          γ ^ 2 * sumTo (fun idx => eqTab rho idx * linWeightTab (rows i).c.terms idx) (2 ^ (9 + s))) := by
      rw [← sumTo_mul_left_ext γ, ← sumTo_mul_left_ext (γ ^ 2),
        ← sumTo_add_ext, ← sumTo_add_ext, ← sumTo_mul_left_ext]
      apply sumTo_congr
      intro idx _
      grind
    rw [hrow, sumTo_eqTab_mul_linWeightTab s rho hrho _ ha,
      sumTo_eqTab_mul_linWeightTab s rho hrho _ hb,
      sumTo_eqTab_mul_linWeightTab s rho hrho _ hc]
  · -- Tail-zeroing closed form
    let tau_lo := tau_tail.take 6
    let tau_k := (tau_tail.drop 6).take 3
    let tau_slot := tau_tail.drop 9
    let rho_lo := rho.take 6
    let rho_k := (rho.drop 6).take 3
    let rho_slot := rho.drop 9
    have htau_lo_len : tau_lo.length = 6 := by simp [tau_lo, htau]; omega
    have htau_k_len : tau_k.length = 3 := by simp [tau_k, htau]; omega
    have htau_slot_len : tau_slot.length = s := by simp [tau_slot, htau]
    have hrho_lo_len : rho_lo.length = 6 := by simp [rho_lo, hrho]; omega
    have hrho_k_len : rho_k.length = 3 := by simp [rho_k, hrho]; omega
    have hrho_slot_len : rho_slot.length = s := by simp [rho_slot, hrho]
    have htau_eq : tau_tail = (tau_lo ++ tau_k) ++ tau_slot := by
      have h1 : tau_tail.take 9 = tau_lo ++ tau_k := by
        rw [show (9 : Nat) = 6 + 3 from rfl, List.take_add]
      rw [← h1, List.take_append_drop]
    have hrho_eq : rho = (rho_lo ++ rho_k) ++ rho_slot := by
      have h1 : rho.take 9 = rho_lo ++ rho_k := by
        rw [show (9 : Nat) = 6 + 3 from rfl, List.take_add]
      rw [← h1, List.take_append_drop]
    have hpow : 2 ^ (9 + s) = 512 * 2 ^ s := by rw [Nat.pow_add]
    rw [hpow, sumTo_mul_split_ext _ 512 (2 ^ s)]
    have hfact : sumTo (fun q =>
        sumTo (fun b => eqTab rho (b + 512 * q) * tailWeightTab tau_tail γ (b + 512 * q)) 512) (2 ^ s) =
        γ ^ 3 * sumTo (fun q => eqTab tau_slot q * eqTab rho_slot q) (2 ^ s) *
          sumTo (fun b => eqTab (tau_lo ++ tau_k) b * eqTab (rho_lo ++ rho_k) b * tailMask512 b) 512 := by
      rw [← sumTo_mul_left_ext (γ ^ 3), ← sumTo_mul_right_ext]
      apply sumTo_congr
      intro q _
      rw [← sumTo_mul_left_ext]
      apply sumTo_congr
      intro b hb
      have hd : (b + 512 * q) / 512 = q := by omega
      have hm : (b + 512 * q) % 512 = b := by omega
      have hlen_t9 : (tau_lo ++ tau_k).length = 9 := by simp [htau_lo_len, htau_k_len]
      have hlen_r9 : (rho_lo ++ rho_k).length = 9 := by simp [hrho_lo_len, hrho_k_len]
      have heq_t : eqTab tau_tail (b + 512 * q) = eqTab (tau_lo ++ tau_k) b * eqTab tau_slot q := by
        rw [htau_eq, eqTab_append_ext, hlen_t9, show 2 ^ 9 = 512 from rfl, hd,
          ← eqTab_mod_ext (tau_lo ++ tau_k) (b + 512 * q), hlen_t9, show 2 ^ 9 = 512 from rfl, hm]
      have heq_r : eqTab rho (b + 512 * q) = eqTab (rho_lo ++ rho_k) b * eqTab rho_slot q := by
        rw [hrho_eq, eqTab_append_ext, hlen_r9, show 2 ^ 9 = 512 from rfl, hd,
          ← eqTab_mod_ext (rho_lo ++ rho_k) (b + 512 * q), hlen_r9, show 2 ^ 9 = 512 from rfl, hm]
      have htm : tailMask512 (R := BinExt320) (b + 512 * q) = tailMask512 b := by
        unfold tailMask512
        rw [hm, Nat.mod_eq_of_lt hb]
      unfold tailWeightTab
      rw [heq_t, heq_r, htm]
      grind
    rw [hfact]
    have hslot_dot : sumTo (fun q => eqTab tau_slot q * eqTab rho_slot q) (2 ^ s) =
        eqEvalChar2 tau_slot rho_slot := by
      rw [← htau_slot_len]
      exact sumTo_eqTab_mul_eqTab tau_slot rho_slot (htau_slot_len.trans hrho_slot_len.symm)
    have hbit_dot : sumTo (fun b => eqTab (tau_lo ++ tau_k) b * eqTab (rho_lo ++ rho_k) b * tailMask512 b) 512 =
        eqEvalChar2 tau_lo rho_lo *
          (eqTab tau_k 5 * eqTab rho_k 5 + eqTab tau_k 6 * eqTab rho_k 6 + eqTab tau_k 7 * eqTab rho_k 7) := by
      rw [show (512 : Nat) = 64 * 8 from rfl, sumTo_mul_split_ext _ 64 8]
      have hper_k : sumTo (fun k =>
          sumTo (fun j =>
            eqTab (tau_lo ++ tau_k) (j + 64 * k) * eqTab (rho_lo ++ rho_k) (j + 64 * k) * tailMask512 (j + 64 * k)) 64) 8 =
          sumTo (fun k =>
            if 5 ≤ k then eqTab tau_k k * eqTab rho_k k * eqEvalChar2 tau_lo rho_lo else 0) 8 := by
        apply sumTo_congr
        intro k hk
        by_cases hk5 : 5 ≤ k
        · rw [ite_eq_left hk5]
          have hlo : sumTo (fun j => eqTab tau_lo j * eqTab rho_lo j) 64 = eqEvalChar2 tau_lo rho_lo := by
            rw [show (64 : Nat) = 2 ^ tau_lo.length by rw [htau_lo_len]]
            exact sumTo_eqTab_mul_eqTab tau_lo rho_lo (htau_lo_len.trans hrho_lo_len.symm)
          rw [← hlo, ← sumTo_mul_left_ext]
          apply sumTo_congr
          intro j hj
          have hd : (j + 64 * k) / 64 = k := by omega
          have hm : (j + 64 * k) % 64 = j := by omega
          have htm : tailMask512 (R := BinExt320) (j + 64 * k) = 1 := by
            unfold tailMask512
            have hlt512 : j + 64 * k < 512 := by omega
            rw [Nat.mod_eq_of_lt hlt512, ite_eq_right (by omega)]
            rfl
          have heq_t : eqTab (tau_lo ++ tau_k) (j + 64 * k) = eqTab tau_lo j * eqTab tau_k k := by
            rw [eqTab_append_ext, htau_lo_len, show 2 ^ 6 = 64 from rfl, hd,
              ← eqTab_mod_ext tau_lo (j + 64 * k), htau_lo_len, show 2 ^ 6 = 64 from rfl, hm]
          have heq_r : eqTab (rho_lo ++ rho_k) (j + 64 * k) = eqTab rho_lo j * eqTab rho_k k := by
            rw [eqTab_append_ext, hrho_lo_len, show 2 ^ 6 = 64 from rfl, hd,
              ← eqTab_mod_ext rho_lo (j + 64 * k), hrho_lo_len, show 2 ^ 6 = 64 from rfl, hm]
          rw [heq_t, heq_r, htm]
          grind
        · rw [ite_eq_right hk5]
          apply sumTo_eq_zero
          intro j hj
          have htm : tailMask512 (R := BinExt320) (j + 64 * k) = 0 := by
            unfold tailMask512
            have hlt512 : j + 64 * k < 512 := by omega
            rw [Nat.mod_eq_of_lt hlt512, ite_eq_left (by omega)]
            rfl
          rw [htm]
          exact LawfulCommRing.mul_zero _
      rw [hper_k]
      simp only [sumTo]
      have h0 : ¬ (5 ≤ (0 : Nat)) := by omega
      have h1 : ¬ (5 ≤ (1 : Nat)) := by omega
      have h2 : ¬ (5 ≤ (2 : Nat)) := by omega
      have h3 : ¬ (5 ≤ (3 : Nat)) := by omega
      have h4 : ¬ (5 ≤ (4 : Nat)) := by omega
      simp only [h0, h1, h2, h3, h4, show (5 : Nat) ≤ 5 by omega, show (5 : Nat) ≤ 6 by omega,
        show (5 : Nat) ≤ 7 by omega, ↓reduceIte]
      change ((((((0 : BinExt320) + 0 + 0 + 0 + 0 + 0) +
          eqTab tau_k 5 * eqTab rho_k 5 * eqEvalChar2 tau_lo rho_lo) +
          eqTab tau_k 6 * eqTab rho_k 6 * eqEvalChar2 tau_lo rho_lo) +
          eqTab tau_k 7 * eqTab rho_k 7 * eqEvalChar2 tau_lo rho_lo) = _)
      grind
    rw [hslot_dot, hbit_dot]
    unfold evalTailWeight
    grind

/-! #### End-to-End Rust-Aligned `BinExtMulCo` Protocol Soundness (`γ` Before `tau_tail` + Inner Degree-2 Sumcheck) -/

/-- Verifier acceptance predicate for the full transparent `BinExtMulCo` protocol matching
`binext_mul.rs::BinExtMulCo::verify` on challenge tuple `rs` of length `2 * m + 1 + 2 * (9 + s)`:
1. `tau_i = rs.take m` (`m` outer zero-check challenges),
2. `r_i = (rs.drop m).take m` (`m` outer degree-3 sumcheck challenges),
3. `γ = (rs.drop (2 * m)).headD 0` (`1` folding challenge drawn **before** `tau_tail`),
4. `tau_tail = (rs.drop (2 * m + 1)).take (9 + s)` (`9 + s` tail-zeroing challenges),
5. `rho = (rs.drop (2 * m + 1 + (9 + s))).take (9 + s)` (`9 + s` inner degree-2 sumcheck challenges),
ending in the exact PCS claim `mle (slotBits slots) rho` checked against the verifier's closed-form
`evalStepWeight`. -/
def binExtMulProtocolAccepts
    (rows : Nat → BinExtRow) (m s : Nat) (slots : Nat → Fin 512 → Bool)
    (P_outer : List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (P_finals : List BinExt320 → List BinExt320 → (BinExt320 × BinExt320 × BinExt320))
    (P_inner : List BinExt320 → List BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (rs : List BinExt320) : Bool :=
  let tau_i := rs.take m
  let r_i := (rs.drop m).take m
  let γ := (rs.drop (2 * m)).headD 0
  let tau_tail := (rs.drop (2 * m + 1)).take (9 + s)
  let rho := (rs.drop (2 * m + 1 + (9 + s))).take (9 + s)
  let finals := P_finals tau_i r_i
  let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
  let outerOk := decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected)
  let target := finals.1 + γ * finals.2.1 + γ ^ 2 * finals.2.2 + constSum rows m r_i γ
  let innerExpected := evalStepWeight rows m r_i γ tau_tail rho * mle (slotBits slots) rho
  let innerOk := decide (scRun (P_inner tau_i r_i γ tau_tail) (fun _ => 2) [] target rho = some innerExpected)
  outerOk && innerOk

/-- Per-round flip bound schedule for `binExtMulProtocolAccepts`:
`m` (`1` each) + `m` (`3` each) + `1` (`2` for `γ`) + `(9 + s)` (`1` each for `tau_tail`) +
`(9 + s)` (`2` each for inner degree-2 sumcheck) = `4 * m + 3 * s + 29` total. -/
def binExtMulDegAt (m s : Nat) (step : Nat) : Nat :=
  if step < m then 1
  else if step < 2 * m then 3
  else if step = 2 * m then 2
  else if step < 2 * m + 1 + (9 + s) then 1
  else 2

theorem degSum_binExtMulDegAt (m s : Nat) :
    degSum (binExtMulDegAt m s) 0 (2 * m + 1 + 2 * (9 + s)) = 4 * m + 3 * s + 29 := by
  have h1 : 2 * m + 1 + 2 * (9 + s) = m + (m + (1 + ((9 + s) + (9 + s)))) := by omega
  rw [h1, degSum_add, degSum_add, degSum_add, degSum_add]
  have s1 : degSum (binExtMulDegAt m s) 0 m = m * 1 :=
    degSum_const _ 1 m 0 (fun i hi => by
      unfold binExtMulDegAt; exact ite_eq_left (by omega))
  have s2 : degSum (binExtMulDegAt m s) (0 + m) m = m * 3 :=
    degSum_const _ 3 m (0 + m) (fun i hi => by
      unfold binExtMulDegAt; rw [ite_eq_right (by omega), ite_eq_left (by omega)])
  have s3 : degSum (binExtMulDegAt m s) (0 + m + m) 1 = 2 := by
    simp only [degSum]; unfold binExtMulDegAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have s4 : degSum (binExtMulDegAt m s) (0 + m + m + 1) (9 + s) = (9 + s) * 1 :=
    degSum_const _ 1 (9 + s) (0 + m + m + 1) (fun i hi => by
      unfold binExtMulDegAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])
  have s5 : degSum (binExtMulDegAt m s) (0 + m + m + 1 + (9 + s)) (9 + s) = (9 + s) * 2 :=
    degSum_const _ 2 (9 + s) (0 + m + m + 1 + (9 + s)) (fun i hi => by
      unfold binExtMulDegAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
  rw [s1, s2, s3, s4, s5]
  omega

/-- Round-by-round live state for `binExtMulProtocolAccepts`. -/
private def binExtMulLive
    (rows : Nat → BinExtRow) (m s : Nat) (slots : Nat → Fin 512 → Bool)
    (P_outer : List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (P_finals : List BinExt320 → List BinExt320 → (BinExt320 × BinExt320 × BinExt320))
    (P_inner : List BinExt320 → List BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (pref : List BinExt320) : Bool :=
  let A := sysA rows slots
  let B := sysB rows slots
  let C := sysC rows slots
  let mulDef : Nat → BinExt320 := fun i => A i * B i + C i
  let tailDef : Nat → BinExt320 := tailDefectTab (R := BinExt320) slots
  let K := 9 + s
  if pref.length < m then
    zeroLive mulDef m pref && allZero tailDef K
  else if pref.length < 2 * m then
    let tau_i := pref.take m
    let r_pref := pref.drop m
    scLive (P_outer tau_i) (fun _ => 3)
      (fun rp => cubeSum (foldTermsAll (outerMulTerms tau_i A B C) rp) (m - rp.length))
      0 r_pref && allZero tailDef K
  else if pref.length = 2 * m then
    let tau_i := pref.take m
    let r_i := (pref.drop m).take m
    let finals := P_finals tau_i r_i
    let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
    decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected) &&
      decide (finals.1 = mle A r_i) &&
      decide (finals.2.1 = mle B r_i) &&
      decide (finals.2.2 = mle C r_i) &&
      allZero tailDef K
  else if pref.length < 2 * m + 1 + K then
    let tau_i := pref.take m
    let r_i := (pref.drop m).take m
    let γ := (pref.drop (2 * m)).headD 0
    let t_pref := pref.drop (2 * m + 1)
    let finals := P_finals tau_i r_i
    let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
    let algDef := (finals.1 + mle A r_i) + γ * (finals.2.1 + mle B r_i) + γ ^ 2 * (finals.2.2 + mle C r_i)
    let innerDef : Nat → BinExt320 := fun idx => algDef + γ ^ 3 * tailDef idx
    decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected) &&
      zeroLive innerDef K t_pref
  else if pref.length < 2 * m + 1 + 2 * K then
    let tau_i := pref.take m
    let r_i := (pref.drop m).take m
    let γ := (pref.drop (2 * m)).headD 0
    let tau_tail := (pref.drop (2 * m + 1)).take K
    let rho_pref := pref.drop (2 * m + 1 + K)
    let finals := P_finals tau_i r_i
    let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
    let target := finals.1 + γ * finals.2.1 + γ ^ 2 * finals.2.2 + constSum rows m r_i γ
    decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected) &&
      scLive (P_inner tau_i r_i γ tau_tail) (fun _ => 2)
        (fun rp => cubeSum (foldTermsAll (innerMulTerms rows m r_i γ tau_tail slots) rp) (K - rp.length))
        target rho_pref
  else
    binExtMulProtocolAccepts rows m s slots P_outer P_finals P_inner pref

/-- **End-to-End `BinExtMulCo` Soundness over Any Challenge Set `S` (`binExtMul_end_to_end_sound`).**
For any valid CSR `BinExtSystem` (`rows`, `BinExtSystemValid rows m s`) and committed 512-bit slot
table `slots`: if either some row `i < 2^m` violates `evalLin slots (rows i).a * evalLin slots (rows i).b + evalLin slots (rows i).c = 0`
OR some slot `slotIdx < 2^s` violates `TailZero (slots slotIdx)`, then against ANY adaptive prover
strategies `(P_outer, P_finals, P_inner)` following the exact Rust challenge order
`(tau_i, r_i, γ, tau_tail, rho)` and inner degree-2 sumcheck checked against `evalStepWeight`,
at most a `(4 * m + 3 * s + 29) / |S|` fraction of challenge tuples accept. -/
theorem binExtMul_end_to_end_sound
    (S : List BinExt320) (hS : S.Nodup)
    (rows : Nat → BinExtRow) (m s : Nat) (hvalid : BinExtSystemValid rows m s)
    (slots : Nat → Fin 512 → Bool)
    (P_outer : List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (P_finals : List BinExt320 → List BinExt320 → (BinExt320 × BinExt320 × BinExt320))
    (P_inner : List BinExt320 → List BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (hbad : (∃ i < 2 ^ m, evalLin slots (rows i).a * evalLin slots (rows i).b + evalLin slots (rows i).c ≠ 0) ∨
            (∃ slotIdx < 2 ^ s, ¬ TailZero (slots slotIdx))) :
    ((tuples S (2 * m + 1 + 2 * (9 + s))).filter
      (binExtMulProtocolAccepts rows m s slots P_outer P_finals P_inner)).length * S.length ≤
      (4 * m + 3 * s + 29) * S.length ^ (2 * m + 1 + 2 * (9 + s)) := by
  let K := 9 + s
  let N := 2 * m + 1 + 2 * K
  let A := sysA rows slots
  let B := sysB rows slots
  let C := sysC rows slots
  let mulDef : Nat → BinExt320 := fun i => A i * B i + C i
  let tailDef : Nat → BinExt320 := tailDefectTab (R := BinExt320) slots
  let live := binExtMulLive rows m s slots P_outer P_finals P_inner
  have hnil_bound : ∀ (p : BinExt320 → Bool) (bnd : Nat),
      (∀ r ∈ S, p r = false) → (S.filter p).length ≤ bnd := by
    intro p bnd hp
    have : S.filter p = [] := List.filter_eq_nil_iff.mpr (fun r hr => by rw [hp r hr]; decide)
    rw [this]; exact Nat.zero_le _
  have hdead : live [] = false := by
    unfold live binExtMulLive
    by_cases hm0 : (0 : Nat) < m
    · simp only [List.length_nil, hm0, ↓reduceIte, Bool.and_eq_false_iff]
      rcases hbad with ⟨i, hi, hne⟩ | ⟨slotIdx, hslot, hntail⟩
      · left
        cases hz : zeroLive mulDef m [] with
        | false => rfl
        | true => exact absurd ((allZero_iff _ _).mp hz i hi) hne
      · right
        cases ht : allZero tailDef K with
        | false => rfl
        | true => exact absurd ((tailDefectTab_allZero_iff (R := BinExt320) s slots).mp ht slotIdx hslot) hntail
    · have hmEq0 : m = 0 := by omega
      subst hmEq0
      have hn1 : ¬ (([] : List BinExt320).length < 0) := by simp
      have hn2 : ¬ (([] : List BinExt320).length < 2 * 0) := by simp
      have h3 : ([] : List BinExt320).length = 2 * 0 := by simp
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left h3]
      dsimp only
      simp only [List.take_nil, List.drop_nil]
      rcases hbad with ⟨i, hi, hne⟩ | ⟨slotIdx, hslot, hntail⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        cases hchk : (decide (scRun (P_outer []) (fun _ => 3) [] 0 [] =
            some (mle (eqTab []) [] * ((P_finals [] []).1 * (P_finals [] []).2.1 + (P_finals [] []).2.2))) &&
            decide ((P_finals [] []).1 = mle A []) &&
            decide ((P_finals [] []).2.1 = mle B []) &&
            decide ((P_finals [] []).2.2 = mle C [])) with
        | false => exact Bool.false_and _
        | true =>
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨⟨hsc, hva⟩, hvb⟩, hvc⟩
          simp only [scRun, Option.some.injEq] at hsc
          rw [hva, hvb, hvc] at hsc
          have hmleEq : mle (eqTab ([] : List BinExt320)) [] = 1 := rfl
          have hmleA : mle A [] = A 0 := rfl
          have hmleB : mle B [] = B 0 := rfl
          have hmleC : mle C [] = C 0 := rfl
          rw [hmleEq, hmleA, hmleB, hmleC] at hsc
          have hmul0 : A 0 * B 0 + C 0 = 0 := by
            have : (1 : BinExt320) * (A 0 * B 0 + C 0) = A 0 * B 0 + C 0 := by grind
            rw [this] at hsc
            exact hsc.symm
          exact hne hmul0
      · cases ht : allZero tailDef K with
        | false => exact Bool.and_false _
        | true => exact absurd ((tailDefectTab_allZero_iff (R := BinExt320) s slots).mp ht slotIdx hslot) hntail
  have hflip : ∀ pref : List BinExt320, pref.length < N → live pref = false →
      (S.filter (fun r => live (pref ++ [r]))).length ≤ binExtMulDegAt m s pref.length := by
    intro pref hlen hdeadPref
    have hlen_snoc : ∀ r : BinExt320, (pref ++ [r]).length = pref.length + 1 := fun _ => by simp
    by_cases h1 : pref.length < m
    · -- Stage 1: sampling `tau_i` (`degAt = 1`)
      have hdeg1 : binExtMulDegAt m s pref.length = 1 := by simp [binExtMulDegAt, h1]
      rw [hdeg1]
      unfold live binExtMulLive at hdeadPref
      rw [ite_eq_left h1] at hdeadPref
      cases ht : allZero tailDef K with
      | false =>
        apply hnil_bound
        intro r _
        unfold live binExtMulLive
        by_cases h1' : (pref ++ [r]).length < m
        · rw [ite_eq_left h1']; change (_ && allZero tailDef K) = false; rw [ht, Bool.and_false]
        · rw [ite_eq_right h1']
          have h2' : (pref ++ [r]).length < 2 * m := by rw [hlen_snoc]; omega
          rw [ite_eq_left h2']; change (_ && allZero tailDef K) = false; rw [ht, Bool.and_false]
      | true =>
        change (zeroLive mulDef m pref && allZero tailDef K) = false at hdeadPref
        rw [ht, Bool.and_true] at hdeadPref
        refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_))
          (zero_flip_bound S hS mulDef m pref h1 hdeadPref)
        unfold live binExtMulLive at hr
        by_cases h1' : (pref ++ [r]).length < m
        · rw [ite_eq_left h1'] at hr; simp only [Bool.and_eq_true] at hr; exact hr.1
        · rw [ite_eq_right h1'] at hr
          have hfull : (pref ++ [r]).length = m := by rw [hlen_snoc] at *; omega
          have h2' : (pref ++ [r]).length < 2 * m := by omega
          rw [ite_eq_left h2'] at hr
          simp only [Bool.and_eq_true] at hr
          have hsc := hr.1
          have htake : (pref ++ [r]).take m = pref ++ [r] := List.take_of_length_le (by omega)
          have hdrop : (pref ++ [r]).drop m = [] := List.drop_eq_nil_of_le (by omega)
          rw [htake, hdrop] at hsc
          unfold scLive at hsc
          simp only [scRun, List.length_nil, Nat.sub_zero, foldTermsAll, Option.some.injEq,
            decide_eq_true_eq] at hsc
          rw [outerMulTerms_cubeSum m (pref ++ [r]) hfull A B C] at hsc
          have hmleEq : mle (fun i => CommRingOps.sub (CommRingOps.mul (A i) (B i)) (C i)) (pref ++ [r]) =
              mle mulDef (pref ++ [r]) := by
            have hf : (fun i => CommRingOps.sub (CommRingOps.mul (A i) (B i)) (C i)) = mulDef := by
              funext i; exact binExt_sub_eq_add (A i * B i) (C i)
            rw [hf]
          rw [hmleEq] at hsc
          rw [zeroLive_full mulDef m (pref ++ [r]) hfull]
          exact decide_eq_true hsc.symm
    · by_cases h2 : pref.length < 2 * m
      · -- Stage 2: outer `m`-round degree-3 sumcheck (`degAt = 3`)
        have hdeg3 : binExtMulDegAt m s pref.length = 3 := by simp [binExtMulDegAt, h1, h2]
        rw [hdeg3]
        unfold live binExtMulLive at hdeadPref
        rw [ite_eq_right h1, ite_eq_left h2] at hdeadPref
        cases ht : allZero tailDef K with
        | false =>
          apply hnil_bound
          intro r _
          unfold live binExtMulLive
          have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
          rw [ite_eq_right hn1]
          by_cases h2' : (pref ++ [r]).length < 2 * m
          · rw [ite_eq_left h2']; change (_ && allZero tailDef K) = false; rw [ht, Bool.and_false]
          · rw [ite_eq_right h2']
            have h3' : (pref ++ [r]).length = 2 * m := by rw [hlen_snoc] at *; omega
            rw [ite_eq_left h3']; dsimp only; change (_ && allZero tailDef K) = false; rw [ht, Bool.and_false]
        | true =>
          change (_ && allZero tailDef K) = false at hdeadPref
          rw [ht, Bool.and_true] at hdeadPref
          let tau_i := pref.take m
          let r_pref := pref.drop m
          have hrlen : r_pref.length < m := by simp [r_pref]; omega
          let ts := outerMulTerms tau_i A B C
          have hvalidO : TermsValid ts := outerMulTerms_valid tau_i A B C
          have hD : ∀ t ∈ ts, ∀ i, termDeg t i ≤ (fun _ => 3) i := outerMulTerms_deg_le_three tau_i A B C
          have hscFlip := sumcheck_flip_bound S hS m (fun _ => 3)
            (fun rp => cubeSum (foldTermsAll ts rp) (m - rp.length))
            (fun rp => roundPoly (foldTermsAll ts rp) (m - rp.length - 1))
            (fun rp r hrp => by
              rw [roundPoly_eval (foldTermsAll_valid rp hvalidO), foldTermsAll_snoc]
              congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            (fun rp _ => roundPoly_length _ _ _ (fun t ht' => by
              have := foldTermsAll_deg (D := fun _ => 3) rp (s := 0)
                (fun t0 ht0 i => hD t0 ht0 i) t ht' 0
              simpa only [Nat.zero_add, Nat.add_zero] using this))
            (fun rp hrp => by
              obtain ⟨k, hk⟩ : ∃ k, m - rp.length = k + 1 := ⟨m - rp.length - 1, by omega⟩
              have e : ∀ x : BinExt320, m - (rp ++ [x]).length = k := fun x => by
                simp only [List.length_append, List.length_cons, List.length_nil]; omega
              rw [hk, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc])
            (P_outer tau_i) 0 r_pref hrlen hdeadPref
          refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hscFlip
          unfold live binExtMulLive at hr
          have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
          have hge_m : m ≤ pref.length := by omega
          have htake_m : (pref ++ [r]).take m = tau_i := List.take_append_of_le_length hge_m
          have hdrop_m : (pref ++ [r]).drop m = r_pref ++ [r] := List.drop_append_of_le_length hge_m
          rw [ite_eq_right hn1] at hr
          by_cases h2' : (pref ++ [r]).length < 2 * m
          · rw [ite_eq_left h2'] at hr; dsimp only at hr; rw [htake_m, hdrop_m] at hr
            simp only [Bool.and_eq_true] at hr; exact hr.1
          · rw [ite_eq_right h2'] at hr
            have h3' : (pref ++ [r]).length = 2 * m := by rw [hlen_snoc] at *; omega
            rw [ite_eq_left h3'] at hr
            have htake_r : ((pref ++ [r]).drop m).take m = r_pref ++ [r] := by
              rw [hdrop_m]; exact List.take_of_length_le (by simp [r_pref]; omega)
            dsimp only at hr; rw [htake_m, htake_r] at hr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
            rcases hr with ⟨⟨⟨⟨hsc, hva⟩, hvb⟩, hvc⟩, _⟩
            have hsub : mle (eqTab tau_i) (r_pref ++ [r]) * (mle A (r_pref ++ [r]) * mle B (r_pref ++ [r]) + mle C (r_pref ++ [r])) =
                evalMle ts (r_pref ++ [r]) := by
              rw [outerMulTerms_evalMle, binExt_sub_eq_add]
              rfl
            rw [hva, hvb, hvc, hsub] at hsc
            unfold scLive; dsimp only
            have hrfull : (r_pref ++ [r]).length = m := by
              have h3s : pref.length + 1 = 2 * m := by rw [← hlen_snoc r]; exact h3'
              simp [r_pref]; omega
            have hcEq : cubeSum (foldTermsAll ts (r_pref ++ [r])) (m - (r_pref ++ [r]).length) =
                evalMle ts (r_pref ++ [r]) := by
              rw [hrfull, Nat.sub_self, ← evalTerms_foldTermsAll]
              show CommRingOps.add CommRingOps.zero (evalTerms (foldTermsAll ts (r_pref ++ [r])) 0) = _
              rw [LawfulCommRing.zero_add]
            apply decide_eq_true; rw [hcEq]; exact hsc
      · by_cases h3 : pref.length = 2 * m
        · -- Stage 3: sampling `γ` BEFORE `tau_tail` (`degAt = 2`)
          have hdeg2 : binExtMulDegAt m s pref.length = 2 := by
            unfold binExtMulDegAt
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rw [hdeg2]
          unfold live binExtMulLive at hdeadPref
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hdeadPref
          let tau_i := pref.take m
          let r_i := (pref.drop m).take m
          let finals := P_finals tau_i r_i
          let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
          let outerOk := decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected)
          have hge_m : m ≤ pref.length := by omega
          have hge_2m : 2 * m ≤ pref.length := by omega
          have htake_m : ∀ γ : BinExt320, (pref ++ [γ]).take m = tau_i :=
            fun _ => List.take_append_of_le_length hge_m
          have htake_r : ∀ γ : BinExt320, ((pref ++ [γ]).drop m).take m = r_i := fun γ => by
            rw [List.drop_append_of_le_length hge_m]
            exact List.take_append_of_le_length (by simp; omega)
          have hdrop_2m : ∀ γ : BinExt320, (pref ++ [γ]).drop (2 * m) = [γ] := fun γ => by
            rw [← h3, List.drop_left]
          have hdrop_2m1 : ∀ γ : BinExt320, (pref ++ [γ]).drop (2 * m + 1) = [] := fun γ => by
            exact List.drop_eq_nil_of_le (by rw [hlen_snoc]; omega)
          cases hoOk : outerOk with
          | false =>
            apply hnil_bound
            intro γ _
            unfold live binExtMulLive
            have hn1 : ¬ ((pref ++ [γ]).length < m) := by rw [hlen_snoc]; omega
            have hn2 : ¬ ((pref ++ [γ]).length < 2 * m) := by rw [hlen_snoc]; omega
            have hn3 : ¬ ((pref ++ [γ]).length = 2 * m) := by rw [hlen_snoc]; omega
            have h4' : (pref ++ [γ]).length < 2 * m + 1 + K := by rw [hlen_snoc]; omega
            rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left h4']
            dsimp only; rw [htake_m γ, htake_r γ]
            change (outerOk && _) = false; rw [hoOk, Bool.false_and]
          | true =>
            let d₀ := finals.1 + mle A r_i
            let d₁ := finals.2.1 + mle B r_i
            let d₂ := finals.2.2 + mle C r_i
            have hstep_to_allZero : ∀ γ : BinExt320, live (pref ++ [γ]) = true →
                allZero (fun idx => (d₀ + γ * d₁ + γ ^ 2 * d₂) + γ ^ 3 * tailDef idx) K = true := by
              intro γ hγ
              unfold live binExtMulLive at hγ
              have hn1 : ¬ ((pref ++ [γ]).length < m) := by rw [hlen_snoc]; omega
              have hn2 : ¬ ((pref ++ [γ]).length < 2 * m) := by rw [hlen_snoc]; omega
              have hn3 : ¬ ((pref ++ [γ]).length = 2 * m) := by rw [hlen_snoc]; omega
              have h4' : (pref ++ [γ]).length < 2 * m + 1 + K := by rw [hlen_snoc]; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left h4'] at hγ
              dsimp only at hγ
              rw [htake_m γ, htake_r γ, hdrop_2m γ, hdrop_2m1 γ] at hγ
              simp only [List.headD_cons, zeroLive, foldAll, List.length_nil, Nat.sub_zero,
                Bool.and_eq_true] at hγ
              exact hγ.2
            by_cases hd_nz : d₀ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0
            · -- At least one outer claim `(va, vb, vc)` is false: at `idx = 0`, `tailDef 0 = 0`,
              -- so `allZero` forces `d₀ + γ·d₁ + γ²·d₂ = 0` (`≤ 2` roots in `S`).
              refine Nat.le_trans (length_filter_mono S _ _ (fun γ _ hγ => ?_))
                (gammaQuadPoly_roots_le_two S hS d₀ d₁ d₂ hd_nz)
              have hall := (allZero_iff _ _).mp (hstep_to_allZero γ hγ) 0 (Nat.two_pow_pos K)
              have ht0 : tailDef 0 = 0 := by
                unfold tailDef tailDefectTab tailMask512
                have h0lt : (0 : Nat) % 512 < 320 := by decide
                rw [ite_eq_left h0lt]
                exact LawfulCommRing.zero_mul _
              rw [ht0] at hall
              have hmul0 : γ ^ 3 * (0 : BinExt320) = 0 := LawfulCommRing.mul_zero _
              have hadd0 : (d₀ + γ * d₁ + γ ^ 2 * d₂) + 0 = d₀ + γ * d₁ + γ ^ 2 * d₂ :=
                LawfulCommRing.add_zero _
              have hsum0 : d₀ + γ * d₁ + γ ^ 2 * d₂ = 0 := by
                rw [hmul0, hadd0] at hall
                exact hall
              apply decide_eq_true
              rw [gammaQuadPoly_eval]
              change CommRingOps.add d₀ (CommRingOps.add (γ * d₁) (γ ^ 2 * d₂)) = 0
              rw [← LawfulCommRing.add_assoc]
              exact hsum0
            · -- All three outer claims are true, so `tailDef` must be nonzero at some `idx < 2^K`:
              -- `allZero` forces `γ^3 * tailDef idx = 0`, hence `γ = 0` (`≤ 1 ≤ 2` roots in `S`).
              have hd0 : d₀ = 0 := by
                apply Decidable.byContradiction
                intro h; exact hd_nz (.inl h)
              have hd1 : d₁ = 0 := by
                apply Decidable.byContradiction
                intro h; exact hd_nz (.inr (.inl h))
              have hd2 : d₂ = 0 := by
                apply Decidable.byContradiction
                intro h; exact hd_nz (.inr (.inr h))
              have hva : finals.1 = mle A r_i := (eq_of_add_eq_zero_binExt hd0).symm
              have hvb : finals.2.1 = mle B r_i := (eq_of_add_eq_zero_binExt hd1).symm
              have hvc : finals.2.2 = mle C r_i := (eq_of_add_eq_zero_binExt hd2).symm
              have htFalse : allZero tailDef K = false := by
                change (outerOk && decide (finals.1 = mle A r_i) && decide (finals.2.1 = mle B r_i) &&
                  decide (finals.2.2 = mle C r_i) && allZero tailDef K) = false at hdeadPref
                rw [hoOk, hva, hvb, hvc] at hdeadPref
                simpa using hdeadPref
              have hexTail : ∃ idx, idx < 2 ^ K ∧ tailDef idx ≠ 0 := by
                apply Decidable.byContradiction
                intro hno
                have htrue : allZero tailDef K = true := (allZero_iff _ _).mpr fun idx hidx => by
                  apply Decidable.byContradiction
                  intro hne; exact hno ⟨idx, hidx, hne⟩
                rw [htrue] at htFalse; exact absurd htFalse (by decide)
              obtain ⟨idx, hidx, hidxNe⟩ := hexTail
              have hle1 : (S.filter fun γ => decide ((gammaQuadPoly 0 1 0).eval γ = 0)).length ≤ 2 :=
                gammaQuadPoly_roots_le_two S hS 0 1 0 (.inr (.inl LawfulIntegralDomain.zero_ne_one.symm))
              refine Nat.le_trans (length_filter_mono S _ _ (fun γ _ hγ => ?_)) hle1
              have hall := (allZero_iff _ _).mp (hstep_to_allZero γ hγ) idx hidx
              rw [hd0, hd1, hd2] at hall
              have hmul0 : γ ^ 3 * tailDef idx = 0 := by
                have hz : ((0 : BinExt320) + γ * 0 + γ ^ 2 * 0) = 0 := by
                  rw [show γ * (0 : BinExt320) = 0 from LawfulCommRing.mul_zero _,
                      show γ ^ 2 * (0 : BinExt320) = 0 from LawfulCommRing.mul_zero _,
                      show (0 : BinExt320) + 0 = 0 from LawfulCommRing.add_zero _,
                      show (0 : BinExt320) + 0 = 0 from LawfulCommRing.add_zero _]
                rw [hz] at hall
                rw [show (0 : BinExt320) + γ ^ 3 * tailDef idx = γ ^ 3 * tailDef idx from LawfulCommRing.zero_add _] at hall
                exact hall
              have hγ3 : γ ^ 3 = 0 :=
                (LawfulIntegralDomain.mul_eq_zero _ _ hmul0).resolve_right hidxNe
              have hγ0 : γ = 0 := by
                have h12 : γ * (γ * (γ * 1)) = 0 := hγ3
                rcases LawfulIntegralDomain.mul_eq_zero _ _ h12 with h | h
                · exact h
                · rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h' | h'
                  · exact h'
                  · rcases LawfulIntegralDomain.mul_eq_zero _ _ h' with h'' | h''
                    · exact h''
                    · exact absurd h''.symm LawfulIntegralDomain.zero_ne_one
              apply decide_eq_true
              rw [gammaQuadPoly_eval, hγ0]
              change (0 : BinExt320) + (0 * 1 + (0 : BinExt320) ^ 2 * 0) = 0
              grind
        · by_cases h4 : pref.length < 2 * m + 1 + K
          · -- Stage 4: sampling `tau_tail` AFTER `γ` (`degAt = 1`)
            have hdeg1 : binExtMulDegAt m s pref.length = 1 := by
              unfold binExtMulDegAt
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            rw [hdeg1]
            unfold live binExtMulLive at hdeadPref
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hdeadPref
            let tau_i := pref.take m
            let r_i := (pref.drop m).take m
            let γ := (pref.drop (2 * m)).headD 0
            let t_pref := pref.drop (2 * m + 1)
            let finals := P_finals tau_i r_i
            let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
            let outerOk := decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected)
            let algDef := (finals.1 + mle A r_i) + γ * (finals.2.1 + mle B r_i) + γ ^ 2 * (finals.2.2 + mle C r_i)
            let innerDef : Nat → BinExt320 := fun idx => algDef + γ ^ 3 * tailDef idx
            have hge_m : m ≤ pref.length := by omega
            have hge_2m1 : 2 * m + 1 ≤ pref.length := by omega
            have htake_m : ∀ r : BinExt320, (pref ++ [r]).take m = tau_i :=
              fun _ => List.take_append_of_le_length hge_m
            have htake_r : ∀ r : BinExt320, ((pref ++ [r]).drop m).take m = r_i := fun _ => by
              rw [List.drop_append_of_le_length hge_m]
              exact List.take_append_of_le_length (by simp; omega)
            have hhead_g : ∀ r : BinExt320, ((pref ++ [r]).drop (2 * m)).headD 0 = γ := fun _ => by
              rw [List.drop_append_of_le_length (by omega)]
              cases hdp : pref.drop (2 * m) with
              | nil =>
                have : (pref.drop (2 * m)).length = 0 := by rw [hdp]; rfl
                simp at this; omega
              | cons g gs => simp [γ, hdp]
            have hdrop_t : ∀ r : BinExt320, (pref ++ [r]).drop (2 * m + 1) = t_pref ++ [r] :=
              fun _ => List.drop_append_of_le_length hge_2m1
            cases hoOk : outerOk with
            | false =>
              apply hnil_bound
              intro r _
              unfold live binExtMulLive
              have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
              have hn2 : ¬ ((pref ++ [r]).length < 2 * m) := by rw [hlen_snoc]; omega
              have hn3 : ¬ ((pref ++ [r]).length = 2 * m) := by rw [hlen_snoc]; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3]
              by_cases h4' : (pref ++ [r]).length < 2 * m + 1 + K
              · rw [ite_eq_left h4']; dsimp only; rw [htake_m r, htake_r r]
                change (outerOk && _) = false; rw [hoOk, Bool.false_and]
              · rw [ite_eq_right h4']
                have h5' : (pref ++ [r]).length < 2 * m + 1 + 2 * K := by rw [hlen_snoc]; omega
                rw [ite_eq_left h5']; dsimp only; rw [htake_m r, htake_r r]
                change (outerOk && _) = false; rw [hoOk, Bool.false_and]
            | true =>
              have htDead : zeroLive innerDef K t_pref = false := by
                change (outerOk && zeroLive innerDef K t_pref) = false at hdeadPref
                rw [hoOk, Bool.true_and] at hdeadPref; exact hdeadPref
              have htLen : t_pref.length < K := by simp [t_pref]; omega
              refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_))
                (zero_flip_bound S hS innerDef K t_pref htLen htDead)
              unfold live binExtMulLive at hr
              have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
              have hn2 : ¬ ((pref ++ [r]).length < 2 * m) := by rw [hlen_snoc]; omega
              have hn3 : ¬ ((pref ++ [r]).length = 2 * m) := by rw [hlen_snoc]; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3] at hr
              by_cases h4' : (pref ++ [r]).length < 2 * m + 1 + K
              · rw [ite_eq_left h4'] at hr; dsimp only at hr
                rw [htake_m r, htake_r r, hhead_g r, hdrop_t r] at hr
                simp only [Bool.and_eq_true] at hr; exact hr.2
              · rw [ite_eq_right h4'] at hr
                have h5' : (pref ++ [r]).length < 2 * m + 1 + 2 * K := by rw [hlen_snoc]; omega
                rw [ite_eq_left h5'] at hr
                have htFull : (t_pref ++ [r]).length = K := by
                  have h4s : ¬ (pref.length + 1 < 2 * m + 1 + K) := by rw [← hlen_snoc r]; exact h4'
                  simp [t_pref]; omega
                have htake_t : ((pref ++ [r]).drop (2 * m + 1)).take K = t_pref ++ [r] := by
                  rw [hdrop_t r]; exact List.take_of_length_le (by omega)
                have hdrop_rho : (pref ++ [r]).drop (2 * m + 1 + K) = [] :=
                  List.drop_eq_nil_of_le (by rw [hlen_snoc] at *; omega)
                dsimp only at hr
                rw [htake_m r, htake_r r, hhead_g r, htake_t, hdrop_rho] at hr
                simp only [Bool.and_eq_true] at hr
                have hsc := hr.2
                unfold scLive at hsc
                simp only [scRun, List.length_nil, Nat.sub_zero, foldTermsAll, Option.some.injEq,
                  decide_eq_true_eq] at hsc
                have hrLen : r_i.length = m := by simp [r_i]; omega
                rw [innerCubeSum_eq_folded_target rows m s hvalid r_i (t_pref ++ [r]) hrLen htFull γ slots] at hsc
                rw [zeroLive_full innerDef K (t_pref ++ [r]) htFull]
                apply decide_eq_true
                have hmleInner : mle innerDef (t_pref ++ [r]) = algDef + γ ^ 3 * mle tailDef (t_pref ++ [r]) := by
                  unfold innerDef
                  rw [mle_add_ext, mle_const_ext, mle_smul_ext]
                rw [hmleInner]
                unfold algDef
                exact char2_folded_defect_eq_zero
                  finals.1 finals.2.1 finals.2.2
                  (mle A r_i) (mle B r_i) (mle C r_i)
                  (constSum rows m r_i γ) γ (mle tailDef (t_pref ++ [r])) hsc
          · -- Stage 5: inner `(9 + s)`-round degree-2 sumcheck (`degAt = 2`)
            have h5 : pref.length < 2 * m + 1 + 2 * K := hlen
            have hdeg2 : binExtMulDegAt m s pref.length = 2 := by
              unfold binExtMulDegAt
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            rw [hdeg2]
            unfold live binExtMulLive at hdeadPref
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5] at hdeadPref
            let tau_i := pref.take m
            let r_i := (pref.drop m).take m
            let γ := (pref.drop (2 * m)).headD 0
            let tau_tail := (pref.drop (2 * m + 1)).take K
            let rho_pref := pref.drop (2 * m + 1 + K)
            let finals := P_finals tau_i r_i
            let outerExpected := mle (eqTab tau_i) r_i * (finals.1 * finals.2.1 + finals.2.2)
            let outerOk := decide (scRun (P_outer tau_i) (fun _ => 3) [] 0 r_i = some outerExpected)
            let target := finals.1 + γ * finals.2.1 + γ ^ 2 * finals.2.2 + constSum rows m r_i γ
            have hge_m : m ≤ pref.length := by omega
            have hge_t : 2 * m + 1 + K ≤ pref.length := by omega
            have htake_m : ∀ r : BinExt320, (pref ++ [r]).take m = tau_i :=
              fun _ => List.take_append_of_le_length hge_m
            have htake_r : ∀ r : BinExt320, ((pref ++ [r]).drop m).take m = r_i := fun _ => by
              rw [List.drop_append_of_le_length hge_m]
              exact List.take_append_of_le_length (by simp; omega)
            have hhead_g : ∀ r : BinExt320, ((pref ++ [r]).drop (2 * m)).headD 0 = γ := fun _ => by
              rw [List.drop_append_of_le_length (by omega)]
              cases hdp : pref.drop (2 * m) with
              | nil =>
                have : (pref.drop (2 * m)).length = 0 := by rw [hdp]; rfl
                simp at this; omega
              | cons g gs => simp [γ, hdp]
            have htake_t : ∀ r : BinExt320, ((pref ++ [r]).drop (2 * m + 1)).take K = tau_tail := fun _ => by
              rw [List.drop_append_of_le_length (by omega)]
              exact List.take_append_of_le_length (by simp; omega)
            have hdrop_rho : ∀ r : BinExt320, (pref ++ [r]).drop (2 * m + 1 + K) = rho_pref ++ [r] :=
              fun _ => List.drop_append_of_le_length hge_t
            cases hoOk : outerOk with
            | false =>
              apply hnil_bound
              intro r _
              unfold live binExtMulLive
              have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
              have hn2 : ¬ ((pref ++ [r]).length < 2 * m) := by rw [hlen_snoc]; omega
              have hn3 : ¬ ((pref ++ [r]).length = 2 * m) := by rw [hlen_snoc]; omega
              have hn4 : ¬ ((pref ++ [r]).length < 2 * m + 1 + K) := by rw [hlen_snoc]; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]
              by_cases h5' : (pref ++ [r]).length < 2 * m + 1 + 2 * K
              · rw [ite_eq_left h5']; dsimp only; rw [htake_m r, htake_r r]
                change (outerOk && _) = false; rw [hoOk, Bool.false_and]
              · rw [ite_eq_right h5']; unfold binExtMulProtocolAccepts; dsimp only
                rw [htake_m r, htake_r r]; change (outerOk && _) = false; rw [hoOk, Bool.false_and]
            | true =>
              have hscDead : scLive (P_inner tau_i r_i γ tau_tail) (fun _ => 2)
                  (fun rp => cubeSum (foldTermsAll (innerMulTerms rows m r_i γ tau_tail slots) rp) (K - rp.length))
                  target rho_pref = false := by
                change (outerOk && _) = false at hdeadPref
                rw [hoOk, Bool.true_and] at hdeadPref; exact hdeadPref
              have hrhoLen : rho_pref.length < K := by simp [rho_pref]; omega
              let ts := innerMulTerms rows m r_i γ tau_tail slots
              have hvalidI : TermsValid ts := innerMulTerms_valid rows m r_i γ tau_tail slots
              have hDI : ∀ t ∈ ts, ∀ i, termDeg t i ≤ (fun _ => 2) i :=
                innerMulTerms_deg_le_two rows m r_i γ tau_tail slots
              have hscFlip := sumcheck_flip_bound S hS K (fun _ => 2)
                (fun rp => cubeSum (foldTermsAll ts rp) (K - rp.length))
                (fun rp => roundPoly (foldTermsAll ts rp) (K - rp.length - 1))
                (fun rp r hrp => by
                  rw [roundPoly_eval (foldTermsAll_valid rp hvalidI), foldTermsAll_snoc]
                  congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
                (fun rp _ => roundPoly_length _ _ _ (fun t ht' => by
                  have := foldTermsAll_deg (D := fun _ => 2) rp (s := 0)
                    (fun t0 ht0 i => hDI t0 ht0 i) t ht' 0
                  simpa only [Nat.zero_add, Nat.add_zero] using this))
                (fun rp hrp => by
                  obtain ⟨k, hk⟩ : ∃ k, K - rp.length = k + 1 := ⟨K - rp.length - 1, by omega⟩
                  have e : ∀ x : BinExt320, K - (rp ++ [x]).length = k := fun x => by
                    simp only [List.length_append, List.length_cons, List.length_nil]; omega
                  rw [hk, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc])
                (P_inner tau_i r_i γ tau_tail) target rho_pref hrhoLen hscDead
              refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hscFlip
              unfold live binExtMulLive at hr
              have hn1 : ¬ ((pref ++ [r]).length < m) := by rw [hlen_snoc]; omega
              have hn2 : ¬ ((pref ++ [r]).length < 2 * m) := by rw [hlen_snoc]; omega
              have hn3 : ¬ ((pref ++ [r]).length = 2 * m) := by rw [hlen_snoc]; omega
              have hn4 : ¬ ((pref ++ [r]).length < 2 * m + 1 + K) := by rw [hlen_snoc]; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4] at hr
              by_cases h5' : (pref ++ [r]).length < 2 * m + 1 + 2 * K
              · rw [ite_eq_left h5'] at hr; dsimp only at hr
                rw [htake_m r, htake_r r, hhead_g r, htake_t r, hdrop_rho r] at hr
                simp only [Bool.and_eq_true] at hr; exact hr.2
              · rw [ite_eq_right h5'] at hr
                unfold binExtMulProtocolAccepts at hr; dsimp only at hr
                have hrhoFull : (rho_pref ++ [r]).length = K := by
                  have h5s : ¬ (pref.length + 1 < 2 * m + 1 + 2 * K) := by rw [← hlen_snoc r]; exact h5'
                  simp [rho_pref]; omega
                have htake_rho : ((pref ++ [r]).drop (2 * m + 1 + K)).take K = rho_pref ++ [r] := by
                  rw [hdrop_rho r]; exact List.take_of_length_le (by omega)
                rw [htake_m r, htake_r r, hhead_g r, htake_t r, htake_rho] at hr
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
                have hsc := hr.2
                have htauLen : tau_tail.length = 9 + s := by simp [tau_tail]; omega
                rw [← mle_stepWeightTab_eq_evalStepWeight rows m s hvalid r_i tau_tail (rho_pref ++ [r]) htauLen hrhoFull γ,
                  ← innerMulTerms_evalMle] at hsc
                unfold scLive; dsimp only
                have hcEq : cubeSum (foldTermsAll ts (rho_pref ++ [r])) (K - (rho_pref ++ [r]).length) =
                    evalMle ts (rho_pref ++ [r]) := by
                  rw [hrhoFull, Nat.sub_self, ← evalTerms_foldTermsAll]
                  show CommRingOps.add CommRingOps.zero (evalTerms (foldTermsAll ts (rho_pref ++ [r])) 0) = _
                  rw [LawfulCommRing.zero_add]
                apply decide_eq_true; rw [hcEq]; exact hsc
  have hrbr := rbr_count S live (binExtMulDegAt m s) N hflip N [] (by simp) hdead
  rw [countLive_eq_filter_length, List.length_nil, degSum_binExtMulDegAt] at hrbr
  have hcongr : (tuples S N).filter (fun rs => live ([] ++ rs)) =
      (tuples S N).filter (binExtMulProtocolAccepts rows m s slots P_outer P_finals P_inner) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S N rs hrs
    simp only [List.nil_append]
    unfold live binExtMulLive
    have hn1 : ¬ (rs.length < m) := by omega
    have hn2 : ¬ (rs.length < 2 * m) := by omega
    have hn3 : ¬ (rs.length = 2 * m) := by omega
    have hn4 : ¬ (rs.length < 2 * m + 1 + K) := by omega
    have hn5 : ¬ (rs.length < 2 * m + 1 + 2 * K) := by omega
    rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4, ite_eq_right hn5]
  rwa [hcongr] at hrbr

/-- **Concrete End-to-End `BinExtMulCo` Soundness over `BinExt320` (`binExtMul_end_to_end_sound_binExt320`).**
Over `BinExt320` (`|BinExt320.elems| = 2^320`), for any valid CSR `BinExtSystem` (`rows`) and
committed 512-bit slot table `slots`, if either some row `i < 2^m` violates
`evalLin slots (rows i).a * evalLin slots (rows i).b + evalLin slots (rows i).c = 0`
or some slot `slotIdx < 2^s` violates `TailZero (slots slotIdx)`, then at most a
`(4 * m + 3 * s + 29) / 2^320` fraction of challenge tuples `(tau_i, r_i, γ, tau_tail, rho)`
accept (including the `(9 + s)`-round degree-2 inner sumcheck error `2 * (9 + s) / 2^320`). -/
theorem binExtMul_end_to_end_sound_binExt320
    (rows : Nat → BinExtRow) (m s : Nat) (hvalid : BinExtSystemValid rows m s)
    (slots : Nat → Fin 512 → Bool)
    (P_outer : List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (P_finals : List BinExt320 → List BinExt320 → (BinExt320 × BinExt320 × BinExt320))
    (P_inner : List BinExt320 → List BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → UniPoly BinExt320)
    (hbad : (∃ i < 2 ^ m, evalLin slots (rows i).a * evalLin slots (rows i).b + evalLin slots (rows i).c ≠ 0) ∨
            (∃ slotIdx < 2 ^ s, ¬ TailZero (slots slotIdx))) :
    ((tuples BinExt320.elems (2 * m + 1 + 2 * (9 + s))).filter
      (binExtMulProtocolAccepts rows m s slots P_outer P_finals P_inner)).length * 2 ^ 320 ≤
      (4 * m + 3 * s + 29) * (2 ^ 320) ^ (2 * m + 1 + 2 * (9 + s)) := by
  have h := binExtMul_end_to_end_sound
    BinExt320.elems BinExt320.nodup_elems rows m s hvalid slots P_outer P_finals P_inner hbad
  rwa [BinExt320.length_elems] at h

end CombinedSoundness

/-! ## 3. Flat Block-Wide Linear `SpineStep` IVC + SIMD Batch Soundness -/

/-- Public statement proved by a flat block-wide linear `SpineStep` IVC proof `(π_{h-1}, B_h) → π_h`:
carries `stepVk` as a public input field (avoiding circular VK hashing inside the step circuit)
alongside `genesisState`, `currentState`, block `height`, and cumulative `totalTxs`. -/
structure StepStmt (VK S : Type) where
  stepVk : VK
  genesisState : S
  currentState : S
  height : Nat
  totalTxs : Nat
  deriving DecidableEq, Repr

/-- Exact `n`-step state transition chain `s₀ → s₁ → … → s_n` under base relation `StepRel`. -/
inductive StepsN {S : Type} (StepRel : S → S → Prop) : Nat → S → S → Prop where
  | zero (s : S) : StepsN StepRel 0 s s
  | succ {n : Nat} {s₁ s₂ s₃ : S} :
      StepRel s₁ s₂ → StepsN StepRel n s₂ s₃ → StepsN StepRel (n + 1) s₁ s₃

/-- Reflexive-transitive closure of `StepRel`. -/
inductive Rtc {S : Type} (StepRel : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Rtc StepRel s s
  | step {s₁ s₂ s₃ : S} : StepRel s₁ s₂ → Rtc StepRel s₂ s₃ → Rtc StepRel s₁ s₃

theorem StepsN.trans {S : Type} {StepRel : S → S → Prop} :
    ∀ {m n : Nat} {s₁ s₂ s₃ : S},
      StepsN StepRel m s₁ s₂ → StepsN StepRel n s₂ s₃ → StepsN StepRel (m + n) s₁ s₃
  | 0, _, _, _, _, .zero _, h₂ => by simpa only [Nat.zero_add] using h₂
  | m + 1, n, _, _, _, .succ hstep hrest, h₂ => by
    rw [Nat.succ_add]
    exact .succ hstep (StepsN.trans hrest h₂)

theorem StepsN.toRtc {S : Type} {StepRel : S → S → Prop} :
    ∀ {n : Nat} {s₁ s₂ : S}, StepsN StepRel n s₁ s₂ → Rtc StepRel s₁ s₂
  | 0, _, _, .zero s => .refl s
  | _ + 1, _, _, .succ hstep hrest => .step hstep (StepsN.toRtc hrest)

/-- A `B`-lane SIMD batch of chained transitions `s₀ = prevState, StepRel s₀ s₁, …, StepRel s_{B-1} s_B,
s_B = currentState` verified in one block. -/
def ValidBatch {S : Type} (B : Nat) (StepRel : S → S → Prop) (prevState currentState : S) : Prop :=
  ∃ states : Fin (B + 1) → S,
    states ⟨0, Nat.zero_lt_succ B⟩ = prevState ∧
    states ⟨B, Nat.lt_succ_self B⟩ = currentState ∧
    ∀ lane : Fin B,
      StepRel (states ⟨lane.val, Nat.lt_succ_of_lt lane.isLt⟩)
              (states ⟨lane.val + 1, Nat.succ_lt_succ lane.isLt⟩)

/-- Exact equivalence between a `B`-lane SIMD `ValidBatch` state array and an exact `B`-step
`StepsN` chain (constructive in `Prop`, zero `Classical.choice`). -/
theorem validBatch_iff_stepsN {S : Type} (B : Nat) (StepRel : S → S → Prop)
    (prevState currentState : S) :
    ValidBatch B StepRel prevState currentState ↔
      StepsN StepRel B prevState currentState := by
  induction B generalizing prevState with
  | zero =>
    constructor
    · rintro ⟨states, h0, hB, _⟩
      have heq : prevState = currentState := h0.symm.trans hB
      subst heq
      exact .zero prevState
    · intro h
      cases h with
      | zero =>
        exact ⟨fun _ => currentState, rfl, rfl, fun lane => absurd lane.isLt (Nat.not_lt_zero _)⟩
  | succ B ih =>
    constructor
    · rintro ⟨states, h0, hB, hlanes⟩
      have hfirst : StepRel prevState (states ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ B)⟩) := by
        have h := hlanes ⟨0, Nat.zero_lt_succ B⟩
        simpa only [h0] using h
      have htailBatch : ValidBatch B StepRel
          (states ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ B)⟩) currentState := by
        refine ⟨fun i => states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, rfl, hB, ?_⟩
        intro lane
        exact hlanes ⟨lane.val + 1, Nat.succ_lt_succ lane.isLt⟩
      exact .succ hfirst ((ih _).mp htailBatch)
    · intro h
      cases h with
      | succ hfirst hrest =>
        obtain ⟨tailStates, ht0, htB, htLanes⟩ := (ih _).mpr hrest
        let fullStates : Fin (B + 1 + 1) → S := fun i =>
          if hpos : i.val = 0 then prevState
          else tailStates ⟨i.val - 1, by omega⟩
        refine ⟨fullStates, rfl, ?_, ?_⟩
        · show (if B + 1 = 0 then prevState else tailStates ⟨B, Nat.lt_succ_self B⟩) = currentState
          simp [htB]
        · intro lane
          by_cases hl0 : lane.val = 0
          · have hL : fullStates ⟨lane.val, Nat.lt_succ_of_lt lane.isLt⟩ = prevState := by
              simp [fullStates, hl0]
            have hR : fullStates ⟨lane.val + 1, Nat.succ_lt_succ lane.isLt⟩ =
                tailStates ⟨0, Nat.zero_lt_succ B⟩ := by
              simp [fullStates, hl0]
            rw [hL, hR, ht0]
            exact hfirst
          · have hL : fullStates ⟨lane.val, Nat.lt_succ_of_lt lane.isLt⟩ =
                tailStates ⟨lane.val - 1, by omega⟩ := by
              simp [fullStates, hl0]
            have hR : fullStates ⟨lane.val + 1, Nat.succ_lt_succ lane.isLt⟩ =
                tailStates ⟨(lane.val - 1) + 1, by omega⟩ := by
              have hne1 : lane.val + 1 ≠ 0 := by omega
              have hsub : lane.val + 1 - 1 = (lane.val - 1) + 1 := by omega
              simp only [fullStates, hne1, ↓reduceDIte]
              congr 1
              apply Fin.ext
              exact hsub
            rw [hL, hR]
            exact htLanes ⟨lane.val - 1, by omega⟩

/-- Concatenation of a `B₁`-lane batch and a `B₂`-lane batch yields a `(B₁ + B₂)`-lane batch. -/
theorem ValidBatch.trans {S : Type} {B₁ B₂ : Nat} {StepRel : S → S → Prop} {s₁ s₂ s₃ : S}
    (h₁ : ValidBatch B₁ StepRel s₁ s₂) (h₂ : ValidBatch B₂ StepRel s₂ s₃) :
    ValidBatch (B₁ + B₂) StepRel s₁ s₃ :=
  (validBatch_iff_stepsN _ _ _ _).mpr
    (StepsN.trans ((validBatch_iff_stepsN _ _ _ _).mp h₁) ((validBatch_iff_stepsN _ _ _ _).mp h₂))

/-- Inductive Flat Block-Wide Linear `SpineStep` IVC relation:
- `base` (`height = 0`): checks `prevState = self.genesisState`, `self.totalTxs = B`, and a
  `B`-lane SIMD `ValidBatch` from `prevState` to `self.currentState` under `honestStepVk`.
- `step` (`height = h + 1`): verifies **1** parent `p : StepStmt VK S` with
  `p.stepVk = self.stepVk ∧ p.genesisState = self.genesisState ∧ p.height = h ∧
   self.totalTxs = p.totalTxs + B` plus a `B`-lane SIMD `ValidBatch` from `p.currentState` to
  `self.currentState`.
- `rogueVk`: any adversarial key `vk ≠ honestStepVk` may accept an arbitrary `rogueStepSem`;
  pinning `p.stepVk = self.stepVk` inductively isolates honest chains from all rogue keys. -/
inductive ValidSpineStep {VK S : Type}
    (B : Nat)
    (StepRel : S → S → Prop)
    (honestStepVk : VK)
    (rogueStepSem : VK → StepStmt VK S → Prop) : StepStmt VK S → Prop where
  | base (self : StepStmt VK S) (prevState : S) :
      self.stepVk = honestStepVk →
      self.height = 0 →
      prevState = self.genesisState →
      self.totalTxs = B →
      ValidBatch B StepRel prevState self.currentState →
      ValidSpineStep B StepRel honestStepVk rogueStepSem self
  | step (self p : StepStmt VK S) (h : Nat) :
      self.stepVk = honestStepVk →
      self.height = h + 1 →
      p.stepVk = self.stepVk →
      p.genesisState = self.genesisState →
      p.height = h →
      self.totalTxs = p.totalTxs + B →
      ValidSpineStep B StepRel honestStepVk rogueStepSem p →
      ValidBatch B StepRel p.currentState self.currentState →
      ValidSpineStep B StepRel honestStepVk rogueStepSem self
  | rogueVk (stmt : StepStmt VK S) :
      stmt.stepVk ≠ honestStepVk →
      rogueStepSem stmt.stepVk stmt →
      ValidSpineStep B StepRel honestStepVk rogueStepSem stmt

/-- **Flat Block-Wide Linear `SpineStep` IVC Soundness (`flatSpineStep_implies_chained_steps`).**
For any batch width `B ≥ 1` and any valid `StepStmt` pinned to `stmt.stepVk = honestStepVk` at
`stmt.height = h` (even in the presence of arbitrary adversarial `rogueStepSem` on keys
`vk ≠ honestStepVk`):
1. `stmt.totalTxs = (h + 1) * B` (`≥ 1`),
2. `StepsN StepRel ((h + 1) * B) stmt.genesisState stmt.currentState`,
3. `ValidBatch ((h + 1) * B) StepRel stmt.genesisState stmt.currentState` (an unbroken
   `(h + 1) * B`-step `StepRel` execution trace from `genesisState` to `currentState`), and
4. `Rtc StepRel stmt.genesisState stmt.currentState`. -/
theorem flatSpineStep_implies_chained_steps {VK S : Type}
    (B : Nat) (hB : 1 ≤ B)
    (StepRel : S → S → Prop)
    (honestStepVk : VK)
    (rogueStepSem : VK → StepStmt VK S → Prop)
    (stmt : StepStmt VK S) (h : Nat)
    (hValid : ValidSpineStep B StepRel honestStepVk rogueStepSem stmt)
    (hVk : stmt.stepVk = honestStepVk)
    (hHeight : stmt.height = h) :
    stmt.totalTxs = (h + 1) * B ∧
    1 ≤ stmt.totalTxs ∧
    StepsN StepRel ((h + 1) * B) stmt.genesisState stmt.currentState ∧
    ValidBatch ((h + 1) * B) StepRel stmt.genesisState stmt.currentState ∧
    Rtc StepRel stmt.genesisState stmt.currentState := by
  induction hValid generalizing h with
  | rogueVk s hne _ =>
    exact absurd hVk hne
  | base self prevState _ hH0 hPrev hTot hBatch =>
    have hh0 : h = 0 := hHeight.symm.trans hH0
    subst hh0 hPrev
    have hmul : (0 + 1) * B = B := Nat.one_mul B
    have hStepsB : StepsN StepRel B self.genesisState self.currentState :=
      (validBatch_iff_stepsN B StepRel self.genesisState self.currentState).mp hBatch
    rw [hmul, hTot]
    exact ⟨rfl, hB, hStepsB, hBatch, hStepsB.toRtc⟩
  | step self p hPred hSelfVk hSelfH hpVk hpGen hpH hSelfTot _ hBatch ih =>
    have hhEq : h = hPred + 1 := hHeight.symm.trans hSelfH
    subst hhEq
    obtain ⟨hpTot, _, hpSteps, _, _⟩ := ih hPred (hpVk.trans hSelfVk) hpH
    have hStepCur : StepsN StepRel B p.currentState self.currentState :=
      (validBatch_iff_stepsN B StepRel p.currentState self.currentState).mp hBatch
    rw [hpGen] at hpSteps
    have hCombined : StepsN StepRel ((hPred + 1) * B + B) self.genesisState self.currentState :=
      StepsN.trans hpSteps hStepCur
    have hArith : (hPred + 1) * B + B = (hPred + 1 + 1) * B := (Nat.succ_mul (hPred + 1) B).symm
    rw [hArith] at hCombined
    have hTotEq : self.totalTxs = (hPred + 1 + 1) * B := by
      rw [hSelfTot, hpTot, hArith]
    have hBatchAll : ValidBatch ((hPred + 1 + 1) * B) StepRel self.genesisState self.currentState :=
      (validBatch_iff_stepsN _ _ _ _).mpr hCombined
    have hPos : 1 ≤ self.totalTxs := by
      rw [hTotEq, ← hArith]
      omega
    exact ⟨hTotEq, hPos, hCombined, hBatchAll, hCombined.toRtc⟩

/-! ### Negative Tooth & Algebraic IOP Cost Separation -/

/-- Broken variant of `ValidSpineStep` that **omits** the predecessor VK pin `p.stepVk = self.stepVk`
on recursive steps `h + 1`. -/
inductive UnpinnedSpineStep {VK S : Type}
    (B : Nat)
    (StepRel : S → S → Prop)
    (honestStepVk : VK)
    (rogueStepSem : VK → StepStmt VK S → Prop) : StepStmt VK S → Prop where
  | base (self : StepStmt VK S) (prevState : S) :
      self.stepVk = honestStepVk →
      self.height = 0 →
      prevState = self.genesisState →
      self.totalTxs = B →
      ValidBatch B StepRel prevState self.currentState →
      UnpinnedSpineStep B StepRel honestStepVk rogueStepSem self
  | step (self p : StepStmt VK S) (h : Nat) :
      self.stepVk = honestStepVk →
      self.height = h + 1 →
      p.genesisState = self.genesisState →
      p.height = h →
      self.totalTxs = p.totalTxs + B →
      UnpinnedSpineStep B StepRel honestStepVk rogueStepSem p →
      ValidBatch B StepRel p.currentState self.currentState →
      UnpinnedSpineStep B StepRel honestStepVk rogueStepSem self
  | rogueVk (stmt : StepStmt VK S) :
      stmt.stepVk ≠ honestStepVk →
      rogueStepSem stmt.stepVk stmt →
      UnpinnedSpineStep B StepRel honestStepVk rogueStepSem stmt

private theorem rtc_step_succ_le :
    ∀ {a b : Nat}, Rtc (fun x y : Nat => y = x + 1) a b → a ≤ b
  | _, _, .refl s => Nat.le_refl s
  | _, _, .step hstep hrest => by
    have hle := rtc_step_succ_le hrest
    omega

/-- **Negative Tooth (`missing_stepVk_pin_allows_rogue_history`).**
Omitting `p.stepVk = self.stepVk` in block `h + 1` allows a malicious prover to splice an arbitrary
rogue predecessor `p` (valid under `rogueVk ≠ honestStepVk`, forging `genesisState = 1000 → 0`)
into an honest `B = 64`-lane block transition (`0 → 64`) at `height = 1` whose root `stepVk` is
`honestStepVk`, forging `1000 → 64` (`totalTxs = 128`) in violation of both `StepsN` and `Rtc`! -/
theorem missing_stepVk_pin_allows_rogue_history :
    let B : Nat := 64
    let StepRel : Nat → Nat → Prop := fun x y => y = x + 1
    let honestStepVk : Bool := true
    let rogueVk : Bool := false
    let rogueStepSem : Bool → StepStmt Bool Nat → Prop := fun _ _ => True
    let roguePred : StepStmt Bool Nat :=
      { stepVk := rogueVk, genesisState := 1000, currentState := 0, height := 0, totalTxs := B }
    let forgedBlock : StepStmt Bool Nat :=
      { stepVk := honestStepVk, genesisState := 1000, currentState := 64, height := 1, totalTxs := 128 }
    roguePred.stepVk ≠ forgedBlock.stepVk ∧
    forgedBlock.stepVk = honestStepVk ∧
    ValidSpineStep B StepRel honestStepVk rogueStepSem roguePred ∧
    UnpinnedSpineStep B StepRel honestStepVk rogueStepSem forgedBlock ∧
    ¬ StepsN StepRel forgedBlock.totalTxs forgedBlock.genesisState forgedBlock.currentState ∧
    ¬ Rtc StepRel forgedBlock.genesisState forgedBlock.currentState := by
  intro B StepRel honestStepVk rogueVk rogueStepSem roguePred forgedBlock
  have hRogueValid : ValidSpineStep B StepRel honestStepVk rogueStepSem roguePred :=
    ValidSpineStep.rogueVk roguePred (by decide) trivial
  have hRogueUnpinned : UnpinnedSpineStep B StepRel honestStepVk rogueStepSem roguePred :=
    UnpinnedSpineStep.rogueVk roguePred (by decide) trivial
  have hHonestBatch64 : ValidBatch B StepRel 0 64 :=
    ⟨fun i => i.val, rfl, rfl, fun _ => rfl⟩
  have hForgedUnpinned : UnpinnedSpineStep B StepRel honestStepVk rogueStepSem forgedBlock :=
    UnpinnedSpineStep.step forgedBlock roguePred 0
      rfl rfl rfl rfl rfl hRogueUnpinned hHonestBatch64
  have hNotRtc : ¬ Rtc StepRel forgedBlock.genesisState forgedBlock.currentState := by
    intro hrtc
    have hle := rtc_step_succ_le hrtc
    simp only [forgedBlock] at hle
    omega
  have hNotSteps : ¬ StepsN StepRel forgedBlock.totalTxs forgedBlock.genesisState forgedBlock.currentState :=
    fun hst => hNotRtc hst.toRtc
  exact ⟨by decide, rfl, hRogueValid, hForgedUnpinned, hNotSteps, hNotRtc⟩

/-- Shape of a binary 2-to-1 `ScanState` merge tree reducing a block of leaf transitions. -/
inductive BinaryScanShape where
  | leaf
  | merge2to1 (left right : BinaryScanShape)
  deriving DecidableEq, Repr

/-- Number of base leaf transitions reduced by a `BinaryScanShape`. -/
def BinaryScanShape.leafCount : BinaryScanShape → Nat
  | .leaf => 1
  | .merge2to1 l r => l.leafCount + r.leafCount

/-- Number of recursive 2-to-1 merge proofs generated by a `BinaryScanShape`. -/
def BinaryScanShape.mergeProofCount : BinaryScanShape → Nat
  | .leaf => 0
  | .merge2to1 l r => 1 + l.mergeProofCount + r.mergeProofCount

/-- Total recursive child `BinPcs` Merkle openings verified across all internal 2-to-1 merge nodes
(`2` child `BinPcs` openings per 2-to-1 merge node). -/
def BinaryScanShape.childPcsOpenings : BinaryScanShape → Nat
  | .leaf => 0
  | .merge2to1 l r => 2 + l.childPcsOpenings + r.childPcsOpenings

/-- Balanced depth-`b` binary 2-to-1 `ScanState` tree of `B = 2^b` leaves. -/
def balancedScanShape : Nat → BinaryScanShape
  | 0 => .leaf
  | b + 1 => .merge2to1 (balancedScanShape b) (balancedScanShape b)

/-- Number of recursive parent `BinPcs` openings verified inside one flat `SpineStep` block proof
at height `h + 1` (`(π_h, B_{h+1}) → π_{h+1}` verifies exactly `1` parent proof `π_h`). -/
def flatSpineStepParentOpenings : Nat := 1

theorem binaryScanShape_leafCount_pos : ∀ t : BinaryScanShape, 1 ≤ t.leafCount
  | .leaf => Nat.le_refl 1
  | .merge2to1 l r => by
    have hl := binaryScanShape_leafCount_pos l
    have hr := binaryScanShape_leafCount_pos r
    simp only [BinaryScanShape.leafCount]
    omega

theorem binaryScanShape_counts :
    ∀ t : BinaryScanShape,
      t.mergeProofCount = t.leafCount - 1 ∧
      t.childPcsOpenings = 2 * (t.leafCount - 1)
  | .leaf => ⟨rfl, rfl⟩
  | .merge2to1 l r => by
    have hlPos := binaryScanShape_leafCount_pos l
    have hrPos := binaryScanShape_leafCount_pos r
    obtain ⟨hlM, hlO⟩ := binaryScanShape_counts l
    obtain ⟨hrM, hrO⟩ := binaryScanShape_counts r
    simp only [BinaryScanShape.mergeProofCount, BinaryScanShape.childPcsOpenings,
      BinaryScanShape.leafCount, hlM, hrM, hlO, hrO]
    omega

theorem balancedScanShape_leafCount :
    ∀ b : Nat, (balancedScanShape b).leafCount = 2 ^ b
  | 0 => rfl
  | b + 1 => by
    simp only [balancedScanShape, BinaryScanShape.leafCount,
      balancedScanShape_leafCount b, Nat.pow_succ]
    omega

/-- **Algebraic IOP Cost Separation (`flat_step_vs_binary_scan_merkle_openings`).**
For EVERY binary 2-to-1 `ScanState` merge tree `t` of `B ≥ 2` leaf transitions (and in particular
every balanced tree of `B = 2^b` transitions for `b ≥ 1`):
- `t` requires `B - 1` recursive merge proofs and verifies `2 * (B - 1)` child `BinPcs` openings,
- whereas one flat block-wide `SpineStep` verifies `flatSpineStepParentOpenings = 1` parent `BinPcs`
  opening (`1 < 2 * (B - 1)` for all `B ≥ 2`, e.g. `1` vs `126` openings at `B = 64`). -/
theorem flat_step_vs_binary_scan_merkle_openings
    (B : Nat) (hB : 2 ≤ B) (t : BinaryScanShape) (ht : t.leafCount = B) :
    t.mergeProofCount = B - 1 ∧
    t.childPcsOpenings = 2 * (B - 1) ∧
    flatSpineStepParentOpenings = 1 ∧
    flatSpineStepParentOpenings < t.childPcsOpenings ∧
    (balancedScanShape 6).leafCount = 64 ∧
    (balancedScanShape 6).mergeProofCount = 63 ∧
    (balancedScanShape 6).childPcsOpenings = 126 := by
  obtain ⟨hM, hO⟩ := binaryScanShape_counts t
  rw [ht] at hM hO
  have hb6 : (balancedScanShape 6).leafCount = 64 := balancedScanShape_leafCount 6
  obtain ⟨hb6M, hb6O⟩ := binaryScanShape_counts (balancedScanShape 6)
  rw [hb6] at hb6M hb6O
  refine ⟨hM, hO, rfl, ?_, hb6, hb6M, hb6O⟩
  rw [hO, flatSpineStepParentOpenings]
  omega

/-! ## 4. Axiom Hygiene Verification -/

/-- info: 'PanZk.Zkvm.BinExtRecursion.binExtSlot_eq_iff_bits_and_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binExtSlot_eq_iff_bits_and_tail

/--
info: 'PanZk.Zkvm.BinExtRecursion.tail_unconstrained_without_pad_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tail_unconstrained_without_pad_check

/-- info: 'PanZk.Zkvm.BinExtRecursion.binExtMul_and_tail_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binExtMul_and_tail_unique

/-- info: 'PanZk.Zkvm.BinExtRecursion.frob_sumFinR_char2' does not depend on any axioms -/
#guard_msgs in
#print axioms frob_sumFinR_char2

/-- info: 'PanZk.Zkvm.BinExtRecursion.tildeBetaFrob_eq_rank1_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tildeBetaFrob_eq_rank1_product

/-- info: 'PanZk.Zkvm.BinExtRecursion.gf2_64_frob64_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gf2_64_frob64_id

/--
info: 'PanZk.Zkvm.BinExtRecursion.tildeBetaFrob_eq_rank1_product_mod64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tildeBetaFrob_eq_rank1_product_mod64

/-- info: 'PanZk.Zkvm.BinExtRecursion.innerCubeSum_eq_folded_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms innerCubeSum_eq_folded_target

/--
info: 'PanZk.Zkvm.BinExtRecursion.mle_stepWeightTab_eq_evalStepWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mle_stepWeightTab_eq_evalStepWeight

/--
info: 'PanZk.Zkvm.BinExtRecursion.binExtMul_end_to_end_sound_binExt320' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms binExtMul_end_to_end_sound_binExt320

/-- info: 'PanZk.Zkvm.BinExtRecursion.flatSpineStep_implies_chained_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatSpineStep_implies_chained_steps

/-- info: 'PanZk.Zkvm.BinExtRecursion.missing_stepVk_pin_allows_rogue_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms missing_stepVk_pin_allows_rogue_history

/--
info: 'PanZk.Zkvm.BinExtRecursion.flat_step_vs_binary_scan_merkle_openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_step_vs_binary_scan_merkle_openings

end PanZk.Zkvm.BinExtRecursion
