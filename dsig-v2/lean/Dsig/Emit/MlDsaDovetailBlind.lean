-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.MlDsa65DovetailArith
import Dsig.Emit.MlDsa.Shake
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Piop.TwistNodes
import Dsig.Piop.Ext5Inv

/-! # The challenge of an ML-DSA-65 signature kept in committed cells

The linked presentation of an ML-DSA-65 signature (`dsig-realcrypto`, `mldsa65_dovetail`) can keep
`c_tilde` off the wire: its 384 bits are cells, one more permutation squeezes the first rate block
of `H(c_tilde)` into cells, and the challenge polynomial `c = SampleInBall(c_tilde)`
(Algorithm 29) is two more cells per coefficient, `nz` (nonzero) and `neg` (negative). This module
states what the cells are constrained by and proves that the constraints leave one value for them.

**The cells** (`Cells`). The stream is `s`: bytes `0..7` are the sign bits, byte `8 + m` is index
candidate `m` (`cand`), and the first block has 128 candidates.

* Rejection (per candidate `m`): `acc` (accepted), `fin` (the candidate that fills coefficient
  255), `rej` (rejected while the loop runs) and an 8-bit word `gap`.
* Where step `k` reads (per step `k < 49`): the candidate index as one-hot `posHi` (16) and
  `posLo` (8), and the index `j_k` itself as one-hot nibbles `jHi`, `jLo`.
* What step `k` moves. Step `k` writes its sign at `j_k` and moves what was at `j_k` to coefficient
  `207 + k`. `rdStep k' k` says that what step `k` moves is the sign step `k'` wrote; `rdSlot l k`
  that it is what step `l` moved to `207 + l`. `moved`, `movedNeg`: whether step `k` moved a
  nonzero coefficient, and its sign. `stepRead`, `slotRead`: whether a later step moved the value
  on, and `stepNeg`, `slotNeg` the sign of one that stayed.

**The exact constraints** (`Cells.ExactCellConstraints`) are the intended integer equations: every cell is a bit (or
an 8-bit word of bits), linear identities over the integers, and products of at most three linear
forms that vanish (the gates, written here as the integer products). `nz_def` and `neg_def` are
identities of 256-vectors; the opening checks them at a random point of their multilinear
extensions, where `jHi k (x / 16) * jLo k (x % 16)` is a product of two linear forms.

**Why a value that is read at most once is enough.** No constraint says that step `k` reads the
latest write to `j_k`. A write is live until a step reads it. A step adds a live write at `j_k` and
takes at most one live write away, also at `j_k`, so the number of live writes at a coefficient
never falls; `nz` is that number at the end and is a bit. So at no time are two writes live at one
coefficient, and a step that skipped the live write at `j_k`, or read a stale one, would leave two.

* `blindChallengeCell_sound`: `ExactCellConstraints` forces `(nz, neg)` to be `SampleInBall` of the stream.
* `blindChallenge_weight`: 49 of the `nz` are set.
* `trace_sound` recovers every accepted candidate by stream position and rank.
* `blind_record_sound` starts after binding the two linear openings, with the gate
  sum-check transcript. It separates the sampled checks from the exact equations and names
  the possible challenge collisions. The PCS, hash binding and Fiat-Shamir analysis are external.
* `blindLinearModule_iff`: the challenge's term of the module equation as a linear form in the
  cells, with the quotient a committed word.
-/
namespace Dsig.Emit.MlDsa.Dovetail.Blind

open Dsig.Emit.MlDsa Dsig.Emit.MlDsa.Dovetail

set_option autoImplicit false

/-! ## The stream and the cells -/

/-- Index candidates in the first rate block: `136 - 8`. -/
def cands : Nat := 128

/-- Index candidate `m`: byte `8 + m` of the stream. -/
def cand (s : List UInt8) (m : Nat) : Nat := (s.getD (8 + m) 0).toNat

/-- Sign bit `k` of the stream as a cell. -/
def sgn (s : List UInt8) (k : Nat) : Nat := if byteBit s k then 1 else 0

structure Cells where
  acc : Nat → Nat
  fin : Nat → Nat
  rej : Nat → Nat
  gap : Nat → Nat
  posHi : Nat → Nat → Nat
  posLo : Nat → Nat → Nat
  jHi : Nat → Nat → Nat
  jLo : Nat → Nat → Nat
  rdStep : Nat → Nat → Nat
  rdSlot : Nat → Nat → Nat
  moved : Nat → Nat
  movedNeg : Nat → Nat
  stepRead : Nat → Nat
  slotRead : Nat → Nat
  stepNeg : Nat → Nat
  slotNeg : Nat → Nat
  nz : Nat → Nat
  neg : Nat → Nat

namespace Cells

variable (w : Cells)

/-- Candidates accepted before candidate `m`. -/
def count (m : Nat) : Int := sumZ m fun i => (w.acc i : Int)

/-- `1` up to the candidate that fills coefficient 255, `0` after it. -/
def live (m : Nat) : Int := (sumZ cands fun i => (w.fin i : Int)) - sumZ m fun i => (w.fin i : Int)

/-- The index step `k` writes its sign at. -/
def j (k : Nat) : Int :=
  (sumZ 16 fun a => 16 * (a : Int) * w.jHi k a) + sumZ 16 fun b => (b : Int) * w.jLo k b

/-- Range guarantees from the bit commitment and the eight-bit gap encoding. -/
structure BitRanges : Prop where
  acc_bit : ∀ m, m < cands → w.acc m ≤ 1
  fin_bit : ∀ m, m < cands → w.fin m ≤ 1
  rej_bit : ∀ m, m < cands → w.rej m ≤ 1
  gap_lt : ∀ m, m < cands → w.gap m < 256
  posHi_bit : ∀ k u, k < tau → u < 16 → w.posHi k u ≤ 1
  posLo_bit : ∀ k v, k < tau → v < 8 → w.posLo k v ≤ 1
  jHi_bit : ∀ k a, k < tau → a < 16 → w.jHi k a ≤ 1
  jLo_bit : ∀ k b, k < tau → b < 16 → w.jLo k b ≤ 1
  rdStep_bit : ∀ k' k, k' < k → k < tau → w.rdStep k' k ≤ 1
  rdSlot_bit : ∀ l k, l < k → k < tau → w.rdSlot l k ≤ 1
  moved_bit : ∀ k, k < tau → w.moved k ≤ 1
  movedNeg_bit : ∀ k, k < tau → w.movedNeg k ≤ 1
  stepRead_bit : ∀ k, k < tau → w.stepRead k ≤ 1
  slotRead_bit : ∀ k, k < tau → w.slotRead k ≤ 1
  stepNeg_bit : ∀ k, k < tau → w.stepNeg k ≤ 1
  slotNeg_bit : ∀ k, k < tau → w.slotNeg k ≤ 1
  nz_bit : ∀ x, x < 256 → w.nz x ≤ 1
  neg_bit : ∀ x, x < 256 → w.neg x ≤ 1

/-- Exact integer equations extracted from the sampled checks below. -/
structure ExactCellConstraints (s : List UInt8) : Prop extends w.BitRanges where
  fin_one : (sumZ cands fun i => (w.fin i : Int)) = 1
  acc_total : (sumZ cands fun i => (w.acc i : Int)) = tau
  fin_gate : ∀ m, m < cands → (w.fin m : Int) * (1 - w.acc m) = 0
  rej_def : ∀ m, m < cands → (w.rej m : Int) + w.acc m = w.live m
  gap_def : ∀ m, m < cands →
    (cand s m : Int) - (w.count m + w.live m - 1) - 208 + 256 * (1 - (w.rej m : Int)) = w.gap m
  -- where a step reads
  posHi_one : ∀ k, k < tau → (sumZ 16 fun u => (w.posHi k u : Int)) = 1
  posLo_one : ∀ k, k < tau → (sumZ 8 fun v => (w.posLo k v : Int)) = 1
  jHi_one : ∀ k, k < tau → (sumZ 16 fun a => (w.jHi k a : Int)) = 1
  jLo_one : ∀ k, k < tau → (sumZ 16 fun b => (w.jLo k b : Int)) = 1
  pos_gate : ∀ k u v, k < tau → u < 16 → v < 8 →
    (w.posHi k u : Int) * w.posLo k v *
      ((w.j k - cand s (8 * u + v)) + 256 * (1 - (w.acc (8 * u + v) : Int)) +
        512 * (w.count (8 * u + v) - k)) = 0
  -- what a step moves
  rdStep_gate : ∀ k' k, k' < k → k < tau →
    (w.rdStep k' k : Int) * ((w.j k - w.j k') + 256 * ((w.movedNeg k : Int) - sgn s k')) = 0
  rdSlot_gate : ∀ l k, l < k → k < tau →
    (w.rdSlot l k : Int) *
      ((w.j k - 207 - l) + 512 * ((w.movedNeg k : Int) - w.movedNeg l) + 2048 * (1 - (w.moved l : Int))) = 0
  moved_def : ∀ k, k < tau →
    (w.moved k : Int) = (sumZ k fun k' => (w.rdStep k' k : Int)) + sumZ k fun l => (w.rdSlot l k : Int)
  movedNeg_gate : ∀ k, k < tau → (w.movedNeg k : Int) * (1 - w.moved k) = 0
  stepRead_def : ∀ k', k' < tau →
    (w.stepRead k' : Int) = sumZ tau fun k => if k' < k then (w.rdStep k' k : Int) else 0
  slotRead_def : ∀ l, l < tau →
    (w.slotRead l : Int) = sumZ tau fun k => if l < k then (w.rdSlot l k : Int) else 0
  stepNeg_gate : ∀ k, k < tau → (1 - (w.stepRead k : Int)) * sgn s k = w.stepNeg k
  slotNeg_gate : ∀ l, l < tau → (1 - (w.slotRead l : Int)) * w.movedNeg l = w.slotNeg l
  -- the coefficients
  nz_def : ∀ x, x < 256 → (w.nz x : Int) =
    (sumZ tau fun k => (1 - (w.stepRead k : Int)) * (w.jHi k (x / 16) * w.jLo k (x % 16))) +
      (if 207 ≤ x then (w.moved (x - 207) : Int) - w.slotRead (x - 207) else 0)
  neg_def : ∀ x, x < 256 → (w.neg x : Int) =
    (sumZ tau fun k => (w.stepNeg k : Int) * (w.jHi k (x / 16) * w.jLo k (x % 16))) +
      (if 207 ≤ x then (w.slotNeg (x - 207) : Int) else 0)

end Cells

/-! ## Algorithm 29 on a stream -/

/-- Algorithm 29 on a squeezed stream. -/
def sibOf (s : List UInt8) : Option Poly :=
  let st := (s.drop 8).foldl (fun st b => sibStep (byteBit s) st b.toNat) ⟨256 - tau, tab fun _ => 0⟩
  if st.i = 256 then some st.c else none

theorem sampleInBall_eq_sibOf (blocks : Nat) (ct : List UInt8) :
    sampleInBall blocks ct = sibOf (shake256 ct (136 * blocks)) := rfl

/-- The coefficient a pair of cells stands for: `0`, `1` or `q - 1`. -/
def coef (nz neg : Nat) : Nat := if nz = 0 then 0 else if neg = 0 then 1 else q - 1

/-- The challenge polynomial the cells hold. -/
def Cells.challenge (w : Cells) : Poly := tab fun x => coef (w.nz x) (w.neg x)

/-- Step `k` of Algorithm 29 with index `j`: `c[207 + k] ← c[j]`, `c[j] ← ±1`. -/
def fyStep (s : List UInt8) (c : Poly) (k j : Nat) : Poly :=
  tab fun x => if x = j then (if byteBit s k then q - 1 else 1)
    else if x = 207 + k then c.getD j 0 else c.getD x 0

/-- The polynomial after the first `k` steps with the indices `jv`. -/
def fySeq (s : List UInt8) (jv : Nat → Nat) : Nat → Poly
  | 0 => tab fun _ => 0
  | k + 1 => fyStep s (fySeq s jv k) k (jv k)

/-! ## Finite-sum and one-hot helpers -/

private theorem sumZ_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumZ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    omega

private theorem sumZ_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumZ n f ≤ sumZ n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumZ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    omega

private theorem sumZ_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumZ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumZ, ih fun i hi => h i (by omega), h n (by omega), Int.add_zero]

private theorem sumZ_const (n : Nat) (c : Int) : sumZ n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    simp only [sumZ, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

private theorem sumZ_single {n j : Nat} {f : Nat → Int} (hj : j < n)
    (h0 : ∀ i, i < n → i ≠ j → f i = 0) : sumZ n f = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumZ]
    by_cases hjn : j = n
    · subst hjn
      rw [sumZ_zero (fun i hi => h0 i (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun i hi hne => h0 i (by omega) hne), h0 n (by omega) (by omega),
        Int.add_zero]

private theorem sumZ_eq_zero_of_nonneg {n : Nat} {f : Nat → Int} (hnn : ∀ i, i < n → 0 ≤ f i)
    (hz : sumZ n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [sumZ] at hz
    have h1 := sumZ_nonneg (n := n) (f := f) fun i hi => hnn i (by omega)
    have h2 := hnn n (by omega)
    have hsn : sumZ n f = 0 := by omega
    have hfn : f n = 0 := by omega
    intro i hi
    by_cases hin : i = n
    · subst hin; exact hfn
    · exact ih (fun k hk => hnn k (by omega)) hsn i (by omega)

private theorem sumZ_le_of_nonneg {n j : Nat} {f : Nat → Int} (hnn : ∀ i, i < n → 0 ≤ f i)
    (hj : j < n) : f j ≤ sumZ n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumZ]
    have h1 := sumZ_nonneg (n := n) (f := f) fun i hi => hnn i (by omega)
    have h2 := hnn n (by omega)
    by_cases hjn : j = n
    · subst hjn; omega
    · have := ih (fun i hi => hnn i (by omega)) (by omega)
      omega

private theorem sumZ_mono {n m : Nat} {f : Nat → Int} (hmn : m ≤ n)
    (hnn : ∀ i, i < n → 0 ≤ f i) : sumZ m f ≤ sumZ n f := by
  rw [sumZ_split n m hmn f]
  have := sumZ_nonneg (n := n - m) (f := fun i => f (m + i)) fun i hi => hnn (m + i) (by omega)
  omega

private theorem sumZ_ite_lt (n k : Nat) (hk : k ≤ n) (f : Nat → Int) :
    (sumZ n fun i => if i < k then f i else 0) = sumZ k f := by
  rw [sumZ_split n k hk]
  rw [sumZ_zero (n := n - k) (fun i _ => by rw [ite_eq_right (by omega)]), Int.add_zero]
  exact sumZ_ext fun i hi => by rw [ite_eq_left hi]

private theorem sumZ_exists_pos {n : Nat} {f : Nat → Int} (hnn : ∀ i, i < n → 0 ≤ f i)
    (hpos : 0 < sumZ n f) : ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => simp [sumZ] at hpos
  | succ n ih =>
    simp only [sumZ] at hpos
    have hfn := hnn n (by omega)
    by_cases h0 : 0 < f n
    · exact ⟨n, by omega, h0⟩
    · obtain ⟨i, hi, hfi⟩ := ih (fun k hk => hnn k (by omega)) (by omega)
      exact ⟨i, by omega, hfi⟩

private theorem onehot_unique {n : Nat} {b : Nat → Nat} (hbit : ∀ i, i < n → b i ≤ 1)
    (hone : (sumZ n fun i => (b i : Int)) = 1) :
    ∃ u, u < n ∧ b u = 1 ∧ ∀ i, i < n → i ≠ u → b i = 0 := by
  induction n with
  | zero => simp [sumZ] at hone
  | succ n ih =>
    simp only [sumZ] at hone
    have hsn := sumZ_nonneg (n := n) (f := fun i => (b i : Int)) (fun i _ => Int.natCast_nonneg _)
    have hbn := hbit n (by omega)
    by_cases hn1 : b n = 1
    · have h0 : (sumZ n fun i => (b i : Int)) = 0 := by omega
      have hall := sumZ_eq_zero_of_nonneg (fun i _ => Int.natCast_nonneg _) h0
      refine ⟨n, by omega, hn1, fun i hi hne => ?_⟩
      have := hall i (by omega)
      omega
    · have hn0 : b n = 0 := by omega
      obtain ⟨u, hu, hbu, hrest⟩ := ih (fun i hi => hbit i (by omega)) (by omega)
      refine ⟨u, by omega, hbu, fun i hi hne => ?_⟩
      by_cases hin : i = n
      · subst hin; exact hn0
      · exact hrest i (by omega) hne

private def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

private theorem sumN_cast (n : Nat) (f : Nat → Nat) :
    (sumN n f : Int) = sumZ n fun i => (f i : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, sumZ, Int.natCast_add, ih]

private theorem sumN_mono {f : Nat → Nat} {a b : Nat} (h : a ≤ b) : sumN a f ≤ sumN b f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [sumN]; omega

private theorem cand_lt (s : List UInt8) (m : Nat) : cand s m < 256 := by
  unfold cand
  exact (s.getD (8 + m) 0).toNat_lt

private theorem sgn_le_one (s : List UInt8) (k : Nat) : sgn s k ≤ 1 := by
  unfold sgn; split <;> omega

private theorem j_spec {s : List UInt8} {w : Cells} (h : w.ExactCellConstraints s) {k : Nat} (hk : k < tau) :
    ∃ a b, a < 16 ∧ b < 16 ∧
      w.jHi k a = 1 ∧ (∀ a', a' < 16 → a' ≠ a → w.jHi k a' = 0) ∧
      w.jLo k b = 1 ∧ (∀ b', b' < 16 → b' ≠ b → w.jLo k b' = 0) ∧
      w.j k = ((16 * a + b : Nat) : Int) := by
  obtain ⟨a, ha, hja, hja0⟩ := onehot_unique (h.jHi_bit k · hk) (h.jHi_one k hk)
  obtain ⟨b, hb, hjb, hjb0⟩ := onehot_unique (h.jLo_bit k · hk) (h.jLo_one k hk)
  refine ⟨a, b, ha, hb, hja, hja0, hjb, hjb0, ?_⟩
  unfold Cells.j
  have h1 : (sumZ 16 fun a' => 16 * (a' : Int) * w.jHi k a') = 16 * (a : Int) * w.jHi k a :=
    sumZ_single ha fun a' ha' hne => by rw [hja0 a' ha' hne]; simp
  have h2 : (sumZ 16 fun b' => (b' : Int) * w.jLo k b') = (b : Int) * w.jLo k b :=
    sumZ_single hb fun b' hb' hne => by rw [hjb0 b' hb' hne]; simp
  rw [h1, h2, hja, hjb]
  push_cast
  omega

private theorem jMask_eq {s : List UInt8} {w : Cells} (h : w.ExactCellConstraints s) {k : Nat} (hk : k < tau)
    {jNat : Nat} (hj : w.j k = (jNat : Int)) {x : Nat} (hx : x < 256) :
    ((w.jHi k (x / 16) : Int) * (w.jLo k (x % 16) : Int)) = if x = jNat then 1 else 0 := by
  obtain ⟨a, b, ha, hb, hja, hja0, hjb, hjb0, hjk⟩ := j_spec h hk
  have hjab : jNat = 16 * a + b := by omega
  by_cases hxj : x = jNat
  · subst hxj
    rw [hjab, show (16 * a + b) / 16 = a by omega, show (16 * a + b) % 16 = b by omega, hja, hjb]
    simp
  · rw [ite_eq_right hxj]
    by_cases hdiv : x / 16 = a
    · have hmod : x % 16 ≠ b := by omega
      rw [hjb0 (x % 16) (by omega) hmod]
      simp
    · rw [hja0 (x / 16) (by omega) hdiv]
      simp

private theorem take_succ_getD (l : List UInt8) : ∀ (m : Nat), m < l.length →
    l.take (m + 1) = l.take m ++ [l.getD m 0] := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons a as ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m =>
      simp only [List.take_succ_cons, List.cons_append]
      congr 1
      have h1 := ih m (by simp at hm; omega)
      simpa [List.getD] using h1

private theorem getD_drop (s : List UInt8) : ∀ (k m : Nat), (s.drop k).getD m 0 = s.getD (k + m) 0 := by
  intro k
  induction k generalizing s with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    cases s with
    | nil => simp [List.getD]
    | cons a as =>
      simp only [List.drop_succ_cons, show k + 1 + m = (k + m) + 1 by omega]
      rw [ih as m]
      rfl

private theorem sibStep_done (signs : Nat → Bool) (c : Poly) (b : Nat) :
    sibStep signs ⟨256, c⟩ b = ⟨256, c⟩ := by
  simp [sibStep]

private theorem foldl_sibStep_done (signs : Nat → Bool) (c : Poly) (bs : List UInt8) :
    bs.foldl (fun st b => sibStep signs st b.toNat) ⟨256, c⟩ = ⟨256, c⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, sibStep_done, ih]

private theorem fySeq_size (s : List UInt8) (jv : Nat → Nat) : ∀ k, (fySeq s jv k).size = 256
  | 0 => by simp [fySeq, tab]
  | _ + 1 => by simp [fySeq, fyStep, tab]

private theorem poly_ext {a b : Poly} (ha : a.size = 256) (hb : b.size = 256)
    (h : ∀ x, x < 256 → a.getD x 0 = b.getD x 0) : a = b := by
  apply Array.ext (ha.trans hb.symm)
  intro i hi1 hi2
  have h1 := h i (ha ▸ hi1)
  simpa [Array.getD, hi1, hi2] using h1

/-! ## Soundness -/

/-- The rejection cells and the read positions: the loop of Algorithm 29 over the stream accepts 49
    candidates among the first 128, the `k`-th of them is `j k`, and `j k ≤ 207 + k`. -/
theorem trace_sound (s : List UInt8) (hlen : 136 ≤ s.length) (w : Cells) (h : w.ExactCellConstraints s) :
    ∃ jv : Nat → Nat, (∀ k, k < tau → w.j k = (jv k : Int) ∧ jv k ≤ 207 + k) ∧
      (∀ k, k < tau → ∃ m, m < cands ∧ w.acc m = 1 ∧ w.count m = k ∧ cand s m = jv k) ∧
      (∀ m, m < cands →
        (w.acc m = 1 ↔ w.count m < (tau : Int) ∧ (cand s m : Int) ≤ 207 + w.count m)) ∧
      (∀ m, m ≤ cands →
        ((s.drop 8).take m).foldl (fun st b => sibStep (byteBit s) st b.toNat)
          ⟨256 - tau, tab fun _ => 0⟩ =
          ⟨207 + (w.count m).toNat, fySeq s jv (w.count m).toNat⟩) ∧
      (s.drop 8).foldl (fun st b => sibStep (byteBit s) st b.toNat) ⟨256 - tau, tab fun _ => 0⟩ =
        ⟨256, fySeq s jv tau⟩ := by
  -- Locate the unique finishing candidate `mFin < cands`.
  obtain ⟨mFin, hmFin, hfin1, hfin0⟩ := onehot_unique h.fin_bit h.fin_one
  have hlive : ∀ m, m ≤ cands → w.live m = if m ≤ mFin then 1 else 0 := by
    intro m hm
    unfold Cells.live
    rw [h.fin_one]
    by_cases hle : m ≤ mFin
    · rw [ite_eq_left hle, sumZ_zero (fun i hi => by rw [hfin0 i (by omega) (by omega)]; rfl)]
      omega
    · rw [ite_eq_right hle, sumZ_single (j := mFin) (by omega)
        (fun i hi hne => by rw [hfin0 i (by omega) hne]; rfl), hfin1]
      omega
  have hacc_after : ∀ m, mFin < m → m < cands → w.acc m = 0 := by
    intro m hgt hm
    have hr := h.rej_def m hm
    rw [hlive m (by omega), ite_eq_right (by omega)] at hr
    omega
  have hacc_fin : w.acc mFin = 1 := by
    have hg := h.fin_gate mFin hmFin
    have hb := h.acc_bit mFin hmFin
    rw [hfin1] at hg
    omega
  -- `cnt m` counts accepted candidates strictly before `m`.
  let cnt : Nat → Nat := fun m => sumN m w.acc
  have hcnt_cast : ∀ m, (cnt m : Int) = w.count m := fun m => sumN_cast m w.acc
  have hcnt_cands : cnt cands = tau := by
    have := hcnt_cast cands
    have htot := h.acc_total
    unfold Cells.count at this
    omega
  have hcnt_after : ∀ m, mFin < m → m ≤ cands → cnt m = tau := by
    intro m hgt hm
    suffices h1 : cnt cands = cnt m by omega
    have hsplit := sumZ_split cands m hm (fun i => (w.acc i : Int))
    have htail : (sumZ (cands - m) fun i => (w.acc (m + i) : Int)) = 0 :=
      sumZ_zero fun i hi => by rw [hacc_after (m + i) (by omega) (by omega)]; rfl
    have hc1 := hcnt_cast cands
    have hc2 := hcnt_cast m
    unfold Cells.count at hc1 hc2
    omega
  have hcnt_fin : cnt mFin = tau - 1 := by
    have h1 := hcnt_after (mFin + 1) (by omega) (by omega)
    have hstep : cnt (mFin + 1) = cnt mFin + w.acc mFin := rfl
    omega
  -- For `m ≤ mFin`, `gap_def` encodes Algorithm 29's accept/reject threshold `207 + cnt m`.
  have hgap_acc : ∀ m, m ≤ mFin → w.acc m = 1 → cand s m ≤ 207 + cnt m := by
    intro m hm ha
    have hm' : m < cands := by omega
    have hr := h.rej_def m hm'
    rw [hlive m (by omega), ite_eq_left hm] at hr
    have hrej0 : w.rej m = 0 := by omega
    have hg := h.gap_def m hm'
    rw [hlive m (by omega), ite_eq_left hm, ← hcnt_cast m, hrej0] at hg
    have hglt := h.gap_lt m hm'
    omega
  have hgap_rej : ∀ m, m ≤ mFin → w.acc m = 0 → 207 + cnt m < cand s m := by
    intro m hm ha
    have hm' : m < cands := by omega
    have hr := h.rej_def m hm'
    rw [hlive m (by omega), ite_eq_left hm] at hr
    have hrej1 : w.rej m = 1 := by omega
    have hg := h.gap_def m hm'
    rw [hlive m (by omega), ite_eq_left hm, ← hcnt_cast m, hrej1] at hg
    omega
  -- Define `jv k := (w.j k).toNat` constructively and decode `pos_gate`.
  let jv : Nat → Nat := fun k => (w.j k).toNat
  have hj_eq : ∀ k, k < tau → w.j k = (jv k : Int) ∧ jv k < 256 := by
    intro k hk
    obtain ⟨a, b, ha, hb, -, -, -, -, hjk⟩ := j_spec h hk
    refine ⟨?_, ?_⟩ <;> (dsimp only [jv]; rw [hjk]; omega)
  have hpos_dec : ∀ k, k < tau → ∃ m, m < cands ∧ w.acc m = 1 ∧ cnt m = k ∧ cand s m = jv k := by
    intro k hk
    obtain ⟨u, hu, hpu, -⟩ := onehot_unique (h.posHi_bit k · hk) (h.posHi_one k hk)
    obtain ⟨v, hv, hpv, -⟩ := onehot_unique (h.posLo_bit k · hk) (h.posLo_one k hk)
    let m := 8 * u + v
    have hm : m < cands := by unfold cands; omega
    have hg := h.pos_gate k u v hk hu hv
    rw [hpu, hpv] at hg
    change (1 : Int) * 1 * ((w.j k - cand s m) + 256 * (1 - (w.acc m : Int)) +
      512 * (w.count m - k)) = 0 at hg
    have hjk := (hj_eq k hk).1
    have hjlt := (hj_eq k hk).2
    have hclt := cand_lt s m
    have hab := h.acc_bit m hm
    have hcm := hcnt_cast m
    refine ⟨m, hm, ?_, ?_, ?_⟩ <;> omega
  have hj_bound : ∀ k, k < tau → w.j k = (jv k : Int) ∧ jv k ≤ 207 + k := by
    intro k hk
    obtain ⟨m, hm, ha, hcm, hcand⟩ := hpos_dec k hk
    have hle : m ≤ mFin := by
      by_cases hle : m ≤ mFin
      · exact hle
      · have := hacc_after m (by omega) hm; omega
    have hle2 := hgap_acc m hle ha
    exact ⟨(hj_eq k hk).1, by omega⟩
  -- Any accepted candidate `m < cands` uniquely matches the `cnt m`-th step, so `cand s m = jv (cnt m)`.
  have hcand_eq : ∀ m, m < cands → w.acc m = 1 → cand s m = jv (cnt m) := by
    intro m hm ha
    have hle : m ≤ mFin := by
      by_cases hle : m ≤ mFin
      · exact hle
      · have := hacc_after m (by omega) hm; omega
    have hk : cnt m < tau := by
      have : cnt m ≤ cnt mFin := sumN_mono hle
      unfold tau at *; omega
    obtain ⟨m', hm', ha', hcm', hcand'⟩ := hpos_dec (cnt m) hk
    have heq : m = m' := by
      rcases Nat.lt_trichotomy m m' with hlt | rfl | hgt
      · have h1 : cnt (m + 1) ≤ cnt m' := sumN_mono (by omega)
        have h2 : cnt (m + 1) = cnt m + w.acc m := rfl
        omega
      · rfl
      · have h1 : cnt (m' + 1) ≤ cnt m := sumN_mono (by omega)
        have h2 : cnt (m' + 1) = cnt m' + w.acc m' := rfl
        omega
    rw [heq]
    exact hcand'.trans (by rw [heq])
  -- Induct along the first `m ≤ cands` candidates of `s.drop 8`.
  have hloop : ∀ m, m ≤ cands →
      ((s.drop 8).take m).foldl (fun st b => sibStep (byteBit s) st b.toNat)
        ⟨256 - tau, tab fun _ => 0⟩ = ⟨207 + cnt m, fySeq s jv (cnt m)⟩ := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      rfl
    | succ m ih =>
      have hm_lt : m < (s.drop 8).length := by
        simp only [List.length_drop]; unfold cands at *; omega
      rw [take_succ_getD (s.drop 8) m hm_lt, List.foldl_append, ih (by omega),
        List.foldl_cons, List.foldl_nil, getD_drop s 8 m]
      change sibStep (byteBit s) ⟨207 + cnt m, fySeq s jv (cnt m)⟩ (cand s m) =
        ⟨207 + cnt (m + 1), fySeq s jv (cnt (m + 1))⟩
      by_cases hle : m ≤ mFin
      · have hcm_lt : cnt m < tau := by
          have : cnt m ≤ cnt mFin := sumN_mono hle
          unfold tau at *; omega
        have hab := h.acc_bit m (by omega)
        by_cases ha : w.acc m = 1
        · have hstep : cnt (m + 1) = cnt m + 1 := by
            change cnt m + w.acc m = cnt m + 1; omega
          have hcb := hgap_acc m hle ha
          have hcj := hcand_eq m (by omega) ha
          rw [hstep]
          simp only [sibStep]
          rw [ite_eq_left (by unfold tau at *; omega)]
          simp only [SibState.mk.injEq]
          refine ⟨by omega, ?_⟩
          rw [hcj]
          simp only [fySeq, fyStep, show 207 + cnt m + tau - 256 = cnt m by unfold tau; omega]
        · have ha0 : w.acc m = 0 := by omega
          have hstep : cnt (m + 1) = cnt m := by
            change cnt m + w.acc m = cnt m; omega
          have hcb := hgap_rej m hle ha0
          rw [hstep]
          simp only [sibStep]
          rw [ite_eq_right (by omega)]
      · have hcm_eq : cnt m = tau := hcnt_after m (by omega) (by omega)
        have ha0 : w.acc m = 0 := hacc_after m (by omega) (by omega)
        have hstep : cnt (m + 1) = tau := by
          change cnt m + w.acc m = tau; omega
        rw [hcm_eq, hstep]
        exact sibStep_done (byteBit s) (fySeq s jv tau) (cand s m)
  refine ⟨jv, hj_bound, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, hm, ha, hc, hj⟩ := hpos_dec k hk
    exact ⟨m, hm, ha, (hcnt_cast m).symm.trans (congrArg Int.ofNat hc), hj⟩
  · intro m hm
    rw [← hcnt_cast m]
    by_cases hle : m ≤ mFin
    · have hcm : cnt m ≤ cnt mFin := sumN_mono hle
      have hb := h.acc_bit m hm
      constructor
      · intro ha
        have := hgap_acc m hle ha
        unfold tau at *
        omega
      · intro htest
        by_cases ha : w.acc m = 1
        · exact ha
        · have := hgap_rej m hle (by omega)
          omega
    · have := hcnt_after m (by omega) (by omega)
      have := hacc_after m (by omega) hm
      omega
  · intro m hm
    rw [← hcnt_cast m, Int.toNat_natCast]
    exact hloop m hm
  rw [← List.take_append_drop cands (s.drop 8), List.foldl_append, hloop cands (Nat.le_refl _),
    hcnt_cands]
  exact foldl_sibStep_done (byteBit s) (fySeq s jv tau) ((s.drop 8).drop cands)

/-! ## Live-write tracking for `core_sound` -/

private def stepReadAt (w : Cells) (t k' : Nat) : Int :=
  sumZ t fun k => if k' < k then (w.rdStep k' k : Int) else 0

private def slotReadAt (w : Cells) (t l : Nat) : Int :=
  sumZ t fun k => if l < k then (w.rdSlot l k : Int) else 0

private def liveAt (w : Cells) (jv : Nat → Nat) (t x : Nat) : Int :=
  (sumZ t fun k => (1 - stepReadAt w t k) * (if x = jv k then 1 else 0)) +
    (if 207 ≤ x ∧ x - 207 < t then (w.moved (x - 207) : Int) - slotReadAt w t (x - 207) else 0)

private def negAt (s : List UInt8) (w : Cells) (jv : Nat → Nat) (t x : Nat) : Int :=
  (sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) +
    (if 207 ≤ x ∧ x - 207 < t then (1 - slotReadAt w t (x - 207)) * (w.movedNeg (x - 207) : Int) else 0)

private theorem stepReadAt_zero (w : Cells) (t k' : Nat) (h : t ≤ k') : stepReadAt w t k' = 0 :=
  sumZ_zero fun k hk => by rw [ite_eq_right (by omega)]

private theorem slotReadAt_zero (w : Cells) (t l : Nat) (h : t ≤ l) : slotReadAt w t l = 0 :=
  sumZ_zero fun k hk => by rw [ite_eq_right (by omega)]

private theorem stepReadAt_self (w : Cells) (t : Nat) : stepReadAt w (t + 1) t = 0 :=
  sumZ_zero fun k hk => by rw [ite_eq_right (by omega)]

private theorem slotReadAt_self (w : Cells) (t : Nat) : slotReadAt w (t + 1) t = 0 :=
  sumZ_zero fun k hk => by rw [ite_eq_right (by omega)]

private theorem stepReadAt_succ (w : Cells) (t k' : Nat) (h : k' < t) :
    stepReadAt w (t + 1) k' = stepReadAt w t k' + (w.rdStep k' t : Int) := by
  simp only [stepReadAt, sumZ, ite_eq_left h]

private theorem slotReadAt_succ (w : Cells) (t l : Nat) (h : l < t) :
    slotReadAt w (t + 1) l = slotReadAt w t l + (w.rdSlot l t : Int) := by
  simp only [slotReadAt, sumZ, ite_eq_left h]

private theorem stepReadAt_le_stepRead {s : List UInt8} {w : Cells} (h : w.ExactCellConstraints s) {t k' : Nat}
    (ht : t ≤ tau) (hk' : k' < tau) : stepReadAt w t k' ≤ (w.stepRead k' : Int) := by
  rw [h.stepRead_def k' hk']
  exact sumZ_mono ht fun k _ => by split <;> omega

private theorem slotReadAt_le_slotRead {s : List UInt8} {w : Cells} (h : w.ExactCellConstraints s) {t l : Nat}
    (ht : t ≤ tau) (hl : l < tau) : slotReadAt w t l ≤ (w.slotRead l : Int) := by
  rw [h.slotRead_def l hl]
  exact sumZ_mono ht fun k _ => by split <;> omega

private theorem stepReadAt_nonneg (w : Cells) (t k' : Nat) : 0 ≤ stepReadAt w t k' :=
  sumZ_nonneg fun k _ => by split <;> omega

private theorem slotReadAt_nonneg (w : Cells) (t l : Nat) : 0 ≤ slotReadAt w t l :=
  sumZ_nonneg fun k _ => by split <;> omega

/-- The cells of the moves: after the 49 steps the polynomial is the one `nz` and `neg` hold. -/
theorem core_sound (s : List UInt8) (w : Cells) (h : w.ExactCellConstraints s) (jv : Nat → Nat)
    (hj : ∀ k, k < tau → w.j k = (jv k : Int) ∧ jv k ≤ 207 + k) :
    (∀ x, x < 256 → (fySeq s jv tau).getD x 0 = coef (w.nz x) (w.neg x)) ∧
      ∀ x, x < 256 → w.neg x ≤ w.nz x := by
  have hj_lt : ∀ k, k < tau → jv k < 256 := fun k hk => by
    have := (hj k hk).2; unfold tau at *; omega
  -- Decode `rdStep_gate` and `rdSlot_gate`.
  have hrdStep : ∀ k' k, k' < k → k < tau → w.rdStep k' k = 1 →
      jv k = jv k' ∧ w.movedNeg k = sgn s k' := by
    intro k' k hlt hk h1
    have hg := h.rdStep_gate k' k hlt hk
    rw [h1, (hj k hk).1, (hj k' (by omega)).1] at hg
    have hlt1 := hj_lt k hk
    have hlt2 := hj_lt k' (by omega)
    have hmb := h.movedNeg_bit k hk
    have hsb := sgn_le_one s k'
    constructor <;> omega
  have hrdSlot : ∀ l k, l < k → k < tau → w.rdSlot l k = 1 →
      jv k = 207 + l ∧ w.movedNeg k = w.movedNeg l ∧ w.moved l = 1 := by
    intro l k hlt hk h1
    have hg := h.rdSlot_gate l k hlt hk
    rw [h1, (hj k hk).1] at hg
    have hlt1 := hj_lt k hk
    have hmb1 := h.movedNeg_bit k hk
    have hmb2 := h.movedNeg_bit l (by omega)
    have hml := h.moved_bit l (by omega)
    unfold tau at *
    refine ⟨by omega, by omega, by omega⟩
  have hmovedNeg_le : ∀ k, k < tau → w.movedNeg k ≤ w.moved k := by
    intro k hk
    have hg := h.movedNeg_gate k hk
    have hm := h.moved_bit k hk
    have hn := h.movedNeg_bit k hk
    rcases (show w.moved k = 0 ∨ w.moved k = 1 by omega) with h0 | h1
    · rw [h0] at hg; omega
    · omega
  have hslotRead_le_moved : ∀ l, l < tau → w.slotRead l ≤ w.moved l := by
    intro l hl
    have hsr := h.slotRead_bit l hl
    by_cases h0 : w.slotRead l = 0
    · omega
    · have h1 : w.slotRead l = 1 := by omega
      have hpos : 0 < sumZ tau fun k => if l < k then (w.rdSlot l k : Int) else 0 := by
        rw [← h.slotRead_def l hl]; omega
      obtain ⟨k, hk, hkf⟩ := sumZ_exists_pos
        (n := tau) (f := fun k => if l < k then (w.rdSlot l k : Int) else 0)
        (fun k _ => by split <;> omega) hpos
      by_cases hlk : l < k
      · rw [ite_eq_left hlk] at hkf
        have hrb := h.rdSlot_bit l k hlk hk
        have hml := (hrdSlot l k hlk hk (by omega)).2.2
        omega
      · rw [ite_eq_right hlk] at hkf; omega
  -- Exact step updates for `liveAt` and `negAt`.
  have hlive_succ : ∀ t, t < tau → ∀ x, x < 256 →
      liveAt w jv (t + 1) x = liveAt w jv t x +
        (1 - (w.moved t : Int)) * (if x = jv t then 1 else 0) +
        (if x = 207 + t then (w.moved t : Int) else 0) := by
    intro t ht x hx
    unfold liveAt
    have hpart1 :
        (sumZ (t + 1) fun k => (1 - stepReadAt w (t + 1) k) * (if x = jv k then 1 else 0)) =
        (sumZ t fun k => (1 - stepReadAt w t k) * (if x = jv k then 1 else 0)) -
          (sumZ t fun k => (w.rdStep k t : Int)) * (if x = jv t then 1 else 0) +
          (if x = jv t then 1 else 0) := by
      simp only [sumZ, stepReadAt_self, Int.sub_zero, Int.one_mul]
      have hrewrite :
          (sumZ t fun k => (1 - stepReadAt w (t + 1) k) * (if x = jv k then 1 else 0)) =
          (sumZ t fun k => (1 - stepReadAt w t k) * (if x = jv k then 1 else 0)) -
            (sumZ t fun k => (w.rdStep k t : Int) * (if x = jv t then 1 else 0)) := by
        rw [← sumZ_sub]
        refine sumZ_ext fun k hk => ?_
        rw [stepReadAt_succ w t k hk]
        have hrb := h.rdStep_bit k t hk ht
        by_cases hr1 : w.rdStep k t = 1
        · rw [(hrdStep k t hk ht hr1).1, hr1]
          split <;> omega
        · have hr0 : w.rdStep k t = 0 := by omega
          rw [hr0]; simp
      rw [hrewrite, sumZ_mul_right]
    have hslot_sum :
        (sumZ t fun l => (w.rdSlot l t : Int)) * (if x = jv t then 1 else 0) =
        if 207 ≤ x ∧ x - 207 < t then (w.rdSlot (x - 207) t : Int) else 0 := by
      rw [← sumZ_mul_right]
      have h1 : (sumZ t fun l => (w.rdSlot l t : Int) * (if x = jv t then 1 else 0)) =
          sumZ t fun l => (w.rdSlot l t : Int) * (if x = 207 + l then 1 else 0) := by
        refine sumZ_ext fun l hl => ?_
        have hrb := h.rdSlot_bit l t hl ht
        by_cases hr1 : w.rdSlot l t = 1
        · rw [(hrdSlot l t hl ht hr1).1]
        · have hr0 : w.rdSlot l t = 0 := by omega
          rw [hr0]; simp
      rw [h1]
      by_cases hslot : 207 ≤ x ∧ x - 207 < t
      · rw [ite_eq_left hslot]
        rw [sumZ_single (j := x - 207) hslot.2 (fun l hl hne => by
          rw [ite_eq_right (by omega), Int.mul_zero])]
        rw [ite_eq_left (by omega), Int.mul_one]
      · rw [ite_eq_right hslot]
        exact sumZ_zero fun l hl => by rw [ite_eq_right (by omega), Int.mul_zero]
    have hpart2 :
        (if 207 ≤ x ∧ x - 207 < t + 1 then (w.moved (x - 207) : Int) - slotReadAt w (t + 1) (x - 207) else 0) =
        (if 207 ≤ x ∧ x - 207 < t then (w.moved (x - 207) : Int) - slotReadAt w t (x - 207) else 0) -
          (sumZ t fun l => (w.rdSlot l t : Int)) * (if x = jv t then 1 else 0) +
          (if x = 207 + t then (w.moved t : Int) else 0) := by
      rw [hslot_sum]
      by_cases hlt : 207 ≤ x ∧ x - 207 < t
      · have hlt1 : 207 ≤ x ∧ x - 207 < t + 1 := ⟨hlt.1, by omega⟩
        have hne : x ≠ 207 + t := by omega
        rw [ite_eq_left hlt1, ite_eq_left hlt, ite_eq_right hne, slotReadAt_succ w t (x - 207) hlt.2]
        omega
      · by_cases heq : x = 207 + t
        · subst heq
          have hlt1 : 207 ≤ 207 + t ∧ 207 + t - 207 < t + 1 := by omega
          rw [ite_eq_left hlt1, ite_eq_right hlt, ite_eq_left rfl,
            show 207 + t - 207 = t by omega, slotReadAt_self w t]
          omega
        · have hlt1 : ¬ (207 ≤ x ∧ x - 207 < t + 1) := by omega
          rw [ite_eq_right hlt1, ite_eq_right hlt, ite_eq_right heq]
          omega
    rw [hpart1, hpart2]
    have hmd := h.moved_def t ht
    split <;> omega
  have hneg_succ : ∀ t, t < tau → ∀ x, x < 256 →
      negAt s w jv (t + 1) x = negAt s w jv t x +
        ((sgn s t : Int) - (w.movedNeg t : Int)) * (if x = jv t then 1 else 0) +
        (if x = 207 + t then (w.movedNeg t : Int) else 0) := by
    intro t ht x hx
    unfold negAt
    have hpart1 :
        (sumZ (t + 1) fun k => (1 - stepReadAt w (t + 1) k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) =
        (sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) -
          (sumZ t fun k => (w.rdStep k t : Int)) * (w.movedNeg t : Int) * (if x = jv t then 1 else 0) +
          (sgn s t : Int) * (if x = jv t then 1 else 0) := by
      simp only [sumZ, stepReadAt_self, Int.sub_zero, Int.one_mul]
      have hrewrite :
          (sumZ t fun k => (1 - stepReadAt w (t + 1) k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) =
          (sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) -
            (sumZ t fun k => (w.rdStep k t : Int) * ((w.movedNeg t : Int) * (if x = jv t then 1 else 0))) := by
        rw [← sumZ_sub]
        refine sumZ_ext fun k hk => ?_
        rw [stepReadAt_succ w t k hk]
        have hrb := h.rdStep_bit k t hk ht
        by_cases hr1 : w.rdStep k t = 1
        · obtain ⟨hjeq, hsgn⟩ := hrdStep k t hk ht hr1
          rw [hjeq, hsgn, hr1]
          split
          · grind
          · simp
        · have hr0 : w.rdStep k t = 0 := by omega
          rw [hr0]; simp
      rw [hrewrite, sumZ_mul_right, Int.mul_assoc]
    have hslot_sum :
        (sumZ t fun l => (w.rdSlot l t : Int)) * (w.movedNeg t : Int) * (if x = jv t then 1 else 0) =
        if 207 ≤ x ∧ x - 207 < t then (w.rdSlot (x - 207) t : Int) * (w.movedNeg (x - 207) : Int) else 0 := by
      rw [Int.mul_assoc, ← sumZ_mul_right]
      have h1 : (sumZ t fun l => (w.rdSlot l t : Int) * ((w.movedNeg t : Int) * (if x = jv t then 1 else 0))) =
          sumZ t fun l => (w.rdSlot l t : Int) * (w.movedNeg l : Int) * (if x = 207 + l then 1 else 0) := by
        refine sumZ_ext fun l hl => ?_
        have hrb := h.rdSlot_bit l t hl ht
        by_cases hr1 : w.rdSlot l t = 1
        · obtain ⟨hjeq, hmn, -⟩ := hrdSlot l t hl ht hr1
          rw [hjeq, hmn, Int.mul_assoc]
        · have hr0 : w.rdSlot l t = 0 := by omega
          rw [hr0]; simp
      rw [h1]
      by_cases hslot : 207 ≤ x ∧ x - 207 < t
      · rw [ite_eq_left hslot]
        rw [sumZ_single (j := x - 207) hslot.2 (fun l hl hne => by
          rw [ite_eq_right (by omega), Int.mul_zero])]
        rw [ite_eq_left (by omega), Int.mul_one]
      · rw [ite_eq_right hslot]
        exact sumZ_zero fun l hl => by rw [ite_eq_right (by omega), Int.mul_zero]
    have hpart2 :
        (if 207 ≤ x ∧ x - 207 < t + 1 then (1 - slotReadAt w (t + 1) (x - 207)) * (w.movedNeg (x - 207) : Int) else 0) =
        (if 207 ≤ x ∧ x - 207 < t then (1 - slotReadAt w t (x - 207)) * (w.movedNeg (x - 207) : Int) else 0) -
          (sumZ t fun l => (w.rdSlot l t : Int)) * (w.movedNeg t : Int) * (if x = jv t then 1 else 0) +
          (if x = 207 + t then (w.movedNeg t : Int) else 0) := by
      rw [hslot_sum]
      by_cases hlt : 207 ≤ x ∧ x - 207 < t
      · have hlt1 : 207 ≤ x ∧ x - 207 < t + 1 := ⟨hlt.1, by omega⟩
        have hne : x ≠ 207 + t := by omega
        rw [ite_eq_left hlt1, ite_eq_left hlt, ite_eq_right hne, slotReadAt_succ w t (x - 207) hlt.2]
        grind
      · by_cases heq : x = 207 + t
        · subst heq
          have hlt1 : 207 ≤ 207 + t ∧ 207 + t - 207 < t + 1 := by omega
          rw [ite_eq_left hlt1, ite_eq_right hlt, ite_eq_left rfl,
            show 207 + t - 207 = t by omega, slotReadAt_self w t]
          grind
        · have hlt1 : ¬ (207 ≤ x ∧ x - 207 < t + 1) := by omega
          rw [ite_eq_right hlt1, ite_eq_right hlt, ite_eq_right heq]
          omega
    rw [hpart1, hpart2]
    have hmd := h.moved_def t ht
    have hmng := h.movedNeg_gate t ht
    have hprod : ((sumZ t fun k => (w.rdStep k t : Int)) + sumZ t fun l => (w.rdSlot l t : Int)) *
        (w.movedNeg t : Int) = (w.movedNeg t : Int) := by
      rw [← hmd]
      have h1 := h.moved_bit t ht
      rcases (show w.moved t = 0 ∨ w.moved t = 1 by omega) with h0 | h1
      · rw [h0] at hmng ⊢; omega
      · rw [h1]; omega
    by_cases hxj : x = jv t
    · rw [ite_eq_left hxj]
      have hcomb : (sumZ t fun k => (w.rdStep k t : Int)) * (w.movedNeg t : Int) * 1 +
          (sumZ t fun l => (w.rdSlot l t : Int)) * (w.movedNeg t : Int) * 1 =
          (w.movedNeg t : Int) := by
        rw [Int.mul_one, Int.mul_one, ← Int.add_mul, hprod]
      omega
    · rw [ite_eq_right hxj]
      omega
  -- Boundary identities at `t = tau`.
  have hlive_tau : ∀ x, x < 256 → liveAt w jv tau x = (w.nz x : Int) := by
    intro x hx
    rw [h.nz_def x hx]
    unfold liveAt
    have hA : (sumZ tau fun k => (1 - stepReadAt w tau k) * (if x = jv k then 1 else 0)) =
        sumZ tau fun k => (1 - (w.stepRead k : Int)) * ((w.jHi k (x / 16) : Int) * w.jLo k (x % 16)) := by
      refine sumZ_ext fun k hk => ?_
      rw [jMask_eq h hk (hj k hk).1 hx]
      have hsr : stepReadAt w tau k = (w.stepRead k : Int) := (h.stepRead_def k hk).symm
      rw [hsr]
    have hB : (if 207 ≤ x ∧ x - 207 < tau then (w.moved (x - 207) : Int) - slotReadAt w tau (x - 207) else 0) =
        if 207 ≤ x then (w.moved (x - 207) : Int) - w.slotRead (x - 207) else 0 := by
      by_cases hge : 207 ≤ x
      · have hlt : x - 207 < tau := by unfold tau; omega
        have hsr : slotReadAt w tau (x - 207) = (w.slotRead (x - 207) : Int) := (h.slotRead_def (x - 207) hlt).symm
        rw [ite_eq_left ⟨hge, hlt⟩, ite_eq_left hge, hsr]
      · rw [ite_eq_right (by omega), ite_eq_right hge]
    rw [hA, hB]
  have hneg_tau : ∀ x, x < 256 → negAt s w jv tau x = (w.neg x : Int) := by
    intro x hx
    rw [h.neg_def x hx]
    unfold negAt
    have hA : (sumZ tau fun k => (1 - stepReadAt w tau k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) =
        sumZ tau fun k => (w.stepNeg k : Int) * ((w.jHi k (x / 16) : Int) * w.jLo k (x % 16)) := by
      refine sumZ_ext fun k hk => ?_
      rw [jMask_eq h hk (hj k hk).1 hx]
      have hsr : stepReadAt w tau k = (w.stepRead k : Int) := (h.stepRead_def k hk).symm
      rw [hsr, h.stepNeg_gate k hk]
    have hB : (if 207 ≤ x ∧ x - 207 < tau then (1 - slotReadAt w tau (x - 207)) * (w.movedNeg (x - 207) : Int) else 0) =
        if 207 ≤ x then (w.slotNeg (x - 207) : Int) else 0 := by
      by_cases hge : 207 ≤ x
      · have hlt : x - 207 < tau := by unfold tau; omega
        have hsr : slotReadAt w tau (x - 207) = (w.slotRead (x - 207) : Int) := (h.slotRead_def (x - 207) hlt).symm
        rw [ite_eq_left ⟨hge, hlt⟩, ite_eq_left hge, hsr]
        exact h.slotNeg_gate (x - 207) hlt
      · rw [ite_eq_right (by omega), ite_eq_right hge]
    rw [hA, hB]
  -- Monotonicity of `liveAt`, giving `0 ≤ liveAt t x ≤ 1` for all `t ≤ tau`.
  have hlive_mono : ∀ t1 t2, t1 ≤ t2 → t2 ≤ tau → ∀ x, x < 256 →
      liveAt w jv t1 x ≤ liveAt w jv t2 x := by
    intro t1 t2 h12 h2 x hx
    induction h12 with
    | refl => exact Int.le_refl _
    | @step m h1m ih =>
      change liveAt w jv t1 x ≤ liveAt w jv (m + 1) x
      have hstep := hlive_succ m (by omega) x hx
      have hmb := h.moved_bit m (by omega)
      have ih' := ih (by omega)
      split at hstep <;> split at hstep <;> omega
  have hlive_bounds : ∀ t, t ≤ tau → ∀ x, x < 256 → 0 ≤ liveAt w jv t x ∧ liveAt w jv t x ≤ 1 := by
    intro t ht x hx
    have h0 : liveAt w jv 0 x = 0 := by simp [liveAt, sumZ]
    have hlo := hlive_mono 0 t (Nat.zero_le t) ht x hx
    have hhi := hlive_mono t tau ht (Nat.le_refl _) x hx
    rw [hlive_tau x hx] at hhi
    have hnz := h.nz_bit x hx
    omega
  -- Termwise bounds: `0 ≤ negAt t x ≤ liveAt t x`.
  have hterm_step_bounds : ∀ t, t ≤ tau → ∀ k, k < t → ∀ x, x < 256 →
      0 ≤ (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0) ∧
      (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0) ≤
        (1 - stepReadAt w t k) * (if x = jv k then 1 else 0) := by
    intro t ht k hk x _
    have hsr_le := stepReadAt_le_stepRead h ht (by omega : k < tau)
    have hsr_nn := stepReadAt_nonneg w t k
    have hsr_bit := h.stepRead_bit k (by omega)
    have hsb := sgn_le_one s k
    split
    · rcases (show sgn s k = 0 ∨ sgn s k = 1 by omega) with h0 | h1
      · rw [h0]; simp; omega
      · rw [h1]; simp; omega
    · simp
  have hterm_slot_bounds : ∀ t, t ≤ tau → ∀ l, l < t →
      0 ≤ (1 - slotReadAt w t l) * (w.movedNeg l : Int) ∧
      (1 - slotReadAt w t l) * (w.movedNeg l : Int) ≤ (w.moved l : Int) - slotReadAt w t l := by
    intro t ht l hl
    have hsr_le := slotReadAt_le_slotRead h ht (by omega : l < tau)
    have hsr_nn := slotReadAt_nonneg w t l
    have hsr_bit := h.slotRead_bit l (by omega)
    have hml := h.moved_bit l (by omega)
    have hmn := hmovedNeg_le l (by omega)
    have hsl := hslotRead_le_moved l (by omega)
    rcases (show w.movedNeg l = 0 ∨ w.movedNeg l = 1 by omega) with h0 | h1
    · rw [h0]; simp; omega
    · rw [h1]; simp; omega
  have hneg_bounds : ∀ t, t ≤ tau → ∀ x, x < 256 → 0 ≤ negAt s w jv t x ∧ negAt s w jv t x ≤ liveAt w jv t x := by
    intro t ht x hx
    unfold negAt liveAt
    have hs_nn : 0 ≤ sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0) :=
      sumZ_nonneg fun k hk => (hterm_step_bounds t ht k hk x hx).1
    have hs_le : (sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) * (if x = jv k then 1 else 0)) ≤
        sumZ t fun k => (1 - stepReadAt w t k) * (if x = jv k then 1 else 0) :=
      sumZ_le fun k hk => (hterm_step_bounds t ht k hk x hx).2
    by_cases hslot : 207 ≤ x ∧ x - 207 < t
    · rw [ite_eq_left hslot, ite_eq_left hslot]
      have htb := hterm_slot_bounds t ht (x - 207) hslot.2
      omega
    · rw [ite_eq_right hslot, ite_eq_right hslot]
      omega
  -- Slot `207 + t` has not been touched before step `t`.
  have hlive_fresh : ∀ t, t < tau → liveAt w jv t (207 + t) = 0 := by
    intro t ht
    unfold liveAt
    rw [ite_eq_right (by omega), Int.add_zero]
    refine sumZ_zero fun k hk => ?_
    have hjk := (hj k (by omega)).2
    rw [ite_eq_right (by omega), Int.mul_zero]
  -- At step `t`, `w.moved t` equals `liveAt w jv t (jv t)` and `w.movedNeg t` equals `negAt s w jv t (jv t)`.
  have hmoved_eq : ∀ t, t < tau → (w.moved t : Int) = liveAt w jv t (jv t) ∧
      (w.movedNeg t : Int) = negAt s w jv t (jv t) := by
    intro t ht
    have hjt_lt := hj_lt t ht
    have hmb := h.moved_bit t ht
    have hlb := hlive_bounds t (by omega) (jv t) hjt_lt
    have hlb1 := hlive_bounds (t + 1) (by omega) (jv t) hjt_lt
    -- Helper: if `w.moved t = 1`, we read a live source at `jv t`, forcing `liveAt = 1` and `negAt = movedNeg`.
    have hread_one : w.moved t = 1 → liveAt w jv t (jv t) = 1 ∧ negAt s w jv t (jv t) = (w.movedNeg t : Int) := by
      intro hm1
      have hmd := h.moved_def t ht
      rw [hm1] at hmd
      have hstep_nn : 0 ≤ sumZ t fun k' => (w.rdStep k' t : Int) :=
        sumZ_nonneg fun k' _ => Int.natCast_nonneg _
      have hslot_nn : 0 ≤ sumZ t fun l => (w.rdSlot l t : Int) :=
        sumZ_nonneg fun l _ => Int.natCast_nonneg _
      have hstep_term_nn : ∀ k, k < t → 0 ≤ (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0) := by
        intro k hk
        have h1 := stepReadAt_le_stepRead h (by omega : t ≤ tau) (by omega : k < tau)
        have h2 := h.stepRead_bit k (by omega)
        split <;> omega
      have hslot_term_nn : 0 ≤ (if 207 ≤ jv t ∧ jv t - 207 < t then
          (w.moved (jv t - 207) : Int) - slotReadAt w t (jv t - 207) else 0) := by
        by_cases hs : 207 ≤ jv t ∧ jv t - 207 < t
        · rw [ite_eq_left hs]
          have := slotReadAt_le_slotRead h (by omega : t ≤ tau) (by omega : jv t - 207 < tau)
          have := hslotRead_le_moved (jv t - 207) (by omega)
          omega
        · rw [ite_eq_right hs]; exact Int.le_refl 0
      by_cases hsp : 0 < sumZ t fun k' => (w.rdStep k' t : Int)
      · obtain ⟨k', hk', hrp⟩ := sumZ_exists_pos (fun k' _ => Int.natCast_nonneg _) hsp
        have hrb := h.rdStep_bit k' t hk' ht
        have hr1 : w.rdStep k' t = 1 := by omega
        obtain ⟨hjeq, hsgn⟩ := hrdStep k' t hk' ht hr1
        have hsr_succ : stepReadAt w (t + 1) k' ≤ 1 := by
          have := stepReadAt_le_stepRead h (by omega : t + 1 ≤ tau) (by omega : k' < tau)
          have := h.stepRead_bit k' (by omega)
          omega
        rw [stepReadAt_succ w t k' hk', hr1] at hsr_succ
        have hsr0 : stepReadAt w t k' = 0 := by
          have := stepReadAt_nonneg w t k'; omega
        have hk'_term : (1 - stepReadAt w t k') * (if jv t = jv k' then 1 else 0) = 1 := by
          rw [hsr0, hjeq]; simp
        have hsum_ge : 1 ≤ sumZ t fun k => (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0) :=
          Int.le_trans (Int.le_of_eq hk'_term.symm) (sumZ_le_of_nonneg hstep_term_nn hk')
        have hlive1 : liveAt w jv t (jv t) = 1 := by
          unfold liveAt at hlb ⊢; omega
        refine ⟨hlive1, ?_⟩
        -- Since `liveAt = 1` and term `k'` is already `1`, all other terms of `liveAt` (and hence `negAt`) are `0`.
        have hsum_eq1 : (sumZ t fun k => (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0)) = 1 := by
          unfold liveAt at hlive1; omega
        have hslot0 : (if 207 ≤ jv t ∧ jv t - 207 < t then
            (w.moved (jv t - 207) : Int) - slotReadAt w t (jv t - 207) else 0) = 0 := by
          unfold liveAt at hlive1; omega
        have hneg_slot0 : (if 207 ≤ jv t ∧ jv t - 207 < t then
            (1 - slotReadAt w t (jv t - 207)) * (w.movedNeg (jv t - 207) : Int) else 0) = 0 := by
          by_cases hs : 207 ≤ jv t ∧ jv t - 207 < t
          · rw [ite_eq_left hs] at hslot0 ⊢
            have htb := hterm_slot_bounds t (by omega) (jv t - 207) hs.2
            omega
          · rw [ite_eq_right hs]
        have hother0 : ∀ k, k < t → k ≠ k' →
            (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0) = 0 := by
          intro k hk hne
          let f : Nat → Int := fun i => (1 - stepReadAt w t i) * (if jv t = jv i then 1 else 0)
          let g : Nat → Int := fun i => if i = k' then 0 else f i
          have hfg : sumZ t f = sumZ t g + f k' := by
            have h1 : sumZ t f = sumZ t (fun i => g i + if i = k' then f i else 0) :=
              sumZ_ext fun i _ => by dsimp only [g]; split <;> omega
            have hsing : (sumZ t fun i => if i = k' then f i else 0) = f k' := by
              rw [sumZ_single hk' (fun i _ hi => by rw [ite_eq_right hi]), ite_eq_left rfl]
            rw [h1, sumZ_add, hsing]
          have hg0 : sumZ t g = 0 := by
            have : f k' = 1 := hk'_term
            have : sumZ t f = 1 := hsum_eq1
            omega
          have hgnn : ∀ i, i < t → 0 ≤ g i := fun i hi => by
            dsimp only [g]; split; exact Int.le_refl 0; exact hstep_term_nn i hi
          have hgk := sumZ_eq_zero_of_nonneg hgnn hg0 k hk
          dsimp only [g, f] at hgk
          rwa [ite_eq_right hne] at hgk
        unfold negAt
        rw [hneg_slot0, Int.add_zero]
        rw [sumZ_single hk' (fun k hk hne => by
          have htb := hterm_step_bounds t (by omega) k hk (jv t) hjt_lt
          have := hother0 k hk hne
          omega)]
        rw [hsr0, hjeq, hsgn]; simp
      · have hslp : 0 < sumZ t fun l => (w.rdSlot l t : Int) := by omega
        obtain ⟨l, hl, hrp⟩ := sumZ_exists_pos (fun l _ => Int.natCast_nonneg _) hslp
        have hrb := h.rdSlot_bit l t hl ht
        have hr1 : w.rdSlot l t = 1 := by omega
        obtain ⟨hjeq, hmn, hml⟩ := hrdSlot l t hl ht hr1
        have hsr_succ : slotReadAt w (t + 1) l ≤ 1 := by
          have := slotReadAt_le_slotRead h (by omega : t + 1 ≤ tau) (by omega : l < tau)
          have := h.slotRead_bit l (by omega)
          omega
        rw [slotReadAt_succ w t l hl, hr1] at hsr_succ
        have hsr0 : slotReadAt w t l = 0 := by
          have := slotReadAt_nonneg w t l; omega
        have hslot_cond : 207 ≤ jv t ∧ jv t - 207 < t := by omega
        have hslot_val : (if 207 ≤ jv t ∧ jv t - 207 < t then
            (w.moved (jv t - 207) : Int) - slotReadAt w t (jv t - 207) else 0) = 1 := by
          rw [ite_eq_left hslot_cond, show jv t - 207 = l by omega, hml, hsr0]
          omega
        have hsum_nn : 0 ≤ sumZ t fun k => (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0) :=
          sumZ_nonneg hstep_term_nn
        have hlive1 : liveAt w jv t (jv t) = 1 := by
          unfold liveAt at hlb ⊢; omega
        have hsum0 : (sumZ t fun k => (1 - stepReadAt w t k) * (if jv t = jv k then 1 else 0)) = 0 := by
          unfold liveAt at hlive1; omega
        have hneg_sum0 : (sumZ t fun k => (1 - stepReadAt w t k) * (sgn s k : Int) *
            (if jv t = jv k then 1 else 0)) = 0 := by
          have h1 := sumZ_nonneg fun k hk => (hterm_step_bounds t (by omega) k hk (jv t) hjt_lt).1
          have h2 := sumZ_le fun k hk => (hterm_step_bounds t (by omega) k hk (jv t) hjt_lt).2
          omega
        refine ⟨hlive1, ?_⟩
        unfold negAt
        rw [hneg_sum0, Int.zero_add, ite_eq_left hslot_cond, show jv t - 207 = l by omega, hsr0, hmn]
        simp
    by_cases hm1 : w.moved t = 1
    · obtain ⟨hl1, hn1⟩ := hread_one hm1
      exact ⟨by omega, by omega⟩
    · have hm0 : w.moved t = 0 := by omega
      have hmn0 : w.movedNeg t = 0 := by
        have := hmovedNeg_le t ht; omega
      have hlive0 : liveAt w jv t (jv t) = 0 := by
        by_cases hself : jv t = 207 + t
        · rw [hself, hlive_fresh t ht]
        · have hstep := hlive_succ t ht (jv t) hjt_lt
          rw [ite_eq_left rfl, ite_eq_right hself, hm0] at hstep
          omega
      have hneg0 : negAt s w jv t (jv t) = 0 := by
        have := hneg_bounds t (by omega) (jv t) hjt_lt
        omega
      exact ⟨by omega, by omega⟩
  -- Main induction: after `t ≤ tau` steps, `fySeq s jv t` matches `(liveAt t, negAt t)`.
  have hmain : ∀ t, t ≤ tau → ∀ x, x < 256 →
      (fySeq s jv t).getD x 0 = coef (liveAt w jv t x).toNat (negAt s w jv t x).toNat := by
    intro t ht
    induction t with
    | zero =>
      intro x hx
      simp only [fySeq, liveAt, negAt, sumZ, tab_getD _ hx]
      simp [coef]
    | succ t ih =>
      intro x hx
      have ht' : t < tau := by omega
      have hih := ih (by omega)
      obtain ⟨hmt, hmnt⟩ := hmoved_eq t ht'
      have hls := hlive_succ t ht' x hx
      have hns := hneg_succ t ht' x hx
      have hfresh := hlive_fresh t ht'
      have hfresh_neg : negAt s w jv t (207 + t) = 0 := by
        have := hneg_bounds t (by omega) (207 + t) (by unfold tau at *; omega)
        omega
      simp only [fySeq, fyStep, tab_getD _ hx]
      by_cases hxj : x = jv t
      · rw [ite_eq_left hxj]
        subst hxj
        have hlt1 : liveAt w jv (t + 1) (jv t) = 1 := by
          rw [hls, ite_eq_left rfl]
          by_cases hself : jv t = 207 + t
          · have hmt0 : (w.moved t : Int) = 0 := by rw [hmt, hself, hfresh]
            rw [ite_eq_left hself, hself, hfresh, hmt0]; omega
          · rw [ite_eq_right hself]; omega
        have hnt1 : negAt s w jv (t + 1) (jv t) = (sgn s t : Int) := by
          rw [hns, ite_eq_left rfl]
          by_cases hself : jv t = 207 + t
          · have hmnt0 : (w.movedNeg t : Int) = 0 := by rw [hmnt, hself, hfresh_neg]
            rw [ite_eq_left hself, hself, hfresh_neg, hmnt0]; omega
          · rw [ite_eq_right hself]; omega
        rw [hlt1, hnt1]
        unfold coef sgn
        cases byteBit s t <;> rfl
      · rw [ite_eq_right hxj]
        by_cases hxslot : x = 207 + t
        · rw [ite_eq_left hxslot, hih (jv t) (hj_lt t ht')]
          subst hxslot
          have hlt1 : liveAt w jv (t + 1) (207 + t) = liveAt w jv t (jv t) := by
            rw [hls, ite_eq_right hxj, ite_eq_left rfl, hfresh, ← hmt]; omega
          have hnt1 : negAt s w jv (t + 1) (207 + t) = negAt s w jv t (jv t) := by
            rw [hns, ite_eq_right hxj, ite_eq_left rfl, hfresh_neg, ← hmnt]; omega
          rw [hlt1, hnt1]
        · rw [ite_eq_right hxslot, hih x hx]
          have hlt1 : liveAt w jv (t + 1) x = liveAt w jv t x := by
            rw [hls, ite_eq_right hxj, ite_eq_right hxslot]; omega
          have hnt1 : negAt s w jv (t + 1) x = negAt s w jv t x := by
            rw [hns, ite_eq_right hxj, ite_eq_right hxslot]; omega
          rw [hlt1, hnt1]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hm := hmain tau (Nat.le_refl _) x hx
    rw [hlive_tau x hx, hneg_tau x hx, Int.toNat_natCast, Int.toNat_natCast] at hm
    exact hm
  · have hb := (hneg_bounds tau (Nat.le_refl _) x hx).2
    rw [hlive_tau x hx, hneg_tau x hx] at hb
    omega

/-- **The cells hold `SampleInBall` of the stream.** -/
theorem blindChallengeCell_sound (s : List UInt8) (hlen : 136 ≤ s.length) (w : Cells) (h : w.ExactCellConstraints s) :
    sibOf s = some w.challenge ∧ ∀ x, x < 256 → w.neg x ≤ w.nz x ∧ w.nz x ≤ 1 := by
  obtain ⟨jv, hj, -, -, -, hfold⟩ := trace_sound s hlen w h
  obtain ⟨hcoef, hneg⟩ := core_sound s w h jv hj
  refine ⟨?_, fun x hx => ⟨hneg x hx, h.nz_bit x hx⟩⟩
  unfold sibOf
  rw [hfold]
  simp only [↓reduceIte, Option.some.injEq]
  refine poly_ext (fySeq_size s jv tau) (by simp [Cells.challenge, tab]) fun x hx => ?_
  rw [hcoef x hx, Cells.challenge, tab_getD _ hx]

/-- 49 coefficients are nonzero. -/
theorem blindChallenge_weight (s : List UInt8) (w : Cells) (h : w.ExactCellConstraints s) :
    (sumZ 256 fun x => (w.nz x : Int)) = tau := by
  have h1 : (sumZ 256 fun x => (w.nz x : Int)) =
      (sumZ 256 fun x => sumZ tau fun k => (1 - (w.stepRead k : Int)) * (w.jHi k (x / 16) * w.jLo k (x % 16))) +
      (sumZ 256 fun x => if 207 ≤ x then (w.moved (x - 207) : Int) - w.slotRead (x - 207) else 0) := by
    rw [← sumZ_add]
    exact sumZ_ext fun x hx => h.nz_def x hx
  -- First sum: swap `x` and `k`; each one-hot mask sums to `1`.
  have hpart1 :
      (sumZ 256 fun x => sumZ tau fun k => (1 - (w.stepRead k : Int)) * (w.jHi k (x / 16) * w.jLo k (x % 16))) =
      (tau : Int) - sumZ tau fun k => (w.stepRead k : Int) := by
    rw [sumZ_comm]
    have hinner : ∀ k, k < tau →
        (sumZ 256 fun x => (1 - (w.stepRead k : Int)) * ((w.jHi k (x / 16) : Int) * w.jLo k (x % 16))) =
        1 - (w.stepRead k : Int) := by
      intro k hk
      obtain ⟨a, b, ha, hb, -, -, -, -, hjk⟩ := j_spec h hk
      rw [sumZ_mul_left]
      have hmask : (sumZ 256 fun x => (w.jHi k (x / 16) : Int) * w.jLo k (x % 16)) = 1 := by
        have heq : (sumZ 256 fun x => (w.jHi k (x / 16) : Int) * w.jLo k (x % 16)) =
            sumZ 256 fun x => if x = 16 * a + b then (1 : Int) else 0 :=
          sumZ_ext fun x hx => jMask_eq h hk hjk hx
        rw [heq, sumZ_single (j := 16 * a + b) (by omega) (fun x _ hne => by rw [ite_eq_right hne]),
          ite_eq_left rfl]
      rw [hmask, Int.mul_one]
    rw [sumZ_ext hinner, sumZ_sub, sumZ_const, Int.mul_one]
  -- Second sum: split at `207`, giving `sumZ tau (moved - slotRead)`.
  have hpart2 :
      (sumZ 256 fun x => if 207 ≤ x then (w.moved (x - 207) : Int) - w.slotRead (x - 207) else 0) =
      (sumZ tau fun l => (w.moved l : Int)) - sumZ tau fun l => (w.slotRead l : Int) := by
    rw [sumZ_split 256 207 (by decide)]
    rw [sumZ_zero (n := 207) (fun x hx => by rw [ite_eq_right (by omega)]), Int.zero_add]
    have h49 : 256 - 207 = tau := rfl
    rw [h49, ← sumZ_sub]
    exact sumZ_ext fun l _ => by rw [ite_eq_left (by omega), show 207 + l - 207 = l by omega]
  -- Conservation of reads: `Σ moved = Σ stepRead + Σ slotRead`.
  have hcons :
      (sumZ tau fun k => (w.moved k : Int)) =
      (sumZ tau fun k => (w.stepRead k : Int)) + sumZ tau fun l => (w.slotRead l : Int) := by
    have hsplit : (sumZ tau fun k => (w.moved k : Int)) =
        (sumZ tau fun k => sumZ tau fun k' => if k' < k then (w.rdStep k' k : Int) else 0) +
        (sumZ tau fun k => sumZ tau fun l => if l < k then (w.rdSlot l k : Int) else 0) := by
      rw [← sumZ_add]
      refine sumZ_ext fun k hk => ?_
      rw [h.moved_def k hk, ← sumZ_ite_lt tau k (by omega), ← sumZ_ite_lt tau k (by omega)]
    rw [hsplit, sumZ_comm tau tau (fun k k' => if k' < k then (w.rdStep k' k : Int) else 0),
      sumZ_comm tau tau (fun k l => if l < k then (w.rdSlot l k : Int) else 0)]
    have hs1 : (sumZ tau fun k' => sumZ tau fun k => if k' < k then (w.rdStep k' k : Int) else 0) =
        sumZ tau fun k => (w.stepRead k : Int) :=
      sumZ_ext fun k' hk' => (h.stepRead_def k' hk').symm
    have hs2 : (sumZ tau fun l => sumZ tau fun k => if l < k then (w.rdSlot l k : Int) else 0) =
        sumZ tau fun l => (w.slotRead l : Int) :=
      sumZ_ext fun l hl => (h.slotRead_def l hl).symm
    rw [hs1, hs2]
  rw [h1, hpart1, hpart2, hcons]
  generalize sumZ tau (fun k => (w.stepRead k : Int)) = a
  generalize sumZ tau (fun l => (w.slotRead l : Int)) = b
  omega

/-- `sampleInBall` on any number of blocks is the challenge of cells that satisfy the exact constraints for its stream. -/
theorem sampleInBall_of_cells (blocks : Nat) (ct : List UInt8) (w : Cells)
    (hlen : 136 ≤ (shake256 ct (136 * blocks)).length) (h : w.ExactCellConstraints (shake256 ct (136 * blocks))) :
    sampleInBall blocks ct = some w.challenge :=
  (sampleInBall_eq_sibOf blocks ct).trans (blindChallengeCell_sound _ hlen w h).1

/-- Decoded FIPS 204 verification, once all individual equations are known. -/
theorem verifyDecoded_of_exact_record (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu ctilde : List UInt8)
    (w : Cells) (z : Nat → Nat → Int) (cells : Nat → Nat → HintCell)
    (hw : w.ExactCellConstraints (shake256 ctilde (136 * 2)))
    (hz : ∀ s j, s < lCols → j < 256 → (z s j).natAbs ≤ gamma1 - beta - 1)
    (hcells : ∀ r j, r < kRows → j < 256 → (cells r j).Ranges ∧ (cells r j).Linear)
    (hntt : ∀ r, r < kRows → ∀ j, j < 256 →
      (ntt (tab fun i => (cells r i).wp)).getD j 0 =
        wHatCoeff aHat (fun s j => (ntt (tab fun i => zModQ (z s i))).getD j 0)
          (fun j => (ntt w.challenge).getD j 0)
          (fun j => (ntt (tab fun i => t1 r i * 2 ^ dBits % q)).getD j 0) r j)
    (hweight : hintWeight (fun r j => (cells r j).hint) ≤ omega)
    (hlen : ctilde.length = 48)
    (hhash : shake256 (mu ++ w1Encode fun r j => (cells r j).w1) 48 = ctilde) :
    verifyDecoded 2 aHat t1 mu ctilde z (fun r j => (cells r j).hint) = true := by
  have hslen : 136 ≤ (shake256 ctilde (136 * 2)).length := by
    rw [shake256_sib ctilde hlen]
    simp
  exact record_sound aHat t1 mu ctilde w.challenge z cells
    (sampleInBall_of_cells 2 ctilde w hslen hw) hz hcells hntt hweight hlen hhash

/-! ## The challenge's term of the module equation -/

/-- Column `i` of the transposed transform of `u`: `Σ_j u_j ω_j^i`. -/
def nttT (u : Nat → Int) (i : Nat) : Int := sumZ 256 fun j => u j * (rootOf j : Int) ^ i

/-- `⟨u, NTT f⟩ ≡ ⟨NTT^T u, f⟩ (mod q)`. -/
theorem ntt_transpose (u : Nat → Int) (f : Nat → Nat) :
    CongQ (sumZ 256 fun j => u j * (((ntt (tab f)).getD j 0 : Nat) : Int))
      (sumZ 256 fun i => nttT u i * (f i : Int)) := by
  refine (sumZ_congr fun j hj => CongQ.mul (CongQ.refl (u j)) (ntt_tabNat_eval f j hj)).trans ?_
  apply CongQ.of_eq
  unfold evalZ nttT
  have h1 : (sumZ 256 fun j => u j * sumZ 256 fun i => (f i : Int) * (rootOf j : Int) ^ i) =
      sumZ 256 fun j => sumZ 256 fun i => u j * ((f i : Int) * (rootOf j : Int) ^ i) :=
    sumZ_ext fun j _ => (sumZ_mul_left 256 (u j) _).symm
  rw [h1, sumZ_comm]
  refine sumZ_ext fun i _ => ?_
  rw [← sumZ_mul_right]
  refine sumZ_ext fun j _ => ?_
  grind

theorem coef_cong (nz neg : Nat) (h : neg ≤ nz) (h1 : nz ≤ 1) :
    CongQ ((coef nz neg : Nat) : Int) ((nz : Int) - 2 * neg) := by
  unfold coef
  by_cases hnz : nz = 0
  · have hneg : neg = 0 := by omega
    subst hnz; subst hneg
    exact CongQ.refl 0
  · have hnz1 : nz = 1 := by omega
    subst hnz1
    by_cases hneg : neg = 0
    · subst hneg; exact CongQ.refl 1
    · have hneg1 : neg = 1 := by omega
      subst hneg1
      simpa using CongQ.natCast_sub_of_le (z := 1) (by decide)

private theorem qc_sub_natAbs_le (Qc : Nat) (hQc : Qc < 2 ^ 36) :
    ((Qc : Int) - 2 ^ 35).natAbs ≤ 2 ^ 35 := by
  omega

private theorem blind_q_exists (S Q : Int) (p : Nat) (hS : S.natAbs < 2 ^ 57)
    (hQeq : S = (q : Int) * Q) :
    ∃ Qc : Nat, Qc < 2 ^ 36 ∧ (S - (q : Int) * ((Qc : Int) - 2 ^ 35)) % p = 0 := by
  have hQabs : Q.natAbs < 2 ^ 35 := by
    have hmul : S.natAbs = q * Q.natAbs := by
      rw [hQeq, Int.natAbs_mul, Int.natAbs_natCast]
    have hq : q = 8380417 := rfl
    rw [hq] at hmul
    omega
  refine ⟨(Q + (2 ^ 35 : Int)).toNat, by omega, ?_⟩
  have hQcast : (((Q + (2 ^ 35 : Int)).toNat : Nat) : Int) - 2 ^ 35 = Q := by omega
  rw [hQcast, hQeq, Int.sub_self, Int.zero_emod]

/-- **The challenge's term as a linear form in the cells.** `u_j = Σ_r β_{r,j} t̂_r[j]` are the
    NTT-domain weights of `ĉ`, `W ≡ NTT^T u` the weights the opening puts on the cells, and `A` the
    rest of the combination (`Σ W_w w' + Σ W_z z`). The opening's identity modulo `p`, with the
    quotient a committed 36-bit word `Qc` (`Q = Qc - 2^35`), holds for some `Qc` exactly when the
    NTT-domain combination vanishes modulo `q`. -/
theorem blindLinearModule_iff (u W : Nat → Int) (hW : ∀ i, i < 256 → CongQ (W i) (nttT u i))
    (w : Cells) (hb : ∀ x, x < 256 → w.neg x ≤ w.nz x ∧ w.nz x ≤ 1) (A : Int) (p : Nat)
    (hS : (A + sumZ 256 fun i => W i * ((w.nz i : Int) - 2 * w.neg i)).natAbs < 2 ^ 57)
    (hp : 2 ^ 57 + q * 2 ^ 35 ≤ p) :
    (∃ Qc : Nat, Qc < 2 ^ 36 ∧
        (A + (sumZ 256 fun i => W i * ((w.nz i : Int) - 2 * w.neg i)) -
          q * ((Qc : Int) - 2 ^ 35)) % p = 0) ↔
      CongQ (A + sumZ 256 fun j => u j * (((ntt w.challenge).getD j 0 : Nat) : Int)) 0 := by
  generalize hSeq : (A + sumZ 256 fun i => W i * ((w.nz i : Int) - 2 * w.neg i)) = S at hS ⊢
  generalize hTeq : (A + sumZ 256 fun j => u j * (((ntt w.challenge).getD j 0 : Nat) : Int)) = T
  have hST : CongQ S T := by
    rw [← hSeq, ← hTeq]
    refine CongQ.add (CongQ.refl A) ?_
    have hlin : CongQ (sumZ 256 fun i => W i * ((w.nz i : Int) - 2 * w.neg i))
        (sumZ 256 fun i => nttT u i * ((coef (w.nz i) (w.neg i) : Nat) : Int)) :=
      sumZ_congr fun i hi =>
        CongQ.mul (hW i hi) (coef_cong (w.nz i) (w.neg i) (hb i hi).1 (hb i hi).2).symm
    unfold Cells.challenge
    exact hlin.trans (ntt_transpose u fun i => coef (w.nz i) (w.neg i)).symm
  clear hSeq hTeq
  constructor
  · rintro ⟨Qc, hQc, hmod⟩
    have hQ := qc_sub_natAbs_le Qc hQc
    have hEq := int_lift_mod_p S ((Qc : Int) - 2 ^ 35) p (2 ^ 57) (2 ^ 35) hS hQ hp hmod
    have hS0 : CongQ S 0 := by
      unfold CongQ
      rw [hEq, Int.sub_zero]
      exact Int.dvd_mul_right _ _
    exact hST.symm.trans hS0
  · intro hT0
    have hS0 : CongQ S 0 := hST.trans hT0
    unfold CongQ at hS0
    rw [Int.sub_zero] at hS0
    obtain ⟨Q, hQeq⟩ := hS0
    exact blind_q_exists S Q p hS hQeq

/-! ## Extracting the equations from the blinded opening

We work with the integer residuals of the opened forms. The combined opening
authenticates all four terminal evaluations of a 14-round degree-four sum-check.
The gate table calibration relates the true hypercube sum to the weighted gate
residuals, without assuming that sum is zero. All coefficients are fixed before
the corresponding batching challenge. -/

private def rows (n : Nat) (f : Nat → Int) := (List.range n).map f
private def groups (n : Nat) (f : Nat → List Int) := (List.range n).flatMap f
private def zeros (xs : List Int) := ∀ x ∈ xs, x = 0

private theorem zeros_append (a b : List Int) : zeros (a ++ b) ↔ zeros a ∧ zeros b := by
  simp [zeros, or_imp, forall_and]

private theorem zeros_rows (n : Nat) (f : Nat → Int) :
    zeros (rows n f) ↔ ∀ i, i < n → f i = 0 := by
  simp [zeros, rows]

private theorem zeros_groups (n : Nat) (f : Nat → List Int) :
    zeros (groups n f) ↔ ∀ i, i < n → zeros (f i) := by
  unfold groups zeros
  constructor
  · intro h i hi x hx
    exact h x (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩)
  · intro h x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
    exact h i (List.mem_range.mp hi) x hxi

private theorem rows_len (n : Nat) (f : Nat → Int) : (rows n f).length = n := by simp [rows]
private theorem groups_len (n : Nat) (f : Nat → List Int) :
    (groups n f).length = ((List.range n).map fun i => (f i).length).sum := by
  simp [groups, List.length_flatMap]

namespace Cells
variable (w : Cells)

/-- The 601 blind linear rows, in opening order. The rejection and gap rows use
the prefix of `fin`, as in the verifier, before `fin_one` is known. -/
def linear (s : List UInt8) : List Int :=
  [(sumZ cands fun i => (w.fin i : Int)) - 1, (sumZ cands fun i => (w.acc i : Int)) - tau] ++
  rows cands (fun m => (w.rej m : Int) + w.acc m + (sumZ m fun i => (w.fin i : Int)) - 1) ++
  rows cands (fun m => (cand s m : Int) - w.count m + (sumZ m fun i => (w.fin i : Int)) -
    256 * w.rej m - w.gap m + 48) ++
  rows tau (fun k => (sumZ 16 fun u => (w.posHi k u : Int)) - 1) ++
  rows tau (fun k => (sumZ 8 fun v => (w.posLo k v : Int)) - 1) ++
  rows tau (fun k => (sumZ 16 fun a => (w.jHi k a : Int)) - 1) ++
  rows tau (fun k => (sumZ 16 fun b => (w.jLo k b : Int)) - 1) ++
  rows tau (fun k => (w.moved k : Int) -
    ((sumZ k fun j => (w.rdStep j k : Int)) + sumZ k fun j => (w.rdSlot j k : Int))) ++
  rows tau (fun j => (w.stepRead j : Int) - sumZ tau fun k => if j < k then (w.rdStep j k : Int) else 0) ++
  rows tau (fun j => (w.slotRead j : Int) - sumZ tau fun k => if j < k then (w.rdSlot j k : Int) else 0)

/-- Gate products before the two special coefficient groups. -/
def gates (s : List UInt8) : List Int :=
  rows cands (fun m => (w.fin m : Int) * (1 - w.acc m)) ++
  groups tau (fun k => groups 16 fun u => rows 8 fun v =>
    (w.posHi k u : Int) * w.posLo k v *
      ((w.j k - cand s (8 * u + v)) + 256 * (1 - (w.acc (8 * u + v) : Int)) +
        512 * (w.count (8 * u + v) - k))) ++
  groups tau (fun k => rows k fun j =>
    (w.rdStep j k : Int) * ((w.j k - w.j j) + 256 * ((w.movedNeg k : Int) - sgn s j))) ++
  groups tau (fun k => rows k fun l =>
    (w.rdSlot l k : Int) *
      ((w.j k - 207 - l) + 512 * ((w.movedNeg k : Int) - w.movedNeg l) + 2048 * (1 - (w.moved l : Int)))) ++
  rows tau (fun k => (w.movedNeg k : Int) * (1 - w.moved k)) ++
  rows tau (fun k => (1 - (w.stepRead k : Int)) * sgn s k - w.stepNeg k) ++
  rows tau (fun l => (1 - (w.slotRead l : Int)) * w.movedNeg l - w.slotNeg l)

/-- Coefficient tables of the two special sums. The gate residual has sign
`A B C - D`, so the mobile writes have positive sign. -/
def nzError (x : Nat) : Int :=
  (sumZ tau fun k => (1 - (w.stepRead k : Int)) * (w.jHi k (x / 16) * w.jLo k (x % 16))) +
    (if 207 ≤ x then (w.moved (x - 207) : Int) - w.slotRead (x - 207) else 0) - w.nz x

def negError (x : Nat) : Int :=
  (sumZ tau fun k => (w.stepNeg k : Int) * (w.jHi k (x / 16) * w.jLo k (x % 16))) +
    (if 207 ≤ x then (w.slotNeg (x - 207) : Int) else 0) - w.neg x

theorem linear_length (s : List UInt8) : (w.linear s).length = 601 := by
  simp only [linear, List.length_append, rows_len, List.length_cons, List.length_nil]
  rfl

theorem gates_length (s : List UInt8) : (w.gates s).length = 8899 := by
  simp only [gates, List.length_append, rows_len, groups_len]
  decide +kernel

private theorem extract (s : List UInt8) (hb : w.BitRanges) (hl : zeros (w.linear s))
    (hg : zeros (w.gates s)) (hn : ∀ x, x < 256 → w.nzError x = 0)
    (he : ∀ x, x < 256 → w.negError x = 0) : w.ExactCellConstraints s := by
  simp only [linear, zeros_append, zeros_rows, Int.sub_eq_zero] at hl
  simp only [gates, zeros_append, zeros_groups, zeros_rows, Int.sub_eq_zero] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hr⟩, hgap⟩, hph⟩, hpl⟩, hjh⟩, hjl⟩, hm⟩, hsr⟩, hsl⟩ := hl
  simp only [zeros, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Int.sub_eq_zero] at ht
  obtain ⟨⟨⟨⟨⟨⟨hf, hp⟩, hrd⟩, hrs⟩, hmg⟩, hsn⟩, hln⟩ := hg
  refine ⟨hb, ht.1, ht.2, hf, ?_, ?_, hph, hpl, hjh, hjl, fun k u v hk hu hv =>
    hp k hk u hu v hv, fun j k hj hk => hrd k hk j hj, fun j k hj hk => hrs k hk j hj,
    hm, hmg, hsr, hsl, hsn, hln, ?_, ?_⟩
  · intro m h
    unfold live
    rw [ht.1]
    have := hr m h
    omega
  · intro m h
    unfold live
    rw [ht.1]
    have := hgap m h
    omega
  · intro x hx
    exact (Int.sub_eq_zero.mp (hn x hx)).symm
  · intro x hx
    exact (Int.sub_eq_zero.mp (he x hx)).symm

end Cells

open Dsig.Piop CommRingOps LawfulCommRing

section Projections

variable {F : Type} [LawfulIntegralDomain F]

/-- The scalar combination hit zero with a nonzero coefficient. -/
def PowerMiss (coeffs : List F) (a : F) : Prop :=
  (∃ x ∈ coeffs, x ≠ zero) ∧ UniPoly.evalCoeffs coeffs a = zero

theorem powerMiss_bound [DecidableEq F] {cs : List F} {a : F} (h : PowerMiss cs a)
    (S : List F) (hs : S.Nodup) :
    (S.filter fun t => decide (UniPoly.evalCoeffs cs t = zero)).length ≤ cs.length - 1 :=
  schwartzZippel_roots_le_deg _ ⟨cs⟩ S hs (show cs.length ≤ cs.length - 1 + 1 by omega) h.1

/-- The sampled multilinear evaluation vanished despite a nonzero entry. -/
def PointMiss (v : Nat → F) (n : Nat) (rs : List F) : Prop :=
  (∃ i, i < 2^n ∧ v i ≠ zero) ∧ rs.length = n ∧ Twist.mle v rs = zero

theorem pointMiss_bound [DecidableEq F] {v : Nat → F} {n : Nat} {rs : List F}
    (h : PointMiss v n rs) (S : List F) (hs : S.Nodup) :
    ((Twist.tuples S n).filter fun t => decide (Twist.mle v t = zero)).length * S.length
      ≤ n * S.length ^ n :=
  Twist.mle_zero_count S hs v n h.1

/-- Projection challenges of the blinded gate sum-check. -/
structure GateCoins (F : Type) where
  rho : List F
  x : List F
  nz : F
  neg : F

namespace Cells

variable (w : Cells) (s : List UInt8) (embed : Int → F) (g : GateCoins F)

def gateTable (i : Nat) : F := embed ((w.gates s).getD i 0)
def nzTable (i : Nat) : F := embed (w.nzError i)
def negTable (i : Nat) : F := embed (w.negError i)

def gateSum : F := Twist.mle (w.gateTable s embed) g.rho
def nzSum : F := Twist.mle (w.nzTable embed) g.x
def negSum : F := Twist.mle (w.negTable embed) g.x

/-- The weighted gate equation for this one transcript. The ordinary gates use
the 14-variable equality weights. Both special groups use the same eight
coordinates, with independent mixing challenges. -/
structure Ok : Prop where
  bits : w.BitRanges
  gateDim : g.rho.length = 14
  coeffDim : g.x.length = 8
  weighted : add (add (w.gateSum s embed g) (mul g.nz (w.nzSum embed g)))
    (mul g.neg (w.negSum embed g)) = zero

def Miss : Prop :=
  PowerMiss [add (w.gateSum s embed g) (mul g.nz (w.nzSum embed g)), w.negSum embed g] g.neg ∨
  PowerMiss [w.gateSum s embed g, w.nzSum embed g] g.nz ∨
  PointMiss (w.gateTable s embed) 14 g.rho ∨
  PointMiss (w.nzTable embed) 8 g.x ∨
  PointMiss (w.negTable embed) 8 g.x

/-- Integer room in the opening field. Only bounds are required. -/
structure Room (p : Nat) : Prop where
  gate : ∀ z ∈ w.gates s, z.natAbs < p
  nz : ∀ i, i < 256 → (w.nzError i).natAbs < p
  neg : ∀ i, i < 256 → (w.negError i).natAbs < p

private theorem extractPoint (f : Nat → Int) (n : Nat) (rs : List F) (hlen : rs.length = n)
    (h : Twist.mle (fun i => embed (f i)) rs = zero) (hn : ¬ PointMiss (fun i => embed (f i)) n rs)
    {p : Nat} (e : ∀ z : Int, z.natAbs < p → embed z = zero → z = 0) :
    ∀ i, i < 2^n → (f i).natAbs < p → f i = 0 := by
  intro i hi hr
  apply e _ hr
  exact Classical.byContradiction fun hne => hn ⟨⟨i, hi, hne⟩, hlen, h⟩

private theorem splitMix {a b x : F} (h : add a (mul x b) = zero)
    (hn : ¬ PowerMiss [a,b] x) : a = zero ∧ b = zero := by
  have hb : b = zero := Classical.byContradiction fun ne =>
    hn ⟨⟨b, by simp, ne⟩, by simpa only [UniPoly.evalCoeffs, mul_zero, add_zero] using h⟩
  rw [hb, mul_zero, add_zero] at h
  exact ⟨h, hb⟩

/-- The sampled tests recover both entire coefficient tables outside the
specified collisions. No per-index identities are assumed. -/
theorem exact_of_ok {p : Nat} (e : ∀ z : Int, z.natAbs < p → embed z = zero → z = 0)
    (room : w.Room s p) (hl : ∀ z ∈ w.linear s, z = 0)
    (h : w.Ok s embed g) (hn : ¬ w.Miss s embed g) : w.ExactCellConstraints s := by
  obtain ⟨ha, hb⟩ := splitMix h.weighted (fun hit => hn (.inl hit))
  obtain ⟨hc, hd⟩ := splitMix ha (fun hit => hn (.inr (.inl hit)))
  refine w.extract s h.bits hl ?_ ?_ ?_
  · intro z hz
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hz
    have hread : (w.gates s).getD i 0 = z := by simp [List.getD_eq_getElem?_getD, hi, hi']
    have hbound : i < 2^14 := by rw [w.gates_length s] at hi; omega
    have hh := extractPoint embed (fun j => (w.gates s).getD j 0) 14 g.rho h.gateDim
      hc (fun hit => hn (.inr (.inr (.inl hit)))) e i hbound
    rw [hread] at hh
    exact hh (room.gate z hz)
  · exact fun i hi => extractPoint embed w.nzError 8 g.x h.coeffDim hd
      (fun hit => hn (.inr (.inr (.inr (.inl hit))))) e i hi (room.nz i hi)
  · exact fun i hi => extractPoint embed w.negError 8 g.x h.coeffDim hb
      (fun hit => hn (.inr (.inr (.inr (.inr hit))))) e i hi (room.neg i hi)

end Cells

/-- Decoded inputs and committed record cells. -/
structure BlindRecord where
  aHat : Nat → Nat → Nat → Nat
  t1 : Nat → Nat → Nat
  mu : List UInt8
  ctilde : List UInt8
  w : Cells
  z : Nat → Nat → Int
  cells : Nat → Nat → HintCell
  slack : Nat

namespace BlindRecord

variable (r : BlindRecord)

def stream := shake256 r.ctilde (136 * 2)

def hints (row j : Nat) := (r.cells row j).hint

def flagCount := sumRange kRows fun i => sumRange 256 fun j =>
  (r.cells i j).dp + (r.cells i j).dm

private def hintRows (f : HintCell → Int) : List Int :=
  groups kRows fun i => rows 256 fun j => f (r.cells i j)

/-- Four blocks of 1,536 linear identities plus the weight/slack identity. -/
def hintEqs : List Int :=
  r.hintRows (fun c => (c.wp : Int) -
    (2 * (gamma2 : Int) * ((c.w1 : Int) - c.dp + c.dm + 16 * c.op - 16 * c.om) +
      (gamma2 : Int) * c.s + c.L + 1 - gamma2)) ++
  r.hintRows (fun c => ((c.dp + c.dm + c.d0 : Nat) : Int) - 1) ++
  r.hintRows (fun c => (c.s : Int) - ((c.dp + c.a : Nat) : Int)) ++
  r.hintRows (fun c => ((c.s + c.dm + c.b : Nat) : Int) - 1) ++
  [((r.flagCount + r.slack : Nat) : Int) - omega]

theorem hintEqs_length : r.hintEqs.length = 6145 := by
  simp only [hintEqs, hintRows, List.length_append, groups_len, rows_len,
    List.length_cons, List.length_nil]
  decide +kernel

private theorem hintEqs_sound (h : zeros r.hintEqs) :
    (∀ i j, i < kRows → j < 256 → (r.cells i j).Linear) ∧ hintWeight r.hints ≤ omega := by
  simp only [hintEqs, hintRows, zeros_append, zeros_groups, zeros_rows, Int.sub_eq_zero] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have lin : ∀ i j, i < kRows → j < 256 → (r.cells i j).Linear := by
    intro i j hi hj
    have := h2 i hi j hj
    have := h3 i hi j hj
    have := h4 i hi j hj
    exact ⟨h1 i hi j hj, by omega, by omega, by omega⟩
  have eq : hintWeight r.hints = r.flagCount := by
    apply sumRange_ext
    intro i hi
    apply sumRange_ext
    intro j hj
    have := (lin i j hi hj).2.1
    simp only [hints, HintCell.hint, beq_iff_eq]
    split <;> omega
  have hw := h5 _ List.mem_cons_self
  rw [eq]
  exact ⟨lin, by omega⟩

/-- One residue per row and transform coordinate. -/
def nttError (i : Nat) : Int :=
  let row := i / 256
  let j := i % 256
  ((ntt (tab fun k => (r.cells row k).wp)).getD j 0 : Int) -
    wHatCoeff r.aHat (fun s k => (ntt (tab fun l => zModQ (r.z s l))).getD k 0)
      (fun k => (ntt r.w.challenge).getD k 0)
      (fun k => (ntt (tab fun l => r.t1 row l * 2 ^ dBits % q)).getD k 0) row j

def combination (b : List Nat) : Int :=
  sumZ (kRows * 256) fun j => (b.getD j 0 : Int) * r.nttError j

/-- Six independent vectors all hide a nonzero residue. -/
def ModuleMiss (b : Nat → List Nat) : Prop :=
  (∃ j, j < kRows * 256 ∧ r.nttError j % q ≠ 0) ∧
    (∀ rep, rep < 6 → (b rep) ∈ allVecs (kRows * 256) ∧ r.combination (b rep) % q = 0)

/-- At most a 1/q fraction of the candidate vectors per repetition. -/
theorem moduleMiss_bound {b : Nat → List Nat} (h : r.ModuleMiss b) :
    ((allVecs (kRows * 256)).filter fun t => decide (r.combination t % q = 0)).length ≤
      q ^ (kRows * 256 - 1) :=
  lincomb_sound _ _ h.1

/-- Independent repetitions raise the per-vector fraction to the sixth power.
Only the cardinalities enter, so no independence between rows of the record
is required. -/
theorem moduleMiss_six_bound {b : Nat → List Nat} (h : r.ModuleMiss b) :
    ((allVecs (kRows * 256)).filter fun t => decide (r.combination t % q = 0)).length ^ 6 * q ^ 6 ≤
      (allVecs (kRows * 256)).length ^ 6 := by
  rw [← Nat.mul_pow, allVecs_length]
  apply Nat.pow_le_pow_left
  have hb := Nat.mul_le_mul_right q (r.moduleMiss_bound h)
  rw [← Nat.pow_succ, show (kRows * 256 - 1).succ = kRows * 256 by decide] at hb
  exact hb

/-- Six linear combinations after transposing the challenge transform into
the two bit columns. `rest` collects the terms in w' and z. Each quotient
comes from the second commitment. -/
structure ModuleOpening where
  b : Nat → List Nat
  u : Nat → Nat → Int
  weight : Nat → Nat → Int
  rest : Nat → Int
  qc : Nat → Nat

def total (m : ModuleOpening) (rep : Nat) : Int :=
  m.rest rep + sumZ 256 fun i => m.weight rep i * ((r.w.nz i : Int) - 2 * r.w.neg i)

def moduleEqs (m : ModuleOpening) := rows 6 fun rep =>
  r.total m rep - (q : Int) * ((m.qc rep : Int) - 2 ^ 35)

/-- Calibration of the key-dependent linear forms against the drawn vectors.
The right side of `link` is computed on the committed record and need not
vanish. Neither coefficientwise agreement nor a zero combination is assumed. -/
structure Calibrated (m : ModuleOpening) : Prop where
  vectors : ∀ rep, rep < 6 → m.b rep ∈ allVecs (kRows * 256)
  quotient : ∀ rep, rep < 6 → m.qc rep < 2 ^ 36
  room : ∀ rep, rep < 6 → (r.total m rep).natAbs < 2 ^ 57
  weights : ∀ rep, rep < 6 → ∀ i, i < 256 → CongQ (m.weight rep i) (nttT (m.u rep) i)
  link : ∀ rep, rep < 6 →
    CongQ (m.rest rep + sumZ 256 fun j => m.u rep j * (((ntt r.w.challenge).getD j 0 : Nat) : Int))
      (r.combination (m.b rep))

/-- If a residual survives, each accepted quotient supplies an actual
cancelling combination. This locates the exceptional challenge vectors. -/
theorem moduleMiss_of_opened_rows {m : ModuleOpening} {p : Nat} (hp : 2 ^ 57 + q * 2 ^ 35 ≤ p)
    (hlen : r.ctilde.length = 48) (cal : r.Calibrated m) (hw : r.w.ExactCellConstraints r.stream)
    (h : ∀ z ∈ r.moduleEqs m, z % p = 0)
    (hne : ∃ j, j < kRows * 256 ∧ r.nttError j % q ≠ 0) : r.ModuleMiss m.b := by
  refine ⟨hne, ?_⟩
  intro rep hr
  have hslen : 136 ≤ r.stream.length := by
    unfold stream
    rw [shake256_sib r.ctilde hlen]
    simp
  have he := (blindChallengeCell_sound _ hslen r.w hw).2
  have hv := (blindLinearModule_iff _ _ (cal.weights rep hr) r.w he _ p (cal.room rep hr) hp).mp
    ⟨m.qc rep, cal.quotient rep hr, h _ (List.mem_map.mpr ⟨rep, List.mem_range.mpr hr, rfl⟩)⟩
  have hc := (cal.link rep hr).symm.trans hv
  unfold CongQ at hc
  rw [Int.sub_zero] at hc
  exact ⟨cal.vectors rep hr, Int.emod_eq_zero_of_dvd hc⟩

private theorem moduleEqs_sound {m : ModuleOpening} {p : Nat} (hp : 2 ^ 57 + q * 2 ^ 35 ≤ p)
    (hlen : r.ctilde.length = 48) (cal : r.Calibrated m) (hw : r.w.ExactCellConstraints r.stream)
    (h : ∀ z ∈ r.moduleEqs m, z % p = 0) (hn : ¬ r.ModuleMiss m.b) :
    ∀ j, j < kRows * 256 → r.nttError j % q = 0 := by
  intro j hj
  exact Classical.byContradiction fun he =>
    hn (r.moduleMiss_of_opened_rows hp hlen cal hw h ⟨j, hj, he⟩)

private theorem nttError_sound (h : ∀ j, j < kRows * 256 → r.nttError j % q = 0) :
    ∀ i, i < kRows → ∀ j, j < 256 →
      (ntt (tab fun k => (r.cells i k).wp)).getD j 0 =
        wHatCoeff r.aHat (fun s k => (ntt (tab fun l => zModQ (r.z s l))).getD k 0)
          (fun k => (ntt r.w.challenge).getD k 0)
          (fun k => (ntt (tab fun l => r.t1 i l * 2 ^ dBits % q)).getD k 0) i j := by
  intro i hi j hj
  have ht := h (256*i+j) (by omega)
  unfold nttError at ht
  simp only [show (256*i+j) / 256 = i by omega, show (256*i+j) % 256 = j by omega] at ht
  exact CongQ.eq_of_lt (Int.dvd_of_emod_eq_zero ht) (nttUpTo_lt _ 8 j (by decide))
    (Nat.mod_lt _ (by decide))

end BlindRecord

end Projections

variable {F : Type} [LawfulField F]

namespace BlindRecord

/-- The degree-four gate sum-check. The prover message at each round
depends only on the preceding challenges. The four terminal values are
claimed on the A, B, C and D tables, in that order. -/
structure Terminal (F : Type) where
  weight : Nat → F
  table : Nat → Nat → F
  rounds : List F → List F
  point : List F
  claimed : Nat → F

namespace Terminal
variable (t : Terminal F)

def actual (k : Nat) := Twist.mle (t.table k) t.point

def differences : List F :=
  (List.range 4).map fun i => sub (t.actual i) (t.claimed i)

/-- The summand is M · A · B · C − M · D. -/
def terms : List (Twist.Term F) :=
  [(one, [.full t.weight, .full (t.table 0), .full (t.table 1), .full (t.table 2)]),
   (neg one, [.full t.weight, .full (t.table 3)])]

def response (v : Nat → F) : F :=
  let m := Twist.mle t.weight t.point
  mul m (sub (mul (mul (v 0) (v 1)) (v 2)) (v 3))

/-- Nodes 0 through 4 of `eval_deg4`. Each four-element wire message
contains the values at 0, 2, 3 and 4. `scRunNodes` fills in the missing
value at 1 as the current claim minus the first entry, then interpolates. -/
def node : Nat → F
  | 0 => zero
  | 1 => one
  | n + 2 => add one (node (n + 1))

def Accepted : Prop :=
  Twist.NodesDistinct (node (F := F)) 5 ∧ t.point.length = 14 ∧
  Twist.scRunNodes node t.rounds (fun _ => 4) [] zero t.point = some (t.response t.claimed)

def Miss : Prop :=
  zero ≠ Twist.cubeSum t.terms 14 ∧ Twist.NodesDistinct (node (F := F)) 5 ∧
    t.point.length = 14 ∧
    Twist.scRunNodes node t.rounds (fun _ => 4) [] zero t.point = some (Twist.evalMle t.terms t.point)

theorem sumcheck_bound [DecidableEq F] (h : t.Miss) (S : List F) (hs : S.Nodup) :
    ((Twist.tuples S 14).filter (fun rs => decide
      (Twist.scRunNodes node t.rounds (fun _ => 4) [] zero rs = some (Twist.evalMle t.terms rs)))).length *
      S.length ≤ 56 * S.length ^ 14 := by
  have hv : Twist.TermsValid t.terms := by
    intro u hu f hf
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    · rcases hf with rfl | rfl | rfl | rfl <;> exact Twist.Factor.full_valid _
    · rcases hf with rfl | rfl <;> exact Twist.Factor.full_valid _
  have hd : ∀ u ∈ t.terms, ∀ i, Twist.termDeg u i ≤ 4 := by
    intro u hu i
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp [Twist.termDeg, Twist.Factor.full]
  exact Twist.sumcheck_sound_terms_nodes S hs node rfl rfl 14 t.terms hv (fun _ => 4)
    (fun _ => h.2.1) hd t.rounds zero h.1

theorem authenticated (h : t.Accepted)
    (eq : ∀ k, k < 4 → t.actual k = t.claimed k) (no : ¬ t.Miss) :
    Twist.cubeSum t.terms 14 = zero := by
  have hv : t.response t.claimed = Twist.evalMle t.terms t.point := by
    unfold response
    rw [← eq 0 (by decide), ← eq 1 (by decide), ← eq 2 (by decide), ← eq 3 (by decide)]
    simp only [terms, actual, Twist.evalMle, Twist.prodMle, Twist.Factor.full, mul_one,
      neg_mul, one_mul, add_zero, left_distrib, mul_neg, sub_eq_add_neg, mul_assoc]
  exact Classical.byContradiction fun he =>
    no ⟨Ne.symm he, h.1, h.2.1, h.2.2.trans (congrArg some hv)⟩

end Terminal

variable (r : BlindRecord) (m : ModuleOpening) (embed : Int → F) (g : GateCoins F) (t : Terminal F)

/-- The difference of the main and quotient opening expressions after
cancelling the bound hash lift, in order of increasing powers of alpha. -/
def coefficients : List F :=
  (r.hintEqs ++ r.moduleEqs m ++ r.w.linear r.stream).map embed ++ t.differences

theorem coefficients_length : (r.coefficients m embed t).length = 6756 := by
  simp only [coefficients, List.length_append, List.length_map, hintEqs_length,
    moduleEqs, rows_len, Cells.linear_length, Terminal.differences, List.length_range]

/-- Facts about the decoded commitment, allowed integer ranges and the
public key. The gate calibration states what the table sum computes,
including when it is nonzero. No individual linear identities are included. -/
structure OpeningContext (p : Nat) : Prop where
  large : 2 ^ 57 + q * 2 ^ 35 ≤ p
  reduce : ∀ z, embed z = zero → z % p = 0
  calibrated : r.Calibrated m
  gateRoom : r.w.Room r.stream p
  linearRoom : ∀ z ∈ r.hintEqs ++ r.w.linear r.stream, z.natAbs < p
  bits : r.w.BitRanges
  zBound : ∀ i j, i < lCols → j < 256 → (r.z i j).natAbs ≤ gamma1 - beta - 1
  hintRanges : ∀ i j, i < kRows → j < 256 → (r.cells i j).Ranges
  length : r.ctilde.length = 48
  hash : shake256 (r.mu ++ w1Encode fun i j => (r.cells i j).w1) 48 = r.ctilde
  rhoLength : g.rho.length = 14
  pointLength : g.x.length = 8
  gateTableSum : Twist.cubeSum t.terms 14 =
    add (add (r.w.gateSum r.stream embed g) (mul g.nz (r.w.nzSum embed g)))
      (mul g.neg (r.w.negSum embed g))

/-- The semantic equality certified by the two bound linear openings. -/
def CombinedOpening (α : F) : Prop := UniPoly.evalCoeffs (r.coefficients m embed t) α = zero

/-- The main and quotient forms side by side. The hash lift is handled
separately. The main form includes the public offsets and the Dovetail
right-hand sides. The quotient form only reads the six raw committed
quotient words, in their corresponding slots. -/
def openingPairs : List (F × F) :=
  (r.hintEqs.map fun z => (embed z, zero)) ++
    ((List.range 6).map fun i =>
      (embed (r.total m i + (q : Int) * 2 ^ 35), embed ((q : Int) * m.qc i))) ++
    ((r.w.linear r.stream).map fun z => (embed z, zero)) ++
    (t.differences.map fun d => (d, zero))

private theorem eval_pairs (xs : List (F × F)) (α : F) :
    UniPoly.evalCoeffs (xs.map fun p => sub p.1 p.2) α =
      sub (UniPoly.evalCoeffs (xs.map Prod.fst) α) (UniPoly.evalCoeffs (xs.map Prod.snd) α) := by
  induction xs with
  | nil => exact (sub_self _).symm
  | cons p ps ih =>
    simp only [List.map_cons, UniPoly.evalCoeffs, ih, mul_sub, add_sub_sub_comm]

theorem openingPairs_difference (hs : ∀ a b, embed (a - b) = sub (embed a) (embed b)) :
    ((r.openingPairs m embed t).map fun p => sub p.1 p.2) = r.coefficients m embed t := by
  have eq (i : Nat) : sub (embed (r.total m i + (q : Int) * 2 ^ 35)) (embed ((q : Int) * m.qc i)) =
      embed (r.total m i - (q : Int) * ((m.qc i : Int) - 2 ^ 35)) := by
    rw [← hs, Int.mul_sub]
    congr 1
    omega
  simp only [openingPairs, coefficients, moduleEqs, rows, List.map_append, List.map_map,
    Function.comp_def, sub_zero, eq, List.map_id_fun', id_eq]

/-- Equality of the independent opening answers after the hash check.
The quotient answer enters the main verifier's right-hand side. -/
theorem combinedOpening_of_bound_forms (hs : ∀ a b, embed (a - b) = sub (embed a) (embed b))
    (α lift expected qValue : F)
    (hLift : lift = expected)
    (hQ : UniPoly.evalCoeffs ((r.openingPairs m embed t).map Prod.snd) α = qValue)
    (hMain : add lift (UniPoly.evalCoeffs ((r.openingPairs m embed t).map Prod.fst) α) =
      add expected qValue) :
    r.CombinedOpening m embed t α := by
  rw [hLift] at hMain
  unfold CombinedOpening
  rw [← r.openingPairs_difference m embed t hs, eval_pairs, hQ, add_left_cancel hMain, sub_self]

def Collision (α : F) : Prop :=
  PowerMiss (r.coefficients m embed t) α ∨ r.w.Miss r.stream embed g ∨ r.ModuleMiss m.b ∨ t.Miss

theorem alpha_bound [DecidableEq F] {α : F} (h : PowerMiss (r.coefficients m embed t) α)
    (S : List F) (hs : S.Nodup) :
    (S.filter fun a => decide (UniPoly.evalCoeffs (r.coefficients m embed t) a = zero)).length ≤ 6755 :=
  by simpa only [coefficients_length] using powerMiss_bound h S hs

private theorem small_zero {p : Nat} (red : ∀ z, embed z = zero → z % p = 0)
    (z : Int) (hz : z.natAbs < p) (he : embed z = zero) : z = 0 := by
  have hd : (p : Int) ∣ z := Int.dvd_of_emod_eq_zero (red z he)
  have hn := Int.ofNat_dvd_left.mp hd
  by_cases h : z.natAbs = 0
  · omega
  · have := Nat.le_of_dvd (by omega) hn
    omega

/-- The batching step authenticates the four evaluations and recovers all
the integer rows. This result deliberately exposes the sampled gate test. -/
theorem unpackOpening {p : Nat} (ctx : r.OpeningContext m embed g t p) {α : F}
    (sc : t.Accepted) (no : ¬ t.Miss)
    (h : r.CombinedOpening m embed t α) (hn : ¬ PowerMiss (r.coefficients m embed t) α) :
    r.w.Ok r.stream embed g ∧
      (∀ z ∈ r.hintEqs, z = 0) ∧
      (∀ z ∈ r.w.linear r.stream, z = 0) ∧
      (∀ z ∈ r.moduleEqs m, z % p = 0) := by
  have all : ∀ c ∈ r.coefficients m embed t, c = zero :=
    fun c hc => Classical.byContradiction fun ne => hn ⟨⟨c, hc, ne⟩, h⟩
  have lin : ∀ z ∈ r.hintEqs ++ r.moduleEqs m ++ r.w.linear r.stream, embed z = zero :=
    fun z hz => all _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
  have term : ∀ i, i < 4 → t.actual i = t.claimed i :=
    fun i hi => eq_of_sub_eq_zero
      (all _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  refine ⟨⟨ctx.bits, ctx.rhoLength, ctx.pointLength, ctx.gateTableSum.symm.trans (t.authenticated sc term no)⟩, ?_, ?_, ?_⟩
  · exact fun z hz => small_zero embed ctx.reduce z (ctx.linearRoom z (List.mem_append_left _ hz))
      (lin z (List.mem_append_left _ (List.mem_append_left _ hz)))
  · exact fun z hz => small_zero embed ctx.reduce z (ctx.linearRoom z (List.mem_append_right _ hz))
      (lin z (List.mem_append_right _ hz))
  · exact fun z hz => ctx.reduce z (lin z (List.mem_append_left _ (List.mem_append_right _ hz)))

end BlindRecord

/-- A single accepted combined opening implies decoded verification or an
explicit cancellation. `BlindRecord.alpha_bound`, `powerMiss_bound` (degree
one for each gamma), `pointMiss_bound` (14 or 8 variables), `BlindRecord.Terminal.sumcheck_bound` (56),
and `BlindRecord.moduleMiss_bound` give the separate counts. -/
theorem blind_record_sound (r : BlindRecord) (m : BlindRecord.ModuleOpening)
    (embed : Int → F) (g : GateCoins F) (t : BlindRecord.Terminal F) {p : Nat}
    (ctx : r.OpeningContext m embed g t p) (sc : t.Accepted) {α : F}
    (h : r.CombinedOpening m embed t α) :
    verifyDecoded 2 r.aHat r.t1 r.mu r.ctilde r.z r.hints = true ∨ r.Collision m embed g t α := by
  by_cases miss : r.Collision m embed g t α
  · exact .inr miss
  obtain ⟨hg, hh, hl, hm⟩ := r.unpackOpening m embed g t ctx sc
    (fun e => miss (.inr (.inr (.inr e)))) h (fun e => miss (.inl e))
  have hw := r.w.exact_of_ok r.stream embed g (BlindRecord.small_zero embed ctx.reduce)
    ctx.gateRoom hl hg (fun e => miss (.inr (.inl e)))
  obtain ⟨linear, weight⟩ := r.hintEqs_sound hh
  have hv := r.moduleEqs_sound ctx.large ctx.length ctx.calibrated hw hm
    (fun e => miss (.inr (.inr (.inl e))))
  exact .inl (verifyDecoded_of_exact_record r.aHat r.t1 r.mu r.ctilde r.w r.z r.cells hw
    ctx.zBound (fun i j hi hj => ⟨ctx.hintRanges i j hi hj, linear i j hi hj⟩)
    (r.nttError_sound hv) weight ctx.length ctx.hash)

/-- Verification from the two individual linear opening answers, given
the matching hash lift and calibration of the public linear forms. -/
theorem blind_bound_forms_sound (r : BlindRecord) (m : BlindRecord.ModuleOpening)
    (embed : Int → F) (g : GateCoins F) (t : BlindRecord.Terminal F) {p : Nat}
    (ctx : r.OpeningContext m embed g t p) (sc : t.Accepted)
    (hs : ∀ a b, embed (a - b) = sub (embed a) (embed b))
    (α lift expected qValue : F)
    (hLift : lift = expected)
    (hQ : UniPoly.evalCoeffs ((r.openingPairs m embed t).map Prod.snd) α = qValue)
    (hMain : add lift (UniPoly.evalCoeffs ((r.openingPairs m embed t).map Prod.fst) α) =
      add expected qValue) :
    verifyDecoded 2 r.aHat r.t1 r.mu r.ctilde r.z r.hints = true ∨ r.Collision m embed g t α :=
  blind_record_sound r m embed g t ctx sc
    (r.combinedOpening_of_bound_forms m embed t hs α lift expected qValue hLift hQ hMain)

#assert_std_axioms blind_bound_forms_sound

/-- The collision alternative is necessary. A changed pair of linear rows
can agree at one alpha, but the very same pair fails at zero. -/
#tooth tooth_blind_linear_cancel :
    PowerMiss ([1, -1] : List Int) 1 ∧
    UniPoly.evalCoeffs ([1, -1] : List Int) 0 ≠ zero :=
  ⟨⟨⟨1, List.mem_cons_self, by decide⟩, by decide⟩, by decide⟩

#assert_std_axioms Cells.linear_length Cells.gates_length Cells.exact_of_ok
  powerMiss_bound pointMiss_bound BlindRecord.hintEqs_length BlindRecord.coefficients_length
  BlindRecord.moduleMiss_bound BlindRecord.moduleMiss_six_bound BlindRecord.alpha_bound BlindRecord.unpackOpening
  BlindRecord.Terminal.sumcheck_bound BlindRecord.Terminal.authenticated
  blind_record_sound tooth_blind_linear_cancel

/-- The embedding used by the Ext5 verifier. The integer-lift margin covers
the entire signed 36-bit quotient range. -/
def liftExt5 (z : Int) : Ext5 :=
  ⟨Fp61.ofNat (z % (p61 : Int)).toNat, zero, zero, zero, zero⟩

/-- The five interpolation nodes of the shipped verifier are distinct. -/
theorem ext5_gate_nodes :
    Twist.NodesDistinct (BlindRecord.Terminal.node (F := Ext5)) 5 ∧
      ∀ i : Fin 5, BlindRecord.Terminal.node (F := Ext5) i.val = liftExt5 i.val := by
  have h : ∀ i j : Fin 5, BlindRecord.Terminal.node (F := Ext5) i.val =
      BlindRecord.Terminal.node (F := Ext5) j.val → i.val = j.val := by decide +kernel
  exact ⟨fun i j hi hj => h ⟨i, hi⟩ ⟨j, hj⟩, by decide +kernel⟩

theorem liftExt5_spec :
    2 ^ 57 + q * 2 ^ 35 ≤ p61 ∧ ∀ z : Int, liftExt5 z = zero → z % (p61 : Int) = 0 := by
  refine ⟨by decide, ?_⟩
  intro z h
  have h0 := Int.emod_nonneg z (show (p61 : Int) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos z (show (0 : Int) < p61 by decide)
  have hh : (z % (p61 : Int)).toNat % p61 = 0 := congrArg (fun a : Ext5 => a.c0.val) h
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  omega

/-- A one-bit mutation at the first coefficient is visible at the all-zero
point. With zero nz weight its contribution vanishes, while weight one makes
it nonzero. -/
#tooth tooth_blind_nz_mutation :
    ∀ w : Cells, w.nz 0 = 0 → w.nzError 0 = 0 →
      let bad := { w with nz := fun i => if i = 0 then 1 else w.nz i }
      let x : List Ext5 := (List.replicate 8 false).map Twist.bitVal
      let d := Twist.mle (bad.nzTable liftExt5) x
      mul zero d = zero ∧ mul one d ≠ zero := by
  intro w h0 he bad x d
  refine ⟨zero_mul _, ?_⟩
  have hd : bad.nzError 0 = -1 := by
    unfold Cells.nzError at he ⊢
    simp only [bad, ↓reduceIte]
    omega
  have hi : Twist.bitIndex (List.replicate 8 false) = 0 := by decide
  unfold d x
  rw [one_mul, Twist.mle_bits, hi, Cells.nzTable, hd]
  intro h
  have := liftExt5_spec.2 _ h
  exact absurd this (by decide)

#assert_std_axioms liftExt5_spec ext5_gate_nodes tooth_blind_nz_mutation

/-- Flipping an unset, correctly encoded coefficient makes the actual gate
predicate fail at the Boolean origin whenever its mixing scalar is nonzero. -/
#tooth tooth_blind_sampled_rejection :
    ∀ (s : List UInt8) (w : Cells) (rho : List Ext5) (a b : Ext5),
      let g : GateCoins Ext5 := ⟨rho, (List.replicate 8 false).map Twist.bitVal, a, b⟩
      let bad := { w with nz := fun i => if i = 0 then 1 else w.nz i }
      w.nz 0 = 0 → w.nzError 0 = 0 → a ≠ zero →
      w.Ok s liftExt5 g → ¬ bad.Ok s liftExt5 g := by
  intro s w rho a b g bad h0 he ha ok fail
  have same : add (w.gateSum s liftExt5 g) (mul a (w.nzSum liftExt5 g)) =
      add (w.gateSum s liftExt5 g) (mul a (bad.nzSum liftExt5 g)) :=
    add_right_cancel (ok.weighted.trans fail.weighted.symm)
  have eq := LawfulIntegralDomain.mul_left_cancel ha (add_left_cancel same)
  have hn : w.nzSum liftExt5 g = zero := by
    change Twist.mle (w.nzTable liftExt5) ((List.replicate 8 false).map Twist.bitVal) = zero
    rw [Twist.mle_bits, show Twist.bitIndex (List.replicate 8 false) = 0 by decide, Cells.nzTable, he]
    rfl
  have visible : mul one (bad.nzSum liftExt5 g) ≠ zero := (tooth_blind_nz_mutation w h0 he).2
  exact visible ((one_mul _).trans (eq.symm.trans hn))

namespace BlindRecord.Terminal

/-- A zero gate table, with just the terminal claim on D parameterized. -/
private def sample (d : Ext5) : Terminal Ext5 where
  weight := fun _ => one
  table := fun _ _ => zero
  rounds := fun _ => [zero, zero, zero, zero]
  point := (List.replicate 14 false).map Twist.bitVal
  claimed := fun i => if i = 3 then d else zero

private theorem zero_rounds (n : Nat) (pref : List Ext5) :
    Twist.scRunNodes node (sample zero).rounds (fun _ => 4) pref zero
      ((List.replicate n false).map Twist.bitVal) = some zero := by
  induction n generalizing pref with
  | zero => rfl
  | succ n ih =>
    let msg : List Ext5 := [zero, zero, zero, zero]
    have step : Twist.nodeNext node zero msg zero = (zero : Ext5) :=
      Twist.interpAt_node node (Twist.decodeRound zero msg) 5 ext5_gate_nodes.1 0 (by decide)
    change Twist.scRunNodes node (sample zero).rounds (fun _ => 4) (pref ++ [zero])
      (Twist.nodeNext node zero msg zero) ((List.replicate n false).map Twist.bitVal) = some zero
    rw [step]
    exact ih _

/-- A complete 14-round gate transcript passes. Changing just the last
claimed evaluation from zero to one forces rejection. -/
#tooth tooth_blind_terminal :
    (sample zero).Accepted ∧ ¬ (sample one).Accepted := by
  have resp (d : Ext5) : (sample d).response (sample d).claimed = sub zero d := by
    simp only [response, sample, Twist.mle_bits]
    change mul one (sub (mul (mul zero zero) zero) d) = _
    rw [one_mul, zero_mul, zero_mul]
  constructor
  · refine ⟨ext5_gate_nodes.1, rfl, ?_⟩
    rw [resp, sub_self]
    exact zero_rounds 14 []
  · intro h
    have hh := h.2.2
    rw [resp] at hh
    have he : (zero : Ext5) = sub zero one := Option.some.inj ((zero_rounds 14 []).symm.trans hh)
    have hc := congrArg (fun x : Ext5 => add x one) he
    rw [zero_add, sub_add_cancel] at hc
    exact LawfulIntegralDomain.zero_ne_one hc.symm

/-- An error at a single nonzero Boolean index of D. -/
private def spike (j : Nat) (d : Ext5) : Terminal Ext5 :=
  { sample zero with table := fun k i => if k = 3 ∧ i = j then d else zero }

/-- The transcript of the zero table passes on a table with any single
nonzero D error away from index zero when all 14 challenges are zero.
Both the point-collision event and the false-sum event occur. -/
#tooth tooth_blind_spike :
    ∀ j d, 0 < j → j < 2^14 → d ≠ zero →
      (spike j d).Accepted ∧
      PointMiss ((spike j d).table 3) 14 (spike j d).point ∧
      (spike j d).Miss := by
  intro j d hj hj' hd
  have hpoint : Twist.bitIndex (List.replicate 14 false) = 0 := by decide
  have he (k : Nat) : Twist.mle ((spike j d).table k) (spike j d).point = zero := by
    change Twist.mle (fun i => if k = 3 ∧ i = j then d else zero)
      ((List.replicate 14 false).map Twist.bitVal) = zero
    rw [Twist.mle_bits, hpoint, ite_eq_right (fun h => (Nat.ne_of_gt hj) h.2.symm)]
  have hu (i : Nat) : Twist.evalTerms (spike j d).terms i =
      neg (if i = j then d else zero) := by
    simp [Twist.evalTerms, Twist.prodAt, terms, Twist.Factor.full, spike, sample,
      zero_mul, mul_one, zero_add, add_zero, neg_mul, one_mul]
  have hs : Twist.cubeSum (spike j d).terms 14 = neg d := by
    unfold Twist.cubeSum
    rw [Twist.sumTo_single _ hj' (fun i _ hij => by rw [hu, ite_eq_right hij, neg_zero]), hu,
      ite_eq_left rfl]
  have hbad : zero ≠ Twist.cubeSum (spike j d).terms 14 := by
    rw [hs]
    intro h
    have e := congrArg (neg (R := Ext5)) h
    rw [neg_zero, neg_neg] at e
    exact hd e.symm
  have eval : Twist.evalMle (spike j d).terms (spike j d).point = zero := by
    simp only [terms, Twist.evalMle, Twist.prodMle, Twist.Factor.full, he, zero_mul,
      mul_zero, add_zero]
  refine ⟨tooth_blind_terminal.1, ⟨⟨j, hj', ?_⟩, rfl, he 3⟩,
    ⟨hbad, ext5_gate_nodes.1, rfl, ?_⟩⟩
  · simpa [spike] using hd
  · rw [eval]
    exact zero_rounds 14 []

end BlindRecord.Terminal

#assert_std_axioms BlindRecord.Terminal.tooth_blind_spike BlindRecord.moduleMiss_of_opened_rows
  BlindRecord.openingPairs_difference BlindRecord.combinedOpening_of_bound_forms
#assert_std_axioms tooth_blind_sampled_rejection BlindRecord.Terminal.tooth_blind_terminal

#assert_std_axioms sampleInBall_eq_sibOf trace_sound core_sound blindChallengeCell_sound
  blindChallenge_weight sampleInBall_of_cells verifyDecoded_of_exact_record ntt_transpose coef_cong
  blindLinearModule_iff

end Dsig.Emit.MlDsa.Dovetail.Blind
