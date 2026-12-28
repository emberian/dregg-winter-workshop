-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Opening
import SolanaLift.LastProof.OracleDecode
import SolanaLift.LastProof.Machine
import SolanaLift.LastProof.Cuts
import Dsig.Piop.SpanRlc
import Dsig.Piop.TwistClosedForms
import Dsig.Spine.OpeningJohnson
import Dsig.BinField.Algebra
import Dsig.Tactics.FieldAlg
import Dsig.Tooth

/-!
# The last proof's opening is sound round by round, from one cited statement

Proves `SolanaLift.LastProof.Opening.OpeningSound` for every supported plan (`plans` and `MultiPlan`) over
`Ext = F_p[X]/(X^6 - 31)`, from mutual correlated agreement of one line of interleaved Reed-Solomon words
at each round's code. The cited premise is `DktLineMca` (ePrint 2026/2056, Theorem 5.12 with
Corollary 7.7 of the September 2026 version). `plans_dkt_count_le` and `lineMca_of_dkt`
reduce the working bound `InterleavedLineMca` to the exact count.

The proof uses the field structure on the sextic extension, the order of
the emitted roots and the correspondence between multilinear tables and
univariate coefficients. `exists_interleaved_list` proves the list size
bound at the integer Johnson threshold. `interleaved_lift_fold` lifts
agreement on a given set of positions back through the folds under
`InterleavedGoodFold`. The round invariant accounts for the fold, query,
out-of-domain and batching errors in `Opening.PhaseBound`. The unique
decoding lemmas concern lists only.

The conclusion is about public coins. It makes no probability claim
for a hash computed in a machine execution.
-/

namespace SolanaLift.LastProof.OpeningRbr

open SolanaLift.LastProof SolanaLift.LastProof.Opening
open Dsig.LastProof.Ext (Ext p_prime irreducible_m6 natToRing_inj)
open Dsig.LastProof (wsum)
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.SpanRlc Dsig.BinField
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. `Ext` is a `LawfulField`, and `OracleView.roots D` has distinct `2^D` powers -/

noncomputable def extInv (a : Ext) : Ext :=
  if a = zero then zero else powBin a (Opening.alphabet.length - 2)

/-- `E = F_p[X]/(X^6 - 31)` is genuinely a `LawfulField` of cardinality `p^6`:
`Dsig.LastProof.Ext.irreducible_m6` gives `LawfulIntegralDomain Ext`, and `Opening.alphabet`
enumerates all `p^6` elements without repetition. -/
noncomputable instance instLawfulFieldExt : LawfulField Ext where
  toLawfulIntegralDomain := Dsig.LastProof.Ext.instLawfulIntegralDomain
  inv := extInv
  inv_zero := by simp [extInv]
  mul_inv_cancel := (fieldOfFinite Opening.alphabet Opening.alphabet_nodup Opening.mem_alphabet
    extInv (by simp [extInv]) (fun a ha => by
      simp only [extInv, ha, ↓reduceIte]
      exact powBin_eq a _)).mul_inv_cancel

/-- Distinctness of the first `n` powers of `w`. -/
def PtsInj {E : Type} [LawfulIntegralDomain E] (w : E) (n : Nat) : Prop :=
  ∀ x y, x < n → y < n → ringPow w x = ringPow w y → x = y

/-- `OracleView.roots D` is a primitive `2^D`-th root of unity in `Ext`: its first `2^D` powers
are pairwise distinct for all `D ≤ 27`. -/
theorem roots_ptsInj (D : Nat) (hD : D ≤ 27) :
    PtsInj (OracleView.roots D) (2 ^ D) := by
  have hemit := emitted_root D hD
  have hord := hemit.2
  have hroot : OracleView.roots D = natToRing (root D) := rfl
  have key : ∀ a b, a < b → b < 2 ^ D →
      ringPow (OracleView.roots D) a = ringPow (OracleView.roots D) b → False := by
    intro a b hab hb heq
    rw [hroot, ← StepsShift.natToRing_pow, ← StepsShift.natToRing_pow,
      ← StepsShift.natToRing_mod (root D ^ a),
      ← StepsShift.natToRing_mod (root D ^ b)] at heq
    have hpPos : 0 < prime := by decide
    have hmod : root D ^ a % prime = root D ^ b % prime :=
      natToRing_inj _ _ (Nat.mod_lt _ hpPos) (Nat.mod_lt _ hpPos) heq
    have hpow : root D ^ (2 ^ D) % prime = 1 :=
      (hord (2 ^ D)).mpr (Nat.dvd_refl _)
    have hmul : root D ^ (2 ^ D - a + b) % prime = 1 := by
      have e2 : 2 ^ D - a + a = 2 ^ D := by omega
      calc root D ^ (2 ^ D - a + b) % prime
          = (root D ^ (2 ^ D - a) * root D ^ b) % prime := by
              rw [Nat.pow_add]
        _ = (root D ^ (2 ^ D - a) % prime * (root D ^ b % prime)) % prime :=
              Nat.mul_mod _ _ _
        _ = (root D ^ (2 ^ D - a) % prime * (root D ^ a % prime)) % prime := by
              rw [hmod]
        _ = (root D ^ (2 ^ D - a) * root D ^ a) % prime :=
              (Nat.mul_mod _ _ _).symm
        _ = root D ^ (2 ^ D) % prime := by rw [← Nat.pow_add, e2]
        _ = 1 := hpow
    have hdvd : 2 ^ D ∣ (2 ^ D - a + b) := (hord _).mp hmul
    have hsplit : 2 ^ D - a + b = 2 ^ D + (b - a) := by omega
    rw [hsplit] at hdvd
    have hdvd' : 2 ^ D ∣ (b - a) := (Nat.dvd_add_right (Nat.dvd_refl _)).mp hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd'
    omega
  intro x y hx hy heq
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact (key x y h hy heq).elim
  · exact h
  · exact (key y x h hx heq.symm).elim

/-! ## 2. Multilinear–univariate exact correspondence -/

section Algebra

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

omit [DecidableEq E] in
private theorem length_powPt (y : E) : ∀ d, (powPt y d).length = d
  | 0 => rfl
  | d + 1 => by simp [powPt, length_powPt]

omit [DecidableEq E] in
private theorem mle_scale_left (c : E) : ∀ (rs : List E) (v : Nat → E),
    mle (fun j => CommRingOps.mul c (v j)) rs = CommRingOps.mul c (mle v rs)
  | [], _ => rfl
  | r :: rs, v => by
    show mle (foldLow (fun j => CommRingOps.mul c (v j)) r) rs = CommRingOps.mul c (mle (foldLow v r) rs)
    have hfl : foldLow (fun j => CommRingOps.mul c (v j)) r = fun j => CommRingOps.mul c (foldLow v r j) := by
      funext j; unfold foldLow; dsimp only; field_alg
    rw [hfl, mle_scale_left c rs]

omit [DecidableEq E] in
private theorem sub_add_cancel_left (a b : E) : CommRingOps.sub (add a b) a = b := by
  field_alg

private theorem nodup_sub_len_le {α : Type} [DecidableEq α] : ∀ (L₁ L₂ : List α),
    L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L₁, L₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ L₁, x ∈ L₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => hnd.1 (by rw [← he]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_sub_len_le L₁ (L₂.erase a) hnd.2 hsub'
    have hlen : (L₂.erase a).length = L₂.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < L₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

omit [DecidableEq E] in
theorem ringPow_add (w : E) (a b : Nat) : ringPow w (a + b) = CommRingOps.mul (ringPow w a) (ringPow w b) := by
  induction a with
  | zero => simp [ringPow, one_mul]
  | succ a ih => simp [ringPow, Nat.succ_add, ih, mul_assoc]

omit [DecidableEq E] in
theorem ringPow_sq (w : E) (j : Nat) : ringPow (CommRingOps.mul w w) j = CommRingOps.mul (ringPow w j) (ringPow w j) := by
  induction j with
  | zero => simp [ringPow, mul_one]
  | succ j ih =>
    simp only [ringPow, ih]
    field_alg

omit [DecidableEq E] in
theorem ringPow_two_mul (w : E) (j : Nat) : ringPow w (2 * j) = ringPow (CommRingOps.mul w w) j := by
  rw [Nat.two_mul, ringPow_add, ringPow_sq]

/-- Interleave two lists of equal length: even indices from `a`, odd from `b`. -/
def interleave2 : List E → List E → List E
  | a :: as, b :: bs => a :: b :: interleave2 as bs
  | _, _ => []

omit [LawfulIntegralDomain E] [DecidableEq E] in
theorem length_interleave2 : ∀ (as bs : List E), as.length = bs.length →
    (interleave2 as bs).length = 2 * as.length
  | [], [], _ => by simp [interleave2]
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [interleave2, List.length_cons, length_interleave2 as bs h]
    omega

omit [DecidableEq E] in
theorem evalCoeffs_interleave2 : ∀ (as bs : List E), as.length = bs.length → ∀ y : E,
    UniPoly.evalCoeffs (interleave2 as bs) y =
      add (UniPoly.evalCoeffs as (CommRingOps.mul y y)) (CommRingOps.mul y (UniPoly.evalCoeffs bs (CommRingOps.mul y y)))
  | [], [], _, y => by simp [interleave2, UniPoly.evalCoeffs, mul_zero, add_zero]
  | a :: as, b :: bs, h, y => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := evalCoeffs_interleave2 as bs h y
    simp only [interleave2, UniPoly.evalCoeffs, ih]
    field_alg

/-- The `2^d` univariate monomial coefficients of the `d`-variable multilinear polynomial
with hypercube evaluations `g`, so that `evalCoeffs (monoCoeffs d g) y = mle g (powPt y d)`. -/
def monoCoeffs : Nat → (Nat → E) → List E
  | 0, g => [g 0]
  | d + 1, g =>
    interleave2 (monoCoeffs d (fun j => g (2 * j)))
      (monoCoeffs d (fun j => CommRingOps.sub (g (2 * j + 1)) (g (2 * j))))

omit [DecidableEq E] in
theorem length_monoCoeffs : ∀ (d : Nat) (g : Nat → E), (monoCoeffs d g).length = 2 ^ d
  | 0, _ => rfl
  | d + 1, g => by
    unfold monoCoeffs
    rw [length_interleave2 _ _ (by rw [length_monoCoeffs, length_monoCoeffs]),
      length_monoCoeffs, Nat.pow_succ, Nat.mul_comm]

omit [DecidableEq E] in
theorem evalCoeffs_monoCoeffs_eq_mle : ∀ (d : Nat) (g : Nat → E) (y : E),
    UniPoly.evalCoeffs (monoCoeffs d g) y = mle g (powPt y d)
  | 0, g, y => by
    simp [monoCoeffs, powPt, mle, foldAll, UniPoly.evalCoeffs, mul_zero, add_zero]
  | d + 1, g, y => by
    unfold monoCoeffs powPt
    rw [evalCoeffs_interleave2 _ _ (by rw [length_monoCoeffs, length_monoCoeffs]),
      evalCoeffs_monoCoeffs_eq_mle d, evalCoeffs_monoCoeffs_eq_mle d]
    show add (mle (fun j => g (2 * j)) (powPt (CommRingOps.mul y y) d))
        (CommRingOps.mul y (mle (fun j => CommRingOps.sub (g (2 * j + 1)) (g (2 * j))) (powPt (CommRingOps.mul y y) d))) =
      mle (foldLow g y) (powPt (CommRingOps.mul y y) d)
    rw [← mle_scale_left, ← mle_add]
    rfl

omit [DecidableEq E] in
theorem monoCoeffs_congr : ∀ (d : Nat) {g₁ g₂ : Nat → E},
    (∀ j, j < 2 ^ d → g₁ j = g₂ j) → monoCoeffs d g₁ = monoCoeffs d g₂
  | 0, _, _, h => by simp [monoCoeffs, h 0 (by decide)]
  | d + 1, g₁, g₂, h => by
    unfold monoCoeffs
    have h0 : ∀ j, j < 2 ^ d → g₁ (2 * j) = g₂ (2 * j) := fun j hj =>
      h (2 * j) (by rw [Nat.pow_succ]; omega)
    have h1 : ∀ j, j < 2 ^ d → CommRingOps.sub (g₁ (2 * j + 1)) (g₁ (2 * j)) = CommRingOps.sub (g₂ (2 * j + 1)) (g₂ (2 * j)) :=
      fun j hj => by rw [h (2 * j + 1) (by rw [Nat.pow_succ]; omega), h0 j hj]
    rw [monoCoeffs_congr d h0, monoCoeffs_congr d h1]

omit [DecidableEq E] in
theorem mono_powPt : ∀ (d : Nat) (y : E) (j : Nat), j < 2 ^ d →
    mono (powPt y d) j = ringPow y j
  | 0, y, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this; rfl
  | d + 1, y, j, hj => by
    have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    simp only [powPt, mono, mono_powPt d (CommRingOps.mul y y) (j / 2) hj2, ← ringPow_two_mul]
    by_cases hodd : j % 2 = 1
    · rw [ite_eq_left hodd]
      have e : j = 2 * (j / 2) + 1 := by omega
      calc CommRingOps.mul y (ringPow y (2 * (j / 2)))
          = ringPow y (2 * (j / 2) + 1) := rfl
        _ = ringPow y j := congrArg (ringPow y) e.symm
    · rw [ite_eq_right hodd, one_mul]
      have e : 2 * (j / 2) = j := by omega
      rw [e]

omit [DecidableEq E] in
theorem evalCoeffs_eq_sumTo : ∀ (cs : List E) (y : E),
    UniPoly.evalCoeffs cs y = sumTo (fun j => CommRingOps.mul (cs.getD j zero) (ringPow y j)) cs.length
  | [], _ => rfl
  | c :: cs, y => by
    have split : ∀ (f : Nat → E) (n : Nat),
        sumTo f (n + 1) = add (f 0) (sumTo (fun j => f (j + 1)) n) := by
      intro f n
      induction n with
      | zero => simp [sumTo, zero_add, add_zero]
      | succ n ih =>
        show add (sumTo f (n + 1)) (f (n + 1)) = add (f 0) (add (sumTo (fun j => f (j + 1)) n) (f (n + 1)))
        rw [ih, add_assoc]
    simp only [UniPoly.evalCoeffs]
    rw [List.length_cons, split, evalCoeffs_eq_sumTo cs y]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ringPow, mul_one]
    congr 1
    have hmul : ∀ (n : Nat) (g : Nat → E),
        CommRingOps.mul y (sumTo g n) = sumTo (fun j => CommRingOps.mul y (g j)) n := by
      intro n g
      induction n with
      | zero => simp [sumTo, mul_zero]
      | succ n ih =>
        show CommRingOps.mul y (add (sumTo g n) (g n)) = add (sumTo (fun j => CommRingOps.mul y (g j)) n) (CommRingOps.mul y (g n))
        rw [left_distrib, ih]
    rw [hmul]
    apply sumTo_congr
    intro j _
    field_alg

/-- The `d`-bit little-endian Boolean vector of `b`. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, b => (b % 2 == 1) :: bitsOf d (b / 2)

theorem length_bitsOf : ∀ d b, (bitsOf d b).length = d
  | 0, _ => rfl
  | d + 1, b => by simp [bitsOf, length_bitsOf]

theorem bitIndex_bitsOf : ∀ d b, b < 2 ^ d → bitIndex (bitsOf d b) = b
  | 0, b, hb => by simp only [bitsOf, bitIndex]; simp at hb; omega
  | d + 1, b, hb => by
    have hb2 : b / 2 < 2 ^ d := by rw [Nat.pow_succ] at hb; omega
    simp only [bitsOf, bitIndex, bitIndex_bitsOf d (b / 2) hb2]
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h <;> simp [h] <;> omega

/-- Evaluate a coefficient list `cs` as a `d`-variable multilinear polynomial on the cube point `b`. -/
def evalCube (d : Nat) (cs : List E) (b : Nat) : E :=
  sumTo (fun j => CommRingOps.mul (cs.getD j zero) (mono ((bitsOf d b).map bitVal) j)) (2 ^ d)

omit [DecidableEq E] in
theorem sumTo_mono_eq_mle_aux : ∀ (d : Nat) (cs : List E) (xs : List E), xs.length = d →
    mle (evalCube d cs) xs = sumTo (fun j => CommRingOps.mul (cs.getD j zero) (mono xs j)) (2 ^ d)
  | 0, cs, [], _ => by
    simp [evalCube, mle, foldAll, sumTo, bitsOf, mono, zero_add]
  | 0, _, _ :: _, h => by simp at h
  | d + 1, _, [], h => by simp at h
  | d + 1, cs, x :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    let evCs := (List.range (2 ^ d)).map fun j => cs.getD (2 * j) zero
    let odCs := (List.range (2 ^ d)).map fun j => cs.getD (2 * j + 1) zero
    have hevGet : ∀ j, j < 2 ^ d → evCs.getD j zero = cs.getD (2 * j) zero := fun j hj => by
      simp [evCs, List.getD_eq_getElem?_getD, hj]
    have hodGet : ∀ j, j < 2 ^ d → odCs.getD j zero = cs.getD (2 * j + 1) zero := fun j hj => by
      simp [odCs, List.getD_eq_getElem?_getD, hj]
    have hsplit : ∀ b : Nat,
        evalCube (d + 1) cs (2 * b) = evalCube d evCs b ∧
        evalCube (d + 1) cs (2 * b + 1) = add (evalCube d evCs b) (evalCube d odCs b) := by
      intro b
      unfold evalCube
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumTo_double, sumTo_double]
      have h0 : bitsOf (d + 1) (2 * b) = false :: bitsOf d b := by
        simp [bitsOf, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
      have h1 : bitsOf (d + 1) (2 * b + 1) = true :: bitsOf d b := by
        have hm : (2 * b + 1) % 2 = 1 := by omega
        have hd : (2 * b + 1) / 2 = b := by omega
        simp [bitsOf, hm, hd]
      constructor
      · rw [h0]
        have hzero : sumTo (fun j => CommRingOps.mul (cs.getD (2 * j + 1) zero)
            (mono ((false :: bitsOf d b).map bitVal) (2 * j + 1))) (2 ^ d) = zero := by
          have hz : ∀ n, sumTo (fun _ => (zero : E)) n = zero := fun n => by
            induction n with | zero => rfl | succ n ih => simp [sumTo, ih, add_zero]
          rw [← hz (2 ^ d)]
          apply sumTo_congr; intro j _
          simp [List.map_cons, bitVal, mono, show (2 * j + 1) % 2 = 1 by omega, zero_mul, mul_zero]
        rw [hzero, add_zero]
        apply sumTo_congr; intro j hj
        rw [hevGet j hj]
        simp [List.map_cons, bitVal, mono, show (2 * j) % 2 = 0 by omega,
          show (2 * j) / 2 = j by omega, one_mul]
      · rw [h1]
        congr 1
        · apply sumTo_congr; intro j hj
          rw [hevGet j hj]
          simp [List.map_cons, bitVal, mono, show (2 * j) % 2 = 0 by omega,
            show (2 * j) / 2 = j by omega, one_mul]
        · apply sumTo_congr; intro j hj
          rw [hodGet j hj]
          simp [List.map_cons, bitVal, mono, show (2 * j + 1) % 2 = 1 by omega,
            show (2 * j + 1) / 2 = j by omega, one_mul]
    have hfold : foldLow (evalCube (d + 1) cs) x =
        fun b => add (evalCube d evCs b) (CommRingOps.mul x (evalCube d odCs b)) := by
      funext b
      unfold foldLow
      rw [(hsplit b).1, (hsplit b).2, sub_add_cancel_left]
    show mle (foldLow (evalCube (d + 1) cs) x) xs = _
    rw [hfold, mle_add, mle_scale_left, sumTo_mono_eq_mle_aux d evCs xs h,
      sumTo_mono_eq_mle_aux d odCs xs h]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumTo_double]
    congr 1
    · apply sumTo_congr; intro j hj
      rw [hevGet j hj]
      simp [mono, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega, one_mul]
    · have hmul : ∀ (n : Nat) (g : Nat → E),
          CommRingOps.mul x (sumTo g n) = sumTo (fun j => CommRingOps.mul x (g j)) n := fun n g => by
        induction n with
        | zero => simp [sumTo, mul_zero]
        | succ n ih =>
          show CommRingOps.mul x (add (sumTo g n) (g n)) = add (sumTo (fun j => CommRingOps.mul x (g j)) n) (CommRingOps.mul x (g n))
          rw [left_distrib, ih]
      rw [hmul]
      apply sumTo_congr; intro j hj
      rw [hodGet j hj]
      simp only [mono, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, ↓reduceIte]
      field_alg

omit [DecidableEq E] in
theorem evalCoeffs_eq_mle_evalCube (d : Nat) (cs : List E) (hcs : cs.length = 2 ^ d) (y : E) :
    UniPoly.evalCoeffs cs y = mle (evalCube d cs) (powPt y d) := by
  rw [sumTo_mono_eq_mle_aux d cs (powPt y d) (length_powPt y d), evalCoeffs_eq_sumTo, hcs]
  apply sumTo_congr
  intro j hj
  rw [mono_powPt d y j hj]

omit [DecidableEq E] in
theorem evalCube_monoCoeffs (d : Nat) (g : Nat → E) :
    ∀ b, b < 2 ^ d → evalCube d (monoCoeffs d g) b = g b := by
  intro b hb
  have h1 : ∀ (d' : Nat) (g' : Nat → E) (xs : List E), xs.length = d' →
      sumTo (fun j => CommRingOps.mul ((monoCoeffs d' g').getD j zero) (mono xs j)) (2 ^ d') = mle g' xs := by
    intro d'
    induction d' with
    | zero =>
      intro g' xs hxs
      cases xs with
      | nil => simp [monoCoeffs, sumTo, mono, mle, foldAll, zero_add, mul_one]
      | cons _ _ => simp at hxs
    | succ d' ih =>
      intro g' xs hxs
      cases xs with
      | nil => simp at hxs
      | cons x xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs
        have hget : ∀ (as bs : List E), as.length = bs.length → ∀ j, j < as.length →
            (interleave2 as bs).getD (2 * j) zero = as.getD j zero ∧
            (interleave2 as bs).getD (2 * j + 1) zero = bs.getD j zero := by
          intro as
          induction as with
          | nil => intro bs _ j hj; simp at hj
          | cons a as ih' =>
            intro bs hlen j hj
            cases bs with
            | nil => simp at hlen
            | cons b bs =>
              cases j with
              | zero => simp [interleave2]
              | succ j =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
                have := ih' bs hlen j hj'
                simpa [interleave2, show 2 * (j + 1) = 2 * j + 2 by omega,
                  show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using this
        have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, sumTo_double]
        let lo := monoCoeffs d' (fun j => g' (2 * j))
        let df := monoCoeffs d' (fun j => CommRingOps.sub (g' (2 * j + 1)) (g' (2 * j)))
        have hloLen : lo.length = 2 ^ d' := length_monoCoeffs d' _
        have hlenEq : lo.length = df.length := by rw [hloLen, length_monoCoeffs]
        have hlo : sumTo (fun j => CommRingOps.mul ((monoCoeffs (d' + 1) g').getD (2 * j) zero)
            (mono (x :: xs) (2 * j))) (2 ^ d') = mle (fun j => g' (2 * j)) xs := by
          rw [← ih (fun j => g' (2 * j)) xs hxs]
          apply sumTo_congr; intro j hj
          have hg := (hget lo df hlenEq j (by rw [hloLen]; exact hj)).1
          change CommRingOps.mul ((interleave2 lo df).getD (2 * j) zero) (mono (x :: xs) (2 * j)) =
            CommRingOps.mul (lo.getD j zero) (mono xs j)
          rw [hg]
          simp only [mono, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
            Nat.zero_ne_one, ↓reduceIte, one_mul]
        have hdf : sumTo (fun j => CommRingOps.mul ((monoCoeffs (d' + 1) g').getD (2 * j + 1) zero)
            (mono (x :: xs) (2 * j + 1))) (2 ^ d') =
            CommRingOps.mul x (mle (fun j => CommRingOps.sub (g' (2 * j + 1)) (g' (2 * j))) xs) := by
          rw [← ih (fun j => CommRingOps.sub (g' (2 * j + 1)) (g' (2 * j))) xs hxs]
          have hmul : ∀ (n : Nat) (f : Nat → E),
              CommRingOps.mul x (sumTo f n) = sumTo (fun j => CommRingOps.mul x (f j)) n := fun n f => by
            induction n with
            | zero => simp [sumTo, mul_zero]
            | succ n ih' =>
              show CommRingOps.mul x (add (sumTo f n) (f n)) = add (sumTo (fun j => CommRingOps.mul x (f j)) n) (CommRingOps.mul x (f n))
              rw [left_distrib, ih']
          rw [hmul]
          apply sumTo_congr; intro j hj
          have hg := (hget lo df hlenEq j (by rw [hloLen]; exact hj)).2
          change CommRingOps.mul ((interleave2 lo df).getD (2 * j + 1) zero) (mono (x :: xs) (2 * j + 1)) =
            CommRingOps.mul x (CommRingOps.mul (df.getD j zero) (mono xs j))
          rw [hg]
          simp only [mono, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, ↓reduceIte]
          field_alg
        rw [hlo, hdf, ← mle_scale_left, ← mle_add]
        rfl
  unfold evalCube
  rw [h1 d g ((bitsOf d b).map bitVal) (by rw [List.length_map, length_bitsOf]),
    mle_bits, bitIndex_bitsOf d b hb]

omit [DecidableEq E] in
theorem monoCoeffs_inj (d : Nat) (g₁ g₂ : Nat → E) (h : monoCoeffs d g₁ = monoCoeffs d g₂) :
    ∀ b, b < 2 ^ d → g₁ b = g₂ b := by
  intro b hb
  rw [← evalCube_monoCoeffs d g₁ b hb, ← evalCube_monoCoeffs d g₂ b hb, h]

/-- Two `d`-variable multilinear tables whose evaluations at `powPt (w^x) d` agree at `2^d`
distinct points of the domain agree on the entire hypercube `[0, 2^d)`. -/
theorem eq_of_mle_powPt_roots (w : E) (n : Nat) (hinj : PtsInj w n) (d : Nat) (g₁ g₂ : Nat → E)
    (h : 2 ^ d ≤ (List.range n).countP fun x =>
      decide (mle g₁ (powPt (ringPow w x) d) = mle g₂ (powPt (ringPow w x) d))) :
    ∀ b, b < 2 ^ d → g₁ b = g₂ b := by
  have hS : ((List.range n).map (ringPow w)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_range (n := n)).imp_of_mem
      (fun {a b} ha hb hne he => hne (hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb) he))
  have hpos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  have hlen1 : (monoCoeffs d g₁).length = (2 ^ d - 1) + 1 := by rw [length_monoCoeffs]; omega
  have hlen2 : (monoCoeffs d g₂).length = (2 ^ d - 1) + 1 := by rw [length_monoCoeffs]; omega
  have heq : monoCoeffs d g₁ = monoCoeffs d g₂ := by
    apply SpanRlc.eq_of_rlc_roots (2 ^ d - 1) (monoCoeffs d g₁) (monoCoeffs d g₂) hlen1 hlen2
      ((List.range n).map (ringPow w)) hS
    have hc : (((List.range n).map (ringPow w)).filter fun r =>
        decide (rlc (monoCoeffs d g₁) r = rlc (monoCoeffs d g₂) r)).length =
        (List.range n).countP fun x =>
          decide (mle g₁ (powPt (ringPow w x) d) = mle g₂ (powPt (ringPow w x) d)) := by
      rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp_apply, rlc, evalCoeffs_monoCoeffs_eq_mle]
    omega
  exact monoCoeffs_inj d g₁ g₂ heq

/-- Two distinct canonical `d`-variable tables have the same evaluation at `powPt ζ d`
for at most `2^d - 1` distinct points `ζ ∈ S`. -/
theorem ood_pair_roots_le (S : List E) (hS : S.Nodup) (d : Nat) (g₁ g₂ : Nat → E)
    (hne : ∃ b, b < 2 ^ d ∧ g₁ b ≠ g₂ b) :
    S.countP (fun ζ => decide (mle g₁ (powPt ζ d) = mle g₂ (powPt ζ d))) ≤ 2 ^ d := by
  have hpos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  have hmne : monoCoeffs d g₁ ≠ monoCoeffs d g₂ := by
    intro heq
    obtain ⟨b, hb, hne'⟩ := hne
    exact hne' (monoCoeffs_inj d g₁ g₂ heq b hb)
  have hlen1 : (monoCoeffs d g₁).length = (2 ^ d - 1) + 1 := by rw [length_monoCoeffs]; omega
  have hlen2 : (monoCoeffs d g₂).length = (2 ^ d - 1) + 1 := by rw [length_monoCoeffs]; omega
  have hroots := SpanRlc.rlc_roots_le (2 ^ d - 1) (monoCoeffs d g₁) (monoCoeffs d g₂) hlen1 hlen2 hmne S hS
  rw [List.countP_eq_length_filter]
  have hc : (S.filter fun ζ => decide (mle g₁ (powPt ζ d) = mle g₂ (powPt ζ d))) =
      S.filter fun ζ => decide (rlc (monoCoeffs d g₁) ζ = rlc (monoCoeffs d g₂) ζ) := by
    apply List.filter_congr
    intro ζ _
    simp only [rlc, evalCoeffs_monoCoeffs_eq_mle]
  rw [hc]
  omega

omit [DecidableEq E] in
/-- `eqPow y xs` is the multilinear extension of `eqTab (powPt y xs.length)` at `xs`. -/
theorem mle_eqTab_powPt : ∀ (xs : List E) (y : E),
    mle (eqTab (powPt y xs.length)) xs = eqPow y xs
  | [], _ => by simp [powPt, eqTab, mle, foldAll, eqPow]
  | x :: xs, y => by
    simp only [List.length_cons, powPt, eqPow]
    show mle (foldLow (eqTab (y :: powPt (CommRingOps.mul y y) xs.length)) x) xs = _
    rw [foldLow_eqTab, mle_scale_left, mle_eqTab_powPt xs (CommRingOps.mul y y)]
    congr 1
    unfold eqBit
    field_alg

omit [DecidableEq E] in
theorem wsum_eqTab_powPt (y : E) (m : Nat) (T : Nat → E) :
    wsum (eqTab (powPt y m)) T (2 ^ m) = mle T (powPt y m) := by
  unfold wsum
  have h := sum_eq_mul_eq_mle (powPt y m) T
  rwa [length_powPt] at h

omit [DecidableEq E] in
/-- Folding an encoded row `encRow T k dim y` with `eqTab a` yields `mle (foldAll T a) (powPt y dim)`. -/
theorem encRow_fold_eq_mle (T : Nat → E) (k dim : Nat) (y : E) (a : List E) (ha : a.length = k) :
    sumTo (fun b => CommRingOps.mul (eqTab a b) ((encRow T k dim y).getD b zero)) (2 ^ k) =
      mle (foldAll T a) (powPt y dim) := by
  have hget : ∀ b, b < 2 ^ k →
      (encRow T k dim y).getD b zero = mle (fun j => T (b + 2 ^ k * j)) (powPt y dim) := fun b hb => by
    simp [encRow, List.getD_eq_getElem?_getD, hb]
  have h1 : sumTo (fun b => CommRingOps.mul (eqTab a b) ((encRow T k dim y).getD b zero)) (2 ^ k) =
      sumTo (fun b => mle (fun j => CommRingOps.mul (eqTab a b) (T (b + 2 ^ k * j))) (powPt y dim)) (2 ^ k) := by
    apply sumTo_congr; intro b hb
    rw [hget b hb, mle_scale_left]
  rw [h1, ← mle_sumTo]
  apply mle_congr
  intro j _
  have e : sumTo (fun b => CommRingOps.mul (eqTab a b) (T (b + 2 ^ k * j))) (2 ^ k) =
      mle (fun b => T (b + 2 ^ k * j)) a := by
    simpa only [ha] using sum_eq_mul_eq_mle a (fun b => T (b + 2 ^ k * j))
  rw [e, ← ha, ← foldAll_eq_mle_low]

/-! ### Degree-2 sum-check and batching root bounds -/

omit [DecidableEq E] in
/-- `step2 claim c0 c2 r` is a degree-2 polynomial whose values at `0` and `1` sum to `claim`. -/
theorem step2_eq_eval (claim c0 c2 r : E) :
    step2 claim c0 c2 r = UniPoly.evalCoeffs [c0, CommRingOps.sub (CommRingOps.sub (CommRingOps.sub claim c0) c0) c2, c2] r := by
  simp only [step2, UniPoly.evalCoeffs, mul_zero, add_zero]
  field_alg

/-- The quadratic sum-check round polynomial `r ↦ wsum (foldLow W r) (foldLow T r) (2^m)`
as a 3-coefficient `UniPoly`. -/
def quadRoundPoly (W T : Nat → E) (m : Nat) : List E :=
  [ sumTo (fun j => CommRingOps.mul (W (2 * j)) (T (2 * j))) (2 ^ m),
    sumTo (fun j => add (CommRingOps.mul (W (2 * j)) (CommRingOps.sub (T (2 * j + 1)) (T (2 * j))))
      (CommRingOps.mul (CommRingOps.sub (W (2 * j + 1)) (W (2 * j))) (T (2 * j)))) (2 ^ m),
    sumTo (fun j => CommRingOps.mul (CommRingOps.sub (W (2 * j + 1)) (W (2 * j))) (CommRingOps.sub (T (2 * j + 1)) (T (2 * j)))) (2 ^ m) ]

omit [DecidableEq E] in
theorem eval_quadRoundPoly (W T : Nat → E) (m : Nat) (r : E) :
    UniPoly.evalCoeffs (quadRoundPoly W T m) r = wsum (foldLow W r) (foldLow T r) (2 ^ m) := by
  have hmul : ∀ (n : Nat) (c : E) (f : Nat → E),
      CommRingOps.mul c (sumTo f n) = sumTo (fun j => CommRingOps.mul c (f j)) n := fun n c f => by
    induction n with
    | zero => simp [sumTo, mul_zero]
    | succ n ih =>
      show CommRingOps.mul c (add (sumTo f n) (f n)) = add (sumTo (fun j => CommRingOps.mul c (f j)) n) (CommRingOps.mul c (f n))
      rw [left_distrib, ih]
  simp only [quadRoundPoly, UniPoly.evalCoeffs, wsum, mul_zero, add_zero]
  rw [hmul, ← sumTo_add, hmul, ← sumTo_add]
  apply sumTo_congr; intro j _
  unfold foldLow
  field_alg

omit [DecidableEq E] in
theorem quadRoundPoly_sum01 (W T : Nat → E) (m : Nat) :
    add (UniPoly.evalCoeffs (quadRoundPoly W T m) zero)
        (UniPoly.evalCoeffs (quadRoundPoly W T m) one) = wsum W T (2 ^ (m + 1)) := by
  rw [eval_quadRoundPoly, eval_quadRoundPoly]
  unfold wsum
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, sumTo_double]
  congr 1
  · apply sumTo_congr; intro j _; rw [foldLow_zero, foldLow_zero]
  · apply sumTo_congr; intro j _; rw [foldLow_one, foldLow_one]

/-- **Sum-check degree-2 flip bound**: if `wsum W T (2^(m+1)) ≠ claim`, at most `2` distinct
challenges `r ∈ S` satisfy `step2 claim c0 c2 r = wsum (foldLow W r) (foldLow T r) (2^m)`. -/
theorem step2_roots_le_two (S : List E) (hS : S.Nodup) (W T : Nat → E) (m : Nat) (claim c0 c2 : E)
    (hne : wsum W T (2 ^ (m + 1)) ≠ claim) :
    S.countP (fun r => decide (step2 claim c0 c2 r = wsum (foldLow W r) (foldLow T r) (2 ^ m))) ≤ 2 := by
  let p1 : List E := [c0, CommRingOps.sub (CommRingOps.sub (CommRingOps.sub claim c0) c0) c2, c2]
  let p2 : List E := quadRoundPoly W T m
  have hp1_01 : add (UniPoly.evalCoeffs p1 zero) (UniPoly.evalCoeffs p1 one) = claim := by
    simp only [p1, UniPoly.evalCoeffs, mul_zero, zero_mul, add_zero, one_mul]
    field_alg
  have hdiff_ne : p1 ≠ p2 := by
    intro heq
    apply hne
    rw [← quadRoundPoly_sum01 W T m]
    change add (UniPoly.evalCoeffs p2 zero) (UniPoly.evalCoeffs p2 one) = claim
    rw [← heq]
    exact hp1_01
  have hroots := SpanRlc.rlc_roots_le 2 p1 p2 rfl rfl hdiff_ne S hS
  rw [List.countP_eq_length_filter]
  have hc : (S.filter fun r => decide (step2 claim c0 c2 r = wsum (foldLow W r) (foldLow T r) (2 ^ m))) =
      S.filter fun r => decide (rlc p1 r = rlc p2 r) := by
    apply List.filter_congr
    intro r _
    simp only [rlc, p1, p2, ← step2_eq_eval, eval_quadRoundPoly]
  rw [hc]
  exact hroots

/-- The batch weight table added at `.gam i`: evaluates to `batchTerm g (pts.map (eqPow · x)) (eqPow zeta x)`. -/
def batchWeight (m : Nat) (g zeta : E) (pts : List E) (j : Nat) : E :=
  batchTerm g (pts.map fun y => eqTab (powPt y m) j) (eqTab (powPt zeta m) j)

omit [DecidableEq E] in
theorem wsum_batchWeight (m : Nat) (g zeta : E) (pts : List E) (T : Nat → E) :
    wsum (batchWeight m g zeta pts) T (2 ^ m) =
      batchTerm g (pts.map fun y => mle T (powPt y m)) (mle T (powPt zeta m)) := by
  have heval : ∀ (ls : List E),
      wsum (fun j => UniPoly.evalCoeffs (ls.map fun y => eqTab (powPt y m) j) g) T (2 ^ m) =
        UniPoly.evalCoeffs (ls.map fun y => mle T (powPt y m)) g := by
    intro ls
    induction ls with
    | nil =>
      simp only [List.map_nil, UniPoly.evalCoeffs, wsum]
      have hz : ∀ n, sumTo (fun j => CommRingOps.mul (zero : E) (T j)) n = zero := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          show add (sumTo (fun j => CommRingOps.mul zero (T j)) n) (CommRingOps.mul zero (T n)) = zero
          rw [ih, zero_mul, add_zero]
      exact hz (2 ^ m)
    | cons y ls ih =>
      simp only [List.map_cons, UniPoly.evalCoeffs]
      have hlin : ∀ (f1 f2 : Nat → E),
          wsum (fun j => add (f1 j) (CommRingOps.mul g (f2 j))) T (2 ^ m) =
            add (wsum f1 T (2 ^ m)) (CommRingOps.mul g (wsum f2 T (2 ^ m))) := by
        intro f1 f2
        unfold wsum
        have h1 : ∀ n, sumTo (fun j => CommRingOps.mul (add (f1 j) (CommRingOps.mul g (f2 j))) (T j)) n =
            add (sumTo (fun j => CommRingOps.mul (f1 j) (T j)) n)
              (CommRingOps.mul g (sumTo (fun j => CommRingOps.mul (f2 j) (T j)) n)) := fun n => by
          induction n with
          | zero => simp [sumTo, mul_zero, add_zero]
          | succ n ihn =>
            show add (sumTo _ n) (CommRingOps.mul (add (f1 n) (CommRingOps.mul g (f2 n))) (T n)) =
              add (add (sumTo _ n) (CommRingOps.mul (f1 n) (T n)))
                (CommRingOps.mul g (add (sumTo _ n) (CommRingOps.mul (f2 n) (T n))))
            rw [ihn]; field_alg
        exact h1 (2 ^ m)
      rw [hlin, wsum_eqTab_powPt, ih]
  unfold batchWeight batchTerm
  have h1 : ∀ (f1 f2 : Nat → E),
      wsum (fun j => CommRingOps.mul (add (CommRingOps.mul (f1 j) g) (f2 j)) g) T (2 ^ m) =
        CommRingOps.mul (add (CommRingOps.mul (wsum f1 T (2 ^ m)) g) (wsum f2 T (2 ^ m))) g := by
    intro f1 f2
    unfold wsum
    have ha : ∀ n, sumTo (fun j => CommRingOps.mul (CommRingOps.mul (add (CommRingOps.mul (f1 j) g) (f2 j)) g) (T j)) n =
        CommRingOps.mul (add (CommRingOps.mul (sumTo (fun j => CommRingOps.mul (f1 j) (T j)) n) g) (sumTo (fun j => CommRingOps.mul (f2 j) (T j)) n)) g := by
      intro n
      induction n with
      | zero => simp [sumTo, zero_mul, add_zero]
      | succ n ihn =>
        show add (sumTo _ n) (CommRingOps.mul (CommRingOps.mul (add (CommRingOps.mul (f1 n) g) (f2 n)) g) (T n)) =
          CommRingOps.mul (add (CommRingOps.mul (add (sumTo _ n) (CommRingOps.mul (f1 n) (T n))) g) (add (sumTo _ n) (CommRingOps.mul (f2 n) (T n)))) g
        rw [ihn]; field_alg
    exact ha (2 ^ m)
  rw [h1, heval, wsum_eqTab_powPt]

omit [DecidableEq E] in
theorem mle_batchWeight (g zeta : E) (pts : List E) (xs : List E) :
    mle (batchWeight xs.length g zeta pts) xs =
      batchTerm g (pts.map fun y => eqPow y xs) (eqPow zeta xs) := by
  have hlin : ∀ (f : Nat → E),
      mle (fun j => CommRingOps.mul (f j) g) xs = CommRingOps.mul (mle f xs) g := fun f => by
    have hfn : (fun j => CommRingOps.mul (f j) g) = (fun j => CommRingOps.mul g (f j)) := by
      funext j; exact mul_comm _ _
    rw [hfn, mle_scale_left, mul_comm]
  have heval : ∀ (ls : List E),
      mle (fun j => UniPoly.evalCoeffs (ls.map fun y => eqTab (powPt y xs.length) j) g) xs =
        UniPoly.evalCoeffs (ls.map fun y => eqPow y xs) g := by
    intro ls
    induction ls with
    | nil => simp [UniPoly.evalCoeffs, mle_const]
    | cons y ls ih =>
      simp only [List.map_cons, UniPoly.evalCoeffs]
      rw [mle_add, mle_scale_left, mle_eqTab_powPt, ih]
  unfold batchWeight batchTerm
  rw [hlin, mle_add, hlin, heval, mle_eqTab_powPt]

omit [DecidableEq E] in
theorem batchTerm_eq_eval (g : E) (ws : List E) (y : E) (c : E) :
    add c (batchTerm g ws y) = UniPoly.evalCoeffs (c :: y :: ws) g := by
  unfold batchTerm
  simp only [UniPoly.evalCoeffs]
  field_alg

/-- **Batching polynomial flip bound**: if `T` fails at least one of the `t + 2` claims
`(claim, oodv, vals[0..t-1])`, then at most `t + 1` distinct challenges `g ∈ S` make
`claim + batchTerm g vals oodv = wsum (W + batchWeight m g zeta pts) T (2^m)`. -/
theorem batchTerm_roots_le (S : List E) (hS : S.Nodup) (W T : Nat → E) (m : Nat)
    (claim zeta oodv : E) (vals pts : List E) (hlen : vals.length = pts.length)
    (hfail : wsum W T (2 ^ m) ≠ claim ∨ mle T (powPt zeta m) ≠ oodv ∨
      ∃ q, q < pts.length ∧ mle T (powPt (pts.getD q zero) m) ≠ vals.getD q zero) :
    S.countP (fun g => decide (add claim (batchTerm g vals oodv) =
      wsum (fun j => add (W j) (batchWeight m g zeta pts j)) T (2 ^ m))) ≤ pts.length + 1 := by
  let p1 : List E := claim :: oodv :: vals
  let p2 : List E := wsum W T (2 ^ m) :: mle T (powPt zeta m) :: pts.map fun y => mle T (powPt y m)
  have hl1 : p1.length = (pts.length + 1) + 1 := by simp [p1, hlen]
  have hl2 : p2.length = (pts.length + 1) + 1 := by simp [p2]
  have hne : p1 ≠ p2 := by
    intro heq
    simp only [p1, p2, List.cons.injEq] at heq
    rcases hfail with h | h | ⟨q, hq, hne'⟩
    · exact h heq.1.symm
    · exact h heq.2.1.symm
    · have hq' := congrArg (fun l => l.getD q zero) heq.2.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hq, Option.map_some, Option.getD_some] at hq'
      have hget : pts.getD q zero = pts[q] := by
        simp [List.getD_eq_getElem?_getD, hq]
      rw [hget] at hne'
      exact hne' hq'.symm
  have hroots := SpanRlc.rlc_roots_le (pts.length + 1) p1 p2 hl1 hl2 hne S hS
  rw [List.countP_eq_length_filter]
  have hwadd : ∀ g, wsum (fun j => add (W j) (batchWeight m g zeta pts j)) T (2 ^ m) =
      add (wsum W T (2 ^ m)) (batchTerm g (pts.map fun y => mle T (powPt y m)) (mle T (powPt zeta m))) := by
    intro g
    rw [← wsum_batchWeight]
    unfold wsum
    have h := sumTo_add (fun j => CommRingOps.mul (W j) (T j)) (fun j => CommRingOps.mul (batchWeight m g zeta pts j) (T j)) (2 ^ m)
    rw [← h]
    apply sumTo_congr; intro j _; exact right_distrib _ _ _
  have hc : (S.filter fun g => decide (add claim (batchTerm g vals oodv) =
      wsum (fun j => add (W j) (batchWeight m g zeta pts j)) T (2 ^ m))) =
      S.filter fun g => decide (rlc p1 g = rlc p2 g) := by
    apply List.filter_congr
    intro g _
    simp only [rlc, p1, p2, hwadd, ← batchTerm_eq_eval]
  rw [hc]
  exact hroots

/-! ## 3. Interleaved Johnson list bound (unconditional, Core Lean 4) -/

private def findMinGo (P : Nat → Bool) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur => if P cur then cur else findMinGo P fuel (cur + 1)

private theorem findMinGo_spec (P : Nat → Bool) : ∀ fuel cur,
    P (cur + fuel) = true → P (findMinGo P fuel cur) = true
  | 0, cur, h => by simpa [findMinGo] using h
  | fuel + 1, cur, h => by
    unfold findMinGo
    by_cases hp : P cur = true
    · simp [hp]
    · rw [ite_eq_right hp]
      exact findMinGo_spec P fuel (cur + 1) (by rwa [Nat.succ_add, ← Nat.add_succ])

private theorem findMinGo_le (P : Nat → Bool) : ∀ fuel cur k,
    k ≤ fuel → P (cur + k) = true → findMinGo P fuel cur ≤ cur + k
  | 0, cur, k, hk, _ => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [findMinGo]
  | fuel + 1, cur, 0, _, hp => by
    simp only [Nat.add_zero] at hp
    simp [findMinGo, hp]
  | fuel + 1, cur, k + 1, hk, hp => by
    unfold findMinGo
    by_cases hc : P cur = true
    · rw [ite_eq_left hc]; omega
    · rw [ite_eq_right hc]
      have hih := findMinGo_le P fuel (cur + 1) k (by omega)
        (by rwa [Nat.succ_add, ← Nat.add_succ])
      omega

/-- Least integer agreement threshold `a` satisfying `(2m + 1)^2 · 2^(2D) ≤ a^2 · (2m)^2 · 2^e`. -/
def johnsonThreshold (D e m : Nat) : Nat :=
  findMinGo (fun a => decide ((2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ a ^ 2 * (2 * m) ^ 2 * 2 ^ e))
    ((2 * m + 1) * 2 ^ D) 0

private theorem johnsonThreshold_top (D e m : Nat) (hm : 1 ≤ m) :
    (2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ ((2 * m + 1) * 2 ^ D) ^ 2 * (2 * m) ^ 2 * 2 ^ e := by
  have h1 : 1 ≤ (2 * m) ^ 2 * 2 ^ e :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos e)
  have h2 : ((2 * m + 1) * 2 ^ D) ^ 2 = (2 * m + 1) ^ 2 * 2 ^ (2 * D) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D 2]
  rw [h2, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_right _ h1

theorem johnsonThreshold_iff (D e m : Nat) (hm : 1 ≤ m) (a : Nat) :
    johnsonThreshold D e m ≤ a ↔ (2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ a ^ 2 * (2 * m) ^ 2 * 2 ^ e := by
  let P : Nat → Bool := fun x => decide ((2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ x ^ 2 * (2 * m) ^ 2 * 2 ^ e)
  have htop : P (0 + (2 * m + 1) * 2 ^ D) = true := by
    simp only [P, Nat.zero_add, decide_eq_true_eq]
    exact johnsonThreshold_top D e m hm
  have hspec : (2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤
      (johnsonThreshold D e m) ^ 2 * (2 * m) ^ 2 * 2 ^ e :=
    of_decide_eq_true (findMinGo_spec P ((2 * m + 1) * 2 ^ D) 0 htop)
  constructor
  · intro hle
    exact Nat.le_trans hspec
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)))
  · intro hsq
    by_cases ha : a ≤ (2 * m + 1) * 2 ^ D
    · have hle := findMinGo_le P ((2 * m + 1) * 2 ^ D) 0 a ha (by simpa [P] using hsq)
      simpa [johnsonThreshold] using hle
    · have hle := findMinGo_le P ((2 * m + 1) * 2 ^ D) 0 ((2 * m + 1) * 2 ^ D) (Nat.le_refl _) htop
      simp only [Nat.zero_add] at hle
      exact Nat.le_trans hle (by omega)

theorem lt_johnsonThreshold_sq (D e m a : Nat) (hm : 1 ≤ m) (h : a < johnsonThreshold D e m) :
    a ^ 2 * (2 * m) ^ 2 * 2 ^ e ≤ (2 * m + 1) ^ 2 * 2 ^ (2 * D) := by
  have hnot : ¬ (2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ a ^ 2 * (2 * m) ^ 2 * 2 ^ e := fun hsq =>
    Nat.not_le.mpr h ((johnsonThreshold_iff D e m hm a).mpr hsq)
  omega

/-- Row-agreement predicate at place `x` of an interleaved word `f`. -/
def agreeRow (w : E) (k dim : Nat) (f : Nat → List E) (T : Nat → E) (x : Nat) : Bool :=
  decide (f x = encRow T k dim (ringPow w x))

/-- Normalize a table to zero outside `[0, 2^m)`. -/
def canonTab (m : Nat) (T : Nat → E) (j : Nat) : E :=
  if j < 2 ^ m then T j else zero

omit [DecidableEq E] in
theorem encRow_canonTab (k dim : Nat) (T : Nat → E) (y : E) :
    encRow (canonTab (k + dim) T) k dim y = encRow T k dim y := by
  unfold encRow
  refine List.map_congr_left fun b hb => ?_
  have hb' := List.mem_range.mp hb
  apply mle_congr
  intro j hj
  rw [length_powPt] at hj
  have hlt : b + 2 ^ k * j < 2 ^ (k + dim) := by
    rw [Nat.pow_add]
    have hmul : 2 ^ k * j + 2 ^ k ≤ 2 ^ k * 2 ^ dim := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hj
    omega
  simp [canonTab, hlt]

theorem two_tables_inter_le (w : E) (D k dim : Nat) (hinj : PtsInj w (2 ^ D))
    (T₁ T₂ : Nat → E) (hne : ∃ j, j < 2 ^ (k + dim) ∧ T₁ j ≠ T₂ j) :
    (List.range (2 ^ D)).countP (fun x =>
      decide (encRow T₁ k dim (ringPow w x) = encRow T₂ k dim (ringPow w x))) ≤ 2 ^ dim - 1 := by
  obtain ⟨j₀, hj₀, hne0⟩ := hne
  let b := j₀ % 2 ^ k
  let idx := j₀ / 2 ^ k
  have hb : b < 2 ^ k := Nat.mod_lt j₀ (Nat.two_pow_pos k)
  have hidx : idx < 2 ^ dim := by
    rw [Nat.pow_add] at hj₀
    exact Nat.div_lt_of_lt_mul hj₀
  have hjb : b + 2 ^ k * idx = j₀ :=
    (Nat.add_comm _ _).trans (Nat.div_add_mod j₀ (2 ^ k))
  have hdimPos : 1 ≤ 2 ^ dim := Nat.two_pow_pos dim
  apply Classical.byContradiction
  intro hgt
  have hgt' : 2 ^ dim ≤ (List.range (2 ^ D)).countP (fun x =>
      decide (encRow T₁ k dim (ringPow w x) = encRow T₂ k dim (ringPow w x))) := by omega
  have hge : 2 ^ dim ≤ (List.range (2 ^ D)).countP fun x =>
      decide (mle (fun j => T₁ (b + 2 ^ k * j)) (powPt (ringPow w x) dim) =
              mle (fun j => T₂ (b + 2 ^ k * j)) (powPt (ringPow w x) dim)) := by
    refine Nat.le_trans hgt' (List.countP_mono_left fun x _ hx => ?_)
    have heq := of_decide_eq_true hx
    have hget := congrArg (fun l => l.getD b zero) heq
    simp only [encRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
      Option.map_some, Option.getD_some] at hget
    exact decide_eq_true hget
  have hall := eq_of_mle_powPt_roots w (2 ^ D) hinj dim _ _ hge idx hidx
  rw [hjb] at hall
  exact hne0 hall

/-- **Unconditional interleaved Johnson list bound** (`#L ≤ m · 2^e`):
for any word `f` on `2^D` distinct points (`dim < D`, `e = D - dim`, `1 ≤ m`), there is a list `L`
of at most `m · 2^e` canonical tables covering every table whose `encRow` agrees with `f` on at
least `johnsonThreshold D e m` places. -/
theorem exists_interleaved_list (w : E) (D k dim m : Nat) (hinj : PtsInj w (2 ^ D))
    (hdim : dim < D) (hm : 1 ≤ m) (f : Nat → List E) :
    let e := D - dim
    let a := johnsonThreshold D e m
    ∃ L : List (Nat → E), L.length ≤ m * 2 ^ e ∧
      (∀ T ∈ L, canonTab (k + dim) T = T ∧ a ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T)) ∧
      (∀ T, a ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T) →
        ∃ T' ∈ L, ∀ j, j < 2 ^ (k + dim) → T' j = T j) := by
  intro e a
  by_cases haN : a ≤ 2 ^ D
  · have hpowD : 2 ^ D = 2 ^ dim * 2 ^ e := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2D : 2 ^ (2 * D) = 2 ^ D * 2 ^ dim * 2 ^ e := by
      rw [Nat.two_mul, Nat.pow_add]
      calc 2 ^ D * 2 ^ D = 2 ^ D * (2 ^ dim * 2 ^ e) := by rw [hpowD]
        _ = 2 ^ D * 2 ^ dim * 2 ^ e := (Nat.mul_assoc _ _ _).symm
    have haSq : (2 * m + 1) ^ 2 * 2 ^ (2 * D) ≤ a ^ 2 * (2 * m) ^ 2 * 2 ^ e :=
      (johnsonThreshold_iff D e m hm a).mp (Nat.le_refl a)
    rw [hpow2D] at haSq
    have hpe : 0 < 2 ^ e := Nat.two_pow_pos e
    have hsq1 : (2 * m + 1) ^ 2 * (2 ^ D * 2 ^ dim) ≤ a ^ 2 * (2 * m) ^ 2 := by
      have : ((2 * m + 1) ^ 2 * (2 ^ D * 2 ^ dim)) * 2 ^ e ≤ (a ^ 2 * (2 * m) ^ 2) * 2 ^ e := by
        simpa only [Nat.mul_assoc] using haSq
      exact Nat.le_of_mul_le_mul_right this hpe
    have h4m : (2 * m) ^ 2 = 4 * m * m := by
      rw [Nat.pow_two]; calc 2 * m * (2 * m) = (2 * 2) * m * m := by ac_rfl
        _ = 4 * m * m := rfl
    have h4m1 : (2 * m + 1) ^ 2 = 4 * m * m + 4 * m + 1 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2m : 2 * m * (2 * m) = 4 * m * m := by rw [← Nat.pow_two]; exact h4m
      rw [h2m, Nat.one_mul, Nat.mul_one]; omega
    have hstrict : 2 ^ D * 2 ^ dim < a * a := by
      have hlt : (2 * m) ^ 2 * (2 ^ D * 2 ^ dim) < (2 * m + 1) ^ 2 * (2 ^ D * 2 ^ dim) := by
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos D) (Nat.two_pow_pos dim))
        rw [h4m, h4m1]; omega
      have hlt2 := Nat.lt_of_lt_of_le hlt hsq1
      rw [Nat.pow_two a, Nat.mul_comm (a * a)] at hlt2
      exact Nat.lt_of_mul_lt_mul_left hlt2
    have haGt : 2 ^ dim - 1 < a := by
      have h1 : 2 ^ dim * 2 ^ dim < 2 ^ D * 2 ^ dim :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hdim) (Nat.two_pow_pos dim)
      have h2 := Nat.lt_trans h1 hstrict
      have h3 : 2 ^ dim < a := by
        apply Classical.byContradiction; intro hle
        have := Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.le_of_not_lt hle)
        omega
      have hposDim : 1 ≤ 2 ^ dim := Nat.two_pow_pos dim
      omega
    have hdenPos : 2 ^ D * (2 ^ dim - 1) < a * a :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) hstrict
    have hjSome : Dsig.ConcreteSecurity.BinPcsAffine.johnsonList (2 ^ D) a (2 ^ dim - 1) =
        some (2 ^ D * (a - (2 ^ dim - 1)) / (a * a - 2 ^ D * (2 ^ dim - 1))) := by
      unfold Dsig.ConcreteSecurity.BinPcsAffine.johnsonList
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hjLe : 2 ^ D * (a - (2 ^ dim - 1)) / (a * a - 2 ^ D * (2 ^ dim - 1)) ≤ m * 2 ^ e := by
      have hnum : 2 ^ D * (a - (2 ^ dim - 1)) ≤ m * 2 ^ e * (a * a - 2 ^ D * (2 ^ dim - 1)) := by
        have h4mPos : 0 < 4 * m * m := Nat.mul_pos (Nat.mul_pos (by decide) hm) hm
        apply Nat.le_of_mul_le_mul_left _ h4mPos
        have hd1 : (4 * m + 1) * (2 ^ D * 2 ^ dim) ≤ 4 * m * m * (a * a - 2 ^ D * (2 ^ dim - 1)) := by
          have hsub : 4 * m * m * (a * a - 2 ^ D * (2 ^ dim - 1)) =
              4 * m * m * (a * a) - 4 * m * m * (2 ^ D * (2 ^ dim - 1)) := Nat.mul_sub _ _ _
          rw [hsub]
          have hge1 : (4 * m * m + 4 * m + 1) * (2 ^ D * 2 ^ dim) ≤ 4 * m * m * (a * a) := by
            rw [← h4m1, ← h4m, ← Nat.pow_two a, Nat.mul_comm ((2 * m) ^ 2)]
            exact hsq1
          have hge2 : 4 * m * m * (2 ^ D * (2 ^ dim - 1)) ≤ 4 * m * m * (2 ^ D * 2 ^ dim) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
          have hexp : (4 * m * m + 4 * m + 1) * (2 ^ D * 2 ^ dim) =
              4 * m * m * (2 ^ D * 2 ^ dim) + (4 * m + 1) * (2 ^ D * 2 ^ dim) := by
            simp only [Nat.add_mul]; omega
          omega
        calc 4 * m * m * (2 ^ D * (a - (2 ^ dim - 1)))
            ≤ 4 * m * m * (2 ^ D * 2 ^ D) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) haN))
          _ ≤ (m * (4 * m + 1)) * (2 ^ D * 2 ^ D) := by
              apply Nat.mul_le_mul_right
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 4, Nat.mul_assoc]
              exact Nat.le_add_right _ _
          _ = m * (4 * m + 1) * (2 ^ D * (2 ^ dim * 2 ^ e)) := by rw [hpowD]
          _ = m * 2 ^ e * ((4 * m + 1) * (2 ^ D * 2 ^ dim)) := by ac_rfl
          _ ≤ m * 2 ^ e * (4 * m * m * (a * a - 2 ^ D * (2 ^ dim - 1))) :=
              Nat.mul_le_mul_left _ hd1
          _ = 4 * m * m * (m * 2 ^ e * (a * a - 2 ^ D * (2 ^ dim - 1))) := by ac_rfl
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (a * a - 2 ^ D * (2 ^ dim - 1))]; exact hnum)
    let X := { T : Nat → E // canonTab (k + dim) T = T ∧ a ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T) }
    have hpair : ∀ x y : X, x ≠ y →
        (List.range (2 ^ D)).countP (fun i => agreeRow w k dim f x.val i && agreeRow w k dim f y.val i) ≤
          2 ^ dim - 1 := by
      intro x y hxy
      have hne : ∃ j, j < 2 ^ (k + dim) ∧ x.val j ≠ y.val j := by
        apply Classical.byContradiction; intro hall
        apply hxy
        apply Subtype.ext
        rw [← x.property.1, ← y.property.1]
        funext j
        unfold canonTab
        split
        · rename_i hlt
          exact Classical.byContradiction fun h => hall ⟨j, hlt, h⟩
        · rfl
      refine Nat.le_trans (List.countP_mono_left fun i _ hi => ?_)
        (two_tables_inter_le w D k dim hinj x.val y.val hne)
      simp only [agreeRow, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      exact hi.1.symm.trans hi.2
    obtain ⟨xs, hxsLen, hxsCov⟩ := Dsig.Spine.OpeningJohnson.setSystem
      (fun x : X => agreeRow w k dim f x.val) (fun x => x.property.2) hpair hjSome
    refine ⟨xs.map Subtype.val, by rw [List.length_map]; exact Nat.le_trans hxsLen hjLe, ?_, ?_⟩
    · intro T hT
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hT
      exact x.property
    · intro T hT
      have hcanAgree : a ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f (canonTab (k + dim) T)) := by
        refine Nat.le_trans hT (Nat.le_of_eq ?_)
        congr 1; funext x; unfold agreeRow; rw [encRow_canonTab]
      let x : X := ⟨canonTab (k + dim) T, by
        funext j; by_cases hj : j < 2 ^ (k + dim) <;> simp [canonTab, hj], hcanAgree⟩
      exact ⟨x.val, List.mem_map.mpr ⟨x, hxsCov x, rfl⟩, fun j hj => by simp [x, canonTab, hj]⟩
  · refine ⟨[], Nat.zero_le _, (fun _ h => by cases h), fun T hT => ?_⟩
    have hle : (List.range (2 ^ D)).countP (agreeRow w k dim f T) ≤ 2 ^ D := by
      simpa using List.countP_le_length (p := agreeRow w k dim f T) (l := List.range (2 ^ D))
    omega

open Classical in
/-- Chosen canonical Johnson list for an interleaved word `f`. -/
noncomputable def interleavedList (w : E) (D k dim m : Nat) (hinj : PtsInj w (2 ^ D))
    (hdim : dim < D) (hm : 1 ≤ m) (f : Nat → List E) : List (Nat → E) :=
  Classical.choose (exists_interleaved_list w D k dim m hinj hdim hm f)

theorem interleavedList_spec (w : E) (D k dim m : Nat) (hinj : PtsInj w (2 ^ D))
    (hdim : dim < D) (hm : 1 ≤ m) (f : Nat → List E) :
    let L := interleavedList w D k dim m hinj hdim hm f
    L.length ≤ m * 2 ^ (D - dim) ∧
      (∀ T ∈ L, canonTab (k + dim) T = T ∧
        johnsonThreshold D (D - dim) m ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T)) ∧
      (∀ T, johnsonThreshold D (D - dim) m ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T) →
        ∃ T' ∈ L, ∀ j, j < 2 ^ (k + dim) → T' j = T j) :=
  Classical.choose_spec (exists_interleaved_list w D k dim m hinj hdim hm f)

/-- **Unique decoding for interleaved Reed–Solomon words** (`2 e + 2^dim ≤ 2^D`):
any two tables agreeing with `f` on at least `2^D - e` places agree everywhere on `[0, 2^(k+dim))`. -/
theorem ud_unique_codeword (w : E) (D k dim eErr : Nat) (hinj : PtsInj w (2 ^ D))
    (hud : 2 * eErr + 2 ^ dim ≤ 2 ^ D) (f : Nat → List E) (T₁ T₂ : Nat → E)
    (h1 : 2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T₁))
    (h2 : 2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T₂)) :
    ∀ j, j < 2 ^ (k + dim) → T₁ j = T₂ j := by
  apply Classical.byContradiction; intro hnot
  have hne : ∃ j, j < 2 ^ (k + dim) ∧ T₁ j ≠ T₂ j := by
    apply Classical.byContradiction; intro h
    exact hnot fun j hj => Classical.byContradiction fun h' => h ⟨j, hj, h'⟩
  have hinter := two_tables_inter_le w D k dim hinj T₁ T₂ hne
  have hinc : ∀ (L : List Nat) (p q : Nat → Bool),
      L.countP p + L.countP q ≤ L.length + L.countP (fun x => p x && q x) := by
    intro L p q
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p a <;> cases q a <;> simp <;> omega
  have hsum := hinc (List.range (2 ^ D)) (agreeRow w k dim f T₁) (agreeRow w k dim f T₂)
  rw [List.length_range] at hsum
  have hsub : (List.range (2 ^ D)).countP (fun x => agreeRow w k dim f T₁ x && agreeRow w k dim f T₂ x) ≤
      (List.range (2 ^ D)).countP (fun x => decide (encRow T₁ k dim (ringPow w x) = encRow T₂ k dim (ringPow w x))) :=
    List.countP_mono_left fun x _ hx => by
      simp only [agreeRow, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      exact hx.1.symm.trans hx.2
  have hposDim : 1 ≤ 2 ^ dim := Nat.two_pow_pos dim
  omega

/-! ## 4. Interleaved line mutual correlated agreement & multi-variable fold lift -/

/-- **Single-step interleaved mutual correlated agreement**: whenever `M` polynomials of degree
`< K` agree with the linear combination `(1 - r) u₀ + r u₁` on a nodup subset `S ⊆ range n` of
size `≥ a`, both `u₀` and `u₁` agree with polynomials of degree `< K` on all of `S`. -/
def InterleavedLineMut (w : E) (n K a M : Nat) (u0 u1 : Nat → Nat → E) (r : E) : Prop :=
  ∀ (S : List Nat), S.Nodup → (∀ x ∈ S, x < n) → a ≤ S.length →
    ∀ (V : Nat → List E), (∀ b, b < M → (V b).length = K) →
      (∀ x ∈ S, ∀ b, b < M →
        add (u0 b x) (CommRingOps.mul r (CommRingOps.sub (u1 b x) (u0 b x))) = UniPoly.evalCoeffs (V b) (ringPow w x)) →
      ∃ (U0 U1 : Nat → List E),
        (∀ b, b < M → (U0 b).length = K ∧ (U1 b).length = K) ∧
        ∀ x ∈ S, ∀ b, b < M →
          u0 b x = UniPoly.evalCoeffs (U0 b) (ringPow w x) ∧
          u1 b x = UniPoly.evalCoeffs (U1 b) (ringPow w x)

open Classical in
/-- Working fold budget. The displayed closed form of Theorem 5.12 has
denominator `3 (2^dim - 1)`. Here we use its exact count via `lineMca_of_dkt`. -/
def InterleavedLineMca (S : List E) (w : E) (D dim m : Nat) : Prop :=
  ∀ (M : Nat) (u0 u1 : Nat → Nat → E),
    S.countP (fun r => decide (¬ InterleavedLineMut w (2 ^ D) (2 ^ dim)
      (johnsonThreshold D (D - dim) m) M u0 u1 r)) * 3 ≤
      2 ^ D * (2 * m + 1) ^ 3 * 2 ^ (D - dim)

/-! ### The integer form of the DKT exceptional count

Dao, Kominers and Thaler, ePrint 2026/2056, Theorem 5.12 and Corollary 7.7
(September), Theorem 4.4 and Corollary 6.6 (November 2). Write `d = K - 1`
for the degree and choose agreement `a = A/n`. Then `η₀ = A/n - √(d/n)`.
The two tests at `m` and `m-1` below bracket the ceiling of
`√(dn) / (2 (A - √(dn)))`, with a floor of three. Each jet or Z bound
is a ceiling minus one, so its lower comparison is strict. -/

def dktParams (n d A m B H : Nat) : Bool :=
  let s := (2 * m + 1) ^ 2 * n
  let enough := fun j : Nat => d * n * (2 * j + 1) ^ 2 ≤ 4 * j ^ 2 * A ^ 2
  decide (1 ≤ d ∧ d + 2 ≤ n ∧ d < A ∧ A ≤ n ∧ d * n < A ^ 2 ∧
    3 ≤ m ∧ enough m ∧ (m = 3 ∨ ¬ enough (m - 1)) ∧
    4 * d * B ^ 2 < s ∧ s ≤ 4 * d * (B + 1) ^ 2 ∧
    12 * d * H < s ∧ s ≤ 12 * d * (H + 1))

def dktPsi (d B : Nat) : Nat :=
  1 + (2 * d - 1) * (2 * B - 1) + 2 * (B - 2 * d - 1)

/-- `(A - d) B_cf` from (37)–(38) in September, (33)–(34) in November.
The denominator is cleared before any comparison. -/
def dktNumerator (n d A B H : Nat) : Nat :=
  (2 * B - 1) * H * (A - d) + (n - d) * (B + H * dktPsi d B) +
    (n - d - 1) * B * (A - d)

open Classical in
/-- Cited interleaved line case of the paper, specialized to the evaluation
points `w^x` and the alphabet `S`. At the listed parameters `S` enumerates the
field once, and the points are distinct. The width does not enter the count. -/
def DktLineMca (S : List E) (w : E) (D dim m : Nat) : Prop :=
  let n := 2 ^ D
  let d := 2 ^ dim - 1
  let A := johnsonThreshold D (D - dim) m
  S.Nodup → (∀ x, x ∈ S) → PtsInj w n →
  ∀ j B H, dktParams n d A j B H = true →
    ∀ (M : Nat) (u0 u1 : Nat → Nat → E),
      S.countP (fun r => decide (¬ InterleavedLineMut w n (2 ^ dim) A M u0 u1 r)) * (A - d) ≤
        dktNumerator n d A B H

/-- Compute candidates quickly. `dktCheck` rechecks both sides of each
ceiling, including the agreement threshold, in integers. -/
def dktA (D dim m : Nat) : Nat :=
  Dsig.ConcreteSecurity.Whir.isqrt
    (((2 * m + 1) ^ 2 * 2 ^ (2 * D) - 1) / ((2 * m) ^ 2 * 2 ^ (D - dim))) + 1

def dktB (n d m : Nat) : Nat :=
  Dsig.ConcreteSecurity.Whir.isqrt (((2 * m + 1) ^ 2 * n - 1) / (4 * d))

def dktH (n d m : Nat) : Nat := ((2 * m + 1) ^ 2 * n - 1) / (12 * d)

def dktCheck (D dim m : Nat) : Bool :=
  let n := 2 ^ D
  let d := 2 ^ dim - 1
  let A := dktA D dim m
  let B := dktB n d m
  let H := dktH n d m
  let f := fun x : Nat => x ^ 2 * (2 * m) ^ 2 * 2 ^ (D - dim)
  let target := (2 * m + 1) ^ 2 * 2 ^ (2 * D)
  decide (1 ≤ m ∧ f (A - 1) < target ∧ target ≤ f A ∧ d < A ∧
    dktParams n d A m B H = true ∧
    3 * dktNumerator n d A B H ≤ n * (2 * m + 1) ^ 3 * 2 ^ (D - dim) * (A - d))

omit [DecidableEq E] in
/-- Exact count to the fold budget, including the identification of the
computed threshold with the least integer used by the decoding proof. -/
theorem lineMca_of_dkt {S : List E} {w : E} {D dim m : Nat}
    (hS : S.Nodup) (hall : ∀ x, x ∈ S) (hinj : PtsInj w (2 ^ D))
    (checked : dktCheck D dim m = true) (paper : DktLineMca S w D dim m) :
    InterleavedLineMca S w D dim m := by
  unfold dktCheck at checked
  simp only [decide_eq_true_eq] at checked
  obtain ⟨hm, lo, hi, gap, params, budget⟩ := checked
  have upper := (johnsonThreshold_iff D (D - dim) m hm _).mpr hi
  have lower := Nat.not_le.mpr lo
  have strict : ¬ johnsonThreshold D (D - dim) m ≤ dktA D dim m - 1 :=
    fun h => lower ((johnsonThreshold_iff D (D - dim) m hm _).mp h)
  have eq : johnsonThreshold D (D - dim) m = dktA D dim m :=
    Nat.le_antisymm upper (Nat.le_of_not_lt fun h => strict (by omega))
  specialize paper hS hall hinj
  unfold InterleavedLineMca
  rw [eq] at paper ⊢
  intro M u0 u1
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt gap)
  rw [Nat.mul_comm _ 3, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 3 (paper _ _ _ params M u0 u1)) budget

omit [DecidableEq E] in
/-- Zero words satisfy `InterleavedLineMut` at every challenge: the predicate can hold. -/
theorem interleavedLineMut_zero (w : E) (n K a M : Nat) (r : E) :
    InterleavedLineMut w n K a M (fun _ _ => zero) (fun _ _ => zero) r := by
  intro S _ _ _ _ _ _
  refine ⟨fun _ => List.replicate K zero, fun _ => List.replicate K zero,
    fun _ _ => ⟨List.length_replicate, List.length_replicate⟩, fun x _ _ _ => ?_⟩
  have hz : ∀ k (y : E), UniPoly.evalCoeffs (List.replicate k zero) y = zero := fun k y => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, UniPoly.evalCoeffs, ih, mul_zero, add_zero]
  exact ⟨(hz K _).symm, (hz K _).symm⟩

/-- One interleaved row fold step: combines adjacent row entries `2*b` and `2*b + 1` with `r`. -/
def foldRows (u : Nat → Nat → E) (r : E) : Nat → Nat → E :=
  fun b x => add (u (2 * b) x) (CommRingOps.mul r (CommRingOps.sub (u (2 * b + 1) x) (u (2 * b) x)))

/-- `j` sequential interleaved row folds. -/
def foldRowsAll (u : Nat → Nat → E) : List E → Nat → Nat → E
  | [] => u
  | r :: rs => foldRowsAll (foldRows u r) rs

omit [DecidableEq E] in
theorem foldRowsAll_snoc (u : Nat → Nat → E) (rs : List E) (r : E) :
    foldRowsAll u (rs ++ [r]) = foldRows (foldRowsAll u rs) r := by
  induction rs generalizing u with
  | nil => rfl
  | cons a rs ih => exact ih (foldRows u a)

omit [DecidableEq E] in
theorem foldRowsAll_eq_foldAll (u : Nat → Nat → E) (rs : List E) (b x : Nat) :
    foldRowsAll u rs b x = foldAll (fun b' => u b' x) rs b := by
  induction rs generalizing u b with
  | nil => rfl
  | cons a rs ih => exact ih (foldRows u a) b

omit [DecidableEq E] in
theorem foldRowsAll_full_eq_sumTo (f : Nat → List E) (a : List E) (x : Nat) :
    foldRowsAll (fun b x => (f x).getD b zero) a 0 x =
      sumTo (fun b => CommRingOps.mul (eqTab a b) ((f x).getD b zero)) (2 ^ a.length) := by
  rw [foldRowsAll_eq_foldAll]
  exact (sum_eq_mul_eq_mle a (fun b => (f x).getD b zero)).symm

/-- Mutual correlated agreement held at every fold step made so far of a `k`-variable round. -/
def InterleavedGoodFold (w : E) (n K a : Nat) : Nat → (Nat → Nat → E) → List E → Prop
  | _, _, [] => True
  | 0, _, _ :: _ => True
  | m + 1, u, r :: rs =>
    InterleavedLineMut w n K a (2 ^ m) (fun b x => u (2 * b) x) (fun b x => u (2 * b + 1) x) r ∧
    InterleavedGoodFold w n K a m (foldRows u r) rs

omit [DecidableEq E] in
theorem goodFold_snoc (w : E) (n K a k : Nat) (u : Nat → Nat → E) (rs : List E) (r : E)
    (hk : rs.length < k) :
    InterleavedGoodFold w n K a k u (rs ++ [r]) ↔
      InterleavedGoodFold w n K a k u rs ∧
      InterleavedLineMut w n K a (2 ^ (k - rs.length - 1))
        (fun b x => foldRowsAll u rs (2 * b) x)
        (fun b x => foldRowsAll u rs (2 * b + 1) x) r := by
  induction rs generalizing k u with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp [InterleavedGoodFold, foldRowsAll]
  | cons a0 rs ih =>
    simp only [List.length_cons] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : m + 1 - (rs.length + 1) - 1 = m - rs.length - 1 := by omega
    simp only [List.cons_append, InterleavedGoodFold, List.length_cons, foldRowsAll, e]
    rw [ih m (foldRows u a0) (by omega), and_assoc]

/-- **One interleaved fold step lifted backward** (zero agreement loss on `S`!). -/
theorem interleaved_lift_step (w : E) (D dim a m : Nat) (hinj : PtsInj w (2 ^ D))
    (ha : 2 ^ dim ≤ a) (u : Nat → Nat → E) (r : E)
    (hmut : InterleavedLineMut w (2 ^ D) (2 ^ dim) a (2 ^ m)
      (fun b x => u (2 * b) x) (fun b x => u (2 * b + 1) x) r)
    (S : List Nat) (hnd : S.Nodup) (hS : ∀ x ∈ S, x < 2 ^ D) (hSlen : a ≤ S.length)
    (Tfold : Nat → E)
    (hag : ∀ x ∈ S, ∀ b, b < 2 ^ m →
      foldRows u r b x = mle (fun j => Tfold (b + 2 ^ m * j)) (powPt (ringPow w x) dim)) :
    ∃ Tprev : Nat → E,
      (∀ z, z < 2 ^ (m + dim) → foldLow Tprev r z = Tfold z) ∧
      (∀ x ∈ S, ∀ b, b < 2 ^ (m + 1) →
        u b x = mle (fun j => Tprev (b + 2 ^ (m + 1) * j)) (powPt (ringPow w x) dim)) := by
  let V : Nat → List E := fun b => monoCoeffs dim (fun j => Tfold (b + 2 ^ m * j))
  have hVlen : ∀ b, b < 2 ^ m → (V b).length = 2 ^ dim := fun b _ => length_monoCoeffs dim _
  have hVag : ∀ x ∈ S, ∀ b, b < 2 ^ m →
      add (u (2 * b) x) (CommRingOps.mul r (CommRingOps.sub (u (2 * b + 1) x) (u (2 * b) x))) =
        UniPoly.evalCoeffs (V b) (ringPow w x) := by
    intro x hx b hb
    rw [evalCoeffs_monoCoeffs_eq_mle]
    exact hag x hx b hb
  obtain ⟨U0, U1, hUlen, hUag⟩ := hmut S hnd hS hSlen V hVlen hVag
  let T0 : Nat → E := fun z => evalCube dim (U0 (z % 2 ^ m)) (z / 2 ^ m)
  let T1 : Nat → E := fun z => evalCube dim (U1 (z % 2 ^ m)) (z / 2 ^ m)
  let Tprev : Nat → E := fun z => if z % 2 = 0 then T0 (z / 2) else T1 (z / 2)
  have hTprev_even : ∀ b j, b < 2 ^ m → Tprev (2 * b + 2 ^ (m + 1) * j) = evalCube dim (U0 b) j := by
    intro b j hb
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have e1 : 2 * b + 2 ^ (m + 1) * j = 2 * (b + 2 ^ m * j) := by
      rw [hpow, Nat.mul_assoc, ← Nat.mul_add]
    have hmod : (b + 2 ^ m * j) % 2 ^ m = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b + 2 ^ m * j) / 2 ^ m = j := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hb, Nat.zero_add]
    simp only [Tprev, e1, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2), T0, hmod, hdiv]
  have hTprev_odd : ∀ b j, b < 2 ^ m → Tprev (2 * b + 1 + 2 ^ (m + 1) * j) = evalCube dim (U1 b) j := by
    intro b j hb
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have e1 : 2 * b + 1 + 2 ^ (m + 1) * j = 2 * (b + 2 ^ m * j) + 1 := by
      rw [hpow, Nat.mul_assoc, Nat.add_right_comm, ← Nat.mul_add]
    have hmod2 : (2 * (b + 2 ^ m * j) + 1) % 2 = 1 := by omega
    have hdiv2 : (2 * (b + 2 ^ m * j) + 1) / 2 = b + 2 ^ m * j := by omega
    have hmod : (b + 2 ^ m * j) % 2 ^ m = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b + 2 ^ m * j) / 2 ^ m = j := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hb, Nat.zero_add]
    simp only [Tprev, e1, hmod2, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hdiv2, T1, hmod, hdiv]
  have hprevAg : ∀ x ∈ S, ∀ b, b < 2 ^ (m + 1) →
      u b x = mle (fun j => Tprev (b + 2 ^ (m + 1) * j)) (powPt (ringPow w x) dim) := by
    intro x hx b hb
    have hb2 : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hev | hod
    · have e : b = 2 * (b / 2) := by omega
      rw [e]
      have hcongr : mle (fun j => Tprev (2 * (b / 2) + 2 ^ (m + 1) * j)) (powPt (ringPow w x) dim) =
          mle (evalCube dim (U0 (b / 2))) (powPt (ringPow w x) dim) :=
        mle_congr _ fun j _ => hTprev_even (b / 2) j hb2
      rw [hcongr, ← evalCoeffs_eq_mle_evalCube dim _ (hUlen (b / 2) hb2).1]
      exact (hUag x hx (b / 2) hb2).1
    · have e : b = 2 * (b / 2) + 1 := by omega
      rw [e]
      have hcongr : mle (fun j => Tprev (2 * (b / 2) + 1 + 2 ^ (m + 1) * j)) (powPt (ringPow w x) dim) =
          mle (evalCube dim (U1 (b / 2))) (powPt (ringPow w x) dim) :=
        mle_congr _ fun j _ => hTprev_odd (b / 2) j hb2
      rw [hcongr, ← evalCoeffs_eq_mle_evalCube dim _ (hUlen (b / 2) hb2).2]
      exact (hUag x hx (b / 2) hb2).2
  refine ⟨Tprev, ?_, hprevAg⟩
  intro z hz
  let b := z % 2 ^ m
  let idx := z / 2 ^ m
  have hb : b < 2 ^ m := Nat.mod_lt z (Nat.two_pow_pos m)
  have hidx : idx < 2 ^ dim := by rw [Nat.pow_add] at hz; exact Nat.div_lt_of_lt_mul hz
  have hzb : b + 2 ^ m * idx = z := (Nat.add_comm _ _).trans (Nat.div_add_mod z (2 ^ m))
  rw [← hzb]
  refine eq_of_mle_powPt_roots w (2 ^ D) hinj dim
    (fun j => foldLow Tprev r (b + 2 ^ m * j)) (fun j => Tfold (b + 2 ^ m * j)) ?_ idx hidx
  have hcount : S.length ≤ (List.range (2 ^ D)).countP fun x =>
      decide (mle (fun j => foldLow Tprev r (b + 2 ^ m * j)) (powPt (ringPow w x) dim) =
              mle (fun j => Tfold (b + 2 ^ m * j)) (powPt (ringPow w x) dim)) := by
    have hsub : ∀ x ∈ S, x ∈ (List.range (2 ^ D)).filter (fun x =>
        decide (mle (fun j => foldLow Tprev r (b + 2 ^ m * j)) (powPt (ringPow w x) dim) =
                mle (fun j => Tfold (b + 2 ^ m * j)) (powPt (ringPow w x) dim))) := by
      intro x hx
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (hS x hx), decide_eq_true ?_⟩
      have hfl : (fun j => foldLow Tprev r (b + 2 ^ m * j)) =
          fun j => add (Tprev (2 * b + 2 ^ (m + 1) * j))
            (CommRingOps.mul r (CommRingOps.sub (Tprev (2 * b + 1 + 2 ^ (m + 1) * j)) (Tprev (2 * b + 2 ^ (m + 1) * j)))) := by
        funext j; unfold foldLow
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have e1 : 2 * (b + 2 ^ m * j) = 2 * b + 2 ^ (m + 1) * j := by
          rw [hpow, Nat.mul_assoc, ← Nat.mul_add]
        have e2 : 2 * (b + 2 ^ m * j) + 1 = 2 * b + 1 + 2 ^ (m + 1) * j := by
          rw [hpow, Nat.mul_assoc, Nat.add_right_comm, ← Nat.mul_add]
        rw [e2, e1]
      rw [hfl, mle_add, mle_scale_left, mle_sub,
        ← hprevAg x hx (2 * b) (by rw [Nat.pow_succ]; omega),
        ← hprevAg x hx (2 * b + 1) (by rw [Nat.pow_succ]; omega)]
      exact hag x hx b hb
    rw [List.countP_eq_length_filter]
    exact nodup_sub_len_le S _ hnd hsub
  omega

/-- **Full `k`-fold interleaved lift** (zero agreement loss): under `InterleavedGoodFold`, any
`dim`-variable table `Tfin` agreeing with the `eq(a, ·)`-folded word on `S` (`#S ≥ thresh ≥ 2^dim`,
with every place in `S` having row length `2^k`) lifts to a `(k + dim)`-variable table `T` whose
`encRow` agrees with `f` on all of `S` and whose fold `foldAll T a` equals `Tfin` on `[0, 2^dim)`. -/
theorem interleaved_lift_fold (w : E) (D dim thresh : Nat) (hinj : PtsInj w (2 ^ D))
    (hth : 2 ^ dim ≤ thresh) :
    ∀ (k : Nat) (u : Nat → Nat → E) (rs : List E), rs.length = k →
      InterleavedGoodFold w (2 ^ D) (2 ^ dim) thresh k u rs →
      ∀ (S : List Nat), S.Nodup → (∀ x ∈ S, x < 2 ^ D) → thresh ≤ S.length →
      ∀ (Tfin : Nat → E),
        (∀ x ∈ S, foldRowsAll u rs 0 x = mle Tfin (powPt (ringPow w x) dim)) →
        ∃ T : Nat → E,
          (∀ j, j < 2 ^ dim → foldAll T rs j = Tfin j) ∧
          (∀ x ∈ S, ∀ b, b < 2 ^ k →
            u b x = mle (fun j => T (b + 2 ^ k * j)) (powPt (ringPow w x) dim))
  | 0, u, [], _, _, S, _, _, _, Tfin, hag => by
    refine ⟨Tfin, fun _ _ => rfl, fun x hx b hb => ?_⟩
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    simpa [foldRowsAll] using hag x hx
  | 0, _, _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | k + 1, _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen
  | k + 1, u, r :: rs, hlen, ⟨hmut, hrest⟩, S, hnd, hS, hSlen, Tfin, hag => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨Tmid, hmidFold, hmidAg⟩ :=
      interleaved_lift_fold w D dim thresh hinj hth k (foldRows u r) rs hlen hrest S hnd hS hSlen Tfin hag
    obtain ⟨Tprev, hprevFold, hprevAg⟩ :=
      interleaved_lift_step w D dim thresh k hinj hth u r hmut S hnd hS hSlen Tmid hmidAg
    refine ⟨Tprev, fun j hj => ?_, hprevAg⟩
    show foldAll (foldLow Tprev r) rs j = Tfin j
    have hcongr : ∀ (xs : List E) (v₁ v₂ : Nat → E),
        (∀ z, z < 2 ^ (xs.length + dim) → v₁ z = v₂ z) →
        ∀ j, j < 2 ^ dim → foldAll v₁ xs j = foldAll v₂ xs j := by
      intro xs v₁ v₂ h z hz
      rw [foldAll_eq_mle_low, foldAll_eq_mle_low]
      apply mle_congr; intro b hb
      apply h
      rw [Nat.pow_add]
      have : 2 ^ xs.length * z + 2 ^ xs.length ≤ 2 ^ xs.length * 2 ^ dim := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hz
      omega
    rw [hcongr rs (foldLow Tprev r) Tmid (by rw [hlen]; exact hprevFold) j hj]
    exact hmidFold j hj

/-! ## 5. Full interleaved WHIR round-by-round state machine -/

section WhirRbr

variable (p : Plan) (S : List E) (root : Nat → E) (ms : Nat → Nat)

/-- Static well-formedness conditions on `(p, S, root, ms)` required by the RBR proof. -/
structure PlanRbrOk : Prop where
  nodup : S.Nodup
  roundsPos : 0 < p.rounds.length
  varsEq : p.bound p.rounds.length + p.fin = p.n
  dimLtD : ∀ i, i < p.rounds.length → p.n - p.bound (i + 1) < (p.rounds[i]!).D
  msPos : ∀ i, i < p.rounds.length → 1 ≤ ms i
  ptsInj : ∀ i, i < p.rounds.length → PtsInj (root (p.rounds[i]!).D) (2 ^ (p.rounds[i]!).D)

/-- Round `i`'s remaining variables after its `k_i` folds. -/
def roundDim (p : Plan) (i : Nat) : Nat := p.n - p.bound (i + 1)

theorem bound_zero (p : Plan) : p.bound 0 = 0 := by simp [Plan.bound]

theorem bound_succ (p : Plan) (i : Nat) (hi : i < p.rounds.length) :
    p.bound (i + 1) = p.bound i + (p.rounds[i]!).k := by
  unfold Plan.bound
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append]
  simp [getElem!_def, List.getElem?_eq_getElem hi]

theorem bound_mono (p : Plan) {i j : Nat} (hij : i ≤ j) : p.bound i ≤ p.bound j := by
  unfold Plan.bound
  have h : p.rounds.take i = (p.rounds.take j).take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  calc ((p.rounds.take i).map (·.k)).sum
      = (((p.rounds.take j).take i).map (·.k)).sum := by rw [h]
    _ ≤ (((p.rounds.take j).take i).map (·.k)).sum + (((p.rounds.take j).drop i).map (·.k)).sum :=
        Nat.le_add_right _ _
    _ = ((p.rounds.take j).map (·.k)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem roundDim_prev (p : Plan) (hvars : p.bound p.rounds.length + p.fin = p.n)
    (i : Nat) (hi : i < p.rounds.length) :
    (p.rounds[i]!).k + roundDim p i = p.n - p.bound i := by
  have hb := bound_succ p i hi
  have hle : p.bound (i + 1) ≤ p.n := Nat.le_trans (bound_mono p hi) (by omega)
  unfold roundDim
  omega

/-- Round `i`'s Johnson threshold. -/
noncomputable def roundThresh (p : Plan) (ms : Nat → Nat) (i : Nat) : Nat :=
  johnsonThreshold (p.rounds[i]!).D (roundE p i) (ms i)

/-- Round `i`'s Johnson list for a word `f`. -/
noncomputable def roundList (ok : PlanRbrOk p S root ms) (i : Nat) (hi : i < p.rounds.length)
    (f : Nat → List E) : List (Nat → E) :=
  interleavedList (root (p.rounds[i]!).D) (p.rounds[i]!).D (p.rounds[i]!).k (roundDim p i) (ms i)
    (ok.ptsInj i hi) (ok.dimLtD i hi) (ok.msPos i hi) f

/-- OOD collision for round `i + 1`'s word `g` at `ζ`: two distinct canonical tables in round `i + 1`'s
Johnson list have the same value at `powPt ζ (roundDim p i)`. -/
def OodColl (ok : PlanRbrOk p S root ms) (i : Nat) (hi1 : i + 1 < p.rounds.length)
    (g : Nat → List E) (ζ : E) : Prop :=
  let L := roundList p S root ms ok (i + 1) hi1 g
  ∃ T₁ ∈ L, ∃ T₂ ∈ L, T₁ ≠ T₂ ∧ mle T₁ (powPt ζ (roundDim p i)) = mle T₂ (powPt ζ (roundDim p i))

/-- Analysis stage matching the position in `Opening.phases p`. -/
inductive Stage where
  | folding (i j : Nat)
  | afterOod (i : Nat)
  | afterQuery (i : Nat)
  | finalizing (j : Nat)
  | dead
  deriving DecidableEq

/-- Combined analysis state: exact verifier state `vst`, effective weight table `W_cur`,
current stage, round fold mutual-agreement predicate `goodFold`, and `oodColl`. -/
structure RSt (E : Type) where
  vst : Opening.VSt E
  W_cur : Nat → E
  stage : Stage
  goodFold : Prop
  oodColl : Prop

/-- Initial analysis state before phase `0`. -/
def RSt.init (f0 : Nat → List E) (W : Nat → E) (v : E) : RSt E :=
  ⟨⟨v, [], f0, fun _ => [], zero, zero, [], [], [], [], true⟩, W, .folding 0 0, True, False⟩

/-- One step of the analysis state machine in lockstep with `Opening.vstep`. -/
def stepR (ok : PlanRbrOk p S root ms) (st : RSt E) (ph : Phase) (m : Msg E) (c : Coin E) : RSt E :=
  let vst' := vstep p root st.vst ph m c
  match st.stage, ph, m, c with
  | .folding i j, .fold i' j', .poly _ _, .fe a =>
    if _hcond : i = i' ∧ j = j' ∧ i < p.rounds.length ∧ j < (p.rounds[i]!).k then
      let r := p.rounds[i]!
      let u := fun b x => (st.vst.word x).getD b zero
      let prevAlpha := (st.vst.alpha.drop (p.bound i)).take j
      let mutStep := InterleavedLineMut (root r.D) (2 ^ r.D) (2 ^ roundDim p i)
        (roundThresh p ms i) (2 ^ (r.k - j - 1))
        (fun b x => foldRowsAll u prevAlpha (2 * b) x)
        (fun b x => foldRowsAll u prevAlpha (2 * b + 1) x) a
      let nextStage := if j + 1 < r.k then Stage.folding i (j + 1) else Stage.folding i r.k
      ⟨vst', foldLow st.W_cur a, nextStage, st.goodFold ∧ mutStep, False⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | .folding i j, .ood i', .word g, .fe ζ =>
    if hcond : i = i' ∧ j = (p.rounds[i]!).k ∧ i + 1 < p.rounds.length then
      ⟨vst', st.W_cur, .afterOod i, st.goodFold, OodColl p S root ms ok i hcond.2.2 g ζ⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | .afterOod i, .query i', .val _, .q _ _ =>
    if i = i' ∧ i + 1 < p.rounds.length then
      ⟨vst', st.W_cur, .afterQuery i, st.goodFold, st.oodColl⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | .folding i j, .query i', .final _, .q _ _ =>
    if i = i' ∧ j = (p.rounds[i]!).k ∧ i + 1 = p.rounds.length then
      ⟨vst', st.W_cur, .finalizing 0, st.goodFold, False⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | .afterQuery i, .gam i', .none, .fe g =>
    if i = i' ∧ i + 1 < p.rounds.length then
      let W' := fun j => add (st.W_cur j) (batchWeight (roundDim p i) g st.vst.zeta st.vst.pts j)
      ⟨vst', W', .folding (i + 1) 0, True, False⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | .finalizing j, .fin j', .poly _ _, .fe a =>
    if j = j' ∧ j < p.fin then
      ⟨vst', foldLow st.W_cur a, .finalizing (j + 1), True, False⟩
    else ⟨vst', st.W_cur, .dead, False, False⟩
  | _, _, _, _ => ⟨vst', st.W_cur, .dead, False, False⟩

theorem stepR_vst (ok : PlanRbrOk p S root ms) (st : RSt E) (ph : Phase) (m : Msg E) (c : Coin E) :
    (stepR p S root ms ok st ph m c).vst = vstep p root st.vst ph m c := by
  unfold stepR
  cases st.stage <;> cases ph <;> cases m <;> cases c <;> simp only [] <;> split <;> rfl

/-- Run `stepR` over a prefix of phases and transcript entries. -/
def runR (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (tr : List (Msg E × Coin E)) : RSt E :=
  ((phases p).zip tr).foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) (RSt.init f0 W v)

theorem runR_vst (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (tr : List (Msg E × Coin E)) :
    (runR p S root ms ok f0 W v tr).vst =
      ((phases p).zip tr).foldl (fun st pm => vstep p root st pm.1 pm.2.1 pm.2.2)
        ⟨v, [], f0, fun _ => [], zero, zero, [], [], [], [], true⟩ := by
  unfold runR
  generalize (phases p).zip tr = xs
  have aux : ∀ (l : List (Phase × (Msg E × Coin E))) (r : RSt E),
      (l.foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) r).vst =
        l.foldl (fun st pm => vstep p root st pm.1 pm.2.1 pm.2.2) r.vst := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons x l ih =>
      intro r
      simp only [List.foldl_cons, ih, stepR_vst]
  exact aux xs (RSt.init f0 W v)

/-- **The round-by-round liveness predicate `Live`** on analysis states `st`. -/
def Live (ok : PlanRbrOk p S root ms) (st : RSt E) : Prop :=
  st.vst.ok = true ∧
  match st.stage with
  | .folding i j =>
    ∃ hi : i < p.rounds.length,
      ¬ st.goodFold ∨
      ∃ T ∈ roundList p S root ms ok i hi st.vst.word,
        wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take j)) (2 ^ (p.n - st.vst.alpha.length)) =
          st.vst.claim
  | .afterOod i =>
    ∃ hi : i < p.rounds.length,
      st.oodColl ∨ ¬ st.goodFold ∨
      ∃ T ∈ roundList p S root ms ok i hi st.vst.word,
        wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take (p.rounds[i]!).k))
          (2 ^ (p.n - st.vst.alpha.length)) = st.vst.claim
  | .afterQuery i =>
    ∃ hi1 : i + 1 < p.rounds.length,
      st.oodColl ∨
      ∃ T' ∈ roundList p S root ms ok (i + 1) hi1 st.vst.next,
        mle T' (powPt st.vst.zeta (roundDim p i)) = st.vst.oodv ∧
        (∀ q, q < (p.rounds[i]!).t →
          mle T' (powPt (st.vst.pts.getD q zero) (roundDim p i)) = st.vst.vals.getD q zero) ∧
        wsum st.W_cur T' (2 ^ roundDim p i) = st.vst.claim
  | .finalizing j =>
    st.vst.table.length = 2 ^ p.fin ∧
    wsum st.W_cur (foldAll (evalCube p.fin st.vst.table) (st.vst.alpha.drop (p.bound p.rounds.length)))
      (2 ^ (p.fin - j)) = st.vst.claim
  | .dead => False

/-- Pure stage-cursor step along `Opening.phases p`. -/
def stageStep (p : Plan) : Stage → Phase → Stage
  | .folding i j, .fold i' j' =>
    if i = i' ∧ j = j' ∧ i < p.rounds.length ∧ j < (p.rounds[i]!).k then .folding i (j + 1) else .dead
  | .folding i j, .ood i' =>
    if i = i' ∧ j = (p.rounds[i]!).k ∧ i + 1 < p.rounds.length then .afterOod i else .dead
  | .afterOod i, .query i' =>
    if i = i' ∧ i + 1 < p.rounds.length then .afterQuery i else .dead
  | .folding i j, .query i' =>
    if i = i' ∧ j = (p.rounds[i]!).k ∧ i + 1 = p.rounds.length then .finalizing 0 else .dead
  | .afterQuery i, .gam i' =>
    if i = i' ∧ i + 1 < p.rounds.length then .folding (i + 1) 0 else .dead
  | .finalizing j, .fin j' =>
    if j = j' ∧ j < p.fin then .finalizing (j + 1) else .dead
  | _, _ => .dead

theorem vstep_ok (st : Opening.VSt E) (ph : Phase) (m : Msg E) (c : Coin E)
    (h : (vstep p root st ph m c).ok = true) : st.ok = true := by
  cases ph <;> cases m <;> cases c <;> simp only [vstep] at h <;> try exact h
  all_goals
    try (cases h)
    try (split at h <;> simp only [Bool.and_eq_true] at h <;> first | exact h.1 | exact h.1.1.1 | cases h)

theorem stepR_stage_of_ok (ok : PlanRbrOk p S root ms) (st : RSt E) (ph : Phase) (m : Msg E) (c : Coin E)
    (hok : (stepR p S root ms ok st ph m c).vst.ok = true) :
    (stepR p S root ms ok st ph m c).stage = stageStep p st.stage ph := by
  rw [stepR_vst] at hok
  have hdead : ∀ (ph' : Phase) (m' : Msg E) (c' : Coin E),
      (vstep p root st.vst ph' m' c').ok = true →
      match ph', m', c' with
      | .fold _ _, .poly _ _, .fe _ => True
      | .ood _, .word _, .fe _ => True
      | .query i', .val _, .q _ _ => i' + 1 ≠ p.rounds.length
      | .query i', .final _, .q _ _ => i' + 1 = p.rounds.length
      | .gam _, .none, .fe _ => True
      | .fin _, .poly _ _, .fe _ => True
      | _, _, _ => False := by
    intro ph' m' c' hv
    cases ph' with
    | query i' =>
      cases m' <;> cases c' <;> simp only [vstep] at hv
      all_goals try exact False.elim (Bool.false_ne_true hv)
      all_goals cases hl : decide (i' + 1 = p.rounds.length) <;> simp only [hl] at hv
      all_goals try exact False.elim (Bool.false_ne_true hv)
      · exact of_decide_eq_false hl
      · exact of_decide_eq_true hl
    | fold _ _ | ood _ | gam _ | fin _ =>
      cases m' <;> cases c' <;> simp only [vstep] at hv
      all_goals first | exact trivial | exact False.elim (Bool.false_ne_true hv)
  have hv := hdead ph m c hok
  cases hst : st.stage <;> cases ph <;> cases m <;> cases c <;>
    simp only [] at hv <;> try exact hv.elim
  all_goals (unfold stepR stageStep; rw [hst]; try dsimp only)
  all_goals try rfl
  · rename_i i j i' j' c0 c2 a
    split
    · rename_i hc
      obtain ⟨rfl, rfl, _, hlt⟩ := hc
      split
      · rfl
      · have hk : (p.rounds[i]!).k = j + 1 := by omega
        first
          | (show Stage.folding i (p.rounds[i]!).k = Stage.folding i (j + 1); rw [hk])
          | (simp only [hk])
          | (rw [hk])
    · rfl
  · split <;> rfl
  · rename_i i j i' y w places
    rw [ite_eq_right (show ¬ (i = i' ∧ j = (p.rounds[i]!).k ∧ i + 1 = p.rounds.length) from
      fun hc => hv (hc.1 ▸ hc.2.2))]
  · split <;> rfl
  · split <;> rfl
  · rename_i i i' cs w places
    rw [ite_eq_right (show ¬ (i = i' ∧ i + 1 < p.rounds.length) from
      fun hc => by obtain ⟨rfl, _⟩ := hc; omega)]
  · split <;> rfl
  · split <;> rfl

/-- Running `stageStep` through the `k_i` folds of round `i`. -/
theorem stageStep_folds (i : Nat) (hi : i < p.rounds.length) : ∀ (c : Nat), c ≤ (p.rounds[i]!).k →
    ((List.range c).map (Phase.fold i)).foldl (stageStep p) (.folding i 0) = .folding i c
  | 0, _ => rfl
  | c + 1, hc => by
    rw [List.range_succ, List.map_append, List.foldl_append, stageStep_folds i hi c (by omega)]
    have hlt : c < (p.rounds[i]!).k := by omega
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stageStep, hi, hlt,
      and_self, ↓reduceIte]

/-- Running `stageStep` through round `i` (`i + 1 < p.rounds.length`). -/
theorem stageStep_round_mid (i : Nat) (hi1 : i + 1 < p.rounds.length) :
    (((List.range (p.rounds[i]!).k).map (Phase.fold i)) ++
      (if i + 1 < p.rounds.length then [Phase.ood i, Phase.query i, Phase.gam i] else [Phase.query i])).foldl
      (stageStep p) (.folding i 0) = .folding (i + 1) 0 := by
  rw [ite_eq_left hi1, List.foldl_append, stageStep_folds p i (by omega) _ (Nat.le_refl _)]
  simp [stageStep, hi1]

/-- Running `stageStep` through rounds `0 .. m - 1` (`m < p.rounds.length`). -/
theorem stageStep_rounds_prefix : ∀ (m : Nat), m < p.rounds.length →
    ((List.range m).flatMap fun i =>
      ((List.range (p.rounds[i]!).k).map (Phase.fold i)) ++
        (if i + 1 < p.rounds.length then [Phase.ood i, Phase.query i, Phase.gam i] else [Phase.query i])).foldl
      (stageStep p) (.folding 0 0) = .folding m 0
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.foldl_append,
      stageStep_rounds_prefix m (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact stageStep_round_mid p m hm

/-- Running `stageStep` through all `p.fin` final sum-check phases. -/
theorem stageStep_fin : ∀ (c : Nat), c ≤ p.fin →
    ((List.range c).map Phase.fin).foldl (stageStep p) (.finalizing 0) = .finalizing c
  | 0, _ => rfl
  | c + 1, hc => by
    rw [List.range_succ, List.map_append, List.foldl_append, stageStep_fin c (by omega)]
    simp [stageStep, show c < p.fin by omega]

/-- Running `stageStep` through all of `Opening.phases p` ends in `.finalizing p.fin`. -/
theorem stageStep_all (hpos : 0 < p.rounds.length) :
    (phases p).foldl (stageStep p) (.folding 0 0) = .finalizing p.fin := by
  unfold phases
  rw [List.foldl_append]
  have hsplit : List.range p.rounds.length = List.range (p.rounds.length - 1) ++ [p.rounds.length - 1] := by
    have h1 := List.range_succ (n := p.rounds.length - 1)
    rwa [show (p.rounds.length - 1).succ = p.rounds.length by omega] at h1
  rw [hsplit, List.flatMap_append, List.foldl_append, stageStep_rounds_prefix p (p.rounds.length - 1) (by omega)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ite_eq_right (by omega), List.foldl_append, stageStep_folds p (p.rounds.length - 1) (by omega) _ (Nat.le_refl _)]
  simp [stageStep, show p.rounds.length - 1 + 1 = p.rounds.length by omega]
  exact stageStep_fin p p.fin (Nat.le_refl _)

/-- Invariant maintained whenever `st.stage ≠ .dead` and `st.vst.ok = true`. -/
def RInv (ok : PlanRbrOk p S root ms) (W : Nat → E) (st : RSt E) : Prop :=
  st.stage ≠ .dead → st.vst.ok = true →
  (∀ xrem : List E, xrem.length = p.n - st.vst.alpha.length →
    let x := st.vst.alpha ++ xrem
    mle st.W_cur xrem = st.vst.batches.foldl (fun w bt =>
      add w (batchTerm bt.1 (bt.2.2.1.map fun y => eqPow y (x.drop bt.2.2.2))
        (eqPow bt.2.1 (x.drop bt.2.2.2)))) (mle W x)) ∧
  (∀ bt ∈ st.vst.batches, bt.2.2.2 ≤ st.vst.alpha.length) ∧
  match st.stage with
  | .folding i j =>
    i < p.rounds.length ∧ j ≤ (p.rounds[i]!).k ∧ st.vst.alpha.length = p.bound i + j ∧
    (st.goodFold ↔ InterleavedGoodFold (root (p.rounds[i]!).D) (2 ^ (p.rounds[i]!).D)
      (2 ^ roundDim p i) (roundThresh p ms i) (p.rounds[i]!).k
      (fun b x => (st.vst.word x).getD b zero) ((st.vst.alpha.drop (p.bound i)).take j))
  | .afterOod i =>
    ∃ hi1 : i + 1 < p.rounds.length, st.vst.alpha.length = p.bound (i + 1) ∧
    (st.goodFold ↔ InterleavedGoodFold (root (p.rounds[i]!).D) (2 ^ (p.rounds[i]!).D)
      (2 ^ roundDim p i) (roundThresh p ms i) (p.rounds[i]!).k
      (fun b x => (st.vst.word x).getD b zero) ((st.vst.alpha.drop (p.bound i)).take (p.rounds[i]!).k)) ∧
    (st.oodColl ↔ OodColl p S root ms ok i hi1 st.vst.next st.vst.zeta)
  | .afterQuery i =>
    i + 1 < p.rounds.length ∧ st.vst.alpha.length = p.bound (i + 1) ∧
    st.vst.vals.length = (p.rounds[i]!).t ∧ st.vst.pts.length = (p.rounds[i]!).t
  | .finalizing j =>
    j ≤ p.fin ∧ st.vst.alpha.length = p.bound p.rounds.length + j ∧
    st.vst.table.length = 2 ^ p.fin
  | .dead => True

theorem rinv_init (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E) :
    RInv p S root ms ok W (RSt.init f0 W v) := by
  intro _ _
  refine ⟨fun xrem _ => by simp [RSt.init], (fun _ h => by cases h), ?_⟩
  simp only [RSt.init, bound_zero, Nat.zero_add, List.take_zero, InterleavedGoodFold]
  exact ⟨ok.roundsPos, Nat.zero_le _, rfl, trivial⟩

omit [DecidableEq E] in
theorem foldl_batch_append (bs : List (E × E × List E × Nat)) (x : List E) (a : E)
    (bt : E × E × List E × Nat) :
    (bs ++ [bt]).foldl (fun w b => add w (batchTerm b.1 (b.2.2.1.map fun y => eqPow y (x.drop b.2.2.2))
      (eqPow b.2.1 (x.drop b.2.2.2)))) a =
    add (bs.foldl (fun w b => add w (batchTerm b.1 (b.2.2.1.map fun y => eqPow y (x.drop b.2.2.2))
      (eqPow b.2.1 (x.drop b.2.2.2)))) a)
      (batchTerm bt.1 (bt.2.2.1.map fun y => eqPow y (x.drop bt.2.2.2)) (eqPow bt.2.1 (x.drop bt.2.2.2))) := by
  rw [List.foldl_append]; rfl

theorem drop_take_snoc {α : Type} (xs : List α) (b j : Nat) (a : α) (hlen : xs.length = b + j) :
    ((xs ++ [a]).drop b).take (j + 1) = (xs.drop b).take j ++ [a] := by
  have h1 : (xs ++ [a]).drop b = xs.drop b ++ [a] := List.drop_append_of_le_length (by omega)
  have h2 : (xs.drop b).length = j := by simp [hlen]
  rw [h1, List.take_append, h2, List.take_of_length_le (by omega : (xs.drop b).length ≤ j + 1),
    List.take_of_length_le (Nat.le_of_eq h2)]
  simp

theorem rinv_step (ok : PlanRbrOk p S root ms) (W : Nat → E) (st : RSt E) (ph : Phase) (m : Msg E) (c : Coin E)
    (hinv : RInv p S root ms ok W st) : RInv p S root ms ok W (stepR p S root ms ok st ph m c) := by
  intro hnd hok'
  have hok : st.vst.ok = true := vstep_ok p root st.vst ph m c (by rwa [← stepR_vst p S root ms ok])
  have hstNd : st.stage ≠ .dead := by
    intro hd
    unfold stepR at hnd
    rw [hd] at hnd
    cases ph <;> cases m <;> cases c <;> exact hnd rfl
  obtain ⟨hW, hbt, hst⟩ := hinv hstNd hok
  cases hstage : st.stage with
  | dead => exact (hstNd hstage).elim
  | folding i j =>
    rw [hstage] at hst
    obtain ⟨hi, hjk, halen, hgf⟩ := hst
    unfold stepR at hnd hok' ⊢
    rw [hstage] at hnd hok' ⊢
    cases ph <;> cases m <;> cases c <;> dsimp only at hnd hok' ⊢
    all_goals try exact (hnd rfl).elim
    · -- `.fold`
      rename_i i' j' c0 c2 a
      split at hnd
      · rename_i hcond
        rw [dite_eq_left hcond] at hok' ⊢
        dsimp only at hok' ⊢
        obtain ⟨rfl, rfl, _, hlt⟩ := hcond
        have hboundLe : p.bound i + j < p.n := by
          have h1 := bound_succ p i hi
          have h2 := bound_mono p (show i + 1 ≤ p.rounds.length by omega)
          have h3 := ok.varsEq
          omega
        refine ⟨fun xrem hxrem => ?_, fun bt hbt' => ?_, ?_⟩
        · have hlen' : (a :: xrem).length = p.n - st.vst.alpha.length := by
            simp only [vstep, List.length_append, List.length_singleton] at hxrem
            simp only [List.length_cons]
            omega
          have hstep := hW (a :: xrem) hlen'
          have heqX : (st.vst.alpha ++ [a]) ++ xrem = st.vst.alpha ++ (a :: xrem) := by
            simp [List.append_assoc]
          change mle st.W_cur (a :: xrem) = _
          simpa only [vstep, heqX] using hstep
        · simp only [vstep, List.length_append, List.length_singleton] at hbt' ⊢
          exact Nat.le_trans (hbt bt hbt') (Nat.le_add_right _ _)
        · have hns : (if j + 1 < (p.rounds[i]!).k then Stage.folding i (j + 1) else Stage.folding i (p.rounds[i]!).k) =
              Stage.folding i (j + 1) := by
            split
            · rfl
            · congr 1; omega
          rw [hns]
          refine ⟨hi, by omega, by simp [vstep, halen]; omega, ?_⟩
          simp only [vstep]
          rw [drop_take_snoc _ _ _ _ halen]
          have hlenTake : ((st.vst.alpha.drop (p.bound i)).take j).length = j := by
            simp [halen]
          rw [goodFold_snoc _ _ _ _ _ _ _ _ (by rw [hlenTake]; exact hlt), hlenTake, hgf]
      · exact (hnd rfl).elim
    · -- `.ood`
      rename_i i' g ζ
      split at hnd
      · rename_i hcond
        rw [dite_eq_left hcond] at hok' ⊢
        dsimp only at hok' ⊢
        obtain ⟨rfl, rfl, hi1⟩ := hcond
        have hb := bound_succ p i hi
        refine ⟨fun xrem hxrem => hW xrem hxrem, hbt, hi1, ?_, hgf, Iff.rfl⟩
        simp only [vstep]; omega
      · exact (hnd rfl).elim
    · -- `.query` (last round)
      rename_i i' cs w places
      split at hnd
      · rename_i hcond
        rw [ite_eq_left hcond] at hok' ⊢
        dsimp only at hok' ⊢
        obtain ⟨rfl, rfl, hlast⟩ := hcond
        have hb := bound_succ p i hi
        have hlenFin : st.vst.alpha.length = p.bound p.rounds.length := by
          rw [halen, ← hb, hlast]
        have hcsLen : cs.length = 2 ^ p.fin := by
          simp only [vstep, hlast, decide_true, Bool.and_eq_true, decide_eq_true_eq] at hok'
          exact hok'.1.2
        simp only [vstep, hlast, decide_true]
        exact ⟨fun xrem hxrem => hW xrem hxrem, hbt, Nat.zero_le _, by simp [hlenFin], hcsLen⟩
      · exact (hnd rfl).elim
  | afterOod i =>
    rw [hstage] at hst
    obtain ⟨hi1, halen, _, _⟩ := hst
    unfold stepR at hnd hok' ⊢
    rw [hstage] at hnd hok' ⊢
    cases ph <;> cases m <;> cases c <;> dsimp only at hnd hok' ⊢
    all_goals try exact (hnd rfl).elim
    rename_i i' y w places
    split at hnd
    · rename_i hcond
      rw [ite_eq_left hcond] at hok' ⊢
      dsimp only at hok' ⊢
      obtain ⟨rfl, _⟩ := hcond
      have hnotLast : decide (i + 1 = p.rounds.length) = false := decide_eq_false (by omega)
      simp only [vstep, hnotLast, Bool.and_eq_true, decide_eq_true_eq] at hok' ⊢
      have hplen : places.length = (p.rounds[i]!).t := hok'.2.1.2
      refine ⟨fun xrem hxrem => hW xrem hxrem, hbt, hi1, halen, by simp [hplen], by simp [hplen]⟩
    · exact (hnd rfl).elim
  | afterQuery i =>
    rw [hstage] at hst
    obtain ⟨hi1, halen, _, _⟩ := hst
    unfold stepR at hnd hok' ⊢
    rw [hstage] at hnd hok' ⊢
    cases ph <;> cases m <;> cases c <;> dsimp only at hnd hok' ⊢
    all_goals try exact (hnd rfl).elim
    rename_i i' g
    split at hnd
    · rename_i hcond
      rw [ite_eq_left hcond] at hok' ⊢
      dsimp only at hok' ⊢
      obtain ⟨rfl, _⟩ := hcond
      refine ⟨fun xrem hxrem => ?_, fun bt hbt' => ?_, hi1, Nat.zero_le _, by simp [vstep, halen], by simp [InterleavedGoodFold]⟩
      · simp only [vstep] at hxrem ⊢
        rw [mle_add, hW xrem hxrem, foldl_batch_append]
        congr 1
        have hdrop : (st.vst.alpha ++ xrem).drop (p.bound (i + 1)) = xrem := by
          rw [← halen, List.drop_left]
        rw [hdrop]
        have hxlen : xrem.length = roundDim p i := by unfold roundDim; rw [hxrem, halen]
        rw [← hxlen]
        exact mle_batchWeight g st.vst.zeta st.vst.pts xrem
      · simp only [vstep, List.mem_append, List.mem_singleton] at hbt' ⊢
        rcases hbt' with h1 | rfl
        · exact hbt bt h1
        · exact Nat.le_of_eq halen.symm
    · exact (hnd rfl).elim
  | finalizing j =>
    rw [hstage] at hst
    obtain ⟨hj, halen, htab⟩ := hst
    unfold stepR at hnd hok' ⊢
    rw [hstage] at hnd hok' ⊢
    cases ph <;> cases m <;> cases c <;> dsimp only at hnd hok' ⊢
    all_goals try exact (hnd rfl).elim
    rename_i j' c0 c2 a
    split at hnd
    · rename_i hcond
      rw [ite_eq_left hcond] at hok' ⊢
      dsimp only at hok' ⊢
      obtain ⟨rfl, hlt⟩ := hcond
      have hboundLe : st.vst.alpha.length < p.n := by
        have := ok.varsEq; omega
      refine ⟨fun xrem hxrem => ?_, fun bt hbt' => ?_, by omega, by simp [vstep, halen]; omega, htab⟩
      · have hlen' : (a :: xrem).length = p.n - st.vst.alpha.length := by
          simp only [vstep, List.length_append, List.length_singleton] at hxrem
          simp only [List.length_cons]
          omega
        have hstep := hW (a :: xrem) hlen'
        have heqX : (st.vst.alpha ++ [a]) ++ xrem = st.vst.alpha ++ (a :: xrem) := by
          simp [List.append_assoc]
        change mle st.W_cur (a :: xrem) = _
        simpa only [vstep, heqX] using hstep
      · simp only [vstep, List.length_append, List.length_singleton] at hbt' ⊢
        exact Nat.le_trans (hbt bt hbt') (Nat.le_add_right _ _)
    · exact (hnd rfl).elim

theorem runR_inv (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (tr : List (Msg E × Coin E)) : RInv p S root ms ok W (runR p S root ms ok f0 W v tr) := by
  unfold runR
  generalize (phases p).zip tr = xs
  have aux : ∀ (l : List (Phase × (Msg E × Coin E))) (st : RSt E),
      RInv p S root ms ok W st →
      RInv p S root ms ok W (l.foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons x l ih => intro st h; exact ih _ (rinv_step p S root ms ok W st x.1 x.2.1 x.2.2 h)
  exact aux xs _ (rinv_init p S root ms ok f0 W v)

theorem runR_stage_of_ok (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (tr : List (Msg E × Coin E)) (hok : (runR p S root ms ok f0 W v tr).vst.ok = true) :
    (runR p S root ms ok f0 W v tr).stage =
      ((phases p).take tr.length).foldl (stageStep p) (.folding 0 0) := by
  unfold runR at hok ⊢
  have hfst : ∀ (ps : List Phase) (t : List (Msg E × Coin E)),
      (ps.zip t).map Prod.fst = ps.take t.length := by
    intro ps
    induction ps with
    | nil => intro t; simp
    | cons a l ih =>
      intro t
      cases t with
      | nil => simp
      | cons b r => simp [ih]
  rw [← hfst (phases p) tr]
  generalize (phases p).zip tr = xs at hok ⊢
  have aux : ∀ (l : List (Phase × (Msg E × Coin E))) (st : RSt E),
      (l.foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) st).vst.ok = true →
      (l.foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) st).stage =
        (l.map Prod.fst).foldl (stageStep p) st.stage := by
    intro l
    induction l with
    | nil => intro st _; rfl
    | cons x l ih =>
      intro st hok'
      simp only [List.foldl_cons, List.map_cons] at hok' ⊢
      have hok1 : (stepR p S root ms ok st x.1 x.2.1 x.2.2).vst.ok = true := by
        have hstep : ∀ (r : List (Phase × (Msg E × Coin E))) (s : RSt E),
            (r.foldl (fun st pm => stepR p S root ms ok st pm.1 pm.2.1 pm.2.2) s).vst.ok = true →
            s.vst.ok = true := fun r => by
          induction r with
          | nil => intro s hs; exact hs
          | cons y r' ihr =>
            intro s hs
            exact vstep_ok p root s.vst y.1 y.2.1 y.2.2
              (by rw [← stepR_vst p S root ms ok]; exact ihr _ hs)
        exact hstep l _ hok'
      rw [ih _ hok', stepR_stage_of_ok p S root ms ok st x.1 x.2.1 x.2.2 hok1]
  exact aux xs (RSt.init f0 W v) hok

private theorem zip_append_single {α β : Type} [Inhabited α] :
    ∀ (ps : List α) (pre : List β) (x : β), pre.length < ps.length →
      ps.zip (pre ++ [x]) = ps.zip pre ++ [(ps[pre.length]!, x)]
  | [], _, _, h => by simp at h
  | a :: ps, [], x, _ => by simp
  | a :: ps, b :: pre, x, h => by
    simp only [List.length_cons] at h
    simp only [List.length_cons, List.cons_append, List.zip_cons_cons, List.getElem!_cons_succ,
      zip_append_single ps pre x (by omega)]

theorem runR_snoc (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (pre : List (Msg E × Coin E)) (m : Msg E) (c : Coin E) (hlen : pre.length < (phases p).length) :
    runR p S root ms ok f0 W v (pre ++ [(m, c)]) =
      stepR p S root ms ok (runR p S root ms ok f0 W v pre) ((phases p)[pre.length]!) m c := by
  unfold runR
  rw [zip_append_single (phases p) pre (m, c) hlen, List.foldl_append]
  rfl

/-- An accepting transcript reaches a `Live` final state. -/
theorem accepts_implies_live (ok : PlanRbrOk p S root ms) (f0 : Nat → List E) (W : Nat → E) (v : E)
    (tr : List (Msg E × Coin E)) (hacc : accepts p root f0 W v tr = true) :
    Live p S root ms ok (runR p S root ms ok f0 W v tr) := by
  unfold accepts at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨hokV, hlenTr⟩, hlenX⟩, hprod⟩ := hacc
  let st := runR p S root ms ok f0 W v tr
  have hvst : st.vst = ((phases p).zip tr).foldl (fun s pm => vstep p root s pm.1 pm.2.1 pm.2.2)
      ⟨v, [], f0, fun _ => [], zero, zero, [], [], [], [], true⟩ := runR_vst p S root ms ok f0 W v tr
  have hok : st.vst.ok = true := by rw [hvst]; exact hokV
  have hstage : st.stage = .finalizing p.fin := by
    rw [runR_stage_of_ok p S root ms ok f0 W v tr hok, hlenTr, List.take_length]
    exact stageStep_all p ok.roundsPos
  obtain ⟨hW, _, hstInv⟩ := runR_inv p S root ms ok f0 W v tr (by rw [hstage]; exact Stage.noConfusion) hok
  rw [hstage] at hstInv
  obtain ⟨_, _, htabLen⟩ := hstInv
  refine ⟨hok, ?_⟩
  rw [hstage]
  refine ⟨htabLen, ?_⟩
  have hxlen : st.vst.alpha.length = p.n := by rw [hvst]; exact hlenX
  have hW0 := hW [] (by rw [hxlen, Nat.sub_self]; rfl)
  simp only [List.append_nil] at hW0
  have hfinLen : (st.vst.alpha.drop (p.bound p.rounds.length)).length = p.fin := by
    rw [List.length_drop, hxlen]; have := ok.varsEq; omega
  have hsent : foldAll (evalCube p.fin st.vst.table) (st.vst.alpha.drop (p.bound p.rounds.length)) 0 =
      sumTo (fun j => CommRingOps.mul (st.vst.table.getD j zero) (mono (st.vst.alpha.drop (p.bound p.rounds.length)) j)) (2 ^ p.fin) :=
    sumTo_mono_eq_mle_aux p.fin st.vst.table (st.vst.alpha.drop (p.bound p.rounds.length)) hfinLen
  have hw0 : mle st.W_cur [] = st.W_cur 0 := rfl
  rw [Nat.sub_self, Nat.pow_zero]
  show add zero (CommRingOps.mul (st.W_cur 0) (foldAll (evalCube p.fin st.vst.table) (st.vst.alpha.drop (p.bound p.rounds.length)) 0)) = st.vst.claim
  rw [zero_add, ← hw0, hW0, hsent, mul_comm, hvst]
  exact hprod

/-! ### Per-phase flip bounds -/

omit [LawfulIntegralDomain E] [DecidableEq E] in
theorem phaseBound_false (ph : Phase) :
    PhaseBound p S ms ph (fun _ => false) := by
  cases ph with
  | fold i j => simp [PhaseBound]
  | ood i => simp [PhaseBound]
  | gam i => simp [PhaseBound]
  | query i =>
    refine ⟨fun _ => false, 0, by simp, by simp, fun _ _ h => by cases h⟩
  | fin j => simp [PhaseBound]

private theorem countP_or_le {α : Type} (L : List α) (a b : α → Bool) :
    L.countP (fun x => a x || b x) ≤ L.countP a + L.countP b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.countP_cons]
    cases a x <;> cases b x <;> simp <;> omega

private theorem countP_any_le {α β : Type} (L : List α) (xs : List β) (f : β → α → Bool) (B : Nat)
    (h : ∀ x ∈ xs, L.countP (f x) ≤ B) :
    L.countP (fun a => xs.any fun x => f x a) ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    have h1 := countP_or_le L (f x) (fun a => xs.any fun y => f y a)
    have h2 := h x List.mem_cons_self
    have h3 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

open Classical in
/-- Flip bound for `.fold i j`: sum-check degree-2 bound `2 · l_i` plus single-step
`InterleavedLineMca`. -/
theorem flip_fold (ok : PlanRbrOk p S root ms) (W : Nat → E)
    (hmca : ∀ i, i < p.rounds.length → InterleavedLineMca S (root (p.rounds[i]!).D) (p.rounds[i]!).D (roundDim p i) (ms i))
    (st : RSt E) (hinv : RInv p S root ms ok W st) (hdead : ¬ Live p S root ms ok st)
    (i j : Nat) (m : Msg E) :
    PhaseBound p S ms (.fold i j) (fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.fold i j) m c))) := by
  by_cases hcond : st.vst.ok = true ∧ st.stage = .folding i j ∧ i < p.rounds.length ∧ j < (p.rounds[i]!).k ∧ ∃ c0 c2, m = .poly c0 c2
  · obtain ⟨hok, hst, hi, hlt, c0, c2, rfl⟩ := hcond
    obtain ⟨_, _, hstInv⟩ := hinv (by rw [hst]; exact Stage.noConfusion) hok
    rw [hst] at hstInv
    obtain ⟨_, _, halen, hgf⟩ := hstInv
    have hnotLive : st.goodFold ∧ ∀ T ∈ roundList p S root ms ok i hi st.vst.word,
        wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take j)) (2 ^ (p.n - st.vst.alpha.length)) ≠ st.vst.claim := by
      refine ⟨Classical.byContradiction fun hng => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inl hng⟩⟩,
        fun T hT heq => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inr ⟨T, hT, heq⟩⟩⟩⟩
    let r := p.rounds[i]!
    let L := roundList p S root ms ok i hi st.vst.word
    have hLlen : L.length ≤ ms i * 2 ^ roundE p i := (interleavedList_spec _ _ _ _ _ _ _ _ _).1
    let u := fun b x => (st.vst.word x).getD b zero
    let prevAlpha := (st.vst.alpha.drop (p.bound i)).take j
    let mcaBad : E → Bool := fun a => decide (¬ InterleavedLineMut (root r.D) (2 ^ r.D) (2 ^ roundDim p i)
      (roundThresh p ms i) (2 ^ (r.k - j - 1))
      (fun b x => foldRowsAll u prevAlpha (2 * b) x)
      (fun b x => foldRowsAll u prevAlpha (2 * b + 1) x) a)
    let rem := p.n - (st.vst.alpha.length + 1)
    have hrem : p.n - st.vst.alpha.length = rem + 1 := by
      have h1 := bound_succ p i hi
      have h2 := bound_mono p (show i + 1 ≤ p.rounds.length by omega)
      have h3 := ok.varsEq
      dsimp only [rem]
      omega
    let scBad : E → Bool := fun a => L.any fun T =>
      decide (step2 st.vst.claim c0 c2 a =
        wsum (foldLow st.W_cur a) (foldLow (foldAll T prevAlpha) a) (2 ^ rem))
    have hsub : ∀ a : E,
        Live p S root ms ok (stepR p S root ms ok st (.fold i j) (.poly c0 c2) (.fe a)) →
        (mcaBad a || scBad a) = true := by
      intro a hlive
      simp only [stepR, hst, hi, hlt, true_and, ↓reduceDIte] at hlive
      have hns : (if j + 1 < r.k then Stage.folding i (j + 1) else Stage.folding i r.k) =
          Stage.folding i (j + 1) := by
        have hrk : r.k = (p.rounds[i]!).k := rfl
        split
        · rfl
        · congr 1; omega
      rw [hns] at hlive
      obtain ⟨_, _, hcase⟩ := hlive
      rcases hcase with hng | ⟨T, hT, heq⟩
      · simp only [Bool.or_eq_true, mcaBad, decide_eq_true_eq]
        left
        intro hmut
        exact hng ⟨hnotLive.1, hmut⟩
      · simp only [Bool.or_eq_true, scBad, List.any_eq_true, decide_eq_true_eq]
        right
        refine ⟨T, hT, ?_⟩
        simp only [vstep, List.length_append, List.length_singleton] at heq
        rw [drop_take_snoc _ _ _ _ halen, foldAll_snoc] at heq
        exact heq.symm
    have hmcaCount : S.countP mcaBad * 3 ≤ 2 ^ r.D * (2 * ms i + 1) ^ 3 * 2 ^ roundE p i :=
      hmca i hi (2 ^ (r.k - j - 1)) (fun b x => foldRowsAll u prevAlpha (2 * b) x)
        (fun b x => foldRowsAll u prevAlpha (2 * b + 1) x)
    have hscCount : S.countP scBad ≤ L.length * 2 := by
      apply countP_any_le S L _ 2
      intro T hT
      have hne := hnotLive.2 T hT
      rw [hrem] at hne
      exact step2_roots_le_two S ok.nodup st.W_cur (foldAll T prevAlpha) rem st.vst.claim c0 c2 hne
    simp only [PhaseBound, coinsOf, List.countP_map]
    have hmono : S.countP ((fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.fold i j) (.poly c0 c2) c))) ∘ Coin.fe) ≤
        S.countP (fun a => mcaBad a || scBad a) :=
      List.countP_mono_left fun a _ ha => hsub a (of_decide_eq_true ha)
    have hor := countP_or_le S mcaBad scBad
    have hle1 : S.countP scBad * 3 ≤ 9 * ms i * 2 ^ roundE p i := by
      calc S.countP scBad * 3 ≤ (L.length * 2) * 3 := Nat.mul_le_mul_right 3 hscCount
        _ = 6 * L.length := by ac_rfl
        _ ≤ 6 * (ms i * 2 ^ roundE p i) := Nat.mul_le_mul_left 6 hLlen
        _ ≤ 9 * (ms i * 2 ^ roundE p i) := Nat.mul_le_mul_right _ (by decide)
        _ = 9 * ms i * 2 ^ roundE p i := by ac_rfl
    calc _ ≤ (S.countP mcaBad + S.countP scBad) * 3 := Nat.mul_le_mul_right 3 (Nat.le_trans hmono hor)
      _ = S.countP mcaBad * 3 + S.countP scBad * 3 := Nat.add_mul _ _ _
      _ ≤ 2 ^ r.D * (2 * ms i + 1) ^ 3 * 2 ^ roundE p i + 9 * ms i * 2 ^ roundE p i :=
          Nat.add_le_add hmcaCount hle1
  · have hall : ∀ c, decide (Live p S root ms ok (stepR p S root ms ok st (.fold i j) m c)) = false := by
      intro c
      refine decide_eq_false fun hlive => hcond ?_
      have hok : st.vst.ok = true := vstep_ok p root st.vst (.fold i j) m c (by rw [← stepR_vst p S root ms ok]; exact hlive.1)
      cases hst : st.stage <;> cases m <;> cases c <;> simp only [stepR, hst, Live] at hlive
      all_goals try exact hlive.2.elim
      rename_i i' j' c0 c2 a
      split at hlive
      · rename_i hc; obtain ⟨rfl, rfl, hi', hlt'⟩ := hc; exact ⟨hok, rfl, hi', hlt', c0, c2, rfl⟩
      · exact hlive.2.elim
    simp only [hall]
    exact phaseBound_false p S ms (.fold i j)

open Classical in
/-- Flip bound for `.ood i`: pairwise root collisions among round `i + 1`'s Johnson list `L_{i+1}`
at `powPt ζ (roundDim p i)`. -/
theorem flip_ood (ok : PlanRbrOk p S root ms)
    (st : RSt E) (hdead : ¬ Live p S root ms ok st)
    (i : Nat) (m : Msg E) :
    PhaseBound p S ms (.ood i) (fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.ood i) m c))) := by
  by_cases hcond : st.vst.ok = true ∧ st.stage = .folding i (p.rounds[i]!).k ∧
      i + 1 < p.rounds.length ∧ ∃ g, m = .word g
  · obtain ⟨hok, hst, hi1, g, rfl⟩ := hcond
    have hi : i < p.rounds.length := by omega
    have hnotLive : st.goodFold ∧ ∀ T ∈ roundList p S root ms ok i hi st.vst.word,
        wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take (p.rounds[i]!).k))
          (2 ^ (p.n - st.vst.alpha.length)) ≠ st.vst.claim := by
      refine ⟨Classical.byContradiction fun hng => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inl hng⟩⟩,
        fun T hT heq => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inr ⟨T, hT, heq⟩⟩⟩⟩
    let L1 := roundList p S root ms ok (i + 1) hi1 g
    have hL1 : L1.length ≤ ms (i + 1) * 2 ^ roundE p (i + 1) :=
      (interleavedList_spec _ _ _ _ _ _ _ _ _).1
    have hL1can : ∀ T ∈ L1, canonTab ((p.rounds[i + 1]!).k + roundDim p (i + 1)) T = T :=
      fun T hT => ((interleavedList_spec _ _ _ _ _ _ _ _ _).2.1 T hT).1
    have hdimEq : (p.rounds[i + 1]!).k + roundDim p (i + 1) = roundDim p i :=
      roundDim_prev p ok.varsEq (i + 1) hi1
    let oodBad : E → Bool := fun ζ =>
      L1.any fun T₁ => L1.any fun T₂ =>
        decide (T₁ ≠ T₂) && decide (mle T₁ (powPt ζ (roundDim p i)) = mle T₂ (powPt ζ (roundDim p i)))
    have hsub : ∀ ζ : E,
        Live p S root ms ok (stepR p S root ms ok st (.ood i) (.word g) (.fe ζ)) →
        oodBad ζ = true := by
      intro ζ hlive
      simp only [stepR, hst, hi1, true_and, ↓reduceDIte] at hlive
      obtain ⟨_, _, hcase⟩ := hlive
      rcases hcase with ⟨T₁, hT₁, T₂, hT₂, hne, heq⟩ | hng | ⟨T, hT, heq⟩
      · simp only [oodBad, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨T₁, hT₁, T₂, hT₂, hne, heq⟩
      · exact (hng hnotLive.1).elim
      · exact (hnotLive.2 T hT heq).elim
    have hcount : S.countP oodBad ≤ L1.length * (L1.length * 2 ^ roundDim p i) := by
      apply countP_any_le S L1 _ (L1.length * 2 ^ roundDim p i)
      intro T₁ hT₁
      apply countP_any_le S L1 _ (2 ^ roundDim p i)
      intro T₂ hT₂
      by_cases heq : T₁ = T₂
      · simp [heq]
      · have hneB : ∃ b, b < 2 ^ roundDim p i ∧ T₁ b ≠ T₂ b := by
          apply Classical.byContradiction; intro hall
          apply heq
          rw [← hL1can T₁ hT₁, ← hL1can T₂ hT₂, hdimEq]
          funext b
          unfold canonTab
          split
          · rename_i hlt; exact Classical.byContradiction fun h => hall ⟨b, hlt, h⟩
          · rfl
        refine Nat.le_trans (List.countP_mono_left fun ζ _ h => by
          simp only [Bool.and_eq_true] at h; exact h.2) (ood_pair_roots_le S ok.nodup (roundDim p i) T₁ T₂ hneB)
    simp only [PhaseBound, coinsOf, List.countP_map]
    have hmono : S.countP ((fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.ood i) (.word g) c))) ∘ Coin.fe) ≤
        S.countP oodBad :=
      List.countP_mono_left fun ζ _ hζ => hsub ζ (of_decide_eq_true hζ)
    calc _ ≤ L1.length * (L1.length * 2 ^ roundDim p i) := Nat.le_trans hmono hcount
      _ = L1.length ^ 2 * 2 ^ roundDim p i := by rw [Nat.pow_two, Nat.mul_assoc]
      _ ≤ (ms (i + 1) * 2 ^ roundE p (i + 1)) ^ 2 * 2 ^ (p.n - p.bound (i + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL1 2)
  · have hall : ∀ c, decide (Live p S root ms ok (stepR p S root ms ok st (.ood i) m c)) = false := by
      intro c
      refine decide_eq_false fun hlive => hcond ?_
      have hok : st.vst.ok = true := vstep_ok p root st.vst (.ood i) m c (by rw [← stepR_vst p S root ms ok]; exact hlive.1)
      cases hst : st.stage <;> cases m <;> cases c <;> simp only [stepR, hst, Live] at hlive
      all_goals try exact hlive.2.elim
      rename_i i' j' g ζ
      split at hlive
      · rename_i hc; obtain ⟨rfl, rfl, hi1'⟩ := hc; exact ⟨hok, rfl, hi1', g, rfl⟩
      · exact hlive.2.elim
    simp only [hall]
    exact phaseBound_false p S ms (.ood i)

open Classical in
/-- Helper: if a `roundDim p i`-variable table `T'` agrees with round `i`'s folded word on at
least `roundThresh p ms i` places (each with row length `2^k_i`), under `GoodFold`, then some
`T ∈ roundList i` has `wsum W_cur (foldAll T a) = wsum W_cur T'`. -/
private theorem lift_to_roundList (ok : PlanRbrOk p S root ms) (i : Nat) (hi : i < p.rounds.length)
    (word : Nat → List E) (a : List E) (ha : a.length = (p.rounds[i]!).k)
    (hgf : InterleavedGoodFold (root (p.rounds[i]!).D) (2 ^ (p.rounds[i]!).D)
      (2 ^ roundDim p i) (roundThresh p ms i) (p.rounds[i]!).k
      (fun b x => (word x).getD b zero) a)
    (W_cur T' : Nat → E)
    (hge : roundThresh p ms i ≤ (List.range (2 ^ (p.rounds[i]!).D)).countP fun x =>
      decide ((word x).length = 2 ^ (p.rounds[i]!).k) &&
      decide (sumTo (fun b => CommRingOps.mul (eqTab a b) ((word x).getD b zero)) (2 ^ (p.rounds[i]!).k) =
        mle T' (powPt (ringPow (root (p.rounds[i]!).D) x) (roundDim p i)))) :
    ∃ T ∈ roundList p S root ms ok i hi word,
      wsum W_cur (foldAll T a) (2 ^ roundDim p i) = wsum W_cur T' (2 ^ roundDim p i) := by
  let r := p.rounds[i]!
  let good : Nat → Bool := fun x =>
    decide ((word x).length = 2 ^ r.k) &&
    decide (sumTo (fun b => CommRingOps.mul (eqTab a b) ((word x).getD b zero)) (2 ^ r.k) =
      mle T' (powPt (ringPow (root r.D) x) (roundDim p i)))
  let Sgood := (List.range (2 ^ r.D)).filter good
  have hSlen : roundThresh p ms i ≤ Sgood.length := by
    rw [← List.countP_eq_length_filter]; exact hge
  have hth : 2 ^ roundDim p i ≤ roundThresh p ms i := by
    have hdim := ok.dimLtD i hi
    have hm := ok.msPos i hi
    have hsq := (johnsonThreshold_iff r.D (roundE p i) (ms i) hm (roundThresh p ms i)).mp (Nat.le_refl _)
    have hpowD : 2 ^ r.D = 2 ^ roundDim p i * 2 ^ roundE p i := by
      unfold roundE roundDim; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2D : 2 ^ (2 * r.D) = 2 ^ r.D * 2 ^ roundDim p i * 2 ^ roundE p i := by
      rw [Nat.two_mul, Nat.pow_add]
      calc 2 ^ r.D * 2 ^ r.D = 2 ^ r.D * (2 ^ roundDim p i * 2 ^ roundE p i) := by rw [hpowD]
        _ = 2 ^ r.D * 2 ^ roundDim p i * 2 ^ roundE p i := (Nat.mul_assoc _ _ _).symm
    rw [hpow2D] at hsq
    have h1 : 2 ^ r.D * 2 ^ roundDim p i < roundThresh p ms i * roundThresh p ms i := by
      have hpe : 0 < 2 ^ roundE p i := Nat.two_pow_pos _
      have h2 : (2 * ms i + 1) ^ 2 * (2 ^ r.D * 2 ^ roundDim p i) ≤
          roundThresh p ms i ^ 2 * (2 * ms i) ^ 2 := by
        have : ((2 * ms i + 1) ^ 2 * (2 ^ r.D * 2 ^ roundDim p i)) * 2 ^ roundE p i ≤
            (roundThresh p ms i ^ 2 * (2 * ms i) ^ 2) * 2 ^ roundE p i := by
          simpa only [Nat.mul_assoc] using hsq
        exact Nat.le_of_mul_le_mul_right this hpe
      have hlt : (2 * ms i) ^ 2 * (2 ^ r.D * 2 ^ roundDim p i) <
          (2 * ms i + 1) ^ 2 * (2 ^ r.D * 2 ^ roundDim p i) := by
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        have hsqLt : 2 * ms i < 2 * ms i + 1 := Nat.lt_succ_self _
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_lt_mul_of_lt_of_lt hsqLt hsqLt
      have hlt2 := Nat.lt_of_lt_of_le hlt h2
      rw [Nat.pow_two (roundThresh p ms i), Nat.mul_comm (roundThresh p ms i * roundThresh p ms i)] at hlt2
      exact Nat.lt_of_mul_lt_mul_left hlt2
    have h3 : 2 ^ roundDim p i * 2 ^ roundDim p i < 2 ^ r.D * 2 ^ roundDim p i :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hdim) (Nat.two_pow_pos _)
    apply Classical.byContradiction; intro hlt
    have := Nat.mul_le_mul (Nat.le_of_not_le hlt) (Nat.le_of_not_le hlt)
    omega
  obtain ⟨Traw, hTfold, hTag⟩ := interleaved_lift_fold (root r.D) r.D (roundDim p i) (roundThresh p ms i)
    (ok.ptsInj i hi) hth r.k (fun b x => (word x).getD b zero) a ha hgf Sgood
    (List.Pairwise.filter _ List.nodup_range)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
    hSlen T' (fun x hx => by
      have hgx := (List.mem_filter.mp hx).2
      simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hgx
      rw [foldRowsAll_full_eq_sumTo, ha]
      exact hgx.2)
  have hagreeRow : roundThresh p ms i ≤ (List.range (2 ^ r.D)).countP (agreeRow (root r.D) r.k (roundDim p i) word Traw) := by
    refine Nat.le_trans hge (List.countP_mono_left fun x hx hgx => ?_)
    have hmem : x ∈ Sgood := List.mem_filter.mpr ⟨hx, hgx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgx
    refine decide_eq_true (List.ext_getElem (by simp [encRow, hgx.1, r]) fun b hb1 hb2 => ?_)
    have hb : b < 2 ^ r.k := by rw [hgx.1] at hb1; exact hb1
    have h1 : (word x)[b]'hb1 = (word x).getD b zero := by simp [List.getD_eq_getElem?_getD, hb1]
    rw [h1, hTag x hmem b hb]
    simp [encRow]
  obtain ⟨T, hTmem, hTeq⟩ := (interleavedList_spec _ _ _ _ _ _ _ _ _).2.2 Traw hagreeRow
  refine ⟨T, hTmem, ?_⟩
  unfold wsum
  apply sumTo_congr; intro j hj
  congr 1
  have hfoldEq : foldAll T a j = foldAll Traw a j := by
    rw [foldAll_eq_mle_low, foldAll_eq_mle_low]
    apply mle_congr; intro b hb
    apply hTeq
    show b + 2 ^ a.length * j < 2 ^ (r.k + roundDim p i)
    rw [ha, Nat.pow_add]
    have hmul : 2 ^ r.k * j + 2 ^ r.k ≤ 2 ^ r.k * 2 ^ roundDim p i := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have hb' : b < 2 ^ r.k := by rwa [ha] at hb
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hb' _) (by rw [Nat.add_comm]; exact hmul)
  rw [hfoldEq, hTfold j hj]

open Classical in
/-- Flip bound for `.query i` (both intermediate rounds with `.val y` and last round with `.final cs`). -/
theorem flip_query (ok : PlanRbrOk p S root ms) (W : Nat → E)
    (st : RSt E) (hinv : RInv p S root ms ok W st) (hdead : ¬ Live p S root ms ok st)
    (i : Nat) (m : Msg E) :
    PhaseBound p S ms (.query i) (fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.query i) m c))) := by
  by_cases hmid : st.vst.ok = true ∧ st.stage = .afterOod i ∧ i + 1 < p.rounds.length ∧ ∃ y, m = .val y
  · obtain ⟨hok, hst, hi1, y, rfl⟩ := hmid
    have hi : i < p.rounds.length := by omega
    obtain ⟨_, _, hstInv⟩ := hinv (by rw [hst]; exact Stage.noConfusion) hok
    rw [hst] at hstInv
    obtain ⟨_, halen, hgf, hood⟩ := hstInv
    have hnotLive : ¬ st.oodColl ∧ st.goodFold ∧ ∀ T ∈ roundList p S root ms ok i hi st.vst.word,
        wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take (p.rounds[i]!).k))
          (2 ^ roundDim p i) ≠ st.vst.claim := by
      have heqDim : p.n - st.vst.alpha.length = roundDim p i := by unfold roundDim; rw [halen]
      refine ⟨fun h => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inl h⟩⟩,
        Classical.byContradiction fun h => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inr (.inl h)⟩⟩,
        fun T hT heq => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inr (.inr ⟨T, hT, by rw [heqDim]; exact heq⟩)⟩⟩⟩
    let L1 := roundList p S root ms ok (i + 1) hi1 st.vst.next
    by_cases hexT : ∃ T' ∈ L1, mle T' (powPt st.vst.zeta (roundDim p i)) = y ∧
        wsum st.W_cur T' (2 ^ roundDim p i) = st.vst.claim
    · obtain ⟨T', hT'mem, hT'ood, hT'cl⟩ := hexT
      let r := p.rounds[i]!
      let aRound := (st.vst.alpha.drop (p.bound i)).take r.k
      have haLen : aRound.length = r.k := by
        have hb := bound_succ p i hi; simp [aRound, halen, hb, r]
      let good : Nat → Bool := fun x =>
        decide ((st.vst.word x).length = 2 ^ r.k) &&
        decide (sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word x).getD b zero)) (2 ^ r.k) =
          mle T' (powPt (ringPow (root r.D) x) (roundDim p i)))
      have hlt : (List.range (2 ^ r.D)).countP good < roundThresh p ms i := by
        apply Classical.byContradiction; intro hge
        obtain ⟨T, hTmem, hTwsum⟩ := lift_to_roundList p S root ms ok i hi st.vst.word aRound haLen
          (hgf.mp hnotLive.2.1) st.W_cur T' (Nat.le_of_not_lt hge)
        exact hnotLive.2.2 T hTmem (hTwsum.trans hT'cl)
      refine ⟨good, (List.range (2 ^ r.D)).countP good, Nat.le_refl _,
        lt_johnsonThreshold_sq r.D (roundE p i) (ms i) _ (ok.msPos i hi) hlt, ?_⟩
      intro w places hbad
      have hlive := of_decide_eq_true hbad
      have hnotLast : decide (i + 1 = p.rounds.length) = false := decide_eq_false (by omega)
      simp only [stepR, hst, hi1, and_self, ↓reduceIte, Live, vstep, hnotLast] at hlive
      obtain ⟨hok', _, hcase⟩ := hlive
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok'
      obtain ⟨_, ⟨hw0, hplen⟩, hrowOk⟩ := hok'
      refine ⟨hw0, ?_⟩
      rcases hcase with hoc | ⟨T'', hT''mem, hT''ood, hT''vals, _⟩
      · exact (hnotLive.1 hoc).elim
      · have hTeq : T'' = T' := by
          apply Classical.byContradiction; intro hne
          exact hnotLive.1 (hood.mpr ⟨T'', hT''mem, T', hT'mem, hne, hT''ood.trans hT'ood.symm⟩)
        subst hTeq
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
        have hq' : q < r.t := by dsimp only [r]; omega
        have hval := hT''vals q hq'
        have hptGet : (places.map fun x => ringPow (root r.D) x).getD q zero = ringPow (root r.D) places[q] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
            Option.map_some, Option.getD_some]
        have hvalGet : (places.map fun x => sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word x).getD b zero)) (2 ^ r.k)).getD q zero =
            sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word places[q]).getD b zero)) (2 ^ r.k) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
            Option.map_some, Option.getD_some]
        rw [hptGet, hvalGet] at hval
        have hrow := hrowOk places[q] (List.getElem_mem hq)
        simp only [good, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hrow.2, hval.symm⟩
    · refine ⟨fun _ => false, 0, by simp, by simp, fun w places hbad => ?_⟩
      have hlive := of_decide_eq_true hbad
      have hnotLast : decide (i + 1 = p.rounds.length) = false := decide_eq_false (by omega)
      simp only [stepR, hst, hi1, and_self, ↓reduceIte, Live, vstep, hnotLast] at hlive
      obtain ⟨_, _, hoc | ⟨T', hT'mem, hT'ood, _, hT'cl⟩⟩ := hlive
      · exact (hnotLive.1 hoc).elim
      · exact (hexT ⟨T', hT'mem, hT'ood, hT'cl⟩).elim
  · by_cases hlast : st.vst.ok = true ∧ st.stage = .folding i (p.rounds[i]!).k ∧
        i + 1 = p.rounds.length ∧ ∃ cs, m = .final cs
    · obtain ⟨hok, hst, hiLast, cs, rfl⟩ := hlast
      have hi : i < p.rounds.length := by omega
      obtain ⟨_, _, hstInv⟩ := hinv (by rw [hst]; exact Stage.noConfusion) hok
      rw [hst] at hstInv
      obtain ⟨_, _, halen, hgf⟩ := hstInv
      have hfinDim : roundDim p i = p.fin := by
        unfold roundDim; rw [hiLast]; have := ok.varsEq; omega
      have hnotLive : st.goodFold ∧ ∀ T ∈ roundList p S root ms ok i hi st.vst.word,
          wsum st.W_cur (foldAll T ((st.vst.alpha.drop (p.bound i)).take (p.rounds[i]!).k))
            (2 ^ p.fin) ≠ st.vst.claim := by
        have heqDim : p.n - st.vst.alpha.length = p.fin := by
          have hb := bound_succ p i hi; rw [hiLast] at hb; have := ok.varsEq; omega
        refine ⟨Classical.byContradiction fun h => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inl h⟩⟩,
          fun T hT heq => hdead ⟨hok, by rw [hst]; exact ⟨hi, .inr ⟨T, hT, by rw [heqDim]; exact heq⟩⟩⟩⟩
      by_cases hcsOk : cs.length = 2 ^ p.fin ∧ wsum st.W_cur (evalCube p.fin cs) (2 ^ p.fin) = st.vst.claim
      · obtain ⟨hcsLen, hcsCl⟩ := hcsOk
        let r := p.rounds[i]!
        let aRound := (st.vst.alpha.drop (p.bound i)).take r.k
        have haLen : aRound.length = r.k := by simp [aRound, halen, r]
        let good : Nat → Bool := fun x =>
          decide ((st.vst.word x).length = 2 ^ r.k) &&
          decide (sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word x).getD b zero)) (2 ^ r.k) =
            mle (evalCube p.fin cs) (powPt (ringPow (root r.D) x) (roundDim p i)))
        have hlt : (List.range (2 ^ r.D)).countP good < roundThresh p ms i := by
          apply Classical.byContradiction; intro hge
          obtain ⟨T, hTmem, hTwsum⟩ := lift_to_roundList p S root ms ok i hi st.vst.word aRound haLen
            (hgf.mp hnotLive.1) st.W_cur (evalCube p.fin cs) (Nat.le_of_not_lt hge)
          rw [hfinDim] at hTwsum
          exact hnotLive.2 T hTmem (hTwsum.trans hcsCl)
        refine ⟨good, (List.range (2 ^ r.D)).countP good, Nat.le_refl _,
          lt_johnsonThreshold_sq r.D (roundE p i) (ms i) _ (ok.msPos i hi) hlt, ?_⟩
        intro w places hbad
        have hlive := of_decide_eq_true hbad
        simp only [stepR, hst, hiLast, and_self, ↓reduceIte, Live, vstep, decide_true] at hlive
        obtain ⟨hok', _, _⟩ := hlive
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok'
        obtain ⟨⟨⟨_, ⟨hw0, _⟩, hrowOk⟩, _⟩, hagrees⟩ := hok'
        refine ⟨hw0, List.all_eq_true.mpr fun x hx => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
        have hrow := hrowOk places[q] (List.getElem_mem hq)
        have hag := hagrees q (List.mem_range.mpr hq)
        have hptGet : (places.map fun x => ringPow (root r.D) x).getD q zero = ringPow (root r.D) places[q] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
            Option.map_some, Option.getD_some]
        have hvalGet : (places.map fun x => sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word x).getD b zero)) (2 ^ r.k)).getD q zero =
            sumTo (fun b => CommRingOps.mul (eqTab aRound b) ((st.vst.word places[q]).getD b zero)) (2 ^ r.k) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
            Option.map_some, Option.getD_some]
        rw [hptGet, hvalGet] at hag
        simp only [good, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hrow.2, ?_⟩
        rw [hag, hfinDim]
        exact evalCoeffs_eq_mle_evalCube p.fin cs hcsLen _
      · refine ⟨fun _ => false, 0, by simp, by simp, fun w places hbad => ?_⟩
        have hlive := of_decide_eq_true hbad
        simp only [stepR, hst, hiLast, and_self, ↓reduceIte, Live, vstep, decide_true] at hlive
        obtain ⟨_, hcsLen, hcl⟩ := hlive
        have hdrop : st.vst.alpha.drop (p.bound p.rounds.length) = [] := by
          have hb := bound_succ p i hi; rw [hiLast] at hb
          exact List.drop_eq_nil_of_le (by omega)
        rw [hdrop, Nat.sub_zero] at hcl
        exact (hcsOk ⟨hcsLen, hcl⟩).elim
    · have hall : ∀ c, decide (Live p S root ms ok (stepR p S root ms ok st (.query i) m c)) = false := by
        intro c
        refine decide_eq_false fun hlive => ?_
        have hok : st.vst.ok = true := vstep_ok p root st.vst (.query i) m c (by rw [← stepR_vst p S root ms ok]; exact hlive.1)
        cases hst : st.stage <;> cases m <;> cases c <;> simp only [stepR, hst, Live] at hlive
        all_goals try exact hlive.2.elim
        · rename_i i' j' cs w places
          split at hlive
          · rename_i hc; obtain ⟨rfl, rfl, hlast'⟩ := hc; exact hlast ⟨hok, hst, hlast', cs, rfl⟩
          · exact hlive.2.elim
        · rename_i i' y w places
          split at hlive
          · rename_i hc; obtain ⟨rfl, hmid'⟩ := hc; exact hmid ⟨hok, hst, hmid', y, rfl⟩
          · exact hlive.2.elim
      simp only [hall]
      exact phaseBound_false p S ms (.query i)

open Classical in
/-- Flip bound for `.gam i`: each `T' ∈ L_{i+1}` fails at least one claim, so at most `t_i + 1`
values of `g` match the batched claim, giving `l_{i+1} · (t_i + 1) ≤ l_{i+1} · (t_i + 2)`. -/
theorem flip_gam (ok : PlanRbrOk p S root ms) (W : Nat → E)
    (st : RSt E) (hinv : RInv p S root ms ok W st) (hdead : ¬ Live p S root ms ok st)
    (i : Nat) (m : Msg E) :
    PhaseBound p S ms (.gam i) (fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.gam i) m c))) := by
  by_cases hcond : st.vst.ok = true ∧ st.stage = .afterQuery i ∧ i + 1 < p.rounds.length ∧ m = .none
  · obtain ⟨hok, hst, hi1, rfl⟩ := hcond
    obtain ⟨_, _, hstInv⟩ := hinv (by rw [hst]; exact Stage.noConfusion) hok
    rw [hst] at hstInv
    obtain ⟨_, halen, hvalsLen, hptsLen⟩ := hstInv
    let L1 := roundList p S root ms ok (i + 1) hi1 st.vst.next
    have hL1 : L1.length ≤ ms (i + 1) * 2 ^ roundE p (i + 1) :=
      (interleavedList_spec _ _ _ _ _ _ _ _ _).1
    have hnotLive : ∀ T' ∈ L1,
        wsum st.W_cur T' (2 ^ roundDim p i) ≠ st.vst.claim ∨
        mle T' (powPt st.vst.zeta (roundDim p i)) ≠ st.vst.oodv ∨
        ∃ q, q < (p.rounds[i]!).t ∧
          mle T' (powPt (st.vst.pts.getD q zero) (roundDim p i)) ≠ st.vst.vals.getD q zero := by
      intro T' hT'
      apply Classical.byContradiction; intro hnot
      apply hdead
      refine ⟨hok, ?_⟩
      rw [hst]
      refine ⟨hi1, .inr ⟨T', hT', ?_, ?_, ?_⟩⟩
      · exact Classical.byContradiction fun h => hnot (.inr (.inl h))
      · intro q hq; exact Classical.byContradiction fun h => hnot (.inr (.inr ⟨q, hq, h⟩))
      · exact Classical.byContradiction fun h => hnot (.inl h)
    let gamBad : E → Bool := fun g => L1.any fun T' =>
      decide (add st.vst.claim (batchTerm g st.vst.vals st.vst.oodv) =
        wsum (fun j => add (st.W_cur j) (batchWeight (roundDim p i) g st.vst.zeta st.vst.pts j)) T' (2 ^ roundDim p i))
    have hsub : ∀ g : E,
        Live p S root ms ok (stepR p S root ms ok st (.gam i) .none (.fe g)) →
        gamBad g = true := by
      intro g hlive
      simp only [stepR, hst, hi1, and_self, ↓reduceIte, Live, vstep] at hlive
      obtain ⟨_, _, hng | ⟨T', hT', heq⟩⟩ := hlive
      · exact (hng trivial).elim
      · simp only [gamBad, List.any_eq_true, decide_eq_true_eq]
        refine ⟨T', hT', ?_⟩
        simp only [List.take_zero, foldAll] at heq
        have heqDim : p.n - st.vst.alpha.length = roundDim p i := by unfold roundDim; rw [halen]
        rw [heqDim] at heq
        exact heq.symm
    have hcount : S.countP gamBad ≤ L1.length * ((p.rounds[i]!).t + 1) := by
      apply countP_any_le S L1 _ ((p.rounds[i]!).t + 1)
      intro T' hT'
      have hfail := hnotLive T' hT'
      rw [← hptsLen] at hfail ⊢
      exact batchTerm_roots_le S ok.nodup st.W_cur T' (roundDim p i) st.vst.claim st.vst.zeta
        st.vst.oodv st.vst.vals st.vst.pts (hvalsLen.trans hptsLen.symm) hfail
    simp only [PhaseBound, coinsOf, List.countP_map]
    have hmono : S.countP ((fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.gam i) .none c))) ∘ Coin.fe) ≤
        S.countP gamBad :=
      List.countP_mono_left fun g _ hg => hsub g (of_decide_eq_true hg)
    calc _ ≤ L1.length * ((p.rounds[i]!).t + 1) := Nat.le_trans hmono hcount
      _ ≤ (ms (i + 1) * 2 ^ roundE p (i + 1)) * ((p.rounds[i]!).t + 2) :=
          Nat.mul_le_mul hL1 (by omega)
  · have hall : ∀ c, decide (Live p S root ms ok (stepR p S root ms ok st (.gam i) m c)) = false := by
      intro c
      refine decide_eq_false fun hlive => hcond ?_
      have hok : st.vst.ok = true := vstep_ok p root st.vst (.gam i) m c (by rw [← stepR_vst p S root ms ok]; exact hlive.1)
      cases hst : st.stage <;> cases m <;> cases c <;> simp only [stepR, hst, Live] at hlive
      all_goals try exact hlive.2.elim
      rename_i i' g
      split at hlive
      · rename_i hc; obtain ⟨rfl, hi1'⟩ := hc; exact ⟨hok, rfl, hi1', rfl⟩
      · exact hlive.2.elim
    simp only [hall]
    exact phaseBound_false p S ms (.gam i)

open Classical in
/-- Flip bound for `.fin j`: degree-2 sum-check on the final polynomial (`≤ 2` roots). -/
theorem flip_fin (ok : PlanRbrOk p S root ms) (W : Nat → E)
    (st : RSt E) (hinv : RInv p S root ms ok W st) (hdead : ¬ Live p S root ms ok st)
    (j : Nat) (m : Msg E) :
    PhaseBound p S ms (.fin j) (fun c => decide (Live p S root ms ok (stepR p S root ms ok st (.fin j) m c))) := by
  by_cases hcond : st.vst.ok = true ∧ st.stage = .finalizing j ∧ j < p.fin ∧ ∃ c0 c2, m = .poly c0 c2
  · obtain ⟨hok, hst, hlt, c0, c2, rfl⟩ := hcond
    obtain ⟨_, _, hstInv⟩ := hinv (by rw [hst]; exact Stage.noConfusion) hok
    rw [hst] at hstInv
    obtain ⟨_, halen, htabLen⟩ := hstInv
    have hne : wsum st.W_cur (foldAll (evalCube p.fin st.vst.table) (st.vst.alpha.drop (p.bound p.rounds.length)))
        (2 ^ (p.fin - j)) ≠ st.vst.claim :=
      fun heq => hdead ⟨hok, by rw [hst]; exact ⟨htabLen, heq⟩⟩
    have hrem : p.fin - j = (p.fin - (j + 1)) + 1 := by omega
    rw [hrem] at hne
    have hroots := step2_roots_le_two S ok.nodup st.W_cur
      (foldAll (evalCube p.fin st.vst.table) (st.vst.alpha.drop (p.bound p.rounds.length)))
      (p.fin - (j + 1)) st.vst.claim c0 c2 hne
    simp only [PhaseBound, coinsOf, List.countP_map]
    refine Nat.le_trans (List.countP_mono_left fun a _ ha => ?_) hroots
    have hlive := of_decide_eq_true ha
    simp only [stepR, hst, hlt, and_self, ↓reduceIte, Live, vstep] at hlive
    have hdrop : (st.vst.alpha ++ [a]).drop (p.bound p.rounds.length) =
        st.vst.alpha.drop (p.bound p.rounds.length) ++ [a] :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop, foldAll_snoc] at hlive
    exact decide_eq_true hlive.2.2.symm
  · have hall : ∀ c, decide (Live p S root ms ok (stepR p S root ms ok st (.fin j) m c)) = false := by
      intro c
      refine decide_eq_false fun hlive => hcond ?_
      have hok : st.vst.ok = true := vstep_ok p root st.vst (.fin j) m c (by rw [← stepR_vst p S root ms ok]; exact hlive.1)
      cases hst : st.stage <;> cases m <;> cases c <;> simp only [stepR, hst, Live] at hlive
      all_goals try exact hlive.2.elim
      rename_i j' c0 c2 a
      split at hlive
      · rename_i hc; obtain ⟨rfl, hlt'⟩ := hc; exact ⟨hok, rfl, hlt', c0, c2, rfl⟩
      · exact hlive.2.elim
    simp only [hall]
    exact phaseBound_false p S ms (.fin j)

/-! ### Main theorem: `Opening.OpeningSound` from `InterleavedLineMca` alone -/

open Classical in
/-- **Interleaved WHIR round-by-round soundness theorem (`openingSound_of_lineMca`).**
Discharges `Opening.OpeningSound p S root ms False` completely from `PlanRbrOk p S root ms` and
the single-step Reed–Solomon line mutual correlated agreement bound `InterleavedLineMca` at each
round `i < p.rounds.length`. Every sum-check, OOD separation, batching, Johnson list, fold-lift,
and query bound is proved unconditionally in Core Lean 4. -/
theorem openingSound_of_lineMca (ok : PlanRbrOk p S root ms)
    (hmca : ∀ i, i < p.rounds.length →
      InterleavedLineMca S (root (p.rounds[i]!).D) (p.rounds[i]!).D (roundDim p i) (ms i)) :
    Opening.OpeningSound p S root ms False := by
  intro _ f0 W v
  let bad : Nat → List (Msg E × Coin E) → Msg E → Coin E → Bool := fun k pre m c =>
    if k < (phases p).length ∧ pre.length = k ∧ ¬ Live p S root ms ok (runR p S root ms ok f0 W v pre)
    then decide (Live p S root ms ok (stepR p S root ms ok (runR p S root ms ok f0 W v pre) ((phases p)[k]!) m c))
    else false
  refine ⟨bad, ?_, ?_⟩
  · intro tr hacc
    have hlenTr : tr.length = (phases p).length := by
      unfold accepts at hacc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact hacc.1.1.2
    by_cases hinit : Live p S root ms ok (runR p S root ms ok f0 W v [])
    · left
      simp only [runR, List.zip_nil_right, List.foldl_nil, Live, RSt.init, true_and,
        List.take_zero, foldAll, List.length_nil, Nat.sub_zero] at hinit
      obtain ⟨_, hng | ⟨T, hTmem, hTwsum⟩⟩ := hinit
      · exact (hng trivial).elim
      · refine ⟨T, ?_, hTwsum⟩
        have hagree := ((interleavedList_spec _ _ _ _ _ _ _ _ _).2.1 T hTmem).2
        have hdim0 : roundDim p 0 = p.n - (p.rounds[0]!).k := by
          unfold roundDim; rw [bound_succ p 0 ok.roundsPos, bound_zero, Nat.zero_add]
        have he0 : roundE p 0 = (p.rounds[0]!).D - (p.n - (p.rounds[0]!).k) := by
          unfold roundE; rw [bound_succ p 0 ok.roundsPos, bound_zero, Nat.zero_add]
        have hsq := (johnsonThreshold_iff (p.rounds[0]!).D (roundE p 0) (ms 0) (ok.msPos 0 ok.roundsPos) _).mp hagree
        unfold Close
        dsimp only
        rw [← hdim0]
        exact hsq
    · right
      have hfinal := accepts_implies_live p S root ms ok f0 W v tr hacc
      have hfind : ∀ n, n ≤ tr.length → Live p S root ms ok (runR p S root ms ok f0 W v (tr.take n)) →
          ∃ k, ∃ hk : k < n, ¬ Live p S root ms ok (runR p S root ms ok f0 W v (tr.take k)) ∧
            Live p S root ms ok (runR p S root ms ok f0 W v (tr.take (k + 1))) := by
        intro n
        induction n with
        | zero => intro _ h0; exact (hinit h0).elim
        | succ n ih =>
          intro hle hsucc
          by_cases hn : Live p S root ms ok (runR p S root ms ok f0 W v (tr.take n))
          · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hn
            exact ⟨k, by omega, h1, h2⟩
          · exact ⟨n, Nat.lt_succ_self n, hn, hsucc⟩
      obtain ⟨k, hk, hkDead, hkLive⟩ := hfind tr.length (Nat.le_refl _) (by simpa using hfinal)
      refine ⟨k, hk, ?_⟩
      have htakeLen : (tr.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
      have hsnoc : tr.take (k + 1) = tr.take k ++ [tr[k]'hk] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      rw [hsnoc, runR_snoc p S root ms ok f0 W v (tr.take k) (tr[k]'hk).1 (tr[k]'hk).2
        (by rw [htakeLen]; omega), htakeLen] at hkLive
      simp only [bad, show k < (phases p).length by omega, htakeLen, hkDead, not_false_eq_true,
        and_self, ↓reduceIte, decide_eq_true_eq]
      exact hkLive
  · intro k pre m hk
    by_cases hact : pre.length = k ∧ ¬ Live p S root ms ok (runR p S root ms ok f0 W v pre)
    · have hbadEq : bad k pre m = fun c =>
          decide (Live p S root ms ok (stepR p S root ms ok (runR p S root ms ok f0 W v pre) ((phases p)[k]!) m c)) := by
        funext c; simp [bad, hk, hact.1, hact.2]
      rw [hbadEq]
      have hinv := runR_inv p S root ms ok f0 W v pre
      cases hph : (phases p)[k]! with
      | fold i j => exact flip_fold p S root ms ok W hmca _ hinv hact.2 i j m
      | ood i => exact flip_ood p S root ms ok _ hact.2 i m
      | query i => exact flip_query p S root ms ok W _ hinv hact.2 i m
      | gam i => exact flip_gam p S root ms ok W _ hinv hact.2 i m
      | fin j => exact flip_fin p S root ms ok W _ hinv hact.2 j m
    · have hbadEq : bad k pre m = fun _ => false := by
        funext c; simp [bad, hk, hact]
      rw [hbadEq]
      exact phaseBound_false p S ms ((phases p)[k]!)

/-! ## 6. Unique decoding: at most one table in the list -/

/-- In unique decoding (`2 eErr + 2^dim ≤ 2^D`), the canonical decoding list has length at most `1`. -/
theorem exists_ud_list (w : E) (D k dim eErr : Nat) (hinj : PtsInj w (2 ^ D))
    (hud : 2 * eErr + 2 ^ dim ≤ 2 ^ D) (f : Nat → List E) :
    ∃ L : List (Nat → E), L.length ≤ 1 ∧
      (∀ T ∈ L, canonTab (k + dim) T = T ∧
        2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T)) ∧
      (∀ T, 2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T) →
        ∃ T' ∈ L, ∀ j, j < 2 ^ (k + dim) → T' j = T j) := by
  by_cases hex : ∃ T, 2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f T)
  · obtain ⟨T₀, hT₀⟩ := hex
    let Tcan := canonTab (k + dim) T₀
    have hcanAgree : 2 ^ D - eErr ≤ (List.range (2 ^ D)).countP (agreeRow w k dim f Tcan) := by
      refine Nat.le_trans hT₀ (Nat.le_of_eq ?_)
      congr 1; funext x; unfold agreeRow; rw [encRow_canonTab]
    refine ⟨[Tcan], Nat.le_refl 1, fun T hT => ?_, fun T hT => ?_⟩
    · simp only [List.mem_singleton] at hT; subst hT
      exact ⟨by funext j; by_cases hj : j < 2 ^ (k + dim) <;> simp [Tcan, canonTab, hj], hcanAgree⟩
    · refine ⟨Tcan, List.mem_singleton.mpr rfl, ?_⟩
      exact ud_unique_codeword w D k dim eErr hinj hud f Tcan T hcanAgree hT
  · exact ⟨[], Nat.zero_le 1, (fun _ h => by cases h), fun T hT => (hex ⟨T, hT⟩).elim⟩

end WhirRbr
end Algebra

/-! ## 7. Instantiation on every shipped plan (`plans` and `MultiPlan`) over `Ext` -/

/-- Every shipped plan in `SolanaLift.LastProof.plans` satisfies `PlanRbrOk` over `Ext`,
`Opening.alphabet`, `OracleView.roots`, and `Opening.msOf p`. -/
theorem plans_planRbrOk (p : Plan) (hp : p ∈ plans) :
    PlanRbrOk p Opening.alphabet OracleView.roots (Opening.msOf p) := by
  have hall : plans.all (fun q =>
      decide (0 < q.rounds.length) &&
      decide (q.bound q.rounds.length + q.fin = q.n) &&
      (List.range q.rounds.length).all fun i =>
        decide (q.n - q.bound (i + 1) < (q.rounds[i]!).D) &&
        decide ((q.rounds[i]!).D ≤ 27) &&
        decide (1 ≤ Opening.msOf q i)) = true := by
    decide +kernel
  have hq := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hq
  refine ⟨Opening.alphabet_nodup, hq.1.1, hq.1.2,
    fun i hi => (hq.2 i hi).1.1,
    fun i hi => (hq.2 i hi).2,
    fun i hi => roots_ptsInj _ (hq.2 i hi).1.2⟩

/-- Every `MultiPlan p` (a listed plan with column positions substituted) satisfies `PlanRbrOk`. -/
theorem multiPlan_planRbrOk {p : Plan} (hp : MultiPlan p) :
    PlanRbrOk p Opening.alphabet OracleView.roots (Opening.msOf p) := by
  obtain ⟨q, hq, eq⟩ := hp
  have hqMem : q ∈ plans := List.mem_append_right [plan6, plan7, plan8] hq
  have hok := plans_planRbrOk q hqMem
  rw [eq]
  exact ⟨hok.nodup, hok.roundsPos, hok.varsEq, hok.dimLtD, hok.msPos, hok.ptsInj⟩

/-- Kernel check of the ceiling certificates and the cross-multiplied
exceptional count for every round of every listed schedule. -/
theorem plans_dkt_count_le (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length) :
    dktCheck (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i) = true := by
  have hall : plans.all (fun q => (List.range q.rounds.length).all fun j =>
      dktCheck (q.rounds[j]!).D (roundDim q j) (Opening.msOf q j)) = true := by
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp hall p hp) i (List.mem_range.mpr hi)

/-- The exact interleaved count suffices for each fold of each listed plan. -/
theorem plans_lineMca_of_dkt (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length)
    (h : DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
      (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i)) :
    InterleavedLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
      (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i) :=
  lineMca_of_dkt Opening.alphabet_nodup Opening.mem_alphabet ((plans_planRbrOk p hp).ptsInj i hi)
    (plans_dkt_count_le p hp i hi) h

/-- **Main instantiation for every supported plan `p ∈ plans`:**
discharges `Opening.OpeningSound p Opening.alphabet OracleView.roots (Opening.msOf p) False`
from `DktLineMca` at each round alone. -/
theorem plans_openingSound_of_lineMca (p : Plan) (hp : p ∈ plans)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i)) :
    Opening.OpeningSound p Opening.alphabet OracleView.roots (Opening.msOf p) False :=
  openingSound_of_lineMca p Opening.alphabet OracleView.roots (Opening.msOf p)
    (plans_planRbrOk p hp) (fun i hi => plans_lineMca_of_dkt p hp i hi (hmca i hi))

/-- **Main instantiation for every `MultiPlan p` (the plans `RecordedOpening` runs on):**
discharges `RecordedOpening.sound` from `DktLineMca` alone. -/
theorem multiPlan_openingSound_of_lineMca {p : Plan} (hp : MultiPlan p)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i)) :
    Opening.OpeningSound p Opening.alphabet OracleView.roots (Opening.msOf p) False :=
  by
    obtain ⟨q, hq, eq⟩ := hp
    have mem : q ∈ plans := List.mem_append_right [plan6, plan7, plan8] hq
    rw [eq] at hmca ⊢
    exact plans_openingSound_of_lineMca q mem hmca

open Dsig.LastProof (Fits weightH combine valuesH truthsH CoinsH SentH Limbs) in
/-- For a fixed claim, choose the bad sets before reading the transcript.
The result gives both the exact count and the equation of the combined
claim with a close table when the opening succeeds outside those sets. -/
theorem opened_of_lineMca (p : Plan) (hp : p ∈ plans)
    (hmca : ∀ i, i < p.rounds.length →
      DktLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i))
    {pub : Nat → Limbs} {c : CoinsH Ext} (sent : SentH Ext) (hf : Fits p.k p.nch p.cols c)
    (f0 : Nat → List Ext) :
    ∃ bad : Nat → List (Msg Ext × Coin Ext) → Msg Ext → Coin Ext → Bool,
      (∀ i pre m, i < (phases p).length →
        let cs := coinsOf p alphabet ((phases p)[i]!)
        PhaseBound p alphabet (msOf p) ((phases p)[i]!) (bad i pre m) ∧
          2 ^ 128 * cs.countP (bad i pre m) ≤ cs.length) ∧
      ∀ tr, accepts p generators f0 (weightH p.k p.nch p.cols c)
        (combine c.gamma (valuesH p.nch pub p.cols c sent)) tr = true →
        (∃ T, Close p generators (msOf p 0) f0 T ∧
          combine c.gamma (valuesH p.nch pub p.cols c sent) = combine c.gamma (truthsH p.k p.nch T p.cols c)) ∨
        ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true :=
  Opening.opened_of_opening (pub := pub) p hp (plans_openingSound_of_lineMca p hp hmca) sent hf f0

/-! ## 8. A control -/

/-- `InterleavedLineMut` is false of a word that is no codeword, joined to the zero word, at `r = 1`:
the fold is the zero codeword on `S = [0, 1]`, and `u₀` takes the values `1` and `0` there, which no
constant does. So some challenges are exceptional, and `DktLineMca` bounds a set that is not
always empty. -/
#tooth tooth_lineMut_refuses :
    ¬ InterleavedLineMut (OracleView.roots 2) (2 ^ 2) (2 ^ 0) 2 1
        (fun _ x => if x = 0 then (CommRingOps.one : Ext) else CommRingOps.zero)
        (fun _ _ => CommRingOps.zero) CommRingOps.one := by
  intro h
  have hconst : ∀ (c y : Ext), UniPoly.evalCoeffs [c] y = c := fun c y => by
    simp only [UniPoly.evalCoeffs, mul_zero, add_zero]
  obtain ⟨U0, _, hlen, hag⟩ := h [0, 1] (by decide)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide)
    (by decide) (fun _ => [CommRingOps.zero]) (fun _ _ => rfl)
    (fun x _ b _ => by
      simp only [hconst, one_mul, zero_sub, add_right_neg])
  have hl : (U0 0).length = 1 := (hlen 0 (by decide)).1
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hl
  have h0 := (hag 0 (by simp) 0 (by decide)).1
  have h1 := (hag 1 (by simp) 0 (by decide)).1
  rw [hc, hconst] at h0 h1
  have h0' : (CommRingOps.one : Ext) = c := h0
  have h1' : (CommRingOps.zero : Ext) = c := h1
  exact LawfulIntegralDomain.zero_ne_one (h1'.trans h0'.symm)

end SolanaLift.LastProof.OpeningRbr

#assert_std_axioms
  SolanaLift.LastProof.OpeningRbr.opened_of_lineMca
  SolanaLift.LastProof.OpeningRbr.instLawfulFieldExt
  SolanaLift.LastProof.OpeningRbr.roots_ptsInj
  SolanaLift.LastProof.OpeningRbr.evalCoeffs_monoCoeffs_eq_mle
  SolanaLift.LastProof.OpeningRbr.evalCoeffs_eq_mle_evalCube
  SolanaLift.LastProof.OpeningRbr.eq_of_mle_powPt_roots
  SolanaLift.LastProof.OpeningRbr.mle_eqTab_powPt
  SolanaLift.LastProof.OpeningRbr.encRow_fold_eq_mle
  SolanaLift.LastProof.OpeningRbr.step2_roots_le_two
  SolanaLift.LastProof.OpeningRbr.batchTerm_roots_le
  SolanaLift.LastProof.OpeningRbr.exists_interleaved_list
  SolanaLift.LastProof.OpeningRbr.ud_unique_codeword
  SolanaLift.LastProof.OpeningRbr.interleavedLineMut_zero
  SolanaLift.LastProof.OpeningRbr.interleaved_lift_fold
  SolanaLift.LastProof.OpeningRbr.openingSound_of_lineMca
  SolanaLift.LastProof.OpeningRbr.lineMca_of_dkt
  SolanaLift.LastProof.OpeningRbr.plans_dkt_count_le
  SolanaLift.LastProof.OpeningRbr.plans_lineMca_of_dkt
  SolanaLift.LastProof.OpeningRbr.plans_planRbrOk
  SolanaLift.LastProof.OpeningRbr.multiPlan_planRbrOk
  SolanaLift.LastProof.OpeningRbr.plans_openingSound_of_lineMca
  SolanaLift.LastProof.OpeningRbr.multiPlan_openingSound_of_lineMca
  SolanaLift.LastProof.OpeningRbr.exists_ud_list
  SolanaLift.LastProof.OpeningRbr.tooth_lineMut_refuses

