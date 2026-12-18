import Dsig.Verifier.BinPcsCLoops

/-! # The compiled column checks are `BinPcsVerify.colsOk`

At the model instance (`BinPcsCModel.instModel`), for any statement words, proof and claims:

* `laneMle_model`: the compiled `laneMle` of claim `i` is the multilinear extension `mle` of its
  lanes at the first six coordinates of its point, from coordinate `l` on;
* `colsC_model`: `colsC` checks exactly `colsOk claims pf`, and does nothing else.

The hypotheses are what `claimsBad r claims = false` gives on a row with `rowOk` (at most
1,024 claims, each at a point of at least six coordinates). -/

namespace Dsig.Verifier.BinPcsCCols

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Spine.BinPcsVerify
open Dsig.Spine (bitsNat laneDot)
open Dsig.Category (mle)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

omit [Permutation] in
theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt h

omit [Permutation] in
theorem ofNat_add (a b : Nat) : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', ← Nat.add_mod]

omit [Permutation] in
theorem ofNat_mul (a b : Nat) : UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a * b) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', ← Nat.mul_mod]

/-- Lane `u` of claim `i` read by the compiled code (`pext 0 (64 i + u)`). -/
theorem pext_lane (i u : Nat) (hi : i < 2 ^ 24) (hu : u < 64) :
    Ops.pext (H := W) 0 (64 * UInt64.ofNat i + UInt64.ofNat u) = laneEvalsOf pf i u := by
  have h : (64 * UInt64.ofNat i + UInt64.ofNat u).toNat = 64 * i + u := by
    rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, ofNat_mul, ofNat_add, toNat_small (by omega)]
  show pextM pf 0 _ = _
  simp only [pextM, ↓reduceIte, h]
  rw [show (64 * i + u) / 64 = i by omega, show (64 * i + u) % 64 = u by omega]
  rfl

/-- **The compiled lane `mle`.** For claim `i`'s point `zs` (at least six coordinates), from
coordinate `l` with `l + m = 6`, at the lanes `off + 2^l y`: -/
theorem laneMle_model (i : Nat) (hi : i < 2 ^ 24) (zs : List E) (hz : (claims.getD i ([], zero)).1 = zs)
    (h6 : 6 ≤ zs.length) :
    ∀ (m l off : Nat), l + m = 6 → off < 2 ^ l →
      laneMle (H := W) (UInt64.ofNat i) (UInt64.ofNat l) (UInt64.ofNat off) (UInt64.ofNat (2 ^ l)) =
        mle ((zs.take 6).drop l) (fun bs => laneEvalsOf pf i (off + 2 ^ l * bitsNat bs))
  | 0, l, off, hl, hoff => by
    have hl6 : l = 6 := by omega
    subst hl6
    rw [laneMle]
    have hn : ¬ (UInt64.ofNat 6 < 6) := by decide
    simp only [hn, ↓reduceDIte]
    rw [pext_lane words pf claims i off hi (by omega)]
    have hd : (zs.take 6).drop 6 = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hd]
    simp only [mle, bitsNat, Nat.mul_zero, Nat.add_zero]
    rfl
  | m + 1, l, off, hl, hoff => by
    have hlt : l < 6 := by omega
    rw [laneMle]
    have hc : UInt64.ofNat l < 6 := UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small (by omega)]; simp; omega)
    simp only [hc, ↓reduceDIte]
    have e1 : UInt64.ofNat l + 1 = UInt64.ofNat (l + 1) := ofNat_add l 1
    have e2 : 2 * UInt64.ofNat (2 ^ l) = UInt64.ofNat (2 ^ (l + 1)) := by
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, Nat.pow_succ, Nat.mul_comm]
    have e3 : UInt64.ofNat off + UInt64.ofNat (2 ^ l) = UInt64.ofNat (off + 2 ^ l) := ofNat_add _ _
    rw [e1, e2, e3,
      laneMle_model i hi zs hz h6 m (l + 1) off (by omega) (by rw [Nat.pow_succ]; omega),
      laneMle_model i hi zs hz h6 m (l + 1) (off + 2 ^ l) (by omega) (by rw [Nat.pow_succ]; omega)]
    have hlz : l < (zs.take 6).length := by simp; omega
    rw [List.drop_eq_getElem_cons hlz]
    rw [mle, sub_eq_add']
    have hcpt : Ops.cpt (H := W) (UInt64.ofNat i) (UInt64.ofNat l) = (zs.take 6)[l] := by
      rw [m_cpt, toNat_small (by omega), toNat_small (by omega), hz, List.getElem_take,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    have f0 : (fun bs => laneEvalsOf pf i (off + 2 ^ (l + 1) * bitsNat bs)) =
        (fun bs => laneEvalsOf pf i (off + 2 ^ l * bitsNat (false :: bs))) := by
      funext bs; congr 1; simp only [bitsNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_comm 2 (bitsNat bs)]
    have f1 : (fun bs => laneEvalsOf pf i (off + 2 ^ l + 2 ^ (l + 1) * bitsNat bs)) =
        (fun bs => laneEvalsOf pf i (off + 2 ^ l * bitsNat (true :: bs))) := by
      funext bs; congr 1; simp only [bitsNat, ↓reduceIte, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
        Nat.mul_assoc, Nat.mul_comm 2 (bitsNat bs), Nat.add_assoc]
    rw [f0, f1, hcpt]
    rfl

omit [Permutation] in
theorem all_congr_mem {β : Type} (p q : β → Bool) : ∀ (l : List β), (∀ x ∈ l, p x = q x) → l.all p = l.all q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      all_congr_mem p q l fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- **The compiled column checks are `colsOk`**: for at most 1,024 claims, each at a point of at
least six coordinates, `colsC` leaves the token as it is but for `ok`, which it conjoins with
`colsOk claims pf`. -/
theorem colsC_model (hK : claims.length ≤ 1024) (h6 : ∀ cl ∈ claims, 6 ≤ cl.1.length) (tk : Tok) :
    colsC (H := W) tk = { tk with ok := tk.ok && colsOk claims pf } := by
  have hstep : ∀ i n (t : Tok), colsGo (H := W) i n t =
      if 0 < n then colsGo (H := W) (i + 1) (n - 1)
        ({ t with ok := t.ok && decide (add (show E from laneMle (H := W) i 0 0 1) (show E from Ops.cval (H := W) i) = zero) })
      else t := by
    intro i n t; rw [colsGo]; rfl
  have hloop := acc_loop _ _ hstep claims.length 0 tk (by simp; omega)
  have hK' : Ops.claim W 0 0 = UInt64.ofNat claims.length := rfl
  unfold colsC
  rw [hK', hloop, foldl_assert (fun j => decide (add (show E from laneMle (H := W) (UInt64.ofNat j) 0 0 1)
      (show E from Ops.cval (H := W) (UInt64.ofNat j)) = zero))]
  have hpt : ∀ j ∈ List.range' (UInt64.toNat 0) claims.length,
      decide (add (show E from laneMle (H := W) (UInt64.ofNat j) 0 0 1)
        (show E from Ops.cval (H := W) (UInt64.ofNat j)) = zero) =
      (let cl := claims.getD j ([], zero); decide (laneDot (cl.1.take 6) (laneEvalsOf pf j) = cl.2)) := by
    intro j hj
    rw [List.mem_range'] at hj
    have hj' : j < claims.length := by simp at hj; omega
    have hz6 : 6 ≤ (claims.getD j ([], zero)).1.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      exact h6 _ (List.getElem_mem hj')
    have hm := laneMle_model words pf claims j (by omega) _ rfl hz6 6 0 0 rfl (by decide)
    simp only [List.drop_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hm
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, show (UInt64.ofNat 1 : UInt64) = 1 from rfl] at hm
    rw [hm, decide_add_eq_zero, m_cval, toNat_small (by omega)]
    rfl
  rw [all_congr_mem _ _ _ hpt]
  unfold colsOk
  rw [List.range_eq_range']
  rfl

#assert_std_axioms pext_lane laneMle_model colsC_model

end Dsig.Verifier.BinPcsCCols
