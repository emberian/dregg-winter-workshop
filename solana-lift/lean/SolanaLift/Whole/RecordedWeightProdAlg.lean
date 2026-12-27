-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightHashRun

/-!
# Algebraic identities for the 7 weight products (`Wired.lean:539-640`)

Proves that each of the seven products emitted after `eqPowersExt` in `mainG`
equals the corresponding element of `Weight.groups c.gamma [1, 7, 3, 4 * p.nch, 1, 1]
((Weigh.closedH p.k p.nch p.cols c X S).drop 1) c.gamma`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Product 2: `carries`, `flags`, and `ofRow` -/

private theorem natToRing_add (a b : Nat) :
    (natToRing (a + b) : Ext) = add (natToRing a) (natToRing b) := by
  induction b with
  | zero =>
    change (natToRing a : Ext) = add (natToRing a) zero
    exact (add_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    change add one (natToRing (a + b)) = add (natToRing a) (add one (natToRing b))
    rw [ih]; field_alg

private theorem natToRing_mul (a b : Nat) :
    (natToRing (a * b) : Ext) = CommRingOps.mul (natToRing a) (natToRing b) := by
  induction b with
  | zero =>
    change (zero : Ext) = CommRingOps.mul (natToRing a) zero
    exact (mul_zero _).symm
  | succ b ih =>
    rw [Nat.mul_succ, natToRing_add, ih]
    change add (CommRingOps.mul (natToRing a) (natToRing b)) (natToRing a) =
      CommRingOps.mul (natToRing a) (add one (natToRing b))
    rw [left_distrib, mul_one, add_comm]

/-- One iteration (`id ∈ {0, 1, 2}`) of the inner carries loop equals `Weigh.carryOf β (eqTab xw) id`. -/
theorem carryPart_eq (β : Ext) (B : Nat → Ext) (id : Nat) :
    let d (j : Nat) := add (B (6 + 6 * id + 2 * j)) (CommRingOps.mul (ringPow β 64) (B (7 + 6 * id + 2 * j)))
    let p2 := add zero (d 2)
    let p1 := add (CommRingOps.mul p2 (natToRing 5)) (d 1)
    let p0 := add (CommRingOps.mul p1 (natToRing 5)) (d 0)
    let doubled := add p0 p0
    let fin := if 1 ≤ id then add doubled (CommRingOps.mul (CommRingOps.mul (ringPow β 32) (natToRing 250)) (B (23 + id)))
      else doubled
    fin = Weigh.carryOf β B id := by
  dsimp only
  unfold Weigh.carryOf
  simp only [sumTo, Nat.pow_zero, Nat.pow_one, show (5 : Nat) ^ 2 = 25 from rfl,
    show 2 * 1 = 2 from rfl, show 2 * 5 = 10 from rfl, show 2 * 25 = 50 from rfl]
  have h2 : (natToRing 2 : Ext) = add one one := by
    change add one (add one zero) = add one one; rw [add_zero]
  have h10 : (natToRing 10 : Ext) = CommRingOps.mul (natToRing 2) (natToRing 5) := natToRing_mul 2 5
  have h50 : (natToRing 50 : Ext) = CommRingOps.mul (natToRing 10) (natToRing 5) := natToRing_mul 10 5
  have hi0 : 7 + 6 * id + 2 * 0 = 6 + 6 * id + 2 * 0 + 1 := by omega
  have hi1 : 7 + 6 * id + 2 * 1 = 6 + 6 * id + 2 * 1 + 1 := by omega
  have hi2 : 7 + 6 * id + 2 * 2 = 6 + 6 * id + 2 * 2 + 1 := by omega
  rw [hi0, hi1, hi2, h50, h10, h2]
  generalize add (B (6 + 6 * id + 2 * 0)) (CommRingOps.mul (ringPow β 64) (B (6 + 6 * id + 2 * 0 + 1))) = d0
  generalize add (B (6 + 6 * id + 2 * 1)) (CommRingOps.mul (ringPow β 64) (B (6 + 6 * id + 2 * 1 + 1))) = d1
  generalize add (B (6 + 6 * id + 2 * 2)) (CommRingOps.mul (ringPow β 64) (B (6 + 6 * id + 2 * 2 + 1))) = d2
  generalize (natToRing 5 : Ext) = f5
  generalize (natToRing 250 : Ext) = f250
  generalize ringPow β 32 = b32
  by_cases h0 : id = 0
  · rw [ite_eq_right (by omega), ite_eq_left h0]
    field_alg
  · rw [ite_eq_left (by omega), ite_eq_right h0]
    field_alg

/-- Outer Horner loop in `β^128` over `id ∈ [2, 1, 0]` produces `Weigh.carriesW β xw`. -/
theorem carries_horner_eq (β : Ext) (xw : List Ext) :
    let c (id : Nat) := Weigh.carryOf β (eqTab xw) id
    add (CommRingOps.mul (add (CommRingOps.mul (add zero (c 2)) (ringPow β 128)) (c 1)) (ringPow β 128)) (c 0) =
      Weigh.carriesW β xw := by
  dsimp only
  unfold Weigh.carriesW Dsig.LastProof.comb3
  dsimp only
  have h256 : CommRingOps.mul (ringPow β 128) (ringPow β 128) = ringPow β 256 := by
    rw [← ringPow_add']
  rw [← h256]
  generalize ringPow β 128 = b128
  generalize Weigh.carryOf β (eqTab xw) 0 = c0
  generalize Weigh.carryOf β (eqTab xw) 1 = c1
  generalize Weigh.carryOf β (eqTab xw) 2 = c2
  field_alg

/-- Selector flags on block 31 (`Wired.lean:576-581`). -/
theorem row_flags_eq (γ : Ext) (xp : List Ext) (hxp : xp.length = 6) :
    let g := ringPow γ
    let f0 := add (CommRingOps.mul (g 6) (CommRingOps.sub one (xp[0]'(by omega)))) (CommRingOps.mul (g 7) (xp[0]'(by omega)))
    let f1 := add (CommRingOps.mul f0 (CommRingOps.sub one (xp[1]'(by omega))))
      (CommRingOps.mul (CommRingOps.mul (g 8) (CommRingOps.sub one (xp[0]'(by omega)))) (xp[1]'(by omega)))
    let f2 := CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul f1
      (CommRingOps.sub one (xp[2]'(by omega)))) (CommRingOps.sub one (xp[3]'(by omega))))
      (CommRingOps.sub one (xp[4]'(by omega)))) (CommRingOps.sub one (xp[5]'(by omega)))
    f2 = add (add (CommRingOps.mul (g 6) (eqTab xp 0)) (CommRingOps.mul (g 7) (eqTab xp 1)))
      (CommRingOps.mul (g 8) (eqTab xp 2)) := by
  rcases xp with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxp
  dsimp only
  simp only [eqTab, List.getElem_cons_zero, List.getElem_cons_succ, mul_one]
  repeat first | rw [ite_true] | rw [ite_false] | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  generalize ringPow γ 6 = g6; generalize ringPow γ 7 = g7; generalize ringPow γ 8 = g8
  field_alg

private theorem prod2_ring {E : Type} [LawfulCommRing E]
    (γ g2 al rp v q k w27 w31 p0 p1 p2 : E) :
    let g3 := CommRingOps.mul g2 γ
    let g4 := CommRingOps.mul g3 γ
    let g5 := CommRingOps.mul g4 γ
    let g6 := CommRingOps.mul g5 γ
    let g7 := CommRingOps.mul g6 γ
    let g8 := CommRingOps.mul g7 γ
    let flags := add (add (CommRingOps.mul g6 p0) (CommRingOps.mul g7 p1)) (CommRingOps.mul g8 p2)
    let ofRow := add (CommRingOps.mul (add (add (add (CommRingOps.mul g2 v) (CommRingOps.mul g3 q))
      (CommRingOps.mul g4 k)) (CommRingOps.mul g5 w27)) al) (CommRingOps.mul flags w31)
    CommRingOps.mul ofRow rp =
      CommRingOps.mul g2 (add (CommRingOps.mul (CommRingOps.mul v al) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul q al) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul k al) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul w27 al) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul w31 p0) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul w31 p1) rp) (CommRingOps.mul γ
        (add (CommRingOps.mul (CommRingOps.mul w31 p2) rp) (CommRingOps.mul γ zero)))))))))))))) := by
  dsimp only; field_alg

/-- Product 2 (`ofRow * atRow`) matches group 2 of `closedH`. -/
theorem prod2_eq (γ β : Ext) (X : Weigh.Pt Ext) (r : List Ext)
    (_hxp : X.p.length = 6) (hxr : X.r.length = r.length) :
    let al := Weigh.along β X.p
    let rp := Weigh.rowPart X r
    let val := Dsig.LastProof.comb3 β (fun e => eqTab X.w e)
    let quot := Dsig.LastProof.comb3 β (fun e => eqTab X.w (3 + e))
    let carr := Weigh.carriesW β X.w
    let kap := eqTab X.w 27
    let flags := add (add (CommRingOps.mul (ringPow γ 6) (eqTab X.p 0))
      (CommRingOps.mul (ringPow γ 7) (eqTab X.p 1))) (CommRingOps.mul (ringPow γ 8) (eqTab X.p 2))
    let ofRow := add (CommRingOps.mul (add (add (add (CommRingOps.mul (ringPow γ 2) val)
      (CommRingOps.mul (ringPow γ 3) quot)) (CommRingOps.mul (ringPow γ 4) carr))
      (CommRingOps.mul (ringPow γ 5) kap)) al) (CommRingOps.mul flags (eqTab X.w 31))
    CommRingOps.mul ofRow (eqPoints r X.r) =
      CommRingOps.mul (ringPow γ 2) (Dsig.LastProof.combine γ
        [CommRingOps.mul (CommRingOps.mul val al) rp,
         CommRingOps.mul (CommRingOps.mul quot al) rp,
         CommRingOps.mul (CommRingOps.mul carr al) rp,
         CommRingOps.mul (CommRingOps.mul kap al) rp,
         CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 0)) rp,
         CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 1)) rp,
         CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 2)) rp]) := by
  dsimp only
  have hrp : eqPoints r X.r = Weigh.rowPart X r := by
    unfold Weigh.rowPart
    rw [← mle_eqTab r X.r hxr.symm, mle_eqTab_comm r X.r hxr.symm]
  have hstep : ∀ n, ringPow γ (n + 1) = CommRingOps.mul (ringPow γ n) γ := fun n => by
    show CommRingOps.mul γ (ringPow γ n) = CommRingOps.mul (ringPow γ n) γ; exact mul_comm _ _
  rw [hrp, hstep 7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2]
  exact prod2_ring γ (ringPow γ 2) _ _ _ _ _ _ _ _ _ _

/-! ## Product 3: `ofWords * eq(sh, xr)` -/

private theorem prod3_ring {E : Type} [LawfulCommRing E] (γ g9 al msh w0 w1 w2 : E) :
    CommRingOps.mul (CommRingOps.mul (add (add (add zero (CommRingOps.mul g9 w0))
      (CommRingOps.mul (CommRingOps.mul g9 γ) w1))
      (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul g9 γ) γ) w2)) al) msh =
    CommRingOps.mul g9 (add (CommRingOps.mul (CommRingOps.mul w0 al) msh)
      (CommRingOps.mul γ (add (CommRingOps.mul (CommRingOps.mul w1 al) msh)
        (CommRingOps.mul γ (add (CommRingOps.mul (CommRingOps.mul w2 al) msh) (CommRingOps.mul γ zero)))))) := by
  field_alg

theorem prod3_eq (γ β : Ext) (X : Weigh.Pt Ext) (sl sh : List Ext)
    (hsh : X.r.length = sh.length) :
    let al := Weigh.along β X.p
    let ofW := CommRingOps.mul
      (add (add (add zero (CommRingOps.mul (ringPow γ 9) (Weigh.wordsFrom sl X.w 0)))
        (CommRingOps.mul (ringPow γ 10) (Weigh.wordsFrom sl X.w 1)))
        (CommRingOps.mul (ringPow γ 11) (Weigh.wordsFrom sl X.w 2))) al
    CommRingOps.mul ofW (eqPoints sh X.r) =
      CommRingOps.mul (ringPow γ 9) (Dsig.LastProof.combine γ
        [CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom sl X.w 0) al) (mle (eqTab X.r) sh),
         CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom sl X.w 1) al) (mle (eqTab X.r) sh),
         CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom sl X.w 2) al) (mle (eqTab X.r) sh)]) := by
  dsimp only
  have hsh' : eqPoints sh X.r = mle (eqTab X.r) sh := by
    rw [← mle_eqTab sh X.r hsh.symm, mle_eqTab_comm sh X.r hsh.symm]
  have hstep : ∀ n, ringPow γ (n + 1) = CommRingOps.mul (ringPow γ n) γ := fun n => by
    show CommRingOps.mul γ (ringPow γ n) = CommRingOps.mul (ringPow γ n) γ; exact mul_comm _ _
  rw [hsh', hstep 10, hstep 9]
  exact prod3_ring γ (ringPow γ 9) _ _ _ _ _

/-! ## Product 4: one-hot cells (`pairs`, `hot`, `gc`) -/

theorem pairOf_from_code (s xp : List Ext) (hxp : xp.length = 6) (i : Nat) (hi : 2 * i < s.length) :
    (if h1 : 2 * i + 1 < s.length then
      eqPoints [s[2 * i]'hi, s[2 * i + 1]'h1] (xp.take 2)
     else
      CommRingOps.mul (eqPoints [s[2 * i]'hi] [xp[0]'(by omega)]) (CommRingOps.sub one (xp[1]'(by omega)))) =
    Weigh.pairOf s (xp.take 2) i := by
  have hlen2 : (xp.take 2).length = 2 := by rw [List.length_take, hxp]; decide
  rw [Weigh.pairOf_eq s (xp.take 2) hlen2 i]
  have hget0 : s.getD (2 * i) zero = s[2 * i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  by_cases h1 : 2 * i + 1 < s.length
  · rw [dite_eq_left h1]
    have hget1 : s.getD (2 * i + 1) zero = s[2 * i + 1]'h1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    rw [hget0, hget1]
  · rw [dite_eq_right h1]
    have hget1 : s.getD (2 * i + 1) zero = zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hget0, hget1]
    rcases xp with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp at hxp
    · simp at hxp
    · simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_zero, List.getElem_cons_succ, eqPoints, eqBit]
      field_alg

private theorem sum_filter_buckets (nch slot : Nat) (hnch : nch ≤ 12) (hslot : slot < 4)
    (p : Nat → Ext) (blk : Nat → Ext) :
    let bucket (b : Nat) := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
    let bSum (b : Nat) := (bucket b).foldl (fun acc i => add acc (p i)) zero
    add (add (add zero (CommRingOps.mul (bSum 0) (blk 0))) (CommRingOps.mul (bSum 1) (blk 1)))
        (CommRingOps.mul (bSum 2) (blk 2)) =
      sumTo (fun i => CommRingOps.mul (p i) (blk ((12 * slot + i) / 16))) nch := by
  have haux : ∀ m, m ≤ nch →
      let bSum (b : Nat) := ((List.range m).filter fun i => (12 * slot + i) / 16 = b).foldl (fun acc i => add acc (p i)) zero
      add (add (add zero (CommRingOps.mul (bSum 0) (blk 0))) (CommRingOps.mul (bSum 1) (blk 1)))
          (CommRingOps.mul (bSum 2) (blk 2)) =
        sumTo (fun i => CommRingOps.mul (p i) (blk ((12 * slot + i) / 16))) m := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.filter_nil, List.foldl_nil, sumTo]
      field_alg
    | succ m ih =>
      have hlt3 : (12 * slot + m) / 16 < 3 := by omega
      have hfilt : ∀ b, ((List.range (m + 1)).filter fun i => (12 * slot + i) / 16 = b).foldl (fun acc i => add acc (p i)) zero =
          if (12 * slot + m) / 16 = b then
            add (((List.range m).filter fun i => (12 * slot + i) / 16 = b).foldl (fun acc i => add acc (p i)) zero) (p m)
          else
            ((List.range m).filter fun i => (12 * slot + i) / 16 = b).foldl (fun acc i => add acc (p i)) zero := by
        intro b
        rw [List.range_succ, List.filter_append]
        by_cases hb : (12 * slot + m) / 16 = b
        · rw [ite_eq_left hb, show List.filter (fun i => decide ((12 * slot + i) / 16 = b)) [m] = [m] by simp [hb],
              List.foldl_append, List.foldl_cons, List.foldl_nil]
        · rw [ite_eq_right hb, show List.filter (fun i => decide ((12 * slot + i) / 16 = b)) [m] = [] by simp [hb],
              List.append_nil]
      dsimp only
      rw [hfilt 0, hfilt 1, hfilt 2, show sumTo (fun i => CommRingOps.mul (p i) (blk ((12 * slot + i) / 16))) (m + 1) =
        add (sumTo (fun i => CommRingOps.mul (p i) (blk ((12 * slot + i) / 16))) m)
          (CommRingOps.mul (p m) (blk ((12 * slot + m) / 16))) from rfl, ← ih (by omega)]
      rcases (show (12 * slot + m) / 16 = 0 ∨ (12 * slot + m) / 16 = 1 ∨ (12 * slot + m) / 16 = 2 by omega) with
        h | h | h
      · rw [h]; simp only [ite_true, show ¬ (0 : Nat) = 1 by decide, show ¬ (0 : Nat) = 2 by decide, ite_false]; field_alg
      · rw [h]; simp only [ite_true, show ¬ (1 : Nat) = 0 by decide, show ¬ (1 : Nat) = 2 by decide, ite_false]; field_alg
      · rw [h]; simp only [ite_true, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, ite_false]; field_alg
  exact haux nch (Nat.le_refl _)

theorem combine_range_eq (γ : Ext) (f : Nat → Ext) (n : Nat) :
    Dsig.LastProof.combine γ ((List.range n).map f) =
      sumTo (fun i => CommRingOps.mul (ringPow γ i) (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Weigh.combine_cat, ih, List.length_map, List.length_range]
    show add _ (CommRingOps.mul (ringPow γ n) (add (f n) (CommRingOps.mul γ zero))) =
      add _ (CommRingOps.mul (ringPow γ n) (f n))
    rw [mul_zero, add_zero]

theorem hot_slot_eq (γ : Ext) (X : Weigh.Pt Ext) (s : List Ext) (nch slot : Nat)
    (hnch : nch ≤ 12) (hslot : slot < 4) :
    let pair (i : Nat) := CommRingOps.mul (Weigh.pairOf s (X.p.take 2) i) (ringPow γ i)
    let bucket (b : Nat) := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
    let bSum (b : Nat) := (bucket b).foldl (fun acc i =>
      add acc (CommRingOps.mul (pair i) (eqTab (X.p.drop 2) ((12 * slot + i) % 16)))) zero
    let slotVal := add (add (add zero (CommRingOps.mul (bSum 0) (eqTab X.w 28)))
      (CommRingOps.mul (bSum 1) (eqTab X.w 29))) (CommRingOps.mul (bSum 2) (eqTab X.w 30))
    slotVal = Dsig.LastProof.combine γ ((List.range nch).map fun i =>
      CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) i)
        (eqTab (X.p.drop 2) ((12 * slot + i) % 16))) (eqTab X.w (28 + (12 * slot + i) / 16))) := by
  dsimp only
  rw [sum_filter_buckets nch slot hnch hslot _ (fun b => eqTab X.w (28 + b)), combine_range_eq]
  refine sumTo_congr nch fun i _ => by field_alg

private theorem split4_ring {E : Type} [LawfulCommRing E] (g s0 s1 s2 s3 : E) :
    add (add (add s0 (CommRingOps.mul g s1)) (CommRingOps.mul (CommRingOps.mul g g) s2))
      (CommRingOps.mul (CommRingOps.mul g (CommRingOps.mul g g)) s3) =
    add s0 (CommRingOps.mul g (add s1 (CommRingOps.mul g (add s2 (CommRingOps.mul g s3))))) := by
  field_alg

private theorem prod4_ring {E : Type} [LawfulCommRing E] (gc g12 rp s0 s1 s2 s3 : E) :
    CommRingOps.mul (CommRingOps.mul (add (CommRingOps.mul (add (CommRingOps.mul (add (CommRingOps.mul
      (add zero s3) gc) s2) gc) s1) gc) s0) g12) rp =
    CommRingOps.mul g12 (CommRingOps.mul (add s0 (CommRingOps.mul gc
      (add s1 (CommRingOps.mul gc (add s2 (CommRingOps.mul gc s3)))))) rp) := by
  field_alg

theorem prod4_eq (γ : Ext) (X : Weigh.Pt Ext) (s r2 : List Ext) (nch : Nat)
    (hnch : 1 ≤ nch) (hnch12 : nch ≤ 12) (hr2 : X.r.length = r2.length) :
    let term (idx : Nat) :=
      CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) (idx % nch))
        (eqTab (X.p.drop 2) ((12 * (idx / nch) + idx % nch) % 16)))
        (eqTab X.w (28 + (12 * (idx / nch) + idx % nch) / 16))
    let slotVal (slot : Nat) := Dsig.LastProof.combine γ ((List.range nch).map fun i =>
      CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) i)
        (eqTab (X.p.drop 2) ((12 * slot + i) % 16))) (eqTab X.w (28 + (12 * slot + i) / 16)))
    let gc := ringPow γ nch
    let hot := add (CommRingOps.mul (add (CommRingOps.mul (add (CommRingOps.mul (add zero (slotVal 3)) gc)
      (slotVal 2)) gc) (slotVal 1)) gc) (slotVal 0)
    CommRingOps.mul (CommRingOps.mul hot (ringPow γ 12)) (eqPoints r2 X.r) =
      CommRingOps.mul (ringPow γ 12) (Dsig.LastProof.combine γ ((List.range (4 * nch)).map fun idx =>
        CommRingOps.mul (term idx) (Weigh.rowPart X r2))) := by
  dsimp only
  have hslot_eq : ∀ slot,
      Dsig.LastProof.combine γ ((List.range nch).map fun i =>
        CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) i)
          (eqTab (X.p.drop 2) ((12 * slot + i) % 16))) (eqTab X.w (28 + (12 * slot + i) / 16))) =
      Dsig.LastProof.combine γ ((List.range nch).map fun i =>
        CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) ((slot * nch + i) % nch))
          (eqTab (X.p.drop 2) ((12 * ((slot * nch + i) / nch) + (slot * nch + i) % nch) % 16)))
          (eqTab X.w (28 + (12 * ((slot * nch + i) / nch) + (slot * nch + i) % nch) / 16))) := by
    intro slot
    apply congrArg (Dsig.LastProof.combine γ)
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hmod : (slot * nch + i) % nch = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    have hdiv : (slot * nch + i) / nch = slot := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi', Nat.add_zero]
    rw [hmod, hdiv]
  have hsplit4 : ∀ f : Nat → Ext,
      Dsig.LastProof.combine γ ((List.range (4 * nch)).map f) =
        add (Dsig.LastProof.combine γ ((List.range nch).map f))
          (CommRingOps.mul (ringPow γ nch)
            (add (Dsig.LastProof.combine γ ((List.range nch).map fun i => f (1 * nch + i)))
              (CommRingOps.mul (ringPow γ nch)
                (add (Dsig.LastProof.combine γ ((List.range nch).map fun i => f (2 * nch + i)))
                  (CommRingOps.mul (ringPow γ nch)
                    (Dsig.LastProof.combine γ ((List.range nch).map fun i => f (3 * nch + i)))))))) := by
    intro f
    have hr : List.range (4 * nch) =
        List.range nch ++
        (List.range nch).map (1 * nch + ·) ++
        (List.range nch).map (2 * nch + ·) ++
        (List.range nch).map (3 * nch + ·) := by
      rw [show 4 * nch = ((nch + nch) + nch) + nch by omega,
          List.range_add, List.range_add, List.range_add]
      simp only [show 1 * nch = nch by omega, show 2 * nch = nch + nch by omega,
        show 3 * nch = nch + nch + nch by omega]
    rw [hr, List.map_append, List.map_append, List.map_append,
        Weigh.combine_cat, Weigh.combine_cat, Weigh.combine_cat]
    simp only [List.length_append, List.length_map, List.length_range, List.map_map, Function.comp_def]
    rw [show nch + nch + nch = nch + (nch + nch) by omega, ringPow_add', ringPow_add', ringPow_add']
    exact split4_ring (ringPow γ nch) _ _ _ _
  have hslot0 : Dsig.LastProof.combine γ ((List.range nch).map fun i =>
        CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) i)
          (eqTab (X.p.drop 2) ((12 * 0 + i) % 16))) (eqTab X.w (28 + (12 * 0 + i) / 16))) =
      Dsig.LastProof.combine γ ((List.range nch).map fun i =>
        CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) (i % nch))
          (eqTab (X.p.drop 2) ((12 * (i / nch) + i % nch) % 16)))
          (eqTab X.w (28 + (12 * (i / nch) + i % nch) / 16))) := by
    have h0 := hslot_eq 0
    simp only [Nat.zero_mul, Nat.zero_add] at h0
    exact h0
  have hcomb_mul : ∀ (l : List Ext) (c : Ext),
      Dsig.LastProof.combine γ (l.map (CommRingOps.mul · c)) = CommRingOps.mul (Dsig.LastProof.combine γ l) c := by
    intro l c
    induction l with
    | nil => simp [Dsig.LastProof.combine, UniPoly.evalCoeffs, zero_mul]
    | cons a l ih =>
      simp only [List.map_cons, Dsig.LastProof.combine, UniPoly.evalCoeffs] at ih ⊢
      rw [ih, right_distrib, mul_assoc]
  have hrp : eqPoints r2 X.r = Weigh.rowPart X r2 := by
    unfold Weigh.rowPart
    rw [← mle_eqTab r2 X.r hr2.symm, mle_eqTab_comm r2 X.r hr2.symm]
  have hmap_comp : ((List.range (4 * nch)).map fun idx =>
      CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) (idx % nch))
        (eqTab (X.p.drop 2) ((12 * (idx / nch) + idx % nch) % 16)))
        (eqTab X.w (28 + (12 * (idx / nch) + idx % nch) / 16))) (Weigh.rowPart X r2)) =
      ((List.range (4 * nch)).map fun idx =>
        CommRingOps.mul (CommRingOps.mul (Weigh.pairOf s (X.p.take 2) (idx % nch))
          (eqTab (X.p.drop 2) ((12 * (idx / nch) + idx % nch) % 16)))
          (eqTab X.w (28 + (12 * (idx / nch) + idx % nch) / 16))).map (CommRingOps.mul · (Weigh.rowPart X r2)) := by
    simp [List.map_map]
  rw [hrp, hmap_comp, hcomb_mul, hsplit4, hslot0, hslot_eq 1, hslot_eq 2, hslot_eq 3]
  exact prod4_ring (ringPow γ nch) (ringPow γ 12) (Weigh.rowPart X r2) _ _ _ _

/-! ## Product 5 (`ofPublic`), Product 6 (`off`), and `after` power -/

theorem after_pow_eq (γ : Ext) (nch : Nat) :
    let gc := ringPow γ nch
    let sq := CommRingOps.mul gc gc
    CommRingOps.mul (CommRingOps.mul sq sq) (ringPow γ 12) = ringPow γ (12 + 4 * nch) := by
  dsimp only
  rw [← ringPow_add', ← ringPow_add', ← ringPow_add']
  congr 1; omega

theorem pubRows_tail_eq (xr : List Ext) (hk : 5 ≤ xr.length) :
    CommRingOps.mul (xr[4]'(by omega))
      (Dsig.LastProof.prodTo (fun j => CommRingOps.sub one (xr.getD (5 + j) zero)) (xr.length - 5)) =
    eqTab (xr.drop 4) 1 := by
  have hcons : xr.drop 4 = xr[4]'(by omega) :: xr.drop 5 := by
    rw [List.drop_eq_getElem_cons (by omega)]
  rw [hcons]
  change CommRingOps.mul _ _ = CommRingOps.mul (if 1 % 2 = 1 then xr[4]'(by omega) else _) (eqTab (xr.drop 5) (1 / 2))
  rw [ite_eq_left rfl, show (1 : Nat) / 2 = 0 from rfl]
  apply congrArg (CommRingOps.mul _)
  have hmap : xr.drop 5 = (List.range (xr.length - 5)).map (fun j => xr.getD (5 + j) zero) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at hj; omega)]; rfl
  rw [hmap, Weigh.eqTab_range_zero]

theorem off_place7_eq (xp : List Ext) (hxp : xp.length = 6) :
    CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul
      (xp[0]'(by omega)) (xp[1]'(by omega))) (xp[2]'(by omega)))
      (CommRingOps.sub one (xp[3]'(by omega)))) (CommRingOps.sub one (xp[4]'(by omega))))
      (CommRingOps.sub one (xp[5]'(by omega))) = eqTab xp 7 := by
  rcases xp with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxp
  simp only [eqTab, List.getElem_cons_zero, List.getElem_cons_succ, mul_one]
  repeat first | rw [ite_true] | rw [ite_false] | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  field_alg

/-! ## Unpacking `Weight.groups` on `(Weigh.closedH ...).drop 1` -/

theorem groups_closedH (k nch : Nat) (cols : Option (Nat × Nat)) (c : Dsig.LastProof.CoinsH Ext)
    (X : Weigh.Pt Ext) (S : Weigh.Split k c) :
    let al := Weigh.along c.beta X.p
    let rp := Weigh.rowPart X c.r
    let val := Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)
    let quot := Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w (3 + e))
    let carr := Weigh.carriesW c.beta X.w
    let p1 := CommRingOps.mul c.gamma (mle (eqTab X.all) c.z)
    let p2 := CommRingOps.mul (ringPow c.gamma 2) (Dsig.LastProof.combine c.gamma
      [CommRingOps.mul (CommRingOps.mul val al) rp,
       CommRingOps.mul (CommRingOps.mul quot al) rp,
       CommRingOps.mul (CommRingOps.mul carr al) rp,
       CommRingOps.mul (CommRingOps.mul (eqTab X.w 27) al) rp,
       CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 0)) rp,
       CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 1)) rp,
       CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 2)) rp])
    let p3 := CommRingOps.mul (ringPow c.gamma 9) (Dsig.LastProof.combine c.gamma
      [CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 0) al) (mle (eqTab X.r) S.sh),
       CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 1) al) (mle (eqTab X.r) S.sh),
       CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 2) al) (mle (eqTab X.r) S.sh)])
    let p4 := CommRingOps.mul (ringPow c.gamma 12) (Dsig.LastProof.combine c.gamma
      ((List.range (4 * nch)).map fun i =>
        CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf c.s (X.p.take 2) (i % nch))
          (eqTab (X.p.drop 2) ((12 * (i / nch) + i % nch) % 16)))
          (eqTab X.w (28 + (12 * (i / nch) + i % nch) / 16))) (Weigh.rowPart X c.r2)))
    let p5 := CommRingOps.mul (ringPow c.gamma (12 + 4 * nch))
      (CommRingOps.mul (CommRingOps.mul val al) (CommRingOps.mul (mle (eqTab c.xi) (X.r.take 4)) (eqTab (X.r.drop 4) 1)))
    let p6 := CommRingOps.mul (ringPow c.gamma (13 + 4 * nch))
      (CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 7)) rp)
    let p7 := CommRingOps.mul (ringPow c.gamma (14 + 4 * nch))
      (Dsig.LastProof.combine c.gamma
        (((List.range Dsig.LastProof.nReads).map fun j =>
            CommRingOps.mul (Weigh.readWP X S.zw S.zp (Dsig.LastProof.hashRead j))
              (Weigh.rowsUp X.r S.zc.reverse (Dsig.LastProof.hashRead j).up)) ++
          match cols with
          | none => []
          | some (D, R) =>
            [CommRingOps.mul (CommRingOps.mul (Weigh.colWords X S.ke) (mle (eqTab X.p) S.ku))
              (CommRingOps.mul (mle (eqTab (X.r.take 6)) S.ki) (eqTab (X.r.drop 6) (D / 64))),
             CommRingOps.mul (CommRingOps.mul (Weigh.colWords X S.ke) (mle (eqTab X.p) S.ki))
              (CommRingOps.mul (mle (eqTab (X.r.take 6)) S.ku) (eqTab (X.r.drop 6) (R / 64)))]))
    groups c.gamma [1, 7, 3, 4 * nch, 1, 1] ((Weigh.closedH k nch cols c X S).drop 1) c.gamma =
      [(.product, p1), (.product, p2), (.product, p3), (.product, p4),
       (.product, p5), (.product, p6), (.product, p7)] := by
  dsimp only
  unfold Weigh.closedH
  simp only [groups, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
  have h1 : CommRingOps.mul c.gamma (ringPow c.gamma 1) = ringPow c.gamma 2 := rfl
  have h2 : CommRingOps.mul (ringPow c.gamma 2) (ringPow c.gamma 7) = ringPow c.gamma 9 := by
    rw [← ringPow_add']
  have h3 : CommRingOps.mul (ringPow c.gamma 9) (ringPow c.gamma 3) = ringPow c.gamma 12 := by
    rw [← ringPow_add']
  have h4 : CommRingOps.mul (ringPow c.gamma 12) (ringPow c.gamma (4 * nch)) = ringPow c.gamma (12 + 4 * nch) := by
    rw [← ringPow_add']
  have h5 : CommRingOps.mul (ringPow c.gamma (12 + 4 * nch)) (ringPow c.gamma 1) = ringPow c.gamma (13 + 4 * nch) := by
    rw [← ringPow_add']; congr 1; omega
  have h6 : CommRingOps.mul (ringPow c.gamma (13 + 4 * nch)) (ringPow c.gamma 1) = ringPow c.gamma (14 + 4 * nch) := by
    rw [← ringPow_add']; congr 1; omega
  have htake4 : ∀ (l1 l2 : List Ext), l1.length = 4 * nch → (l1 ++ l2).take (4 * nch) = l1 := fun l1 l2 hl => by
    rw [← hl, List.take_left]
  have hdrop4 : ∀ (l1 l2 : List Ext), l1.length = 4 * nch → (l1 ++ l2).drop (4 * nch) = l2 := fun l1 l2 hl => by
    rw [← hl, List.drop_left]
  have hlen4 : ((List.range (4 * nch)).map fun i =>
      CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf c.s (X.p.take 2) (i % nch))
        (eqTab (X.p.drop 2) ((12 * (i / nch) + i % nch) % 16)))
        (eqTab X.w (28 + (12 * (i / nch) + i % nch) / 16))) (Weigh.rowPart X c.r2)).length = 4 * nch := by
    simp
  rw [List.append_assoc, htake4 _ _ hlen4, hdrop4 _ _ hlen4, hlen4]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_nil, Nat.zero_add]
  rw [h1, h2, h3, h4, h5, h6]
  have hcomb1 : ∀ x : Ext, Dsig.LastProof.combine c.gamma [x] = x := fun x => by
    simp [Dsig.LastProof.combine, UniPoly.evalCoeffs, mul_zero, add_zero]
  simp only [hcomb1]
  cases cols <;> rfl

/-- `hashExpected` equals the `combine c.gamma` tail of `closedH`! -/
theorem hashExpected_eq_combine (p : Plan) (γ : Ext) (X : Weigh.Pt Ext) (zc zw zp ki ku ke : List Ext) :
    hashExpected p γ X zc zw zp ki ku ke =
      Dsig.LastProof.combine γ
        (((List.range Dsig.LastProof.nReads).map fun j =>
            CommRingOps.mul (Weigh.readWP X zw zp (Dsig.LastProof.hashRead j))
              (Weigh.rowsUp X.r zc.reverse (Dsig.LastProof.hashRead j).up)) ++
          match p.cols with
          | none => []
          | some (D, R) =>
            [CommRingOps.mul (CommRingOps.mul (Weigh.colWords X ke) (mle (eqTab X.p) ku))
              (CommRingOps.mul (mle (eqTab (X.r.take 6)) ki) (eqTab (X.r.drop 6) (D / 64))),
             CommRingOps.mul (CommRingOps.mul (Weigh.colWords X ke) (mle (eqTab X.p) ki))
              (CommRingOps.mul (mle (eqTab (X.r.take 6)) ku) (eqTab (X.r.drop 6) (R / 64)))]) := by
  unfold hashExpected
  cases h : p.cols with
  | none => simp
  | some lr =>
    rcases lr with ⟨D, R⟩
    rw [Weigh.combine_cat]
    simp only [List.length_map, List.length_range, Dsig.LastProof.combine, UniPoly.evalCoeffs, mul_zero, add_zero]
    have h42 : Dsig.LastProof.nReads = Plan.hashReads := rfl
    have h43 : CommRingOps.mul (ringPow γ Plan.hashReads) γ = ringPow γ (Plan.hashReads + 1) := by
      rw [ringPow_add']; simp [ringPow, mul_one]
    have hring : ∀ (a g42 x y : Ext),
        add (add a (CommRingOps.mul g42 x)) (CommRingOps.mul (CommRingOps.mul g42 γ) y) =
        add a (CommRingOps.mul g42 (add x (CommRingOps.mul γ y))) := by
      have aux : ∀ {E : Type} [LawfulCommRing E] (a g42 γ' x y : E),
          add (add a (CommRingOps.mul g42 x)) (CommRingOps.mul (CommRingOps.mul g42 γ') y) =
          add a (CommRingOps.mul g42 (add x (CommRingOps.mul γ' y))) := fun _ _ _ _ _ => by field_alg
      intro a g42 x y; exact aux a g42 γ x y
    rw [h42, ← h43]
    exact hring _ _ _ _

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.carryPart_eq
  SolanaLift.LastProof.OpeningRun.Weight.carries_horner_eq
  SolanaLift.LastProof.OpeningRun.Weight.row_flags_eq
  SolanaLift.LastProof.OpeningRun.Weight.prod2_eq
  SolanaLift.LastProof.OpeningRun.Weight.prod3_eq
  SolanaLift.LastProof.OpeningRun.Weight.pairOf_from_code
  SolanaLift.LastProof.OpeningRun.Weight.hot_slot_eq
  SolanaLift.LastProof.OpeningRun.Weight.prod4_eq
  SolanaLift.LastProof.OpeningRun.Weight.after_pow_eq
  SolanaLift.LastProof.OpeningRun.Weight.pubRows_tail_eq
  SolanaLift.LastProof.OpeningRun.Weight.off_place7_eq
  SolanaLift.LastProof.OpeningRun.Weight.groups_closedH
  SolanaLift.LastProof.OpeningRun.Weight.hashExpected_eq_combine
