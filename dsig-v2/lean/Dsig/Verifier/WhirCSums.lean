-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCLayout
import Dsig.Crypto.WhirAlgebra

/-! # The compiled WHIR verifier's running sums are `combine` and `wsum`

`accum` keeps a triple `(c, σ, w)` as the last three scratch entries: the next coefficient, the
combination of the constraints' values so far, the combination of their weights on the final
polynomial.

* `sums_Inv`: a token that extends `t` and ends in the triple of the constraints with values `vs`
  at points `pts`.
* `sums_step`: `termW` on a pushed point, then `accum`, takes the triple of `vs`, `pts` to the
  triple with one more constraint. `sums_powTerm`: the same for `powTerm`.
* `claimTerms_model`: `claimTerms`, when it ends live, pushed last the combination of the claims'
  values and the committed word's out-of-domain answers, and the weighted sum of the final
  polynomial under their terms.
* `shiftTerms_model`: `shiftTerms`, when it ends live, pushed last the claim and the weights' sum
  with a round's out-of-domain answers and fiber values added.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-! ## Lists -/

theorem sums_mkTerms_snoc (c g : F) (off : Nat) (p : List F) : ∀ pts : List (List F),
    Whir.mkTerms c g off (pts ++ [p])
      = Whir.mkTerms c g off pts ++ [⟨mul c (ringPow g pts.length), off, p⟩] := by
  intro pts
  induction pts generalizing c with
  | nil => simp only [List.nil_append, Whir.mkTerms, List.length_nil, ringPow, LawfulCommRing.mul_one]
  | cons q pts ih =>
    simp only [List.cons_append, Whir.mkTerms, ih, List.length_cons, ringPow, LawfulCommRing.mul_assoc]

/-- A run of a list, entry by entry. -/
theorem sums_sl_eq (l : List F) : ∀ (n p : Nat), p + n ≤ l.length →
    sl l p n = (List.range n).map fun j => l.getD (p + j) zero
  | 0, p, _ => by rw [sl_zero]; rfl
  | n + 1, p, h => by
    rw [sl_add l p n 1, sums_sl_eq l n p (by omega), List.range_succ, List.map_append,
      sl_succ l (p + n) 0 (by omega), sl_zero, ← getD_lt l (p + n) zero (by omega)]
    rfl

theorem sums_sl_take {α : Type} (l : List α) (p a b : Nat) (h : a ≤ b) :
    sl l p a = (sl l p b).take a := by
  unfold sl; rw [List.take_take, Nat.min_eq_left h]

theorem sums_sl_drop {α : Type} (l : List α) (p a b : Nat) :
    sl l (p + a) (b - a) = (sl l p b).drop a := by
  unfold sl; rw [List.drop_take, List.drop_drop]

/-- A claim's coordinates, zeros past them. -/
theorem sums_claimPoint (z : List F) (m : Nat) (h : z.length ≤ m) :
    (List.range m).map (fun j => z.getD j zero) = Whir.claimPoint m z := by
  unfold Whir.claimPoint
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.getElem_replicate]
    split
    · rename_i hj; exact getD_lt z j zero hj
    · rename_i hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ## Counts -/

theorem sums_ofNat (j : Nat) (h : j < 2 ^ 64) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)

theorem sums_idx (a i : UInt64) (ha : a.toNat ≤ 100) (hi : i.toNat ≤ 54) :
    (a + 4 * i).toNat = a.toNat + 4 * i.toNat := by
  have h4 : (4 * i).toNat = 4 * i.toNat := by
    rw [UInt64.toNat_mul]
    show (4 * i.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [toNat_add_lt _ _ (by omega), h4]

theorem sums_kOf_nat (i : UInt64) (hi : i.toNat ≤ 54) :
    (kOf (V W words claims pf) i).toNat = kN words i.toNat := by
  show (words.getD (9 + 4 * i).toNat 0).toNat = _
  rw [sums_idx 9 i (by decide) hi]; rfl

theorem sums_sOf_nat (i : UInt64) (hi : i.toNat ≤ 54) :
    (sOf (V W words claims pf) i).toNat = sN words i.toNat := by
  show (words.getD (12 + 4 * i).toNat 0).toNat = _
  rw [sums_idx 12 i (by decide) hi]; rfl

theorem sums_maskOf_nat (i : UInt64) : (maskOf (V W words claims pf) i).toNat = maskN words i.toNat := by
  have hz : i = 0 ↔ i.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  show (if (words.getD 1 0 == 1 && i == 0) = true then (1 : UInt64) else 0).toNat = _
  unfold maskN
  simp only [Bool.and_eq_true, beq_iff_eq, hz]
  split <;> rfl

theorem sums_sub_nat (off : UInt64) (h : off.toNat ≤ mV words) :
    (mVars (V W words claims pf) - off).toNat = mV words - off.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)

theorem sums_head_nat (off : UInt64) (h : off.toNat + fV words ≤ mV words) :
    (mVars (V W words claims pf) - off - finalVars (V W words claims pf)).toNat
      = mV words - off.toNat - fV words := by
  have h1 := sums_sub_nat W words claims pf off (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
    rw [h1]; show fV words ≤ _; omega)), h1]
  rfl

/-! ## Liveness -/

theorem sums_mleGo_cap (pb j n src L : UInt64) (t : Tok F Dg S)
    (hl : (mleGo (H := V W words claims pf) pb j n src L t).err = 0) : t.s.length < cap := by
  generalize hk : n.toNat = k
  induction k generalizing j n src L t with
  | zero =>
    rw [mleGo] at hl; simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl
    have := (pushM_live hl).2.1; omega
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [mleGo] at hl; simp only [hn, ↓reduceDIte] at hl
    have hl1 := mleGo_live W words claims pf _ _ _ _ _ _ hl
    have hc := ih _ _ _ _ _ hl (by rw [toNat_pred hn]; omega)
    unfold mleLayer at hl1 hc
    obtain ⟨hp, _⟩ := forN_pushed
      (fun u => (if 2 * u + 1 < L then
          add (getM t (src + 2 * u)) (mul (getM t (pb + j)) (getM t (src + 2 * u + 1)))
        else getM t (src + 2 * u) : F)) _ (fun _ _ => rfl) 0 ((L + 1) / 2) t hl1
    have hle := congrArg List.length hp.s
    rw [List.length_append] at hle
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hle.symm)) hc

/-- `termW` ends live only from a live token with room. -/
theorem sums_termW_live (ra fb off pb : UInt64) (t : Tok F Dg S)
    (hl : (termW (H := V W words claims pf) ra fb off pb t).err = 0) : t.err = 0 ∧ t.s.length < cap := by
  unfold termW at hl
  dsimp only at hl
  have h1 := (pushM_live hl).1
  exact ⟨mleGo_live W words claims pf _ _ _ _ _ _ h1, sums_mleGo_cap W words claims pf _ _ _ _ _ _ h1⟩

theorem sums_accum_live (t0 : Tok F Dg S) (v g : V W words claims pf) (t : Tok F Dg S)
    (hl : (accum (H := V W words claims pf) t0 v g t).err = 0) : t.err = 0 := by
  unfold accum at hl
  dsimp only at hl
  exact (pushM_live (pushM_live (pushM_live hl).1).1).1

theorem sums_powTerm_live (ra fb off : UInt64) (y v g : V W words claims pf) (t : Tok F Dg S)
    (hl : (powTerm (H := V W words claims pf) ra fb off y v g t).err = 0) : t.err = 0 := by
  unfold powTerm at hl
  dsimp only at hl
  exact (pushPow_pushed W words claims pf _ _ _
    (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ hl)).1).2

theorem sums_fiberValue_live (i cb ob j q : UInt64) (t : Tok F Dg S)
    (hl : (fiberValue (H := V W words claims pf) i cb ob j q t).err = 0) : t.err = 0 := by
  unfold fiberValue at hl
  dsimp only at hl
  split at hl
  · exact (pushM_live hl).1
  · split at hl
    · exact (foldGo_live W words claims pf _ _ _ _ _ _ _ _ (pushM_live hl).1).1
    · exact (foldGo_live W words claims pf _ _ _ _ _ _ _ _ hl).1

/-- **An invariant of a loop that ends live**, for steps that keep a refused token refused. -/
theorem sums_forN (P : Nat → Tok F Dg S → Prop) (f : UInt64 → Tok F Dg S → Tok F Dg S)
    (hlv : ∀ j t, (f j t).err = 0 → t.err = 0) (n : UInt64) (t : Tok F Dg S)
    (h0 : t.err = 0 → P 0 t)
    (hs : ∀ (j : Nat) t0, j < n.toNat → P j t0 → (f (UInt64.ofNat j) t0).err = 0 →
      P (j + 1) (f (UInt64.ofNat j) t0))
    (hl : (forN f 0 n t).err = 0) : P n.toNat (forN f 0 n t) := by
  generalize hk : n.toNat = k at hs
  induction k generalizing n with
  | zero => rw [forN_zero _ _ _ _ hk] at hl ⊢; exact h0 hl
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k := sums_ofNat k (by have := n.toNat_lt; omega)
    rw [forN_snoc _ _ _ _ k hk, UInt64.zero_add] at hl ⊢
    exact hs k _ (by omega) (ih (UInt64.ofNat k) (hlv _ _ hl) hk2 (fun j t0 hj => hs j t0 (by omega))) hl

/-! ## The running triple -/

/-- `t'` is the live token `t` with elements pushed, the last three the triple of the constraints
with values `vs` at points `pts`, from the triple `(c, σ, w)`. -/
def sums_Inv (nv off : Nat) (rAll fin : List F) (c g sigma w : F) (t t' : Tok F Dg S) (vs : List F)
    (pts : List (List F)) : Prop :=
  (∃ xs, Pushed t t' (xs ++ [mul c (ringPow g vs.length), add sigma (Whir.combine c g vs),
      add w (Whir.wsum nv (Whir.mkTerms c g off pts) rAll fin)]))
    ∧ t'.s.length < cap ∧ t'.err = 0 ∧ vs.length = pts.length

/-- The last three scratch entries of a token with room. -/
theorem sums_top3 (t : Tok F Dg S) (l : List F) (a b c : F) (hs : t.s = l ++ [a, b, c])
    (hcap : t.s.length < cap) :
    toF (top (H := V W words claims pf) t 3) = a ∧ toF (top (H := V W words claims pf) t 2) = b
      ∧ toF (top (H := V W words claims pf) t 1) = c := by
  have hc : cap < 2 ^ 33 := by decide
  have hlen : t.s.length = l.length + 3 := by rw [hs]; simp
  have h1 : (UInt64.ofNat t.s.length).toNat = t.s.length := sums_ofNat _ (by omega)
  have key : ∀ k : UInt64, k.toNat ≤ 3 →
      toF (top (H := V W words claims pf) t k) = (l ++ [a, b, c]).getD (l.length + (3 - k.toNat)) zero := by
    intro k hk
    show getM t (UInt64.ofNat t.s.length - k) = _
    unfold getM
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; omega)), h1, hs]
    congr 1
    rw [← hs]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [key 3 (by decide)]; simp [List.getD_eq_getElem?_getD]
  · rw [key 2 (by decide)]
    show (l ++ [a, b, c]).getD (l.length + 1) zero = b
    simp [List.getD_eq_getElem?_getD]
  · rw [key 1 (by decide)]
    show (l ++ [a, b, c]).getD (l.length + 2) zero = c
    simp [List.getD_eq_getElem?_getD]

/-- **One constraint enters the triple.** With the triple of `vs`, `pts` last on `t0`, and the
constraint's point `pt` pushed last on `t1` from entry `len tp`: `termW` then `accum` end, when
live, with the triple of one more constraint. -/
theorem sums_step (ra fb off : UInt64) (hoff : off.toNat + fV words ≤ mV words)
    (t t0 tp t1 : Tok F Dg S)
    (hra : ra.toNat + (mV words - fV words) ≤ t.s.length)
    (hfb : fb.toNat + fD words ≤ t.s.length)
    (c sigma w : F) (v g : V W words claims pf) (vs : List F) (pts : List (List F))
    (hI : sums_Inv (fV words) off.toNat (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words))
      c (toF g) sigma w t t0 vs pts)
    (zs pt : List F) (hp0 : Pushed t tp zs) (hp1 : Pushed tp t1 pt) (hpt : pt.length = mV words - off.toNat)
    (hl : (accum (H := V W words claims pf) t0 v g
      (termW (H := V W words claims pf) ra fb off (Ops.len (H := V W words claims pf) tp) t1)).err = 0) :
    sums_Inv (fV words) off.toNat (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words))
      c (toF g) sigma w t
      (accum (H := V W words claims pf) t0 v g
        (termW (H := V W words claims pf) ra fb off (Ops.len (H := V W words claims pf) tp) t1))
      (vs ++ [toF v]) (pts ++ [pt]) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨⟨xs, hI1⟩, hI2, _, hI4⟩ := hI
  have hlw := sums_accum_live W words claims pf _ _ _ _ hl
  obtain ⟨_, hcap1⟩ := sums_termW_live W words claims pf _ _ _ _ _ hlw
  have hs0 : tp.s = t.s ++ zs := hp0.s
  have hs1 : t1.s = t.s ++ (zs ++ pt) := (hp0.trans hp1).s
  have hs1' : t1.s = tp.s ++ pt := hp1.s
  have hL1 : t1.s.length = tp.s.length + pt.length := by rw [hs1', List.length_append]
  have hL0 : tp.s.length = t.s.length + zs.length := by rw [hs0, List.length_append]
  have hpb : (Ops.len (H := V W words claims pf) tp).toNat = tp.s.length := sums_ofNat _ (by omega)
  have hhd := sums_head_nat W words claims pf off hoff
  have hfv : (finalVars (V W words claims pf)).toNat = fV words := rfl
  have hfd : (finalDim (V W words claims pf)).toNat = fD words := rfl
  obtain ⟨ys, hw, _⟩ := termW_pushed W words claims pf ra fb off (Ops.len (H := V W words claims pf) tp) t1
    (by rw [hpb, hhd, hfv]; omega) (by rw [hhd]; omega) (by rw [hfd]; omega) hcap1 hlw
  rw [hpb, hhd, hfv, hfd] at hw
  have hP : sl t1.s tp.s.length (mV words - off.toNat) = pt := by
    rw [hs1', ← hpt]; exact sl_append_right _ _
  have e1 : sl t1.s tp.s.length (mV words - off.toNat - fV words) = pt.take (pt.length - fV words) := by
    rw [sums_sl_take _ _ _ (mV words - off.toNat) (by omega), hP, hpt]
  have e2 : sl t1.s (tp.s.length + (mV words - off.toNat - fV words)) (fV words)
      = pt.drop (pt.length - fV words) := by
    have := sums_sl_drop t1.s tp.s.length (mV words - off.toNat - fV words) (mV words - off.toNat)
    rw [hP, show mV words - off.toNat - (mV words - off.toNat - fV words) = fV words by omega] at this
    rw [this, hpt]
  have e3 : sl t1.s (ra.toNat + off.toNat) (mV words - off.toNat - fV words)
      = (sl t.s ra.toNat (mV words - fV words)).drop off.toNat := by
    rw [← sums_sl_drop, hs1, sl_append_left _ _ _ _ (by omega)]
    congr 1; omega
  have e4 : sl t1.s fb.toNat (fD words) = sl t.s fb.toNat (fD words) := by
    rw [hs1, sl_append_left _ _ _ _ hfb]
  rw [e1, e2, e3, e4] at hw
  unfold accum at hl ⊢
  dsimp only at hl ⊢
  generalize htw : termW (H := V W words claims pf) ra fb off (Ops.len (H := V W words claims pf) tp) t1 = tw at *
  obtain ⟨q3, l3, c3⟩ := pushM_pushed hl
  obtain ⟨q2, l2, c2⟩ := pushM_pushed l3
  obtain ⟨q1, l1, c1⟩ := pushM_pushed l2
  have hcw : tw.s.length < cap := by
    have := congrArg List.length q1.s
    rw [List.length_append] at this
    exact Nat.lt_of_le_of_lt (by omega) c1
  obtain ⟨t3, t2, t1'⟩ := sums_top3 W words claims pf t0 _ _ _ _
    (by rw [hI1.s, ← List.append_assoc]) hI2
  have hv := top_one W words claims pf tw _ _ (by rw [hw.s, ← List.append_assoc]) hcw
  have hbig := (((hp0.trans hp1).trans hw).trans q1).trans (q2.trans q3)
  refine ⟨?_, c3, hl, by simp [hI4]⟩
  rw [List.append_assoc] at hbig
  have hlist : ([mul (toF (top (H := V W words claims pf) t0 3)) (toF g)]
        ++ ([add (toF (top (H := V W words claims pf) t0 2)) (mul (toF (top (H := V W words claims pf) t0 3)) (toF v))]
        ++ [add (toF (top (H := V W words claims pf) t0 1))
              (mul (toF (top (H := V W words claims pf) t0 3)) (toF (top (H := V W words claims pf) tw 1)))]) : List F)
      = [mul c (ringPow (toF g) (vs ++ [toF v]).length), add sigma (Whir.combine c (toF g) (vs ++ [toF v])),
          add w (Whir.wsum (fV words) (Whir.mkTerms c (toF g) off.toNat (pts ++ [pt]))
            (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)))] := by
    rw [t3, t2, t1', hv, sums_mkTerms_snoc, Whir.wsum_append, Whir.wsum_cons, Whir.wsum_nil,
      Whir.combine_append, ← hI4]
    simp only [List.length_append, List.length_cons, List.length_nil, ringPow, Whir.combine, Whir.termVal,
      List.cons_append, List.nil_append, Nat.zero_add]
    congr 1
    · field_alg
    · congr 1
      · field_alg
      · congr 1
        field_alg
  rw [← hlist]
  exact ⟨_, hbig⟩

/-- **`powTerm` enters one constraint** at the powers of `y`. -/
theorem sums_powTerm (ra fb off : UInt64) (hoff : off.toNat + fV words ≤ mV words)
    (t t0 : Tok F Dg S)
    (hra : ra.toNat + (mV words - fV words) ≤ t.s.length)
    (hfb : fb.toNat + fD words ≤ t.s.length)
    (c sigma w : F) (y v g : V W words claims pf) (vs : List F) (pts : List (List F))
    (hI : sums_Inv (fV words) off.toNat (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words))
      c (toF g) sigma w t t0 vs pts)
    (hl : (powTerm (H := V W words claims pf) ra fb off y v g t0).err = 0) :
    sums_Inv (fV words) off.toNat (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words))
      c (toF g) sigma w t (powTerm (H := V W words claims pf) ra fb off y v g t0)
      (vs ++ [toF v]) (pts ++ [Whir.powPoint (toF y) (mV words - off.toNat)]) := by
  unfold powTerm at hl ⊢
  dsimp only at hl ⊢
  have h1 := (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ hl)).1
  obtain ⟨hp, _⟩ := pushPow_pushed W words claims pf _ _ _ h1
  rw [sums_sub_nat W words claims pf off (by omega)] at hp
  obtain ⟨xs, hI1⟩ := hI.1
  exact sums_step W words claims pf ra fb off hoff t t0 t0 _ hra hfb c sigma w v g vs pts hI _ _ hI1 hp
    (Whir.length_powPoint _ _) hl

/-- The triple of no constraints, pushed. -/
theorem sums_start (nv off : Nat) (rAll fin : List F) (c g sigma w : F) (t : Tok F Dg S)
    (hl : (pushM (pushM (pushM t c) sigma) w).err = 0) :
    sums_Inv nv off rAll fin c g sigma w t (pushM (pushM (pushM t c) sigma) w) [] []
      ∧ t.err = 0 ∧ t.s.length < cap := by
  obtain ⟨q3, l3, c3⟩ := pushM_pushed hl
  obtain ⟨q2, l2, _⟩ := pushM_pushed l3
  obtain ⟨q1, l1, _⟩ := pushM_pushed l2
  have hr := (pushM_live l2).2.1
  refine ⟨⟨⟨[], ?_⟩, c3, hl, rfl⟩, l1, by omega⟩
  have := (q1.trans q2).trans q3
  simp only [Whir.combine, Whir.mkTerms, Whir.wsum_nil, List.length_nil, ringPow, LawfulCommRing.mul_one,
    LawfulCommRing.add_zero]
  exact this

/-- `claimsOk`: every claim's point has `nV` coordinates. -/
theorem sums_claims_len (hcl : claimsOk (V W words claims pf) = true)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64) :
    ∀ (j : Nat) (hj : j < claims.length), (claims[j]).1.length = nV words := by
  intro j hj
  unfold claimsOk at hcl
  simp only [Bool.and_eq_true] at hcl
  have h2 := hcl.2
  rw [allN_eq_all, List.all_eq_true] at h2
  have hK' : (Ops.claim (V W words claims pf) 0 0).toNat = claims.length := sums_ofNat _ hK
  have h3 := h2 j (List.mem_range.2 (by rw [hK']; exact hj))
  rw [UInt64.zero_add, beq_iff_eq] at h3
  have h4 : (match claims[(UInt64.ofNat j).toNat]? with
      | some c => UInt64.ofNat c.1.length | none => 0) = nVars (V W words claims pf) := h3
  rw [sums_ofNat j (by omega), List.getElem?_eq_getElem hj] at h4
  have h5 := congrArg UInt64.toNat h4
  rw [sums_ofNat _ (hpt _ (List.getElem_mem hj))] at h5
  exact h5

/-- **The claims and the committed word's out-of-domain answers combined.** On a live token that
holds the opening's coins from `c0` (the committed word's `od0` out-of-domain points, then `γ`),
every sum-check challenge `rAll` at `ra` and the final coefficients `fin` at `fb`: when
`claimTerms` ends live it only pushed elements, and the last three are a coefficient, the
combination of the claims' values and the answers, and the weighted sum of the final polynomial
under the terms of the claims' points and the powers of the out-of-domain points. -/
theorem claimTerms_model (hcl : claimsOk (V W words claims pf) = true)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hmv : nV words ≤ mV words) (hmf : fV words ≤ mV words) (hm : mV words ≤ 64)
    (c0 ra fb : UInt64) (t : Tok F Dg S)
    (hra : ra.toNat + (mV words - fV words) ≤ t.s.length)
    (hfb : fb.toNat + fD words ≤ t.s.length)
    (hc0 : c0.toNat + od0 words + 1 ≤ t.s.length)
    (hl : (claimTerms (H := V W words claims pf) c0 ra fb t).err = 0) :
    ∃ (xs : List F) (c : F),
      Pushed t (claimTerms (H := V W words claims pf) c0 ra fb t)
        (xs ++ [c,
          Whir.combine one (t.s.getD (c0.toNat + od0 words) zero)
            (claims.map (·.2) ++ (List.range (od0 words)).map fun j => pextM W pf 0 0 (UInt64.ofNat j)),
          Whir.wsum (fV words)
            (Whir.mkTerms one (t.s.getD (c0.toNat + od0 words) zero) 0
              (claims.map (fun cl => Whir.claimPoint (mV words) cl.1)
                ++ (sl t.s c0.toNat (od0 words)).map fun y => Whir.powPoint y (mV words)))
            (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words))])
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  have hlen := sums_claims_len W words claims pf hcl hK hpt
  have hK' : (Ops.claim (V W words claims pf) 0 0).toNat = claims.length := sums_ofNat _ hK
  have hod : (ood0 (V W words claims pf)).toNat = od0 words := rfl
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hoff : (0 : UInt64).toNat + fV words ≤ mV words := by rw [hz]; omega
  unfold claimTerms at hl ⊢
  dsimp only at hl ⊢
  -- the two loops keep a refused token refused
  have hlv2 := forN_live _ (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _ _ hl
  have hstepLive : ∀ (i : UInt64) (t0 : Tok F Dg S),
      (accum (H := V W words claims pf) t0 (Ops.cval (H := V W words claims pf) i)
        (Ops.get (H := V W words claims pf) t (c0 + ood0 (V W words claims pf)))
        (termW (H := V W words claims pf) ra fb 0 (Ops.len (H := V W words claims pf) t0)
          (forN (fun j t => Ops.push t (Ops.cpt (H := V W words claims pf) i j)) 0
            (mVars (V W words claims pf)) t0))).err = 0 → t0.err = 0 := fun i t0 h =>
    (forN_pushed (fun j => cptM claims i j) _ (fun _ _ => rfl) 0 _ t0
      (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ h)).1).2
  have hlv1 := forN_live _ hstepLive _ _ _ hlv2
  obtain ⟨hI0, h0, hcap⟩ := sums_start (fV words) 0 (sl t.s ra.toNat (mV words - fV words))
    (sl t.s fb.toNat (fD words)) one
    (toF (Ops.get (H := V W words claims pf) t (c0 + ood0 (V W words claims pf)))) zero zero t hlv1
  have hg : toF (Ops.get (H := V W words claims pf) t (c0 + ood0 (V W words claims pf)))
      = t.s.getD (c0.toNat + od0 words) zero := by
    show t.s.getD (c0 + ood0 (V W words claims pf)).toNat zero = _
    rw [toNat_add_lt _ _ (by rw [hod]; omega), hod]
  -- the claims
  have hI1 := sums_forN (fun j t' => sums_Inv (fV words) (0 : UInt64).toNat
      (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)) one
      (toF (Ops.get (H := V W words claims pf) t (c0 + ood0 (V W words claims pf)))) zero zero t t'
      ((claims.take j).map (·.2)) ((claims.take j).map fun cl => Whir.claimPoint (mV words) cl.1))
    _ hstepLive _ _ (fun _ => hI0) (fun j t0 hj hI hlj => by
      rw [hK'] at hj
      have hjn : (UInt64.ofNat j).toNat = j := sums_ofNat j (by omega)
      have hgd : claims.getD (UInt64.ofNat j).toNat ([], zero) = claims[j] := by rw [hjn, getD_lt _ _ _ hj]
      obtain ⟨hp, _⟩ := forN_pushed (fun u => cptM claims (UInt64.ofNat j) u) _ (fun _ _ => rfl) 0
        (mVars (V W words claims pf)) t0
        (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ hlj)).1
      have hpt' : ((List.range (mVars (V W words claims pf)).toNat).map fun u =>
          cptM claims (UInt64.ofNat j) (0 + UInt64.ofNat u)) = Whir.claimPoint (mV words) (claims[j]).1 := by
        rw [← sums_claimPoint _ _ (by rw [hlen j hj]; exact hmv)]
        apply List.map_congr_left
        intro u hu
        have hu' : u < mV words := List.mem_range.1 hu
        unfold cptM
        rw [hgd, toNat_zero_add_ofNat u (by omega)]
      rw [hpt'] at hp
      obtain ⟨xs, hx⟩ := hI.1
      have := sums_step W words claims pf ra fb 0 hoff t t0 t0 _ hra hfb one zero zero
        (Ops.cval (H := V W words claims pf) (UInt64.ofNat j)) _ _ _ hI _ _ hx hp
        (by
          have := hlen j hj
          unfold Whir.claimPoint
          rw [List.length_append, List.length_replicate, hz]; omega) hlj
      have hcv : toF (Ops.cval (H := V W words claims pf) (UInt64.ofNat j)) = (claims[j]).2 := by
        show (claims.getD (UInt64.ofNat j).toNat ([], zero)).2 = _
        rw [hgd]
      rw [hcv] at this
      rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_append]
      exact this) hlv2
  rw [hK', List.take_length] at hI1
  -- the answers
  have hI2 := sums_forN (fun j t' => sums_Inv (fV words) (0 : UInt64).toNat
      (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)) one
      (toF (Ops.get (H := V W words claims pf) t (c0 + ood0 (V W words claims pf)))) zero zero t t'
      (claims.map (·.2) ++ (List.range j).map fun j => pextM W pf 0 0 (UInt64.ofNat j))
      ((claims.map fun cl => Whir.claimPoint (mV words) cl.1)
        ++ (List.range j).map fun j => Whir.powPoint (t.s.getD (c0.toNat + j) zero) (mV words)))
    _ (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) (ood0 (V W words claims pf)) _
    (fun _ => by
      rw [List.range_zero, List.map_nil, List.map_nil, List.append_nil, List.append_nil]; exact hI1) (fun j t0 hj hI hlj => by
      rw [hod] at hj
      obtain ⟨xs, hx⟩ := hI.1
      have hjn : (UInt64.ofNat j).toNat = j := sums_ofNat j (by omega)
      have hy : toF (Ops.get (H := V W words claims pf) t0 (c0 + UInt64.ofNat j))
          = t.s.getD (c0.toNat + j) zero := by
        show getM t0 _ = _
        rw [getM_pushed hx (by rw [toNat_add_lt _ _ (by rw [hjn]; omega), hjn]; omega),
          getM_add _ _ _ (by omega)]
      have := sums_powTerm W words claims pf ra fb 0 hoff t t0 hra hfb one zero zero _ _ _ _ _ hI hlj
      rw [hy, hz, Nat.sub_zero] at this
      rw [List.range_succ, List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc]
      exact this) hl
  obtain ⟨⟨xs, hx⟩, _⟩ := hI2
  rw [hod, hg, LawfulCommRing.zero_add, LawfulCommRing.zero_add] at hx
  rw [sums_sl_eq t.s (od0 words) c0.toNat (by omega), List.map_map]
  exact ⟨xs, _, hx, h0⟩

set_option linter.unusedVariables false in
/-- **A round's shift constraints combined.** With `(σ, w)` the claim and the weights' sum before:
on a live token that holds the round's coins at `cb` (its `kN` challenges, `β` with a mask claim,
the next word's `sN` out-of-domain points, then `γ`), the round's `nq` fiber indices as words at
`qb`, and `rAll`, `fin` as before; when each fiber's value, pushed last by `fiberValue`, is `fv j`,
and `shiftTerms` ends live, it only pushed elements and the last two are the new claim and the new
weights' sum. -/
theorem shiftTerms_model (hmf : fV words ≤ mV words) (hm : mV words ≤ 64)
    (ra fb i cb qb nq ob off : UInt64) (sigma wacc : F) (t : Tok F Dg S) (fv : Nat → F)
    (hi : i.toNat ≤ 54)
    (hoff : off.toNat + fV words ≤ mV words)
    (hra : ra.toNat + (mV words - fV words) ≤ t.s.length)
    (hfb : fb.toNat + fD words ≤ t.s.length)
    (hcb : cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat + 1 ≤ t.s.length)
    (hqb : qb.toNat + nq.toNat ≤ t.ws.length) (hws : t.ws.length < 2 ^ 64)
    (hfv : ∀ (j : Nat) (t0 : Tok F Dg S) (xs : List F), j < nq.toNat → Pushed t t0 xs →
      (fiberValue (H := V W words claims pf) i cb ob (UInt64.ofNat j)
        (Ops.getW (H := V W words claims pf) t0 (qb + UInt64.ofNat j)) t0).err = 0 →
      ∃ ys, Pushed t0 (fiberValue (H := V W words claims pf) i cb ob (UInt64.ofNat j)
        (Ops.getW (H := V W words claims pf) t0 (qb + UInt64.ofNat j)) t0) (ys ++ [fv j]))
    (hl : (shiftTerms (H := V W words claims pf) ra fb i cb qb nq ob off sigma wacc t).err = 0) :
    ∃ xs : List F,
      Pushed t (shiftTerms (H := V W words claims pf) ra fb i cb qb nq ob off sigma wacc t)
        (xs ++ [
          add sigma (Whir.combine
            (t.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero)
            (t.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero)
            (((List.range (sN words i.toNat)).map fun j => pextM W pf 4 i (UInt64.ofNat j))
              ++ (List.range nq.toNat).map fv)),
          add wacc (Whir.wsum (fV words)
            (Whir.mkTerms
              (t.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero)
              (t.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero)
              off.toNat
              ((sl t.s (cb.toNat + kN words i.toNat + maskN words i.toNat) (sN words i.toNat)
                  ++ (List.range nq.toNat).map fun j =>
                      toF (fiberPt (H := V W words claims pf) i (t.ws.getD (qb.toNat + j) 0))).map
                fun y => Whir.powPoint y (mV words - off.toNat)))
            (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)))])
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  have ek := sums_kOf_nat W words claims pf i hi
  have es := sums_sOf_nat W words claims pf i hi
  have em := sums_maskOf_nat W words claims pf i
  unfold shiftTerms at hl ⊢
  dsimp only at hl ⊢
  have hfl : ∀ (g : V W words claims pf) (j : UInt64) (t0 : Tok F Dg S),
      (accum (H := V W words claims pf) t0
        (top (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob j
          (Ops.getW (H := V W words claims pf) t0 (qb + j)) t0) 1) g
        (termW (H := V W words claims pf) ra fb off
          (Ops.len (H := V W words claims pf) (fiberValue (H := V W words claims pf) i cb ob j
            (Ops.getW (H := V W words claims pf) t0 (qb + j)) t0))
          (pushPow (H := V W words claims pf)
            (fiberPt (H := V W words claims pf) i (Ops.getW (H := V W words claims pf) t0 (qb + j)))
            (mVars (V W words claims pf) - off)
            (fiberValue (H := V W words claims pf) i cb ob j
              (Ops.getW (H := V W words claims pf) t0 (qb + j)) t0)))).err = 0 → t0.err = 0 := fun g j t0 h =>
    sums_fiberValue_live W words claims pf _ _ _ _ _ _ (pushPow_pushed W words claims pf _ _ _
      (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ h)).1).2
  have hlv2 := forN_live _ (hfl _) _ _ _ hl
  have hlv1 := forN_live _ (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _ _ hlv2
  have hcap : t.s.length < cap := by
    have := (pushM_live (pushM_live (pushM_live hlv1).1).1).2.1; omega
  have hob1 : (cb + kOf (V W words claims pf) i).toNat = cb.toNat + kN words i.toNat := by
    rw [toNat_add_lt _ _ (by rw [ek]; omega), ek]
  have hob : (cb + kOf (V W words claims pf) i + maskOf (V W words claims pf) i).toNat
      = cb.toNat + kN words i.toNat + maskN words i.toNat := by
    rw [toNat_add_lt _ _ (by rw [hob1, em]; omega), hob1, em]
  generalize cb + kOf (V W words claims pf) i + maskOf (V W words claims pf) i = ob0 at *
  have hg : toF (Ops.get (H := V W words claims pf) t (ob0 + sOf (V W words claims pf) i))
      = t.s.getD (cb.toNat + kN words i.toNat + maskN words i.toNat + sN words i.toNat) zero := by
    show t.s.getD (ob0 + sOf (V W words claims pf) i).toNat zero = _
    rw [toNat_add_lt _ _ (by rw [hob, es]; omega), hob, es]
  generalize Ops.get (H := V W words claims pf) t (ob0 + sOf (V W words claims pf) i) = g at *
  obtain ⟨hI0, h0, _⟩ := sums_start (fV words) off.toNat (sl t.s ra.toNat (mV words - fV words))
    (sl t.s fb.toNat (fD words)) (toF g) (toF g) sigma wacc t hlv1
  -- the answers
  have hI1 := sums_forN (fun j t' => sums_Inv (fV words) off.toNat
      (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)) (toF g) (toF g) sigma wacc t t'
      ((List.range j).map fun j => pextM W pf 4 i (UInt64.ofNat j))
      ((List.range j).map fun j => Whir.powPoint (t.s.getD (ob0.toNat + j) zero) (mV words - off.toNat)))
    _ (fun _ _ h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _
    (fun _ => hI0) (fun j t0 hj hI hlj => by
      rw [es] at hj
      obtain ⟨xs, hx⟩ := hI.1
      have hjn : (UInt64.ofNat j).toNat = j := sums_ofNat j (by omega)
      have hy : toF (Ops.get (H := V W words claims pf) t0 (ob0 + UInt64.ofNat j))
          = t.s.getD (ob0.toNat + j) zero := by
        show getM t0 _ = _
        rw [getM_pushed hx (by rw [toNat_add_lt _ _ (by rw [hjn]; omega), hjn]; omega),
          getM_add _ _ _ (by omega)]
      have := sums_powTerm W words claims pf ra fb off hoff t t0 hra hfb _ _ _ _ _ _ _ _ hI hlj
      rw [hy] at this
      rw [List.range_succ, List.map_append, List.map_append]
      exact this) hlv2
  rw [es] at hI1
  -- the fibers
  have hI2 := sums_forN (fun j t' => sums_Inv (fV words) off.toNat
      (sl t.s ra.toNat (mV words - fV words)) (sl t.s fb.toNat (fD words)) (toF g) (toF g) sigma wacc t t'
      (((List.range (sN words i.toNat)).map fun j => pextM W pf 4 i (UInt64.ofNat j)) ++ (List.range j).map fv)
      (((List.range (sN words i.toNat)).map fun j =>
          Whir.powPoint (t.s.getD (ob0.toNat + j) zero) (mV words - off.toNat))
        ++ (List.range j).map fun j =>
          Whir.powPoint (toF (fiberPt (H := V W words claims pf) i (t.ws.getD (qb.toNat + j) 0)))
            (mV words - off.toNat)))
    _ (hfl g) nq _ (fun _ => by
      rw [List.range_zero, List.map_nil, List.map_nil, List.append_nil, List.append_nil]; exact hI1) (fun j t0 hj hI hlj => by
      obtain ⟨xs, hx⟩ := hI.1
      have hjn : (UInt64.ofNat j).toNat = j := sums_ofNat j (by omega)
      have hq : Ops.getW (H := V W words claims pf) t0 (qb + UInt64.ofNat j) = t.ws.getD (qb.toNat + j) 0 := by
        show t0.ws.getD (qb + UInt64.ofNat j).toNat 0 = _
        rw [hx.ws, toNat_add_lt _ _ (by rw [hjn]; omega), hjn]
      obtain ⟨l1, c1⟩ := sums_termW_live W words claims pf _ _ _ _ _
        (sums_accum_live W words claims pf _ _ _ _ hlj)
      obtain ⟨hp, l2⟩ := pushPow_pushed W words claims pf _ _ _ l1
      obtain ⟨ys, hy⟩ := hfv j t0 _ hj hx l2
      have hcf : (fiberValue (H := V W words claims pf) i cb ob (UInt64.ofNat j)
          (Ops.getW (H := V W words claims pf) t0 (qb + UInt64.ofNat j)) t0).s.length < cap := by
        have := congrArg List.length hp.s
        rw [List.length_append] at this
        exact Nat.lt_of_le_of_lt (by omega) c1
      have hv := top_one W words claims pf _ _ _ (by rw [hy.s, ← List.append_assoc]) hcf
      rw [sums_sub_nat W words claims pf off (by omega)] at hp
      have := sums_step W words claims pf ra fb off hoff t t0 _ _ hra hfb _ _ _ _ _ _ _ hI _ _
        (hx.trans hy) hp (Whir.length_powPoint _ _) hlj
      rw [hv] at this
      rw [List.range_succ, List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc]
      simp only [List.map_cons, List.map_nil, ← hq]
      exact this) hl
  obtain ⟨⟨xs, hx⟩, _⟩ := hI2
  rw [show ∀ a b c : F, xs ++ [a, b, c] = (xs ++ [a]) ++ [b, c] from fun _ _ _ => by simp] at hx
  rw [List.map_append, List.map_map, sums_sl_eq t.s (sN words i.toNat) _ (by omega), List.map_map,
    ← hg, ← hob]
  exact ⟨_, hx, h0⟩

end model

#assert_std_axioms claimTerms_model shiftTerms_model

end Dsig.Verifier.WhirCModel
