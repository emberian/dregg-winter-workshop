-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHidingBlocks

/-! The product of two sums for a tile expands to precisely its
row/word incidence multiset, including multiplicities. -/

namespace PanZk.Zkvm.TransparentHidingBlocks
open Dsig.BinField
open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentRows PanZk.Zkvm.TransparentTables
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open TransparentShift (total total_append)
set_option autoImplicit false
variable {F : ChallengeField} {S : Streams}

theorem total_perm {α : Type} (f : α → F.E) {a b : List α} (h : a.Perm b) :
    total (a.map f) = total (b.map f) := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, total_cons, total_cons, ih]
  | swap => simp only [List.map_cons, total_cons]; grind
  | trans _ _ a b => exact a.trans b

theorem flat_total {α β : Type} (f : α → List β) (g : β → F.E) (xs : List α) :
    total ((xs.flatMap f).map g) = total (xs.map fun x => total ((f x).map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.map_append, total_append, ih, List.map_cons, total_cons]

def mass (v : Pair → F.E) (l : List Pair) : F.E := total (l.map v)

theorem expand_mass (l h k : Pair → F.E) (p : Plan) :
    total ((expand p).map fun x => l x.2.1 * h x.2.2 * k x.1) =
    total (p.map fun g => total (g.2.map fun b => mass l b.1 * mass h b.2) * k g.1) := by
  unfold expand
  rw [flat_total]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [flat_total, List.map_map, Function.comp_def]
  have right {α : Type} (xs : List α) (f : α → F.E) (a : F.E) :
      total (xs.map fun x => f x * a) = total (xs.map f) * a := by
    induction xs with
    | nil => simp only [List.map_nil, total_nil]; grind
    | cons x xs ih => rw [List.map_cons, List.map_cons, total_cons, total_cons, ih]; grind
  rw [← right]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold mass
  simp only [right]
  have left (x : Pair) : total (b.2.map fun y => l x * h y) = l x * total (b.2.map h) := by
    simpa only [List.map_map, Function.comp_def] using total_mul (l x) (b.2.map h)
  simp only [left, right]

theorem share_spec {s : St F} (hs : Inv S s) {v : V} {x : F.E} (hv : Holds S s v x) :
    Spec S s (share v) True (Val S s x) := by
  unfold share
  refine value_spec hs ?_
  show some (List.foldl (fun acc t => acc + t.2 * (den S s).x t.1) 0 [(v, 1), (v, 0)]) = some _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hv.2]; congr 1; grind

def entry (r w : Nat → F.E) (ij : Pair) := r ij.1 * w ij.2

theorem matrix_spec {s : St F} (hs : Inv S s) (r w : Nat → V) (rv wv : Nat → F.E)
    (hr : ∀ i, Holds S s (r i) (rv i)) (hw : ∀ i, Holds S s (w i) (wv i)) (ps : List Pair) :
    Spec S s (matrix r w ps) True (Val S s (mass (entry rv wv) ps)) := by
  refine sumOver_spec _ (entry rv wv) ps hs ?_
  intro ij _ s1 h1
  refine Spec.bindT (mul_spec h1.inv ((hr ij.1).mono h1) ((hw ij.2).mono h1)) ?_
  rintro x s2 h2 ⟨hx, hc, he⟩
  exact (share_spec h2.inv hx).conseq Iff.rfl fun _ _ _ h => ⟨h.1,h.2.1.trans hc,h.2.2.trans he⟩

theorem read_spec {s : St F} {vs : List V} {xs : List F.E} (h : HoldsL S s vs xs)
    {z : V} (hz : Holds S s z 0) (i : Nat) :
    Holds S s (vs.toArray.getD i z) (xs.getD i 0) := by
  by_cases hi : i < vs.length
  · simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using All₂.getD h z 0 i hi
  · have hv := All₂.length h
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : vs.length ≤ i),
      List.getElem?_eq_none (by omega : xs.length ≤ i), hz]

def eqAt (v : List F.E) (i : Nat) : F.E := (eqTabL v).getD i 0
def atomVal (r w : List F.E) (weight : Pair → F.E) (x : Atom) : F.E :=
  entry (eqAt (r.take 7)) (eqAt (w.take 7)) x.2.1 *
    entry (eqAt (r.drop 7)) (eqAt (w.drop 7)) x.2.2 * weight x.1

set_option maxHeartbeats 2000000 in
theorem run_spec {s : St F} (hs : Inv S s) {r w : List V} {rv wv : List F.E}
    (hr : HoldsL S s r rv) (hw : HoldsL S s w wv)
    (weight : Pair → VM F V) (k : Pair → F.E) (xs : List Atom)
    (hk : ∀ g ∈ plan xs, ∀ t, Ext S s t True → Spec S t (weight g.1) True (Val S t (k g.1))) :
    Spec S s (run r w weight (plan xs)) True (Val S s (total (xs.map (atomVal rv wv k)))) := by
  rw [← total_perm (atomVal rv wv k) (plan_perm xs)]
  unfold atomVal
  rw [expand_mass]
  unfold run
  refine Spec.bindT (const_spec hs 0) ?_
  rintro z s0 h0 ⟨hz,c0,e0⟩
  refine Spec.bindT (eqTable_spec h0.inv (HoldsL.mono h0 (All₂.takeN 7 hr))) ?_
  rintro lo s1 h1 ⟨hlo,c1,e1⟩
  refine Spec.bindT (eqTable_spec h1.inv (HoldsL.mono (h0.trans h1) (All₂.dropN 7 hr))) ?_
  rintro hi s2 h2 ⟨hhi,c2,e2⟩
  refine Spec.bindT (eqTable_spec h2.inv (HoldsL.mono ((h0.trans h1).trans h2) (All₂.takeN 7 hw))) ?_
  rintro wl s3 h3 ⟨hwl,c3,e3⟩
  refine Spec.bindT (eqTable_spec h3.inv (HoldsL.mono (((h0.trans h1).trans h2).trans h3) (All₂.dropN 7 hw))) ?_
  rintro wh s4 h4 ⟨hwh,c4,e4⟩
  let l := entry (eqAt (rv.take 7)) (eqAt (wv.take 7))
  let h := entry (eqAt (rv.drop 7)) (eqAt (wv.drop 7))
  have hl4 := HoldsL.mono ((h2.trans h3).trans h4) hlo
  have hh4 := HoldsL.mono (h3.trans h4) hhi
  have hw4 := HoldsL.mono h4 hwl
  have hz4 := hz.mono (((h1.trans h2).trans h3).trans h4)
  have h04 := (((h0.trans h1).trans h2).trans h3).trans h4
  refine (products_spec
    (fun g => boxes (lo.toArray.getD · z) (hi.toArray.getD · z) (wl.toArray.getD · z) (wh.toArray.getD · z) g.2)
    (fun g => weight g.1) (fun g => total (g.2.map fun b => mass l b.1 * mass h b.2))
    (fun g => k g.1) (plan xs) h4.inv ?_ (fun g hg t ht => hk g hg t ((h04.trans ht).congr (by simp)))).conseq Iff.rfl ?_
  · intro g _ t ht
    unfold boxes
    refine products_spec _ _ (fun b => mass l b.1) (fun b => mass h b.2) g.2 ht.inv ?_ ?_
    · intro b _ u hu
      exact matrix_spec hu.inv _ _ _ _ (read_spec (HoldsL.mono (ht.trans hu) hl4) (hz4.mono (ht.trans hu)))
        (read_spec (HoldsL.mono (ht.trans hu) hw4) (hz4.mono (ht.trans hu))) _
    · intro b _ u hu
      exact matrix_spec hu.inv _ _ _ _ (read_spec (HoldsL.mono (ht.trans hu) hh4) (hz4.mono (ht.trans hu)))
        (read_spec (HoldsL.mono (ht.trans hu) hwh) (hz4.mono (ht.trans hu))) _
  · rintro _ _ _ ⟨hv,cv,ev⟩
    exact ⟨hv,by rw [cv,c4,c3,c2,c1,c0],by rw [ev,e4,e3,e2,e1,e0]⟩
theorem facs_shift (x : Nat) : ∀ (r : List F.E) (j : Nat), facs x r (j + 1) = facs (x / 2) r j
  | [], _ => rfl
  | r0 :: rs, j => by
    unfold facs
    rw [Nat.testBit_div_two, facs_shift x rs (j + 1)]

private theorem mod_pow_succ_mod2 (x h : Nat) : (x % 2 ^ (h + 1)) % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x ⟨2 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem mod_pow_succ_div2 (x h : Nat) : (x % 2 ^ (h + 1)) / 2 = (x / 2) % 2 ^ h := by
  have h1 : x % (2 * 2 ^ h) / 2 = x / 2 % 2 ^ h := by
    rw [Nat.mod_mul_right_div_self]
  rwa [Nat.pow_succ, Nat.mul_comm]

theorem facs_split : ∀ (h : Nat) (x : Nat) (r : List F.E), h ≤ r.length →
    prodL (facs (x % 2 ^ h) (r.take h) 0) * prodL (facs (x / 2 ^ h) (r.drop h) 0) = prodL (facs x r 0)
  | 0, x, r, _ => by
    simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, List.take_zero, List.drop_zero, facs, prodL]
    show (1 : F.E) * prodL (facs x r 0) = prodL (facs x r 0)
    grind
  | h + 1, x, [], hh => absurd hh (by simp)
  | h + 1, x, r0 :: rs, hh => by
    have hh' : h ≤ rs.length := by simp at hh; omega
    simp only [List.take_succ_cons, List.drop_succ_cons, facs]
    have h0 : (x % 2 ^ (h + 1)).testBit 0 = x.testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, mod_pow_succ_mod2]
    have h1 := mod_pow_succ_div2 x h
    have h2 : x / 2 ^ (h + 1) = (x / 2) / 2 ^ h := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [facs_shift, facs_shift, h0, h1, h2]
    have ih := facs_split h (x / 2) rs hh'
    change ((if x.testBit 0 = true then r0 else 1 + r0) * prodL (facs (x / 2 % 2 ^ h) (rs.take h) 0)) *
        prodL (facs (x / 2 / 2 ^ h) (rs.drop h) 0) =
      (if x.testBit 0 = true then r0 else 1 + r0) * prodL (facs (x / 2) rs 0)
    rw [← ih]
    grind

theorem eqAt_split (r : List F.E) (i : Nat) (hi : i < 2 ^ r.length) :
    eqAt (r.take 7) (i % 128) * eqAt (r.drop 7) (i / 128) = eqAt r i := by
  by_cases h : 7 ≤ r.length
  · have ha : i % 128 < 2 ^ (r.take 7).length := by
      rw [List.length_take, Nat.min_eq_left h]
      exact Nat.mod_lt _ (by decide)
    have hb : i / 128 < 2 ^ (r.drop 7).length := by
      rw [List.length_drop]
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2
      change i < 2 ^ (r.length - 7) * 2 ^ 7
      rwa [← Nat.pow_add, Nat.sub_add_cancel h]
    unfold eqAt
    rw [(eqTabL_getD _).2 _ ha, (eqTabL_getD _).2 _ hb, (eqTabL_getD _).2 _ hi]
    exact facs_split 7 i r h
  · have hle : r.length ≤ 7 := by omega
    have hi' : i < 128 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    rw [List.take_of_length_le hle, List.drop_eq_nil_of_le hle, Nat.mod_eq_of_lt hi', Nat.div_eq_of_lt hi']
    have e : eqAt ([] : List F.E) 0 = 1 := rfl
    rw [e]
    grind

theorem atomVal_split (r w : List F.E) (weight : Pair → F.E) (p : Pair) (i j : Nat)
    (hi : i < 2 ^ r.length) (hj : j < 2 ^ w.length) :
    atomVal r w weight (split p i j) = eqAt r i * eqAt w j * weight p := by
  simp only [atomVal, split, entry]
  have er := eqAt_split r i hi
  have ew := eqAt_split w j hj
  grind

#assert_std_axioms run_spec atomVal_split
end PanZk.Zkvm.TransparentHidingBlocks
