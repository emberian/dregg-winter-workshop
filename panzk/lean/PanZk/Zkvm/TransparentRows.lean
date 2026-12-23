/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.TransparentShift
import Dsig.Tactics.StdAxioms

/-! # The public weight of a region's rows, by shift and side

The verifier of a region's word rows needs two public sums over the rows, at drawn points: the
step weight, a term for each word a row reads through a shift, and the constants. A term is
`(word, shift, side, row)` and weighs `eq(r_i, row) · γ^side · form(shift) · eq(ρ_w, word)`.

Row by row each term is a product of its own, and the rows' weights in the second and third
sides are two more products a row. Here the terms are summed by shift, those of a shift by
side, and those of a side as a matrix of rows by words: over its rows, each with the sum of the
words it reads, or over its words, each with the sum of the rows that read it, whichever are
fewer (`sideGroups`). A row or a word of a side costs one product, a side one and a shift one;
a term costs an addition, and `γ` multiplies a side's sum once. The constants are summed the
same way, by side and by constant. The groups are a function of the rows alone, so a program
that holds them (`dsig_solana_wire::semvm`) runs both sums as loops over data.

`weight_spec` and `constants_spec` say that what the programs leave are the sums over the terms
and the constants as they were listed. -/

namespace PanZk.Zkvm.TransparentRows

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentShift (HoldsAll total total_append linSum_spec)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Groups -/

/-- `v` in the group of `k`. -/
def put {β : Type} (k : Nat) (v : β) : List (Nat × List β) → List (Nat × List β)
  | [] => [(k, [v])]
  | (j, vs) :: l => if j = k then (j, v :: vs) :: l else (j, vs) :: put k v l

/-- The items of each key, in their order. -/
def group {β : Type} (xs : List (Nat × β)) : List (Nat × List β) := xs.foldr (fun x l => put x.1 x.2 l) []

/-- A sum over groups. -/
def sumG {β : Type} (h : Nat → β → F.E) (l : List (Nat × List β)) : F.E :=
  total (l.map fun g => total (g.2.map (h g.1)))

theorem total_cons (x : F.E) (l : List F.E) : total (x :: l) = x + total l := rfl

theorem total_nil : total ([] : List F.E) = 0 := rfl

theorem sumG_put {β : Type} (h : Nat → β → F.E) (k : Nat) (v : β) :
    ∀ l : List (Nat × List β), sumG h (put k v l) = h k v + sumG h l
  | [] => by simp only [put, sumG, List.map_cons, List.map_nil, total_cons, total_nil]; grind
  | (j, vs) :: l => by
    unfold put
    split
    · next e => subst e; simp only [sumG, List.map_cons, total_cons]; grind
    · have ih := sumG_put h k v l
      simp only [sumG, List.map_cons, total_cons] at ih ⊢
      rw [ih]; grind

/-- **Grouping keeps the sum.** -/
theorem sumG_group {β : Type} (h : Nat → β → F.E) : ∀ xs : List (Nat × β), sumG h (group xs) = total (xs.map fun x => h x.1 x.2)
  | [] => rfl
  | x :: xs => by
    show sumG h (put x.1 x.2 (group xs)) = _
    rw [sumG_put, sumG_group h xs, List.map_cons, total_cons]

theorem total_mul (a : F.E) : ∀ l : List F.E, total (l.map (a * ·)) = a * total l
  | [] => by simp only [List.map_nil, total_nil]; grind
  | x :: l => by simp only [List.map_cons, total_cons]; rw [total_mul a l]; grind

/-- Every item of a group came from the list. -/
theorem mem_put {β : Type} {k j : Nat} {v x : β} {vs : List β} : ∀ {l : List (Nat × List β)},
    (j, vs) ∈ put k v l → x ∈ vs → (j = k ∧ x = v) ∨ ∃ ws, (j, ws) ∈ l ∧ x ∈ ws
  | [], h, hx => by
    simp only [put, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, List.mem_singleton.mp hx⟩
  | (i, us) :: l, h, hx => by
    unfold put at h
    split at h
    · next e =>
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl ⟨e, rfl⟩
        · exact .inr ⟨us, List.mem_cons_self, hx⟩
      · exact .inr ⟨vs, List.mem_cons_of_mem _ h, hx⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr ⟨vs, List.mem_cons_self, hx⟩
      · rcases mem_put h hx with h | ⟨ws, h1, h2⟩
        · exact .inl h
        · exact .inr ⟨ws, List.mem_cons_of_mem _ h1, h2⟩

theorem mem_group {β : Type} {j : Nat} {x : β} {vs : List β} : ∀ {xs : List (Nat × β)},
    (j, vs) ∈ group xs → x ∈ vs → (j, x) ∈ xs
  | [], h, _ => absurd h List.not_mem_nil
  | y :: xs, h, hx => by
    rcases mem_put (l := group xs) h hx with ⟨rfl, rfl⟩ | ⟨ws, h1, h2⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_group h1 h2)

theorem put_ne_nil {β : Type} (k : Nat) (v : β) : ∀ (l : List (Nat × List β)), (∀ g ∈ l, g.2 ≠ []) → ∀ g ∈ put k v l, g.2 ≠ []
  | [], _, g, hg => by rw [put, List.mem_singleton] at hg; rw [hg]; exact List.cons_ne_nil _ _
  | (j, vs) :: l, h, g, hg => by
    unfold put at hg
    split at hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact List.cons_ne_nil _ _
      · exact h g (List.mem_cons_of_mem _ hg)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h _ List.mem_cons_self
      · exact put_ne_nil k v l (fun g hg => h g (List.mem_cons_of_mem _ hg)) g hg

/-- No group is empty. -/
theorem group_ne_nil {β : Type} : ∀ (xs : List (Nat × β)), ∀ g ∈ group xs, g.2 ≠ []
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, g, h => put_ne_nil x.1 x.2 (group xs) (group_ne_nil xs) g h

/-! ## The programs -/

/-- A term of a region's rows: the word it reads, the shift it reads it through, its side and its row. -/
abbrev Term := Nat × Nat × Nat × Nat

/-- A constant of a region's rows: its side, the constant and its row. -/
abbrev Const := Nat × Nat × Nat

/-- The pairs of one matrix as groups, and whether they are the first components': each first with its seconds, or each second
with its firsts, whichever are fewer groups. -/
def sideGroups (ps : List (Nat × Nat)) : Bool × List (Nat × List Nat) :=
  if (group ps).length ≤ (group (ps.map fun p => (p.2, p.1))).length then (true, group ps)
  else (false, group (ps.map fun p => (p.2, p.1)))

/-- The terms by shift, those of a shift by side, and those of a side as `sideGroups` of its rows and words. -/
def byShift (ts : List Term) : List (Nat × List (Nat × Bool × List (Nat × List Nat))) :=
  (group (ts.map fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1))).map fun g => (g.1, (group g.2).map fun c => (c.1, sideGroups c.2))

/-- The constants by side, and those of a side by constant. -/
def bySide (cs : List Const) : List (Nat × List (Nat × List Nat)) := (group cs).map fun g => (g.1, group g.2)

/-- The sum of the values `at_` of `ps`. -/
def sumAt (at_ : Nat → V) (ps : List Nat) : VM F V := lin 0 ((ps.map at_).map fun r => (r, 1))

/-- The sum of what `f` leaves for each item. -/
def sumOver {β : Type} (f : β → VM F V) (l : List β) : VM F V := do
  let ts ← l.mapM f
  lin 0 (ts.map fun r => (r, 1))

theorem sumOver_map {β γ : Type} (f : β → VM F V) (g : γ → β) (l : List γ) :
    sumOver f (l.map g) = sumOver (fun c => f (g c)) l := by
  unfold sumOver; rw [List.mapM_map]; rfl

/-- `Σ_g key(g) · Σ item`: a product for each group. -/
def grouped (key item : Nat → V) (gs : List (Nat × List Nat)) : VM F V :=
  sumOver (fun g => do mul (← sumAt item g.2) (key g.1)) gs

/-- `x`, times the weight of side `k`: the first side's is one. -/
def sided (side : Nat → V) (k : Nat) (x : V) : VM F V := if k = 0 then pure x else mul x (side k)

/-- The terms of one side of a shift: over its rows, or over its words. -/
def sideTerms (row word : Nat → V) (c : Bool × List (Nat × List Nat)) : VM F V :=
  if c.1 then grouped row word c.2 else grouped word row c.2

/-- The terms of one side of a shift, by the side's weight. -/
def sideSum (row word side : Nat → V) (c : Nat × Bool × List (Nat × List Nat)) : VM F V := do
  let x ← sideTerms row word c.2
  sided side c.1 x

/-- The terms of one shift, by its form `f`. -/
def shiftSum (row word side : Nat → V) (f : V) (cs : List (Nat × Bool × List (Nat × List Nat))) : VM F V := do
  let x ← sumOver (sideSum row word side) cs
  mul x f

/-- The step weight: `row` and `word` the `eq` tables of the row point and the word point, `shift` the forms of the shifts and
`side` the weights of the sides after the first. -/
def weight (row word shift side : Nat → V) (gs : List (Nat × List (Nat × Bool × List (Nat × List Nat)))) : VM F V :=
  sumOver (fun g => shiftSum row word side (shift g.1) g.2) gs

/-- The bits a constant has. -/
def bitsOf (c : Nat) : List Nat := (List.range 64).filter c.testBit

/-- The constants of one side, by the side's weight: a product for each constant, `bit` the `eq` table of the bit point. -/
def sideConsts (bit row side : Nat → V) (c : Nat × List (Nat × List Nat)) : VM F V := do
  let x ← sumOver (fun k => do mul (← sumAt row k.2) (← sumAt bit (bitsOf k.1))) c.2
  sided side c.1 x

/-- The constants' sum. -/
def constants (bit row side : Nat → V) (cs : List (Nat × List (Nat × List Nat))) : VM F V :=
  sumOver (sideConsts bit row side) cs

/-! ## What they leave -/

variable {S : Streams}

theorem holdsAll_map {s : St F} {β : Type} (f : β → V) (val : β → F.E) :
    ∀ l : List β, (∀ b ∈ l, Holds S s (f b) (val b)) → HoldsAll S s (l.map f) (l.map val)
  | [], _ => .nil
  | b :: l, h => .cons (h b List.mem_cons_self) (holdsAll_map f val l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A program run on each item, whose results hold their values. -/
theorem mapM_holds {β : Type} (f : β → VM F V) (val : β → F.E) (s0 : St F) :
    ∀ (l : List β), (∀ b ∈ l, ∀ s, Ext S s0 s True → Spec S s (f b) True (Val S s (val b))) →
      ∀ s, Ext S s0 s True → Spec S s (l.mapM f) True (fun vs s' => HoldsAll S s' vs (l.map val) ∧ Same s s')
  | [], _, s, hs => by rw [List.mapM_nil]; exact Spec.pure hs.inv _ ⟨.nil, rfl, rfl⟩
  | b :: l, hf, s, hs => by
    rw [List.mapM_cons]
    refine Spec.bindT (hf b List.mem_cons_self s hs) ?_
    rintro v s1 h1 ⟨hv, hc1, he1⟩
    have hs1 : Ext S s0 s1 True := (hs.trans h1).congr (by simp)
    refine Spec.bindT (mapM_holds f val s0 l (fun b hb => hf b (List.mem_cons_of_mem _ hb)) s1 hs1) ?_
    rintro vs s2 h2 ⟨hvs, hc2, he2⟩
    exact Spec.pure h2.inv _ ⟨.cons (hv.mono h2) hvs, by rw [hc2, hc1], by rw [he2, he1]⟩

theorem lin_holds {s : St F} (h : Inv S s) {vs : List V} {es : List F.E} (hv : HoldsAll S s vs es) :
    Spec S s (lin 0 (vs.map fun r => (r, 1))) True (Val S s (total es)) :=
  (linSum_spec h hv 0).conseq Iff.rfl fun _ _ _ h => by
    have e : (0 : F.E) + total es = total es := by grind
    rwa [e] at h

/-- The sum of what a program leaves for each item. -/
theorem sumOver_spec {β : Type} (f : β → VM F V) (val : β → F.E) (l : List β) {s : St F} (h : Inv S s)
    (hf : ∀ b ∈ l, ∀ s', Ext S s s' True → Spec S s' (f b) True (Val S s' (val b))) :
    Spec S s (sumOver f l) True (Val S s (total (l.map val))) := by
  unfold sumOver
  refine Spec.bindT (mapM_holds f val s l hf s (Ext.refl h)) ?_
  rintro ts s1 h1 ⟨ht, hc, he⟩
  exact (lin_holds h1.inv ht).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc], by rw [hq.2.2, he]⟩

theorem sumAt_spec {s : St F} (h : Inv S s) (at_ : Nat → V) (w : Nat → F.E) (ps : List Nat)
    (hp : ∀ p ∈ ps, Holds S s (at_ p) (w p)) : Spec S s (sumAt at_ ps) True (Val S s (total (ps.map w))) :=
  lin_holds h (holdsAll_map at_ w ps hp)

/-- A sum over a list of products of two sums. -/
theorem products_spec {β : Type} (f g : β → VM F V) (x y : β → F.E) (l : List β) {s : St F} (h : Inv S s)
    (hf : ∀ b ∈ l, ∀ s', Ext S s s' True → Spec S s' (f b) True (Val S s' (x b)))
    (hg : ∀ b ∈ l, ∀ s', Ext S s s' True → Spec S s' (g b) True (Val S s' (y b))) :
    Spec S s (sumOver (fun b => do mul (← f b) (← g b)) l) True (Val S s (total (l.map fun b => x b * y b))) := by
  refine sumOver_spec _ (fun b => x b * y b) l h ?_
  intro b hb s1 h1
  refine Spec.bindT (hf b hb s1 h1) ?_
  rintro u s2 h2 ⟨hu, hc2, he2⟩
  refine Spec.bindT (hg b hb s2 ((h1.trans h2).congr (by simp))) ?_
  rintro v s3 h3 ⟨hv, hc3, he3⟩
  exact (mul_spec h3.inv (hu.mono h3) hv).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc3, hc2], by rw [hq.2.2, he3, he2]⟩

/-- A register that holds a value, as a program. -/
theorem pure_spec {s0 s : St F} (h : Ext S s0 s True) {v : V} {x : F.E} (hv : Holds S s0 v x) :
    Spec S s (pure v) True (Val S s x) := Spec.pure h.inv v ⟨hv.mono h, rfl, rfl⟩

/-- A sum over groups, each item's term with a factor of its key. -/
theorem group_mul {β : Type} (k : Nat → F.E) (h : Nat → β → F.E) (xs : List (Nat × β)) :
    total ((group xs).map fun g => total (g.2.map (h g.1)) * k g.1) = total (xs.map fun x => h x.1 x.2 * k x.1) := by
  rw [← sumG_group (fun j x => h j x * k j) xs]
  unfold sumG
  congr 1
  refine List.map_congr_left fun g _ => ?_
  have e : (g.2.map fun x => h g.1 x * k g.1) = (g.2.map (h g.1)).map (k g.1 * ·) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => by show _ = k g.1 * h g.1 x; grind
  rw [e, total_mul]; grind

/-- An item of the group `g`. -/
theorem group_item {β : Type} {xs : List (Nat × β)} {g : Nat × List β} (hg : g ∈ group xs) : ∃ x, (g.1, x) ∈ xs := by
  obtain ⟨k, l⟩ := g
  cases l with
  | nil => exact absurd rfl (group_ne_nil xs _ hg)
  | cons x l => exact ⟨x, mem_group hg List.mem_cons_self⟩

/-- **A matrix by its groups** is the sum over its pairs. -/
theorem grouped_spec {s : St F} (h : Inv S s) (key item : Nat → V) (kv iv : Nat → F.E) (ts : List (Nat × Nat))
    (hk : ∀ t ∈ ts, Holds S s (key t.1) (kv t.1)) (hi : ∀ t ∈ ts, Holds S s (item t.2) (iv t.2)) :
    Spec S s (grouped key item (group ts)) True (Val S s (total (ts.map fun t => iv t.2 * kv t.1))) := by
  have e := products_spec (fun o : Nat × List Nat => sumAt item o.2) (fun o => pure (key o.1))
    (fun o => total (o.2.map iv)) (fun o => kv o.1) (group ts) h
    (fun o ho s1 h1 => sumAt_spec h1.inv item iv o.2 fun p hpm => (hi _ (mem_group ho hpm)).mono h1)
    (fun o ho s1 h1 => let ⟨_, hx⟩ := group_item ho; pure_spec h1 (hk _ hx))
  rw [group_mul kv (fun _ p => iv p) ts] at e
  simpa only [grouped, pure_bind] using e

/-- The groups of a side, by rows or by words, are the sum over its pairs. -/
theorem sideGroups_spec {s : St F} (h : Inv S s) (row word : Nat → V) (rv wv : Nat → F.E) (ps : List (Nat × Nat))
    (hr : ∀ p ∈ ps, Holds S s (row p.1) (rv p.1)) (hw : ∀ p ∈ ps, Holds S s (word p.2) (wv p.2)) :
    Spec S s (sideTerms row word (sideGroups ps)) True (Val S s (total (ps.map fun p => rv p.1 * wv p.2))) := by
  by_cases hle : (group ps).length ≤ (group (ps.map fun p => (p.2, p.1))).length
  · have e : sideGroups ps = (true, group ps) := by simp only [sideGroups, hle, ↓reduceIte]
    rw [e]
    show Spec S s (grouped row word (group ps)) True _
    have key := grouped_spec h row word rv wv ps hr hw
    have em : (ps.map fun p => wv p.2 * rv p.1) = ps.map fun p => rv p.1 * wv p.2 :=
      List.map_congr_left fun p _ => by grind
    rw [em] at key
    exact key
  · have e : sideGroups ps = (false, group (ps.map fun p => (p.2, p.1))) := by simp only [sideGroups, hle, ↓reduceIte]
    rw [e]
    show Spec S s (grouped word row (group (ps.map fun p => (p.2, p.1)))) True _
    have key := grouped_spec h word row wv rv (ps.map fun p => (p.2, p.1))
      (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact hw p hp)
      (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact hr p hp)
    rw [List.map_map] at key
    exact key

/-- A value by a side's weight. -/
theorem sided_spec {s0 s : St F} (h : Ext S s0 s True) (side : Nat → V) (gv : Nat → F.E) (hg0 : gv 0 = 1) (k : Nat) {x : V}
    {e : F.E} (hx : Holds S s x e) (hs : k ≠ 0 → Holds S s0 (side k) (gv k)) :
    Spec S s (sided side k x) True (Val S s (e * gv k)) := by
  unfold sided
  by_cases hk : k = 0
  · subst hk
    have e1 : e * gv 0 = e := by rw [hg0]; grind
    rw [e1]
    simp only [↓reduceIte]
    exact Spec.pure h.inv x ⟨hx, rfl, rfl⟩
  · simp only [hk, ↓reduceIte]
    exact mul_spec h.inv hx ((hs hk).mono h)

/-- One side of a shift's terms: the sum over its pairs, by the side's weight. -/
theorem sideSum_spec {s : St F} (h : Inv S s) (row word side : Nat → V) (rv wv gv : Nat → F.E) (hg0 : gv 0 = 1) (k : Nat)
    (ps : List (Nat × Nat)) (hr : ∀ p ∈ ps, Holds S s (row p.1) (rv p.1)) (hw : ∀ p ∈ ps, Holds S s (word p.2) (wv p.2))
    (hs : k ≠ 0 → Holds S s (side k) (gv k)) :
    Spec S s (sideSum row word side (k, sideGroups ps)) True (Val S s (total (ps.map fun p => rv p.1 * wv p.2) * gv k)) := by
  unfold sideSum
  refine Spec.bindT (sideGroups_spec h row word rv wv ps hr hw) ?_
  rintro v s1 h1 ⟨hv, hc, he⟩
  exact (sided_spec h1 side gv hg0 k hv hs).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc], by rw [hq.2.2, he]⟩

/-- One shift's terms `(side, row, word)`: the sum over them, by the shift's form. -/
theorem shiftSum_spec {s : St F} (h : Inv S s) (row word side : Nat → V) (f : V) (rv wv gv : Nat → F.E) (fv : F.E)
    (hg0 : gv 0 = 1) (xs : List (Nat × Nat × Nat)) (hr : ∀ x ∈ xs, Holds S s (row x.2.1) (rv x.2.1))
    (hw : ∀ x ∈ xs, Holds S s (word x.2.2) (wv x.2.2)) (hs : ∀ x ∈ xs, x.1 ≠ 0 → Holds S s (side x.1) (gv x.1))
    (hf : Holds S s f fv) :
    Spec S s (shiftSum row word side f ((group xs).map fun c => (c.1, sideGroups c.2))) True
      (Val S s (total (xs.map fun x => rv x.2.1 * wv x.2.2 * gv x.1) * fv)) := by
  unfold shiftSum
  rw [sumOver_map]
  have key := sumOver_spec (fun c : Nat × List (Nat × Nat) => sideSum row word side (c.1, sideGroups c.2))
    (fun c => total (c.2.map fun p => rv p.1 * wv p.2) * gv c.1) (group xs) h
    (fun c hc s1 h1 => sideSum_spec h1.inv row word side rv wv gv hg0 c.1 c.2
      (fun p hp => (hr _ (mem_group hc hp)).mono h1) (fun p hp => (hw _ (mem_group hc hp)).mono h1)
      (fun hk => let ⟨_, hx⟩ := group_item hc; (hs _ hx hk).mono h1))
  rw [group_mul gv (fun _ p => rv p.1 * wv p.2) xs] at key
  refine Spec.bindT key ?_
  rintro v s1 h1 ⟨hv, hc, he⟩
  exact (mul_spec h1.inv hv (hf.mono h1)).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc], by rw [hq.2.2, he]⟩

/-- **The step weight** is the sum over the terms: the row's and the word's `eq`, the side's weight and the shift's form. -/
theorem weight_spec {s : St F} (h : Inv S s) (row word shift side : Nat → V) (rv wv sv gv : Nat → F.E) (hg0 : gv 0 = 1)
    (ts : List Term) (hr : ∀ t ∈ ts, Holds S s (row t.2.2.2) (rv t.2.2.2)) (hw : ∀ t ∈ ts, Holds S s (word t.1) (wv t.1))
    (hs : ∀ t ∈ ts, Holds S s (shift t.2.1) (sv t.2.1))
    (hg : ∀ t ∈ ts, t.2.2.1 ≠ 0 → Holds S s (side t.2.2.1) (gv t.2.2.1)) :
    Spec S s (weight row word shift side (byShift ts)) True
      (Val S s (total (ts.map fun t => rv t.2.2.2 * wv t.1 * gv t.2.2.1 * sv t.2.1))) := by
  unfold weight byShift
  rw [sumOver_map]
  have key := sumOver_spec
    (fun g : Nat × List (Nat × Nat × Nat) => shiftSum row word side (shift g.1) ((group g.2).map fun c => (c.1, sideGroups c.2)))
    (fun g => total (g.2.map fun x => rv x.2.1 * wv x.2.2 * gv x.1) * sv g.1)
    (group (ts.map fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1))) h
    (fun g hg' s1 h1 => by
      have mem : ∀ x ∈ g.2, ∃ t ∈ ts, (t.2.1, t.2.2.1, t.2.2.2, t.1) = (g.1, x) := fun x hx =>
        List.mem_map.mp (mem_group hg' hx)
      refine shiftSum_spec h1.inv row word side (shift g.1) rv wv gv (sv g.1) hg0 g.2 ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨t, ht, e⟩ := mem x hx
        have e2 : x.2.1 = t.2.2.2 := by rw [← (Prod.mk.inj e).2]
        rw [e2]; exact (hr t ht).mono h1
      · intro x hx
        obtain ⟨t, ht, e⟩ := mem x hx
        have e2 : x.2.2 = t.1 := by rw [← (Prod.mk.inj e).2]
        rw [e2]; exact (hw t ht).mono h1
      · intro x hx hk
        obtain ⟨t, ht, e⟩ := mem x hx
        have e2 : x.1 = t.2.2.1 := by rw [← (Prod.mk.inj e).2]
        rw [e2] at hk ⊢; exact (hg t ht hk).mono h1
      · obtain ⟨x, hx⟩ := group_item hg'
        obtain ⟨t, ht, e⟩ := List.mem_map.mp hx
        have e1 : g.1 = t.2.1 := by rw [← (Prod.mk.inj e).1]
        rw [e1]; exact (hs t ht).mono h1)
  rw [group_mul sv (fun _ x => rv x.2.1 * wv x.2.2 * gv x.1) (ts.map fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1)), List.map_map] at key
  exact key

/-- One side's constants `(constant, row)`: the bits of each at the bit point, by its row, and by the side's weight. -/
theorem sideConsts_spec {s : St F} (h : Inv S s) (bit row side : Nat → V) (bv rv gv : Nat → F.E) (hg0 : gv 0 = 1) (k : Nat)
    (cs : List (Nat × Nat)) (hb : ∀ j, j < 64 → Holds S s (bit j) (bv j)) (hr : ∀ c ∈ cs, Holds S s (row c.2) (rv c.2))
    (hs : k ≠ 0 → Holds S s (side k) (gv k)) :
    Spec S s (sideConsts bit row side (k, group cs)) True
      (Val S s (total (cs.map fun c => rv c.2 * total ((bitsOf c.1).map bv)) * gv k)) := by
  unfold sideConsts
  have key := products_spec (fun c : Nat × List Nat => sumAt row c.2) (fun c => sumAt bit (bitsOf c.1))
    (fun c => total (c.2.map rv)) (fun c => total ((bitsOf c.1).map bv)) (group cs) h
    (fun c hc s1 h1 => sumAt_spec h1.inv row rv c.2 fun p hpm => (hr _ (mem_group hc hpm)).mono h1)
    (fun c _ s1 h1 => sumAt_spec h1.inv bit bv (bitsOf c.1) fun j hj =>
      (hb j (List.mem_range.mp (List.mem_filter.mp hj).1)).mono h1)
  rw [group_mul (fun c => total ((bitsOf c).map bv)) (fun _ p => rv p) cs] at key
  refine Spec.bindT key ?_
  rintro v s1 h1 ⟨hv, hc, he⟩
  exact (sided_spec h1 side gv hg0 k hv hs).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc], by rw [hq.2.2, he]⟩

/-- **The constants' sum**: the bits of each constant at the bit point, by its row and its side's weight. -/
theorem constants_spec {s : St F} (h : Inv S s) (bit row side : Nat → V) (bv rv gv : Nat → F.E) (hg0 : gv 0 = 1) (cs : List Const)
    (hb : ∀ j, j < 64 → Holds S s (bit j) (bv j)) (hr : ∀ c ∈ cs, Holds S s (row c.2.2) (rv c.2.2))
    (hg : ∀ c ∈ cs, c.1 ≠ 0 → Holds S s (side c.1) (gv c.1)) :
    Spec S s (constants bit row side (bySide cs)) True
      (Val S s (total (cs.map fun c => rv c.2.2 * total ((bitsOf c.2.1).map bv) * gv c.1))) := by
  unfold constants bySide
  rw [sumOver_map]
  have key := sumOver_spec (fun g : Nat × List (Nat × Nat) => sideConsts bit row side (g.1, group g.2))
    (fun g => total (g.2.map fun c => rv c.2 * total ((bitsOf c.1).map bv)) * gv g.1) (group cs) h
    (fun g hg' s1 h1 => sideConsts_spec h1.inv bit row side bv rv gv hg0 g.1 g.2 (fun j hj => (hb j hj).mono h1)
      (fun c hc => (hr _ (mem_group hg' hc)).mono h1)
      (fun hk => let ⟨_, hx⟩ := group_item hg'; (hg _ hx hk).mono h1))
  rw [group_mul gv (fun _ c => rv c.2 * total ((bitsOf c.1).map bv)) cs] at key
  exact key

#assert_std_axioms weight_spec constants_spec

/-! ## The table of a shorter point

Regions of fewer rows read a shorter prefix of the one row point. The `eq` table of a point less its last coordinate is
the sums of the pairs of entries that differ in that coordinate, so every region reads the one table of the longest
point, and no table is made twice. -/

/-- One step of `eq_table`: the table of one more coordinate `r`, the low half `t (1 + r)` as `t + t r`. -/
def tabStep (T : List F.E) (r : F.E) : List F.E := T.map (fun t => t + t * r) ++ T.map (· * r)

/-- The two halves of a table of one more coordinate add up to the table. -/
theorem zipWith_tabStep (T : List F.E) (r : F.E) :
    List.zipWith (· + ·) (T.map fun t => t + t * r) (T.map (· * r)) = T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    have e : t + t * r + t * r = t := by
      have h2 : (1 : F.E) + 1 = 0 := ChallengeField.char2 F
      grind
    rw [e]

/-- The sums of the two halves of a table: of the pairs of entries that differ in the last coordinate. -/
def halveSteps (table : List V) : VM F (List V) :=
  ((table.take (table.length / 2)).zip (table.drop (table.length / 2))).mapM fun p => add p.1 p.2

/-- `halveSteps`, one structured operation. -/
def halveTable (table : List V) : VM F (List V) := marked .halve [] table id (halveSteps table)

/-- The sums of the pairs of two lists of registers. -/
theorem addPairs_spec : ∀ {lo hi : List V} {a b : List F.E} {s : St F}, Inv S s → HoldsAll S s lo a → HoldsAll S s hi b →
    Spec S s ((lo.zip hi).mapM fun p => add p.1 p.2) True
      (fun vs s' => HoldsAll S s' vs (List.zipWith (· + ·) a b) ∧ Same s s')
  | _, _, _, _, s, h, .nil, _ => by
    rw [List.zip_nil_left, List.mapM_nil]; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | _, _, _, _, s, h, .cons _ _, .nil => by
    rw [List.zip_nil_right, List.mapM_nil]; exact Spec.pure h _ ⟨.nil, rfl, rfl⟩
  | _, _, _, _, s, h, .cons hv hvs, .cons hw hws => by
    rw [List.zip_cons_cons, List.mapM_cons]
    refine Spec.bindT (add_spec h hv hw) ?_
    rintro v s1 h1 ⟨hx, hc1, he1⟩
    refine Spec.bindT (addPairs_spec h1.inv (hvs.mono h1) (hws.mono h1)) ?_
    rintro vs s2 h2 ⟨hxs, hc2, he2⟩
    exact Spec.pure h2.inv _ ⟨.cons (hx.mono h2) hxs, by rw [hc2, hc1], by rw [he2, he1]⟩

/-- What registers hold does not depend on the structured operations noted. -/
theorem holdsAll_marks {s : St F} {vs : List V} {es : List F.E} (ms : List Mark) (h : HoldsAll S s vs es) :
    HoldsAll S { s with marks := ms } vs es := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

/-- **Halving a table of one more coordinate leaves the table**: the registers hold the `eq` table of the point less its last
coordinate. -/
theorem halveTable_spec {s : St F} (h : Inv S s) {lo hi : List V} {T : List F.E} (r : F.E) (hlen : lo.length = hi.length)
    (hl : HoldsAll S s lo (T.map fun t => t + t * r)) (hh : HoldsAll S s hi (T.map (· * r))) :
    Spec S s (halveTable (lo ++ hi)) True (fun vs s' => HoldsAll S s' vs T ∧ Same s s') := by
  have e : (lo ++ hi).length / 2 = lo.length := by rw [List.length_append, ← hlen]; omega
  have key := addPairs_spec h hl hh
  rw [zipWith_tabStep] at key
  refine marked_spec .halve [] (lo ++ hi) id ?_ fun vs s' ms hq => ⟨?_, hq.2⟩
  · unfold halveSteps
    rw [e, List.take_left, List.drop_left]
    exact key
  · exact holdsAll_marks ms hq.1

#assert_std_axioms halveTable_spec

/-! ## As a list of numbers -/

/-- The groups as a list: how many, then of each its key, how many items, and the items. -/
def flat (gs : List (Nat × List Nat)) : List Nat := gs.length :: gs.flatMap fun g => g.1 :: g.2.length :: g.2

/-- `bySide`'s groups as a list: how many sides, then of each the side and its constants' groups. -/
def flatSides (cs : List (Nat × List (Nat × List Nat))) : List Nat := cs.length :: cs.flatMap fun c => c.1 :: flat c.2

/-- `byShift`'s groups as a list, a shift by its place in `ops`: how many shifts, then of each its place, how many sides, and of
each side the side, whether its groups are its rows', and the groups. -/
def flatShifts (ops : List Nat) (gs : List (Nat × List (Nat × Bool × List (Nat × List Nat)))) : List Nat :=
  gs.length :: gs.flatMap fun g => ops.idxOf g.1 :: g.2.length :: g.2.flatMap fun c => c.1 :: c.2.1.toNat :: flat c.2.2

end PanZk.Zkvm.TransparentRows
