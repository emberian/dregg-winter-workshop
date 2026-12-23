/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.TransparentShift
import Dsig.Tactics.StdAxioms

/-! # The public weight of a region's rows, by word

The verifier of a region's word rows needs two public sums over the rows, at drawn points: the
step weight, a term for each word a row reads through a shift, and the constants. Row by row,
each term is a product of its own. Here the terms are grouped by the word they read, and those
of a word by the shift they read it through: a word costs one product, a shift of it one, and a
term an addition. The groups are a function of the rows alone, so a program that holds them
(`dsig_solana_wire::semvm`) runs both sums as loops over data.

A term is `(word, shift, place)`. Its place says which row and side it is in: the weight of a
place is `eq(r_i, row) · γ^side` (`places`). `weight_spec` and `constants_spec` say that what the
programs leave are the sums over the terms and the constants as they were listed. -/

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

/-- A term of a region's rows: a word, the shift it is read through, and the term's place. -/
abbrev Term := Nat × Nat × Nat

/-- The terms by word, and those of a word by shift. -/
def byWord (ts : List Term) : List (Nat × List (Nat × List Nat)) := (group ts).map fun g => (g.1, group g.2)

/-- The weights of the places: a row's `eq` in the first side, `γ` and `γ²` times it in the others. -/
def places (eqRI : List V) (gamma g2 : V) : VM F (List V) := do
  let b ← eqRI.mapM fun e => mul e gamma
  let c ← eqRI.mapM fun e => mul e g2
  return eqRI ++ b ++ c

/-- The sum of the weights `at_` of the places `ps`. -/
def sumAt (at_ : Nat → V) (ps : List Nat) : VM F V := lin 0 ((ps.map at_).map fun r => (r, 1))

/-- The terms of one word: a product for each shift. -/
def wordTerms (shift place : Nat → V) (os : List (Nat × List Nat)) : VM F V := do
  let ts ← os.mapM fun o => do mul (← sumAt place o.2) (shift o.1)
  lin 0 (ts.map fun r => (r, 1))

/-- The step weight: a product for each word. -/
def weight (word shift place : Nat → V) (gs : List (Nat × List (Nat × List Nat))) : VM F V := do
  let ts ← gs.mapM fun g => do mul (← wordTerms shift place g.2) (word g.1)
  lin 0 (ts.map fun r => (r, 1))

/-- The bits a constant has. -/
def bitsOf (c : Nat) : List Nat := (List.range 64).filter c.testBit

/-- The constants' sum: a product for each constant, `bit` the `eq` table of the bit point. -/
def constants (bit place : Nat → V) (cs : List (Nat × List Nat)) : VM F V := do
  let ts ← cs.mapM fun c => do mul (← sumAt place c.2) (← sumAt bit (bitsOf c.1))
  lin 0 (ts.map fun r => (r, 1))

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

theorem sumAt_spec {s : St F} (h : Inv S s) (at_ : Nat → V) (w : Nat → F.E) (ps : List Nat)
    (hp : ∀ p ∈ ps, Holds S s (at_ p) (w p)) : Spec S s (sumAt at_ ps) True (Val S s (total (ps.map w))) :=
  lin_holds h (holdsAll_map at_ w ps hp)

/-- A sum over a list of products of two sums. -/
theorem products_spec {β : Type} (f g : β → VM F V) (x y : β → F.E) (l : List β) {s : St F} (h : Inv S s)
    (hf : ∀ b ∈ l, ∀ s', Ext S s s' True → Spec S s' (f b) True (Val S s' (x b)))
    (hg : ∀ b ∈ l, ∀ s', Ext S s s' True → Spec S s' (g b) True (Val S s' (y b))) :
    Spec S s (do let ts ← l.mapM fun b => do mul (← f b) (← g b)
                 lin 0 (ts.map fun r => (r, 1))) True (Val S s (total (l.map fun b => x b * y b))) := by
  refine Spec.bindT (mapM_holds _ (fun b => x b * y b) s l ?_ s (Ext.refl h)) ?_
  · intro b hb s1 h1
    refine Spec.bindT (hf b hb s1 h1) ?_
    rintro u s2 h2 ⟨hu, hc2, he2⟩
    refine Spec.bindT (hg b hb s2 ((h1.trans h2).congr (by simp))) ?_
    rintro v s3 h3 ⟨hv, hc3, he3⟩
    exact (mul_spec h3.inv (hu.mono h3) hv).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc3, hc2], by rw [hq.2.2, he3, he2]⟩
  · rintro ts s1 h1 ⟨ht, hc, he⟩
    exact (lin_holds h1.inv ht).conseq Iff.rfl fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, hc], by rw [hq.2.2, he]⟩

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

theorem wordTerms_spec {s : St F} (h : Inv S s) (shift place : Nat → V) (sv pv : Nat → F.E) (ts : List (Nat × Nat))
    (hs : ∀ t ∈ ts, Holds S s (shift t.1) (sv t.1)) (hp : ∀ t ∈ ts, Holds S s (place t.2) (pv t.2)) :
    Spec S s (wordTerms shift place (group ts)) True (Val S s (total (ts.map fun t => pv t.2 * sv t.1))) := by
  have key := products_spec (fun o : Nat × List Nat => sumAt place o.2) (fun o => pure (shift o.1))
    (fun o => total (o.2.map pv)) (fun o => sv o.1) (group ts) h
    (fun o ho s1 h1 => sumAt_spec h1.inv place pv o.2 fun p hpm => (hp _ (mem_group ho hpm)).mono h1)
    (fun o ho s1 h1 => let ⟨_, hx⟩ := group_item ho; pure_spec h1 (hs _ hx))
  rw [group_mul sv (fun _ p => pv p) ts] at key
  simpa only [wordTerms, pure_bind] using key

/-- **The step weight** is the sum over the terms: the word's value, the shift's form and the place's weight. -/
theorem weight_spec {s : St F} (h : Inv S s) (word shift place : Nat → V) (wv sv pv : Nat → F.E) (ts : List Term)
    (hw : ∀ t ∈ ts, Holds S s (word t.1) (wv t.1)) (hs : ∀ t ∈ ts, Holds S s (shift t.2.1) (sv t.2.1))
    (hp : ∀ t ∈ ts, Holds S s (place t.2.2) (pv t.2.2)) :
    Spec S s (weight word shift place (byWord ts)) True
      (Val S s (total (ts.map fun t => pv t.2.2 * sv t.2.1 * wv t.1))) := by
  have key := products_spec (fun g : Nat × List (Nat × Nat) => wordTerms shift place (group g.2)) (fun g => pure (word g.1))
    (fun g => total (g.2.map fun t => pv t.2 * sv t.1)) (fun g => wv g.1) (group ts) h
    (fun g hg s1 h1 => wordTerms_spec h1.inv shift place sv pv g.2 (fun t ht => (hs _ (mem_group hg ht)).mono h1)
      fun t ht => (hp _ (mem_group hg ht)).mono h1)
    (fun g hg s1 h1 => let ⟨_, hx⟩ := group_item hg; pure_spec h1 (hw _ hx))
  rw [group_mul wv (fun _ t => pv t.2 * sv t.1) ts] at key
  simp only [pure_bind] at key
  unfold weight byWord
  rw [List.mapM_map]
  exact key

/-- **The constants' sum**: the bits of each constant at the bit point, by the constant's place. -/
theorem constants_spec {s : St F} (h : Inv S s) (bit place : Nat → V) (bv pv : Nat → F.E) (cs : List (Nat × Nat))
    (hb : ∀ j, j < 64 → Holds S s (bit j) (bv j)) (hp : ∀ c ∈ cs, Holds S s (place c.2) (pv c.2)) :
    Spec S s (constants bit place (group cs)) True
      (Val S s (total (cs.map fun c => pv c.2 * total ((bitsOf c.1).map bv)))) := by
  have key := products_spec (fun c : Nat × List Nat => sumAt place c.2) (fun c => sumAt bit (bitsOf c.1))
    (fun c => total (c.2.map pv)) (fun c => total ((bitsOf c.1).map bv)) (group cs) h
    (fun c hc s1 h1 => sumAt_spec h1.inv place pv c.2 fun p hpm => (hp _ (mem_group hc hpm)).mono h1)
    (fun c _ s1 h1 => sumAt_spec h1.inv bit bv (bitsOf c.1) fun j hj =>
      (hb j (List.mem_range.mp (List.mem_filter.mp hj).1)).mono h1)
  rw [group_mul (fun c => total ((bitsOf c).map bv)) (fun _ p => pv p) cs] at key
  exact key

#assert_std_axioms weight_spec constants_spec

/-! ## As a list of numbers -/

/-- The groups as a list: how many, then of each its key, how many items, and the items. -/
def flat (gs : List (Nat × List Nat)) : List Nat := gs.length :: gs.flatMap fun g => g.1 :: g.2.length :: g.2

/-- `byWord`'s groups as a list, a shift by its place in `ops`. -/
def flat2 (ops : List Nat) (gs : List (Nat × List (Nat × List Nat))) : List Nat :=
  gs.length :: gs.flatMap fun g => g.1 :: flat (g.2.map fun o => (ops.idxOf o.1, o.2))

end PanZk.Zkvm.TransparentRows
