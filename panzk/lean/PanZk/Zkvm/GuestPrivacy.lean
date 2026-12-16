import Dsig.Tactics.StdAxioms

/-!
Joint algebraic observations at a fixed public tape. A mask used twice
has one coordinate. A fresh node has a new coin block. See
docs/notes/guest-privacy.md for the scope of the model.
-/
namespace PanZk.Zkvm.GuestPrivacy
set_option autoImplicit false

variable {C D V W : Type} {n m k s : Nat}

/-- A reversible change of uniform coins, with equal observations. -/
structure Match (a b : C → V) where
  go : C → C
  back : C → C
  left : ∀ x, back (go x) = x
  right : ∀ x, go (back x) = x
  same : ∀ x, b (go x) = a x

variable {a b : C → V}

theorem Match.exact (p : Match a b) (observe : V → W)
    (xs : List C) (distinct : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (xs.map (observe ∘ a)).Perm (xs.map (observe ∘ b)) := by
  have nd : (xs.map p.go).Nodup := by
    apply List.Pairwise.map _ _ distinct
    intro x y h e
    apply h
    simpa only [p.left] using congrArg p.back e
  have all : (xs.map p.go).Perm xs := by
    rw [List.perm_ext_iff_of_nodup nd distinct]
    intro r
    exact ⟨fun _ => full r, fun _ => List.mem_map.mpr ⟨_, full _, p.right r⟩⟩
  simpa only [List.map_map, Function.comp_def, p.same] using all.map (observe ∘ b)

/-- This covers repeated use of a child observation, including different
    projections of the same bytes by different consumers. -/
def Match.post (p : Match a b) (f : V → W) : Match (f ∘ a) (f ∘ b) where
  go := p.go
  back := p.back
  left := p.left
  right := p.right
  same x := congrArg f (p.same x)

def extend (a : C → V) (next : C → D → W) (x : C × D) : V × W :=
  (a x.1, next x.1 x.2)

/-- A fresh parent's private inputs may depend on *all* earlier coins.
    Choose its change of coins after matching the earlier proofs. -/
def Match.append (p : Match a b) {f g : C → D → W}
    (q : ∀ x, Match (f x) (g (p.go x))) :
    Match (extend a f) (extend b g) where
  go x := (p.go x.1, (q x.1).go x.2)
  back y := (p.back y.1, (q (p.back y.1)).back y.2)
  left x := by
    refine Prod.ext (p.left x.1) ?_
    have e : ∀ y, y = x.1 → (q y).back ((q x.1).go x.2) = x.2 := by
      intro y h
      subst y
      exact (q x.1).left x.2
    exact e _ (p.left x.1)
  right y := by simp only [p.right, Match.right]
  same x := Prod.ext (p.same x.1) ((q x.1).same x.2)

private theorem cancel (x y : BitVec n) : x ^^^ y ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem front (x y : BitVec n) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem diff (a b x y : BitVec n) (h : a ^^^ x = b ^^^ y) :
    x ^^^ y = a ^^^ b := by
  have e : x = a ^^^ (b ^^^ y) := by rw [← h, front]
  rw [e, ← BitVec.xor_assoc, cancel]

private theorem shift (a b x : BitVec n) :
    b ^^^ (x ^^^ (a ^^^ b)) = a ^^^ x := by
  rw [← BitVec.xor_assoc x, BitVec.xor_comm b, cancel, BitVec.xor_comm]

/-- Both measurements see the same uniform mask vector. Columns are
    actual independent randomness, even when used in multiple roles. -/
structure Shared (n m k : Nat) where
  first : BitVec n → BitVec m
  second : BitVec n → BitVec k
  firstXor : ∀ x y, first (x ^^^ y) = first x ^^^ first y
  secondXor : ∀ x y, second (x ^^^ y) = second x ^^^ second y

abbrev Offset (m k : Nat) := BitVec m × BitVec k

namespace Shared
variable (d : Shared n m k) (u v : Offset m k)

def view (r : BitVec n) : Offset m k :=
  (u.1 ^^^ d.first r, u.2 ^^^ d.second r)

def Fits : Prop := ∃ t, d.first t = u.1 ^^^ v.1 ∧ d.second t = u.2 ^^^ v.2

/-- Any intersection of the supports gives a *common* translation.
    A failed image test thus implies disjoint supports. -/
theorem of_equal {x y : BitVec n} (h : d.view u x = d.view v y) : d.Fits u v := by
  refine ⟨x ^^^ y, ?_, ?_⟩
  · rw [d.firstXor]
    exact diff _ _ _ _ (congrArg Prod.fst h)
  · rw [d.secondXor]
    exact diff _ _ _ _ (congrArg Prod.snd h)

noncomputable def translate (h : d.Fits u v) : Match (d.view u) (d.view v) where
  go x := x ^^^ Classical.choose h
  back x := x ^^^ Classical.choose h
  left x := cancel _ _
  right x := cancel _ _
  same x := by
    obtain ⟨h₁,h₂⟩ := Classical.choose_spec h
    simp only [view, d.firstXor, d.secondXor, h₁, h₂, shift]

theorem criterion (xs : List (BitVec n)) (distinct : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (xs.map (d.view u)).Perm (xs.map (d.view v)) ↔ d.Fits u v := by
  constructor
  · intro perm
    have mem := perm.mem_iff.mp (List.mem_map.mpr ⟨0,full 0,rfl⟩)
    obtain ⟨y, _, e⟩ := List.mem_map.mp mem
    exact d.of_equal u v e.symm
  · intro fit
    exact (d.translate u v fit).exact id xs distinct full

/-- Once the first view is fixed by t, only the kernel of the first map
    may repair the second. This is independent of the choice of t. -/
theorem residual (t : BitVec n) (ht : d.first t = u.1 ^^^ v.1) :
    d.Fits u v ↔ ∃ r, d.first r = 0#m ∧ d.second r = (u.2 ^^^ v.2) ^^^ d.second t := by
  constructor
  · rintro ⟨x,h₁,h₂⟩
    exact ⟨x ^^^ t, by rw [d.firstXor,h₁,ht,BitVec.xor_self], by rw [d.secondXor,h₂]⟩
  · rintro ⟨r,h₁,h₂⟩
    exact ⟨r ^^^ t, by rw [d.firstXor,h₁,BitVec.zero_xor,ht], by rw [d.secondXor,h₂,cancel]⟩

end Shared

/-- Two sends with one identical pad can hide only matching differences. -/
theorem reuse (u v : Offset n n) :
    (Shared.mk id id (fun _ _ => rfl) (fun _ _ => rfl)).Fits u v ↔
      u.1 ^^^ v.1 = u.2 ^^^ v.2 := by
  constructor
  · rintro ⟨_,h,k⟩
    exact h.symm.trans k
  · exact fun h => ⟨_,rfl,h⟩

/-- Grouped hidden slots ordered as sends, product, alpha and cross pad.
    The corresponding view orders z before the padded cross. Such a fixed
    permutation has no effect on the criterion. -/
abbrev Fields (s k : Nat) := BitVec s × BitVec k × BitVec k × BitVec k

/-- At fixed verifier challenges the four offsets are the clear sends,
    u*v, e*u, and alpha*v. Arbitrary functions of earlier slots suffice.
    No linearity is required for the products. -/
structure Recorder (s k : Nat) where
  sends : BitVec s
  products : BitVec s → BitVec k
  opened : BitVec s → BitVec k → BitVec k
  cross : BitVec s → BitVec k → BitVec k → BitVec k

namespace Recorder
variable (a b : Recorder s k)

def showFields (r : Fields s k) : Fields s k :=
  let (x,w,α,t) := r
  (x ^^^ a.sends, w ^^^ a.products x, α ^^^ a.opened x w, t ^^^ a.cross x w α)

def explain (o : Fields s k) : Fields s k :=
  let x := o.1 ^^^ a.sends
  let w := o.2.1 ^^^ a.products x
  let α := o.2.2.1 ^^^ a.opened x w
  (x,w,α,o.2.2.2 ^^^ a.cross x w α)

theorem explain_show (r : Fields s k) : a.explain (a.showFields r) = r := by
  simp only [explain,showFields,cancel]

theorem show_explain (o : Fields s k) : a.showFields (a.explain o) = o := by
  simp only [explain,showFields,cancel]

def pair : Match a.showFields b.showFields where
  go r := b.explain (a.showFields r)
  back r := a.explain (b.showFields r)
  left r := by rw [b.show_explain,a.explain_show]
  right r := by rw [a.show_explain,b.explain_show]
  same r := b.show_explain _

end Recorder

/-- The remaining independent coordinates include BOTH the batch slots
    and the uniform table words. A remaining observation may read both. -/
structure Node (s k m l : Nat) where
  recorder : Recorder s k
  offset : Fields s k → Offset m l

namespace Node
variable {l : Nat} (d : Fields s k → Shared n m l) (f g : Node s k m l)

def base (o : Fields s k) := f.offset (f.recorder.explain o)

def view (coins : Fields s k × BitVec n) :=
  let o := f.recorder.showFields coins.1
  (o, (d o).view (f.base o) coins.2)

def Covers : Prop := ∀ o, (d o).Fits (f.base o) (g.base o)

/-- The correction of the suffix is allowed to depend on the matched
    messages. It cannot introduce a second copy of any shared mask. -/
noncomputable def pair (h : Covers d f g) : Match (view d f) (view d g) := by
  apply Match.append (f.recorder.pair g.recorder)
    (f := fun r => let o := f.recorder.showFields r; (d o).view (f.base o))
    (g := fun r => let o := g.recorder.showFields r; (d o).view (g.base o))
  intro r
  simp only [Match.same]
  exact (d _).translate _ _ (h _)

/-- Conditional image inclusion for every recorder output is necessary
    as well as sufficient for the full joint distribution. -/
theorem criterion (xs : List (Fields s k × BitVec n))
    (distinct : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (xs.map (view d f)).Perm (xs.map (view d g)) ↔ Covers d f g := by
  constructor
  · intro perm o
    have mem := perm.mem_iff.mp (List.mem_map.mpr ⟨(f.recorder.explain o,0),
      full _,rfl⟩)
    obtain ⟨⟨r,u⟩,_,e⟩ := List.mem_map.mp mem
    simp only [view,Recorder.show_explain,Prod.mk.injEq] at e
    obtain ⟨eq,rest⟩ := e
    rw [eq] at rest
    exact (d o).of_equal _ _ rest.symm
  · intro h
    exact (pair d f g h).exact id xs distinct full

end Node

variable {l : Nat}

/-- Inductive step for a journal with a reused child. Earlier views can
    already contain every occurrence of that child. The two parents can use
    different private inputs even after agreement on all earlier views. -/
noncomputable def Match.fresh (p : Match a b)
    (maps : V → Fields s k → Shared n m l)
    (f g : C → Node s k m l)
    (covers : ∀ x, Node.Covers (maps (a x)) (f x) (g (p.go x))) :
    Match (extend a (fun x => Node.view (maps (a x)) (f x)))
          (extend b (fun x => Node.view (maps (b x)) (g x))) := by
  apply p.append
  intro x
  rw [p.same]
  exact Node.pair _ _ _ (covers x)

#assert_std_axioms Match.exact Match.post Match.append Shared.criterion Shared.residual reuse
  Recorder.pair Node.criterion Match.fresh
end PanZk.Zkvm.GuestPrivacy
