-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelModel

/-!
# PanZk.ZkLean.KernelSets — a set model with three universes

Sets are well-founded trees up to equality of members (`PSet`, `ZF`), in Lean's `Type 4`. A value is a pair of a tag
and a set: a type with its elements, a function with its domain and graph, a number, or the one proof. The universe
`U (k + 1)` holds the types built from `Type k`-many pieces (`Small`), for `k < 3`.

`threeUniverses : SetModel 3` is the result. Each further universe costs one more universe of Lean, and a Lean theorem lives
at a fixed one: there is a `SetModel N` for each numeral `N`, and this file does not have one for every `N` at once.
-/

namespace PanZk.ZkLean.KernelSets

set_option autoImplicit false
set_option linter.checkUnivs false

universe u k

/-! ## Trees and sets -/

inductive PSet : Type (u + 1) where
  | mk (ι : Type u) (f : ι → PSet) : PSet

/-- The same members, hereditarily. -/
def PSet.Eqv : PSet.{u} → PSet.{u} → Prop
  | ⟨_, f⟩, ⟨_, g⟩ => (∀ i, ∃ j, Eqv (f i) (g j)) ∧ ∀ j, ∃ i, Eqv (f i) (g j)

theorem PSet.Eqv.refl : ∀ x : PSet.{u}, Eqv x x
  | ⟨_, f⟩ => ⟨fun i => ⟨i, refl (f i)⟩, fun i => ⟨i, refl (f i)⟩⟩

theorem PSet.Eqv.symm : ∀ {x y : PSet.{u}}, Eqv x y → Eqv y x
  | ⟨_, _⟩, ⟨_, _⟩, ⟨h1, h2⟩ =>
    ⟨fun j => let ⟨i, h⟩ := h2 j; ⟨i, symm h⟩, fun i => let ⟨j, h⟩ := h1 i; ⟨j, symm h⟩⟩

theorem PSet.Eqv.trans : ∀ {x y z : PSet.{u}}, Eqv x y → Eqv y z → Eqv x z
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨h1, h2⟩, ⟨g1, g2⟩ =>
    ⟨fun i => let ⟨j, h⟩ := h1 i; let ⟨l, g⟩ := g1 j; ⟨l, trans h g⟩,
      fun l => let ⟨j, g⟩ := g2 l; let ⟨i, h⟩ := h2 j; ⟨i, trans h g⟩⟩

instance setoid : Setoid PSet.{u} := ⟨PSet.Eqv, PSet.Eqv.refl, PSet.Eqv.symm, PSet.Eqv.trans⟩

def ZF : Type (u + 1) := Quotient setoid.{u}

def ZF.mk (p : PSet.{u}) : ZF.{u} := Quotient.mk _ p

theorem ZF.rep (x : ZF.{u}) : ∃ p, ZF.mk p = x := Quotient.exists_rep x

noncomputable def ZF.out (x : ZF.{u}) : PSet.{u} := Classical.choose x.rep

theorem ZF.out_eq (x : ZF.{u}) : ZF.mk x.out = x := Classical.choose_spec x.rep

/-- The set of the values of a family. -/
noncomputable def fam {ι : Type u} (f : ι → ZF.{u}) : ZF.{u} := ZF.mk ⟨ι, fun i => (f i).out⟩

def Mem (x : ZF.{u}) (S : ZF.{u}) : Prop :=
  Quotient.liftOn S (fun s => match s with | ⟨_, f⟩ => ∃ i, ZF.mk (f i) = x) (by
    rintro ⟨ι, f⟩ ⟨κ, g⟩ ⟨h1, h2⟩
    apply propext
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, h⟩ := h1 i
      exact ⟨j, (Quotient.sound h).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, h⟩ := h2 j
      exact ⟨i, Quotient.sound h⟩)

theorem mem_fam {ι : Type u} {f : ι → ZF.{u}} {x : ZF.{u}} : Mem x (fam f) ↔ ∃ i, f i = x := by
  show (∃ i, ZF.mk (f i).out = x) ↔ _
  simp only [ZF.out_eq]

theorem mem_mk {ι : Type u} {f : ι → PSet.{u}} {x : ZF.{u}} : Mem x (ZF.mk ⟨ι, f⟩) ↔ ∃ i, ZF.mk (f i) = x := Iff.rfl

theorem ext {S T : ZF.{u}} (h : ∀ x, Mem x S ↔ Mem x T) : S = T := by
  obtain ⟨⟨ι, f⟩, rfl⟩ := S.rep
  obtain ⟨⟨κ, g⟩, rfl⟩ := T.rep
  refine Quotient.sound ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨j, h⟩ := mem_mk.1 ((h (ZF.mk (f i))).1 (mem_mk.2 ⟨i, rfl⟩))
    exact ⟨j, PSet.Eqv.symm (Quotient.exact h)⟩
  · obtain ⟨i, h⟩ := mem_mk.1 ((h (ZF.mk (g j))).2 (mem_mk.2 ⟨j, rfl⟩))
    exact ⟨i, Quotient.exact h⟩

/-- Every set is the set of the values of a family. -/
theorem exists_fam (S : ZF.{u}) : ∃ (ι : Type u) (f : ι → ZF.{u}), S = fam f := by
  obtain ⟨⟨ι, f⟩, rfl⟩ := S.rep
  exact ⟨ι, fun i => ZF.mk (f i), ext fun x => by rw [mem_fam, mem_mk]⟩

/-! ## Pairs and numbers -/

noncomputable def pr (a b : ZF.{u}) : ZF.{u} :=
  fam fun i : ULift.{u} Bool => fam fun j : ULift.{u} Bool => if i.down && j.down then b else a

theorem mem_pr {a b x : ZF.{u}} : Mem x (pr a b) ↔ (∀ y, Mem y x ↔ y = a) ∨ ∀ y, Mem y x ↔ y = a ∨ y = b := by
  have key : ∀ i : Bool, ∀ y, Mem y (fam fun j : ULift.{u} Bool => if i && j.down then b else a) ↔
      y = a ∨ (i = true ∧ y = b) := by
    intro i y
    rw [mem_fam]
    constructor
    · rintro ⟨⟨j⟩, rfl⟩; cases i <;> cases j <;> simp
    · rintro (rfl | ⟨rfl, rfl⟩)
      · exact ⟨⟨false⟩, by simp⟩
      · exact ⟨⟨true⟩, by simp⟩
  rw [show pr a b = fam fun i : ULift.{u} Bool => fam fun j : ULift.{u} Bool => if i.down && j.down then b else a from rfl,
    mem_fam]
  constructor
  · rintro ⟨⟨i⟩, rfl⟩
    cases i
    · exact Or.inl fun y => by simpa using key false y
    · exact Or.inr fun y => by simpa using key true y
  · rintro (h | h)
    · exact ⟨⟨false⟩, ext fun y => by rw [h]; simpa using key false y⟩
    · exact ⟨⟨true⟩, ext fun y => by rw [h]; simpa using key true y⟩

theorem pr_inj {a b c d : ZF.{u}} (h : pr a b = pr c d) : a = c ∧ b = d := by
  let sg := fun a : ZF.{u} => fam fun _ : PUnit.{u + 1} => a
  let up := fun a b : ZF.{u} => fam fun j : ULift.{u} Bool => if j.down then b else a
  have msg : ∀ a y, Mem y (sg a) ↔ y = a := fun a y => by
    rw [mem_fam]; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨⟩, h.symm⟩⟩
  have mup : ∀ a b y, Mem y (up a b) ↔ y = a ∨ y = b := fun a b y => by
    rw [mem_fam]
    constructor
    · rintro ⟨⟨j⟩, rfl⟩; cases j <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨false⟩, by simp⟩
      · exact ⟨⟨true⟩, by simp⟩
  have h1 : Mem (sg a) (pr c d) := h ▸ mem_pr.2 (Or.inl (msg a))
  have h2 : Mem (up a b) (pr c d) := h ▸ mem_pr.2 (Or.inr (mup a b))
  have h3 : Mem (up c d) (pr a b) := h.symm ▸ mem_pr.2 (Or.inr (mup c d))
  have hac : a = c := by
    rcases mem_pr.1 h1 with h | h
    · exact (h a).1 ((msg a a).2 rfl)
    · exact ((msg a c).1 ((h c).2 (Or.inl rfl))).symm
  subst hac
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    rcases mem_pr.1 h2 with h | h
    · exact Or.inl ((h b).1 ((mup a b b).2 (Or.inr rfl)))
    · exact (h b).1 ((mup a b b).2 (Or.inr rfl))
  have hd : d = a ∨ d = b := by
    rcases mem_pr.1 h3 with h | h
    · exact Or.inl ((h d).1 ((mup a d d).2 (Or.inr rfl)))
    · exact (h d).1 ((mup a d d).2 (Or.inr rfl))
  rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> rfl
  · rfl

noncomputable def emp : ZF.{u} := fam fun e : PEmpty.{u + 1} => e.elim

theorem not_mem_emp (x : ZF.{u}) : ¬ Mem x emp := by rw [emp, mem_fam]; rintro ⟨e, _⟩; exact e.elim

noncomputable def enc : Nat → ZF.{u}
  | 0 => emp
  | n + 1 => fam fun _ : PUnit.{u + 1} => enc n

theorem enc_inj : ∀ {m n : Nat}, enc.{u} m = enc n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => absurd (h ▸ mem_fam.2 ⟨⟨⟩, rfl⟩ : Mem (enc n) (enc 0)) (not_mem_emp _)
  | m + 1, 0, h => absurd (h ▸ mem_fam.2 ⟨⟨⟩, rfl⟩ : Mem (enc m) (enc 0)) (not_mem_emp _)
  | m + 1, n + 1, h => by
    have h' : Mem (enc m) (enc (n + 1)) := h ▸ mem_fam.2 ⟨⟨⟩, rfl⟩
    obtain ⟨_, e⟩ := mem_fam.1 h'
    rw [enc_inj e.symm]

/-! ## Small sets -/

/-- The set of a tree over a smaller universe. -/
noncomputable def up : PSet.{k} → ZF.{max k u}
  | ⟨ι, f⟩ => fam fun i : ULift.{u} ι => up (f i.down)

/-- Built from families over `Type k`. -/
def Small (x : ZF.{max k u}) : Prop := ∃ p : PSet.{k}, up.{u, k} p = x

theorem small_fam {ι : Type k} {f : ι → ZF.{max k u}} (h : ∀ i, Small.{u, k} (f i)) :
    Small.{u, k} (fam fun i : ULift.{u} ι => f i.down) := by
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice h
  exact ⟨⟨ι, p⟩, by simp only [up, hp]⟩

/-- A set indexed by a small type, with small members, is small. -/
theorem small_of {ι : Type k} {S : ZF.{max k u}} (f : ι → ZF.{max k u}) (h : ∀ i, Small.{u, k} (f i))
    (hS : ∀ x, Mem x S ↔ ∃ i, f i = x) : Small.{u, k} S := by
  have : S = fam fun i : ULift.{u} ι => f i.down := ext fun x => by
    rw [hS, mem_fam]; exact ⟨fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩, fun ⟨i, h⟩ => ⟨i.down, h⟩⟩
  exact this ▸ small_fam h

/-- A small set is indexed by a small type. -/
theorem Small.index {S : ZF.{max k u}} (h : Small.{u, k} S) : ∃ (ι : Type k) (f : ι → ZF.{max k u}),
    (∀ i, Small.{u, k} (f i)) ∧ ∀ x, Mem x S ↔ ∃ i, f i = x := by
  obtain ⟨⟨ι, f⟩, rfl⟩ := h
  refine ⟨ι, fun i => up.{u, k} (f i), fun i => ⟨f i, rfl⟩, fun x => ?_⟩
  show Mem x (fam fun i : ULift.{u} ι => up.{u, k} (f i.down)) ↔ _
  rw [mem_fam]; exact ⟨fun ⟨i, h⟩ => ⟨i.down, h⟩, fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩⟩

theorem Small.pr {a b : ZF.{max k u}} (ha : Small.{u, k} a) (hb : Small.{u, k} b) : Small.{u, k} (pr a b) := by
  have h : ∀ i : Bool, Small.{u, k} (fam fun j : ULift.{max k u} Bool => if i && j.down then b else a) := fun i =>
    small_of (ι := ULift.{k} Bool) (fun j => if i && j.down then b else a) (fun j => by split <;> assumption) fun x => by
      rw [mem_fam]; exact ⟨fun ⟨⟨j⟩, h⟩ => ⟨⟨j⟩, h⟩, fun ⟨⟨j⟩, h⟩ => ⟨⟨j⟩, h⟩⟩
  exact small_of (ι := ULift.{k} Bool) (fun i => fam fun j : ULift.{max k u} Bool => if i.down && j.down then b else a)
    (fun i => h i.down) fun x => by
      rw [KernelSets.pr, mem_fam]; exact ⟨fun ⟨⟨j⟩, h⟩ => ⟨⟨j⟩, h⟩, fun ⟨⟨j⟩, h⟩ => ⟨⟨j⟩, h⟩⟩

theorem small_emp : Small.{u, k} emp :=
  small_of (ι := PEmpty.{k + 1}) (fun e => e.elim) (fun e => e.elim) fun x =>
    ⟨fun h => absurd h (not_mem_emp x), fun ⟨e, _⟩ => e.elim⟩

theorem small_enc : ∀ n, Small.{u, k} (enc n)
  | 0 => small_emp
  | n + 1 => small_of (ι := PUnit.{k + 1}) (fun _ => enc n) (fun _ => small_enc n) fun x => by
      rw [enc, mem_fam]; exact ⟨fun ⟨_, h⟩ => ⟨⟨⟩, h⟩, fun ⟨_, h⟩ => ⟨⟨⟩, h⟩⟩

/-- A small set is small one universe up. -/
theorem Small.succ {S : ZF.{max (k + 1) u}} (h : Small.{max (k + 1) u, k} S) : Small.{u, k + 1} S := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | mk ι f ih =>
    refine small_of (ι := ULift.{k + 1} ι) (fun i => up.{max (k + 1) u, k} (f i.down)) (fun i => ih i.down) fun x => ?_
    show Mem x (fam fun i : ULift ι => up.{max (k + 1) u, k} (f i.down)) ↔ _
    rw [mem_fam]; exact ⟨fun ⟨⟨i⟩, h⟩ => ⟨⟨i⟩, h⟩, fun ⟨⟨i⟩, h⟩ => ⟨⟨i⟩, h⟩⟩

/-! ## Values -/

/-- A type, by the set of its elements. -/
noncomputable def ty (S : ZF.{u}) : ZF.{u} := pr (enc 0) S
noncomputable def fn (A G : ZF.{u}) : ZF.{u} := pr (enc 1) (pr A G)
noncomputable def nm (n : Nat) : ZF.{u} := pr (enc 2) (enc n)
noncomputable def pt : ZF.{u} := pr (enc 3) emp

theorem ty_inj {S T : ZF.{u}} (h : ty S = ty T) : S = T := (pr_inj h).2
theorem tag_ne {m n : Nat} {a b : ZF.{u}} (h : m ≠ n) : pr (enc m) a ≠ pr (enc n) b := fun e => h (enc_inj (pr_inj e).1)

def El (x T : ZF.{u}) : Prop := ∃ S, T = ty S ∧ Mem x S

theorem el_ty {x S : ZF.{u}} : El x (ty S) ↔ Mem x S :=
  ⟨fun ⟨_, h, m⟩ => ty_inj h ▸ m, fun h => ⟨S, rfl, h⟩⟩

/-- Types with the same elements, one of them inhabited, are equal. -/
theorem el_ext {S T x : ZF.{u}} (hS : El x S) (hT : El x T) (h : ∀ y, El y S ↔ El y T) : S = T := by
  obtain ⟨S, rfl, _⟩ := hS
  obtain ⟨T, rfl, _⟩ := hT
  exact congrArg ty (ext fun y => by simpa only [el_ty] using h y)

/-- The elements of any value are indexed by a type. -/
theorem el_index (T : ZF.{u}) : ∃ (ι : Type u) (f : ι → ZF.{u}), ∀ x, El x T ↔ ∃ i, f i = x := by
  by_cases h : ∃ S, T = ty S
  · obtain ⟨S, rfl⟩ := h
    obtain ⟨ι, f, rfl⟩ := exists_fam S
    exact ⟨ι, f, fun x => by rw [el_ty, mem_fam]⟩
  · exact ⟨PEmpty, fun e => e.elim, fun x => ⟨fun ⟨S, e, _⟩ => absurd ⟨S, e⟩ h, fun ⟨e, _⟩ => e.elim⟩⟩

noncomputable def tr : ZF.{u} := ty (fam fun _ : PUnit.{u + 1} => pt)
noncomputable def fa : ZF.{u} := ty emp

theorem el_tr (x : ZF.{u}) : El x tr ↔ x = pt := by
  rw [tr, el_ty, mem_fam]; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨⟩, h.symm⟩⟩

theorem el_fa (x : ZF.{u}) : ¬ El x fa := by rw [fa, el_ty]; exact not_mem_emp x

/-! ## Functions -/

open Classical in
/-- The image of the elements of `A`. -/
noncomputable def graph (A : ZF.{u}) (F : ZF.{u} → ZF.{u}) : ZF.{u} :=
  fam fun i : (choose (el_index A)) => let x := choose (choose_spec (el_index A)) i; pr x (F x)

theorem mem_graph {A x y : ZF.{u}} {F : ZF.{u} → ZF.{u}} : Mem (pr x y) (graph A F) ↔ El x A ∧ y = F x := by
  have h := Classical.choose_spec (Classical.choose_spec (el_index A))
  rw [graph, mem_fam]
  constructor
  · rintro ⟨i, e⟩
    obtain ⟨rfl, rfl⟩ := pr_inj e
    exact ⟨(h _).2 ⟨i, rfl⟩, rfl⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨i, e⟩ := (h x).1 hx
    exact ⟨i, by simp only [e]⟩

theorem mem_graph' {A z : ZF.{u}} {F : ZF.{u} → ZF.{u}} : Mem z (graph A F) ↔ ∃ x, El x A ∧ pr x (F x) = z := by
  have h := Classical.choose_spec (Classical.choose_spec (el_index A))
  rw [graph, mem_fam]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (h _).2 ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, e⟩ := (h x).1 hx
    exact ⟨i, by simp only [e]⟩

open Classical in
/-- A function; one whose values are all the proof is the proof. -/
noncomputable def lam (A : ZF.{u}) (F : ZF.{u} → ZF.{u}) : ZF.{u} :=
  if ∀ x, El x A → F x = pt then pt else fn A (graph A F)

open Classical in
noncomputable def app (f a : ZF.{u}) : ZF.{u} :=
  if h : ∃ y A G, f = fn A G ∧ Mem (pr a y) G then choose h else pt

theorem beta (A : ZF.{u}) (F : ZF.{u} → ZF.{u}) (a : ZF.{u}) (ha : El a A) : app (lam A F) a = F a := by
  unfold lam
  split
  · rename_i h
    rw [h a ha, app, dite_eq_right]
    rintro ⟨_, _, _, e, _⟩
    exact tag_ne (by decide) e
  · have h : ∃ y A' G, fn A (graph A F) = fn A' G ∧ Mem (pr a y) G := ⟨F a, _, _, rfl, mem_graph.2 ⟨ha, rfl⟩⟩
    rw [app, dite_eq_left h]
    obtain ⟨A', G, e, m⟩ := Classical.choose_spec h
    obtain ⟨rfl, rfl⟩ := pr_inj (pr_inj e).2
    exact (mem_graph.1 m).2

theorem lam_congr (A : ZF.{u}) (F G : ZF.{u} → ZF.{u}) (h : ∀ x, El x A → F x = G x) : lam A F = lam A G := by
  have e : graph A F = graph A G := ext fun z => by
    rw [mem_graph', mem_graph']
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [← h x hx]; exact e⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [h x hx]; exact e⟩⟩
  have c : (∀ x, El x A → F x = pt) ↔ ∀ x, El x A → G x = pt :=
    ⟨fun k x hx => (h x hx).symm.trans (k x hx), fun k x hx => (h x hx).trans (k x hx)⟩
  unfold lam
  by_cases k : ∀ x, El x A → F x = pt
  · rw [ite_eq_left k, ite_eq_left (c.1 k)]
  · rw [ite_eq_right k, ite_eq_right fun k' => k (c.2 k'), e]

theorem lam_pt {A : ZF.{u}} {F : ZF.{u} → ZF.{u}} (h : lam A F = pt) : ∀ x, El x A → F x = pt := by
  unfold lam at h
  split at h
  · assumption
  · exact absurd h (tag_ne (by decide))

/-- The choice functions of a family of types, as functions on `A`. -/
theorem lam_index (A : ZF.{u}) (B : ZF.{u} → ZF.{u}) {ι : Type k} (f : ι → ZF.{u}) (hf : ∀ x, El x A ↔ ∃ i, f i = x)
    {κ : ι → Type k} (g : ∀ i, κ i → ZF.{u}) (hg : ∀ i y, El y (B (f i)) ↔ ∃ j, g i j = y) :
    ∃ h : (∀ i, κ i) → ZF.{u} → ZF.{u}, (∀ c x, El x A → El (h c x) (B x)) ∧
      ∀ F : ZF.{u} → ZF.{u}, (∀ x, El x A → El (F x) (B x)) → ∃ c, ∀ x, El x A → h c x = F x := by
  classical
  have mem : ∀ i, El (f i) A := fun i => (hf _).2 ⟨i, rfl⟩
  refine ⟨fun c x => if hx : ∃ i, f i = x then g (Classical.choose hx) (c (Classical.choose hx)) else pt, ?_, ?_⟩
  · intro c x hx
    have e := (hf x).1 hx
    simp only [e, dite_true]
    have := (hg (Classical.choose e) _).2 ⟨c (Classical.choose e), rfl⟩
    rwa [Classical.choose_spec e] at this
  · intro F hF
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun i => (hg i _).1 (hF _ (mem i))
    refine ⟨c, fun x hx => ?_⟩
    have e := (hf x).1 hx
    simp only [e, dite_true]
    rw [hc, Classical.choose_spec e]

theorem piSet (A : ZF.{u}) (B : ZF.{u} → ZF.{u}) :
    ∃ S : ZF.{u}, ∀ f, Mem f S ↔ ∃ F, (∀ x, El x A → El (F x) (B x)) ∧ f = lam A F := by
  obtain ⟨ι, f, hf⟩ := el_index A
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice fun i => el_index (B (f i))
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hκ
  obtain ⟨h, h1, h2⟩ := lam_index A B f hf g hg
  refine ⟨fam fun c => lam A (h c), fun z => ?_⟩
  rw [mem_fam]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨h c, h1 c, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨c, hc⟩ := h2 F hF
    exact ⟨c, lam_congr _ _ _ hc⟩

open Classical in
/-- The product; one whose fibres are all the true proposition is the true proposition. -/
noncomputable def pi (A : ZF.{u}) (B : ZF.{u} → ZF.{u}) : ZF.{u} :=
  if ∀ x, El x A → B x = tr then tr else ty (choose (piSet A B))

theorem el_pi {A f : ZF.{u}} {B : ZF.{u} → ZF.{u}} :
    El f (pi A B) ↔ ∃ F, (∀ x, El x A → El (F x) (B x)) ∧ f = lam A F := by
  unfold pi
  split
  · rename_i h
    rw [el_tr]
    constructor
    · rintro rfl
      refine ⟨fun _ => pt, fun x hx => by rw [h x hx, el_tr], ?_⟩
      rw [lam, ite_eq_left (fun _ _ => rfl)]
    · rintro ⟨F, hF, rfl⟩
      rw [lam, ite_eq_left]
      intro x hx
      have := hF x hx
      rwa [h x hx, el_tr] at this
  · rw [el_ty]; exact Classical.choose_spec (piSet A B) f

theorem app_mem (f A : ZF.{u}) (B : ZF.{u} → ZF.{u}) (a : ZF.{u}) (hf : El f (pi A B)) (ha : El a A) :
    El (app f a) (B a) := by
  obtain ⟨F, hF, rfl⟩ := el_pi.1 hf
  rw [beta _ _ _ ha]; exact hF a ha

theorem eta (f A : ZF.{u}) (B : ZF.{u} → ZF.{u}) (hf : El f (pi A B)) : lam A (app f) = f := by
  obtain ⟨F, _, rfl⟩ := el_pi.1 hf
  exact lam_congr _ _ _ fun x hx => beta _ _ _ hx

open Classical in
/-- An element of a product can be changed at one point. -/
theorem el_pi_upd {A f x y : ZF.{u}} {B : ZF.{u} → ZF.{u}} (hf : El f (pi A B)) (hx : El x A) (hy : El y (B x)) :
    ∃ g, El g (pi A B) ∧ app g x = y := by
  refine ⟨lam A fun z => if z = x then y else app f z, el_pi.2 ⟨_, fun z hz => ?_, rfl⟩, ?_⟩
  · by_cases e : z = x
    · subst e; simpa using hy
    · simpa [e] using app_mem _ _ _ _ hf hz
  · rw [beta _ _ _ hx]; simp

theorem app_pt (a : ZF.{u}) : app pt a = pt := by
  rw [app, dite_eq_right]
  rintro ⟨_, _, _, e, _⟩
  exact tag_ne (by decide) e

/-- A type with the proof as its only element is the true proposition. -/
theorem eq_tr {T : ZF.{u}} (h : El pt T) (h' : ∀ y, El y T → y = pt) : T = tr :=
  el_ext h ((el_tr _).2 rfl) fun y => ⟨fun hy => (el_tr _).2 (h' y hy), fun hy => (el_tr y).1 hy ▸ h⟩

theorem pi_tr (A : ZF.{u}) (B : ZF.{u} → ZF.{u}) : pi A B = tr ↔ ∀ x, El x A → B x = tr := by
  constructor
  · intro h x hx
    have hp : El pt (pi A B) := h ▸ (el_tr _).2 rfl
    have hb := app_mem _ _ _ _ hp hx
    rw [app_pt] at hb
    refine eq_tr hb fun y hy => ?_
    obtain ⟨g, hg, e⟩ := el_pi_upd hp hx hy
    rw [h, el_tr] at hg
    rw [← e, hg, app_pt]
  · intro h; rw [pi, ite_eq_left h]

/-- A product with an element that is not the true proposition has an element that is not the proof. -/
theorem pi_ne {A f : ZF.{u}} {B : ZF.{u} → ZF.{u}} (hf : El f (pi A B)) (h : pi A B ≠ tr) :
    ∃ g, El g (pi A B) ∧ g ≠ pt := by
  apply Classical.byContradiction
  intro k
  have all : ∀ g, El g (pi A B) → g = pt := fun g hg => Classical.byContradiction fun e => k ⟨g, hg, e⟩
  exact h (eq_tr (all f hf ▸ hf) all)

theorem fn_of {A f : ZF.{u}} {B : ZF.{u} → ZF.{u}} (hf : El f (pi A B)) (h : f ≠ pt) : ∃ G, f = fn A G := by
  obtain ⟨F, _, rfl⟩ := el_pi.1 hf
  unfold lam at h ⊢
  split
  · rename_i k; rw [ite_eq_left k] at h; exact absurd rfl h
  · exact ⟨_, rfl⟩

theorem pi_inj (f A : ZF.{u}) (B : ZF.{u} → ZF.{u}) (A' : ZF.{u}) (B' : ZF.{u} → ZF.{u}) (hf : El f (pi A B))
    (h : pi A B ≠ tr) (e : pi A B = pi A' B') : A = A' ∧ ∀ x, El x A → B x = B' x := by
  have hA : A = A' := by
    obtain ⟨g, hg, hn⟩ := pi_ne hf h
    obtain ⟨G, e1⟩ := fn_of hg hn
    obtain ⟨G', e2⟩ := fn_of (e ▸ hg) hn
    exact (pr_inj (pr_inj (e1.symm.trans e2)).2).1
  subst hA
  refine ⟨rfl, fun x hx => el_ext (app_mem _ _ _ _ hf hx) (app_mem _ _ _ _ (e ▸ hf) hx) fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := el_pi_upd hf hx hy
    exact app_mem _ _ _ _ (e ▸ hg) hx
  · obtain ⟨g, hg, rfl⟩ := el_pi_upd (e ▸ hf) hx hy
    exact app_mem _ _ _ _ (e ▸ hg) hx

theorem pi_congr (A : ZF.{u}) (F G : ZF.{u} → ZF.{u}) (h : ∀ x, El x A → F x = G x) : pi A F = pi A G := by
  by_cases k : ∀ x, El x A → F x = tr
  · rw [(pi_tr A F).2 k, (pi_tr A G).2 fun x hx => (h x hx).symm.trans (k x hx)]
  · have k' : ¬ ∀ x, El x A → G x = tr := fun j => k fun x hx => (h x hx).trans (j x hx)
    have hF : pi A F = ty (Classical.choose (piSet A F)) := by rw [pi, ite_eq_right k]
    have hG : pi A G = ty (Classical.choose (piSet A G)) := by rw [pi, ite_eq_right k']
    rw [hF, hG]
    refine congrArg ty (ext fun f => ?_)
    rw [← el_ty, ← el_ty, ← hF, ← hG, el_pi, el_pi]
    exact ⟨fun ⟨H, a, b⟩ => ⟨H, fun x hx => h x hx ▸ a x hx, b⟩, fun ⟨H, a, b⟩ => ⟨H, fun x hx => (h x hx).symm ▸ a x hx, b⟩⟩

/-! ## Universes -/

theorem small_pt : Small.{u, k} pt := (small_enc 3).pr small_emp

theorem small_tr : Small.{u, k} (fam fun _ : PUnit => pt) :=
  small_of (ι := PUnit.{k + 1}) (fun _ => pt) (fun _ => small_pt) fun x => by
    rw [mem_fam]; exact ⟨fun ⟨_, h⟩ => ⟨⟨⟩, h⟩, fun ⟨_, h⟩ => ⟨⟨⟩, h⟩⟩

/-- A product of small types is small. -/
theorem small_pi {S : ZF.{max k u}} {B : ZF.{max k u} → ZF.{max k u}} (hS : Small.{u, k} S)
    (hB : ∀ x, Mem x S → ∃ P, B x = ty P ∧ Small.{u, k} P) : ∃ P, pi (ty S) B = ty P ∧ Small.{u, k} P := by
  by_cases ht : ∀ x, El x (ty S) → B x = tr
  · exact ⟨_, (pi_tr _ _).2 ht, small_tr⟩
  refine ⟨Classical.choose (piSet (ty S) B), by rw [pi, ite_eq_right ht], ?_⟩
  have mem := Classical.choose_spec (piSet (ty S) B)
  obtain ⟨ι, f, sf, hf⟩ := hS.index
  have hB' : ∀ i, ∃ (κ : Type k) (g : κ → ZF.{max k u}), (∀ j, Small.{u, k} (g j)) ∧
      ∀ y, El y (B (f i)) ↔ ∃ j, g j = y := fun i => by
    obtain ⟨P, e, sP⟩ := hB _ ((hf _).2 ⟨i, rfl⟩)
    obtain ⟨κ, g, sg, hg⟩ := sP.index
    exact ⟨κ, g, sg, fun y => by rw [e, el_ty, hg]⟩
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice hB'
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hκ
  obtain ⟨h, h1, h2⟩ := lam_index (ty S) B f (fun x => by rw [el_ty, hf]) g fun i => (hg i).2
  refine small_of (ι := ∀ i, κ i) (fun c => lam (ty S) (h c)) (fun c => ?_) fun z => ?_
  · unfold lam
    split
    · exact small_pt
    · refine (small_enc 1).pr (((small_enc 0).pr hS).pr (small_of (fun i => pr (f i) (h c (f i))) (fun i => ?_) fun z => ?_))
      · refine (sf i).pr ?_
        obtain ⟨j, e⟩ := ((hg i).2 _).1 (h1 c (f i) (el_ty.2 ((hf _).2 ⟨i, rfl⟩)))
        exact e ▸ (hg i).1 j
      · rw [mem_graph']
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨i, rfl⟩ := (hf x).1 (el_ty.1 hx)
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨_, el_ty.2 ((hf _).2 ⟨i, rfl⟩), rfl⟩
  · rw [mem]
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨c, hc⟩ := h2 F hF
      exact ⟨c, lam_congr _ _ _ hc⟩
    · rintro ⟨c, rfl⟩; exact ⟨h c, h1 c, rfl⟩

/-- The types over small sets. -/
noncomputable def univ : ZF.{max (k + 1) u} := fam fun p : ULift.{max (k + 1) u} PSet.{k} => ty (up.{max (k + 1) u, k} p.down)

theorem mem_univ {T : ZF.{max (k + 1) u}} : Mem T univ.{u, k} ↔ ∃ S, T = ty S ∧ Small.{max (k + 1) u, k} S := by
  rw [univ, mem_fam]
  exact ⟨fun ⟨p, h⟩ => ⟨_, h.symm, _, rfl⟩, fun ⟨_, h, p, e⟩ => ⟨⟨p⟩, by rw [h, ← e]⟩⟩

theorem small_univ : Small.{u, k + 1} univ.{u, k} :=
  small_of (ι := PSet.{k}) (fun p => ty (up.{max (k + 1) u, k} p)) (fun p => (small_enc 0).pr (Small.succ ⟨p, rfl⟩)) fun x => by
    rw [univ, mem_fam]; exact ⟨fun ⟨⟨p⟩, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨⟨p⟩, h⟩⟩

/-- What the types of each universe are built from. From the third universe on it is the same. -/
def Sm : Nat → ZF.{3} → Prop
  | 0, S => S = emp ∨ ty S = tr
  | 1, S => Small.{3, 0} S
  | 2, S => Small.{3, 1} S
  | _ + 3, S => Small.{3, 2} S

noncomputable def Uset : Nat → ZF.{3}
  | 0 => fam fun b : ULift Bool => if b.down then tr else fa
  | 1 => univ.{3, 0}
  | 2 => univ.{3, 1}
  | _ + 3 => univ.{3, 2}

theorem mem_Uset {T : ZF.{3}} : ∀ {n : Nat}, Mem T (Uset n) ↔ ∃ S, T = ty S ∧ Sm n S
  | 0 => by
    rw [Uset, mem_fam]
    constructor
    · rintro ⟨⟨b⟩, rfl⟩
      cases b
      · exact ⟨emp, rfl, Or.inl rfl⟩
      · exact ⟨_, rfl, Or.inr rfl⟩
    · rintro ⟨S, rfl, rfl | h⟩
      · exact ⟨⟨false⟩, rfl⟩
      · exact ⟨⟨true⟩, h.symm⟩
  | 1 | 2 | _ + 3 => mem_univ

theorem Sm.succ {S : ZF.{3}} : ∀ {n : Nat}, Sm n S → Sm (n + 1) S
  | 0, h => by
    rcases h with rfl | h
    · exact small_emp
    · rw [ty_inj h]; exact small_tr
  | 1, h | 2, h => Small.succ h
  | _ + 3, h => h

theorem Sm.mono {S : ZF.{3}} {m n : Nat} (h : m ≤ n) (s : Sm m S) : Sm n S := by
  induction h with
  | refl => exact s
  | step _ ih => exact ih.succ

theorem Sm.pi {S : ZF.{3}} {B : ZF.{3} → ZF.{3}} : ∀ {n : Nat}, Sm (n + 1) S → (∀ x, Mem x S → ∃ P, B x = ty P ∧ Sm (n + 1) P) →
    ∃ P, pi (ty S) B = ty P ∧ Sm (n + 1) P
  | 0, h, h' | 1, h, h' | _ + 2, h, h' => small_pi h h'

noncomputable def U (n : Nat) : ZF.{3} := ty (Uset n)

theorem el_U {T : ZF.{3}} {n : Nat} : El T (U n) ↔ ∃ S, T = ty S ∧ Sm n S := by rw [U, el_ty, mem_Uset]

theorem U_mem : ∀ n, n < 3 → El (U n) (U (n + 1))
  | 0, _ => el_U.2 ⟨_, rfl, small_of (ι := Bool) (fun b => if b then tr else fa)
      (fun b => match b with | false => (small_enc 0).pr small_emp | true => (small_enc 0).pr small_tr) fun x => by
        rw [Uset, mem_fam]; exact ⟨fun ⟨⟨b⟩, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨⟨b⟩, h⟩⟩⟩
  | 1, _ | 2, _ => el_U.2 ⟨_, rfl, small_univ⟩
  | n + 3, h => absurd h (by omega)

theorem pi_U (A : ZF.{3}) (B : ZF.{3} → ZF.{3}) (s t : Nat) (hA : El A (U s)) (hB : ∀ x, El x A → El (B x) (U t)) :
    El (pi A B) (U (if t = 0 then 0 else max s t)) := by
  obtain ⟨S, rfl, sS⟩ := el_U.1 hA
  split
  · rename_i ht
    subst ht
    by_cases k : ∀ x, El x (ty S) → B x = tr
    · rw [(pi_tr _ _).2 k]; exact el_U.2 ⟨_, rfl, Or.inr rfl⟩
    · refine el_U.2 ⟨Classical.choose (piSet (ty S) B), by rw [pi, ite_eq_right k], Or.inl (ext fun f => ?_)⟩
      refine ⟨fun hf => absurd ?_ k, fun h => absurd h (not_mem_emp f)⟩
      obtain ⟨F, hF, _⟩ := (Classical.choose_spec (piSet (ty S) B) f).1 hf
      intro x hx
      obtain ⟨P, e, rfl | h⟩ := el_U.1 (hB x hx)
      · exact absurd (e ▸ hF x hx) (el_fa _)
      · exact e.trans h
  · rename_i ht
    obtain ⟨n, hn⟩ : ∃ n, max s t = n + 1 := ⟨max s t - 1, by omega⟩
    rw [hn]
    refine el_U.2 (Sm.pi (sS.mono (by omega)) fun x hx => ?_)
    obtain ⟨P, e, sP⟩ := el_U.1 (hB x (el_ty.2 hx))
    exact ⟨P, e, sP.mono (by omega)⟩

/-- An element of a universe is a type, and an element of a product is not. -/
theorem pi_ne_U (f A : ZF.{3}) (B : ZF.{3} → ZF.{3}) (n : Nat) (hf : El f (pi A B)) : pi A B ≠ U n := by
  intro e
  obtain ⟨S, h, _⟩ := el_U.1 (e ▸ hf)
  by_cases k : f = pt
  · exact tag_ne (by decide) (k.symm.trans h)
  · obtain ⟨G, h'⟩ := fn_of hf k
    exact tag_ne (by decide) (h'.symm.trans h)

noncomputable def nat : ZF.{3} := ty (fam fun n : ULift Nat => nm n.down)

theorem el_nat (x : ZF.{3}) : El x nat ↔ ∃ n, x = nm n := by
  rw [nat, el_ty, mem_fam]; exact ⟨fun ⟨n, h⟩ => ⟨n.down, h.symm⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h.symm⟩⟩

/-- **A set model with three universes.** -/
noncomputable def threeUniverses : KernelModel.SetModel.{4} 3 where
  V := ZF.{3}
  El := El
  pt := pt
  tr := tr
  fa := fa
  nat := nat
  U := U
  num := nm
  lam := lam
  app := app
  pi := pi
  el_tr := el_tr
  el_fa := el_fa
  tr_U := el_U.2 ⟨_, rfl, Or.inr rfl⟩
  fa_U := el_U.2 ⟨_, rfl, Or.inl rfl⟩
  prop_tr := fun A x hA hx => by
    obtain ⟨S, rfl, rfl | h⟩ := el_U.1 hA
    · exact absurd hx (el_fa x)
    · exact h
  prop_fa := fun A hA hn => by
    obtain ⟨S, rfl, rfl | h⟩ := el_U.1 hA
    · rfl
    · exact absurd (h ▸ (el_tr pt).2 rfl) (hn pt)
  U_ne_tr := fun n e => by
    have h : El pt (U n) := e ▸ (el_tr _).2 rfl
    obtain ⟨_, h, _⟩ := el_U.1 h
    exact tag_ne (by decide) h
  pi_ne_U := pi_ne_U
  U_mem := U_mem
  pi_U := pi_U
  beta := beta
  lam_mem := fun _ F _ h => el_pi.2 ⟨F, h, rfl⟩
  app_mem := app_mem
  eta := eta
  lam_congr := lam_congr
  pi_congr := pi_congr
  pi_tr := pi_tr
  pi_inj := pi_inj
  nat_U := el_U.2 ⟨_, rfl, small_of (ι := Nat) nm (fun n => (small_enc 2).pr (small_enc n)) fun x => by
    rw [mem_fam]; exact ⟨fun ⟨⟨n⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h⟩⟩⟩
  nat_ne_tr := fun e => by
    have h : El (nm 0) tr := e ▸ (el_nat _).2 ⟨0, rfl⟩
    exact tag_ne (by decide) ((el_tr _).1 h)
  pi_ne_nat := fun f A B hf e => by
    obtain ⟨n, h⟩ := (el_nat f).1 (e ▸ hf)
    by_cases k : f = pt
    · exact tag_ne (by decide) (h.symm.trans k)
    · obtain ⟨G, h'⟩ := fn_of hf k
      exact tag_ne (by decide) (h.symm.trans h')
  el_nat := el_nat
  num_inj := fun _ _ h => enc_inj (pr_inj h).2

end PanZk.ZkLean.KernelSets
