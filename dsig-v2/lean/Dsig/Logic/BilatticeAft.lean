import Dsig.Logic.WfsAlternating
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Approximation on the twisted square

The square has all pairs. Its consistent full subcategory has the arrows
of the underlying order as objects, with precision directed towards
smaller intervals (the opposite of the outward-square convention).
In a thin category arrows are propositions. Identity and composition
are reflexivity and transitivity, and all diagram laws follow by proof
irrelevance. The diagonal is a functor for truth, discrete for precision.

The finite construction uses executable Boolean sets. Both coordinates
of a square are sets of atoms, so the upper coordinate is *possible*.
-/

namespace Dsig.Logic.BilatticeAft
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsAlternating
set_option autoImplicit false

abbrev Tw (α : Type) := α × α

def Precision {α : Type} (R : α → α → Prop) (p q : Tw α) := R p.1 q.1 ∧ R q.2 p.2
def Truth {α : Type} (R : α → α → Prop) (p q : Tw α) := R p.1 q.1 ∧ R p.2 q.2
def Consistent {α : Type} (R : α → α → Prop) (p : Tw α) := R p.1 p.2
def Δ {α : Type} (x : α) : Tw α := (x,x)
def twist {α : Type} (c : α → α) (p : Tw α) : Tw α := (c p.2,c p.1)

section Square
variable {α : Type} {R : α → α → Prop}

structure Thin (R : α → α → Prop) : Prop where
  id : ∀ x, R x x
  comp : ∀ {x y z}, R x y → R y z → R x z
  antisymm : ∀ {x y}, R x y → R y x → x = y

/-- Arbitrary joins, including the empty join. -/
structure Complete (R : α → α → Prop) : Prop extends Thin R where
  joins : ∀ S : α → Prop, ∃ s, ∀ x, R s x ↔ ∀ y, S y → R y x

theorem Complete.meets (h : Complete R) (S : α → Prop) :
    ∃ s, ∀ x, R x s ↔ ∀ y, S y → R x y := by
  obtain ⟨s,hs⟩ := h.joins (fun z => ∀ y, S y → R z y)
  refine ⟨s,fun x => ⟨fun hx y hy => h.comp hx ((hs y).mpr fun z hz => hz y hy),
    fun hx => (hs s).mp (h.id s) x hx⟩⟩

theorem twisted_complete (h : Complete R) : Complete (Precision R) := by
  refine ⟨⟨fun p => ⟨h.id _,h.id _⟩, fun u v => ⟨h.comp u.1 v.1,h.comp v.2 u.2⟩,
    fun u v => Prod.ext (h.antisymm u.1 v.1) (h.antisymm v.2 u.2)⟩,?_⟩
  intro S
  obtain ⟨l,hl⟩ := h.joins (fun x => ∃ y, S (x,y))
  obtain ⟨u,hu⟩ := h.meets (fun y => ∃ x, S (x,y))
  refine ⟨(l,u),fun p => ?_⟩
  change (R l p.1 ∧ R p.2 u) ↔ _
  rw [hl,hu]
  exact ⟨fun a q b => ⟨a.1 _ ⟨_,b⟩,a.2 _ ⟨_,b⟩⟩,
    fun a => ⟨fun x ⟨y,b⟩ => (a (x,y) b).1,fun y ⟨x,b⟩ => (a (x,y) b).2⟩⟩

theorem truth_complete (h : Complete R) : Complete (Truth R) := by
  refine ⟨⟨fun p => ⟨h.id _,h.id _⟩, fun u v => ⟨h.comp u.1 v.1,h.comp u.2 v.2⟩,
    fun u v => Prod.ext (h.antisymm u.1 v.1) (h.antisymm u.2 v.2)⟩,?_⟩
  intro S
  obtain ⟨l,hl⟩ := h.joins (fun x => ∃ y, S (x,y))
  obtain ⟨u,hu⟩ := h.joins (fun y => ∃ x, S (x,y))
  refine ⟨(l,u),fun p => ?_⟩
  change (R l p.1 ∧ R u p.2) ↔ _
  rw [hl,hu]
  exact ⟨fun a q b => ⟨a.1 _ ⟨_,b⟩,a.2 _ ⟨_,b⟩⟩,
    fun a => ⟨fun x ⟨y,b⟩ => (a (x,y) b).1,fun y ⟨x,b⟩ => (a (x,y) b).2⟩⟩

abbrev Interval (R : α → α → Prop) := {p : Tw α // Consistent R p}

theorem interval_category (h : Complete R) :
    Thin (fun x y : Interval R => Precision R x.val y.val) := by
  have t := twisted_complete h
  exact ⟨fun _ => t.id _,fun a b => t.comp a b,fun a b => Subtype.ext (t.antisymm a b)⟩

theorem diagonal (h : Thin R) (x y : α) :
    Consistent R (Δ x) ∧ (Truth R (Δ x) (Δ y) ↔ R x y) ∧
    (Precision R (Δ x) (Δ y) ↔ x = y) :=
  ⟨h.id _,⟨fun a => a.1,fun a => ⟨a,a⟩⟩,⟨fun a => h.antisymm a.1 a.2,by
    rintro rfl
    exact ⟨h.id _,h.id _⟩⟩⟩

/-- A De Morgan duality is additional structure on the base lattice. -/
theorem twist_laws (c : α → α) (inv : ∀ x, c (c x) = x)
    (anti : ∀ {x y}, R x y → R (c y) (c x)) (p q : Tw α) :
    twist c (twist c p) = p ∧
    (Precision R p q → Precision R (twist c p) (twist c q)) ∧
    (Truth R p q → Truth R (twist c q) (twist c p)) ∧
    (Consistent R p → Consistent R (twist c p)) :=
  ⟨Prod.ext (inv _) (inv _),fun a => ⟨anti a.2,anti a.1⟩,
   fun a => ⟨anti a.2,anti a.1⟩,fun a => anti a⟩

#assert_std_axioms Complete.meets twisted_complete truth_complete interval_category diagonal twist_laws
end Square

abbrev Pair := Tw AtomSet
abbrev Step := AtomSet → AtomSet → AtomSet
abbrev Prec := Precision SubSet
abbrev Bounded (n : Nat) (x : AtomSet) := ∀ a, x a = true → a < n
abbrev Sets (n : Nat) := {x : AtomSet // Bounded n x}
def incl {n : Nat} (x y : Sets n) := SubSet x.val y.val

theorem sub_refl (x : AtomSet) : SubSet x x := fun _ h => h
theorem trans {x y z : AtomSet} (a : SubSet x y) (b : SubSet y z) : SubSet x z :=
  fun i hi => b i (a i hi)
theorem extSub {x y : AtomSet} (a : SubSet x y) (b : SubSet y x) : x = y :=
  funext fun i => Bool.eq_iff_iff.mpr ⟨a i,b i⟩
theorem precTrans {x y z : Pair} (a : Prec x y) (b : Prec y z) : Prec x z :=
  ⟨trans a.1 b.1,trans b.2 a.2⟩
theorem precExt {x y : Pair} (a : Prec x y) (b : Prec y x) : x = y :=
  Prod.ext (extSub a.1 b.1) (extSub b.2 a.2)

theorem sets_complete (n : Nat) : Complete (@incl n) := by
  classical
  refine ⟨⟨fun _ => sub_refl _,fun a b => trans a b,fun a b => Subtype.ext (extSub a b)⟩,?_⟩
  intro S
  let u : AtomSet := fun a => decide (∃ x, S x ∧ x.val a = true)
  have b : Bounded n u := by
    intro i hi
    obtain ⟨x,_,h⟩ := of_decide_eq_true hi
    exact x.property i h
  refine ⟨⟨u,b⟩,fun x => ⟨fun h y hy i hi => h i (decide_eq_true ⟨y,hy,hi⟩),?_⟩⟩
  intro h i hi
  obtain ⟨y,hy,hi'⟩ := of_decide_eq_true hi
  exact h y hy i hi'

variable {n : Nat} {f : Step}

theorem complement_mem {s : AtomSet} {a : Nat} :
    complement n s a = true ↔ a < n ∧ s a = false := by simp [complement]

def dual (s : Sets n) : Sets n := ⟨complement n s.val,fun _ h => (complement_mem.mp h).1⟩

theorem dual_inv (s : Sets n) : dual (dual s) = s := by
  apply Subtype.ext
  funext a
  by_cases ha : a < n
  · simp [dual,complement,ha]
  · simp [dual,complement,ha,Bool.eq_false_iff.mpr (fun h => ha (s.property a h))]

theorem dual_anti {s t : Sets n} (h : incl s t) : incl (dual t) (dual s) := by
  intro a ha
  obtain ⟨b,e⟩ := complement_mem.mp ha
  exact complement_mem.mpr ⟨b,Bool.eq_false_iff.mpr fun hs => Bool.noConfusion (e.symm.trans (h a hs))⟩

def τ (p : Tw (Sets n)) := twist dual p

theorem finite_bilattice (n : Nat) :
    Complete (Precision (@incl n)) ∧ Complete (Truth (@incl n)) ∧
    ∀ p q : Tw (Sets n), τ (τ p) = p ∧
      (Precision incl p q → Precision incl (τ p) (τ q)) ∧
      (Truth incl p q → Truth incl (τ q) (τ p)) ∧
      (Consistent incl p → Consistent incl (τ p)) :=
  ⟨twisted_complete (sets_complete n),truth_complete (sets_complete n),
    twist_laws dual dual_inv dual_anti⟩

#assert_std_axioms sets_complete dual_inv dual_anti finite_bilattice

/-- A finite consequence operator with mixed variance. -/
structure Mixed (n : Nat) (f : Step) : Prop where
  bound : ∀ x y, Bounded n (f x y)
  mono : ∀ {x x' y y'}, SubSet x x' → SubSet y' y → SubSet (f x y) (f x' y')

def Φ (f : Step) (p : Pair) : Pair := (f p.1 p.2,f p.2 p.1)

theorem Mixed.approx (h : Mixed n f) {p q : Pair} (a : Prec p q) : Prec (Φ f p) (Φ f q) :=
  ⟨h.mono a.1 a.2,h.mono a.2 a.1⟩

theorem Mixed.consistent (h : Mixed n f) {p : Pair} (a : Consistent SubSet p) :
    Consistent SubSet (Φ f p) := h.mono a a

def empty : AtomSet := fun _ => false
def atoms (n : Nat) : AtomSet := fun a => decide (a < n)
def bottom (n : Nat) : Pair := (empty,atoms n)
def Inside (n : Nat) (p : Pair) := Bounded n p.1 ∧ Bounded n p.2

/-- Materialize a finite set once per iteration. -/
def tabulate (n : Nat) (x : AtomSet) : AtomSet :=
  let a := Array.ofFn fun i : Fin n => x i
  fun i => a.getD i false

theorem tabulate_eq {x : AtomSet} (b : Bounded n x) : tabulate n x = x := by
  funext i
  by_cases hi : i < n
  · simp [tabulate,Array.getD_eq_getD_getElem?,hi]
  · simp [tabulate,Array.getD_eq_getD_getElem?,hi,Bool.eq_false_iff.mpr (fun h => hi (b i h))]

def iter (n : Nat) (g : Op) : Nat → AtomSet
  | 0 => empty
  | j+1 => tabulate n (g (iter n g j))

def lfp (n : Nat) (g : Op) := iter n g n

theorem iter_succ {g : Op} (b : ∀ s, Bounded n (g s)) (j : Nat) :
    iter n g (j+1) = g (iter n g j) := tabulate_eq (b _)

theorem lfp_spec {g : Op} (b : ∀ s, Bounded n (g s))
    (m : ∀ {x y}, SubSet x y → SubSet (g x) (g y)) :
    Bounded n (lfp n g) ∧ LeastFix g (lfp n g) := by
  have step (j : Nat) : SubSet (iter n g j) (iter n g (j+1)) := by
    induction j with
    | zero => exact fun _ h => Bool.noConfusion h
    | succ j ih => rw [iter_succ b j,iter_succ b (j+1)]; exact m ih
  have bd (j : Nat) : Bounded n (iter n g j) := by
    cases j with
    | zero => exact fun _ h => Bool.noConfusion h
    | succ j => rw [iter_succ b]; exact b _
  have fixed := rising_stabilizes n (iter n g) step bd (by
    intro j hj
    exact congrFun (congrArg (fun x => tabulate n (g x)) (funext hj)))
  rw [iter_succ b] at fixed
  refine ⟨bd n,fixed,?_⟩
  intro u hu
  suffices ∀ j, SubSet (iter n g j) u from this n
  intro j
  induction j with
  | zero => exact fun _ h => Bool.noConfusion h
  | succ j ih => rw [iter_succ b]; exact trans (m ih) hu

def Γ (n : Nat) (f : Step) (y : AtomSet) := lfp n (fun x => f x y)
def D (n : Nat) (f : Step) (p : Pair) : Pair := (Γ n f p.2,Γ n f p.1)
def W (n : Nat) (f : Step) (p : Pair) : Pair := (f p.1 p.2,Γ n f p.1)
def model (n : Nat) (f : Step) : Pair :=
  let t := lfp n (Γ n f ∘ Γ n f)
  (t,Γ n f t)

namespace Mixed
variable (h : Mixed n f)
include h

theorem reduct (y : AtomSet) : Bounded n (Γ n f y) ∧
    LeastFix (fun x => f x y) (Γ n f y) :=
  lfp_spec (fun x => h.bound x y) (fun a => h.mono a (sub_refl _))

theorem fix (y : AtomSet) : f (Γ n f y) y = Γ n f y := (funext (h.reduct y).2.1).symm

theorem anti {x y : AtomSet} (a : SubSet x y) : SubSet (Γ n f y) (Γ n f x) := by
  apply (h.reduct y).2.2
  exact trans (h.mono (sub_refl _) a) (fun i hi => congrFun (h.fix x).symm i |>.trans hi)

theorem square {x y : AtomSet} (a : SubSet x y) :
    SubSet (Γ n f (Γ n f x)) (Γ n f (Γ n f y)) := h.anti (h.anti a)

theorem stable_mono {p q : Pair} (a : Prec p q) : Prec (D n f p) (D n f q) :=
  ⟨h.anti a.2,h.anti a.1⟩
theorem stage_mono {p q : Pair} (a : Prec p q) : Prec (W n f p) (W n f q) :=
  ⟨h.mono a.1 a.2,h.anti a.1⟩

theorem alternating : Bounded n (model n f).1 ∧
    LeastFix (Γ n f ∘ Γ n f) (model n f).1 :=
  lfp_spec (fun _ => (h.reduct _).1) h.square

theorem stable_eq : D n f (model n f) = model n f :=
  Prod.ext (funext h.alternating.2.1).symm rfl

theorem stage_eq : W n f (model n f) = model n f := by
  refine Prod.ext ?_ rfl
  have e : Γ n f (model n f).2 = (model n f).1 := congrArg Prod.fst h.stable_eq
  exact (congrArg (fun x => f x (model n f).2) e.symm).trans ((h.fix _).trans e)

theorem valid : Inside n (model n f) ∧ Consistent SubSet (model n f) := by
  refine ⟨⟨h.alternating.1,(h.reduct _).1⟩,h.alternating.2.2 _ ?_⟩
  exact h.anti (fun i hi => (h.alternating.2.1 i).symm.trans hi)

end Mixed

#assert_std_axioms Mixed.approx Mixed.consistent lfp_spec Mixed.reduct Mixed.anti Mixed.square
  Mixed.stable_mono Mixed.stage_mono Mixed.alternating Mixed.stable_eq Mixed.stage_eq Mixed.valid

/-- Least among all prefixed squares, including inconsistent ones. -/
def LeastPair (n : Nat) (g : Pair → Pair) (p : Pair) :=
  Inside n p ∧ g p = p ∧ ∀ q, Inside n q → Prec (g q) q → Prec p q

theorem leastPair_unique {g : Pair → Pair} {p q : Pair}
    (a : LeastPair n g p) (b : LeastPair n g q) : p = q :=
  precExt (a.2.2 q b.1 (by rw [b.2.1]; exact ⟨sub_refl _,sub_refl _⟩))
    (b.2.2 p a.1 (by rw [a.2.1]; exact ⟨sub_refl _,sub_refl _⟩))

theorem Mixed.least_stable (h : Mixed n f) : LeastPair n (D n f) (model n f) := by
  refine ⟨h.valid.1,h.stable_eq,fun q _ a => ?_⟩
  have l := h.alternating.2.2 q.1 (trans (h.anti a.2) a.1)
  exact ⟨l,trans a.2 (h.anti l)⟩

theorem Mixed.least_stage (h : Mixed n f) : LeastPair n (W n f) (model n f) := by
  refine ⟨h.valid.1,h.stage_eq,fun q b a => h.least_stable.2.2 q b ?_⟩
  exact ⟨(h.reduct q.2).2.2 q.1 a.1,a.2⟩

def stage (n : Nat) (f : Step) : Nat → Pair
  | 0 => bottom n
  | j+1 =>
    let p := W n f (stage n f j)
    (tabulate n p.1,p.2)

def decided (n : Nat) (p : Pair) : AtomSet := fun a => p.1 a || complement n p.2 a

theorem bottom_le {p : Pair} (b : Inside n p) : Prec (bottom n) p :=
  ⟨fun _ h => Bool.noConfusion h,fun i hi => decide_eq_true (b.2 i hi)⟩

private theorem decided_mono {p q : Pair} (a : Prec p q) :
    SubSet (decided n p) (decided n q) := by
  intro i hi
  simp only [decided,Bool.or_eq_true,complement_mem] at hi ⊢
  exact hi.imp (a.1 i) fun ⟨b,e⟩ =>
    ⟨b,Bool.eq_false_iff.mpr fun h => Bool.noConfusion (e.symm.trans (a.2 i h))⟩

private theorem decided_faithful {p q : Pair} (b : Inside n p) (a : Prec p q)
    (c : Consistent SubSet q) (e : SameSet (decided n p) (decided n q)) : p = q := by
  apply precExt a
  have rev (i : Nat) (h : q.1 i = true ∨ i < n ∧ q.2 i = false) :
      p.1 i = true ∨ i < n ∧ p.2 i = false := by
    simpa only [decided,Bool.or_eq_true,complement_mem] using
      (show decided n p i = true by rw [e]; simpa only [decided,Bool.or_eq_true,complement_mem] using h)
  constructor
  · intro i hi
    exact (rev i (.inl hi)).resolve_right fun h =>
      Bool.noConfusion (h.2.symm.trans (a.2 i (c i hi)))
  · intro i hi
    cases h : q.2 i with
    | true => rfl
    | false =>
      rcases rev i (.inr ⟨b.2 i hi,h⟩) with ht | hf
      · exact h.symm.trans (c i (a.1 i ht))
      · exact hf.2.symm.trans hi

namespace Mixed
variable (h : Mixed n f)
include h

theorem next (j : Nat) : stage n f (j+1) = W n f (stage n f j) := by
  rw [stage]
  exact Prod.ext (tabulate_eq (h.bound _ _)) rfl

theorem inside (j : Nat) : Inside n (stage n f j) := by
  cases j with
  | zero => exact ⟨fun _ a => Bool.noConfusion a,fun _ a => of_decide_eq_true a⟩
  | succ j => rw [h.next]; exact ⟨h.bound _ _,(h.reduct _).1⟩

theorem rises (j : Nat) : Prec (stage n f j) (stage n f (j+1)) := by
  induction j with
  | zero => exact bottom_le (h.inside _)
  | succ j ih => rw [h.next j,h.next (j+1)]; exact h.stage_mono ih

theorem below (j : Nat) : Prec (stage n f j) (model n f) := by
  induction j with
  | zero => exact bottom_le h.valid.1
  | succ j ih => rw [h.next]; have a := h.stage_mono ih; rwa [h.stage_eq] at a

theorem coherent (j : Nat) : Consistent SubSet (stage n f j) :=
  trans (h.below j).1 (trans h.valid.2 (h.below j).2)

/-- Precision can strictly increase at most once per decided atom. -/
theorem stabilizes : stage n f n = stage n f (n+1) := by
  have lift (j : Nat) := decided_faithful (h.inside j) (h.rises j) (h.coherent _)
  apply lift n
  apply rising_stabilizes n (fun j => decided n (stage n f j))
  · exact fun j => decided_mono (h.rises j)
  · intro j i hi
    simp only [decided,Bool.or_eq_true,complement_mem] at hi
    exact hi.elim ((h.inside j).1 i) And.left
  · intro j hj
    have e : stage n f (j+1) = stage n f (j+2) :=
      (h.next j).trans ((congrArg (W n f) (lift j hj)).trans (h.next (j+1)).symm)
    exact congrFun (congrArg (decided n) e)

theorem converges : stage n f n = model n f := by
  have e := h.stabilizes
  rw [h.next] at e
  exact precExt (h.below n) (h.least_stage.2.2 _ (h.inside n)
    (by rw [← e]; exact ⟨sub_refl _,sub_refl _⟩))

end Mixed

/-- Fundamental coincidence of stable revision, immediate stages and
the alternating least reduct. The last step confirms convergence. -/
theorem fundamental (h : Mixed n f) :
    let t := lfp n (Γ n f ∘ Γ n f)
    let p := (t,Γ n f t)
    LeastPair n (D n f) p ∧ LeastPair n (W n f) p ∧
      stage n f (n+1) = p ∧ LeastFix (Γ n f ∘ Γ n f) t ∧ Consistent SubSet p :=
  ⟨h.least_stable,h.least_stage,h.stabilizes.symm.trans h.converges,h.alternating.2,h.valid.2⟩

#assert_std_axioms leastPair_unique Mixed.least_stable Mixed.least_stage Mixed.coherent
  Mixed.stabilizes Mixed.converges fundamental

/-! ## Change of base

A lax square on stable revision gives an inequality. A map of the
underlying consequences that preserves the empty set transports the
two nested least fixed points exactly, even across different heights.
-/

variable {m : Nat} {g : Step}

structure Lax (n m : Nat) (f g : Step) (H : Pair → Pair) : Prop where
  inside : ∀ p, Inside n p → Inside m (H p)
  mono : ∀ {p q}, Prec p q → Prec (H p) (H q)
  cell : ∀ p, Inside n p → Prec (D m g (H p)) (H (D n f p))

theorem lax_simulation (a : Mixed n f) (b : Mixed m g) {H : Pair → Pair}
    (h : Lax n m f g H) : Prec (model m g) (H (model n f)) := by
  apply b.least_stable.2.2 _ (h.inside _ a.valid.1)
  simpa only [a.stable_eq] using h.cell _ a.valid.1

theorem lax_comp {k : Nat} {u : Step} {H K : Pair → Pair}
    (s : Lax n m f g H) (t : Lax m k g u K) : Lax n k f u (K ∘ H) :=
  ⟨fun p a => t.inside _ (s.inside p a),fun a => t.mono (s.mono a),
    fun p a => precTrans (t.cell _ (s.inside p a)) (t.mono (s.cell p a))⟩

theorem reciprocal_simulation (a : Mixed n f) (b : Mixed m g) {H K : Pair → Pair}
    (s : Lax n m f g H) (t : Lax m n g f K)
    (counit : ∀ q, Inside m q → Prec (H (K q)) q) :
    H (model n f) = model m g :=
  precExt (precTrans (s.mono (lax_simulation b a t)) (counit _ b.valid.1)) (lax_simulation a b s)

private theorem map_lfp {u v k : Op}
    (bu : ∀ x, Bounded n (u x)) (bv : ∀ x, Bounded m (v x))
    (mu : ∀ {x y}, SubSet x y → SubSet (u x) (u y))
    (mv : ∀ {x y}, SubSet x y → SubSet (v x) (v y))
    (z : k empty = empty) (e : ∀ x, k (u x) = v (k x)) : k (lfp n u) = lfp m v := by
  have hs := (lfp_spec bu mu).2
  have ht := (lfp_spec bv mv).2
  have le (j : Nat) : SubSet (k (iter n u j)) (lfp m v) := by
    induction j with
    | zero => rw [iter,z]; exact fun _ h => Bool.noConfusion h
    | succ j ih =>
      rw [iter_succ bu,e]
      exact trans (mv ih) (fun i hi => (ht.1 i).trans hi)
  refine extSub (le n) (ht.2 _ ?_)
  rw [← e,← funext hs.1]
  exact sub_refl _

def onPair (k : Op) (p : Pair) : Pair := (k p.1,k p.2)

/-- A square functor commuting with the immediate approximators. Only
the least element of the base lattice needs to be preserved. -/
theorem functorial_approximation (a : Mixed n f) (b : Mixed m g) (k : Op)
    (mono : ∀ {x y}, SubSet x y → SubSet (k x) (k y)) (z : k empty = empty)
    (sq : ∀ p, onPair k (Φ f p) = Φ g (onPair k p)) :
    (∀ p q, Prec p q → Prec (onPair k p) (onPair k q)) ∧
    (∀ y, k (Γ n f y) = Γ m g (k y)) ∧ onPair k (model n f) = model m g := by
  have red (y : AtomSet) : k (Γ n f y) = Γ m g (k y) :=
    map_lfp (fun x => a.bound x y) (fun x => b.bound x (k y))
      (fun h => a.mono h (sub_refl _)) (fun h => b.mono h (sub_refl _)) z
      (fun x => congrArg Prod.fst (sq (x,y)))
  have t : k (model n f).1 = (model m g).1 :=
    map_lfp (u := Γ n f ∘ Γ n f) (v := Γ m g ∘ Γ m g)
      (fun _ => (a.reduct _).1) (fun _ => (b.reduct _).1) a.square b.square z
      (fun x => (red _).trans (congrArg (Γ m g) (red x)))
  exact ⟨fun _ _ h => ⟨mono h.1,mono h.2⟩,red,
    Prod.ext t ((red _).trans (congrArg (Γ m g) t))⟩

/-- For a change of base the lax immediate square already suffices.
Swapping the input pair gives the reverse comparison on the other
coordinate. Strictness at the empty set transports reduct iteration. -/
theorem lax_change_of_base (a : Mixed n f) (b : Mixed m g) (k : Op)
    (mono : ∀ {x y}, SubSet x y → SubSet (k x) (k y)) (z : k empty = empty)
    (cell : ∀ p, Prec (Φ g (onPair k p)) (onPair k (Φ f p))) :
    onPair k (model n f) = model m g := by
  apply (functorial_approximation a b k mono z ?_).2.2
  intro p
  have c := cell p
  have d := cell (p.2,p.1)
  exact Prod.ext (extSub d.2 c.1) (extSub c.2 d.1)

#assert_std_axioms lax_simulation lax_comp reciprocal_simulation functorial_approximation
  lax_change_of_base

private def loop : Step := fun x _ i => decide (i < 1) && x i

private theorem loop_mixed : Mixed 1 loop :=
  ⟨fun _ _ _ h => of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1,by
    intro _ _ _ _ h _ i hi
    obtain ⟨b,e⟩ := (Bool.and_eq_true _ _).mp hi
    exact (Bool.and_eq_true _ _).mpr ⟨b,h i e⟩⟩

/-- Even a precision-bottom-preserving map commuting with Φ on every
square can forget the falsity of a positive self-loop. -/
#tooth immediate_square_insufficient :
    let H := fun _ : Pair => bottom 1
    Mixed 1 loop ∧ H (bottom 1) = bottom 1 ∧
    (∀ p q, Prec p q → Prec (H p) (H q)) ∧
    (∀ p, H (Φ loop p) = Φ loop (H p)) ∧ H (model 1 loop) ≠ model 1 loop := by
  refine ⟨loop_mixed,rfl,fun _ _ _ => ⟨sub_refl _,sub_refl _⟩,fun _ => ?_,fun e => ?_⟩
  · apply Prod.ext <;> funext i <;> simp [bottom,Φ,loop,atoms,empty]
  · have bad := congrFun (congrArg Prod.snd e) 0
    exact Bool.noConfusion (show true = false from bad)

/-- A one-way stable cell may strictly increase precision. -/
#tooth lax_equality_fails :
    let H := fun _ : Pair => (atoms 1,empty)
    Lax 1 1 loop loop H ∧ H (model 1 loop) ≠ model 1 loop := by
  refine ⟨⟨fun _ _ => ⟨fun _ a => of_decide_eq_true a,fun _ a => Bool.noConfusion a⟩,
    fun _ => ⟨sub_refl _,sub_refl _⟩,fun _ _ => ⟨?_,fun _ a => Bool.noConfusion a⟩⟩,fun e => ?_⟩
  · exact fun i a => decide_eq_true ((loop_mixed.reduct empty).1 i a)
  · exact Bool.noConfusion (show true = false from congrFun (congrArg Prod.fst e) 0)

#tooth diagonal_is_not_precision_monotone :
    SubSet empty (atoms 1) ∧ ¬ Prec (Δ empty) (Δ (atoms 1)) :=
  ⟨fun _ a => Bool.noConfusion a,fun h => Bool.noConfusion (h.2 0 rfl)⟩

#tooth mixed_variance_needed :
    let bad : Step := fun x _ => complement 1 x
    Consistent SubSet (bottom 1) ∧ ¬ Consistent SubSet (Φ bad (bottom 1)) ∧
    ¬ Mixed 1 bad := by
  have c : Consistent SubSet (bottom 1) := fun _ a => Bool.noConfusion a
  have e : ¬ Consistent SubSet (Φ (fun x _ => complement 1 x) (bottom 1)) :=
    fun h => Bool.noConfusion (h 0 rfl)
  exact ⟨c,e,fun h => e (h.consistent c)⟩

/-- Consistency of the improving chain does not imply that W restricts
to the entire interval category. A self-supported exact input separates them. -/
#tooth stage_can_leave_intervals :
    Mixed 1 loop ∧ Consistent SubSet (Δ (atoms 1)) ∧
    ¬ Consistent SubSet (W 1 loop (Δ (atoms 1))) :=
  ⟨loop_mixed,sub_refl _,fun h => Bool.noConfusion (show false = true from h 0 rfl)⟩

#tooth second_variance_needed :
    let bad : Step := fun _ y a => decide (a < 1) && y a
    (∀ x y, Bounded 1 (bad x y)) ∧ ¬ Mixed 1 bad := by
  refine ⟨fun _ _ _ h => of_decide_eq_true ((Bool.and_eq_true ..).mp h).1,?_⟩
  intro h
  have a : SubSet empty (atoms 1) := fun _ e => Bool.noConfusion e
  exact Bool.noConfusion (show false = true from h.mono (sub_refl empty) a 0 rfl)

#tooth complement_requires_boundedness :
    complement 1 (complement 1 (atoms 2)) ≠ atoms 2 :=
  fun h => Bool.noConfusion (congrFun h 1 : false = true)

/-- Commutation alone can select a larger fixed point of the reduct. -/
#tooth base_strictness_needed :
    let k : Op := fun _ => atoms 1
    Mixed 1 loop ∧ (∀ x y, SubSet x y → SubSet (k x) (k y)) ∧
    (∀ p, onPair k (Φ loop p) = Φ loop (onPair k p)) ∧
    onPair k (model 1 loop) ≠ model 1 loop := by
  refine ⟨loop_mixed,fun _ _ _ => sub_refl _,fun p => ?_,fun e => ?_⟩
  · apply Prod.ext <;> funext i <;> simp [onPair,Φ,loop,atoms]
  · exact Bool.noConfusion (show true = false from congrFun (congrArg Prod.fst e) 0)

#assert_std_axioms base_strictness_needed
#assert_std_axioms stage_can_leave_intervals second_variance_needed complement_requires_boundedness
#assert_std_axioms immediate_square_insufficient lax_equality_fails
  diagonal_is_not_precision_monotone mixed_variance_needed
end Dsig.Logic.BilatticeAft
