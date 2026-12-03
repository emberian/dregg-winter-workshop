import DragonsBreath.Algebra

/-!
# Finite types and sums over them

A minimal replacement for `Fintype` and `Finset.sum`, built on lists. A `FinEnum α` is a duplicate-free
list containing every element of `α`. Sums `esum` over such a type take values in any commutative
ring. Provided: reindexing along bijections, interchange, linearity, point evaluation, and the
fibre-counting argument for surjective additive maps between finite abelian groups.
-/

namespace DragonsBreath

open Lean.Grind

universe u v w

/-! ## Sums over lists -/

section ListSum

variable {R : Type u} [CommRing R]

/-- Sum of a list. -/
def lsum : List R → R
  | [] => 0
  | x :: xs => x + lsum xs

@[simp] theorem lsum_nil : lsum ([] : List R) = 0 := rfl
@[simp] theorem lsum_cons (x : R) (xs : List R) : lsum (x :: xs) = x + lsum xs := rfl

theorem lsum_append : ∀ l m : List R, lsum (l ++ m) = lsum l + lsum m
  | [], m => by simp; grind
  | x :: l, m => by simp [lsum_append l m]; grind

theorem lsum_perm {l m : List R} (h : l.Perm m) : lsum l = lsum m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lsum_map_add {α : Type v} (l : List α) (f g : α → R) :
    lsum (l.map (fun x => f x + g x)) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons x l ih => simp [ih]; grind

theorem lsum_map_mul_left {α : Type v} (c : R) (l : List α) (f : α → R) :
    lsum (l.map (fun x => c * f x)) = c * lsum (l.map f) := by
  induction l with
  | nil => simp; grind
  | cons x l ih => simp [ih]; grind

theorem lsum_map_congr {α : Type v} {l : List α} {f g : α → R} (h : ∀ x ∈ l, f x = g x) :
    lsum (l.map f) = lsum (l.map g) := by
  rw [List.map_congr_left h]

theorem lsum_map_zero {α : Type v} (l : List α) : lsum (l.map (fun _ => (0 : R))) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]; grind

theorem lsum_flatMap {α : Type v} {β : Type w} (l : List α) (f : α → List β) (g : β → R) :
    lsum ((l.flatMap f).map g) = lsum (l.map (fun x => lsum ((f x).map g))) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, List.map_append, lsum_append, ih]

/-- Interchange of two list sums. -/
theorem lsum_comm {α : Type v} {β : Type w} (l : List α) (m : List β) (f : α → β → R) :
    lsum (l.map (fun x => lsum (m.map (fun y => f x y)))) =
      lsum (m.map (fun y => lsum (l.map (fun x => f x y)))) := by
  induction l with
  | nil => simp; exact (lsum_map_zero m).symm
  | cons x l ih =>
    simp only [List.map_cons, lsum_cons, ih]
    rw [← lsum_map_add]

/-- A sum with a single possibly nonzero term, over a duplicate-free list. -/
theorem lsum_single {α : Type v} : ∀ (l : List α), l.Nodup → ∀ (a0 : α), a0 ∈ l → ∀ (f : α → R),
    (∀ a ∈ l, a ≠ a0 → f a = 0) → lsum (l.map f) = f a0
  | [], _, a0, h, _, _ => by simp at h
  | x :: l, hnd, a0, h, f, hz => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hx : x = a0
    · subst hx
      have : lsum (l.map f) = 0 := by
        rw [← lsum_map_zero l]
        exact lsum_map_congr (fun y hy => hz y (List.mem_cons_of_mem _ hy)
          (fun e => hnd'.1 (e ▸ hy)))
      simp [this]; grind
    · have h0 : f x = 0 := hz x (by simp) hx
      have hmem : a0 ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      simp [h0, lsum_single l hnd'.2 a0 hmem f (fun a ha => hz a (List.mem_cons_of_mem _ ha))]
      grind

end ListSum

/-! ## Finite types -/

/-- A finite type, given by a duplicate-free enumeration. -/
class FinEnum (α : Type u) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

namespace FinEnum

/-- Number of elements. -/
def card (α : Type u) [FinEnum α] : Nat := (elems (α := α)).length

instance (n : Nat) : FinEnum (Fin n) where
  elems := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

instance : FinEnum Bool where
  elems := [false, true]
  nodup := by decide
  complete := by decide

/-- The function `Fin (n+1) → α` with head `x` and tail `g`. -/
def cons {α : Type u} {n : Nat} (x : α) (g : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases x g i

@[simp] theorem cons_zero {α : Type u} {n : Nat} (x : α) (g : Fin n → α) : cons x g 0 = x := rfl
@[simp] theorem cons_succ {α : Type u} {n : Nat} (x : α) (g : Fin n → α) (i : Fin n) :
    cons x g i.succ = g i := rfl

theorem cons_injective {α : Type u} {n : Nat} {x y : α} {g h : Fin n → α}
    (e : cons x g = cons y h) : x = y ∧ g = h := by
  refine ⟨congrFun e 0, funext fun i => ?_⟩
  exact congrFun e i.succ

/-- All functions `Fin n → α`. -/
def piList {α : Type u} (E : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => E.flatMap (fun x => (piList E n).map (cons x))

theorem piList_nodup {α : Type u} {E : List α} (hE : E.Nodup) :
    ∀ n, (piList E n).Nodup
  | 0 => by simp [piList]
  | n + 1 => by
    have ih := piList_nodup hE n
    unfold piList
    generalize piList E n = P at ih ⊢
    induction E with
    | nil => simp
    | cons x E ihE =>
      have hE' := List.nodup_cons.mp hE
      rw [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨?_, ihE hE'.2, ?_⟩
      · exact List.Pairwise.map (cons x) (fun a b hab e => hab (cons_injective e).2) ih
      · intro g hg g' hg' e
        subst e
        obtain ⟨h1, _, rfl⟩ := List.mem_map.mp hg
        obtain ⟨y, hy, h2⟩ := List.mem_flatMap.mp hg'
        obtain ⟨h3, _, h4⟩ := List.mem_map.mp h2
        have := (cons_injective h4).1
        exact hE'.1 (this ▸ hy)

theorem piList_complete {α : Type u} {E : List α} (hE : ∀ a, a ∈ E) :
    ∀ (n : Nat) (g : Fin n → α), g ∈ piList E n
  | 0, g => by
    simp [piList]
    funext i; exact i.elim0
  | n + 1, g => by
    unfold piList
    refine List.mem_flatMap.mpr ⟨g 0, hE _, List.mem_map.mpr ⟨fun i => g i.succ, piList_complete hE n _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

instance instPi (α : Type u) [FinEnum α] (n : Nat) : FinEnum (Fin n → α) where
  elems := piList (elems (α := α)) n
  nodup := piList_nodup nodup n
  complete := piList_complete complete n

end FinEnum

open FinEnum

/-! ## Sums over finite types -/

section ESum

variable {R : Type u} [CommRing R]

/-- Sum over a finite type. -/
def esum (α : Type v) [FinEnum α] (f : α → R) : R := lsum ((elems (α := α)).map f)

variable {α : Type v} {β : Type w} [FinEnum α] [FinEnum β]

theorem esum_congr {f g : α → R} (h : ∀ a, f a = g a) : esum α f = esum α g :=
  lsum_map_congr (fun a _ => h a)

theorem esum_add (f g : α → R) : esum α (fun a => f a + g a) = esum α f + esum α g :=
  lsum_map_add _ f g

theorem esum_mul_left (c : R) (f : α → R) : esum α (fun a => c * f a) = c * esum α f :=
  lsum_map_mul_left c _ f

theorem esum_mul_right (f : α → R) (c : R) : esum α (fun a => f a * c) = esum α f * c := by
  rw [CommSemiring.mul_comm _ c, ← esum_mul_left]
  exact esum_congr (fun a => CommSemiring.mul_comm _ _)

theorem esum_zero : esum α (fun _ => (0 : R)) = 0 := lsum_map_zero _

theorem esum_comm (f : α → β → R) :
    esum α (fun a => esum β (fun b => f a b)) = esum β (fun b => esum α (fun a => f a b)) :=
  lsum_comm _ _ f

/-- A sum with a single possibly nonzero term. -/
theorem esum_single (a0 : α) (f : α → R) (h : ∀ a, a ≠ a0 → f a = 0) : esum α f = f a0 :=
  lsum_single _ nodup a0 (complete a0) f (fun a _ ha => h a ha)

theorem esum_const (c : R) : esum α (fun _ => c) = ncast (card α) * c := by
  unfold esum card
  generalize (elems (α := α)) = l
  induction l with
  | nil => simp; grind
  | cons x l ih => simp [ih]; grind

/-- Reindexing along a bijection. -/
theorem esum_equiv (e : α → β) (g : β → α) (hge : ∀ a, g (e a) = a) (heg : ∀ b, e (g b) = b)
    (f : β → R) : esum α (fun a => f (e a)) = esum β f := by
  unfold esum
  have hm : (elems (α := α)).map (fun a => f (e a)) = ((elems (α := α)).map e).map f := by
    rw [List.map_map]; rfl
  rw [hm]
  apply lsum_perm
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup]
  · intro b
    constructor
    · intro _; exact complete b
    · intro _; exact List.mem_map.mpr ⟨g b, complete _, heg b⟩
  · exact List.Pairwise.map e (fun a a' h ee => h (by rw [← hge a, ← hge a', ee])) nodup
  · exact nodup

theorem esum_pi_succ {γ : Type w} [FinEnum γ] (n : Nat) (f : (Fin (n + 1) → γ) → R) :
    esum (Fin (n + 1) → γ) f =
      esum γ (fun x => esum (Fin n → γ) (fun g => f (cons x g))) := by
  unfold esum
  show lsum (((elems (α := γ)).flatMap (fun x => (piList (elems (α := γ)) n).map (cons x))).map f) = _
  rw [lsum_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.map_map]
  rfl

theorem esum_pi_zero {γ : Type w} [FinEnum γ] (f : (Fin 0 → γ) → R) :
    esum (Fin 0 → γ) f = f (fun i => i.elim0) := by
  unfold esum
  show lsum ([fun i => i.elim0].map f) = _
  simp; grind

theorem card_pos [Inhabited α] : 0 < card α :=
  List.length_pos_iff.mpr (List.ne_nil_of_mem (complete default))

end ESum

/-! ## Pointwise additive group structure on function spaces -/

/-- Pointwise addition makes a function space into an abelian group. -/
instance piIntModule (ι : Type u) (M : Type v) [IntModule M] : IntModule (ι → M) where
  add f g := fun i => f i + g i
  zero := fun _ => 0
  neg f := fun i => - f i
  sub f g := fun i => f i - g i
  nsmul := ⟨fun k f i => k • f i⟩
  zsmul := ⟨fun k f i => k • f i⟩
  add_zero := by intro a; funext i; exact AddCommMonoid.add_zero (a i)
  add_comm := by intro a b; funext i; exact AddCommMonoid.add_comm (a i) (b i)
  add_assoc := by intro a b c; funext i; exact AddCommMonoid.add_assoc (a i) (b i) (c i)
  neg_add_cancel := by intro a; funext i; exact AddCommGroup.neg_add_cancel (a i)
  sub_eq_add_neg := by intro a b; funext i; exact AddCommGroup.sub_eq_add_neg (a i) (b i)
  zero_zsmul := by intro a; funext i; exact IntModule.zero_zsmul (a i)
  one_zsmul := by intro a; funext i; exact IntModule.one_zsmul (a i)
  add_zsmul := by intro n m a; funext i; exact IntModule.add_zsmul n m (a i)
  zsmul_natCast_eq_nsmul := by intro n a; funext i; exact IntModule.zsmul_natCast_eq_nsmul n (a i)

@[simp] theorem pi_add_apply {ι : Type u} {M : Type v} [IntModule M] (f g : ι → M) (i : ι) :
    (f + g) i = f i + g i := rfl

@[simp] theorem pi_zero_apply {ι : Type u} {M : Type v} [IntModule M] (i : ι) :
    (0 : ι → M) i = 0 := rfl

/-! ## Fibres of surjective additive maps -/

section Fibre

variable {A : Type u} {B : Type v} [FinEnum A] [FinEnum B] [IntModule A] [IntModule B]
  [DecidableEq B]

/-- Number of elements of `A` in the fibre of `φ` over `b`. -/
def fibreCount (φ : A → B) (b : B) : Nat := ((elems (α := A)).filter (fun a => φ a = b)).length

omit [FinEnum A] [FinEnum B] [DecidableEq B] in
theorem map_zero_of_add {φ : A → B} (h : ∀ a b, φ (a + b) = φ a + φ b) : φ 0 = 0 := by
  have := h 0 0
  have e : (0 : A) + 0 = 0 := by grind
  rw [e] at this
  grind

omit [FinEnum B] in
/-- Every fibre over a point of the range has the same size. -/
theorem fibreCount_eq {φ : A → B} (h : ∀ a b, φ (a + b) = φ a + φ b) (t : A) :
    fibreCount φ (φ t) = fibreCount φ 0 := by
  unfold fibreCount
  have h0 := map_zero_of_add h
  have hsub : ∀ a, φ (a + -t) + φ t = φ a := by
    intro a
    rw [← h]
    have : a + -t + t = a := by grind
    rw [this]
  have hp : (((elems (α := A)).filter (fun a => φ a = 0)).map (fun a => a + t)).Perm
      ((elems (α := A)).filter (fun a => φ a = φ t)) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro a
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a', ⟨_, ha'⟩, rfl⟩
        refine ⟨complete _, ?_⟩
        rw [h, ha']; grind
      · rintro ⟨_, ha⟩
        refine ⟨a + -t, ⟨complete _, ?_⟩, by grind⟩
        have := hsub a
        rw [ha] at this
        grind
    · exact List.Pairwise.map _ (fun a a' hne e => hne (by grind)) (nodup.filter _)
    · exact nodup.filter _
  rw [← hp.length_eq, List.length_map]

/-- Grouping a sum over `A` by the fibres of `φ`. -/
theorem lsum_group {R : Type w} [CommRing R] (φ : A → B) (g : B → R) : ∀ l : List A,
    lsum (l.map (fun a => g (φ a))) =
      lsum ((elems (α := B)).map (fun b => ncast ((l.filter (fun a => φ a = b)).length) * g b))
  | [] => by
    simp only [List.map_nil, lsum_nil, List.filter_nil, List.length_nil]
    exact ((lsum_map_congr (fun b _ => (by simp only [ncast_zero]; grind : (ncast 0 : R) * g b = 0))).trans
      (lsum_map_zero _)).symm
  | a :: l => by
    have ih := lsum_group φ g l
    have h1 : ∀ b, ncast (((a :: l).filter (fun x => φ x = b)).length) * g b =
        ncast ((l.filter (fun x => φ x = b)).length) * g b + (if φ a = b then g b else 0) := by
      intro b
      by_cases hb : φ a = b
      · simp [hb, ncast_succ]; grind
      · simp [hb]; grind
    rw [lsum_map_congr (fun b _ => h1 b), lsum_map_add, ← ih]
    have h2 : lsum ((elems (α := B)).map (fun b => if φ a = b then g b else 0)) = g (φ a) := by
      rw [lsum_single _ nodup (φ a) (complete _) (fun b => if φ a = b then g b else 0)
        (fun b _ hb => by simp [Ne.symm hb])]
      simp
    rw [h2]
    simp only [List.map_cons, lsum_cons]
    grind

omit [FinEnum B] in
/-- Sums over `A` of a function factoring through a surjective additive map `φ : A → B`
are the common fibre size times the sum over `B`. -/
theorem esum_comp_surj {R : Type w} [CommRing R] [FinEnum B] (φ : A → B)
    (h : ∀ a b, φ (a + b) = φ a + φ b) (hs : ∀ b, ∃ a, φ a = b) (g : B → R) :
    esum A (fun a => g (φ a)) = ncast (fibreCount φ 0) * esum B g := by
  unfold esum
  rw [lsum_group φ g]
  rw [← lsum_map_mul_left]
  apply lsum_map_congr
  intro b _
  obtain ⟨t, rfl⟩ := hs b
  have := fibreCount_eq h t
  unfold fibreCount at this
  rw [this]
  rfl

/-- The size of `A` is the common fibre size times the size of `B`. -/
theorem card_eq_fibre_mul (φ : A → B) (h : ∀ a b, φ (a + b) = φ a + φ b)
    (hs : ∀ b, ∃ a, φ a = b) : card A = fibreCount φ 0 * card B := by
  have := esum_comp_surj (R := Int) φ h hs (fun _ => 1)
  rw [esum_const, esum_const, ncast_int, ncast_int, ncast_int] at this
  have h2 : ((card A : Nat) : Int) = ((fibreCount φ 0 * card B : Nat) : Int) := by
    rw [Int.natCast_mul]; simpa using this
  exact_mod_cast h2

omit [FinEnum B] in
/-- All fibres over points of the range have the same size, as a statement about every `b`. -/
theorem fibreCount_uniform (φ : A → B) (h : ∀ a b, φ (a + b) = φ a + φ b)
    (hs : ∀ b, ∃ a, φ a = b) (b : B) : fibreCount φ b = fibreCount φ 0 := by
  obtain ⟨t, rfl⟩ := hs b
  exact fibreCount_eq h t

end Fibre

end DragonsBreath
