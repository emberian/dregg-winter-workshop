import Std

/-!
# Fixed-width side information for late evidence

Each state x has a deterministic continuation signature S x and an evidence
signature E x. These may be complete functions of the allowed future queries.
The decoder is *already given* S x. No access to the original x, recomputation,
or external witness is allowed. A single side label must allow zero-error
recovery of E x. We charge only the number of possible side labels, with
unlimited encoder and decoder computation.

The fiber over a counts distinct E values reachable at S = a. It is the number
of refined (S,E) classes inside one S class. Neither state multiplicities nor
a probability distribution enter this fixed-width problem.
-/

namespace Hfhss.BonsaiEvidence

variable {X A B : Type} {S : X → A} {E : X → B}

/-- An enumeration of the two finite images. The original X need not be finite.
Use a subtype for an arbitrary reachable subset. -/
structure Catalog (S : X → A) (E : X → B) where
  bases : List A
  rows : A → List B
  uniqueBase : bases.Nodup
  uniqueRow : ∀ a, (rows a).Nodup
  base : ∀ a, a ∈ bases ↔ ∃ x, S x = a
  fiber : ∀ a b, b ∈ rows a ↔ ∃ x, S x = a ∧ E x = b

/-- n possible fixed-width tags. Option allows an unreachable decoder input. -/
def Fits (S : X → A) (E : X → B) (n : Nat) : Prop :=
  ∃ tag : X → Fin n, ∃ decode : A → Fin n → Option B,
    ∀ x, decode (S x) (tag x) = some (E x)

def Catalog.index (d : Catalog S E) : Nat :=
  d.bases.foldr (fun a n => max (d.rows a).length n) 0

private theorem max_iff (base : List A) (f : A → Nat) (n : Nat) :
    base.foldr (fun a k => max (f a) k) 0 ≤ n ↔ ∀ a ∈ base, f a ≤ n := by
  induction base with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldr_cons, Nat.max_le, ih]
    simp

/-- Exact minimum alphabet. Codes may reuse the same tag for different S values. -/
theorem fits_iff (d : Catalog S E) (n : Nat) : Fits S E n ↔ d.index ≤ n := by
  unfold Catalog.index
  rw [max_iff]
  constructor
  · rintro ⟨tag,decode,correct⟩ a _
    let answers := (List.finRange n).filterMap (decode a)
    have cover : d.rows a ⊆ answers := by
      intro b hb
      obtain ⟨x, rfl, rfl⟩ := (d.fiber a b).mp hb
      exact List.mem_filterMap.mpr ⟨tag x, List.mem_finRange _, correct x⟩
    have bound := List.length_filterMap_le (decode a) (List.finRange n)
    rw [List.length_finRange] at bound
    exact Nat.le_trans ((d.uniqueRow a).length_le_of_subset cover) bound
  · intro bound
    classical
    have mem (x : X) : E x ∈ d.rows (S x) := (d.fiber _ _).mpr ⟨x,rfl,rfl⟩
    have below (x : X) := List.idxOf_lt_length_iff.mpr (mem x)
    refine ⟨fun x => ⟨_, Nat.lt_of_lt_of_le (below x) (bound (S x) ((d.base _).mpr ⟨x,rfl⟩))⟩,
      fun a i => (d.rows a)[i.val]?, ?_⟩
    intro x
    exact (List.getElem?_eq_getElem (below x)).trans (congrArg some (List.getElem_idxOf (below x)))

/-- Zero bits suffice for zero or one possibility. -/
def width (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem width_iff (n b : Nat) : width n ≤ b ↔ n ≤ 2^b := by
  unfold width
  split
  · have := Nat.pow_pos (by decide : 0 < 2) (n:=b)
    omega
  · have h : n-1 ≠ 0 := by omega
    rw [Nat.succ_le_iff, Nat.log2_lt h]
    omega

theorem bits_iff (d : Catalog S E) (b : Nat) :
    Fits S E (2^b) ↔ width d.index ≤ b := by
  rw [fits_iff d, width_iff]

/-- No additional bit is needed exactly when the original signature already
separates every evidence distinction. Compare BonsaiContinuation.observe_iff. -/
theorem zero_bits : Fits S E 1 ↔ ∀ x y, S x = S y → E x = E y := by
  constructor
  · rintro ⟨tag,dec,h⟩ x y he
    have tt : tag x = tag y := Subsingleton.elim _ _
    have e := h x
    rw [he, tt, h y] at e
    exact (Option.some.inj e).symm
  · intro same
    classical
    let pick (a : A) := if h : ∃ x, S x = a then some (E (Classical.choose h)) else none
    refine ⟨fun _ => 0, fun a _ => pick a, ?_⟩
    intro x
    have h : ∃ y, S y = S x := ⟨x,rfl⟩
    simp only [pick, dite_eq_left h]
    exact congrArg some (same _ _ (Classical.choose_spec h))

/-- An unlimited decoder with separate access to the original state can
always recover the evidence with zero extra label bits. Such recomputation
is outside the model charged by fits_iff. -/
theorem with_recomputation (S : X → A) (E : X → B) :
    Fits (fun x => (S x, x)) E 1 :=
  ⟨fun _ => 0, fun a _ => some (E a.2), fun _ => rfl⟩

/-- Actual joint image as pairs, rather than a list of all states. -/
def Catalog.joint (d : Catalog S E) :=
  d.bases.flatMap (fun a => (d.rows a).map (fun b => (a,b)))

theorem mem_joint (d : Catalog S E) (a : A) (b : B) :
    (a,b) ∈ d.joint ↔ ∃ x, S x = a ∧ E x = b := by
  constructor
  · intro h
    obtain ⟨a',_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨b',hb,eq⟩ := List.mem_map.mp m
    cases eq
    exact (d.fiber _ _).mp hb
  · rintro ⟨x,rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨S x,(d.base _).mpr ⟨x,rfl⟩,
      List.mem_map.mpr ⟨E x,(d.fiber _ _).mpr ⟨x,rfl,rfl⟩,rfl⟩⟩

theorem joint_nodup (d : Catalog S E) : d.joint.Nodup := by
  unfold Catalog.joint
  have nd := d.uniqueBase
  generalize d.bases = xs at nd ⊢
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    refine ⟨List.pairwise_map.mpr ?_, ih rest, ?_⟩
    · exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (d.uniqueRow a)
    · rintro u hu v hv eq
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨a',ha',m⟩ := List.mem_flatMap.mp hv
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp m
      have heq : a = a' := congrArg Prod.fst eq
      exact fresh (heq.symm ▸ ha')

/-- The ratio of image sizes is the *average* refinement over base classes.
It is bounded by the largest fiber. -/
theorem joint_le (d : Catalog S E) :
    d.joint.length ≤ d.bases.length * d.index := by
  have bound := (max_iff d.bases (fun a => (d.rows a).length) d.index).mp (Nat.le_refl _)
  unfold Catalog.joint
  generalize d.bases = xs at bound ⊢
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
    have ha := bound a (by simp)
    have ht := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    omega

section Affine
open Lean.Grind

variable [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]

/-- Transport a state by the displacement z−y. Affine maps, including all
linear maps on unrestricted vector spaces, commute with this transport. -/
def Affine (f : X → A) := ∀ x y z, f (x - y + z) = f x - f y + f z

private theorem shift_fiber_le (d : Catalog S E) (hs : Affine S) (he : Affine E)
    (y z : X) : (d.rows (S y)).length ≤ (d.rows (S z)).length := by
  let move := fun b => b - E y + E z
  have inj : Function.Injective move := by
    intro b b' eq
    have h := congrArg (fun u => u - E z + E y) eq
    simpa only [move, AddCommGroup.add_sub_cancel, AddCommGroup.sub_add_cancel] using h
  have nd : ((d.rows (S y)).map move).Nodup :=
    List.pairwise_map.mpr
      (List.Pairwise.imp (fun ne eq => ne (inj eq)) (d.uniqueRow (S y)))
  have sub : (d.rows (S y)).map move ⊆ d.rows (S z) := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,hx,rfl⟩ := (d.fiber _ _).mp hu
    exact (d.fiber _ _).mpr ⟨x-y+z, by
      rw [hs, hx, AddCommGroup.sub_self, AddCommMonoid.zero_add], he x y z⟩
  simpa only [List.length_map] using nd.length_le_of_subset sub

theorem affine_index (d : Catalog S E) (hs : Affine S) (he : Affine E) (x : X) :
    d.index = (d.rows (S x)).length := by
  apply Nat.le_antisymm
  · apply (max_iff d.bases (fun a => (d.rows a).length) _).mpr
    intro a ha
    obtain ⟨y,rfl⟩ := (d.base _).mp ha
    exact shift_fiber_le d hs he y x
  · exact (max_iff d.bases (fun a => (d.rows a).length) d.index).mp (Nat.le_refl _)
      (S x) ((d.base _).mpr ⟨x,rfl⟩)

theorem affine_product (d : Catalog S E) (hs : Affine S) (he : Affine E) :
    d.joint.length = d.bases.length * d.index := by
  have eq : ∀ a ∈ d.bases, (d.rows a).length = d.index := by
    intro a ha
    obtain ⟨x,rfl⟩ := (d.base _).mp ha
    exact (affine_index d hs he x).symm
  unfold Catalog.joint
  generalize d.bases = xs at eq ⊢
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, eq a (by simp), ih (fun b hb => eq b (List.mem_cons_of_mem _ hb)),
      Nat.add_comm]

/-- Taking the two finite image sizes q^r and q^t as rank certificates,
prove that precisely q^(t−r) labels suffice. No ceiling may be dropped
when converting a non-power-of-two alphabet to fixed binary storage. -/
theorem rank_difference (d : Catalog S E) (hs : Affine S) (he : Affine E)
    {q r t : Nat} (hq : 1 < q)
    (rankS : d.bases.length = q^r) (rankSE : d.joint.length = q^t) :
    r ≤ t ∧ d.index = q^(t-r) := by
  have pos : 0 < d.index := by
    rw [affine_index d hs he 0]
    exact List.length_pos_of_mem ((d.fiber _ _).mpr ⟨0,rfl,rfl⟩)
  have eq := affine_product d hs he
  rw [rankSE, rankS] at eq
  have rt : r ≤ t := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [eq]
    simpa using Nat.mul_le_mul_left (q^r) (show 1 ≤ d.index from pos)
  refine ⟨rt, Nat.mul_left_cancel (Nat.pow_pos (Nat.lt_trans (Nat.zero_lt_one) hq) (n:=r)) ?_⟩
  rw [← eq, ← Nat.pow_add, Nat.add_sub_of_le rt]

end Affine

namespace Nonuniform

/-- Four reachable joint classes. One base has one refinement, the other
has three. Re-encoding everything takes two bits instead of one. Keeping
the old base code *unchanged* needs another two bits in the worst case. -/
def base (x : Fin 4) : Bool := decide (x.val ≠ 0)
def ev (x : Fin 4) : Fin 3 := ⟨x.val-1, by omega⟩

def demo : Catalog base ev where
  bases := [false,true]
  rows := fun a => if a then [0,1,2] else [0]
  uniqueBase := by decide
  uniqueRow := by decide
  base := by decide
  fiber := by decide

theorem distinction :
    demo.bases.length = 2 ∧ demo.joint.length = 4 ∧ demo.index = 3 ∧
    width demo.joint.length - width demo.bases.length = 1 ∧
    width demo.index = 2 := by decide

theorem fixed_side_code : ¬ Fits base ev 2 ∧ Fits base ev 4 := by
  rw [fits_iff demo, fits_iff demo]
  decide

/-- Same support, eight equally weighted occurrences. The conditional
probabilities for the second base are 1/2, 1/4, 1/4. For the first base
the sole refinement has probability one. -/
def sample : List (Fin 4) := [0,0,0,0,1,1,2,3]

def code (x : Fin 4) : List Bool :=
  match x.val with
  | 0 => []
  | 1 => [false]
  | 2 => [true,false]
  | _ => [true,true]

/-- Each base separately has a prefix-free exact code. The count identity
proves that each length is the base-two self-information conditioned on its
base. Thus the conditional entropy and the mean length are 6/8 bit even
though the minimum fixed extra width is two. No real logarithms are needed. -/
theorem dyadic :
    (∀ x y, base x = base y → (code x).isPrefixOf (code y) = true → x = y) ∧
    (∀ x, sample.count x * 2^(code x).length = (sample.map base).count (base x)) ∧
    sample.length = 8 ∧ (sample.map (fun x => (code x).length)).sum = 6 := by decide

end Nonuniform

namespace Pairing

variable {U V Y Z K : Type}

/-- Equality of rows in a table of observations. -/
def indist (α : U → Y → K) (u v : U) := ∀ y, α u y = α v y

/-- State-independent Chu adjointness. This concerns row equality only.
There is no automatic claim of a biextensional collapse. -/
def Chu (α : U → Y → K) (β : V → Z → K) (f : U → V) (r : Z → Y) :=
  ∀ u z, β (f u) z = α u (r z)

theorem chu_preserves {α : U → Y → K} {β : V → Z → K}
    {f : U → V} {r : Z → Y} (adj : Chu α β f r) {u v : U}
    (same : indist α u v) : indist β (f u) (f v) := by
  intro z
  rw [adj, adj, same]

/-- Boolean Dialectica condition with a state-sensitive challenge map. -/
def Dialectica (α : U → Y → Prop) (β : V → Z → Prop)
    (f : U → V) (r : U → Z → Y) :=
  ∀ u z, α u (r u z) → β (f u) z

/-- Propagate a test backwards through a sequential composite. -/
theorem compose {W Q : Type} {α : U → Y → Prop} {β : V → Z → Prop}
    {γ : W → Q → Prop} {f : U → V} {g : V → W}
    {r : U → Z → Y} {t : V → Q → Z}
    (left : Dialectica α β f r) (right : Dialectica β γ g t) :
    Dialectica α γ (g ∘ f) (fun u q => r u (t (f u) q)) :=
  fun u q h => right (f u) q (left u _ h)

/-- State dependence alone can break the row-quotient property, even
with exact equality instead of mere implication. The reverse computation
can consult information discarded by α. -/
theorem adaptive_counterexample :
    let α := fun (_ : Bool) (y : Bool) => y = true
    let β := fun (v : Bool) (_ : Unit) => v = true
    let r := fun (u : Bool) (_ : Unit) => u
    Dialectica α β id r ∧ (∀ u z, β (id u) z = α u (r u z)) ∧
      indist α false true ∧ ¬ indist β (id false) (id true) := by
  refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro same
  have h : false = true := Eq.mpr (same ()) rfl
  contradiction

/-- To transport observation equality through an adaptive optic with
exact adjointness, it suffices to retain the backward map up to the
observations of the original interface. -/
theorem adaptive_preserves {α : U → Y → K} {β : V → Z → K}
    {f : U → V} {r : U → Z → Y} {u v : U}
    (adj : ∀ x z, β (f x) z = α x (r x z))
    (same : indist α u v) (stable : ∀ z, α v (r u z) = α v (r v z)) :
    indist β (f u) (f v) := by
  intro z
  rw [adj, adj, same, stable]

end Pairing

#print axioms fits_iff
#print axioms bits_iff
#print axioms zero_bits
#print axioms with_recomputation
#print axioms joint_nodup
#print axioms joint_le
#print axioms affine_index
#print axioms rank_difference
#print axioms Nonuniform.distinction
#print axioms Nonuniform.dyadic
#print axioms Pairing.chu_preserves
#print axioms Pairing.adaptive_counterexample

end Hfhss.BonsaiEvidence
