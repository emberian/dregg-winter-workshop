/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CollisionIn

/-!
# `Dsig.Crypto.DualHashCombiner`: two hash families side by side, and their exclusive or

A commitment or a transcript that should stand while either of two hash families stands hashes
every input with both. Two ways to join the two digests are compared.

**Side by side** (`concat H₁ H₂ x = (H₁ x, H₂ x)`, a digest of both widths).

* `isCollision_concat_iff`: a pair of inputs collides under `concat H₁ H₂` exactly when the same
  pair collides under `H₁` and under `H₂`. The reduction is the identity on the pair, so nothing is
  lost: `wins_concat_eq_both` counts, over any list of coins and any collision finder, the runs that
  collide the pair as the runs that collide both families at once, and `wins_concat_le_left`,
  `wins_concat_le_right` bound them by either family's alone.
* `collisionIn_concat_iff`, `collisionIn_concat_both`: the same among the inputs a statement names
  (`Dsig.CollisionIn`); `concat_eq_or_joint` is the form a binding theorem uses: two inputs with one
  digest are one input, or one pair that breaks both families.
* `not_collisionIn_concat_of_left`, `not_collisionIn_concat_of_right`, `concat_injective_of_left`,
  `concat_injective_of_right`: one family without a collision is enough, whatever the other is.
* `concat_outlives_both`: the pair can be free of collisions where each family has one.

**Exclusive or** (`xor H₁ H₂ x = H₁ x ^^^ H₂ x`, one width).

* `isCollision_xor_iff`: a pair collides under `xor H₁ H₂` exactly when the two families have the
  same difference at it, `H₁ x ^^^ H₁ y = H₂ x ^^^ H₂ y`. Neither family has to collide.
* `xor_combiner_collision_from_one_weak_family`: for any family `H₂` and any constant `K`, the
  family `related H₂ K = fun x => H₂ x ^^^ K` makes every pair of different inputs a collision of the
  exclusive or. It is a family chosen with knowledge of the other one, and it has no collision of
  its own when `H₂` has none (`related_injective`). `xor_related_collides_concat_does_not` puts the
  two combiners on these same two families: every pair collides under the exclusive or and none
  under the pair.
* `xor_block_collides_concat_does_not`: the same for inputs of a prefix and a last block, where
  `H₂` is injective on the block for each prefix. `related H₂ K` is then injective on the block and
  inverted there by `H₂`'s inverse (`related_block_injective`, `related_block_inverse`), and two
  different last blocks after one prefix collide under the exclusive or and not under the pair.
* `xor_invertible_injective_can_be_injective`: the related family is needed. An invertible family and
  an injective one, chosen apart, can have an injective exclusive or, so no statement derives a
  collision of the exclusive or from one family being invertible alone.
-/

namespace Dsig.Crypto.DualHashCombiner

set_option autoImplicit false

universe u v w

variable {α : Type u} {β : Type v} {β₁ : Type v} {β₂ : Type w}

/-! ## Collisions of one pair -/

/-- The pair `p` is two different inputs with one image under `H`: what a collision finder for
`H` has to return. -/
def IsCollision (H : α → β) (p : α × α) : Prop := p.1 ≠ p.2 ∧ H p.1 = H p.2

instance (H : α → β) (p : α × α) [DecidableEq α] [DecidableEq β] : Decidable (IsCollision H p) :=
  inferInstanceAs (Decidable (p.1 ≠ p.2 ∧ H p.1 = H p.2))

theorem IsCollision.collisionIn {H : α → β} {p : α × α} (h : IsCollision H p) :
    CollisionIn H [p.1, p.2] :=
  ⟨p.1, List.mem_cons_self .., p.2, List.mem_cons_of_mem _ (List.mem_cons_self ..), h.1, h.2⟩

/-! ## Side by side -/

/-- Both digests of one input. -/
def concat (H₁ : α → β₁) (H₂ : α → β₂) : α → β₁ × β₂ := fun x => (H₁ x, H₂ x)

variable {H₁ : α → β₁} {H₂ : α → β₂}

theorem concat_eq_iff (x y : α) :
    concat H₁ H₂ x = concat H₁ H₂ y ↔ H₁ x = H₁ y ∧ H₂ x = H₂ y := by
  simp only [concat, Prod.mk.injEq]

/-- A collision of the pair is, at the same two inputs, a collision of each family, and
conversely. -/
theorem isCollision_concat_iff (p : α × α) :
    IsCollision (concat H₁ H₂) p ↔ IsCollision H₁ p ∧ IsCollision H₂ p := by
  simp only [IsCollision, concat_eq_iff]
  exact ⟨fun ⟨ne, e₁, e₂⟩ => ⟨⟨ne, e₁⟩, ne, e₂⟩, fun ⟨⟨ne, e₁⟩, _, e₂⟩ => ⟨ne, e₁, e₂⟩⟩

theorem IsCollision.of_concat_left {p : α × α} (h : IsCollision (concat H₁ H₂) p) :
    IsCollision H₁ p := ((isCollision_concat_iff p).1 h).1

theorem IsCollision.of_concat_right {p : α × α} (h : IsCollision (concat H₁ H₂) p) :
    IsCollision H₂ p := ((isCollision_concat_iff p).1 h).2

/-- Two different inputs among `qs` on which both families agree: one pair that is a collision
of each. -/
def JointCollisionIn (H₁ : α → β₁) (H₂ : α → β₂) (qs : List α) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs, x ≠ y ∧ H₁ x = H₁ y ∧ H₂ x = H₂ y

theorem JointCollisionIn.left {qs : List α} (h : JointCollisionIn H₁ H₂ qs) : CollisionIn H₁ qs :=
  let ⟨x, hx, y, hy, ne, e₁, _⟩ := h
  ⟨x, hx, y, hy, ne, e₁⟩

theorem JointCollisionIn.right {qs : List α} (h : JointCollisionIn H₁ H₂ qs) : CollisionIn H₂ qs :=
  let ⟨x, hx, y, hy, ne, _, e₂⟩ := h
  ⟨x, hx, y, hy, ne, e₂⟩

/-- Among named inputs, a collision of the pair is a joint collision of the two families. -/
theorem collisionIn_concat_iff (qs : List α) :
    CollisionIn (concat H₁ H₂) qs ↔ JointCollisionIn H₁ H₂ qs := by
  constructor
  · rintro ⟨x, hx, y, hy, ne, e⟩
    exact ⟨x, hx, y, hy, ne, (concat_eq_iff x y).1 e⟩
  · rintro ⟨x, hx, y, hy, ne, e⟩
    exact ⟨x, hx, y, hy, ne, (concat_eq_iff x y).2 e⟩

/-- A collision of the pair among `qs` breaks both families among `qs`. -/
theorem collisionIn_concat_both {qs : List α} (h : CollisionIn (concat H₁ H₂) qs) :
    CollisionIn H₁ qs ∧ CollisionIn H₂ qs :=
  have j := (collisionIn_concat_iff qs).1 h
  ⟨j.left, j.right⟩

/-- The first family without a collision among `qs` leaves the pair without one, whatever the
second family is. -/
theorem not_collisionIn_concat_of_left {qs : List α} (h : ¬ CollisionIn H₁ qs) :
    ¬ CollisionIn (concat H₁ H₂) qs := fun c => h (collisionIn_concat_both c).1

/-- The second family without a collision among `qs` leaves the pair without one, whatever the
first family is. -/
theorem not_collisionIn_concat_of_right {qs : List α} (h : ¬ CollisionIn H₂ qs) :
    ¬ CollisionIn (concat H₁ H₂) qs := fun c => h (collisionIn_concat_both c).2

theorem concat_injective_of_left (h : Function.Injective H₁) :
    Function.Injective (concat H₁ H₂) := fun x y e => h ((concat_eq_iff x y).1 e).1

theorem concat_injective_of_right (h : Function.Injective H₂) :
    Function.Injective (concat H₁ H₂) := fun x y e => h ((concat_eq_iff x y).1 e).2

/-- The binding form: two inputs with one digest of the pair are one input, or one pair of
inputs that collides under both families. -/
theorem concat_eq_or_joint {x y : α} (h : concat H₁ H₂ x = concat H₁ H₂ y) :
    x = y ∨ JointCollisionIn H₁ H₂ [x, y] :=
  (eq_or_collisionIn_pair h).imp id (collisionIn_concat_iff _).1

section Count

variable {ρ : Type} [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]

/-- Over any coins `rs` and any finder `A`, the runs that return a collision of the pair are the
runs that return a collision of both families. -/
theorem wins_concat_eq_both (A : ρ → α × α) (rs : List ρ) :
    rs.countP (fun r => decide (IsCollision (concat H₁ H₂) (A r)))
      = rs.countP (fun r => decide (IsCollision H₁ (A r) ∧ IsCollision H₂ (A r))) :=
  List.countP_congr fun r _ => by simp only [decide_eq_true_eq, isCollision_concat_iff]

/-- A finder collides the pair in no more runs than it collides the first family. -/
theorem wins_concat_le_left (A : ρ → α × α) (rs : List ρ) :
    rs.countP (fun r => decide (IsCollision (concat H₁ H₂) (A r)))
      ≤ rs.countP (fun r => decide (IsCollision H₁ (A r))) :=
  List.countP_mono_left fun r _ h => by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.of_concat_left

/-- A finder collides the pair in no more runs than it collides the second family. -/
theorem wins_concat_le_right (A : ρ → α × α) (rs : List ρ) :
    rs.countP (fun r => decide (IsCollision (concat H₁ H₂) (A r)))
      ≤ rs.countP (fun r => decide (IsCollision H₂ (A r))) :=
  List.countP_mono_left fun r _ h => by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.of_concat_right

end Count

/-- Each family can have a collision among inputs where the pair has none: the two projections of
`Bool × Bool` each collide, and the pair of them is the identity. -/
theorem concat_outlives_both :
    let qs : List (Bool × Bool) := [(false, false), (false, true), (true, false)]
    CollisionIn (Prod.fst : Bool × Bool → Bool) qs ∧ CollisionIn (Prod.snd : Bool × Bool → Bool) qs
      ∧ ¬ CollisionIn (concat (Prod.fst : Bool × Bool → Bool) Prod.snd) qs := by
  refine ⟨⟨(false, false), by simp, (false, true), by simp, by simp, rfl⟩,
    ⟨(false, false), by simp, (true, false), by simp, by simp, rfl⟩, ?_⟩
  rintro ⟨x, _, y, _, ne, e⟩
  exact ne (Prod.ext ((concat_eq_iff x y).1 e).1 ((concat_eq_iff x y).1 e).2)

/-! ## Exclusive or -/

variable {n : Nat}

/-- The exclusive or of two `n`-bit digests of one input. -/
def xor (G₁ G₂ : α → BitVec n) : α → BitVec n := fun x => G₁ x ^^^ G₂ x

private theorem xor_swap (a b c d : BitVec n) (h : a ^^^ b = c ^^^ d) : a ^^^ c = b ^^^ d :=
  calc a ^^^ c = (a ^^^ b) ^^^ (b ^^^ c) := by
        rw [show (a ^^^ b) ^^^ (b ^^^ c) = (a ^^^ c) ^^^ (b ^^^ b) by ac_rfl, BitVec.xor_self,
          BitVec.xor_zero]
    _ = (c ^^^ d) ^^^ (b ^^^ c) := by rw [h]
    _ = (b ^^^ d) ^^^ (c ^^^ c) := by ac_rfl
    _ = b ^^^ d := by rw [BitVec.xor_self, BitVec.xor_zero]

theorem xor_eq_iff (G₁ G₂ : α → BitVec n) (x y : α) :
    xor G₁ G₂ x = xor G₁ G₂ y ↔ G₁ x ^^^ G₁ y = G₂ x ^^^ G₂ y :=
  ⟨xor_swap _ _ _ _, xor_swap _ _ _ _⟩

/-- A pair collides under the exclusive or exactly when the two families have one difference at
it. Neither family has to collide there. -/
theorem isCollision_xor_iff (G₁ G₂ : α → BitVec n) (p : α × α) :
    IsCollision (xor G₁ G₂) p ↔ p.1 ≠ p.2 ∧ G₁ p.1 ^^^ G₁ p.2 = G₂ p.1 ^^^ G₂ p.2 := by
  simp only [IsCollision, xor_eq_iff]

/-- The family that differs from `G` by the constant `K`. -/
def related (G : α → BitVec n) (K : BitVec n) : α → BitVec n := fun x => G x ^^^ K

theorem related_injective {G : α → BitVec n} (K : BitVec n) (h : Function.Injective G) :
    Function.Injective (related G K) := fun _ _ e => h ((BitVec.xor_left_inj K).1 e)

/-- The exclusive or of a family and a related one is the constant. -/
theorem xor_related (G : α → BitVec n) (K : BitVec n) (x : α) : xor (related G K) G x = K := by
  simp only [xor, related]
  rw [show G x ^^^ K ^^^ G x = K ^^^ (G x ^^^ G x) by ac_rfl, BitVec.xor_self, BitVec.xor_zero]

/-- The exclusive or does not stand on one family. For any family `G₂` and any constant `K`, the
family `related G₂ K` (without a collision of its own when `G₂` has none: `related_injective`)
makes any two different inputs a collision of the exclusive or, though neither family maps them
to one digest. -/
theorem xor_combiner_collision_from_one_weak_family (G₂ : α → BitVec n) (K : BitVec n)
    {x y : α} (ne : x ≠ y) : IsCollision (xor (related G₂ K) G₂) (x, y) :=
  ⟨ne, (xor_related G₂ K x).trans (xor_related G₂ K y).symm⟩

/-- The two combiners on the same two families. With `G₂` injective, every pair of different
inputs collides under the exclusive or of `related G₂ K` and `G₂`, and no pair collides under the
pair of them. -/
theorem xor_related_collides_concat_does_not {G₂ : α → BitVec n} (K : BitVec n)
    (inj : Function.Injective G₂) {x y : α} (ne : x ≠ y) :
    IsCollision (xor (related G₂ K) G₂) (x, y) ∧ ¬ IsCollision (concat (related G₂ K) G₂) (x, y) :=
  ⟨xor_combiner_collision_from_one_weak_family G₂ K ne,
    fun c => c.1 (concat_injective_of_right inj c.2)⟩

section Block

variable {P : Type u}

/-- Injective on the last block of an input: for each prefix, different blocks have different
digests. -/
def BlockInjective (G : P × BitVec n → BitVec n) : Prop :=
  ∀ p b b', G (p, b) = G (p, b') → b = b'

/-- `inv` inverts `G` on the last block: for each prefix it names a block of any digest. -/
def BlockInverse (G : P × BitVec n → BitVec n) (inv : P → BitVec n → BitVec n) : Prop :=
  ∀ p t, G (p, inv p t) = t

theorem related_block_injective {G : P × BitVec n → BitVec n} (K : BitVec n)
    (h : BlockInjective G) : BlockInjective (related G K) :=
  fun p b b' e => h p b b' ((BitVec.xor_left_inj K).1 e)

theorem related_block_inverse {G : P × BitVec n → BitVec n} {inv : P → BitVec n → BitVec n}
    (K : BitVec n) (h : BlockInverse G inv) :
    BlockInverse (related G K) (fun p t => inv p (t ^^^ K)) := fun p t => by
  simp only [related]
  rw [h p (t ^^^ K), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Inputs of a prefix and a last block, with `G₂` injective on the block for every prefix (a
permutation of the block keyed by the prefix). The family `related G₂ K` is injective on the block
too and is inverted there by `G₂`'s inverse (`related_block_injective`, `related_block_inverse`).
Two different last blocks after one prefix collide under the exclusive or of the two families and
do not collide under the pair of them. -/
theorem xor_block_collides_concat_does_not {G₂ : P × BitVec n → BitVec n} (K : BitVec n)
    (inj : BlockInjective G₂) (p : P) {b b' : BitVec n} (ne : b ≠ b') :
    IsCollision (xor (related G₂ K) G₂) ((p, b), (p, b'))
      ∧ ¬ IsCollision (concat (related G₂ K) G₂) ((p, b), (p, b')) :=
  have ne' : (p, b) ≠ (p, b') := fun e => ne (Prod.mk.inj e).2
  ⟨xor_combiner_collision_from_one_weak_family G₂ K ne',
    fun c => ne (inj p b b' ((concat_eq_iff (p, b) (p, b')).1 c.2).2)⟩

end Block

/-- Multiplication by a generator of the four-element field, on its two-bit encoding. -/
private def mulGen (x : BitVec 2) : BitVec 2 :=
  if x = 0#2 then 0#2 else if x = 1#2 then 2#2 else if x = 2#2 then 3#2 else 1#2

/-- An invertible family and an injective one, chosen apart, whose exclusive or is injective: the
identity on two bits and `mulGen`. So a collision of the exclusive or does not follow from one
family being invertible; `xor_combiner_collision_from_one_weak_family` needs its related family. -/
theorem xor_invertible_injective_can_be_injective :
    Function.Injective mulGen ∧ Function.Injective (xor (fun x : BitVec 2 => x) mulGen) := by
  have key : ∀ i j : Fin 4,
      (mulGen ⟨i⟩ = mulGen ⟨j⟩ → i = j)
        ∧ ((⟨i⟩ : BitVec 2) ^^^ mulGen ⟨i⟩ = ⟨j⟩ ^^^ mulGen ⟨j⟩ → i = j) := by decide
  exact ⟨fun ⟨i⟩ ⟨j⟩ e => congrArg BitVec.ofFin ((key i j).1 e),
    fun ⟨i⟩ ⟨j⟩ e => congrArg BitVec.ofFin ((key i j).2 e)⟩

#assert_std_axioms isCollision_concat_iff collisionIn_concat_iff collisionIn_concat_both
  not_collisionIn_concat_of_left not_collisionIn_concat_of_right concat_injective_of_left
  concat_injective_of_right concat_eq_or_joint wins_concat_eq_both wins_concat_le_left
  wins_concat_le_right concat_outlives_both xor_eq_iff isCollision_xor_iff related_injective
  xor_related related_block_injective related_block_inverse
  xor_combiner_collision_from_one_weak_family xor_related_collides_concat_does_not
  xor_block_collides_concat_does_not
  xor_invertible_injective_can_be_injective

end Dsig.Crypto.DualHashCombiner
