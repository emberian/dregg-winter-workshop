import Hfhss.StreamBatch

/-!
# Shared adjoints across sparse batches of encrypted jobs

For token t and layer l, the packing contribution is the dot product of
the token upload K t with the layer adjoint v l. A fixed coefficient matrix
C vanishes on absent jobs and is nonzero on present ones. Its factorization
lets the verifier use one dot product per factor. This identity holds for
all coefficients, so the application must separately check their support.

Each layer now shares a probe across tokens. The independent-coordinate
argument in Batch.sound does not apply to this sampling scheme. Binding the
job set and analyzing the challenge distribution are separate obligations.
-/

namespace Hfhss.StreamReinsPire.Batch

open Lean.Grind

variable {R : Type} [CommRing R]

def dot (N : Nat) (x y : Nat → R) : R := sumTo (fun j => x j * y j) N

private theorem dot_comm (N : Nat) (x y : Nat → R) : dot N x y = dot N y x :=
  sumTo_congr _ _ N (fun _ _ => by grind)

/-- Dot product of a linear combination with one vector. -/
private theorem dot_sum (T N : Nat) (a : Nat → R) (K : Nat → Nat → R) (y : Nat → R) :
    dot N (fun j => sumTo (fun t => a t * K t j) T) y =
      sumTo (fun t => a t * dot N (K t) y) T :=
  (probe_adjoint T N K y a).symm

/-- Weighted sparse packing cost equals r dense dots of width N. -/
theorem sparse_contraction (T L N r : Nat) (a : Nat → R)
    (C U V K v : Nat → Nat → R)
    (factor : ∀ t l, t < T → l < L → C t l = sumTo (fun i => U t i * V l i) r) :
    sumTo (fun t => sumTo (fun l => a t * C t l * dot N (K t) (v l)) L) T =
    sumTo (fun i => dot N
      (fun j => sumTo (fun t => a t * U t i * K t j) T)
      (fun j => sumTo (fun l => V l i * v l j) L)) r := by
  let f := fun t l i => a t * U t i * (V l i * dot N (v l) (K t))
  calc
    _ = sumTo (fun t => sumTo (fun l => sumTo (f t l) r) L) T := by
      apply sumTo_congr
      intro t ht
      apply sumTo_congr
      intro l hl
      rw [factor t l ht hl, mul_sumTo', ← sumTo_mul_right, dot_comm N (K t) (v l)]
      apply sumTo_congr
      intro i _
      unfold f
      grind
    _ = sumTo (fun t => sumTo (fun i => sumTo (fun l => f t l i) L) r) T :=
      sumTo_congr _ _ T (fun t _ => sumTo_comm L r (f t))
    _ = sumTo (fun i => sumTo (fun t => sumTo (fun l => f t l i) L) T) r :=
      sumTo_comm T r _
    _ = _ := by
      apply sumTo_congr
      intro i _
      rw [dot_sum T N (fun t => a t * U t i) K]
      apply sumTo_congr
      intro t _
      rw [dot_comm, dot_sum L N (fun l => V l i) v, mul_sumTo']

/-- One missing layer per token. The coefficients have rank at most two
regardless of the rank of the zero-one job mask. -/
theorem one_hole_factor (z : Nat → R) (missing : Nat → Nat) (t l : Nat) :
    z l - z (missing t) =
    sumTo (fun i => (if i = 0 then 1 else -z (missing t)) *
      (if i = 0 then z l else 1)) 2 := by
  simp only [sumTo, Nat.one_ne_zero, ite_true, ite_false]
  grind

/-- Distinct layer labels ensure exactly the intended zeros. -/
theorem one_hole_support (L : Nat) (z : Nat → R)
    (distinct : ∀ i j, i < L → j < L → z i = z j → i = j)
    (missing : Nat → Nat) (t l : Nat) (hm : missing t < L) (hl : l < L) :
    z l - z (missing t) = 0 ↔ l = missing t := by
  constructor
  · intro h
    apply distinct l (missing t) hl hm
    grind
  · intro h
    rw [h]
    grind

end Hfhss.StreamReinsPire.Batch

#assert_std_axioms
  Hfhss.StreamReinsPire.Batch.sparse_contraction
  Hfhss.StreamReinsPire.Batch.one_hole_factor
  Hfhss.StreamReinsPire.Batch.one_hole_support
