-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# A committee's shares combine to one signature: the algebra

Over any commutative ring `R` (`Dsig.Piop.LawfulCommRing`) with decidable equality.

* `lagrange_zero`: for points whose differences have inverses (`PointsOk`), the Lagrange combination at
  `0` of the values of a polynomial with at most as many coefficients as there are points is its constant
  coefficient.
* `cert_complete`: a committee holds the values `f(x)` of a key polynomial and `g(x)` of a pool's nonce
  polynomial (vectors over `R`), the key is `b = A s + e` and the pool's header `w = A y + y'`. The
  partials `z_x = g(x) + c f(x)` of any set of points that is `PointsOk` and no smaller than the number
  of coefficients combine to `y + c s`; the other half `z' = w + c b - A z` is `y' + c e`; and
  `A z + z' - c b = w`. Nothing here says the result is short: that is `Verify.sign_norms`.
* `wrong_partial_is_named`: a seat's anchors are `C(a; r) = (B₀ r, B₁ r + a)` of its key share and of
  its nonce share. A partial `(z, r_z)` that passes the seat's check `C(z; r_z) = C_y + c C_s` is
  `y + c s`, or `r_z - (r_y + c r_s)` is a nonzero vector that `B₀` sends to zero (`KernelHit`). That
  such a vector cannot be found is an assumption on `B₀` (Module-SIS in the paper), named here and
  proved nowhere.
* `combine_error_named`, `honest_partial_passes`, `combine_ok_verifies`: the combiner returns the first
  seat whose partial fails its check, and that seat's partial does fail it; a partial made as the
  protocol says passes; when all pass, the combination is `y + c s` with `z' = y' + c e`, or one of the
  partials is a `KernelHit`.

`Ring.lean` gives the instance `Z_q[X]/(X^256 + 1)` and the seats' points; the witnesses of these
statements' premises are there.
-/

namespace PanZk.Zkvm.QuorumCert

open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Sums and products over lists -/

section Sums

variable {R : Type} [LawfulCommRing R]

def lsum : List R → R
  | [] => zero
  | a :: l => add a (lsum l)

def lprod : List R → R
  | [] => one
  | a :: l => mul a (lprod l)

theorem lsum_map_congr {α : Type} {f g : α → R} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → lsum (l.map f) = lsum (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    show add (f a) (lsum (l.map f)) = add (g a) (lsum (l.map g))
    rw [h a List.mem_cons_self, lsum_map_congr fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem lprod_map_congr {α : Type} {f g : α → R} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → lprod (l.map f) = lprod (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    show mul (f a) (lprod (l.map f)) = mul (g a) (lprod (l.map g))
    rw [h a List.mem_cons_self, lprod_map_congr fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem lsum_map_map {α β : Type} (f : α → β) (g : β → R) : ∀ l : List α,
    lsum ((l.map f).map g) = lsum (l.map fun a => g (f a))
  | [] => rfl
  | a :: l => by
    show add (g (f a)) (lsum ((l.map f).map g)) = add (g (f a)) (lsum (l.map fun a => g (f a)))
    rw [lsum_map_map f g l]

theorem lsum_map_zero {α : Type} : ∀ l : List α, lsum (l.map fun _ => (zero : R)) = zero
  | [] => rfl
  | _ :: l => by
    show add zero (lsum (l.map fun _ => (zero : R))) = zero
    rw [lsum_map_zero l, zero_add]

theorem lsum_map_add {α : Type} (f g : α → R) : ∀ l : List α,
    lsum (l.map fun x => add (f x) (g x)) = add (lsum (l.map f)) (lsum (l.map g))
  | [] => (zero_add (zero : R)).symm
  | a :: l => by
    show add (add (f a) (g a)) (lsum (l.map fun x => add (f x) (g x))) =
      add (add (f a) (lsum (l.map f))) (add (g a) (lsum (l.map g)))
    rw [lsum_map_add f g l]
    field_alg

theorem lsum_map_mul_left {α : Type} (a : R) (f : α → R) : ∀ l : List α,
    lsum (l.map fun x => mul a (f x)) = mul a (lsum (l.map f))
  | [] => (mul_zero a).symm
  | b :: l => by
    show add (mul a (f b)) (lsum (l.map fun x => mul a (f x))) = mul a (add (f b) (lsum (l.map f)))
    rw [lsum_map_mul_left a f l]
    field_alg

theorem lprod_map_mul {α : Type} (f g : α → R) : ∀ l : List α,
    lprod (l.map fun x => mul (f x) (g x)) = mul (lprod (l.map f)) (lprod (l.map g))
  | [] => (mul_one (one : R)).symm
  | a :: l => by
    show mul (mul (f a) (g a)) (lprod (l.map fun x => mul (f x) (g x))) =
      mul (mul (f a) (lprod (l.map f))) (mul (g a) (lprod (l.map g)))
    rw [lprod_map_mul f g l]
    field_alg

/-- `Σ_{i < n} f i`. -/
def sumN : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (sumN n f) (f n)

theorem sumN_congr {f g : Nat → R} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _ => rfl
  | n + 1, h => by
    show add (sumN n f) (f n) = add (sumN n g) (g n)
    rw [sumN_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sumN_add (f g : Nat → R) : ∀ n : Nat,
    sumN n (fun i => add (f i) (g i)) = add (sumN n f) (sumN n g)
  | 0 => (zero_add (zero : R)).symm
  | n + 1 => by
    show add (sumN n fun i => add (f i) (g i)) (add (f n) (g n)) =
      add (add (sumN n f) (f n)) (add (sumN n g) (g n))
    rw [sumN_add f g n]
    field_alg

theorem sumN_mul_left (a : R) (f : Nat → R) : ∀ n : Nat,
    sumN n (fun i => mul a (f i)) = mul a (sumN n f)
  | 0 => (mul_zero a).symm
  | n + 1 => by
    show add (sumN n fun i => mul a (f i)) (mul a (f n)) = mul a (add (sumN n f) (f n))
    rw [sumN_mul_left a f n]
    field_alg

/-- Row `r` of `A v`, for a matrix of `L` columns. -/
def mulVec (L : Nat) (A : Nat → Nat → R) (v : Nat → R) (r : Nat) : R :=
  sumN L fun j => mul (A r j) (v j)

theorem mulVec_congr (L : Nat) (A : Nat → Nat → R) {u v : Nat → R} (h : ∀ j, j < L → u j = v j)
    (r : Nat) : mulVec L A u r = mulVec L A v r :=
  sumN_congr fun j hj => by rw [h j hj]

theorem mulVec_lin (L : Nat) (A : Nat → Nat → R) (y sv : Nat → R) (c : R) (r : Nat) :
    mulVec L A (fun j => add (y j) (mul c (sv j))) r =
      add (mulVec L A y r) (mul c (mulVec L A sv r)) := by
  have e : ∀ j, j < L → mul (A r j) (add (y j) (mul c (sv j))) =
      add (mul (A r j) (y j)) (mul c (mul (A r j) (sv j))) := fun j _ => by field_alg
  show sumN L (fun j => mul (A r j) (add (y j) (mul c (sv j)))) =
    add (sumN L fun j => mul (A r j) (y j)) (mul c (sumN L fun j => mul (A r j) (sv j)))
  rw [sumN_congr e, sumN_add, sumN_mul_left]

theorem mulVec_sub (L : Nat) (A : Nat → Nat → R) (u v : Nat → R) (r : Nat) :
    mulVec L A (fun j => sub (u j) (v j)) r = sub (mulVec L A u r) (mulVec L A v r) := by
  have e : ∀ j, j < L → mul (A r j) (sub (u j) (v j)) =
      add (mul (A r j) (u j)) (mul (neg one) (mul (A r j) (v j))) := fun j _ => by field_alg
  show sumN L (fun j => mul (A r j) (sub (u j) (v j))) =
    sub (sumN L fun j => mul (A r j) (u j)) (sumN L fun j => mul (A r j) (v j))
  rw [sumN_congr e, sumN_add, sumN_mul_left]
  field_alg

end Sums

/-! ## Lagrange's combination -/

section Lagrange

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

/-- `c₀ + x (c₁ + x (…))`. -/
def horner : List R → R → R
  | [], _ => zero
  | a :: cs, x => add a (mul x (horner cs x))

/-- The points other than `x`. -/
def others (xs : List R) (x : R) : List R := xs.filter fun y => decide (y ≠ x)

/-- The Lagrange coefficient of the point `x` among `xs` for the value at `u`:
`Π_{y ≠ x} (u - y) / (x - y)`, with `inv` for the inverses of the differences. -/
def lagAt (inv : R → R) (xs : List R) (u x : R) : R :=
  lprod ((others xs x).map fun y => mul (sub u y) (inv (sub x y)))

/-- The combination at `u` of the values `g x`. -/
def interp (inv : R → R) (xs : List R) (u : R) (g : R → R) : R :=
  lsum (xs.map fun x => mul (lagAt inv xs u x) (g x))

/-- The points are distinct and `inv` inverts the difference of any two of them. -/
@[reducible] def PointsOk (inv : R → R) (xs : List R) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → mul (sub x y) (inv (sub x y)) = one

omit [DecidableEq R] in
theorem PointsOk.tail {inv : R → R} {y : R} {xs : List R} (h : PointsOk inv (y :: xs)) :
    PointsOk inv xs :=
  ⟨(List.nodup_cons.mp h.1).2, fun x hx z hz hne =>
    h.2 x (List.mem_cons_of_mem y hx) z (List.mem_cons_of_mem y hz) hne⟩

omit [DecidableEq R] in
theorem PointsOk.head_ne {inv : R → R} {y : R} {xs : List R} (h : PointsOk inv (y :: xs))
    {x : R} (hx : x ∈ xs) : x ≠ y := by
  intro e
  rw [e] at hx
  exact (List.nodup_cons.mp h.1).1 hx

omit [LawfulCommRing R] in
theorem others_cons_ne {y x : R} (xs : List R) (h : y ≠ x) :
    others (y :: xs) x = y :: others xs x :=
  List.filter_cons_of_pos (decide_eq_true h)

omit [LawfulCommRing R] in
theorem others_cons_self {y : R} {xs : List R} (h : y ∉ xs) : others (y :: xs) y = xs := by
  have h1 : others (y :: xs) y = others xs y :=
    List.filter_cons_of_neg (fun hh => (of_decide_eq_true hh) rfl)
  have h2 : others xs y = xs :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true fun e => h (by rw [← e]; exact ha)
  rw [h1, h2]

theorem lagAt_cons_ne (inv : R → R) {y x : R} (xs : List R) (u : R) (h : y ≠ x) :
    lagAt inv (y :: xs) u x = mul (mul (sub u y) (inv (sub x y))) (lagAt inv xs u x) := by
  unfold lagAt
  rw [others_cons_ne xs h]
  rfl

theorem lagAt_cons_self (inv : R → R) {y : R} {xs : List R} (u : R) (h : y ∉ xs) :
    lagAt inv (y :: xs) u y = lprod (xs.map fun x => mul (sub u x) (inv (sub y x))) := by
  unfold lagAt
  rw [others_cons_self h]

/-- A product over distinct points, with one of them taken out. -/
theorem lprod_split {x : R} (f : R → R) : ∀ {l : List R}, l.Nodup → x ∈ l →
    lprod (l.map f) = mul (f x) (lprod ((others l x).map f))
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hnd, h => by
    have ha := List.nodup_cons.mp hnd
    by_cases e : a = x
    · rw [← e, others_cons_self ha.1]
      rfl
    · have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm e
        · exact h'
      rw [others_cons_ne l e]
      show mul (f a) (lprod (l.map f)) = mul (f x) (mul (f a) (lprod ((others l x).map f)))
      rw [lprod_split f ha.2 hx]
      field_alg

/-- With one point `y` put before the others, the combination of `(x - y) g(x)` is `(u - y)` times the
combination of `g` over the others. -/
theorem interp_shift (inv : R → R) {y : R} {xs : List R} (h : PointsOk inv (y :: xs)) (u : R)
    (g : R → R) :
    interp inv (y :: xs) u (fun x => mul (sub x y) (g x)) = mul (sub u y) (interp inv xs u g) := by
  have hhead : mul (lagAt inv (y :: xs) u y) (mul (sub y y) (g y)) = zero := by
    rw [sub_self]
    field_alg
  have htail : ∀ x ∈ xs, mul (lagAt inv (y :: xs) u x) (mul (sub x y) (g x)) =
      mul (sub u y) (mul (lagAt inv xs u x) (g x)) := by
    intro x hx
    have hne : x ≠ y := h.head_ne hx
    have hinv := h.2 x (List.mem_cons_of_mem y hx) y List.mem_cons_self hne
    rw [lagAt_cons_ne inv xs u (Ne.symm hne)]
    calc mul (mul (mul (sub u y) (inv (sub x y))) (lagAt inv xs u x)) (mul (sub x y) (g x))
        = mul (mul (sub x y) (inv (sub x y))) (mul (sub u y) (mul (lagAt inv xs u x) (g x))) := by
          field_alg
      _ = mul (sub u y) (mul (lagAt inv xs u x) (g x)) := by rw [hinv, one_mul]
  show add (mul (lagAt inv (y :: xs) u y) (mul (sub y y) (g y)))
      (lsum (xs.map fun x => mul (lagAt inv (y :: xs) u x) (mul (sub x y) (g x)))) =
    mul (sub u y) (lsum (xs.map fun x => mul (lagAt inv xs u x) (g x)))
  rw [hhead, zero_add, lsum_map_congr htail]
  exact lsum_map_mul_left (sub u y) (fun x => mul (lagAt inv xs u x) (g x)) xs

omit [DecidableEq R] in
theorem inv_swap (inv : R → R) {x y : R} (h1 : mul (sub x y) (inv (sub x y)) = one)
    (h2 : mul (sub y x) (inv (sub y x)) = one) : inv (sub x y) = neg (inv (sub y x)) := by
  calc inv (sub x y) = mul (inv (sub x y)) (mul (sub y x) (inv (sub y x))) := by rw [h2, mul_one]
    _ = neg (mul (inv (sub y x)) (mul (sub x y) (inv (sub x y)))) := by field_alg
    _ = neg (inv (sub y x)) := by rw [h1, mul_one]

/-- The coefficients of one more point sum to one when those of the others do, at every `u`. -/
theorem interp_one_step (inv : R → R) {y : R} {xs : List R} (h : PointsOk inv (y :: xs))
    (ih : ∀ v, interp inv xs v (fun _ => one) = one) (u : R) :
    interp inv (y :: xs) u (fun _ => one) = one := by
  have hy : y ∉ xs := (List.nodup_cons.mp h.1).1
  have hyS : y ∈ y :: xs := List.mem_cons_self
  have hB : ∀ x ∈ xs, mul (lagAt inv (y :: xs) u y) (mul (lagAt inv xs y x) one) =
      mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x) := by
    intro x hx
    have hF : lprod (xs.map fun x' => mul (sub u x') (inv (sub y x'))) =
        mul (mul (sub u x) (inv (sub y x)))
          (lprod ((others xs x).map fun x' => mul (sub u x') (inv (sub y x')))) :=
      lprod_split (fun x' => mul (sub u x') (inv (sub y x'))) h.tail.1 hx
    have hmul : lprod ((others xs x).map fun x' =>
          mul (mul (sub u x') (inv (sub y x'))) (mul (sub y x') (inv (sub x x')))) =
        mul (lprod ((others xs x).map fun x' => mul (sub u x') (inv (sub y x'))))
          (lprod ((others xs x).map fun x' => mul (sub y x') (inv (sub x x')))) :=
      lprod_map_mul (fun x' => mul (sub u x') (inv (sub y x')))
        (fun x' => mul (sub y x') (inv (sub x x'))) (others xs x)
    have hcong : lprod ((others xs x).map fun x' =>
          mul (mul (sub u x') (inv (sub y x'))) (mul (sub y x') (inv (sub x x')))) =
        lprod ((others xs x).map fun x' => mul (sub u x') (inv (sub x x'))) := by
      apply lprod_map_congr
      intro x' hx'
      have hx'S : x' ∈ xs := (List.mem_filter.mp hx').1
      have hne : y ≠ x' := fun e => hy (by rw [e]; exact hx'S)
      have hi := h.2 y hyS x' (List.mem_cons_of_mem y hx'S) hne
      show mul (mul (sub u x') (inv (sub y x'))) (mul (sub y x') (inv (sub x x'))) =
        mul (sub u x') (inv (sub x x'))
      calc mul (mul (sub u x') (inv (sub y x'))) (mul (sub y x') (inv (sub x x')))
          = mul (mul (sub y x') (inv (sub y x'))) (mul (sub u x') (inv (sub x x'))) := by field_alg
        _ = mul (sub u x') (inv (sub x x')) := by rw [hi, one_mul]
    have hL : lagAt inv xs y x =
        lprod ((others xs x).map fun x' => mul (sub y x') (inv (sub x x'))) := rfl
    have hA : lagAt inv xs u x =
        lprod ((others xs x).map fun x' => mul (sub u x') (inv (sub x x'))) := rfl
    rw [lagAt_cons_self inv u hy, hF, hL, hA, ← hcong, hmul]
    field_alg
  have hC : lagAt inv (y :: xs) u y =
      lsum (xs.map fun x => mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x)) := by
    calc lagAt inv (y :: xs) u y
        = mul (lagAt inv (y :: xs) u y) (interp inv xs y (fun _ => one)) := by rw [ih y, mul_one]
      _ = lsum (xs.map fun x => mul (lagAt inv (y :: xs) u y) (mul (lagAt inv xs y x) one)) :=
          (lsum_map_mul_left (lagAt inv (y :: xs) u y) (fun x => mul (lagAt inv xs y x) one) xs).symm
      _ = lsum (xs.map fun x => mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x)) :=
          lsum_map_congr hB
  have hD : ∀ x ∈ xs, add (mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x))
      (mul (lagAt inv (y :: xs) u x) one) = mul (lagAt inv xs u x) one := by
    intro x hx
    have hne : x ≠ y := h.head_ne hx
    have hxy := h.2 x (List.mem_cons_of_mem y hx) y hyS hne
    have hyx := h.2 y hyS x (List.mem_cons_of_mem y hx) (Ne.symm hne)
    rw [lagAt_cons_ne inv xs u (Ne.symm hne), inv_swap inv hxy hyx]
    calc add (mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x))
          (mul (mul (mul (sub u y) (neg (inv (sub y x)))) (lagAt inv xs u x)) one)
        = mul (mul (sub y x) (inv (sub y x))) (mul (lagAt inv xs u x) one) := by field_alg
      _ = mul (lagAt inv xs u x) one := by rw [hyx, one_mul]
  show add (mul (lagAt inv (y :: xs) u y) one)
      (lsum (xs.map fun x => mul (lagAt inv (y :: xs) u x) one)) = one
  rw [mul_one, hC]
  calc add (lsum (xs.map fun x => mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x)))
        (lsum (xs.map fun x => mul (lagAt inv (y :: xs) u x) one))
      = lsum (xs.map fun x => add (mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x))
          (mul (lagAt inv (y :: xs) u x) one)) :=
        (lsum_map_add (fun x => mul (mul (sub u x) (inv (sub y x))) (lagAt inv xs u x))
          (fun x => mul (lagAt inv (y :: xs) u x) one) xs).symm
    _ = lsum (xs.map fun x => mul (lagAt inv xs u x) one) := lsum_map_congr hD
    _ = one := ih u

/-- The coefficients sum to one. -/
theorem interp_one (inv : R → R) : ∀ {xs : List R}, PointsOk inv xs → xs ≠ [] → ∀ u : R,
    interp inv xs u (fun _ => one) = one
  | [], _, hne, _ => absurd rfl hne
  | [y], _, _, u => by
    have h1 : lagAt inv [y] u y = one := by
      rw [lagAt_cons_self inv u List.not_mem_nil]
      rfl
    show add (mul (lagAt inv [y] u y) one) zero = one
    rw [h1]
    field_alg
  | y :: x0 :: xs, h, _, u =>
    interp_one_step inv h (fun v => interp_one inv h.tail (List.cons_ne_nil x0 xs) v) u

/-- The combination of a polynomial's values is its value, when it has no more coefficients than
there are points. -/
theorem interp_horner (inv : R → R) : ∀ (cs : List R) {xs : List R}, PointsOk inv xs →
    cs.length ≤ xs.length → ∀ u : R, interp inv xs u (horner cs) = horner cs u
  | [], xs, _, _, u => by
    show lsum (xs.map fun x => mul (lagAt inv xs u x) zero) = zero
    rw [lsum_map_congr (g := fun _ => (zero : R)) fun x _ => mul_zero (lagAt inv xs u x)]
    exact lsum_map_zero xs
  | _ :: _, [], _, hlen, _ => (Nat.not_succ_le_zero _ hlen).elim
  | a :: cs, y :: xs, h, hlen, u => by
    have hlen' : cs.length ≤ xs.length := Nat.le_of_succ_le_succ hlen
    have ih1 := interp_horner inv cs h.tail hlen' u
    have ih2 := interp_horner inv cs h (Nat.le_succ_of_le hlen') u
    have hone := interp_one inv h (List.cons_ne_nil y xs) u
    have hsh := interp_shift inv h u (horner cs)
    have hpt : ∀ x ∈ y :: xs, mul (lagAt inv (y :: xs) u x) (horner (a :: cs) x) =
        add (mul a (mul (lagAt inv (y :: xs) u x) one))
          (add (mul (lagAt inv (y :: xs) u x) (mul (sub x y) (horner cs x)))
            (mul y (mul (lagAt inv (y :: xs) u x) (horner cs x)))) := by
      intro x _
      show mul (lagAt inv (y :: xs) u x) (add a (mul x (horner cs x))) = _
      field_alg
    show lsum ((y :: xs).map fun x => mul (lagAt inv (y :: xs) u x) (horner (a :: cs) x)) =
      add a (mul u (horner cs u))
    rw [lsum_map_congr hpt, lsum_map_add, lsum_map_add, lsum_map_mul_left, lsum_map_mul_left]
    show add (mul a (interp inv (y :: xs) u (fun _ => one)))
        (add (interp inv (y :: xs) u (fun x => mul (sub x y) (horner cs x)))
          (mul y (interp inv (y :: xs) u (horner cs)))) = add a (mul u (horner cs u))
    rw [hone, hsh, ih1, ih2]
    field_alg

omit [DecidableEq R] in
theorem horner_zero (cs : List R) : horner cs zero = cs.headD zero := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    show add a (mul zero (horner cs zero)) = a
    rw [zero_mul, add_zero]

/-- **Lagrange at zero.** -/
theorem lagrange_zero (inv : R → R) {xs : List R} (h : PointsOk inv xs) (cs : List R)
    (hlen : cs.length ≤ xs.length) :
    lsum (xs.map fun x => mul (lagAt inv xs zero x) (horner cs x)) = cs.headD zero :=
  (interp_horner inv cs h hlen zero).trans (horner_zero cs)

end Lagrange

/-! ## A dealt committee and a pool -/

section Deal

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

/-- What a dealer holds: the matrix, the key polynomial's coefficients (vectors of `L`; the first is
the key `s`), the key's error, the nonce polynomial's coefficients (the first is `y`) and its error. -/
structure Deal (R : Type) where
  L : Nat
  A : Nat → Nat → R
  f : List (Nat → R)
  e : Nat → R
  g : List (Nat → R)
  y' : Nat → R

namespace Deal

variable (d : Deal R)

/-- Coordinate `j` of the key share of the seat at `x`. -/
def share (x : R) (j : Nat) : R := horner (d.f.map fun v => v j) x
/-- Coordinate `j` of the nonce share of the seat at `x`. -/
def nonce (x : R) (j : Nat) : R := horner (d.g.map fun v => v j) x
def s (j : Nat) : R := (d.f.map fun v => v j).headD zero
def y (j : Nat) : R := (d.g.map fun v => v j).headD zero
/-- The verification key's `b = A s + e`. -/
def b (r : Nat) : R := add (mulVec d.L d.A d.s r) (d.e r)
/-- The pool's header `w = A y + y'`. -/
def w (r : Nat) : R := add (mulVec d.L d.A d.y r) (d.y' r)
/-- The partial of the seat at `x` under the challenge `c`. -/
def part (c x : R) (j : Nat) : R := add (d.nonce x j) (mul c (d.share x j))

end Deal

/-- The combination of the seats' partials. -/
def combineZ (inv : R → R) (S : List R) (zs : R → Nat → R) (j : Nat) : R :=
  lsum (S.map fun x => mul (lagAt inv S zero x) (zs x j))

/-- The other half of the signature, from the public header and key: `z' = w + c b - A z`. -/
def recoverZ' (d : Deal R) (c : R) (z : Nat → R) (r : Nat) : R :=
  sub (add (d.w r) (mul c (d.b r))) (mulVec d.L d.A z r)

theorem combine_partials (d : Deal R) (inv : R → R) {S : List R} (hS : PointsOk inv S)
    (hf : d.f.length ≤ S.length) (hg : d.g.length ≤ S.length) (c : R) (j : Nat) :
    combineZ inv S (d.part c) j = add (d.y j) (mul c (d.s j)) := by
  have e : ∀ x ∈ S, mul (lagAt inv S zero x) (d.part c x j) =
      add (mul (lagAt inv S zero x) (horner (d.g.map fun v => v j) x))
        (mul c (mul (lagAt inv S zero x) (horner (d.f.map fun v => v j) x))) := by
    intro x _
    show mul (lagAt inv S zero x)
      (add (horner (d.g.map fun v => v j) x) (mul c (horner (d.f.map fun v => v j) x))) = _
    field_alg
  have hg' : (d.g.map fun v => v j).length ≤ S.length := by rw [List.length_map]; exact hg
  have hf' : (d.f.map fun v => v j).length ≤ S.length := by rw [List.length_map]; exact hf
  show lsum (S.map fun x => mul (lagAt inv S zero x) (d.part c x j)) = _
  rw [lsum_map_congr e, lsum_map_add, lsum_map_mul_left, lagrange_zero inv hS _ hg',
    lagrange_zero inv hS _ hf']
  rfl

/-- **Completeness of the combination.** Any points that are `PointsOk` and at least as many as the
polynomials have coefficients (the threshold) give `z = y + c s`, the same for every such set;
`z' = y' + c e`; and the verification equation holds. -/
theorem cert_complete (d : Deal R) (inv : R → R) {S : List R} (hS : PointsOk inv S)
    (hf : d.f.length ≤ S.length) (hg : d.g.length ≤ S.length) (c : R) :
    (∀ j, combineZ inv S (d.part c) j = add (d.y j) (mul c (d.s j))) ∧
    (∀ r, recoverZ' d c (combineZ inv S (d.part c)) r = add (d.y' r) (mul c (d.e r))) ∧
    (∀ r, sub (add (mulVec d.L d.A (combineZ inv S (d.part c)) r)
        (recoverZ' d c (combineZ inv S (d.part c)) r)) (mul c (d.b r)) = d.w r) := by
  have hz : combineZ inv S (d.part c) = fun j => add (d.y j) (mul c (d.s j)) :=
    funext (combine_partials d inv hS hf hg c)
  refine ⟨combine_partials d inv hS hf hg c, fun r => ?_, fun r => ?_⟩
  · rw [hz]
    show sub (add (add (mulVec d.L d.A d.y r) (d.y' r))
        (mul c (add (mulVec d.L d.A d.s r) (d.e r))))
      (mulVec d.L d.A (fun j => add (d.y j) (mul c (d.s j))) r) = add (d.y' r) (mul c (d.e r))
    rw [mulVec_lin]
    field_alg
  · show sub (add (mulVec d.L d.A (combineZ inv S (d.part c)) r)
        (sub (add (d.w r) (mul c (d.b r))) (mulVec d.L d.A (combineZ inv S (d.part c)) r)))
      (mul c (d.b r)) = d.w r
    field_alg

/-- Two sets of seats combine to the same `z`. -/
theorem combine_same (d : Deal R) (inv : R → R) {S T : List R} (hS : PointsOk inv S)
    (hT : PointsOk inv T) (hfS : d.f.length ≤ S.length) (hgS : d.g.length ≤ S.length)
    (hfT : d.f.length ≤ T.length) (hgT : d.g.length ≤ T.length) (c : R) (j : Nat) :
    combineZ inv S (d.part c) j = combineZ inv T (d.part c) j := by
  rw [combine_partials d inv hS hfS hgS c j, combine_partials d inv hT hfT hgT c j]

end Deal

/-! ## The seat's check -/

section Seats

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

/-- The key of the seats' anchors: `B₀` of `k0` rows and `B₁`, both of `mr` columns. -/
structure CommitKey (R : Type) where
  k0 : Nat
  mr : Nat
  B0 : Nat → Nat → R
  B1 : Nat → Nat → R

/-- An anchor `C(a; r) = (B₀ r, B₁ r + a)`. -/
structure Anchor (R : Type) where
  top : Nat → R
  bot : Nat → R

def anchorOf (ck : CommitKey R) (a r : Nat → R) : Anchor R :=
  ⟨fun i => mulVec ck.mr ck.B0 r i, fun j => add (mulVec ck.mr ck.B1 r j) (a j)⟩

/-- The seat's check of a partial `(z, r_z)` of `L` coordinates under the challenge `c`:
`C(z; r_z) = C_y + c C_s`. -/
@[reducible] def SeatOk (ck : CommitKey R) (L : Nat) (Cy Cs : Anchor R) (c : R) (z rz : Nat → R) : Prop :=
  (∀ i, i < ck.k0 → mulVec ck.mr ck.B0 rz i = add (Cy.top i) (mul c (Cs.top i))) ∧
  (∀ j, j < L → add (mulVec ck.mr ck.B1 rz j) (z j) = add (Cy.bot j) (mul c (Cs.bot j)))

instance (ck : CommitKey R) (L : Nat) (Cy Cs : Anchor R) (c : R) (z rz : Nat → R) :
    Decidable (SeatOk ck L Cy Cs c z rz) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A nonzero vector that `B₀` sends to zero. -/
@[reducible] def KernelHit (ck : CommitKey R) (dlt : Nat → R) : Prop :=
  (∃ k, k < ck.mr ∧ dlt k ≠ zero) ∧ ∀ i, i < ck.k0 → mulVec ck.mr ck.B0 dlt i = zero

omit [DecidableEq R] in
/-- A partial made as the protocol says passes the seat's check. -/
theorem honest_partial_passes (ck : CommitKey R) (L : Nat) (y ry sv rs : Nat → R) (c : R) :
    SeatOk ck L (anchorOf ck y ry) (anchorOf ck sv rs) c
      (fun j => add (y j) (mul c (sv j))) (fun k => add (ry k) (mul c (rs k))) := by
  refine ⟨fun i _ => ?_, fun j _ => ?_⟩
  · show mulVec ck.mr ck.B0 (fun k => add (ry k) (mul c (rs k))) i =
      add (mulVec ck.mr ck.B0 ry i) (mul c (mulVec ck.mr ck.B0 rs i))
    exact mulVec_lin ck.mr ck.B0 ry rs c i
  · show add (mulVec ck.mr ck.B1 (fun k => add (ry k) (mul c (rs k))) j)
        (add (y j) (mul c (sv j))) =
      add (add (mulVec ck.mr ck.B1 ry j) (y j)) (mul c (add (mulVec ck.mr ck.B1 rs j) (sv j)))
    rw [mulVec_lin]
    field_alg

omit [DecidableEq R] in
/-- **A wrong partial is named.** A partial that passes the check against the anchors of `(y, r_y)`
and `(sv, r_s)` is `y + c sv` on its `L` coordinates, or its opening differs from the honest one by
a `KernelHit`. -/
theorem wrong_partial_is_named (ck : CommitKey R) (L : Nat) (y ry sv rs z rz : Nat → R) (c : R)
    (h : SeatOk ck L (anchorOf ck y ry) (anchorOf ck sv rs) c z rz) :
    (∀ j, j < L → z j = add (y j) (mul c (sv j))) ∨
    KernelHit ck (fun k => sub (rz k) (add (ry k) (mul c (rs k)))) := by
  by_cases hall : ∀ k, k < ck.mr → sub (rz k) (add (ry k) (mul c (rs k))) = zero
  · refine Or.inl fun j hj => ?_
    have hr : ∀ k, k < ck.mr → rz k = add (ry k) (mul c (rs k)) :=
      fun k hk => eq_of_sub_eq_zero (hall k hk)
    have h2 : add (mulVec ck.mr ck.B1 rz j) (z j) =
        add (add (mulVec ck.mr ck.B1 ry j) (y j))
          (mul c (add (mulVec ck.mr ck.B1 rs j) (sv j))) := h.2 j hj
    rw [mulVec_congr ck.mr ck.B1 hr j, mulVec_lin] at h2
    apply add_left_cancel
      (a := add (mulVec ck.mr ck.B1 ry j) (mul c (mulVec ck.mr ck.B1 rs j)))
    rw [h2]
    field_alg
  · refine Or.inr ⟨?_, fun i hi => ?_⟩
    · obtain ⟨k, hk⟩ := Classical.not_forall.mp hall
      obtain ⟨hk1, hk2⟩ := Classical.not_imp.mp hk
      exact ⟨k, hk1, hk2⟩
    · have h1 : mulVec ck.mr ck.B0 rz i =
          add (mulVec ck.mr ck.B0 ry i) (mul c (mulVec ck.mr ck.B0 rs i)) := h.1 i hi
      rw [mulVec_sub, mulVec_lin, h1]
      field_alg

/-- A seat's submission: its point, its partial and the partial's opening. -/
structure Partial (R : Type) where
  x : R
  z : Nat → R
  rz : Nat → R

/-- The first seat whose partial fails its check. `anch x` are the public anchors of the seat at `x`:
of its nonce share and of its key share. -/
def firstBad (ck : CommitKey R) (L : Nat) (anch : R → Anchor R × Anchor R) (c : R) :
    List (Partial R) → Option R
  | [] => none
  | p :: ps =>
    if SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz then firstBad ck L anch c ps else some p.x

/-- The combiner: the seat to blame, or the combination of the partials. -/
def combine (ck : CommitKey R) (L : Nat) (anch : R → Anchor R × Anchor R) (inv : R → R) (c : R)
    (ps : List (Partial R)) : Except R (Nat → R) :=
  match firstBad ck L anch c ps with
  | some x => .error x
  | none => .ok fun j => lsum (ps.map fun p => mul (lagAt inv (ps.map fun p => p.x) zero p.x) (p.z j))

theorem firstBad_cons_pos {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R} {c : R}
    {p : Partial R} (ps : List (Partial R))
    (hp : SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz) :
    firstBad ck L anch c (p :: ps) = firstBad ck L anch c ps := by
  show (if SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz then firstBad ck L anch c ps
    else some p.x) = firstBad ck L anch c ps
  exact ite_eq_left hp

theorem firstBad_cons_neg {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R} {c : R}
    {p : Partial R} (ps : List (Partial R))
    (hp : ¬ SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz) :
    firstBad ck L anch c (p :: ps) = some p.x := by
  simp only [firstBad, hp, ↓reduceIte]

theorem firstBad_some {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R} {c x : R} :
    ∀ {ps : List (Partial R)}, firstBad ck L anch c ps = some x →
      ∃ p ∈ ps, p.x = x ∧ ¬ SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz
  | [], h => by
    have h' : (none : Option R) = some x := h
    cases h'
  | p :: ps, h => by
    by_cases hp : SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz
    · rw [firstBad_cons_pos ps hp] at h
      obtain ⟨p', hp', hx, hbad⟩ := firstBad_some h
      exact ⟨p', List.mem_cons_of_mem p hp', hx, hbad⟩
    · rw [firstBad_cons_neg ps hp] at h
      exact ⟨p, List.mem_cons_self, Option.some.inj h, hp⟩

theorem firstBad_none {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R} {c : R} :
    ∀ {ps : List (Partial R)}, firstBad ck L anch c ps = none →
      ∀ p ∈ ps, SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz
  | [], _ => fun _ hp => absurd hp List.not_mem_nil
  | p :: ps, h => by
    by_cases hp : SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz
    · rw [firstBad_cons_pos ps hp] at h
      intro p' hp'
      rcases List.mem_cons.mp hp' with e | hp''
      · rw [e]; exact hp
      · exact firstBad_none h p' hp''
    · rw [firstBad_cons_neg ps hp] at h
      cases h

theorem combine_of_some {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R}
    {inv : R → R} {c x : R} {ps : List (Partial R)} (hb : firstBad ck L anch c ps = some x) :
    combine ck L anch inv c ps = .error x := by
  unfold combine
  rw [hb]

theorem combine_of_none {ck : CommitKey R} {L : Nat} {anch : R → Anchor R × Anchor R}
    {inv : R → R} {c : R} {ps : List (Partial R)} (hb : firstBad ck L anch c ps = none) :
    combine ck L anch inv c ps =
      .ok fun j => lsum (ps.map fun p => mul (lagAt inv (ps.map fun p => p.x) zero p.x) (p.z j)) := by
  unfold combine
  rw [hb]

/-- **The combiner names a seat that failed.** -/
theorem combine_error_named (ck : CommitKey R) (L : Nat) (anch : R → Anchor R × Anchor R)
    (inv : R → R) (c : R) (ps : List (Partial R)) (x : R)
    (h : combine ck L anch inv c ps = .error x) :
    ∃ p ∈ ps, p.x = x ∧ ¬ SeatOk ck L (anch p.x).1 (anch p.x).2 c p.z p.rz := by
  cases hb : firstBad ck L anch c ps with
  | none =>
    rw [combine_of_none hb] at h
    cases h
  | some x' =>
    rw [combine_of_some hb] at h
    have hx : x' = x := Except.error.inj h
    rw [← hx]
    exact firstBad_some hb

/-- **When every partial passes, the combination is the signature**, or one seat's opening is a
`KernelHit`. The anchors are those of the dealt shares, opened by `ry x` and `rs x`; the seats'
points are `PointsOk` and at least as many as the threshold. -/
theorem combine_ok_verifies (ck : CommitKey R) (d : Deal R) (ry rs : R → Nat → R) (inv : R → R)
    (c : R) (ps : List (Partial R)) (z : Nat → R)
    (hS : PointsOk inv (ps.map fun p => p.x))
    (hf : d.f.length ≤ ps.length) (hg : d.g.length ≤ ps.length)
    (h : combine ck d.L (fun x => (anchorOf ck (d.nonce x) (ry x), anchorOf ck (d.share x) (rs x)))
      inv c ps = .ok z) :
    (∃ p ∈ ps, KernelHit ck (fun k => sub (p.rz k) (add (ry p.x k) (mul c (rs p.x k))))) ∨
    ((∀ j, j < d.L → z j = add (d.y j) (mul c (d.s j))) ∧
      ∀ r, recoverZ' d c z r = add (d.y' r) (mul c (d.e r))) := by
  by_cases hk : ∃ p ∈ ps, KernelHit ck (fun k => sub (p.rz k) (add (ry p.x k) (mul c (rs p.x k))))
  · exact Or.inl hk
  · refine Or.inr ?_
    cases hb : firstBad ck d.L
        (fun x => (anchorOf ck (d.nonce x) (ry x), anchorOf ck (d.share x) (rs x))) c ps with
    | some x' =>
      rw [combine_of_some hb] at h
      cases h
    | none =>
      rw [combine_of_none hb] at h
      have hz : (fun j => lsum (ps.map fun p =>
          mul (lagAt inv (ps.map fun p => p.x) zero p.x) (p.z j))) = z := Except.ok.inj h
      have hpart : ∀ p ∈ ps, ∀ j, j < d.L → p.z j = d.part c p.x j := by
        intro p hp
        rcases wrong_partial_is_named ck d.L (d.nonce p.x) (ry p.x) (d.share p.x) (rs p.x)
            p.z p.rz c (firstBad_none hb p hp) with hgood | hhit
        · exact hgood
        · exact absurd ⟨p, hp, hhit⟩ hk
      have hlen : (ps.map fun p => p.x).length = ps.length := List.length_map _
      have hzj : ∀ j, j < d.L → z j = add (d.y j) (mul c (d.s j)) := by
        intro j hj
        rw [← hz]
        have e1 : lsum (ps.map fun p => mul (lagAt inv (ps.map fun p => p.x) zero p.x) (p.z j)) =
            lsum (ps.map fun p =>
              mul (lagAt inv (ps.map fun p => p.x) zero p.x) (d.part c p.x j)) :=
          lsum_map_congr fun p hp => by rw [hpart p hp j hj]
        have e2 : lsum (ps.map fun p =>
              mul (lagAt inv (ps.map fun p => p.x) zero p.x) (d.part c p.x j)) =
            combineZ inv (ps.map fun p => p.x) (d.part c) j :=
          (lsum_map_map (fun p : Partial R => p.x)
            (fun x => mul (lagAt inv (ps.map fun p => p.x) zero x) (d.part c x j)) ps).symm
        show lsum (ps.map fun p => mul (lagAt inv (ps.map fun p => p.x) zero p.x) (p.z j)) = _
        rw [e1, e2]
        exact combine_partials d inv hS (by rw [hlen]; exact hf) (by rw [hlen]; exact hg) c j
      refine ⟨hzj, fun r => ?_⟩
      show sub (add (add (mulVec d.L d.A d.y r) (d.y' r))
          (mul c (add (mulVec d.L d.A d.s r) (d.e r)))) (mulVec d.L d.A z r) =
        add (d.y' r) (mul c (d.e r))
      rw [mulVec_congr d.L d.A hzj r, mulVec_lin]
      field_alg

/-- The anchors of a dealt committee: of each seat's nonce share and key share, opened by `ry x`
and `rs x`. -/
def dealAnchors (ck : CommitKey R) (d : Deal R) (ry rs : R → Nat → R) : R → Anchor R × Anchor R :=
  fun x => (anchorOf ck (d.nonce x) (ry x), anchorOf ck (d.share x) (rs x))

/-- What the seat at `x` sends when it follows the protocol. -/
def honestPartial (d : Deal R) (ry rs : R → Nat → R) (c x : R) : Partial R :=
  ⟨x, d.part c x, fun k => add (ry x k) (mul c (rs x k))⟩

theorem honest_firstBad_none (ck : CommitKey R) (d : Deal R) (ry rs : R → Nat → R) (c : R) :
    ∀ xs : List R,
      firstBad ck d.L (dealAnchors ck d ry rs) c (xs.map (honestPartial d ry rs c)) = none
  | [] => rfl
  | x :: xs =>
    (firstBad_cons_pos (anch := dealAnchors ck d ry rs) (p := honestPartial d ry rs c x)
      (xs.map (honestPartial d ry rs c))
      (honest_partial_passes ck d.L (d.nonce x) (ry x) (d.share x) (rs x) c)).trans
      (honest_firstBad_none ck d ry rs c xs)

omit [DecidableEq R] in
theorem honest_points (d : Deal R) (ry rs : R → Nat → R) (c : R) :
    ∀ xs : List R, ((xs.map (honestPartial d ry rs c)).map fun p => p.x) = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (honest_points d ry rs c xs)

/-- Honest partials are not refused. -/
theorem honest_combine_ok (ck : CommitKey R) (d : Deal R) (ry rs : R → Nat → R) (inv : R → R)
    (c : R) (xs : List R) :
    ∃ z, combine ck d.L (dealAnchors ck d ry rs) inv c (xs.map (honestPartial d ry rs c)) = .ok z :=
  ⟨_, combine_of_none (honest_firstBad_none ck d ry rs c xs)⟩

omit [DecidableEq R] in
/-- An honest partial's opening is the honest one: no `KernelHit`. -/
theorem honest_no_hit (ck : CommitKey R) (d : Deal R) (ry rs : R → Nat → R) (c x : R) :
    ¬ KernelHit ck (fun k => sub ((honestPartial d ry rs c x).rz k)
      (add (ry (honestPartial d ry rs c x).x k) (mul c (rs (honestPartial d ry rs c x).x k)))) := by
  intro h
  obtain ⟨k, _, hk⟩ := h.1
  exact hk (sub_self _)

end Seats

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.lagrange_zero PanZk.Zkvm.QuorumCert.cert_complete
  PanZk.Zkvm.QuorumCert.combine_same PanZk.Zkvm.QuorumCert.honest_partial_passes
  PanZk.Zkvm.QuorumCert.wrong_partial_is_named PanZk.Zkvm.QuorumCert.combine_error_named
  PanZk.Zkvm.QuorumCert.combine_ok_verifies PanZk.Zkvm.QuorumCert.honest_combine_ok
