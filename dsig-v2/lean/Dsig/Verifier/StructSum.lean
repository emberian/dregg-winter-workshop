import Dsig.Verifier.WordRowsBlocks
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Verifier.StructSum`: structured index sets, their unrolled lists and their closed forms

The receivers of the proof system evaluate public weights of the form
`Σ_{(c, a, b)} c · eq(r, a) · eq(ρ, b)` over a list of items: a constraint or row index `a`
weighted at the receiver's draw `r`, a table or word position `b` weighted at the point `ρ` its
sum-check ends at, and a coefficient `c`. The wiring weight (`WiringSpec.Wiring.weightAt`), the
word-row step weight (`WordRowsSpec.WordSys.weight`) and the gather of a linear claim
(`PointerLink.mle_gather`) are such sums. Each receiver was given its list unrolled and found the
structure of the list again by hand where it used one (`WiringSums.strideSum` for a strided
descriptor, `WordRowsBlocks.block_eq` for a uniform row block, the `band` prototype for runs of
records). This module states the structure once.

* `Term N`: a structured index set whose numbers have type `N`. `prog a da b db n` is the items
  `(a + k·da, b + k·db)` for `k < n`: two coordinates stepping together (one side of a copy run,
  a strided descriptor's instances), a single item for `n = 1`, a broadcast for `db = 0`.
  `scale c s` multiplies every coefficient by `c`, `union s t` is both lists, and
  `grid ma mb hi lo` is the product `(a_hi · 2^ma + a_lo, b_hi · 2^mb + b_lo)` of every item of
  `hi` with every item of `lo` (instances × ports, words × bits).
* `unroll : Term F Nat → List (Item F)` is the flat list a term stands for, the specification:
  what a receiver given the unrolled statement sums. `flatSum r ρ l` is that sum.
* `eval r ρ s` is the value in closed form. Each constructor's form has a decidable condition on
  the term and the points' lengths, and the general sum otherwise, so `eval` is total:
  * `grid`: when `lo`'s items fit below `2^ma` and `2^mb` (`bound`), or a point is no longer than
    its split, `eval hi` at the high coordinates times `eval lo` at the low ones;
  * `prog` with one side fixed and the other stepping by a power of two (a broadcast against an
    aligned progression): one `eq` and a range sum by two `eqPrefixSum`s, `O(log n)` products;
  * `prog` with one side stepping by one (a run of records whose two positions step together,
    `band`; a strided sum `strideSum`): the difference of two `evalAffineClusterSum`s, the carry
    automaton of `UniformRowBlockSound`.
* **`eval_eq`**: in characteristic two, `eval r ρ s = flatSum r ρ (unroll s)` for every term and
  every pair of points.

Per key against per slot. `Term` is a functor in its number type (`Term.mapN`): a `Shape F σ` is a
term whose numbers are functions of per-slot data `σ` (instance counts, bases, linked words) and
whose structure, strides, split widths and coefficients are the key's; `Shape.fill` gives the
term of a slot, and `eval_eq` holds of every fill; `eval_grid_sum` evaluates a part shared by
every slot once. `calls` counts what `eval` takes: `eq` evaluations, prefix runs, carry automata
and products, branch by branch on the same conditions. -/

namespace Dsig.Verifier.StructSum

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow eqPrefixSum
  eqPrefixSum_sound evalAffineClusterSum evalAffineClusterSum_sound)
open Dsig.Verifier.WiringSpec (sumList sumList_map_congr)
open Dsig.Verifier.WordRowsSpec (sumList_append sumList_flatMap sumList_range sumList_mul_left)

set_option autoImplicit false

/-! ## The language -/

/-- A structured index set over two coordinates, with numbers of type `N`. -/
inductive Term (F N : Type) where
  /-- Items `(a + k·da, b + k·db)` for `k < n`, coefficient one. -/
  | prog (a da b db n : N)
  /-- Every coefficient times `c`. -/
  | scale (c : F) (s : Term F N)
  /-- Both lists. -/
  | union (s t : Term F N)
  /-- Every item of `hi` with every item of `lo`: `(a_hi · 2^ma + a_lo, b_hi · 2^mb + b_lo)`,
  coefficient the product. -/
  | grid (ma mb : N) (hi lo : Term F N)

namespace Term

variable {F N M : Type}

/-- The same structure with every number mapped. -/
def mapN (f : N → M) : Term F N → Term F M
  | prog a da b db n => prog (f a) (f da) (f b) (f db) (f n)
  | scale c s => scale c (s.mapN f)
  | union s t => union (s.mapN f) (t.mapN f)
  | grid ma mb hi lo => grid (f ma) (f mb) (hi.mapN f) (lo.mapN f)

/-- The empty set. -/
def nil [Zero N] : Term F N := prog 0 0 0 0 0

/-- One item. -/
def point [Zero N] [One N] (a b : N) : Term F N := prog a 0 b 0 1

/-- The union of a list of terms. -/
def unions [Zero N] : List (Term F N) → Term F N
  | [] => nil
  | [s] => s
  | s :: ss => union s (unions ss)

end Term

/-- An item of an unrolled list: a coefficient, the index `a` and the position `b`. -/
structure Item (F : Type) where
  coef : F
  a : Nat
  b : Nat

section Sums

variable {F : Type} [LawfulCommRing F]

/-- An item's weight at `(r, ρ)`: `coef · eq(r, a) · eq(ρ, b)`. -/
def Item.weight (r ρ : List F) (x : Item F) : F := mul x.coef (mul (eqVec r x.a) (eqVec ρ x.b))

/-- The sum a receiver given the unrolled list computes. -/
def flatSum (r ρ : List F) (l : List (Item F)) : F := sumList (l.map (Item.weight r ρ))

/-- **The specification**: the flat list a term stands for. -/
def unroll : Term F Nat → List (Item F)
  | .prog a da b db n => (List.range n).map fun k => ⟨one, a + k * da, b + k * db⟩
  | .scale c s => (unroll s).map fun x => ⟨mul c x.coef, x.a, x.b⟩
  | .union s t => unroll s ++ unroll t
  | .grid ma mb hi lo => (unroll hi).flatMap fun h => (unroll lo).map fun l =>
      ⟨mul h.coef l.coef, h.a * 2 ^ ma + l.a, h.b * 2 ^ mb + l.b⟩

/-- Strict upper bounds of the two coordinates of a term's items, computed on the term. -/
def bound : Term F Nat → Nat × Nat
  | .prog a da b db n => if n = 0 then (0, 0) else (a + (n - 1) * da + 1, b + (n - 1) * db + 1)
  | .scale _ s => bound s
  | .union s t => (max (bound s).1 (bound t).1, max (bound s).2 (bound t).2)
  | .grid ma mb hi lo =>
    ((bound hi).1 * 2 ^ ma + (bound lo).1, (bound hi).2 * 2 ^ mb + (bound lo).2)

/-! ## The closed forms -/

/-- `Σ_{k < n} eq(z, c + k)` as a difference of prefix sums (`eqPrefixSum`, `O(|z|)` products
each), for `c + n ≤ 2^|z|`. -/
def rangeSum (z : List F) (c n : Nat) : F := sub (eqPrefixSum z (c + n)) (eqPrefixSum z c)

/-- `Σ_{k < n} eq(z, a + k) · eq(t, b + k·s)` for `a·s ≤ b`: the carry automaton
`evalAffineClusterSum` once for `a = 0`, else the difference of two, over `x < a + n` and `x < a`
from `d = b - a·s`. -/
def diagSum (z t : List F) (a b s n : Nat) : F :=
  if a = 0 then evalAffineClusterSum z b s n t else
  sub (evalAffineClusterSum z (b - a * s) s (a + n) t) (evalAffineClusterSum z (b - a * s) s a t)

/-- `Σ_{k < n} eq(r, a + k·2^m) · eq(ρ, b)`: the broadcast `eq(ρ, b)`, the low `m` bits of `a`,
and a range sum of the high ones. -/
def powSum (r ρ : List F) (a m b n : Nat) : F :=
  mul (eqVec ρ b) (mul (eqVec (r.take m) (a % 2 ^ m)) (rangeSum (r.drop m) (a / 2 ^ m) n))

/-- The general sum of a progression, one term per item. -/
def progSum (r ρ : List F) (a da b db n : Nat) : F :=
  sumTo (fun k => mul (eqVec r (a + k * da)) (eqVec ρ (b + k * db))) n

/-- The condition of `powSum`: `da = 2^m` and the high part of the range inside the cube. -/
def powOk (lr a da n : Nat) : Bool :=
  da == 2 ^ Nat.log2 da && decide (a / 2 ^ Nat.log2 da + n ≤ 2 ^ (lr - Nat.log2 da))

/-- The condition of `diagSum`: `a·s ≤ b`, the range inside `z`'s cube, `z` no longer than `t`. -/
def diagOk (lz lt a b s n : Nat) : Bool :=
  decide (a * s ≤ b) && decide (a + n ≤ 2 ^ lz) && decide (lz ≤ lt)

/-- A progression's value: the first form whose condition holds, else `progSum`. -/
def evalProg (r ρ : List F) (a da b db n : Nat) : F :=
  if n = 0 then zero
  else if db = 0 ∧ powOk r.length a da n then powSum r ρ a (Nat.log2 da) b n
  else if da = 0 ∧ powOk ρ.length b db n then powSum ρ r b (Nat.log2 db) a n
  else if da = 1 ∧ diagOk r.length ρ.length a b db n then diagSum r ρ a b db n
  else if db = 1 ∧ diagOk ρ.length r.length b a da n then diagSum ρ r b a da n
  else progSum r ρ a da b db n

/-- The condition of a grid's product form: `lo`'s items below `2^ma` and `2^mb`, or the point no
longer than its split. -/
def gridOk (lr lρ ma mb : Nat) (lo : Term F Nat) : Bool :=
  (decide ((bound lo).1 ≤ 2 ^ ma) || decide (lr ≤ ma)) &&
    (decide ((bound lo).2 ≤ 2 ^ mb) || decide (lρ ≤ mb))

/-- **The closed form** of a term at `(r, ρ)`. -/
def eval (r ρ : List F) : Term F Nat → F
  | .prog a da b db n => evalProg r ρ a da b db n
  | .scale c s => mul c (eval r ρ s)
  | .union s t => add (eval r ρ s) (eval r ρ t)
  | .grid ma mb hi lo =>
    if gridOk r.length ρ.length ma mb lo then mul (eval (r.drop ma) (ρ.drop mb) hi) (eval (r.take ma) (ρ.take mb) lo)
    else flatSum r ρ (unroll (.grid ma mb hi lo))

end Sums

/-! ## Lemmas -/

section Lemmas

variable {F : Type} [LawfulCommRing F]

/-- `eq(r, y·2^m + x)` splits at bit `m` when `x < 2^m`, or for every `x` when `r` has at most
`m` coordinates. -/
theorem eqVec_split_at (r : List F) (m x y : Nat) (h : x < 2 ^ m ∨ r.length ≤ m) :
    eqVec r (y * 2 ^ m + x) = mul (eqVec (r.take m) x) (eqVec (r.drop m) y) := by
  by_cases hm : r.length ≤ m
  · rw [List.take_of_length_le hm, List.drop_of_length_le hm]
    show _ = mul _ one
    rw [mul_one]
    obtain ⟨e, he⟩ : ∃ e, m = r.length + e := ⟨m - r.length, by omega⟩
    have := eqVec_add_pow r x (2 ^ e * y)
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← he] at this
    rw [show y * 2 ^ m + x = x + 2 ^ m * y by rw [Nat.mul_comm]; omega, this]
  · have hx : x < 2 ^ m := h.resolve_right hm
    have hlen : (r.take m).length = m := by rw [List.length_take]; omega
    conv => lhs; rw [← List.take_append_drop m r]
    rw [eqVec_append, hlen]
    have h1 := eqVec_add_pow (r.take m) x y
    rw [hlen] at h1
    rw [show y * 2 ^ m + x = x + 2 ^ m * y by rw [Nat.mul_comm]; omega, h1,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem sub_add_left (p q : F) : sub (add p q) p = q := by
  apply add_left_cancel (a := p)
  rw [add_sub_cancel_left]

theorem flatSum_nil (r ρ : List F) : flatSum r ρ [] = zero := rfl

theorem flatSum_append (r ρ : List F) (l₁ l₂ : List (Item F)) :
    flatSum r ρ (l₁ ++ l₂) = add (flatSum r ρ l₁) (flatSum r ρ l₂) := by
  unfold flatSum; rw [List.map_append, sumList_append]

theorem flatSum_scale (r ρ : List F) (c : F) (l : List (Item F)) :
    flatSum r ρ (l.map fun x => ⟨mul c x.coef, x.a, x.b⟩) = mul c (flatSum r ρ l) := by
  unfold flatSum
  rw [List.map_map, ← sumList_mul_left]
  apply sumList_map_congr
  intro x _
  simp only [Function.comp, Item.weight, mul_assoc]

theorem flatSum_prog (r ρ : List F) (a da b db n : Nat) :
    flatSum r ρ (unroll (.prog a da b db n)) = progSum r ρ a da b db n := by
  unfold flatSum unroll progSum
  rw [List.map_map, sumList_range]
  exact sumTo_congr _ fun k _ => by simp only [Function.comp, Item.weight, one_mul]

/-- Every item of a term lies below its `bound`. -/
theorem bound_spec : ∀ (s : Term F Nat), ∀ x ∈ unroll s, x.a < (bound s).1 ∧ x.b < (bound s).2
  | .prog a da b db n, x, hx => by
    simp only [unroll, List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hn : n ≠ 0 := by omega
    simp only [bound, hn, ↓reduceIte]
    have h1 := Nat.mul_le_mul_right da (show k ≤ n - 1 by omega)
    have h2 := Nat.mul_le_mul_right db (show k ≤ n - 1 by omega)
    exact ⟨by omega, by omega⟩
  | .scale c s, x, hx => by
    simp only [unroll, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact bound_spec s y hy
  | .union s t, x, hx => by
    simp only [unroll, List.mem_append] at hx
    simp only [bound]
    rcases hx with hx | hx
    · have := bound_spec s x hx; omega
    · have := bound_spec t x hx; omega
  | .grid ma mb hi lo, x, hx => by
    simp only [unroll, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨h, hh, l, hl, rfl⟩ := hx
    have h1 := bound_spec hi h hh
    have h2 := bound_spec lo l hl
    simp only [bound]
    have e1 := Nat.mul_le_mul_right (2 ^ ma) (show h.a + 1 ≤ (bound hi).1 by omega)
    have e2 := Nat.mul_le_mul_right (2 ^ mb) (show h.b + 1 ≤ (bound hi).2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at e1 e2
    generalize 2 ^ ma = A at *
    generalize 2 ^ mb = B at *
    exact ⟨by omega, by omega⟩

/-- The product of two flat sums over a grid. -/
theorem flatSum_grid (r ρ : List F) (ma mb : Nat) (H L : List (Item F))
    (hfit : ∀ l ∈ L, (l.a < 2 ^ ma ∨ r.length ≤ ma) ∧ (l.b < 2 ^ mb ∨ ρ.length ≤ mb)) :
    flatSum r ρ (H.flatMap fun h => L.map fun l =>
        (⟨mul h.coef l.coef, h.a * 2 ^ ma + l.a, h.b * 2 ^ mb + l.b⟩ : Item F)) =
      mul (flatSum (r.drop ma) (ρ.drop mb) H) (flatSum (r.take ma) (ρ.take mb) L) := by
  unfold flatSum
  rw [sumList_flatMap]
  have : ∀ h ∈ H, sumList ((L.map fun l =>
        (⟨mul h.coef l.coef, h.a * 2 ^ ma + l.a, h.b * 2 ^ mb + l.b⟩ : Item F)).map (Item.weight r ρ)) =
      mul (Item.weight (r.drop ma) (ρ.drop mb) h) (sumList (L.map (Item.weight (r.take ma) (ρ.take mb)))) := by
    intro h _
    rw [List.map_map, ← sumList_mul_left]
    apply sumList_map_congr
    intro l hl
    obtain ⟨fa, fb⟩ := hfit l hl
    simp only [Function.comp, Item.weight]
    rw [eqVec_split_at r ma l.a h.a fa, eqVec_split_at ρ mb l.b h.b fb]
    field_alg
  rw [sumList_map_congr _ _ _ this]
  clear this
  induction H with
  | nil => exact (zero_mul _).symm
  | cons h H ih =>
    simp only [List.map_cons, sumList]
    rw [ih, right_distrib]

/-- `Σ_{k < n} eq(z, c + k)` is the range sum. Who discharges the hypotheses: `h2` the field;
`hc` the term's condition (`powOk`). -/
theorem rangeSum_eq (h2 : Char2 F) (z : List F) (c n : Nat) (hc : c + n ≤ 2 ^ z.length) :
    rangeSum z c n = sumTo (fun k => eqVec z (c + k)) n := by
  unfold rangeSum
  rw [eqPrefixSum_sound h2 z (c + n) hc, eqPrefixSum_sound h2 z c (by omega), sumTo_add_len,
    sub_add_left]

theorem powSum_eq (h2 : Char2 F) (r ρ : List F) (a m b n : Nat)
    (hc : a / 2 ^ m + n ≤ 2 ^ (r.length - m)) :
    powSum r ρ a m b n = progSum r ρ a (2 ^ m) b 0 n := by
  unfold powSum progSum
  rw [rangeSum_eq h2 _ _ _ (by rw [List.length_drop]; exact hc), ← sumTo_mul_left, ← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  have hidx : a + k * 2 ^ m = (a / 2 ^ m + k) * 2 ^ m + a % 2 ^ m := by
    rw [Nat.add_mul]
    have := Nat.div_add_mod a (2 ^ m)
    rw [Nat.mul_comm (2 ^ m)] at this
    omega
  rw [hidx, eqVec_split_at r m _ _ (Or.inl (Nat.mod_lt _ (Nat.two_pow_pos m))), Nat.mul_zero,
    Nat.add_zero]
  field_alg

theorem diagSum_eq (z t : List F) (a b s n : Nat) (hab : a * s ≤ b) (hc : a + n ≤ 2 ^ z.length)
    (hzt : z.length ≤ t.length) :
    diagSum z t a b s n = sumTo (fun k => mul (eqVec z (a + k)) (eqVec t (b + k * s))) n := by
  unfold diagSum
  split
  · next ha =>
    subst ha
    rw [evalAffineClusterSum_sound z b s n t (by omega) hzt]
    exact sumTo_congr _ fun k _ => by rw [Nat.zero_add]
  rw [evalAffineClusterSum_sound z _ s (a + n) t hc hzt,
    evalAffineClusterSum_sound z _ s a t (by omega) hzt, sumTo_add_len, sub_add_left]
  apply sumTo_congr
  intro k _
  congr 2
  rw [Nat.add_mul]
  omega

theorem progSum_swap (r ρ : List F) (a da b db n : Nat) :
    progSum ρ r b db a da n = progSum r ρ a da b db n :=
  sumTo_congr _ fun _ _ => mul_comm _ _

theorem pow_log2 {d : Nat} (h : (d == 2 ^ Nat.log2 d) = true) : d = 2 ^ Nat.log2 d := by
  simpa using h

/-- **A progression's closed form is its sum.** -/
theorem evalProg_eq (h2 : Char2 F) (r ρ : List F) (a da b db n : Nat) :
    evalProg r ρ a da b db n = progSum r ρ a da b db n := by
  unfold evalProg
  split
  · next hn => subst hn; rfl
  split
  · next hp =>
    obtain ⟨hdb, hok⟩ := hp
    simp only [powOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hd, hc⟩ := hok
    rw [powSum_eq h2 r ρ a _ b n hc, ← pow_log2 hd, hdb]
  split
  · next hp =>
    obtain ⟨hda, hok⟩ := hp
    simp only [powOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hd, hc⟩ := hok
    rw [powSum_eq h2 ρ r b _ a n hc, ← pow_log2 hd, hda, progSum_swap]
  split
  · next hp =>
    obtain ⟨hda, hok⟩ := hp
    simp only [diagOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hc⟩, hzt⟩ := hok
    rw [diagSum_eq r ρ a b db n hab hc hzt, hda]
    exact sumTo_congr _ fun k _ => by rw [Nat.mul_one]
  split
  · next hp =>
    obtain ⟨hdb, hok⟩ := hp
    simp only [diagOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hc⟩, hzt⟩ := hok
    rw [diagSum_eq ρ r b a da n hab hc hzt, hdb, ← progSum_swap]
    exact sumTo_congr _ fun k _ => by rw [Nat.mul_one]
  · rfl

end Lemmas

/-! ## The theorem -/

section Main

variable {F : Type} [LawfulCommRing F]

/-- **The closed form of a structured index set is the sum over the list it stands for**, for
every term and every pair of points. Who discharges `h2`: the field (characteristic two, `BinExt`).
Nothing is required of the term: where a closed form's condition fails, `eval` takes the general
sum. -/
theorem eval_eq (h2 : Char2 F) : ∀ (s : Term F Nat) (r ρ : List F),
    eval r ρ s = flatSum r ρ (unroll s)
  | .prog a da b db n, r, ρ => by
    show evalProg r ρ a da b db n = _
    rw [evalProg_eq h2, flatSum_prog]
  | .scale c s, r, ρ => by
    show mul c (eval r ρ s) = flatSum r ρ ((unroll s).map _)
    rw [eval_eq h2 s r ρ, flatSum_scale]
  | .union s t, r, ρ => by
    show add (eval r ρ s) (eval r ρ t) = flatSum r ρ (unroll s ++ unroll t)
    rw [eval_eq h2 s r ρ, eval_eq h2 t r ρ, flatSum_append]
  | .grid ma mb hi lo, r, ρ => by
    show (if gridOk r.length ρ.length ma mb lo then _ else _) = _
    split
    · next hok =>
      simp only [gridOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      rw [eval_eq h2 hi, eval_eq h2 lo]
      exact (flatSum_grid r ρ ma mb (unroll hi) (unroll lo) fun l hl => by
        have := bound_spec lo l hl
        exact ⟨hok.1.imp (fun h => by omega) id, hok.2.imp (fun h => by omega) id⟩).symm
    · rfl

end Main

/-! ## Per key against per slot

A key fixes a term's structure, its strides, its split widths and its coefficients (templates,
ranks, port counts); a slot fixes counts, bases and linked words. A `Shape F σ` is a term whose
numbers are functions of the slot's data `σ`; `Shape.fill` is the slot's term, and `eval_eq`
holds of every fill. A part of a grid with no slot data (a template's ports, the bits of a word)
is a `Term F Nat`; `eval_grid_sum` evaluates it once for every slot that shares it. -/

section Split

variable {F : Type} [LawfulCommRing F]

/-- A term whose numbers are functions of per-slot data. -/
abbrev Shape (F σ : Type) := Term F (σ → Nat)

/-- The slot's term. -/
def Shape.fill {σ : Type} (s : Shape F σ) (x : σ) : Term F Nat := s.mapN fun e => e x

/-- **A shared low part is evaluated once.** For grids over one low part `lo` whose product form
applies, the sum over the slots' high parts is that sum at the high coordinates times `lo` at the
low ones. -/
theorem eval_grid_sum (ma mb : Nat) (lo : Term F Nat) (his : List (Term F Nat)) (r ρ : List F)
    (hok : gridOk r.length ρ.length ma mb lo = true) :
    sumList (his.map fun hi => eval r ρ (.grid ma mb hi lo)) =
      mul (sumList (his.map (eval (r.drop ma) (ρ.drop mb)))) (eval (r.take ma) (ρ.take mb) lo) := by
  induction his with
  | nil => exact (zero_mul _).symm
  | cons hi his ih =>
    simp only [List.map_cons, sumList]
    rw [ih, right_distrib]
    simp only [eval, hok, ↓reduceIte]

/-- What an evaluation takes: `eq` evaluations of a point (a product per coordinate), prefix runs
(`eqPrefixRun`, about two products per coordinate), carry automata (`evalAffineClusterSum`, about
200 products at the bank step's lengths by the `lv-wiring` measurement) and products outside them. -/
structure Calls where
  eqs : Nat := 0
  prefixes : Nat := 0
  automata : Nat := 0
  muls : Nat := 0
  deriving DecidableEq, Repr

instance : Add Calls := ⟨fun x y => ⟨x.eqs + y.eqs, x.prefixes + y.prefixes, x.automata + y.automata,
  x.muls + y.muls⟩⟩

/-- `evalProg`'s calls, branch by branch (the same conditions on the lengths). -/
def progCalls (lr lρ a da b db n : Nat) : Calls :=
  if n = 0 then {}
  else if db = 0 ∧ powOk lr a da n then ⟨2, 2, 0, 2⟩
  else if da = 0 ∧ powOk lρ b db n then ⟨2, 2, 0, 2⟩
  else if da = 1 ∧ diagOk lr lρ a b db n then ⟨0, 0, if a = 0 then 1 else 2, 0⟩
  else if db = 1 ∧ diagOk lρ lr b a da n then ⟨0, 0, if b = 0 then 1 else 2, 0⟩
  else ⟨2 * n, 0, 0, n⟩

/-- `eval`'s calls at points of lengths `lr` and `lρ`. -/
def calls (lr lρ : Nat) : Term F Nat → Calls
  | .prog a da b db n => progCalls lr lρ a da b db n
  | .scale _ s => calls lr lρ s + ⟨0, 0, 0, 1⟩
  | .union s t => calls lr lρ s + calls lr lρ t
  | .grid ma mb hi lo =>
    if gridOk lr lρ ma mb lo then calls (lr - ma) (lρ - mb) hi + calls (min lr ma) (min lρ mb) lo +
      ⟨0, 0, 0, 1⟩
    else ⟨2 * (unroll (F := F) (.grid ma mb hi lo)).length, 0, 0,
      2 * (unroll (F := F) (.grid ma mb hi lo)).length⟩

end Split

/-! ## A wiring block as items, and today's statement as a term

`WiringSpec` places each list of a key's wiring as a block of the constraint index: run `j`'s bit
`b` at `base + (b + 2^bv·j)`, weighted against its position and, for a copy, its destination.
`runItems` is that block as items, and `placed_items` proves its flat sum is the block's share of
`Wiring.weightAt` (`hiScale · contrib`), for every placed block of every key the receiver accepts.
`runsTerm` writes any list of runs as a term, one record at a time: the record's index and its
position's unit above, the run's bits below (`sideTerm`); `runsTerm_eval` is `eval` of it at a
placed block. Its `eval` takes the receiver's present form, per record, with the bit factor of a
run evaluated from its offset and length (the run table `A(off, len - 1)` of the compiled receiver
is that factor tabulated). -/

section Wiring

open Dsig.Verifier.WiringSpec (Wiring Run Placed runSum runVal sumIdx sumIdx_append sumIdx_congr
  contrib_runs place_facts vars_le_mu eqVec_block)

variable {F : Type} [LawfulCommRing F]

/-- One side of a run of `w` bits from position `p`, the run record `j` of a block at `base` with
`bv` bit variables: bit `b` at index `base + (b + 2^bv·j)`. -/
def sideItems (bv base j p w : Nat) : List (Item F) :=
  (List.range w).map fun b => ⟨one, base + (b + 2 ^ bv * j), p + b⟩

/-- The runs of a block from record `j` as items: each run's position side, then its destination
side for a copy (`WiringSpec.Wiring.constraints`, `cval`). -/
def runItems (bv base : Nat) : Nat → List Run → List (Item F)
  | _, [] => []
  | j, u :: us => sideItems bv base j u.pos u.width ++
      ((match u.dst with
        | some d => sideItems bv base j d u.width
        | none => []) ++ runItems bv base (j + 1) us)

theorem runItems_append (bv base : Nat) : ∀ (j : Nat) (l₁ l₂ : List Run),
    runItems (F := F) bv base j (l₁ ++ l₂) =
      runItems bv base j l₁ ++ runItems bv base (j + l₁.length) l₂
  | j, [], l₂ => rfl
  | j, u :: l₁, l₂ => by
    simp only [List.cons_append, runItems, List.append_assoc, runItems_append bv base (j + 1) l₁ l₂,
      List.length_cons]
    rw [show j + 1 + l₁.length = j + (l₁.length + 1) by omega]

theorem flatSum_sideItems (r ρ : List F) (bv kv base j p w : Nat) (hr : bv + kv ≤ r.length)
    (hal : 2 ^ (bv + kv) ∣ base) (hj : j < 2 ^ kv) (hw : w ≤ 2 ^ bv) :
    flatSum r ρ (sideItems bv base j p w) =
      mul (eqVec (r.drop (bv + kv)) (base / 2 ^ (bv + kv)))
        (mul (eqVec ((r.drop bv).take kv) j) (runSum (r.take bv) ρ p w)) := by
  unfold flatSum sideItems runSum
  rw [List.map_map, sumList_range, ← sumTo_mul_left, ← sumTo_mul_left]
  apply sumTo_congr
  intro b hb
  simp only [Function.comp, Item.weight, one_mul]
  rw [eqVec_block r bv kv base j b hr hal hj (by omega)]
  field_alg

theorem sumIdx_cons {α : Type} (u : α) (us : List α) (f : Nat → α → F) :
    sumIdx (u :: us) f = add (f 0 u) (sumIdx us fun k a => f (k + 1) a) := by
  rw [show u :: us = [u] ++ us from rfl, sumIdx_append]
  congr 1
  · show add zero (f 0 u) = f 0 u
    rw [zero_add]
  · exact sumIdx_congr _ _ _ fun k a _ => by rw [List.length_singleton, Nat.add_comm]

/-- The flat sum of a block's runs from record `j`: `hiScale` times the sum over the runs of
`eq(r_k, j + k) · runVal`. -/
theorem flatSum_runItems (r ρ : List F) (bv kv base : Nat) (hr : bv + kv ≤ r.length)
    (hal : 2 ^ (bv + kv) ∣ base) : ∀ (j : Nat) (us : List Run), j + us.length ≤ 2 ^ kv →
    (∀ u ∈ us, u.width ≤ 2 ^ bv) →
    flatSum r ρ (runItems bv base j us) = mul (eqVec (r.drop (bv + kv)) (base / 2 ^ (bv + kv)))
      (sumIdx us fun k u => mul (eqVec ((r.drop bv).take kv) (j + k)) (runVal (r.take bv) ρ u))
  | j, [], _, _ => (mul_zero _).symm
  | j, u :: us, hj, hw => by
    simp only [List.length_cons] at hj
    have ih := flatSum_runItems r ρ bv kv base hr hal (j + 1) us (by omega)
      (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have hu := hw u List.mem_cons_self
    have ih' : flatSum r ρ (runItems bv base (j + 1) us) =
        mul (eqVec (r.drop (bv + kv)) (base / 2 ^ (bv + kv)))
          (sumIdx us fun k u => mul (eqVec ((r.drop bv).take kv) (j + (k + 1))) (runVal (r.take bv) ρ u)) := by
      rw [ih]
      congr 1
      exact sumIdx_congr _ _ _ fun k a _ => by rw [show j + 1 + k = j + (k + 1) by omega]
    simp only [runItems, flatSum_append]
    rw [ih', flatSum_sideItems r ρ bv kv base j u.pos u.width hr hal (by omega) hu, sumIdx_cons]
    obtain ⟨pos, dst, width, value⟩ := u
    cases dst with
    | none =>
      simp only [runVal, Nat.add_zero, flatSum_nil]
      rw [zero_add, left_distrib]
    | some d =>
      simp only [runVal, Nat.add_zero]
      rw [flatSum_sideItems r ρ bv kv base j d width hr hal (by omega) hu]
      field_alg

/-- **A placed block's items sum to its share of the wiring weight.** For every key the receiver
accepts (`hok`: `validate_bounds` and the placement), every block it places and every draw `r` of
`μ` challenges (`hr`), the flat sum of the block's runs at `(r, ρ)` is `hiScale · contrib`, the
block's term of `Wiring.weightAt`. -/
theorem placed_items (W : Wiring) (hok : W.ok) (r ρ : List F) (hr : r.length = W.place.2)
    (P : Placed) (hP : P ∈ W.place.1) :
    flatSum r ρ (runItems P.bVars P.base 0 (W.runs P.kind)) =
      mul (P.hiScale r) (W.contrib P.kind (P.rk r) (P.rb r) ρ) := by
  obtain ⟨_, hal, hlen, hw, hbit⟩ := place_facts W hok P hP
  have hv := vars_le_mu W hok P hP
  have hvars : P.vars = P.bVars + P.kVars := rfl
  rw [flatSum_runItems r ρ P.bVars P.kVars P.base (by omega) (hvars ▸ hal) 0 _ (by omega) hw,
    contrib_runs W P.kind _ _ ρ (fun h => by rw [Placed.rb, hbit h, List.take_zero])]
  simp only [Placed.hiScale, Placed.rk, Placed.rb, hvars]
  congr 1
  exact sumIdx_congr _ _ _ fun k u _ => by rw [Nat.zero_add]

/-- One side of record `j` as a term, for a block at `cb · 2^bv`: the record's index and the unit
`p / 2^g` of its position above, the run's `w` bits from `p % 2^g` below. -/
def sideTerm (bv cb g j p w : Nat) : Term F Nat :=
  .grid bv g (.prog (cb + j) 0 (p / 2 ^ g) 0 1) (.prog 0 1 (p % 2 ^ g) 1 w)

/-- A block's runs from record `j` as a term, record by record. -/
def runsTerm (bv cb g : Nat) : Nat → List Run → Term F Nat
  | _, [] => Term.nil
  | j, u :: us => .union (sideTerm bv cb g j u.pos u.width)
      (.union (match u.dst with
        | some d => sideTerm bv cb g j d u.width
        | none => Term.nil) (runsTerm bv cb g (j + 1) us))

theorem flatSum_sideTerm (r ρ : List F) (bv cb g j p w : Nat) :
    flatSum r ρ (unroll (sideTerm bv cb g j p w)) = flatSum r ρ (sideItems bv (cb * 2 ^ bv) j p w) := by
  unfold sideTerm sideItems flatSum
  simp only [unroll, List.range_one, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_map]
  rw [sumList_range, sumList_range]
  apply sumTo_congr
  intro b _
  simp only [Function.comp, Item.weight, one_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
    Nat.mul_one]
  have e1 : (cb + j) * 2 ^ bv + b = cb * 2 ^ bv + (b + 2 ^ bv * j) := by
    rw [Nat.add_mul, Nat.mul_comm j]; omega
  have e2 : p / 2 ^ g * 2 ^ g + (p % 2 ^ g + b) = p + b := by
    have := Nat.div_add_mod p (2 ^ g); rw [Nat.mul_comm] at this; omega
  rw [e1, e2]

theorem flatSum_runsTerm (r ρ : List F) (bv cb g : Nat) : ∀ (j : Nat) (us : List Run),
    flatSum r ρ (unroll (runsTerm bv cb g j us)) = flatSum r ρ (runItems bv (cb * 2 ^ bv) j us)
  | j, [] => rfl
  | j, u :: us => by
    simp only [runsTerm, runItems, unroll, flatSum_append, flatSum_sideTerm,
      flatSum_runsTerm r ρ bv cb g (j + 1) us]
    congr 2
    cases u.dst with
    | none => rfl
    | some d => exact flatSum_sideTerm r ρ bv cb g j d u.width

/-- **Today's statement of a placed block as a term.** For every key the receiver accepts, every
placed block, every draw `r` of `μ` challenges and every unit `2^g`, `eval` of the block's runs
written record by record is the block's term of `Wiring.weightAt`. Who discharges the hypotheses:
`h2` the field; `hok` and `hr` as in `placed_items`. -/
theorem runsTerm_eval (h2 : Char2 F) (W : Wiring) (hok : W.ok) (r ρ : List F)
    (hr : r.length = W.place.2) (P : Placed) (hP : P ∈ W.place.1) (g : Nat) :
    eval r ρ (runsTerm P.bVars (P.base / 2 ^ P.bVars) g 0 (W.runs P.kind)) =
      mul (P.hiScale r) (W.contrib P.kind (P.rk r) (P.rb r) ρ) := by
  have hal := (place_facts W hok P hP).2.1
  have hb : 2 ^ P.bVars ∣ P.base :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right P.bVars P.kVars)) hal
  rw [eval_eq h2, flatSum_runsTerm, Nat.div_mul_cancel hb, placed_items W hok r ρ hr P hP]

end Wiring

end Dsig.Verifier.StructSum

#assert_std_axioms Dsig.Verifier.StructSum.eval_eq Dsig.Verifier.StructSum.bound_spec
  Dsig.Verifier.StructSum.eval_grid_sum Dsig.Verifier.StructSum.placed_items
  Dsig.Verifier.StructSum.runsTerm_eval
