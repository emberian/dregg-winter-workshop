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
  * `prog` with one side stepping by one and the other by `2^e · s`, `e > 0`: the other side's
    low `e` coordinates are one `eq` and the rest is the progression of stride `s` above them
    (`progSum_split`; `WiringC.strideSum` factors a stride's low zero bits the same way);
  * `prog` with both sides stepping by one and one side of at most six coordinates (`bandSum`,
    `WiringC.band`): per group of `2^K` positions it meets (at most two), the difference of two
    diagonal prefix sums `diagPre` times one `eq` of the high coordinates. `diagPre` is a table a
    receiver builds once per point; `WiringC`'s run table and its two diagonal tables are its
    instances at the bank step, so a run's bit factor and a stretch's diagonal are both bands;
  * `prog` with one side stepping by one otherwise (a strided sum `strideSum`): the difference of
    two `evalAffineClusterSum`s, the carry automaton of `UniformRowBlockSound`, unless the stride
    is wide against the count (`autoOk`, `WiringC.strideSum`'s rule).
* **`eval_eq`**: in characteristic two, `eval r ρ s = flatSum r ρ (unroll s)` for every term and
  every pair of points.

Per key against per slot. `Term` is a functor in its number type (`Term.mapN`): a `Shape F σ` is a
term whose numbers are functions of per-slot data `σ` (instance counts, bases, linked words) and
whose structure, strides, split widths and coefficients are the key's; `Shape.fill` gives the
term of a slot, and `eval_eq` holds of every fill; `eval_grid_sum` evaluates a part shared by
every slot once. `calls` counts what `eval` takes: `eq` evaluations, prefix runs, carry automata
and their cells, table reads and products, branch by branch on the same conditions.

Instances, each through `eval_eq`: a placed wiring block's runs (`placed_items`, `runsTerm_eval`:
today's statement as a term); one call-block family's port copies, today's records (`fam_before`)
and an `(instance, port)` layout (`fam_after`, a proposal); a uniform row block over its codes,
grouped by power-of-two stride so a group takes one instance sum (`blockTerm_eval`,
`blockTerm_weightAt`, `groupTerm_eval`). -/

namespace Dsig.Verifier.StructSum

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow eqPrefixSum
  eqPrefixSum_sound evalAffineClusterSum evalAffineClusterSum_sound sumTo_comm_local)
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
    (((bound hi).1 - 1) * 2 ^ ma + (bound lo).1, ((bound hi).2 - 1) * 2 ^ mb + (bound lo).2)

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

/-- The exponent of two in `s` (zero for zero). -/
def twoAdic : Nat → Nat
  | 0 => 0
  | s + 1 => if (s + 1) % 2 = 0 then twoAdic ((s + 1) / 2) + 1 else 0
decreasing_by omega

/-- The longest side a band reads from a table: a table of `K` coordinates against `K` has
`2^K · (2^K + 1)` entries (4,160 at six). -/
def bandMax : Nat := 6

/-- `Σ_{y < m} eq(z, y) · eq(tl, (y + d) mod 2^|z|)`: a diagonal prefix sum of `z` against the low
coordinates `tl` of the other side. A receiver tabulates it once per point for every `d < 2^|z|`
and `m ≤ 2^|z|`: `WiringC`'s run table is this table of the six bit coordinates of the constraint
index against the six of the position, and its two diagonal tables are those of the six record
coordinates against the 64- and 32-bit unit coordinates. -/
def diagPre (z tl : List F) (d m : Nat) : F :=
  sumTo (fun y => mul (eqVec z y) (eqVec tl ((y + d) % 2 ^ z.length))) m

/-- How many of `n` positions from `b` lie in the group of `2^K` of `b`. -/
def bandFirst (K b n : Nat) : Nat := min n (2 ^ K - b % 2 ^ K)

/-- `Σ_{k < n} eq(z, a + k) · eq(t, b + k)` for `a + n ≤ 2^|z|` (`WiringC.band`): the positions
meet at most two groups of `2^|z|`; per group the difference of two diagonal prefix sums at the
offset `d = (b - a) mod 2^|z|` times one `eq` of `t`'s high coordinates. -/
def bandSum (z t : List F) (a b n : Nat) : F :=
  let P := 2 ^ z.length
  let tl := t.take z.length
  let th := t.drop z.length
  let d := (b % P + P - a) % P
  let n1 := bandFirst z.length b n
  add (mul (eqVec th (b / P)) (sub (diagPre z tl d (a + n1)) (diagPre z tl d a)))
    (if n1 < n then mul (eqVec th (b / P + 1)) (sub (diagPre z tl d (a + n)) (diagPre z tl d (a + n1)))
     else zero)

/-- The condition of `bandSum`: the side `z` short enough to tabulate and the range inside its
cube. -/
def bandOk (lz a n : Nat) : Bool := decide (lz ≤ bandMax) && decide (a + n ≤ 2 ^ lz)

/-- Whether the carry automaton of a stride `s` (`s + 2` cells a bit) is worth running over `n`
  items: not when `s` passes both 256 and `n / 4` (`WiringC.strideSum`'s rule). -/
def autoOk (s n : Nat) : Bool := !(decide (256 < s) && decide (n / 4 < s))

/-- A progression's value with no factor of two left to split: the first form whose condition
holds, else `progSum`. -/
def evalOdd (r ρ : List F) (a da b db n : Nat) : F :=
  if n = 0 then zero
  else if db = 0 ∧ powOk r.length a da n then powSum r ρ a (Nat.log2 da) b n
  else if da = 0 ∧ powOk ρ.length b db n then powSum ρ r b (Nat.log2 db) a n
  else if da = 1 ∧ db = 1 ∧ bandOk r.length a n then bandSum r ρ a b n
  else if da = 1 ∧ db = 1 ∧ bandOk ρ.length b n then bandSum ρ r b a n
  else if da = 1 ∧ diagOk r.length ρ.length a b db n ∧ autoOk db n then diagSum r ρ a b db n
  else if db = 1 ∧ diagOk ρ.length r.length b a da n ∧ autoOk da n then diagSum ρ r b a da n
  else progSum r ρ a da b db n

/-- A progression's value. When one side steps by one and the other by `2^e · s`, `e > 0`, the
other side's low `e` coordinates are one `eq` (its position's low bits never change) and the rest
is a progression of stride `s` on the high ones (`WiringC.strideSum` factors the stride's low zero
bits the same way); otherwise `evalOdd`. -/
def evalProg (r ρ : List F) (a da b db n : Nat) : F :=
  if n = 0 then zero
  else if da = 1 ∧ 0 < twoAdic db then
    mul (eqVec (ρ.take (twoAdic db)) (b % 2 ^ twoAdic db))
      (evalOdd r (ρ.drop (twoAdic db)) a 1 (b / 2 ^ twoAdic db) (db / 2 ^ twoAdic db) n)
  else if db = 1 ∧ 0 < twoAdic da then
    mul (eqVec (r.take (twoAdic da)) (a % 2 ^ twoAdic da))
      (evalOdd (r.drop (twoAdic da)) ρ (a / 2 ^ twoAdic da) (da / 2 ^ twoAdic da) b 1 n)
  else evalOdd r ρ a da b db n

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
    have e1 := Nat.mul_le_mul_right (2 ^ ma) (show h.a ≤ (bound hi).1 - 1 by omega)
    have e2 := Nat.mul_le_mul_right (2 ^ mb) (show h.b ≤ (bound hi).2 - 1 by omega)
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

theorem diagPre_sub (z tl : List F) (d c m : Nat) :
    sub (diagPre z tl d (c + m)) (diagPre z tl d c) =
      sumTo (fun k => mul (eqVec z (c + k)) (eqVec tl ((c + k + d) % 2 ^ z.length))) m := by
  unfold diagPre
  rw [sumTo_add_len, sub_add_left]

/-- **A band is its sum.** Who discharges `hc`: the term's condition (`bandOk`). -/
theorem bandSum_eq (z t : List F) (a b n : Nat) (hc : a + n ≤ 2 ^ z.length) :
    bandSum z t a b n = progSum z t a 1 b 1 n := by
  have hP : 0 < 2 ^ z.length := Nat.two_pow_pos _
  have hb := Nat.div_add_mod b (2 ^ z.length)
  have hr := Nat.mod_lt b hP
  unfold bandSum progSum bandFirst
  simp only []
  generalize hd : (b % 2 ^ z.length + 2 ^ z.length - a) % 2 ^ z.length = d
  have hmod : ∀ k, (a + k + d) % 2 ^ z.length = (b % 2 ^ z.length + k) % 2 ^ z.length := by
    intro k
    rw [← hd, Nat.add_mod_mod,
      show a + k + (b % 2 ^ z.length + 2 ^ z.length - a) = b % 2 ^ z.length + k + 2 ^ z.length by omega,
      Nat.add_mod_right]
  generalize b / 2 ^ z.length = q at hb
  generalize b % 2 ^ z.length = r at hb hr hmod
  subst hb
  generalize hn1 : min n (2 ^ z.length - r) = n1
  have hn1n : n1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = n1 + m := ⟨n - n1, by omega⟩
  rw [sumTo_add_len, show a + (n1 + m) = a + n1 + m by omega]
  congr 1
  · rw [diagPre_sub, ← sumTo_mul_left]
    apply sumTo_congr
    intro k hk
    have hk' : r + k < 2 ^ z.length := by omega
    rw [show 2 ^ z.length * q + r + k * 1 = q * 2 ^ z.length + (r + k) by
        rw [Nat.mul_comm]; omega,
      eqVec_split_at t z.length (r + k) q (Or.inl hk'), hmod, Nat.mod_eq_of_lt hk', Nat.mul_one]
    field_alg
  · split
    · next hlt =>
      have he : n1 = 2 ^ z.length - r := by omega
      rw [diagPre_sub, ← sumTo_mul_left]
      apply sumTo_congr
      intro l hl
      have hl' : l < 2 ^ z.length := by omega
      rw [show 2 ^ z.length * q + r + (n1 + l) * 1 = (q + 1) * 2 ^ z.length + l by
          rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega,
        eqVec_split_at t z.length l (q + 1) (Or.inl hl'),
        show a + n1 + l = a + (n1 + l) by omega, hmod,
        show r + (n1 + l) = l + 2 ^ z.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hl',
        Nat.mul_one]
      field_alg
    · next hge =>
      rw [show m = 0 by omega]
      rfl

theorem twoAdic_dvd : ∀ s, 2 ^ twoAdic s ∣ s
  | 0 => by simp [twoAdic]
  | s + 1 => by
    unfold twoAdic
    split
    · next h =>
      obtain ⟨c, hc⟩ := twoAdic_dvd ((s + 1) / 2)
      refine ⟨c, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 c, ← Nat.mul_assoc, ← hc]
      omega
    · simp
decreasing_by omega

/-- A side's stride with a factor `2^e`: the side's low `e` coordinates are one `eq`. -/
theorem progSum_split (r ρ : List F) (a da b db e n : Nat) (h : 2 ^ e ∣ db) :
    progSum r ρ a da b db n =
      mul (eqVec (ρ.take e) (b % 2 ^ e)) (progSum r (ρ.drop e) a da (b / 2 ^ e) (db / 2 ^ e) n) := by
  unfold progSum
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  obtain ⟨c, rfl⟩ := h
  have hidx : b + k * (2 ^ e * c) = (b / 2 ^ e + k * c) * 2 ^ e + b % 2 ^ e := by
    have := Nat.div_add_mod b (2 ^ e)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm c, Nat.mul_comm (b / 2 ^ e)]
    omega
  rw [Nat.mul_div_cancel_left c (Nat.two_pow_pos e), hidx,
    eqVec_split_at ρ e _ _ (Or.inl (Nat.mod_lt _ (Nat.two_pow_pos e)))]
  field_alg

/-- **A progression's closed form with no factor split is its sum.** -/
theorem evalOdd_eq (h2 : Char2 F) (r ρ : List F) (a da b db n : Nat) :
    evalOdd r ρ a da b db n = progSum r ρ a da b db n := by
  unfold evalOdd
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
    obtain ⟨hda, hdb, hok⟩ := hp
    simp only [bandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [bandSum_eq r ρ a b n hok.2, hda, hdb]
  split
  · next hp =>
    obtain ⟨hda, hdb, hok⟩ := hp
    simp only [bandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [bandSum_eq ρ r b a n hok.2, hda, hdb, progSum_swap]
  split
  · next hp =>
    obtain ⟨hda, hok, _⟩ := hp
    simp only [diagOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hc⟩, hzt⟩ := hok
    rw [diagSum_eq r ρ a b db n hab hc hzt, hda]
    exact sumTo_congr _ fun k _ => by rw [Nat.mul_one]
  split
  · next hp =>
    obtain ⟨hdb, hok, _⟩ := hp
    simp only [diagOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hab, hc⟩, hzt⟩ := hok
    rw [diagSum_eq ρ r b a da n hab hc hzt, hdb, ← progSum_swap]
    exact sumTo_congr _ fun k _ => by rw [Nat.mul_one]
  · rfl

/-- **A progression's closed form is its sum.** -/
theorem evalProg_eq (h2 : Char2 F) (r ρ : List F) (a da b db n : Nat) :
    evalProg r ρ a da b db n = progSum r ρ a da b db n := by
  unfold evalProg
  split
  · next hn => subst hn; rfl
  split
  · next hp =>
    obtain ⟨hda, _⟩ := hp
    rw [evalOdd_eq h2, hda, ← progSum_split r ρ a 1 b db _ n (twoAdic_dvd db)]
  split
  · next hp =>
    obtain ⟨hdb, _⟩ := hp
    rw [evalOdd_eq h2, hdb, ← progSum_swap, ← progSum_split ρ r b 1 a da _ n (twoAdic_dvd da),
      progSum_swap]
  · exact evalOdd_eq h2 r ρ a da b db n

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

/-- What an evaluation takes: `eq` evaluations of a point (a product per coordinate at a general
point, a table read at a block's focus), prefix runs (`eqPrefixRun`, about two products per
coordinate), carry automata (`evalAffineClusterSum`) with their cells (`(s + 2)` cells a bit for a
stride `s`, about eight products a cell: four weights per cell and class), reads of diagonal
prefix tables (`diagPre`, two per group of a band; the tables are built once per point, at most
4,160 products each, and a bank step's weight reads four) and products outside them. -/
structure Calls where
  eqs : Nat := 0
  prefixes : Nat := 0
  automata : Nat := 0
  cells : Nat := 0
  lookups : Nat := 0
  muls : Nat := 0
  deriving DecidableEq, Repr

instance : Add Calls := ⟨fun x y => ⟨x.eqs + y.eqs, x.prefixes + y.prefixes, x.automata + y.automata,
  x.cells + y.cells, x.lookups + y.lookups, x.muls + y.muls⟩⟩

/-- `bandSum`'s calls for `z` of `lz` coordinates and `t` of `lt`: per group, two table reads, and
when `t` has coordinates past `z`'s, one `eq` of them and one product. -/
def bandCalls (lz lt b n : Nat) : Calls :=
  let g := if bandFirst lz b n < n then 2 else 1
  { lookups := 2 * g, eqs := if lt ≤ lz then 0 else g, muls := if lt ≤ lz then 0 else g }

/-- `diagSum`'s calls: one automaton from zero, else two, over `lz` bits with `s + 2` cells. -/
def diagCalls (lz a s : Nat) : Calls :=
  let k := if a = 0 then 1 else 2
  { automata := k, cells := k * (s + 2) * lz }

/-- `evalOdd`'s calls, branch by branch (the same conditions on the lengths). -/
def oddCalls (lr lρ a da b db n : Nat) : Calls :=
  if n = 0 then {}
  else if db = 0 ∧ powOk lr a da n then { eqs := 2, prefixes := 2, muls := 2 }
  else if da = 0 ∧ powOk lρ b db n then { eqs := 2, prefixes := 2, muls := 2 }
  else if da = 1 ∧ db = 1 ∧ bandOk lr a n then bandCalls lr lρ b n
  else if da = 1 ∧ db = 1 ∧ bandOk lρ b n then bandCalls lρ lr a n
  else if da = 1 ∧ diagOk lr lρ a b db n ∧ autoOk db n then diagCalls lr a db
  else if db = 1 ∧ diagOk lρ lr b a da n ∧ autoOk da n then diagCalls lρ b da
  else { eqs := 2 * n, muls := n }

/-- `evalProg`'s calls. -/
def progCalls (lr lρ a da b db n : Nat) : Calls :=
  if n = 0 then {}
  else if da = 1 ∧ 0 < twoAdic db then
    { eqs := 1, muls := 1 } +
      oddCalls lr (lρ - twoAdic db) a 1 (b / 2 ^ twoAdic db) (db / 2 ^ twoAdic db) n
  else if db = 1 ∧ 0 < twoAdic da then
    { eqs := 1, muls := 1 } +
      oddCalls (lr - twoAdic da) lρ (a / 2 ^ twoAdic da) (da / 2 ^ twoAdic da) b 1 n
  else oddCalls lr lρ a da b db n

/-- `eval`'s calls at points of lengths `lr` and `lρ`. -/
def calls (lr lρ : Nat) : Term F Nat → Calls
  | .prog a da b db n => progCalls lr lρ a da b db n
  | .scale _ s => calls lr lρ s + { muls := 1 }
  | .union s t => calls lr lρ s + calls lr lρ t
  | .grid ma mb hi lo =>
    if gridOk lr lρ ma mb lo then calls (lr - ma) (lρ - mb) hi + calls (min lr ma) (min lρ mb) lo +
      { muls := 1 }
    else
      let k := (unroll (F := F) (.grid ma mb hi lo)).length
      { eqs := 2 * k, muls := 2 * k }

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

/-! ## Sums over unrolled terms -/

section UnrollSums

variable {F : Type} [LawfulCommRing F]

theorem unroll_unions : ∀ (L : List (Term F Nat)), unroll (Term.unions L) = L.flatMap unroll
  | [] => rfl
  | [s] => by simp [Term.unions]
  | s :: t :: ss => by
    show unroll s ++ unroll (Term.unions (t :: ss)) = _
    rw [unroll_unions (t :: ss)]
    simp only [List.flatMap_cons]

theorem sumList_unroll_prog (φ : Item F → F) (a da b db n : Nat) :
    sumList ((unroll (.prog a da b db n)).map φ) = sumTo (fun k => φ ⟨one, a + k * da, b + k * db⟩) n := by
  simp only [unroll, List.map_map]
  rw [sumList_range]
  rfl

theorem sumList_unroll_grid (φ : Item F → F) (ma mb : Nat) (hi lo : Term F Nat) :
    sumList ((unroll (.grid ma mb hi lo)).map φ) = sumList ((unroll hi).map fun h =>
      sumList ((unroll lo).map fun l => φ ⟨mul h.coef l.coef, h.a * 2 ^ ma + l.a, h.b * 2 ^ mb + l.b⟩)) := by
  simp only [unroll]
  rw [sumList_flatMap]
  simp only [List.map_map]
  rfl

theorem sumList_unroll_union (φ : Item F → F) (s t : Term F Nat) :
    sumList ((unroll (.union s t)).map φ) = add (sumList ((unroll s).map φ)) (sumList ((unroll t).map φ)) := by
  simp only [unroll, List.map_append, sumList_append]

theorem sumList_unroll_unions (φ : Item F → F) (L : List (Term F Nat)) :
    sumList ((unroll (Term.unions L)).map φ) = sumList (L.map fun s => sumList ((unroll s).map φ)) := by
  rw [unroll_unions, sumList_flatMap]

theorem sumList_map_range {α : Type} (n : Nat) (g : Nat → α) (φ : α → F) :
    sumList (((List.range n).map g).map φ) = sumTo (fun k => φ (g k)) n := by
  rw [List.map_map, sumList_range]; rfl

end UnrollSums

/-! ## Instance: the port copies of one template group of a call block

`dsig_slab::slab_circuit::lower_arx` equates every port of every instance of a call block's
family with its slot word: for a family of fewer than 64 instances in one part of the
coprocessor, one run per instance and port, in that order, appended to the key's word copies
(64-bit runs, `arx2` with adjacent halves) or subword copies (`arx`, `w`-bit runs at a 32-bit
slot pitch). `Fam` is such a family: instance `i`'s port `p` copies `w` bits from witness unit
`off_p + i·stride_p` (units of `2^gs` bits) to slot unit `d0 + i·2^pq + p` (units of `2^gd`
bits; the ports of an instance are consecutive slot words and an instance's slot is a power of
two, `ArxCo::word_position`). `Fam.runs` is the list of runs, instance-major; that `lower_arx`
appends exactly this list is the Rust's, read from its source.

* Before: the runs are records `j0 .. j0 + n·P` of a block (`P` ports), record `j0 + i·P + p` for
  instance `i`, port `p`. `fam_before` states their flat sum; with `runItems_append` and
  `placed_items` it is the family's share of `Wiring.weightAt`, and `runsTerm` over them is the
  term whose `eval` is today's, one record at a time.
* After (a proposal, not made): the constraint index laid out as `(instance, port)`, port `p` of
  instance `i` at record `p + 2^pv·i` of a block at `c · 2^(6 + pv + iv)`. `famAfter` is the term:
  per port, the instances' witness side is one progression (a range sum for a broadcast port, one
  carry automaton otherwise) against `eq(r_port, p)`; the slot side of the whole family is one
  grid of the instances' diagonal and the ports' diagonal. `fam_after`: its `eval` is the flat
  sum of the proposed layout's items. -/

section Family

open Dsig.Verifier.WiringSpec (Run copyRun)

/-- One template group's family of a call block whose ports are copies of `w` bits. -/
structure Fam where
  /-- Instances. -/
  n : Nat
  /-- Bits a port copies. -/
  w : Nat
  /-- The witness side's unit, `2^gs` bits. -/
  gs : Nat
  /-- The slot side's unit, `2^gd` bits. -/
  gd : Nat
  /-- Per port `(off, stride)`: instance `i` reads witness unit `off + i·stride`. -/
  ports : List (Nat × Nat)
  /-- Instance `0`'s port `0` slot unit. -/
  d0 : Nat
  /-- An instance's slot is `2^pq` slot units. -/
  pq : Nat
  deriving DecidableEq, Repr

def Fam.off (f : Fam) (p : Nat) : Nat := (f.ports.getD p (0, 0)).1
def Fam.stride (f : Fam) (p : Nat) : Nat := (f.ports.getD p (0, 0)).2

/-- The bit position instance `i`'s port `p` copies from. -/
def Fam.src (f : Fam) (i p : Nat) : Nat := (f.off p + i * f.stride p) * 2 ^ f.gs

/-- The bit position it copies to. -/
def Fam.dst (f : Fam) (i p : Nat) : Nat := (f.d0 + i * 2 ^ f.pq + p) * 2 ^ f.gd

/-- The family's runs, instance by instance, port by port. -/
def Fam.runs (f : Fam) : List Run :=
  (List.range f.n).flatMap fun i => (List.range f.ports.length).map fun p => copyRun (f.src i p) (f.dst i p) f.w

variable {F : Type} [LawfulCommRing F]

/-- Port `p` of instance `i` as record `j` of a block at `base` with six bit variables: both sides. -/
def copyAt (f : Fam) (base j i p : Nat) : List (Item F) :=
  sideItems 6 base j (f.src i p) f.w ++ sideItems 6 base j (f.dst i p) f.w

/-- Today's records: port `p` of instance `i` at record `j0 + i·P + p`. -/
def beforeSum (r ρ : List F) (f : Fam) (base j0 : Nat) : F :=
  sumTo (fun i => sumTo (fun p => flatSum r ρ (copyAt f base (j0 + i * f.ports.length + p) i p))
    f.ports.length) f.n

/-- The proposed records: port `p` of instance `i` at record `p + 2^pv·i`. -/
def afterSum (r ρ : List F) (f : Fam) (base pv : Nat) : F :=
  sumTo (fun i => sumTo (fun p => flatSum r ρ (copyAt f base (p + 2 ^ pv * i) i p))
    f.ports.length) f.n

theorem flatSum_runItems_ports (r ρ : List F) (f : Fam) (base i : Nat) : ∀ (P j : Nat),
    flatSum r ρ (runItems 6 base j ((List.range P).map fun p => copyRun (f.src i p) (f.dst i p) f.w)) =
      sumTo (fun p => flatSum r ρ (copyAt f base (j + p) i p)) P
  | 0, j => rfl
  | P + 1, j => by
    rw [List.range_succ, List.map_append, runItems_append, flatSum_append,
      flatSum_runItems_ports r ρ f base i P j, List.length_map, List.length_range]
    show _ = add _ _
    congr 1
    simp only [List.map_cons, List.map_nil, runItems, copyRun, copyAt, flatSum_append, flatSum_nil,
      add_zero]

theorem length_ports_runs (f : Fam) (i : Nat) :
    ((List.range f.ports.length).map fun p => copyRun (f.src i p) (f.dst i p) f.w).length =
      f.ports.length := by
  simp

theorem flatSum_runItems_fam (r ρ : List F) (f : Fam) (base j0 : Nat) : ∀ (n : Nat),
    flatSum r ρ (runItems 6 base j0 ((List.range n).flatMap fun i =>
        (List.range f.ports.length).map fun p => copyRun (f.src i p) (f.dst i p) f.w)) =
      sumTo (fun i => sumTo (fun p => flatSum r ρ (copyAt f base (j0 + i * f.ports.length + p) i p))
        f.ports.length) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, runItems_append, flatSum_append,
      flatSum_runItems_fam r ρ f base j0 n, List.flatMap_singleton, flatSum_runItems_ports]
    have hlen : ((List.range n).flatMap fun i =>
        (List.range f.ports.length).map fun p => copyRun (f.src i p) (f.dst i p) f.w).length =
        n * f.ports.length := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
          length_ports_runs, Nat.succ_mul]
    rw [hlen]
    rfl

/-- **Today's records of a family.** The flat sum of the family's runs as records from `j0` is
`beforeSum`. With `runItems_append` and `placed_items`, it is the family's share of
`Wiring.weightAt` when the key's word or subword copies hold `Fam.runs` from record `j0`. -/
theorem fam_before (r ρ : List F) (f : Fam) (base j0 : Nat) :
    flatSum r ρ (runItems 6 base j0 f.runs) = beforeSum r ρ f base j0 :=
  flatSum_runItems_fam r ρ f base j0 f.n

/-- The proposed layout's term: per port the instances' witness side, the family's slot side as
one grid, each over the bits of a run, in the block at `c · 2^(6 + pv + iv)`. `wv` is where the
block selector splits the position (the table's word variables). -/
def famAfter (f : Fam) (c pv iv wv : Nat) : Term F Nat :=
  .union
    (.grid 6 f.gs (.grid (pv + iv) wv (Term.point c 0) (Term.unions ((List.range f.ports.length).map
        fun p => .grid pv 0 (.prog 0 1 (f.off p) (f.stride p) f.n) (Term.point p 0))))
      (.prog 0 1 0 1 f.w))
    (.grid 6 f.gd (.grid (pv + iv) wv (Term.point c 0)
        (.grid pv f.pq (.prog 0 1 (f.d0 / 2 ^ f.pq) 1 f.n) (.prog 0 1 (f.d0 % 2 ^ f.pq) 1 f.ports.length)))
      (.prog 0 1 0 1 f.w))

theorem sumTo_one (g : Nat → F) : sumTo g 1 = g 0 := zero_add _

/-- **The proposed layout's term is its items' sum.** For every family, every block selector and
every split, `eval` of `famAfter` is the flat sum of the proposed records: port `p` of instance
`i` at record `p + 2^pv·i` of the block at `c · 2^(pv + iv) · 2^6`. Who discharges `h2`: the field. -/
theorem fam_after (h2 : Char2 F) (r ρ : List F) (f : Fam) (c pv iv wv : Nat) :
    eval r ρ (famAfter f c pv iv wv) = afterSum r ρ f (c * 2 ^ (pv + iv) * 2 ^ 6) pv := by
  rw [eval_eq h2]
  unfold flatSum famAfter afterSum copyAt
  simp only [sumList_unroll_union, sumList_unroll_grid, sumList_unroll_prog, sumList_unroll_unions,
    sumList_map_range, Term.point, sumTo_one, flatSum, sideItems, List.map_append, sumList_append]
  simp only [sumTo_add]
  have ea : ∀ i p b, ((c + 0 * 0) * 2 ^ (pv + iv) + ((0 + i * 1) * 2 ^ pv + (p + 0 * 0))) * 2 ^ 6 +
      (0 + b * 1) = c * 2 ^ (pv + iv) * 2 ^ 6 + (b + 2 ^ 6 * (p + 2 ^ pv * i)) := by
    intro i p b
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
    generalize 2 ^ (pv + iv) = A
    generalize 2 ^ pv = B
    generalize 2 ^ 6 = C
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have ea' : ∀ i p b, ((c + 0 * 0) * 2 ^ (pv + iv) + ((0 + i * 1) * 2 ^ pv + (0 + p * 1))) * 2 ^ 6 +
      (0 + b * 1) = c * 2 ^ (pv + iv) * 2 ^ 6 + (b + 2 ^ 6 * (p + 2 ^ pv * i)) := by
    intro i p b
    rw [← ea i p b]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  have es : ∀ i p b, ((0 + 0 * 0) * 2 ^ wv + ((f.off p + i * f.stride p) * 2 ^ 0 + (0 + 0 * 0))) *
      2 ^ f.gs + (0 + b * 1) = f.src i p + b := by
    intro i p b
    simp only [Fam.src, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.zero_mul,
      Nat.pow_zero]
  have ed : ∀ i p b, ((0 + 0 * 0) * 2 ^ wv + ((f.d0 / 2 ^ f.pq + i * 1) * 2 ^ f.pq +
      (f.d0 % 2 ^ f.pq + p * 1))) * 2 ^ f.gd + (0 + b * 1) = f.dst i p + b := by
    intro i p b
    simp only [Fam.dst, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.zero_mul]
    have hin : f.d0 / 2 ^ f.pq * 2 ^ f.pq + i * 2 ^ f.pq + (f.d0 % 2 ^ f.pq + p) =
        f.d0 + i * 2 ^ f.pq + p := by
      have := Nat.div_add_mod f.d0 (2 ^ f.pq)
      rw [Nat.mul_comm] at this
      omega
    rw [Nat.add_mul (f.d0 / 2 ^ f.pq) i, hin]
  have hc : mul (mul one (mul one one)) one = (one : F) := by rw [one_mul, one_mul, mul_one]
  congr 1
  · rw [sumTo_comm_local]
    apply sumTo_congr; intro i _
    apply sumTo_congr; intro p _
    apply sumTo_congr; intro b _
    simp only [Item.weight, hc, ea, es]
  · apply sumTo_congr; intro i _
    apply sumTo_congr; intro p _
    apply sumTo_congr; intro b _
    simp only [Item.weight, hc, ea', ed]

/-- A family shaped like the bank step's `arx2` groups: 32 instances, 22 ports (12 words broadcast,
two strided singles, 8 output words at stride 8), 64-bit runs, a slot of 32 words. -/
def arx2Ports : List (Nat × Nat) :=
  (List.range 12).map (fun t => (5000 + t, 0)) ++ [(1096, 1), (7000, 3)] ++
    (List.range 8).map (fun t => (20000 + t, 8))

def arx2Fam : Fam := ⟨32, 64, 6, 6, arx2Ports, 2 ^ 20, 5⟩

/- Today's records, one at a time (`runsTerm`, at points of 30 and 31 coordinates): 704 copies, two
sides each, an `eq` pair and a bit factor per side, the bit factor a band of the run table (two
reads; a carry automaton of 18 cells before bands). -/
#guard calls (F := Dsig.BinField.BinExt320) 30 31 (runsTerm 6 (2 ^ 15) 6 0 arx2Fam.runs) ==
  { eqs := 2816, lookups := 2816, muls := 2816 }

/- The proposed layout (`famAfter`): 12 range sums (two prefix runs each) for the broadcast ports;
the slot side's two diagonals, the stride-1 port and the eight stride-8 ports (split at three
bits) are bands; one automaton (five bits, five cells a bit) for the stride-3 port. Before bands
and the split it took 14 automata over 246 cells. -/
#guard calls (F := Dsig.BinField.BinExt320) 30 31 (famAfter arx2Fam 3 5 5 25) ==
  { eqs := 99, prefixes := 24, automata := 1, cells := 25, lookups := 44, muls := 102 }

/- One group of 64 records of today's word copies read as stretches (`WiringC.grp`'s reading):
two stretches of 22 records whose positions step by one word on both sides, four sides, under one
`eq` of the group. Each side is a band of the unit diagonal (two reads, one `eq` of the high unit
coordinates, one product) times a band of the run table (two reads), as `WiringC.sideAt`. -/
#guard calls (F := Dsig.BinField.BinExt320) 30 31
    (.grid 12 31 (Term.point 5 0) (Term.unions ([(0, 1000), (0, 70000), (22, 1022), (22, 70022)].map
      fun (ok, x) => .grid 6 6 (.prog ok 1 x 1 22) (.prog 0 1 0 1 64)))) ==
  { eqs := 8, lookups := 20, muls := 12 }

end Family

/-! ## Instance: a uniform row block, its codes grouped

`WordRowsBlocks.Block.weightAt` evaluates a block as `hi · Σ_c refCoeff c · refSum c`, one
`strideSum` of the instances per affine code (`block_eq`). The plan's key lays a template's slot
words in pieces, a piece's word at `start + j·size + rank` (`SlabPlan.groupBlock`); with
power-of-two sizes on aligned starts (`SlabPlan.Layout.pow2`, `Layout.pieces`) the codes of a
piece share their instance sum and differ only in their low bits. Here the block is a term over
`(instance, word)` at `(r_K, ρ_W)`:

* each affine code is split at its own exponent `e = ex stride` (`ex` any function; `Nat.log2`
  splits a power-of-two stride `2^e` at `e`): when `2^e` divides its stride it belongs to the
  group `(e, off / 2^e, stride / 2^e)` (`codeKey`); a group is one `grid 0 e`: the instances'
  progression `(k, B + k·t)` at the high bits, against the codes' coefficients times
  `eq(ρ_lo, off mod 2^e)` (`groupTerm`). Its product form needs nothing (the low part always
  fits), so `eval` takes one instance sum per group (`groupTerm_eval`);
* every other affine code is its own progression (`restTerm`).

`blockTerm_eval`: for every block, every exponent function and every coefficient function, `eval`
of `blockTerm` is `Σ_c coef c · refSum c`; with `refCoeff` it is `Block.weightAt` divided by `hi`
(`blockTerm_weightAt`), so by `block_eq` the sum of the block's entries. The general theorem
replaces `block_eq`'s per-code instance sums by per-group ones; the entries-to-codes regrouping
(`regroup`, `block_factor`) is reused through `Block.weightAt`. `strideSum_pow` is the split of
one strided sum the group's form rests on, at the level of `WiringSums.strideSum`. -/

section UniformBlock

open Dsig.Compiler.SlabCircuit (BlockRef)
open Dsig.Verifier.WordRowsSpec (Block Placed)
open Dsig.Verifier.WiringSums (strideSum)

/-- The distinct elements of a list, each once. -/
def uniq {K : Type} [DecidableEq K] : List K → List K
  | [] => []
  | x :: xs => if x ∈ uniq xs then uniq xs else x :: uniq xs

theorem mem_uniq {K : Type} [DecidableEq K] (x : K) : ∀ (l : List K), x ∈ uniq l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: ys => by
    have ih := mem_uniq x ys
    unfold uniq
    split
    · next h =>
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact ih.1 h
        · exact h'
    · simp only [List.mem_cons, ih]

theorem nodup_uniq {K : Type} [DecidableEq K] : ∀ (l : List K), (uniq l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    unfold uniq
    split
    · exact nodup_uniq ys
    · next h => exact List.nodup_cons.2 ⟨h, nodup_uniq ys⟩

/-- The offset of an affine code (zero otherwise). -/
def refOff (refs : List BlockRef) (c : Nat) : Nat :=
  match refs[c]? with
  | some (.affine off _) => off
  | _ => 0

/-- The group of an affine code split at its own exponent `e = ex stride`:
`(e, off / 2^e, stride / 2^e)` when `2^e` divides its stride. -/
def codeKey (refs : List BlockRef) (ex : Nat → Nat) (c : Nat) : Option (Nat × Nat × Nat) :=
  match refs[c]? with
  | some (.affine off stride) =>
    if stride % 2 ^ ex stride = 0 then some (ex stride, off / 2 ^ ex stride, stride / 2 ^ ex stride)
    else none
  | _ => none

/-- The groups of a block's codes, each once. -/
def codeKeys (refs : List BlockRef) (ex : Nat → Nat) : List (Nat × Nat × Nat) :=
  uniq ((List.range refs.length).filterMap (codeKey refs ex))

variable {F : Type} [LawfulCommRing F]

/-- A code's instances as a progression `(k, off + k·stride)`; nothing for an index code. -/
def codeTerm (refs : List BlockRef) (count c : Nat) : Term F Nat :=
  match refs[c]? with
  | some (.affine off stride) => .prog 0 1 off stride count
  | _ => Term.nil

/-- A group `κ = (e, B, t)`: the instances' progression `(k, B + k·t)` above bit `e` of the word,
against `Σ_c coef c · eq(ρ_lo, off_c mod 2^e)` over the group's codes. -/
def groupTerm (refs : List BlockRef) (ex : Nat → Nat) (count : Nat) (coef : Nat → F)
    (κ : Nat × Nat × Nat) : Term F Nat :=
  .grid 0 κ.1 (.prog 0 1 κ.2.1 κ.2.2 count)
    (Term.unions (((List.range refs.length).filter fun c => decide (codeKey refs ex c = some κ)).map
      fun c => .scale (coef c) (Term.point 0 (refOff refs c % 2 ^ κ.1))))

/-- The codes in no group, each its own progression. -/
def restTerm (refs : List BlockRef) (ex : Nat → Nat) (count : Nat) (coef : Nat → F) : Term F Nat :=
  Term.unions (((List.range refs.length).filter fun c => decide (codeKey refs ex c = none)).map
    fun c => .scale (coef c) (codeTerm refs count c))

/-- A block's instances over its codes: the groups, then the rest. -/
def blockTerm (B : Block) (ex : Nat → Nat) (coef : Nat → F) : Term F Nat :=
  .union (Term.unions ((codeKeys B.refs ex).map (groupTerm B.refs ex B.count coef)))
    (restTerm B.refs ex B.count coef)

theorem sumList_unroll_scale (φ : Item F → F) (c : F) (s : Term F Nat) :
    sumList ((unroll (.scale c s)).map φ) = sumList ((unroll s).map fun x => φ ⟨mul c x.coef, x.a, x.b⟩) := by
  simp only [unroll, List.map_map]; rfl

theorem sumList_filter_range (p : Nat → Bool) (g : Nat → F) : ∀ n,
    sumList (((List.range n).filter p).map g) = sumTo (fun c => if p c then g c else zero) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, sumList_append,
      sumList_filter_range p g n]
    show _ = add _ _
    congr 1
    by_cases h : p n
    · simp only [List.filter, h, List.map_cons, List.map_nil, sumList, ↓reduceIte,
        LawfulCommRing.add_zero]
    · simp [h, List.filter, sumList]

/-- A list of distinct keys holding `g c` sums an indicator to one term. -/
theorem sumList_keys {K : Type} [DecidableEq K] (keys : List K) (hk : keys.Nodup) (o : Option K)
    (ho : ∀ κ, o = some κ → κ ∈ keys) (v : F) :
    sumList (keys.map fun κ => if o = some κ then v else zero) = if o = none then zero else v := by
  induction keys with
  | nil =>
    cases o with
    | none => rfl
    | some κ => exact absurd (ho κ rfl) (List.not_mem_nil)
  | cons k ks ih =>
    obtain ⟨hk1, hks⟩ := List.nodup_cons.1 hk
    simp only [List.map_cons, sumList]
    by_cases hko : o = some k
    · subst hko
      rw [ite_eq_left rfl, sumList_map_congr ks _ (fun _ => zero) (fun κ hκ => by
          rw [ite_eq_right (fun h => hk1 (by cases h; exact hκ))]),
        sumList_eq_zero ks, add_zero]
      simp
    · rw [ite_eq_right hko, zero_add]
      exact ih hks fun κ hκ => by
        rcases List.mem_cons.1 (ho κ hκ) with h | h
        · exact absurd (h ▸ hκ) hko
        · exact h
where
  sumList_eq_zero : ∀ (l : List K), sumList (l.map fun _ => (zero : F)) = zero
    | [] => rfl
    | _ :: l => by simp only [List.map_cons, sumList]; rw [sumList_eq_zero l, add_zero]

/-- A code's instance sum, as `Block.refSum` reads it. -/
theorem flatSum_codeTerm (rK ρW : List F) (B : Block) (c : Nat) :
    flatSum rK ρW (unroll (codeTerm B.refs B.count c)) = B.refSum rK ρW c := by
  unfold codeTerm Block.refSum
  cases h : B.refs[c]? with
  | none => rfl
  | some ref =>
    cases ref with
    | index => rfl
    | affine off stride =>
      simp only
      rw [flatSum_prog]
      exact sumTo_congr _ fun k _ => by rw [Nat.zero_add, Nat.mul_one]

omit [LawfulCommRing F] in
theorem bound_unions (A B : Nat) : ∀ (L : List (Term F Nat)),
    (∀ t ∈ L, (bound t).1 ≤ A ∧ (bound t).2 ≤ B) →
      (bound (Term.unions L)).1 ≤ A ∧ (bound (Term.unions L)).2 ≤ B
  | [], _ => by simp [Term.unions, Term.nil, bound]
  | [t], h => h t List.mem_cons_self
  | t :: u :: L, h => by
    have h1 := h t List.mem_cons_self
    have h2 := bound_unions A B (u :: L) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : Term.unions (t :: u :: L) = Term.union t (Term.unions (u :: L)) := rfl
    rw [e]
    simp only [bound]
    omega

theorem codeKey_some {refs : List BlockRef} {ex : Nat → Nat} {c : Nat} {κ : Nat × Nat × Nat}
    (h : codeKey refs ex c = some κ) :
    ∃ off stride, refs[c]? = some (.affine off stride) ∧ stride % 2 ^ ex stride = 0 ∧
      κ = (ex stride, off / 2 ^ ex stride, stride / 2 ^ ex stride) := by
  unfold codeKey at h
  split at h
  · next off stride heq =>
    split at h
    · next hs => exact ⟨off, stride, heq, hs, (Option.some_inj.1 h).symm⟩
    · cases h
  · cases h

theorem unroll_points (coef : Nat → F) (r : Nat → Nat) (L : List Nat) :
    unroll (Term.unions (L.map fun c => .scale (coef c) (Term.point 0 (r c)))) =
      L.map fun c => (⟨mul (coef c) one, 0 + 0 * 0, r c + 0 * 0⟩ : Item F) := by
  rw [unroll_unions]
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.map_cons, List.flatMap_cons, ih, List.map_cons]
    simp [unroll, Term.point, List.range_one]

theorem flatSum_groupTerm (rK ρW : List F) (B : Block) (ex : Nat → Nat) (coef : Nat → F)
    (κ : Nat × Nat × Nat) :
    flatSum rK ρW (unroll (groupTerm B.refs ex B.count coef κ)) =
      sumTo (fun c => if codeKey B.refs ex c = some κ then mul (coef c) (B.refSum rK ρW c) else zero)
        B.refs.length := by
  unfold flatSum groupTerm
  rw [sumList_unroll_grid, unroll_points]
  simp only [sumList_unroll_prog, List.map_map, sumList_filter_range]
  rw [sumTo_comm_local]
  apply sumTo_congr
  intro c _
  simp only [Function.comp, decide_eq_true_eq]
  split
  · next hκ =>
    obtain ⟨off, stride, heq, hs, rfl⟩ := codeKey_some hκ
    have hro : refOff B.refs c = off := by simp [refOff, heq]
    have hrs : B.refSum rK ρW c = strideSum rK ρW off stride B.count := by simp [Block.refSum, heq]
    rw [hrs, hro]
    unfold strideSum
    rw [← sumTo_mul_left]
    apply sumTo_congr
    intro k _
    dsimp only
    generalize ex stride = s at hs ⊢
    have e : (off / 2 ^ s + k * (stride / 2 ^ s)) * 2 ^ s + (off % 2 ^ s + 0 * 0) = off + k * stride := by
      have h1 := Nat.div_add_mod off (2 ^ s)
      have h2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hs)
      rw [Nat.add_mul, Nat.mul_assoc, h2]
      rw [Nat.mul_comm] at h1
      omega
    have e2 : (0 + k * 1) * 2 ^ 0 + (0 + 0 * 0) = k := by simp
    simp only [Item.weight, e, e2]
    field_alg
  · exact sumTo_eq_zero _ fun _ _ => rfl

theorem flatSum_restTerm (rK ρW : List F) (B : Block) (ex : Nat → Nat) (coef : Nat → F) :
    flatSum rK ρW (unroll (restTerm B.refs ex B.count coef)) =
      sumTo (fun c => if codeKey B.refs ex c = none then mul (coef c) (B.refSum rK ρW c) else zero)
        B.refs.length := by
  unfold restTerm
  unfold flatSum
  rw [sumList_unroll_unions, List.map_map, sumList_filter_range]
  apply sumTo_congr
  intro c _
  simp only [Function.comp, decide_eq_true_eq]
  split
  · rw [sumList_unroll_scale]
    have := flatSum_scale rK ρW (coef c) (unroll (codeTerm (F := F) B.refs B.count c))
    unfold flatSum at this
    rw [List.map_map] at this
    refine Eq.trans this ?_
    have h2 := flatSum_codeTerm rK ρW B c
    unfold flatSum at h2
    rw [h2]
  · rfl

/-- **A block over its codes, grouped, is `Σ_c coef c · refSum c`**, for every block, every
exponent function and every coefficient function. Who discharges `h2`: the field. -/
theorem blockTerm_eval (h2 : Char2 F) (B : Block) (ex : Nat → Nat) (coef : Nat → F) (rK ρW : List F) :
    eval rK ρW (blockTerm B ex coef) =
      sumTo (fun c => mul (coef c) (B.refSum rK ρW c)) B.refs.length := by
  rw [eval_eq h2]
  unfold blockTerm
  unfold flatSum
  rw [sumList_unroll_union, sumList_unroll_unions, List.map_map]
  have hg : ∀ κ, (fun x => sumList ((unroll x).map (Item.weight rK ρW))) (groupTerm B.refs ex B.count coef κ) =
      sumTo (fun c => if codeKey B.refs ex c = some κ then mul (coef c) (B.refSum rK ρW c) else zero)
        B.refs.length := fun κ => flatSum_groupTerm rK ρW B ex coef κ
  rw [show ((fun x => sumList ((unroll x).map (Item.weight rK ρW))) ∘ groupTerm B.refs ex B.count coef) =
    _ from funext hg]
  have hr := flatSum_restTerm rK ρW B ex coef
  unfold flatSum at hr
  rw [hr, ← Dsig.Verifier.WordRowsSpec.sumTo_sumList, ← sumTo_add]
  apply sumTo_congr
  intro c hc
  rw [sumList_keys (codeKeys B.refs ex) (nodup_uniq _) (codeKey B.refs ex c) (fun κ hκ => by
      unfold codeKeys
      rw [mem_uniq, List.mem_filterMap]
      exact ⟨c, List.mem_range.2 hc, hκ⟩)]
  cases codeKey B.refs ex c <;> simp [zero_add, add_zero]

/-- **The block's closed form through the grouped term.** `hi` times `eval` of `blockTerm` with
the template's coefficients `refCoeff` is `Block.weightAt`, which `block_eq` proves equal to the
sum of the block's entries. Who discharges `h2`: the field. -/
theorem blockTerm_weightAt (h2 : Char2 F) (B : Block) (P : Placed) (ex : Nat → Nat)
    (sides rJ rI ρJ ρW : List F) :
    mul (P.hi rI) (eval (P.rK rI) ρW (blockTerm B ex (B.refCoeff sides rJ ρJ (P.rT rI)))) =
      B.weightAt P sides rJ rI ρJ ρW := by
  rw [blockTerm_eval h2]
  rfl

/-- **A group takes one instance sum.** `eval` of a group `(e, B, t)` is its instances'
progression at the bits from `e` up times its codes' coefficients against `eq(ρ_lo, off mod 2^e)`,
with no condition: the low part always fits. -/
theorem groupTerm_eval (refs : List BlockRef) (ex : Nat → Nat) (count : Nat) (coef : Nat → F)
    (κ : Nat × Nat × Nat) (rK ρW : List F) :
    eval rK ρW (groupTerm refs ex count coef κ) =
      mul (evalProg rK (ρW.drop κ.1) 0 1 κ.2.1 κ.2.2 count)
        (eval [] (ρW.take κ.1) (Term.unions (((List.range refs.length).filter
          fun c => decide (codeKey refs ex c = some κ)).map
            fun c => .scale (coef c) (Term.point 0 (refOff refs c % 2 ^ κ.1))))) := by
  have hb : ∀ (L : List Nat), (bound (F := F) (Term.unions (L.map fun c =>
      Term.scale (coef c) (Term.point 0 (refOff refs c % 2 ^ κ.1))))).1 ≤ 1 ∧
      (bound (F := F) (Term.unions (L.map fun c =>
      Term.scale (coef c) (Term.point 0 (refOff refs c % 2 ^ κ.1))))).2 ≤ 2 ^ κ.1 := by
    intro L
    apply bound_unions
    intro t ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht
    have hm := Nat.mod_lt (refOff refs c) (Nat.two_pow_pos κ.1)
    simp only [bound, Term.point, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.zero_mul,
      Nat.add_zero]
    omega
  have hok : gridOk rK.length ρW.length 0 κ.1 (Term.unions (((List.range refs.length).filter
      fun c => decide (codeKey refs ex c = some κ)).map
        fun c => Term.scale (coef c) (Term.point (F := F) 0 (refOff refs c % 2 ^ κ.1)))) = true := by
    have := hb ((List.range refs.length).filter fun c => decide (codeKey refs ex c = some κ))
    simp only [gridOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.pow_zero]
    exact ⟨Or.inl this.1, Or.inl this.2⟩
  show (if gridOk _ _ _ _ _ then _ else _) = _
  rw [ite_eq_left hok, List.drop_zero, List.take_zero]
  rfl

/-- One strided sum split at bit `s`: with a stride `t·2^s` and an offset `B·2^s + r`, `r < 2^s`, it
is `eq(ρ_lo, r)` times the strided sum of `B` and `t` at `ρ`'s high coordinates. -/
theorem strideSum_pow (z ρ : List F) (B r t s count : Nat) (hr : r < 2 ^ s) :
    strideSum z ρ (B * 2 ^ s + r) (t * 2 ^ s) count =
      mul (eqVec (ρ.take s) r) (strideSum z (ρ.drop s) B t count) := by
  unfold strideSum
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  rw [show B * 2 ^ s + r + k * (t * 2 ^ s) = (B + k * t) * 2 ^ s + r by
    rw [Nat.add_mul, Nat.mul_assoc]; omega, eqVec_split_at ρ s r _ (Or.inl hr)]
  field_alg

/-- A block shaped like a plan template's group under `Layout.pieces`: 100 instances of a slot of
18 words, a piece of 16 at words `4096 + r + 16 j` and a piece of 2 at `5696 + r + 2 j`. -/
def piecesBlock : Block :=
  ⟨100, 0, (List.range 16).map (fun i => .affine (4096 + i) 16) ++
    (List.range 2).map (fun i => .affine (5696 + i) 2), []⟩

/- Each code at its own exponent (`Nat.log2`): two groups, one per piece, so two instance sums and
one `eq` of the low bits per code. Split at one exponent (4) for the whole block: the piece of 16
is one group and the two codes of the piece of 2 stay their own sums, each with its stride's
factor of two split off (`progSum_split`). Unsplit (exponent 0): one instance sum per code, each
with its stride split, so an automaton of stride one. -/
#guard calls (F := Dsig.BinField.BinExt320) 7 20 (blockTerm piecesBlock Nat.log2 fun _ => one) ==
  { eqs := 36, automata := 2, cells := 42, muls := 38 }
#guard calls (F := Dsig.BinField.BinExt320) 7 20 (blockTerm piecesBlock (fun _ => 4) fun _ => one) ==
  { eqs := 34, automata := 3, cells := 63, muls := 37 }
#guard calls (F := Dsig.BinField.BinExt320) 7 20 (blockTerm piecesBlock (fun _ => 0) fun _ => one) ==
  { eqs := 54, automata := 18, cells := 378, muls := 72 }

end UniformBlock

end Dsig.Verifier.StructSum

#assert_std_axioms Dsig.Verifier.StructSum.eval_eq Dsig.Verifier.StructSum.bound_spec
  Dsig.Verifier.StructSum.eval_grid_sum Dsig.Verifier.StructSum.placed_items
  Dsig.Verifier.StructSum.runsTerm_eval Dsig.Verifier.StructSum.fam_before
  Dsig.Verifier.StructSum.fam_after Dsig.Verifier.StructSum.blockTerm_eval
  Dsig.Verifier.StructSum.blockTerm_weightAt Dsig.Verifier.StructSum.groupTerm_eval
  Dsig.Verifier.StructSum.strideSum_pow Dsig.Verifier.StructSum.bandSum_eq
  Dsig.Verifier.StructSum.progSum_split Dsig.Verifier.StructSum.twoAdic_dvd
  Dsig.Verifier.StructSum.evalOdd_eq Dsig.Verifier.StructSum.evalProg_eq
