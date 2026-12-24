-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.SplitEqSvoSumcheck`: the first rounds of a sum-check on tables of small values

A table of digits, bits or nibbles need not become a table of field elements before the first round. After the challenges `rs` its
entry `j` is a sum over the `2^|rs|` digits it stands for, weighed by `eq(rs, ·)`, and the prover can make that sum where a round reads
it (the small-value rounds of Dao and Thaler's split-`eq` provers). The table of elements is built after a few rounds, that many times
smaller by halves. Index bit zero is bound first, as in `foldLow`.

* `bound_eq_sum`: the folded table's entry is that sum. `bound_eq_pairs`: with digits below `q`, by one look-up for two digits in a
  table of `q^2` elements (the Rust's `dsig_lastproof::hashed::packed`).
* `histogram`: a sum of weights times small values is a sum over the values, each times the total weight of its places. `bin_succ`: the
  totals are made in one pass that only adds. `histogram_signed`: a sign goes to the weight, so a value and its negative share a total.
* `eqTab_append`: `eq` of two groups of variables is a product. `splitSum_eq`: so a sum against `eq` needs the two short tables, a
  histogram for each entry of the one and one product by it. `endAt_eq`: a round's sum at 0 or 1 of a table with `rs` bound, from the
  digits.
* `boundTerms_eq`, `rounds_eq`, `rounds_after`: for any sum of products of tables, the rounds made from bound entries are, coefficient
  by coefficient, those of the folded tables, whichever round the tables of elements are built after.
* `product_at`, `two_rounds`: a sum of products of two tables plus a third, one variable bound to `r`, is a quadratic in `r` whose three
  coefficients do not know `r`. So one pass over the table answers two rounds (the Rust's `dsig_slab::skip::rows::quad_sums`).
-/

namespace Dsig.Piop.SplitEqSvo

set_option autoImplicit false

open CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.Piop.Twist.Shared

variable {R : Type} [LawfulCommRing R]

/-! ## An entry of the bound table -/

/-- The table with its low variables bound to `rs`, from the table itself. -/
theorem bound_eq_sum (rs : List R) (v : Nat → R) (j : Nat) :
    foldAll v rs j = sumTo (fun h => mul (eqTab rs h) (v (h + 2 ^ rs.length * j))) (2 ^ rs.length) := by
  rw [foldAll_eq_mle_low, ← sum_eq_mul_eq_mle]

/-- What two digits below `q`, as one number, add to an entry whose weights at them are `a` and `b`. -/
def pairOf (q : Nat) (val : Nat → R) (a b : R) (code : Nat) : R := add (mul a (val (code % q))) (mul b (val (code / q)))

theorem pairOf_code {q x : Nat} (hx : x < q) (val : Nat → R) (a b : R) (y : Nat) :
    pairOf q val a b (x + q * y) = add (mul a (val x)) (mul b (val y)) := by
  unfold pairOf
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- **An entry by look-ups**, one for each two of its digits. -/
theorem bound_eq_pairs {q : Nat} (val : Nat → R) (d : Nat → Nat) (hd : ∀ i, d i < q) (r : R) (rs : List R) (j : Nat) :
    foldAll (fun i => val (d i)) (r :: rs) j =
      sumTo (fun p => pairOf q val (eqTab (r :: rs) (2 * p)) (eqTab (r :: rs) (2 * p + 1))
        (d (2 * p + 2 ^ (r :: rs).length * j) + q * d (2 * p + 1 + 2 ^ (r :: rs).length * j))) (2 ^ rs.length) := by
  rw [bound_eq_sum]
  generalize hN : 2 ^ (r :: rs).length = N
  rw [show N = 2 * 2 ^ rs.length by rw [← hN, List.length_cons, Nat.pow_succ, Nat.mul_comm], sumTo_double, ← sumTo_add]
  exact sumTo_congr _ fun p _ => (pairOf_code (hd _) ..).symm

/-! ## Histograms -/

/-- The total weight of the places below `n` that have digit `c`. -/
def bin (d : Nat → Nat) (w : Nat → R) (n c : Nat) : R := sumTo (fun i => if d i = c then w i else zero) n

/-- One place's weight, to its digit's total. -/
def push (a : Nat → R) (c : Nat) (w : R) : Nat → R := fun x => if c = x then add (a x) w else a x

theorem bin_zero (d : Nat → Nat) (w : Nat → R) : bin d w 0 = fun _ => zero := rfl

theorem bin_succ (d : Nat → Nat) (w : Nat → R) (n : Nat) : bin d w (n + 1) = push (bin d w n) (d n) (w n) := by
  funext x
  show add (bin d w n x) (if d n = x then w n else zero) = if d n = x then add (bin d w n x) (w n) else bin d w n x
  split
  · rfl
  · exact add_zero _

/-- **A sum of weighted small values by the values.** -/
theorem histogram {q n : Nat} (val : Nat → R) (d : Nat → Nat) (w : Nat → R) (hd : ∀ i, i < n → d i < q) :
    sumTo (fun c => mul (val c) (bin d w n c)) q = sumTo (fun i => mul (w i) (val (d i))) n := by
  unfold bin
  rw [sumTo_congr q (fun c _ => (sumTo_scale (val c) _ n).symm), sumTo_swap]
  refine sumTo_congr n fun i hi => ?_
  rw [sumTo_single _ (d i) (fun c hc => by rw [ite_eq_right (Ne.symm hc), LawfulCommRing.mul_zero]) q (hd i hi), ite_eq_left rfl, mul_comm]

/-- A small value with a sign. -/
def signed (s : Bool) (x : R) : R := if s then neg x else x

theorem signed_mul (s : Bool) (x y : R) : mul (signed s x) y = mul x (signed s y) := by
  cases s
  · rfl
  · show mul (neg x) y = mul x (neg y)
    rw [LawfulCommRing.neg_mul, LawfulCommRing.mul_neg]

/-- **The sign on the weight**: as many totals as there are sizes. -/
theorem histogram_signed {q n : Nat} (val : Nat → R) (d : Nat → Nat) (s : Nat → Bool) (w : Nat → R) (hd : ∀ i, i < n → d i < q) :
    sumTo (fun c => mul (val c) (bin d (fun i => signed (s i) (w i)) n c)) q
      = sumTo (fun i => mul (w i) (signed (s i) (val (d i)))) n := by
  rw [histogram val d _ hd]
  exact sumTo_congr n fun i _ => signed_mul _ _ _

/-! ## `eq` as a product of two short tables -/

theorem eqTab_append : ∀ (xs ys : List R) (i j : Nat), i < 2 ^ xs.length →
    eqTab (xs ++ ys) (i + 2 ^ xs.length * j) = mul (eqTab xs i) (eqTab ys j)
  | [], ys, i, j, h => by
    obtain rfl : i = 0 := by rw [List.length_nil, Nat.pow_zero] at h; omega
    show eqTab ys (0 + 2 ^ 0 * j) = mul one (eqTab ys j)
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, one_mul]
  | x :: xs, ys, i, j, h => by
    have h2 : i / 2 < 2 ^ xs.length := by rw [List.length_cons, Nat.pow_succ] at h; omega
    rw [show 2 ^ (x :: xs).length * j = 2 * (2 ^ xs.length * j) by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]]
    show mul (if (i + 2 * (2 ^ xs.length * j)) % 2 = 1 then x else sub one x) (eqTab (xs ++ ys) ((i + 2 * (2 ^ xs.length * j)) / 2))
      = mul (mul (if i % 2 = 1 then x else sub one x) (eqTab xs (i / 2))) (eqTab ys j)
    rw [show (i + 2 * (2 ^ xs.length * j)) % 2 = i % 2 by omega,
      show (i + 2 * (2 ^ xs.length * j)) / 2 = i / 2 + 2 ^ xs.length * j by omega, eqTab_append xs ys _ j h2, mul_assoc]

/-- The digits against `eq(r ++ l, ·)`: for each entry of `l`'s table a histogram by `r`'s, and one product. -/
def splitSum (q : Nat) (val : Nat → R) (d : Nat → Nat) (l r : List R) : R :=
  sumTo (fun i => mul (eqTab l i)
    (sumTo (fun c => mul (val c) (bin (fun j => d (j + 2 ^ r.length * i)) (eqTab r) (2 ^ r.length) c)) q)) (2 ^ l.length)

theorem splitSum_eq {q : Nat} (val : Nat → R) (d : Nat → Nat) (hd : ∀ i, d i < q) (l r : List R) :
    splitSum q val d l r = sumTo (fun x => mul (eqTab (r ++ l) x) (val (d x))) (2 ^ (r ++ l).length) := by
  rw [List.length_append, Nat.pow_add, sumTo_mul_split]
  refine sumTo_congr _ fun i _ => ?_
  rw [histogram val _ _ (fun j _ => hd _), ← sumTo_scale]
  refine sumTo_congr _ fun j hj => ?_
  rw [eqTab_append r l j i hj, ← mul_assoc, mul_comm (eqTab l i)]

/-- A round's sum at `bit`, `rs` bound and `r ++ l` to come, from the digits. -/
def endAt (q : Nat) (val : Nat → R) (d : Nat → Nat) (rs l r : List R) (bit : Nat) : R :=
  sumTo (fun h => mul (eqTab rs h) (splitSum q val (fun s => d (h + 2 ^ rs.length * (2 * s + bit))) l r)) (2 ^ rs.length)

/-- **It is the folded table's.** -/
theorem endAt_eq {q : Nat} (val : Nat → R) (d : Nat → Nat) (hd : ∀ i, d i < q) (rs l r : List R) (bit : Nat) :
    endAt q val d rs l r bit
      = sumTo (fun s => mul (eqTab (r ++ l) s) (foldAll (fun i => val (d i)) rs (2 * s + bit))) (2 ^ (r ++ l).length) := by
  unfold endAt
  rw [sumTo_congr _ (fun h _ => by rw [splitSum_eq val _ (fun _ => hd _) l r, ← sumTo_scale]), sumTo_swap]
  refine sumTo_congr _ fun s _ => ?_
  rw [bound_eq_sum, ← sumTo_scale]
  refine sumTo_congr _ fun h _ => ?_
  rw [← mul_assoc, mul_comm (eqTab rs h), mul_assoc]

/-! ## The rounds of any sum of products -/

/-- A factor with its low variables bound, each entry from the table when it is read. -/
def boundF (rs : List R) (f : Factor R) : Factor R :=
  ⟨fun j => sumTo (fun h => mul (eqTab rs h) (f.tab (h + 2 ^ rs.length * j))) (2 ^ rs.length), fun i => f.dep (i + rs.length)⟩

def boundTerms (rs : List R) (ts : List (Term R)) : List (Term R) := ts.map fun t => (t.1, t.2.map (boundF rs))

theorem boundF_eq (rs : List R) (f : Factor R) : boundF rs f = ⟨foldAll f.tab rs, fun i => f.dep (i + rs.length)⟩ := by
  unfold boundF
  rw [show foldAll f.tab rs = _ from funext (bound_eq_sum rs f.tab)]

theorem boundF_fold (r : R) (rs : List R) (f : Factor R) : boundF rs (f.fold r) = boundF (r :: rs) f := by
  rw [boundF_eq, boundF_eq]
  rfl

theorem boundTerms_eq : ∀ (rs : List R) (ts : List (Term R)), boundTerms rs ts = foldTermsAll ts rs
  | [], ts => by
    have e : ∀ f : Factor R, boundF [] f = f := fun f => boundF_eq [] f
    show ts.map (fun t => (t.1, t.2.map (boundF []))) = ts
    rw [show (boundF [] : Factor R → Factor R) = id from funext e]
    simp only [List.map_id, List.map_id']
  | r :: rs, ts => by
    show _ = foldTermsAll (foldTerms ts r) rs
    rw [← boundTerms_eq rs]
    simp only [boundTerms, foldTerms, List.map_map, Function.comp_def, boundF_fold]

/-- **A round made from the bound entries is the round of the folded tables**: the same polynomial, coefficient by coefficient. -/
theorem rounds_eq (rs : List R) (ts : List (Term R)) (m : Nat) : roundPoly (boundTerms rs ts) m = roundPoly (foldTermsAll ts rs) m := by
  rw [boundTerms_eq]

theorem foldTermsAll_append : ∀ (xs ys : List R) (ts : List (Term R)), foldTermsAll ts (xs ++ ys) = foldTermsAll (foldTermsAll ts xs) ys
  | [], _, _ => rfl
  | x :: xs, ys, ts => foldTermsAll_append xs ys (foldTerms ts x)

/-- **Tables built after the variables `xs` go on as if they had been folded from the start.** -/
theorem rounds_after (xs ys : List R) (ts : List (Term R)) : foldTermsAll (boundTerms xs ts) ys = foldTermsAll ts (xs ++ ys) := by
  rw [boundTerms_eq, foldTermsAll_append]

/-! ## Two rounds to a pass -/

/-- `A B + C` on the line through two points, from its values there and the product of the differences. -/
theorem product_at (a₀ a₁ b₀ b₁ c₀ c₁ r : R) :
    add (mul (add a₀ (mul r (sub a₁ a₀))) (add b₀ (mul r (sub b₁ b₀)))) (add c₀ (mul r (sub c₁ c₀)))
      = sub (add (mul (sub one r) (add (mul a₀ b₀) c₀)) (mul r (add (mul a₁ b₁) c₁)))
          (mul (mul r (sub one r)) (mul (sub a₁ a₀) (sub b₁ b₀))) := by
  field_alg

/-- **The next round's sums, before the challenge `r` of this one is known.** `pick` names the entries summed (those with the next
variable `0`, or `1`), `w` their weights. The third sum is of products of differences; the next round's own leading coefficient is the
same statement of the tables of differences, with no `c`. -/
theorem two_rounds (a b c : Nat → R) (w : Nat → R) (pick : Nat → Nat) (r : R) (n : Nat) :
    sumTo (fun j => mul (w j) (add (mul (foldLow a r (pick j)) (foldLow b r (pick j))) (foldLow c r (pick j)))) n
      = sub (add (mul (sub one r) (sumTo (fun j => mul (w j) (add (mul (a (2 * pick j)) (b (2 * pick j))) (c (2 * pick j)))) n))
            (mul r (sumTo (fun j => mul (w j) (add (mul (a (2 * pick j + 1)) (b (2 * pick j + 1))) (c (2 * pick j + 1)))) n)))
          (mul (mul r (sub one r))
            (sumTo (fun j => mul (w j) (mul (sub (a (2 * pick j + 1)) (a (2 * pick j))) (sub (b (2 * pick j + 1)) (b (2 * pick j))))) n)) := by
  induction n with
  | zero => show (zero : R) = sub (add (mul _ zero) (mul r zero)) (mul _ zero); field_alg
  | succ n ih =>
    show add (sumTo _ n) (mul (w n) (add (mul (add _ (mul r (sub _ _))) (add _ (mul r (sub _ _)))) (add _ (mul r (sub _ _))))) = _
    rw [ih, product_at]
    simp only [sumTo]
    field_alg

#assert_std_axioms product_at two_rounds bound_eq_sum bound_eq_pairs bin_succ histogram histogram_signed eqTab_append splitSum_eq endAt_eq boundTerms_eq
  rounds_eq rounds_after

end Dsig.Piop.SplitEqSvo
