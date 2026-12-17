import Dsig.Verifier.WiringSpec

/-! # `Dsig.Verifier.WiringForms`: a bit pattern in every lane, and parity constraints

Two forms a lane circuit needs from wiring (`Dsig.Verifier.WiringSpec`, `Dsig.Spine.Wiring`).

**A bit pattern repeated in every lane.** A mask check `(x op) & K = c` in a lane circuit pins
bits of a lane word to the bits of `c`, ones as well as zeros, in every lane. `StridedZero` pins
zeros only. `Wiring.pin W s pos` states the pattern `s` (bits `start + k · stride + b` hold bit
`b` of `value`, for `k < count`, `b < width`) with two entries the verifier already evaluates:
one `subwordFixed` run writing the pattern once at `pos`, and one `StridedCopy` from every lane's
bits to that run with destination stride zero. `pin_holds`: the result holds exactly when `W`
holds, the run at `pos` holds the pattern, and the pattern holds in every lane. `pin_sound`: if
the pattern fails, the verifier's equation holds at few draws (`sum_eq_target_count` at the pinned
wiring). The verifier's cost stays `O(log count + width)`: a stride of zero passes the conditions
of `WiringC.strideSum`'s automaton (`tz = 0`, `s = 0`), so neither side is summed term by term.
Nothing in `WiringSpec`, `WiringC` or `dsig_slab::wiring` changes; the Rust builder is
`Wiring::fix_subword` plus `Wiring::equal_strided(src, stride, pos, 0, count, width)`.

**Parity.** `Affine` is a constraint `Σ_{(p, a)} a · m(p) = c` on the table; `parity ps c` is the
one whose coefficients are all one, and over bits in characteristic two it says the bits at `ps`
XOR to `c` (`parity_holds_iff`). `Constraint.equal` and `Constraint.fixed` are its special cases
(`ofConstraint`: the same defect, weight and target, so the same verifier sums). `affine_rearrangement` is the identity the
verifier computes from (`Σ_i eq(r, i) d_i = Σ_x W_r(x) m(x) - target(r)`) and `affine_zero_test`
the soundness of the weighting (a failed constraint leaves the weighted defects zero at no more
than `n / |S|` of the draws), as `wiring_rearrangement` and `wiring_zero_test` state them for
`Constraint`. A compact block of parity constraints (one per lane and bit, a lane's linear form of
shifted words) would be evaluated like a strided copy with one side per term: that evaluation, and
the `Kind` that places it, are not written here. -/

namespace Dsig.Verifier.WiringForms

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringSpec
open Dsig.Spine.Wiring (Constraint constraintWeight constraintTarget wiringWeight wb_sumTo_single)
open Dsig.Compiler.UniformRowBlockSound (sumTo_comm_local sumTo_mul_right_local)

set_option autoImplicit false

/-! ## A bit pattern in every lane -/

/-- Bits `start + k · stride + b` hold bit `b` of `value`, for `k < count`, `b < width`. -/
structure StridedPattern where
  start : Nat
  stride : Nat
  count : Nat
  width : Nat
  value : Nat
  deriving DecidableEq, Repr

def StridedPattern.Holds (s : StridedPattern) (m : Nat → Bool) : Prop :=
  ∀ k, k < s.count → ∀ b, b < s.width → m (s.start + k * s.stride + b) = s.value.testBit b

/-- `W` and the pattern `s`: the pattern's bits written once at `pos` and every lane's bits copied
from there. -/
def _root_.Dsig.Verifier.WiringSpec.Wiring.pin (W : Wiring) (s : StridedPattern) (pos : Nat) : Wiring :=
  { W with
    subwordFixed := W.subwordFixed ++ [(pos, s.value, s.width)]
    stridedCopies := W.stridedCopies ++ [⟨s.start, s.stride, pos, 0, s.count, s.width⟩] }

theorem pin_holds (W : Wiring) (s : StridedPattern) (pos : Nat) (m : Nat → Bool) :
    (W.pin s pos).Holds m ↔
      W.Holds m ∧ (∀ b, b < s.width → m (pos + b) = s.value.testBit b) ∧ s.Holds m := by
  simp only [Wiring.Holds, Wiring.pin, List.forall_mem_append, List.forall_mem_singleton,
    Nat.mul_zero, Nat.add_zero, StridedPattern.Holds]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h6'⟩, ⟨h7, h7'⟩, h8, h9⟩
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h6', fun k hk b hb => ?_⟩
    rw [h7' k hk b hb, h6' b hb]
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hp, hs⟩
    refine ⟨h1, h2, h3, h4, h5, ⟨h6, hp⟩, ⟨h7, fun k hk b hb => ?_⟩, h8, h9⟩
    rw [hs k hk b hb, hp b hb]

section Count

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **The pinned pattern is sound.** If the pattern fails on a table, the draws `r` at which the
verifier's weighted sum meets its target are at most `μ · |S|^(μ-1)` of `S^μ`. `hok`: the
receiver's checks of the pinned wiring (`validate_bounds`, the placement). -/
theorem pin_sound (h2 : Char2 F) (S : List F) (hS : S.Nodup) (W : Wiring) (s : StridedPattern)
    (pos : Nat) (hok : (W.pin s pos).ok) (m : Nat → Bool) (hfail : ¬ s.Holds m) :
    ((tuples S (W.pin s pos).place.2).filter fun r =>
        decide (sumTo (fun x => mul (wiringWeight (W.pin s pos).constraints r x) (bitVal (m x)))
          (2 ^ (W.pin s pos).bitVars) = (W.pin s pos).target r)).length * S.length
      ≤ (W.pin s pos).place.2 * S.length ^ (W.pin s pos).place.2 :=
  sum_eq_target_count h2 S hS _ hok m fun h => hfail ((pin_holds W s pos m).1 h).2.2

end Count

/-! ## Parity: affine constraints on the table -/

/-- `Σ_{(p, a) ∈ terms} a · m(p) = c`. -/
structure Affine (R : Type) where
  terms : List (Nat × R)
  c : R

variable {R : Type}

section Ring

variable [LawfulCommRing R]

/-- `Σ_{(p, a)} a · m(p)`. -/
def termsSum (m : Nat → R) : List (Nat × R) → R
  | [] => zero
  | (p, a) :: ts => add (mul a (m p)) (termsSum m ts)

def Affine.Holds (m : Nat → R) (e : Affine R) : Prop := termsSum m e.terms = e.c

def Affine.defect (m : Nat → R) (e : Affine R) : R := sub (termsSum m e.terms) e.c

/-- The constraint's weight at table position `x` when it is weighted by `w`. -/
def termsWeight (w : R) (x : Nat) : List (Nat × R) → R
  | [] => zero
  | (p, a) :: ts => add (if x = p then mul w a else zero) (termsWeight w x ts)

def Affine.weight (w : R) (x : Nat) (e : Affine R) : R := termsWeight w x e.terms

def Affine.target (w : R) (e : Affine R) : R := mul w e.c

/-- The defects as a table: entry `i` the defect of constraint `i`, zero past the list. -/
def affDefects (m : Nat → R) (es : List (Affine R)) : Nat → R :=
  fun i => ((es.map (Affine.defect m))[i]?).getD zero

/-- `W_r(x) = Σ_i eq(r, i) · weight_i(x)`. -/
def affWeight (es : List (Affine R)) (r : List R) (x : Nat) : R :=
  sumTo (fun i => match es[i]? with
    | some e => e.weight (eqTab r i) x
    | none => zero) es.length

/-- `target(r) = Σ_i eq(r, i) · c_i`. -/
def affTarget (es : List (Affine R)) (r : List R) : R :=
  sumTo (fun i => match es[i]? with
    | some e => e.target (eqTab r i)
    | none => zero) es.length

theorem sumTo_zero' (n : Nat) : sumTo (fun _ => (zero : R)) n = zero := by
  induction n with
  | zero => rfl
  | succ k ih => show add (sumTo (fun _ => zero) k) zero = zero; rw [ih, add_zero]

theorem sumTo_sub' (f g : Nat → R) (n : Nat) :
    sumTo (fun x => sub (f x) (g x)) n = sub (sumTo f n) (sumTo g n) := by
  induction n with
  | zero => show zero = sub zero zero; rw [sub_self]
  | succ k ih =>
    show add (sumTo (fun x => sub (f x) (g x)) k) (sub (f k) (g k)) =
      sub (add (sumTo f k) (f k)) (add (sumTo g k) (g k))
    rw [ih, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, add_assoc,
      ← add_assoc (f k), add_comm (f k) (neg (sumTo g k)), add_assoc]

theorem sumTo_extend' (f : Nat → R) {a b : Nat} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → i < b → f i = zero) : sumTo f b = sumTo f a := by
  induction b with
  | zero => have ha : a = 0 := by omega
            subst ha; rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; rfl
    · show add (sumTo f b) (f b) = sumTo f a
      rw [hz b (by omega) (by omega), add_zero]
      exact ih (by omega) fun i h1 h2 => hz i h1 (by omega)

/-- One constraint's weighted sum: `Σ_{x < bound} weight(x) m(x) = w · Σ a m(p)`. -/
theorem termsWeight_sum (m : Nat → R) (w : R) (bound : Nat) :
    ∀ ts : List (Nat × R), (∀ t ∈ ts, t.1 < bound) →
      sumTo (fun x => mul (termsWeight w x ts) (m x)) bound = mul w (termsSum m ts)
  | [], _ => by
    show sumTo (fun x => mul zero (m x)) bound = mul w zero
    rw [sumTo_congr bound (fun x _ => zero_mul (m x)), sumTo_zero', mul_zero]
  | (p, a) :: ts, hb => by
    simp only [termsWeight, termsSum, right_distrib]
    rw [sumTo_add, termsWeight_sum m w bound ts fun t ht => hb t (List.mem_cons_of_mem _ ht),
      wb_sumTo_single _ p bound (hb (p, a) List.mem_cons_self) (fun i _ hi => by
        simp [hi, zero_mul]),
      ite_eq_left rfl, left_distrib, mul_assoc]

theorem affine_single (m : Nat → R) (bound : Nat) (w : R) (e : Affine R)
    (hb : ∀ t ∈ e.terms, t.1 < bound) :
    sub (sumTo (fun x => mul (e.weight w x) (m x)) bound) (e.target w) = mul w (e.defect m) := by
  unfold Affine.weight Affine.target Affine.defect
  rw [termsWeight_sum m w bound e.terms hb, mul_sub]

/-- **The rearrangement.** For constraints whose positions are below `bound` (and at most
`2 ^ |r|` of them), `Σ_i eq(r, i) d_i = Σ_{x < bound} W_r(x) m(x) - target(r)`. -/
theorem affine_rearrangement (m : Nat → R) (es : List (Affine R)) (r : List R) (bound : Nat)
    (hlen : es.length ≤ 2 ^ r.length) (hb : ∀ e ∈ es, ∀ t ∈ e.terms, t.1 < bound) :
    mle (affDefects m es) r =
      sub (sumTo (fun x => mul (affWeight es r x) (m x)) bound) (affTarget es r) := by
  rw [← sum_eq_mul_eq_mle]
  have hext : sumTo (fun i => mul (eqTab r i) (affDefects m es i)) (2 ^ r.length) =
      sumTo (fun i => mul (eqTab r i) (affDefects m es i)) es.length := by
    apply sumTo_extend' _ hlen
    intro i hi _
    have hnone : (es.map (Affine.defect m))[i]? = none := by
      rw [List.getElem?_eq_none]; simp [hi]
    simp [affDefects, hnone, mul_zero]
  rw [hext]
  unfold affWeight affTarget
  have hswap : sumTo (fun x => mul (sumTo (fun i => match es[i]? with
        | some e => e.weight (eqTab r i) x
        | none => zero) es.length) (m x)) bound =
      sumTo (fun i => sumTo (fun x => mul (match es[i]? with
        | some e => e.weight (eqTab r i) x
        | none => zero) (m x)) bound) es.length := by
    rw [← sumTo_comm_local]
    apply sumTo_congr
    intro x _
    rw [← sumTo_mul_right_local]
  rw [hswap, ← sumTo_sub']
  apply sumTo_congr
  intro i hi
  have hget : es[i]? = some es[i] := List.getElem?_eq_getElem hi
  have hdef : affDefects m es i = es[i].defect m := by simp [affDefects, hi]
  rw [hget, hdef]
  exact (affine_single m bound (eqTab r i) es[i] (hb es[i] (List.getElem_mem hi))).symm

/-- `Constraint.equal p q` is `m(p) - m(q) = 0`; `Constraint.fixed p c` is `m(p) = c`. -/
def ofConstraint : Constraint R → Affine R
  | .equal p q => ⟨[(p, one), (q, neg one)], zero⟩
  | .fixed p c => ⟨[(p, one)], c⟩

theorem ofConstraint_defect (m : Nat → R) (c : Constraint R) :
    (ofConstraint c).defect m = c.defect m := by
  cases c with
  | equal p q =>
    show sub (add (mul one (m p)) (add (mul (neg one) (m q)) zero)) zero = sub (m p) (m q)
    rw [neg_mul, one_mul, one_mul, add_zero, sub_zero, sub_eq_add_neg]
  | fixed p c =>
    show sub (add (mul one (m p)) zero) c = sub (m p) c
    rw [one_mul, add_zero]

theorem ofConstraint_weight (w : R) (x : Nat) (c : Constraint R) :
    (ofConstraint c).weight w x = constraintWeight w x c := by
  cases c with
  | equal p q =>
    show add (if x = p then mul w one else zero) (add (if x = q then mul w (neg one) else zero) zero) =
      sub (if x = p then w else zero) (if x = q then w else zero)
    rw [add_zero, mul_one, mul_neg, mul_one, sub_eq_add_neg]
    by_cases hq : x = q
    · simp only [hq, ↓reduceIte]
    · simp only [hq, ↓reduceIte, neg_zero]
  | fixed p c =>
    show add (if x = p then mul w one else zero) zero = if x = p then w else zero
    rw [add_zero, mul_one]

theorem ofConstraint_target (w : R) (c : Constraint R) :
    (ofConstraint c).target w = constraintTarget w c := by
  cases c with
  | equal p q => exact mul_zero w
  | fixed p c => rfl

end Ring

section Domain

variable [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem affine_defect_ne_zero {m : Nat → R} {e : Affine R} (h : ¬ e.Holds m) :
    e.defect m ≠ zero := fun h0 => h (eq_of_sub_eq_zero h0)

/-- **The zero test.** If an affine constraint fails, the weighted sum of the defects vanishes at
no more than an `n / |S|` fraction of the points `r ∈ S^n`. -/
theorem affine_zero_test (S : List R) (hS : S.Nodup) (m : Nat → R) (es : List (Affine R))
    (n : Nat) (hn : es.length ≤ 2 ^ n) (hbad : ∃ e ∈ es, ¬ e.Holds m) :
    ((tuples S n).filter fun r => decide (mle (affDefects m es) r = zero)).length * S.length
      ≤ n * S.length ^ n := by
  obtain ⟨e, he, hfail⟩ := hbad
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he
  have hne : ∃ v, v ∈ [affDefects m es] ∧ ∃ x, x < 2 ^ n ∧ v x ≠ zero := by
    refine ⟨affDefects m es, List.mem_singleton.mpr rfl, i, Nat.lt_of_lt_of_le hi hn, ?_⟩
    have : affDefects m es i = e.defect m := by simp [affDefects, hi, hei]
    rw [this]
    exact affine_defect_ne_zero hfail
  have h := batched_zero_count S hS (affDefects m es) [] n hne
  have hcongr : ((tuples S n).filter fun r => decide (mle (affDefects m es) r = zero)) =
      (tuples S (n + ([] : List (Nat → R)).length)).filter (fun rs => decide
        (linComb (mle (affDefects m es) (rs.take n))
          (([] : List (Nat → R)).map (fun v => mle v (rs.take n))) (rs.drop n) = zero)) := by
    show ((tuples S n).filter _) = (tuples S n).filter _
    apply List.filter_congr
    intro rs hrs
    rw [List.take_of_length_le (Nat.le_of_eq (Dsig.Spine.Wiring.length_of_mem_tuples S n rs hrs))]
    rfl
  rw [hcongr]
  exact h

end Domain

/-! ### Parity over bits -/

section Parity

variable [LawfulCommRing R]

/-- The bits at `ps` XOR to `c`. -/
def parity (ps : List Nat) (c : Bool) : Affine R := ⟨ps.map (·, one), bitVal c⟩

theorem termsSum_parity (h2 : Char2 R) (m : Nat → Bool) :
    ∀ ps : List Nat, termsSum (fun x => bitVal (m x)) (ps.map (·, (one : R))) =
      bitVal (ps.foldr (fun p acc => xor (m p) acc) false)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, termsSum, List.foldr_cons, one_mul, termsSum_parity h2 m ps]
    cases m p <;> cases ps.foldr (fun p acc => xor (m p) acc) false <;>
      simp [bitVal, zero_add, add_zero, h2]

/-- **Parity says XOR.** In characteristic two with `1 ≠ 0`, `parity ps c` holds of a table of
bits exactly when the bits at `ps` XOR to `c`. -/
theorem parity_holds_iff (h2 : Char2 R) (h01 : (one : R) ≠ zero) (m : Nat → Bool)
    (ps : List Nat) (c : Bool) :
    (parity ps c : Affine R).Holds (fun x => bitVal (m x)) ↔
      ps.foldr (fun p acc => xor (m p) acc) false = c := by
  unfold Affine.Holds parity
  simp only
  rw [termsSum_parity h2 m ps]
  cases ps.foldr (fun p acc => xor (m p) acc) false <;> cases c <;>
    simp [bitVal, h01, Ne.symm h01]

end Parity

end Dsig.Verifier.WiringForms
