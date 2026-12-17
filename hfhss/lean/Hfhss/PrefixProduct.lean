import Hfhss.BonsaiContinuation
import Hfhss.RepeatedView

/-!
# Two prefix cells from one linear query on enrolled products

Model the scalar checked by the two-alternative prefix dictionary experiment.
Bits are in prefix order. The first bit has weight one. The consumer needs
authenticated bits, their pairwise products and a proof that the indicated
linear combination of those values is zero modulo the scalar order. Mere
existence of a commitment opening does not imply these hypotheses.
-/

namespace Hfhss.PrefixProduct

abbrev Word := List Bool

def bit (x : Word) (i : Nat) : Int := (x[i]?.getD false).toInt
def code : Word → Int
  | [] => 0
  | b :: bs => b.toInt + 2 * code bs

theorem code_bounds (x : Word) : 0 ≤ code x ∧ code x < (↑(2 ^ x.length : Nat) : Int) := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    rw [code, List.length_cons, Nat.pow_succ, Int.natCast_mul]
    cases b <;> simp [Bool.toInt] at ih ⊢ <;> omega

theorem code_injective {x y : Word} (len : x.length = y.length) (eq : code x = code y) :
    x = y := by
  induction x generalizing y with
  | nil => simpa using (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons b bs ih =>
    cases y with
    | nil => simp at len
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases b <;> cases c <;> simp [code, Bool.toInt] at eq ⊢ <;> first | omega | exact ih len (by omega)

/-- Sum over coordinates strictly below the public depth. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => total n f + f n

private theorem total_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem total_add (d : Nat) (f g : Nat → Int) :
    total d (fun i => f i + g i) = total d f + total d g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [total, ih]; omega

private theorem total_scale (d : Nat) (f : Nat → Int) (k : Int) :
    total d (fun i => f i * k) = total d f * k := by
  induction d with
  | zero => simp [total]
  | succ d ih => simp [total, ih, Int.add_mul]

private theorem total_head (n : Nat) (f : Nat → Int) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total, Int.add_assoc]

def weight (k i : Nat) : Int := if i < k then 2^i else 0

theorem weighted_prefix (x : Word) (k d : Nat) (fit : k ≤ d) (live : d ≤ x.length) :
    total d (fun i => weight k i * bit x i) = code (x.take k) := by
  induction d generalizing x k with
  | zero =>
    have : k = 0 := by omega
    simp [this, total, code]
  | succ d ih =>
    cases x with
    | nil => simp at live
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at live
      rw [total_head]
      cases k with
      | zero =>
        rw [show total d (fun i => weight 0 (i+1) * bit (b :: bs) (i+1)) =
            total d (fun i => weight 0 i * bit bs i) from
            total_congr (by intro i hi; simp [weight]), ih bs 0 (by omega) live]
        simp [weight, code]
      | succ k =>
        have shift : total d (fun i => weight (k+1) (i+1) * bit (b :: bs) (i+1)) =
            total d (fun i => (weight k i * bit bs i) * 2) := by
          apply total_congr
          intro i hi
          simp [weight, bit, Int.pow_succ]
          split <;> grind
        rw [shift, total_scale d (fun i => weight k i * bit bs i), ih bs k (by omega) live]
        simp [code, weight, bit, Int.mul_comm]

/-- Representation condition on the mixed columns in the same release as x.
Take canonical 0/1 representatives after establishing field equality. -/
def Products (d : Nat) (x : Word) (z : Nat → Nat → Int) : Prop :=
  ∀ i j, i < j → j < d → z i j = bit x i * bit x j

/-- Constant, single columns (including the Boolean diagonal), and one mixed
column per unordered pair. We group by the larger index j. -/
def linear (d : Nat) (u v : Int) (f g : Nat → Int) (x : Word) (z : Nat → Nat → Int) : Int :=
  u*v + total d (fun i => (u*g i + v*f i + f i*g i) * bit x i) +
    total d (fun j => total j (fun i => (f i*g j + f j*g i) * z i j))

theorem linear_eq {d : Nat} {x : Word} {z : Nat → Nat → Int} (ok : Products d x z)
    (u v : Int) (f g : Nat → Int) :
    linear d u v f g x z =
      (u + total d (fun i => f i * bit x i)) * (v + total d (fun i => g i * bit x i)) := by
  induction d with
  | zero => simp [linear, total]
  | succ n ih =>
    have cross : total n (fun i => (f i * g n + f n * g i) * z i n) =
        total n (fun i => f i * bit x i) * (g n * bit x n) +
        total n (fun i => g i * bit x i) * (f n * bit x n) := by
      rw [← total_scale, ← total_scale, ← total_add]
      apply total_congr
      intro i hi
      rw [ok i n hi (by omega)]
      grind
    have diag : bit x n * bit x n = bit x n := by
      unfold bit
      cases (x[n]?.getD false) <;> decide
    specialize ih (fun i j hij hj => ok i j hij (by omega))
    unfold linear at ih ⊢
    simp only [total, cross]
    grind

/-- The integer representative of the MSM's message coefficient. -/
def aggregate (d : Nat) (a b x : Word) (z : Nat → Nat → Int) : Int :=
  linear d (-code a) (-code b) (weight a.length) (weight b.length) x z

def residual (x a : Word) : Int := code (x.take a.length) - code a

def Cell (x a : Word) : Prop := x.take a.length = a

variable {d q : Nat} {a b x : Word} {z : Nat → Nat → Int}

theorem aggregate_eq (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) :
    aggregate d a b x z = residual x a * residual x b := by
  rw [aggregate, linear_eq ok, weighted_prefix x _ _ ha live, weighted_prefix x _ _ hb live]
  unfold residual
  grind

theorem residual_zero (fit : a.length ≤ x.length) : residual x a = 0 ↔ Cell x a := by
  unfold residual Cell
  rw [Int.sub_eq_zero]
  exact ⟨code_injective (by simp [List.length_take, Nat.min_eq_left fit]), congrArg code⟩

theorem residual_bound (fit : a.length ≤ x.length) :
    (residual x a).natAbs < 2 ^ a.length := by
  have h := code_bounds (x.take a.length)
  rw [List.length_take, Nat.min_eq_left fit] at h
  have := code_bounds a
  unfold residual
  omega

/-- The commitment check can operate on a different integer representative.
The consumer must establish that it agrees with the specified MSM modulo q. -/
def OpensZero (q d : Nat) (a b x : Word) (z : Nat → Nat → Int) : Prop :=
  aggregate d a b x z % (q : Int) = 0

/-- The signed product is strictly smaller in magnitude than the modulus.
This version needs no primality. A 32-bit public depth uses at most 64 bits
of magnitude even when the two cells coincide. -/
theorem opensZero_iff (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) (large : 2 ^ (a.length + b.length) ≤ q) :
    OpensZero q d a b x z ↔ Cell x a ∨ Cell x b := by
  have ax := Nat.le_trans ha live
  have bx := Nat.le_trans hb live
  have bound : (residual x a * residual x b).natAbs < (q : Int).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.pow_add] at large
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_lt (residual_bound ax) (residual_bound bx)) large
  rw [OpensZero, aggregate_eq live ha hb ok, ← Int.dvd_iff_emod_eq_zero,
      ← residual_zero ax, ← residual_zero bx, ← Int.mul_eq_zero]
  exact ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h bound,
    fun h => by rw [h]; exact Int.dvd_zero _⟩

/-- If multiplication modulo q has no zero divisors, bounding each factor
separately suffices. This can cover longer prefixes with the same modulus. -/
theorem opensZero_iff_domain (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) (large : 2 ^ d ≤ q)
    (domain : ∀ u v : Int, (q : Int) ∣ u*v → (q : Int) ∣ u ∨ (q : Int) ∣ v) :
    OpensZero q d a b x z ↔ Cell x a ∨ Cell x b := by
  have lift {c : Word} (hc : c.length ≤ d) (h : (q : Int) ∣ residual x c) :
      residual x c = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (residual_bound (Nat.le_trans hc live))
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) hc) large)
  rw [OpensZero, aggregate_eq live ha hb ok, ← Int.dvd_iff_emod_eq_zero,
      ← residual_zero (Nat.le_trans ha live), ← residual_zero (Nat.le_trans hb live)]
  constructor
  · exact fun h => (domain _ _ h).imp (lift ha) (lift hb)
  · intro h
    rw [Int.mul_eq_zero.mpr h]
    exact Int.dvd_zero _

/-- A public verifier may certify just a sufficient cover for the claimed
answer. It needs the same answer throughout each retained cell. -/
theorem certified {Y : Type} {run : Word → Y} {answer : Y}
    (onA : ∀ w, w.length = x.length → Cell w a → run w = answer)
    (onB : ∀ w, w.length = x.length → Cell w b → run w = answer)
    (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) (large : 2 ^ (a.length + b.length) ≤ q)
    (zero : OpensZero q d a b x z) : run x = answer :=
  ((opensZero_iff live ha hb ok large).mp zero).elim (onA x rfl) (onB x rfl)

/-- In a correctly linked one-hot tree, a node's scalar is the indicator
that the hot leaf falls below it. This comparison is at the level of words,
independent of whether a leaf index is big-endian or little-endian. -/
def node (x a : Word) : Int := if x.take a.length = a then 1 else 0

theorem tree_iff (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) (large : 2 ^ (a.length + b.length) ≤ q)
    (apart : ¬ (Cell x a ∧ Cell x b)) :
    node x a + node x b = 1 ↔ OpensZero q d a b x z := by
  rw [opensZero_iff live ha hb ok large]
  unfold Cell at apart ⊢
  unfold node
  split <;> split <;> grind

/-- Repeating one case is valid for the quadratic test. Repeating its node
in a sum of one-hot indicators would count the same leaf twice. -/
theorem overlap (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : Products d x z) (left : Cell x a) (right : Cell x b) :
    node x a + node x b = 2 ∧ OpensZero q d a b x z := by
  constructor
  · unfold Cell at left right
    simp [node, left, right]
  · rw [OpensZero, aggregate_eq live ha hb ok,
      (residual_zero (Nat.le_trans ha live)).mpr left, Int.zero_mul, Int.zero_emod]

/-- Even a Boolean mixed column can forge a disjoint two-cell test if it
isn't linked to the same bits. The enrolled word is 11, with product 1. -/
theorem unlinked_column (q : Nat) :
    OpensZero q 2 [false] [true,false] [true,true] (fun _ _ => 0) ∧
    ¬ (Cell [true,true] [false] ∨ Cell [true,true] [true,false]) ∧
    ¬ Products 2 [true,true] (fun _ _ => 0) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · change (0 : Int) % (q : Int) = 0
    exact Int.zero_emod _
  · unfold Cell
    decide
  · have bad := h 0 1 (by decide) (by decide)
    exact (by decide : (0 : Int) ≠ 1) bad

/-- Model the d bits covered by a dictionary, leaving any longer hidden
suffix out of the recovery claim below. -/
abbrev Key (d : Nat) := {w : Word // w.length = d}

def columns (x : Word) (i j : Nat) : Int := bit x i * bit x j

/-- Modulus four fits every two-bit code. It still kills the square of
the nonzero residual two, even with honest products. -/
theorem small_composite :
    OpensZero 4 2 [false,false] [false,false] [false,true] (columns [false,true]) ∧
    ¬ Cell [false,true] [false,false] := by
  unfold OpensZero Cell
  decide

private theorem total_mod {n : Nat} {f g : Nat → Int} {m : Int}
    (eq : ∀ i, i < n → f i % m = g i % m) :
    total n f % m = total n g % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, Int.add_emod, Int.add_emod (total n g),
      ih (fun i hi => eq i (by omega)), eq n (by omega)]

/-- Field-valued columns need only match the correct products modulo q.
Congruence of the entire aggregate follows from the two nested sums. -/
theorem aggregate_mod
    (ok : ∀ i j, i < j → j < d → z i j % (q : Int) = columns x i j % (q : Int)) :
    aggregate d a b x z % (q : Int) = aggregate d a b x (columns x) % (q : Int) := by
  unfold aggregate linear
  have add {c r s m : Int} (h : r % m = s % m) : (c + r) % m = (c + s) % m := by
    rw [Int.add_emod, Int.add_emod c s, h]
  apply add
  apply total_mod
  intro j hj
  apply total_mod
  intro i hi
  rw [Int.mul_emod, Int.mul_emod _ (columns x i j), ok i j hi hj]

theorem opensZero_iff_mod (live : d ≤ x.length) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (ok : ∀ i j, i < j → j < d → z i j % (q : Int) = columns x i j % (q : Int))
    (large : 2 ^ (a.length + b.length) ≤ q) :
    OpensZero q d a b x z ↔ Cell x a ∨ Cell x b := by
  rw [OpensZero, aggregate_mod ok]
  exact opensZero_iff live ha hb (fun _ _ _ _ => rfl) large


def accepts (q : Nat) (a b : Word) (x : Key d) : Bool :=
  decide (aggregate d a b x.val (columns x.val) % (q : Int) = 0)

theorem accepts_iff (x : Key d) (ha : a.length ≤ d) (hb : b.length ≤ d)
    (large : 2 ^ (a.length + b.length) ≤ q) :
    accepts q a b x = true ↔ Cell x.val a ∨ Cell x.val b := by
  rw [accepts, decide_eq_true_iff]
  exact opensZero_iff (Nat.le_of_eq x.property.symm) ha hb (fun _ _ _ _ => rfl) large

open BonsaiContinuation

/-- For a fixed public cover, the membership bit suffices for a decision
that only releases a result on success. Nothing follows about the run
outside the certified cells. -/
theorem fixed_cover {Y : Type} {run : Word → Y} {answer : Y}
    (onA : ∀ w : Key d, Cell w.val a → run w.val = answer)
    (onB : ∀ w : Key d, Cell w.val b → run w.val = answer)
    (ha : a.length ≤ d) (hb : b.length ≤ d) (large : 2 ^ (a.length + b.length) ≤ q) :
    Adequate (accepts (d := d) q a b)
      (observe fun x => if accepts q a b x then some (run x.val) else none) := by
  have release (w : Key d) (h : accepts q a b w = true) : run w.val = answer :=
    ((accepts_iff w ha hb large).mp h).elim (onA w) (onB w)
  apply (observe_iff _ _).mpr
  intro x y same
  by_cases h : accepts q a b x = true
  · have k := same.symm.trans h
    simp [h, k, release x h, release y k]
  · simp [← same, h]

/-- A single case is encoded by squaring its residual. -/
def probe (q : Nat) (a x : Key d) := accepts q a.val a.val x

theorem probe_iff (large : 2 ^ (d+d) ≤ q) (a x : Key d) :
    probe q a x = true ↔ x = a := by
  rw [probe, accepts_iff x (Nat.le_of_eq a.property) (Nat.le_of_eq a.property) (by simpa [a.property] using large)]
  simp [Cell, a.property, ← x.property, Subtype.ext_iff]

/-- If the consumer can choose arbitrary single cells after the label is
fixed, keeping only that label requires retaining the entire d-bit key. -/
theorem all_probes {H Y : Type} (large : 2 ^ (d+d) ≤ q)
    (label : Key d → H) (run : Key d → Y) :
    (∀ a : Key d, Adequate label (observe (fun x => (run x, probe q a x)))) ↔
      Function.Injective label := by
  apply separating_queries label run (probe q)
  intro x y eq
  exact (probe_iff large y x).mp ((eq y).trans ((probe_iff large y y).mpr rfl))

open RepeatedView

/-- Even with constant authorized output, an observable hit flag exposes
a single-cell query. This is a hypothetical interface, not a statement
that the fixed public cover allows arbitrary probes. -/
def flagged (q : Nat) (x : Key d) : Service (Key d) Unit Bool where
  answer _ _ := ()
  extra _ a := ⟨[probe q a x], by simp⟩

def once (a : Key d) : Verifier (Key d) Unit Bool
  | [] => some a
  | _ => none

theorem visible_probes (large : 2 ^ (d+d) ≤ q) (x y : Key d) :
    (∀ a, SameView (once a) (flagged q x) (flagged q y)) ↔ x = y := by
  constructor
  · intro agree
    have mass := ((sameView_iff _ _ _).mp (agree y) [] y (by simp [prob]) rfl).2 true
    by_cases h : x = y
    · exact h
    have miss := mt (probe_iff large y x).mp h
    have hit := (probe_iff large y y).mpr rfl
    simp [flagged, Law.mass, miss, hit] at mass
    have bad := congrArg (fun t : Rat => t * 1) mass
    simp only [Rat.div_mul_cancel (b := 1) (by decide)] at bad
    exact False.elim ((by decide : (0 : Rat) ≠ 1) bad)
  · rintro rfl a h
    rfl

end Hfhss.PrefixProduct
