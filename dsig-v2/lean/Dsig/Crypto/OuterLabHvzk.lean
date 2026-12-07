/-!
# `Dsig.Crypto.OuterLabHvzk` — exact rejection sampling for the `SLBZ` masks

Scope. The `OuterLab` proof in `crates/dsig-lattice-pcs/src/outer_lab.rs` is **not**
zero-knowledge, and nothing here claims it is. This file mechanizes the exact (statistical
distance `0`) rejection-sampling facts that a zero-knowledge composition rests on, and the
parity-mask rejection that `SLBZ` implements (`crates/dsig-compress/src/labinius71.rs`,
`SlabLaBinius71ZkShape::parity_accept_max`, `ZK_PARITY_ABORT_LOG2`):

1. `rejection_accepted_count` (generic rejection sampling, counting form). A proposal law gives
   `z` weight `g z`; each unit of weight `j < g z` is paired with a uniform coin `u < M`, and the
   pair is accepted iff `j * M + u < f z` (acceptance probability `f z / (M * g z)`). If
   `f z <= M * g z` then exactly `f z` of the `g z * M` outcomes for `z` are accepted, so with
   total proposal weight `G` the accepted output has law `f z / (G * M)`: it does not depend on
   the proposal `g` (hence not on any secret it encodes), and the acceptance rate is
   `(sum f) / (G * M)`.
2. `parity_box_preimage_exists` / `parity_box_preimage_unique`: the blinded parity
   `P' = X + 2 m`, `m ∈ [-M, M]`, accepted iff `|P'| <= L = 2M - B` where `|X| <= B`. Every `v`
   with `|v| <= L` and `v ≡ X (mod 2)` has exactly one mask preimage, so for a uniform mask the
   accepted `P'` is uniform on that parity class: it depends on `X` only through `X mod 2`, which
   the verifier recomputes from public data.
3. `parity_box_rejected_count_le`: at most `B + 1` of the `2M + 1` masks are rejected, which over
   `162` coordinates gives the abort bound `162 (B + 1) / (2M + 1) <= 2^-12` used to size `M`.
-/

namespace Dsig.Crypto.OuterLabHvzk

/-! ## Counting helpers over `List.range` -/

theorem count_lt_add (c f : Nat) :
    ∀ n : Nat, ((List.range n).filter (fun u => decide (c + u < f))).length = min n (f - c) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : c + n < f
    · simp [h]; omega
    · simp [h]; omega

/-- Accepted outcomes among the first `g` proposal units: `min f (M * g)`. -/
theorem accepted_units (f M : Nat) :
    ∀ g : Nat,
      ((List.range g).flatMap
          (fun j => (List.range M).filter (fun u => decide (j * M + u < f)))).length
        = min f (M * g) := by
  intro g
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [count_lt_add (g * M) f M]
    rw [Nat.mul_succ]
    have hc : g * M = M * g := Nat.mul_comm g M
    rw [hc]
    omega

/-- Rejection sampling is exact: if `f z <= M * g z`, exactly `f z` of the `g z * M`
(unit, coin) outcomes proposing `z` are accepted, whatever the proposal weight `g z`. -/
theorem rejection_accepted_count (f g M : Nat) (hdom : f ≤ M * g) :
    ((List.range g).flatMap
        (fun j => (List.range M).filter (fun u => decide (j * M + u < f)))).length = f := by
  rw [accepted_units]
  omega

/-- Secret independence: two proposals `g`, `g'` (e.g. the masked distribution centred at two
different secrets) that are both `M`-dominating give identical accepted counts for every `z`. -/
theorem rejection_output_independent (f g g' M : Nat) (h : f ≤ M * g) (h' : f ≤ M * g') :
    ((List.range g).flatMap
        (fun j => (List.range M).filter (fun u => decide (j * M + u < f)))).length
      = ((List.range g').flatMap
        (fun j => (List.range M).filter (fun u => decide (j * M + u < f)))).length := by
  rw [rejection_accepted_count f g M h, rejection_accepted_count f g' M h']

/-! ## The `SLBZ` uniform-box parity rejection -/

/-- Existence: every acceptable `v` of `X`'s parity class has a mask preimage in `[-M, M]`. -/
theorem parity_box_preimage_exists (X B M v : Int) (hX1 : -B ≤ X) (hX2 : X ≤ B)
    (hv1 : -(2 * M - B) ≤ v) (hv2 : v ≤ 2 * M - B) (hpar : v % 2 = X % 2) :
    ∃ m : Int, -M ≤ m ∧ m ≤ M ∧ X + 2 * m = v := by
  refine ⟨(v - X) / 2, ?_, ?_, ?_⟩ <;> omega

/-- Uniqueness: the mask preimage of an accepted value is unique. -/
theorem parity_box_preimage_unique (X v m m' : Int) (h : X + 2 * m = v) (h' : X + 2 * m' = v) :
    m = m' := by
  omega

/-- Accepted values always lie in `X`'s parity class (the class the verifier checks). -/
theorem parity_box_parity (X m : Int) : (X + 2 * m) % 2 = X % 2 := by
  omega

/-- Rejection predicate on the `i`-th mask `m = i - M` (`i < 2M + 1`). -/
def rejected (X B M : Int) (i : Nat) : Bool :=
  decide (2 * M - B < X + 2 * ((i : Int) - M)) || decide (X + 2 * ((i : Int) - M) < -(2 * M - B))

theorem count_filter_or_le (p q : Nat → Bool) :
    ∀ n : Nat, ((List.range n).filter (fun i => p i || q i)).length
      ≤ ((List.range n).filter p).length + ((List.range n).filter q).length := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append]
    cases hp : p n <;> cases hq : q n <;> simp [hp, hq] <;> omega

theorem count_ge (t : Nat) : ∀ n : Nat,
    ((List.range n).filter (fun i => decide (t ≤ i))).length = n - t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : t ≤ n
    · simp [h]; omega
    · simp [h]; omega

theorem count_lt (t : Nat) : ∀ n : Nat,
    ((List.range n).filter (fun i => decide (i < t))).length = min n t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < t
    · simp [h]; omega
    · simp [h]; omega

theorem filter_length_mono (p q : Nat → Bool) (hpq : ∀ i, p i = true → q i = true) :
    ∀ n : Nat, ((List.range n).filter p).length ≤ ((List.range n).filter q).length := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append]
    cases hp : p n <;> cases hq : q n
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · exact absurd (hpq n hp) (by simp [hq])
    · simp [hp, hq]; omega

/-- At most `B + 1` of the `2M + 1` masks are rejected when `|X| <= B <= 2M`. -/
theorem parity_box_rejected_count_le (X B M : Int) (hX1 : -B ≤ X) (hX2 : X ≤ B) (hB : 0 ≤ B)
    (hBM : B ≤ 2 * M) :
    (((List.range (2 * M + 1).toNat).filter (rejected X B M)).length : Int) ≤ B + 1 := by
  -- High side: `i >= hiT`; low side: `i < loT` (thresholds as naturals).
  let hiT : Nat := ((2 * M - B - X) / 2 + 1 + M).toNat
  let loT : Nat := ((-(2 * M - B) - X + 1) / 2 + M).toNat
  have hsplit : ∀ i, rejected X B M i = true →
      (decide (hiT ≤ i) || decide (i < loT)) = true := by
    intro i hi
    simp only [rejected, Bool.or_eq_true, decide_eq_true_eq] at hi
    simp only [Bool.or_eq_true, decide_eq_true_eq, hiT, loT]
    omega
  have h1 := filter_length_mono (rejected X B M) (fun i => decide (hiT ≤ i) || decide (i < loT))
    hsplit (2 * M + 1).toNat
  have h2 := count_filter_or_le (fun i => decide (hiT ≤ i)) (fun i => decide (i < loT))
    (2 * M + 1).toNat
  rw [count_ge, count_lt] at h2
  have : (((2 * M + 1).toNat - hiT : Nat) : Int) + ((min (2 * M + 1).toNat loT : Nat) : Int)
      ≤ B + 1 := by
    simp only [hiT, loT]
    omega
  omega

end Dsig.Crypto.OuterLabHvzk
