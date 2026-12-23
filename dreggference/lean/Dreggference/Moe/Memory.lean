-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Window

/-!
# The memory of a gated delta net

A head keeps a matrix `S` of `n` keys by `m` values and at each token makes `S := α S + k δᵀ`, where `δ = β (v - α Sᵀ k)`, and reads
`Sᵀ q` (`dreggference_moe_verify::memory`). `α`, `β`, `q`, `k` and `v` come from products the receipt proves.

**Exact in integers.** Rounding `α S` at each step would leave a rounding in every cell. The Rust keeps `g S` instead, for a gain `g`
that grows as the memory decays: with `g' α = g` the step is `g' S' = g S + k (g' δ)ᵀ`, a sum of integers (`undecayed`). The division by
the gain is at the read, one for each value read. `read_fits` bounds the read, so it is done in 64-bit words.

**Without the matrix.** The check of a claimed read `y = Sᵀ q` at a random `v` needs `S v` only: `n` numbers, brought up to date by
two dot products a token (`track_eq`). `reads_bound`: for a sequence of writes, however many reads are claimed, if one of them is
false then all pass at no more than `|E|^(m-1)` of the `|E|^m` points `v`. No value of an earlier or later state has to be opened. This is for
a proof that commits its activations. A receipt that has them in the clear carries no reads: at the width of 128 the verifier
recomputes them in about twice the time of the check, and claims of them would be most of the receipt.
-/

namespace Dreggference.Moe.Memory
open Dsig.Piop CommRingOps LawfulCommRing
open Window (countP_le_one)
set_option autoImplicit false

variable {R : Type} [LawfulCommRing R]

/-- `∑ i < n, f i`. -/
def sum : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (sum n f) (f n)

theorem sum_congr_lt {n : Nat} {f g : Nat → R} (h : ∀ i < n, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, f i = g i) : sum n f = sum n g := sum_congr_lt fun i _ => h i

theorem sum_add (n : Nat) (f g : Nat → R) : sum n (fun i => add (f i) (g i)) = add (sum n f) (sum n g) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [sum, ih, add_add_add_comm]; rfl

theorem mul_sum (n : Nat) (c : R) (f : Nat → R) : mul c (sum n f) = sum n fun i => mul c (f i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih => rw [sum, left_distrib, ih]; rfl

theorem sum_mul (n : Nat) (c : R) (f : Nat → R) : mul (sum n f) c = sum n fun i => mul (f i) c := by
  rw [mul_comm, mul_sum]
  exact sum_congr fun _ => mul_comm ..

theorem sum_zero (n : Nat) : sum n (fun _ => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, add_zero]

theorem sum_swap (n m : Nat) (f : Nat → Nat → R) : sum n (fun i => sum m (f i)) = sum m fun j => sum n fun i => f i j := by
  induction n with
  | zero => exact (sum_zero m).symm
  | succ n ih => simp only [sum, ih, sum_add]

/-- One token's change of the memory. -/
structure Write (R : Type) where
  decay : R
  key : Nat → R
  value : Nat → R

/-- The memory after some writes, the last one first. -/
def state : List (Write R) → Nat → Nat → R
  | [], _, _ => zero
  | w :: ws, i, j => add (mul w.decay (state ws i j)) (mul (w.key i) (w.value j))

/-- `Sᵀ q`. -/
def read (n : Nat) (ws : List (Write R)) (q : Nat → R) (j : Nat) : R := sum n fun i => mul (q i) (state ws i j)

/-! ## The gain -/

/-- The step of `g S`: no decay, and the value under the new gain. -/
theorem undecayed {g g' α : R} (gain : mul g' α = g) (s k δ : R) :
    mul g' (add (mul α s) (mul k δ)) = add (mul g s) (mul k (mul g' δ)) := by
  rw [left_distrib, ← mul_assoc, gain, ← mul_assoc, ← mul_assoc, mul_comm g' k]

/-- Writes with the gain after each: `g` is the gain before, one at the start. -/
def Gains : List (Write R × R) → Prop
  | [] => True
  | [(w, g)] => mul g w.decay = one
  | (w, g) :: (w', g') :: ws => mul g w.decay = g' ∧ Gains ((w', g') :: ws)

/-- The writes the Rust makes. -/
def lifted (ws : List (Write R × R)) : List (Write R) := ws.map fun p => ⟨one, p.1.key, fun j => mul p.2 (p.1.value j)⟩

/-- The integers kept are the memory times its gain. -/
theorem lifted_state : ∀ (ws : List (Write R × R)) (w : Write R) (g : R), Gains ((w, g) :: ws) → ∀ i j,
    state (lifted ((w, g) :: ws)) i j = mul g (state (w :: ws.map Prod.fst) i j)
  | [], w, g, _, i, j => by
    simp only [lifted, List.map_cons, List.map_nil, state, mul_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, mul_comm g]
  | (w', g') :: ws, w, g, h, i, j => by
    have ih := lifted_state ws w' g' h.2 i j
    rw [List.map_cons, state, undecayed h.1, ← ih]
    simp only [lifted, List.map_cons, state, one_mul]

/-! ## The size of a read -/

/-- Integers as such a ring. -/
instance : LawfulCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem two_mul_le (a b : Int) : 2 * (a * b) ≤ a * a + b * b ∧ -(a * a + b * b) ≤ 2 * (a * b) := by
  have h := sq_nonneg (a - b)
  have h' := sq_nonneg (a + b)
  have e : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]; omega
  have e' : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]; omega
  omega

/-- Rows whose squares sum to at most `N` have a product of at most `N`. -/
theorem dot_le (n : Nat) (a b : Nat → Int) (N : Int) (ha : sum n (fun i => a i * a i) ≤ N) (hb : sum n (fun i => b i * b i) ≤ N) :
    (sum n fun i => a i * b i) ≤ N ∧ -N ≤ sum n fun i => a i * b i := by
  have h : ∀ n, 2 * sum n (fun i => a i * b i) ≤ sum n (fun i => a i * a i) + sum n (fun i => b i * b i) ∧
      -(sum n (fun i => a i * a i) + sum n fun i => b i * b i) ≤ 2 * sum n fun i => a i * b i := by
    intro n
    induction n with
    | zero => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    | succ n ih =>
      have t := two_mul_le (a n) (b n)
      simp only [sum, show ∀ x y : Int, CommRingOps.add x y = x + y from fun _ _ => rfl]
      omega
  have := h n
  omega

/-- The sum of a bound on each write's values. -/
def load : List (Write Int × Int) → Int
  | [] => 0
  | (_, d) :: ws => load ws + d

/-- A read of undecayed writes, by a key of the writes' size, is at most `N` times their load. -/
theorem read_fits (n : Nat) (N : Int) (q : Nat → Int) (hq : sum n (fun i => q i * q i) ≤ N) (j : Nat) : ∀ ws : List (Write Int × Int),
    (∀ p ∈ ws, p.1.decay = 1 ∧ sum n (fun i => p.1.key i * p.1.key i) ≤ N ∧ (p.1.value j).natAbs ≤ p.2) →
    (read n (ws.map Prod.fst) q j).natAbs ≤ N * load ws
  | [], _ => by
    have : read n [] q j = (0 : Int) := (sum_congr fun i => mul_zero (q i)).trans (sum_zero n)
    rw [List.map_nil, this, load, Int.mul_zero]; exact Int.le_refl 0
  | (w, d) :: ws, h => by
    have ih := read_fits n N q hq j ws fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, hk, hv⟩ := h (w, d) List.mem_cons_self
    have e : read n (((w, d) :: ws).map Prod.fst) q j = read n (ws.map Prod.fst) q j + (sum n fun i => q i * w.key i) * w.value j := by
      show sum n _ = CommRingOps.add _ (CommRingOps.mul _ _)
      rw [sum_mul, read, ← sum_add]
      refine sum_congr fun i => ?_
      show q i * (w.decay * _ + w.key i * w.value j) = q i * _ + q i * w.key i * w.value j
      rw [show w.decay = 1 from h1, Int.one_mul, Int.mul_add, Int.mul_assoc]
    have dot := dot_le n q w.key N hq hk
    have step : (((sum n fun i => q i * w.key i) * w.value j).natAbs : Int) ≤ N * d := by
      rw [Int.natAbs_mul, Int.natCast_mul]
      exact Int.mul_le_mul (by omega) hv (Int.natCast_nonneg _) (by omega)
    rw [e, load, Int.mul_add]
    omega

/-! ## Reads against a projection -/

/-- `S v`, from the writes. -/
def track (m : Nat) (v : Nat → R) : List (Write R) → Nat → R
  | [], _ => zero
  | w :: ws, i => add (mul w.decay (track m v ws i)) (mul (w.key i) (sum m fun j => mul (w.value j) (v j)))

theorem track_eq (m : Nat) (v : Nat → R) (i : Nat) : ∀ ws : List (Write R), track m v ws i = sum m fun j => mul (state ws i j) (v j)
  | [] => by simp only [track, state, zero_mul, sum_zero]
  | w :: ws => by
    simp only [track, state, track_eq m v i ws, right_distrib, sum_add, mul_sum, mul_assoc]

theorem read_dot (n m : Nat) (ws : List (Write R)) (q v : Nat → R) :
    (sum m fun j => mul (read n ws q j) (v j)) = sum n fun i => mul (q i) (track m v ws i) := by
  simp only [read, sum_mul, track_eq, mul_sum, mul_assoc]
  exact sum_swap m n _

/-- `v` with another coordinate. -/
def put (m : Nat) (v : Nat → R) (r : R) (j : Nat) : R := if j = m then r else v j

/-- Every point of `E^m`. Coordinates from `m` on are zero. -/
def points (E : List R) : Nat → List (Nat → R)
  | 0 => [fun _ => zero]
  | m + 1 => (points E m).flatMap fun v => E.map (put m v)

theorem points_length (E : List R) (m : Nat) : (points E m).length = E.length ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [points, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

theorem sum_put (m : Nat) (c v : Nat → R) (r : R) :
    (sum (m + 1) fun j => mul (c j) (put m v r j)) = add (sum m fun j => mul (c j) (v j)) (mul (c m) r) := by
  rw [sum, sum_congr_lt (g := fun j => mul (c j) (v j)) fun j hj => by rw [put, ite_eq_right (by omega)], put, ite_eq_left rfl]

section
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A linear form that is not zero vanishes at no more than `|E|^(m-1)` points. -/
theorem form_roots (E : List R) (nd : E.Nodup) (c : Nat → R) : ∀ m : Nat, (∃ j < m, c j ≠ zero) →
    (points E m).countP (fun v => decide ((sum m fun j => mul (c j) (v j)) = zero)) ≤ E.length ^ (m - 1)
  | 0, ⟨_, h, _⟩ => by omega
  | m + 1, h => by
    by_cases last : c m = zero
    · have some : ∃ j < m, c j ≠ zero := by
        obtain ⟨j, hj, hc⟩ := h
        exact ⟨j, by have : j ≠ m := fun e => hc (e ▸ last); omega, hc⟩
      have ih := form_roots E nd c m some
      have walk : ∀ P : List (Nat → R), (P.flatMap fun v => E.map (put m v)).countP
          (fun v => decide ((sum (m + 1) fun j => mul (c j) (v j)) = zero)) =
          E.length * P.countP fun v => decide ((sum m fun j => mul (c j) (v j)) = zero) := by
        intro P
        induction P with
        | nil => simp
        | cons v P ih =>
          rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, List.countP_cons]
          have : ((fun v => decide ((sum (m + 1) fun j => mul (c j) (v j)) = zero)) ∘ put m v) =
              fun _ => decide ((sum m fun j => mul (c j) (v j)) = zero) := by
            funext r
            simp only [Function.comp, sum_put, last, zero_mul, add_zero]
          rw [this, Nat.mul_add]
          split <;> simp_all <;> omega
      rw [points, walk, Nat.add_sub_cancel]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by obtain ⟨j, hj, _⟩ := some; omega⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ ih
    · have walk : ∀ P : List (Nat → R), (P.flatMap fun v => E.map (put m v)).countP
          (fun v => decide ((sum (m + 1) fun j => mul (c j) (v j)) = zero)) ≤ P.length := by
        intro P
        induction P with
        | nil => simp
        | cons v P ih =>
          rw [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons, Nat.add_comm]
          refine Nat.add_le_add ih (countP_le_one nd fun r _ s _ hr hs => ?_)
          have hr := of_decide_eq_true hr
          have hs := of_decide_eq_true hs
          rw [sum_put] at hr hs
          exact LawfulIntegralDomain.mul_left_cancel last (add_left_cancel (hr.trans hs.symm))
      have := walk (points E m)
      rwa [points_length] at this

/-- A read claimed after some writes. -/
structure Read (R : Type) where
  writes : List (Write R)
  key : Nat → R
  value : Nat → R

def Read.True (n m : Nat) (r : Read R) : Prop := ∀ j < m, r.value j = read n r.writes r.key j

/-- The check of a claimed read: two dot products. -/
def Read.check (n m : Nat) (v : Nat → R) (r : Read R) : Bool :=
  decide ((sum m fun j => mul (r.value j) (v j)) = sum n fun i => mul (r.key i) (track m v r.writes i))

theorem true_checks {n m : Nat} {r : Read R} (h : r.True n m) (v : Nat → R) : r.check n m v = true :=
  decide_eq_true (by rw [← read_dot]; exact sum_congr_lt fun j hj => by rw [h j hj])

/-- **One vector for a whole sequence.** If a claimed read is false, all of them pass at no more than `|E|^(m-1)` points. -/
theorem reads_bound (E : List R) (nd : E.Nodup) (n m : Nat) (reads : List (Read R)) (wrong : ∃ r ∈ reads, ¬r.True n m) :
    (points E m).countP (fun v => reads.all (Read.check n m v)) ≤ E.length ^ (m - 1) := by
  obtain ⟨r, hr, bad⟩ := wrong
  obtain ⟨j, bad⟩ := Classical.not_forall.mp bad
  obtain ⟨hj, bad⟩ := Classical.not_imp.mp bad
  refine Nat.le_trans (List.countP_mono_left fun v _ h => ?_)
    (form_roots E nd (fun j => sub (r.value j) (read n r.writes r.key j)) m ⟨j, hj, fun e => bad (eq_of_sub_eq_zero e)⟩)
  have h := of_decide_eq_true (List.all_eq_true.mp h r hr)
  rw [← read_dot] at h
  refine decide_eq_true ?_
  have split : ∀ k, (sum k fun j => mul (sub (r.value j) (read n r.writes r.key j)) (v j)) =
      sub (sum k fun j => mul (r.value j) (v j)) (sum k fun j => mul (read n r.writes r.key j) (v j)) := by
    intro k
    induction k with
    | zero => exact (sub_self _).symm
    | succ k ih => rw [sum, ih, LawfulCommRing.sub_mul, add_sub_sub_comm]; rfl
  rw [split, h, sub_self]

end

/-! ## A run in integers -/

/-- `[[1, 2], [3, 4]]`, decay 2, key `(2, 1)`, value `(3, 6)`, read by `(3, 1)`: the numbers of `memory::tests` in the Rust. -/
#tooth tooth_undecayed_read_differs :
    let v : Int → Int → Nat → Int := fun a b i => if i = 0 then a else b
    let first : List (Write Int) := [⟨1, v 0 1, v 3 4⟩, ⟨1, v 1 0, v 1 2⟩]
    let kept := ⟨2, v 2 1, v 3 6⟩ :: first
    let forgot := ⟨1, v 2 1, v 3 6⟩ :: first
    [read 2 kept (v 3 1) 0, read 2 kept (v 3 1) 1] = [33, 62] ∧ [read 2 forgot (v 3 1) 0, read 2 forgot (v 3 1) 1] = [27, 52] := by decide

#assert_std_axioms undecayed lifted_state read_fits track_eq read_dot form_roots true_checks reads_bound tooth_undecayed_read_differs

end Dreggference.Moe.Memory
