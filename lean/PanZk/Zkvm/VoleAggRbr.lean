import PanZk.Zkvm.VoleQsRbr

/-! # `PanZk.Zkvm.VoleAggRbr` — the aggregate's rounds, composed with the plain ones

`crates/panzk-voleith/src/agg.rs` commits the corrections and `d` on the spine and proves the
plain verifier's checks on the committed table. Its Fiat-Shamir rounds are:

* the plain protocol's three (`chall1`, `chall2`, `chall3` with grinding), whose errors
  `VoleQsRbr` bounds from `Params.ok`;
* the outer sumcheck over the constraints (degree 3 per round) and the inner sumcheck over the
  table positions (degree 2);
* the batching challenges (`g`, `beta`, `delta`, `eps`), each entering affinely;
* the column merge `rho_c`, `selVars` coordinates, each entering affinely;
* the PCS's own rounds (BinPcs at `Qrom128`).

This file bounds each round's error from the parameters:

* `sumcheck_round`: a prover whose round polynomial (degree at most 3) has the wrong
  `s(0) + s(1)` agrees with the true polynomial at no more than 3 challenges;
* `affine_round` and `affine_vec_round`: a nonzero affine dependence on one challenge coordinate
  vanishes at no more than one value;
* `AggParams.ok`: `Params.ok`, `3 * 2^B <= |F|` for the sumcheck rounds, `2^B <= |F|` per
  affine coordinate, and the PCS's round-by-round bits at least `B`;
* `agg_rounds`: under `AggParams.ok`, each kind of round of the aggregate is bounded by `2^-B`,
  beside the plain rounds (`VoleQsRbr`) at the same parameter set. It bundles per-round bounds.
  `aggQromS264_ok` checks the deployed set by `decide`.

**Named, not proved here.**

* That the Rust coprocessor's tables are the quantities these rounds speak of: the outer
  sumcheck's terms are `chi_k (q_A q_B + Delta q_C')` on the committed table's keys; the inner
  sum `sum_t P(t) y1(t) + W2(t) y2(t)` equals the batched linear claims; the adjoint of the
  derived rows gives `P`. These are the identities `agg.rs` computes. The plain-key identity
  `q = v + w Delta` they rest on is `VoleQs.keys_corr`.
* The PCS's round-by-round errors (`dsig-whir`'s schedule for BinPcs at `Qrom128`, computed and
  not mechanized there) and the QROM envelope.
* The plain protocol's named hypotheses (`VoleQsRbr`).
-/

namespace PanZk.Zkvm.VoleAggRbr

open PanZk.Zkvm.VoleQs PanZk.Zkvm.VoleQsRbr

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

theorem mul_eq_zero' {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    grind

/-- A polynomial of degree at most 3, by its coefficients. -/
structure Cubic (F : Type) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F

def Cubic.eval (p : Cubic F) (x : F) : F := p.c0 + p.c1 * x + p.c2 * (x * x) + p.c3 * (x * (x * x))

def Cubic.sub (p q : Cubic F) : Cubic F := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩

theorem Cubic.eval_sub (p q : Cubic F) (x : F) : (p.sub q).eval x = p.eval x + q.eval x := by
  simp only [Cubic.eval, Cubic.sub]; grind

/-- A cubic with four distinct roots is zero. -/
theorem cubic_four_roots (e : Cubic F) (x y z u : F) (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hyz : y ≠ z)
    (hyu : y ≠ u) (hzu : z ≠ u) (hx : e.eval x = 0) (hy : e.eval y = 0) (hz : e.eval z = 0) (hu : e.eval u = 0) :
    e.c0 = 0 ∧ e.c1 = 0 ∧ e.c2 = 0 ∧ e.c3 = 0 := by
  simp only [Cubic.eval] at hx hy hz hu
  have dxy : x + y ≠ 0 := fun h => hxy (by grind)
  have dxz : x + z ≠ 0 := fun h => hxz (by grind)
  have dxu : x + u ≠ 0 := fun h => hxu (by grind)
  have dyz : y + z ≠ 0 := fun h => hyz (by grind)
  have dyu : y + u ≠ 0 := fun h => hyu (by grind)
  have dzu : z + u ≠ 0 := fun h => hzu (by grind)
  -- First divided differences.
  have h1 : e.c1 + e.c2 * (x + y) + e.c3 * (x * x + x * y + y * y) = 0 := by
    have : (x + y) * (e.c1 + e.c2 * (x + y) + e.c3 * (x * x + x * y + y * y)) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dxy
    · exact h
  have h2 : e.c1 + e.c2 * (x + z) + e.c3 * (x * x + x * z + z * z) = 0 := by
    have : (x + z) * (e.c1 + e.c2 * (x + z) + e.c3 * (x * x + x * z + z * z)) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dxz
    · exact h
  have h3 : e.c1 + e.c2 * (x + u) + e.c3 * (x * x + x * u + u * u) = 0 := by
    have : (x + u) * (e.c1 + e.c2 * (x + u) + e.c3 * (x * x + x * u + u * u)) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dxu
    · exact h
  -- Second divided differences.
  have g1 : e.c2 + e.c3 * (x + y + z) = 0 := by
    have : (y + z) * (e.c2 + e.c3 * (x + y + z)) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dyz
    · exact h
  have g2 : e.c2 + e.c3 * (x + y + u) = 0 := by
    have : (y + u) * (e.c2 + e.c3 * (x + y + u)) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dyu
    · exact h
  have c3 : e.c3 = 0 := by
    have : (z + u) * e.c3 = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact absurd h dzu
    · exact h
  have c2 : e.c2 = 0 := by grind
  have c1 : e.c1 = 0 := by grind
  exact ⟨by grind, c1, c2, c3⟩

/-- **One sumcheck round.** If the prover's round polynomial `s` (degree at most 3) has
`s(0) + s(1)` different from the true polynomial `g`'s, then `s` and `g` agree on at most 3 of
any duplicate-free list of challenges. -/
theorem sumcheck_round (s g : Cubic F) (hne : s.eval 0 + s.eval 1 ≠ g.eval 0 + g.eval 1) (S : List F) (hS : S.Nodup)
    [DecidableEq F] : (S.filter fun r => decide (s.eval r = g.eval r)).length ≤ 3 := by
  have hnz : ¬ ((s.sub g).c0 = 0 ∧ (s.sub g).c1 = 0 ∧ (s.sub g).c2 = 0 ∧ (s.sub g).c3 = 0) := by
    intro ⟨a, b, c, d⟩
    apply hne
    have h0 := Cubic.eval_sub s g 0
    have h1 := Cubic.eval_sub s g 1
    simp only [Cubic.eval, Cubic.sub] at a b c d h0 h1 ⊢
    grind
  generalize hl : S.filter (fun r => decide (s.eval r = g.eval r)) = l
  have hnd : l.Nodup := hl ▸ hS.filter _
  have hmem : ∀ r ∈ l, (s.sub g).eval r = 0 := by
    intro r hr
    rw [← hl] at hr
    have := (List.mem_filter.mp hr).2
    simp only [decide_eq_true_eq] at this
    rw [Cubic.eval_sub, this]; grind
  match l, hnd, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | [_, _, _], _, _ => simp
  | x :: y :: z :: u :: _, hnd, hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact hnz (cubic_four_roots _ x y z u hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1
      (hmem x (by simp)) (hmem y (by simp)) (hmem z (by simp)) (hmem u (by simp)))

/-- **An affine challenge coordinate.** A dependence `a x + b` with `a ≠ 0` vanishes at no more
than one value of `x`. -/
theorem affine_round (a b : F) (ha : a ≠ 0) (S : List F) (hS : S.Nodup) [DecidableEq F] :
    (S.filter fun x => decide (a * x + b = 0)).length ≤ 1 := by
  apply filter_length_le_one _ hS
  intro x _ y _ hxy px py
  simp only [decide_eq_true_eq] at px py
  apply hxy
  have : a * (x + y) = 0 := by grind
  rcases mul_eq_zero' this with h | h
  · exact absurd h ha
  · grind

open Classical in
/-- **An affine coordinate of a vector.** For vectors `p0 + x p1` with `p1` nonzero somewhere,
at most one value of `x` makes the vector zero (the column merge's coordinates, the batching
coefficients of several claims). -/
theorem affine_vec_round (p0 p1 : Nat → F) (j : Nat) (hj : p1 j ≠ 0) (S : List F) (hS : S.Nodup) :
    (S.filter fun x => decide (∀ i, p0 i + x * p1 i = 0)).length ≤ 1 := by
  refine Nat.le_trans (filter_length_mono S _ _ fun x _ h => ?_) (affine_round (p1 j) (p0 j) hj S hS)
  simp only [decide_eq_true_eq] at h ⊢
  have := h j; grind

/-- The aggregate's parameters: the plain set, the column-merge width, and the PCS's
round-by-round bits (from `dsig-whir`'s schedule for the table). -/
structure AggParams where
  plain : Params
  selVars : Nat
  pcsBits : Nat

/-- Every round at most `2^-B`: the plain rounds (`Params.ok`), the sumcheck rounds
(`3 * 2^B <= 2^fieldBits`), each affine coordinate (`2^B <= 2^fieldBits`, in `Params.ok`), and
the PCS rounds. -/
def AggParams.ok (p : AggParams) : Bool :=
  p.plain.ok && decide (3 * 2 ^ p.plain.B ≤ 2 ^ p.plain.fieldBits) && decide (p.selVars * 2 ^ p.plain.B ≤ 2 ^ p.plain.fieldBits) &&
    decide (p.plain.B ≤ p.pcsBits)

/-- The deployed set: `qrom_s` or `qrom_agg` (the same `(nΔ, w, r)`), a table of at most 32
columns in `2^5` sub-cubes, and BinPcs at `Qrom128`. `264` is `dsig-whir`'s required
round-by-round level `264.35` rounded down; the envelope gives about 127.65 bits at that level,
a weaker claim than 128-bit QROM. -/
def aggQromS : AggParams := ⟨qromS, 5, 264⟩

/-- The PCS target the deployed set states is below `B = 265`: the aggregate's bar is the
PCS's, `2^-264` per round, one bit under the plain rounds'. -/
theorem aggQromS_pcs_below_plain : aggQromS.ok = false := by decide

/-- With the PCS rounds counted at their own target: `B = 264` for the aggregate. -/
def aggQromS264 : AggParams := ⟨{ qromS with B := 264 }, 5, 264⟩
theorem aggQromS264_ok : aggQromS264.ok = true := by decide

open Classical in
/-- **The aggregate's rounds, each bounded.** Under `AggParams.ok`, at the plain parameter set
`p.plain` (whose own rounds `VoleQsRbr`'s `delta_round`, `chi_round` and `kos_round` bound,
taking that `Params.ok`):

* each sumcheck round admits at most `|F| / 2^B` agreeing challenges;
* each batching coordinate admits at most `|F| / 2^B`;
* each column-merge coordinate admits at most `|F| / 2^B`, and `selVars` of them at most
  `2^-B` in all;
* `pcsBits >= B`.

This bundles per-round bounds. It does not connect them to `agg.rs`'s tables, propagate a
false claim through a sumcheck's rounds, or invoke the PCS schedule; those are named in the
module header. -/
theorem agg_rounds [DecidableEq F] (p : AggParams) (hp : p.ok = true) (univ : List F) (hnd : univ.Nodup)
    (hcard : univ.length = 2 ^ p.plain.fieldBits) :
    p.plain.ok = true ∧
    (∀ s g : Cubic F, s.eval 0 + s.eval 1 ≠ g.eval 0 + g.eval 1 →
      (univ.filter fun r => decide (s.eval r = g.eval r)).length * 2 ^ p.plain.B ≤ univ.length) ∧
    (∀ a b : F, a ≠ 0 → (univ.filter fun x => decide (a * x + b = 0)).length * 2 ^ p.plain.B ≤ univ.length) ∧
    (∀ (p0 p1 : Nat → F) (j : Nat), p1 j ≠ 0 →
      (univ.filter fun x => decide (∀ i, p0 i + x * p1 i = 0)).length * 2 ^ p.plain.B ≤ univ.length) ∧
    p.selVars * 2 ^ p.plain.B ≤ 2 ^ p.plain.fieldBits ∧
    p.plain.B ≤ p.pcsBits := by
  simp only [AggParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hplain, h3⟩, hsel⟩, hpcs⟩ := hp
  have h1 : 1 * 2 ^ p.plain.B ≤ univ.length := by
    rw [hcard, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (Params.ok_chi hplain)
  refine ⟨hplain, fun s g hne => ?_, fun a b ha => ?_, fun p0 p1 j hj => ?_, hsel, hpcs⟩
  · rw [hcard]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (sumcheck_round s g hne univ hnd)) h3
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (affine_round a b ha univ hnd)) h1
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (affine_vec_round p0 p1 j hj univ hnd)) h1

end PanZk.Zkvm.VoleAggRbr
