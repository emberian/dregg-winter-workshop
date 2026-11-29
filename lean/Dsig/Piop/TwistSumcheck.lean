/-
# `Dsig.Piop.TwistSumcheck` — sum-check soundness by counting, and the Twist error numerator

1. `sumcheck_round_agree_le`: one sum-check round.  If the prover's degree-`deg` message passes
   `s(0) + s(1) = claim` while the true round polynomial does not sum to `claim`, then at most
   `deg` challenges in any duplicate-free list make `s(r)` equal the true next partial sum.
2. `rbr_count`: a public-coin protocol with a Boolean state function whose per-round flip count
   is bounded by `degAt` has, from a dead state, at most `(Σ degAt) · |S|^(n-1)` live challenge
   tuples out of `|S|^n` (stated cross-multiplied, without division).
3. `sumcheck_sound`: the full sum-check against an arbitrary prover strategy, by 1 and 2.
4. `twistSchedule` and `twist_error_numerator`: the per-challenge flip bounds of the Twist
   verifier of `notes/twist.md` and their total.

What is assumed rather than proved is stated as hypotheses: `sumcheck_sound` takes the true
partial sums `Tsum` together with univariate polynomials `G` of the stated degrees representing
them, and `twist_rbr_sound` takes a state function with the scheduled flip bounds.  That the
concrete Twist summands have these degrees (the multilinear-extension layer) is not mechanised
here.
-/
import Dsig.Piop.Core

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps

/-! ## 1. One round -/

/-- **One sum-check round.**  `s` is the prover's message and `g` the true round polynomial. -/
theorem sumcheck_round_agree_le {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (deg : Nat) (s g : UniPoly R) (claim : R) (S : List R) (hS : S.Nodup)
    (hs : s.coeffs.length ≤ deg + 1) (hg : g.coeffs.length ≤ deg + 1)
    (hcheck : add (s.eval zero) (s.eval one) = claim)
    (hfalse : add (g.eval zero) (g.eval one) ≠ claim) :
    (S.filter fun r => decide (s.eval r = g.eval r)).length ≤ deg := by
  have hlen : (s.sub g).coeffs.length ≤ deg + 1 := by
    have := UniPoly.subCoeffs_length_le s.coeffs g.coeffs
    show (UniPoly.subCoeffs s.coeffs g.coeffs).length ≤ deg + 1
    omega
  have hnz : ∃ c ∈ (s.sub g).coeffs, c ≠ zero := by
    cases hb : (s.sub g).coeffs.all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exfalso
      have hz : ∀ x, s.eval x = g.eval x := fun x => by
        apply LawfulCommRing.eq_of_sub_eq_zero
        rw [← UniPoly.eval_sub]
        exact UniPoly.evalCoeffs_eq_zero_of_all_zero x _
          (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
      exact hfalse (by rw [← hz, ← hz]; exact hcheck)
  have h := schwartzZippel_roots_le_deg deg (s.sub g) S hS hlen hnz
  have heq : (S.filter fun r => decide (s.eval r = g.eval r))
      = S.filter fun r => decide ((s.sub g).eval r = zero) := by
    apply List.filter_congr
    intro r _
    rw [UniPoly.eval_sub]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
  rw [heq]
  exact h

/-! ## 2. Counting live challenge tuples -/

section Counting

variable {α : Type}

/-- All challenge tuples of length `n` over `S`. -/
def tuples (S : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs))

/-- The number of length-`n` continuations of `pref` that end in a live state. -/
def countLive (S : List α) (live : List α → Bool) (pref : List α) : Nat → Nat
  | 0 => if live pref then 1 else 0
  | n + 1 => (S.map (fun r => countLive S live (pref ++ [r]) n)).sum

theorem length_filter_flatMap {β : Type} (f : α → List β) (p : β → Bool) :
    ∀ S : List α, ((S.flatMap f).filter p).length = (S.map (fun r => ((f r).filter p).length)).sum
  | [] => rfl
  | a :: S => by
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, length_filter_flatMap f p S]

/-- `countLive` is the number of tuples whose final state is live. -/
theorem countLive_eq_filter_length (S : List α) (live : List α → Bool) :
    ∀ (n : Nat) (pref : List α),
      countLive S live pref n = ((tuples S n).filter (fun rs => live (pref ++ rs))).length
  | 0, pref => by
    simp only [countLive, tuples, List.filter_cons, List.append_nil, List.filter_nil]
    cases live pref <;> rfl
  | n + 1, pref => by
    simp only [countLive, tuples, length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [countLive_eq_filter_length S live n (pref ++ [r]), List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro rs _
    simp

theorem sum_map_le (S : List α) (f : α → Nat) (A : Nat) (h : ∀ r, r ∈ S → f r ≤ A) :
    (S.map f).sum ≤ S.length * A := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem countLive_le (S : List α) (live : List α → Bool) :
    ∀ (n : Nat) (pref : List α), countLive S live pref n ≤ S.length ^ n
  | 0, pref => by
    simp only [countLive, Nat.pow_zero]
    cases live pref <;> decide
  | n + 1, pref => by
    have := sum_map_le S (fun r => countLive S live (pref ++ [r]) n) (S.length ^ n)
      (fun r _ => countLive_le S live n (pref ++ [r]))
    rw [Nat.pow_succ, Nat.mul_comm]
    exact this

/-- Split a sum into the terms at `bad` points, bounded by `A`, and the rest, bounded (after
scaling by `m`) by `B`. -/
theorem sum_split (S : List α) (bad : α → Bool) (f : α → Nat) (A B m : Nat)
    (hA : ∀ r, r ∈ S → f r ≤ A) (hB : ∀ r, r ∈ S → bad r = false → f r * m ≤ B) :
    (S.map f).sum * m ≤ (S.filter bad).length * (A * m) + S.length * B := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have ih' := ih (fun r hr => hA r (List.mem_cons_of_mem a hr))
      (fun r hr => hB r (List.mem_cons_of_mem a hr))
    have hAa := Nat.mul_le_mul_right m (hA a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul,
      List.filter_cons]
    cases hb : bad a with
    | true =>
      simp only [ite_true, List.length_cons, Nat.succ_mul]
      omega
    | false =>
      have hBa := hB a List.mem_cons_self hb
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- `Σ_{i < n} degAt (s + i)`. -/
def degSum (degAt : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => degAt s + degSum degAt (s + 1) n

/-- **Round-by-round counting.**  If from every dead state of length `< N` at most
`degAt (length)` challenges lead to a live state, then from a dead state the live tuples are at
most a `(Σ degAt) / |S|` fraction of all `|S|^n` tuples. -/
theorem rbr_count (S : List α) (live : List α → Bool) (degAt : Nat → Nat) (N : Nat)
    (hflip : ∀ pref : List α, pref.length < N → live pref = false →
      (S.filter (fun r => live (pref ++ [r]))).length ≤ degAt pref.length) :
    ∀ (n : Nat) (pref : List α), pref.length + n ≤ N → live pref = false →
      countLive S live pref n * S.length ≤ degSum degAt pref.length n * S.length ^ n
  | 0, pref, _, hdead => by simp [countLive, hdead, degSum]
  | n + 1, pref, hN, hdead => by
    have hsplit := sum_split S (fun r => live (pref ++ [r]))
      (fun r => countLive S live (pref ++ [r]) n) (S.length ^ n)
      (degSum degAt (pref.length + 1) n * S.length ^ n) S.length
      (fun r _ => countLive_le S live n (pref ++ [r]))
      (fun r _ hr => by
        have := rbr_count S live degAt N hflip n (pref ++ [r])
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hr
        simpa only [List.length_append, List.length_cons, List.length_nil] using this)
    have hnb := hflip pref (by omega) hdead
    have hnb' := Nat.mul_le_mul_right (S.length ^ n * S.length) hnb
    have e : degAt pref.length * (S.length ^ n * S.length)
        + S.length * (degSum degAt (pref.length + 1) n * S.length ^ n)
        = (degAt pref.length + degSum degAt (pref.length + 1) n) * (S.length ^ n * S.length) := by
      rw [Nat.add_mul, Nat.mul_comm S.length (degSum degAt (pref.length + 1) n * S.length ^ n),
        Nat.mul_assoc]
    show (S.map (fun r => countLive S live (pref ++ [r]) n)).sum * S.length
      ≤ (degAt pref.length + degSum degAt (pref.length + 1) n) * S.length ^ (n + 1)
    rw [Nat.pow_succ, ← e]
    omega

theorem degSum_add (degAt : Nat → Nat) :
    ∀ (a s b : Nat), degSum degAt s (a + b) = degSum degAt s a + degSum degAt (s + a) b
  | 0, s, b => by simp [degSum]
  | a + 1, s, b => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    simp only [degSum, degSum_add degAt a (s + 1) b]
    have : s + 1 + a = s + (a + 1) := by omega
    rw [this]
    omega

theorem degSum_const (degAt : Nat → Nat) (c : Nat) :
    ∀ (n s : Nat), (∀ i, i < n → degAt (s + i) = c) → degSum degAt s n = n * c
  | 0, _, _ => by simp [degSum]
  | n + 1, s, h => by
    have h0 := h 0 (Nat.succ_pos n)
    have ih := degSum_const degAt c n (s + 1) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [show s + (i + 1) = s + 1 + i by omega] at this)
    simp only [degSum, ih, Nat.succ_mul]
    simp only [Nat.add_zero] at h0
    omega

theorem degSum_getD : ∀ (l : List Nat) (degAt : Nat → Nat) (s : Nat),
    (∀ i, degAt (s + i) = l.getD i 0) → degSum degAt s l.length = l.sum
  | [], _, _, _ => rfl
  | a :: l, degAt, s, h => by
    have h0 := h 0
    have ih := degSum_getD l degAt (s + 1) (fun i => by
      have := h (i + 1)
      rwa [show s + (i + 1) = s + 1 + i by omega] at this)
    simp only [List.length_cons, degSum, ih, List.sum_cons]
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    omega

theorem length_filter_mono (S : List α) (p q : α → Bool)
    (h : ∀ r, r ∈ S → p r = true → q r = true) :
    (S.filter p).length ≤ (S.filter q).length := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have ih' := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp <;> omega
    | true =>
      rw [ha hp]
      simp
      omega

end Counting

/-! ## 3. Sum-check against an arbitrary prover strategy -/

section Sumcheck

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- Run the sum-check verifier's round checks along the challenges `rs`.  `P pref` is the
prover's message after the challenges `pref`; the result is the claim left for the final
oracle check, or `none` if a degree or sum check failed. -/
def scRun (P : List R → UniPoly R) (degAt : Nat → Nat) : List R → R → List R → Option R
  | _, c, [] => some c
  | pref, c, r :: rs =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then scRun P degAt (pref ++ [r]) ((P pref).eval r) rs
    else none

/-- One more round at the end of a run. -/
def scStep (P : List R → UniPoly R) (degAt : Nat → Nat) (pref : List R) (r : R) :
    Option R → Option R
  | none => none
  | some c =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then some ((P pref).eval r)
    else none

theorem scRun_snoc (P : List R → UniPoly R) (degAt : Nat → Nat) (r : R) :
    ∀ (rs pref : List R) (c : R),
      scRun P degAt pref c (rs ++ [r]) = scStep P degAt (pref ++ rs) r (scRun P degAt pref c rs)
  | [], pref, c => by
    simp only [List.nil_append, List.append_nil, scRun, scStep]
  | a :: rs, pref, c => by
    simp only [List.cons_append, scRun]
    by_cases h : (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    · rw [ite_eq_left h, ite_eq_left h, scRun_snoc P degAt r rs (pref ++ [a]) ((P pref).eval a),
        List.append_assoc, List.singleton_append]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

/-- The sum-check state after `pref`: every check so far passed and the current claim is the
true partial sum. -/
def scLive (P : List R → UniPoly R) (degAt : Nat → Nat) (Tsum : List R → R) (claim : R)
    (pref : List R) : Bool :=
  decide (scRun P degAt [] claim pref = some (Tsum pref))

theorem sumcheck_flip_bound (S : List R) (hS : S.Nodup) (N : Nat) (degAt : Nat → Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < N → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (hsum : ∀ pref, pref.length < N → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (claim : R) (pref : List R) (hlen : pref.length < N)
    (hdead : scLive P degAt Tsum claim pref = false) :
    (S.filter (fun r => scLive P degAt Tsum claim (pref ++ [r]))).length ≤ degAt pref.length := by
  have hnil : ∀ (p : R → Bool), (∀ r, r ∈ S → p r = false) → (S.filter p).length ≤ degAt pref.length := by
    intro p hp
    have : S.filter p = [] := List.filter_eq_nil_iff.mpr (fun r hr => by rw [hp r hr]; decide)
    rw [this]
    exact Nat.zero_le _
  have hstep : ∀ r, scRun P degAt [] claim (pref ++ [r])
      = scStep P degAt pref r (scRun P degAt [] claim pref) := fun r => by
    rw [scRun_snoc, List.nil_append]
  cases hrun : scRun P degAt [] claim pref with
  | none =>
    apply hnil
    intro r _
    unfold scLive
    rw [hstep, hrun]
    exact decide_eq_false (fun h => by cases h)
  | some c =>
    have hc : c ≠ Tsum pref := by
      intro h
      unfold scLive at hdead
      rw [hrun, h] at hdead
      exact absurd hdead (by simp)
    by_cases hchk : (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    · have hfalse : add ((G pref).eval zero) ((G pref).eval one) ≠ c := by
        rw [hG pref zero hlen, hG pref one hlen, ← hsum pref hlen]
        exact fun h => hc h.symm
      have hround := sumcheck_round_agree_le (degAt pref.length) (P pref) (G pref) c S hS
        hchk.1 (hdeg pref hlen) hchk.2 hfalse
      refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hround
      unfold scLive at hr
      rw [hstep, hrun] at hr
      simp only [scStep, ite_eq_left hchk] at hr
      have := of_decide_eq_true hr
      exact decide_eq_true (by rw [hG pref r hlen]; exact Option.some.inj this)
    · apply hnil
      intro r _
      unfold scLive
      rw [hstep, hrun]
      simp only [scStep, ite_eq_right hchk]
      exact decide_eq_false (fun h => by cases h)

/-- **Sum-check soundness, by counting.**  `Tsum pref` is the true partial sum after binding the
challenges `pref` (so `Tsum rs` for a full tuple is the oracle value the verifier compares
against), and `G pref` is its restriction to the next variable as a polynomial of degree at
most `degAt (pref.length)`.  For a false initial claim and any prover strategy `P`, the
challenge tuples on which the verifier accepts are at most a `(Σ degAt) / |S|` fraction of
`S^N`. -/
theorem sumcheck_sound (S : List R) (hS : S.Nodup) (N : Nat) (degAt : Nat → Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < N → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (hsum : ∀ pref, pref.length < N → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ Tsum []) :
    ((tuples S N).filter
        (fun rs => decide (scRun P degAt [] claim rs = some (Tsum rs)))).length * S.length
      ≤ degSum degAt 0 N * S.length ^ N := by
  have hdead : scLive P degAt Tsum claim [] = false :=
    decide_eq_false (fun h => hfalse (Option.some.inj h))
  have h := rbr_count S (scLive P degAt Tsum claim) degAt N
    (fun pref hlen hd => sumcheck_flip_bound S hS N degAt Tsum G hG hdeg hsum P claim pref hlen hd)
    N [] (by simp) hdead
  rw [countLive_eq_filter_length] at h
  simpa only [List.nil_append, List.length_nil, scLive] using h

/-- Sum-check with `a` rounds of degree `d₁` followed by `b` rounds of degree `d₂`: the
accepting fraction for a false claim is at most `(a·d₁ + b·d₂) / |S|`. -/
theorem sumcheck_sound_two_phase (S : List R) (hS : S.Nodup) (a b d₁ d₂ : Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < a + b → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < a + b →
      (G pref).coeffs.length ≤ (if pref.length < a then d₁ else d₂) + 1)
    (hsum : ∀ pref, pref.length < a + b →
      Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ Tsum []) :
    ((tuples S (a + b)).filter (fun rs => decide
        (scRun P (fun i => if i < a then d₁ else d₂) [] claim rs = some (Tsum rs)))).length
        * S.length
      ≤ (a * d₁ + b * d₂) * S.length ^ (a + b) := by
  have h := sumcheck_sound S hS (a + b) (fun i => if i < a then d₁ else d₂) Tsum G hG hdeg hsum
    P claim hfalse
  rw [degSum_add, degSum_const _ d₁ a 0 (fun i hi => by simp [hi]),
    degSum_const _ d₂ b (0 + a) (fun i _ => by
      show (if 0 + a + i < a then d₁ else d₂) = d₂
      exact ite_eq_right (by omega))] at h
  exact h

/-- The hypotheses of `sumcheck_sound` are satisfiable: the one-variable sum-check of any
polynomial `g` of degree at most `deg`, whose oracle value at `r` is `g(r)`. -/
theorem sumcheck_sound_one_round (S : List R) (hS : S.Nodup) (deg : Nat) (g : UniPoly R)
    (hg : g.coeffs.length ≤ deg + 1) (P : List R → UniPoly R) (claim : R)
    (hfalse : claim ≠ add (g.eval zero) (g.eval one)) :
    ((tuples S 1).filter (fun rs => decide (scRun P (fun _ => deg) [] claim rs
        = some (match rs with
          | [] => add (g.eval zero) (g.eval one)
          | r :: _ => g.eval r)))).length * S.length
      ≤ (deg + 0) * S.length ^ 1 :=
  sumcheck_sound S hS 1 (fun _ => deg)
    (fun pref => match pref with
      | [] => add (g.eval zero) (g.eval one)
      | r :: _ => g.eval r)
    (fun _ => g)
    (fun pref r h => by
      cases pref with
      | nil => rfl
      | cons _ _ => simp at h)
    (fun _ _ => hg)
    (fun pref h => by
      cases pref with
      | nil => rfl
      | cons _ _ => simp at h)
    P claim hfalse

end Sumcheck

/-! ## 4. The Twist challenge schedule -/

/-- Flip bound of every verifier challenge of `dsig_twist::protocol::verify_mode`, in transcript
order, for `K = 2^kappa` cells, `T = 2^tau` cycles, `d` address digits and `wide` one-hot digit
columns (digits of more than one bit, counted over both `ra` and `wa`).  Each entry bounds the
number of values of that challenge that can turn a state with a false outstanding claim into
one without:

* `r'` (`tau` coordinates): the defects of (R), (W), (S), (O) are multilinear in `r'`, 1 each;
* `rho`, `sigma` (`kappa` coordinates each): the defect of (O) is multilinear in each
  coordinate, 1 each; with no wide digit nothing depends on them, 0 each;
* the scalar `g`, two scalars per one-hot column, and then one link scalar per digit bit of
  each one-hot column (`links` in total, in `wide_columns` order): the batched defect is linear
  in each, 1;
* first sum-check: `kappa` address rounds of degree 3 (2 with no wide digit) and `tau` cycle
  rounds of degree `d + 2`;
* one scalar `z` per one-hot column: linear, 1;
* second sum-check: `tau` rounds of degree `max (d + 2) 3` (`d + 2` with no wide digit);
* four lane scalars: linear, 1 each; lane sum-check: 6 rounds of degree 2. -/
def twistSchedule (kappa tau d wide links : Nat) : List Nat :=
  List.replicate tau 1 ++ List.replicate (2 * kappa) (if wide = 0 then 0 else 1)
    ++ List.replicate (1 + 2 * wide) 1 ++ List.replicate links 1
    ++ List.replicate kappa (if wide = 0 then 2 else 3) ++ List.replicate tau (d + 2)
    ++ List.replicate wide 1
    ++ List.replicate tau (if wide = 0 then d + 2 else max (d + 2) 3)
    ++ List.replicate 4 1 ++ List.replicate 6 2

/-- The Twist soundness-error numerator. -/
def twistErrorNumerator (kappa tau d wide links : Nat) : Nat :=
  if wide = 0 then 2 * kappa + (d + 2) * tau + (d + 3) * tau + links + 17
  else 5 * kappa + (d + 3) * tau + max (d + 2) 3 * tau + 3 * wide + links + 17

theorem twist_error_numerator (kappa tau d wide links : Nat) :
    (twistSchedule kappa tau d wide links).sum = twistErrorNumerator kappa tau d wide links := by
  by_cases hw : wide = 0
  · subst hw
    simp only [twistSchedule, twistErrorNumerator, List.sum_append, List.sum_replicate_nat,
      Nat.add_mul, Nat.mul_comm tau, ite_true]
    omega
  · simp only [twistSchedule, twistErrorNumerator, List.sum_append, List.sum_replicate_nat,
      Nat.add_mul, Nat.mul_comm tau, ite_eq_right hw]
    omega

/-- **Twist soundness from a round-by-round state function.**  For any Boolean state function
on challenge prefixes whose flip counts obey `twistSchedule`, a run that starts dead (a false
statement) ends live (the verifier accepts) on at most a
`twistErrorNumerator / |S|` fraction of the challenge tuples, as an exact `RatProb`
inequality. -/
theorem twist_rbr_sound {α : Type} (S : List α) (hSpos : 0 < S.length) (kappa tau d wide links : Nat)
    (live : List α → Bool)
    (hflip : ∀ pref : List α, pref.length < (twistSchedule kappa tau d wide links).length →
      live pref = false →
      (S.filter (fun r => live (pref ++ [r]))).length
        ≤ (twistSchedule kappa tau d wide links).getD pref.length 0)
    (hdead : live [] = false) :
    RatProb.le
      ⟨((tuples S (twistSchedule kappa tau d wide links).length).filter live).length,
        S.length ^ (twistSchedule kappa tau d wide links).length, Nat.pow_pos hSpos⟩
      ⟨twistErrorNumerator kappa tau d wide links, S.length, hSpos⟩ := by
  have h := rbr_count S live (fun i => (twistSchedule kappa tau d wide links).getD i 0)
    (twistSchedule kappa tau d wide links).length hflip (twistSchedule kappa tau d wide links).length []
    (by simp) hdead
  rw [countLive_eq_filter_length, List.length_nil,
    degSum_getD (twistSchedule kappa tau d wide links) _ 0 (fun i => by simp),
    twist_error_numerator] at h
  simpa only [RatProb.le, List.nil_append] using h

end Dsig.Piop.Twist
