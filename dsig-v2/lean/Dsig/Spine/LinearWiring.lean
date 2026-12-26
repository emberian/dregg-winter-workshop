-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.SpanRlc
import Dsig.Piop.TwistSharedAlg
import Dsig.Spine.HonestRounds

/-!
# The two sumchecks of `dsig_agg::wiring::verify_layout`

For a public weight matrix `W i j = ∑ g, X g i * Y g j` the verifier checks the inner
product of W with the committed boundary T against the public constant. The call layout
and initial weighting point determine X, Y and that constant before these rounds start.

The hi rounds bind the instance and side, the lo rounds bind the bits within a state.
Between them the verifier reads the G family evaluations, then draws one gamma to
batch them by successive powers. Each sumcheck round has at most two bad challenges.
The separate batching step has at most G − 1. The only private-table evaluation
required by the reduction is at the point lo ++ hi. The challenges here are public
coins. Transcript hashing and authentication of the opening are separate obligations.
-/

namespace Dsig.Spine.LinearWiring

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.SpanRlc CommRingOps LawfulCommRing
open Dsig.Spine.HonestRounds

set_option autoImplicit false

structure Proof (F : Type) where
  hiRounds : List (F × F)
  familyEvals : List F
  loRounds : List (F × F)
  tableEval : F

structure Coins (F : Type) where
  hi : List F
  gamma : F
  lo : List F

variable {F : Type}

section Algebra
variable [LawfulCommRing F]

def total (n m G : Nat) (X Y T : Nat → Nat → F) : F :=
  sumTo (fun i => sumTo (fun j =>
    mul (sumTo (fun g => mul (X g i) (Y g j)) G) (T i j)) (2 ^ m)) (2 ^ n)

def atHi (T : Nat → Nat → F) (hi : List F) (j : Nat) : F :=
  mle (fun i => T i j) hi

def opening (T : Nat → Nat → F) (c : Coins F) : F :=
  mle (atHi T c.hi) c.lo

theorem opening_flat (T : Nat → Nat → F) (c : Coins F) :
    opening T c = mle (fun k => T (k / 2 ^ c.lo.length) (k % 2 ^ c.lo.length)) (c.lo ++ c.hi) := by
  unfold opening atHi
  rw [mle_append, ← mle_swap T c.hi c.lo]
  apply mle_congr
  intro i _
  apply mle_congr
  intro j hj
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The two transmitted coefficients. In characteristic two the claim determines c₁. -/
def decode (claim : F) (msg : F × F) : UniPoly F :=
  ⟨[msg.1, add claim msg.2, msg.2]⟩

theorem decode_split (h2 : Char2 F) (claim : F) (msg : F × F) :
    add ((decode claim msg).eval zero) ((decode claim msg).eval one) = claim := by
  simp only [decode, UniPoly.eval, UniPoly.evalCoeffs, zero_mul, one_mul, mul_zero, add_zero]
  rw [add_cancel_left_char2 h2, add_assoc, add_self_char2 h2, add_zero]

/-- Replay the compressed messages. The verifier checks both lengths before use. -/
def run : F → List (F × F) → List F → F
  | v, a :: ms, x :: xs => run ((decode v a).eval x) ms xs
  | v, _, _ => v

/-- Partial inner product of a sum of G products of tables. -/
def residual (n G : Nat) (A B : Nat → Nat → F) (pref : List F) : F :=
  sumTo (fun g => honestSum n (A g) (B g) pref) G

def coeff (n G : Nat) (A B : Nat → Nat → F) (pref : List F) (k : Nat) : F :=
  sumTo (fun g => (honestPoly n (A g) (B g) pref).coeffs.getD k zero) G

def trueRound (n G : Nat) (A B : Nat → Nat → F) (pref : List F) : UniPoly F :=
  let c := coeff n G A B pref
  ⟨[c 0, c 1, c 2]⟩

theorem trueRound_eval (n G : Nat) (A B : Nat → Nat → F) (pref : List F)
    (hlen : pref.length < n) (x : F) :
    (trueRound n G A B pref).eval x = residual n G A B (pref ++ [x]) := by
  unfold trueRound coeff UniPoly.eval residual
  rw [← sumTo_evalCoeffs]
  exact sumTo_congr _ (fun g _ => honestPoly_eval n (A g) (B g) pref hlen x)

theorem trueRound_split (n G : Nat) (A B : Nat → Nat → F) (pref : List F)
    (hlen : pref.length < n) :
    add ((trueRound n G A B pref).eval zero) ((trueRound n G A B pref).eval one) =
      residual n G A B pref := by
  rw [trueRound_eval _ _ _ _ _ hlen, trueRound_eval _ _ _ _ _ hlen]
  unfold residual
  rw [← sumTo_add]
  exact sumTo_congr _ (fun g _ => (honestSum_split n (A g) (B g) pref hlen).symm)

theorem residual_final (n G : Nat) (A B : Nat → Nat → F) (rs : List F) (h : rs.length = n) :
    residual n G A B rs = sumTo (fun g => mul (mle (A g) rs) (mle (B g) rs)) G :=
  sumTo_congr _ (fun _ _ => honestSum_final _ _ _ _ h)

/-- U_g(i) before the hi sumcheck. -/
def U (m : Nat) (Y T : Nat → Nat → F) (g i : Nat) : F :=
  sumTo (fun j => mul (Y g j) (T i j)) (2 ^ m)

theorem hi_start (n m G : Nat) (X Y T : Nat → Nat → F) :
    residual n G X (U m Y T) [] = total n m G X Y T := by
  unfold residual total
  simp only [honestSum_nil]
  rw [Shared.sumTo_swap]
  apply sumTo_congr
  intro i _
  unfold U
  simp only [← Shared.sumTo_scale, ← mul_assoc]
  rw [Shared.sumTo_swap]
  exact sumTo_congr _ (fun j _ => Shared.sumTo_scale_right _ _ _)

/-- The family evaluations dictated by T. -/
def values (m G : Nat) (Y T : Nat → Nat → F) (hi : List F) : List F :=
  (List.range G).map fun g => mle (U m Y T g) hi

def combined (G : Nat) (X : Nat → Nat → F) (hi : List F) (vs : List F) : F :=
  sumTo (fun g => mul (mle (X g) hi) (vs.getD g zero)) G

theorem hi_end (n m G : Nat) (X Y T : Nat → Nat → F) (hi : List F) (hlen : hi.length = n) :
    residual n G X (U m Y T) hi = combined G X hi (values m G Y T hi) := by
  rw [residual_final _ _ _ _ _ hlen]
  apply sumTo_congr
  intro g hg
  simp [values, List.getD_eq_getElem?_getD, List.getElem?_range hg]

/-- Horner evaluation gives the verifier's sum of Y evaluations with weights 1, γ, γ², ... -/
def weight (G : Nat) (Y : Nat → Nat → F) (gamma : F) (lo : List F) : F :=
  rlc ((List.range G).map fun g => mle (Y g) lo) gamma

def mix (gs : List Nat) (Y : Nat → Nat → F) (gamma : F) (j : Nat) : F :=
  rlc (gs.map fun g => Y g j) gamma

theorem mix_mle (gs : List Nat) (Y : Nat → Nat → F) (gamma : F) (lo : List F) :
    mle (mix gs Y gamma) lo = rlc (gs.map fun g => mle (Y g) lo) gamma := by
  induction gs with
  | nil => exact mle_const zero lo
  | cons g gs ih =>
    change mle (fun j => add (Y g j) (mul gamma (mix gs Y gamma j))) lo =
      add (mle (Y g) lo) (mul gamma (rlc (gs.map fun g => mle (Y g) lo) gamma))
    rw [mle_add, mle_scale, ih]

theorem mix_sum (m : Nat) (gs : List Nat) (Y T : Nat → Nat → F) (hi : List F) (gamma : F) :
    sumTo (fun j => mul (mix gs Y gamma j) (atHi T hi j)) (2 ^ m) =
      rlc (gs.map fun g => mle (U m Y T g) hi) gamma := by
  induction gs with
  | nil => exact sumTo_eq_zero _ (fun _ _ => zero_mul _)
  | cons g gs ih =>
    have hU : mle (U m Y T g) hi = sumTo (fun j => mul (Y g j) (atHi T hi j)) (2 ^ m) := by
      unfold U
      rw [mle_sumTo (fun j i => mul (Y g j) (T i j))]
      exact sumTo_congr _ (fun j _ => mle_scale _ _ _)
    change sumTo (fun j => mul (add (Y g j) (mul gamma (mix gs Y gamma j))) (atHi T hi j)) (2 ^ m) =
      add (mle (U m Y T g) hi) (mul gamma (rlc (gs.map fun g => mle (U m Y T g) hi) gamma))
    simp only [right_distrib, mul_assoc, sumTo_add, Shared.sumTo_scale, ih, hU]

def loA (G : Nat) (Y : Nat → Nat → F) (gamma : F) (_ : Nat) : Nat → F :=
  mix (List.range G) Y gamma

def loB (T : Nat → Nat → F) (hi : List F) (_ : Nat) : Nat → F := atHi T hi

theorem lo_start (m G : Nat) (Y T : Nat → Nat → F) (hi : List F) (gamma : F) :
    residual m 1 (loA G Y gamma) (loB T hi) [] = rlc (values m G Y T hi) gamma := by
  show add zero (honestSum m (loA G Y gamma 0) (loB T hi 0) []) = _
  rw [zero_add]
  exact mix_sum m (List.range G) Y T hi gamma

theorem lo_end (m G : Nat) (Y T : Nat → Nat → F) (c : Coins F) (hlen : c.lo.length = m) :
    residual m 1 (loA G Y c.gamma) (loB T c.hi) c.lo = mul (weight G Y c.gamma c.lo) (opening T c) := by
  rw [residual_final _ _ _ _ _ hlen]
  show add zero (mul (mle (mix (List.range G) Y c.gamma) c.lo) (opening T c)) = _
  rw [zero_add, mix_mle]
  rfl

end Algebra

section Rounds

variable [LawfulIntegralDomain F] [DecidableEq F]

/-- Equal-length, distinct coefficient lists with the same evaluation at x. -/
def collision (a b : List F) (x : F) : Bool :=
  decide (a.length = b.length ∧ a ≠ b ∧ rlc a x = rlc b x)

theorem collision_bound (a b : List F) (S : List F) (hS : S.Nodup) :
    (S.filter (collision a b)).length ≤ b.length - 1 := by
  by_cases h : a.length = b.length ∧ a ≠ b
  · have hp : 0 < b.length := by
      cases b with
      | nil => simp at h
      | cons => exact Nat.succ_pos _
    have hb : b.length = b.length - 1 + 1 := by omega
    refine Nat.le_trans (length_filter_mono S _ _ ?_)
      (rlc_roots_le _ a b (h.1.trans hb) hb h.2 S hS)
    intro x _ hx
    exact decide_eq_true (of_decide_eq_true hx).2.2
  · have hz : ∀ x : F, collision a b x = false := by
      intro x
      exact decide_eq_false fun p => h ⟨p.1, p.2.1⟩
    have he : S.filter (collision a b) = [] := by
      clear hS
      induction S with
      | nil => rfl
      | cons x xs ih => rw [List.filter_cons, hz x]; exact ih
    rw [he]
    exact Nat.zero_le _

theorem eq_on_miss (a b : List F) (x : F) (hlen : a.length = b.length)
    (miss : collision a b x = false) (h : rlc a x = rlc b x) : a = b := by
  apply Decidable.byContradiction
  intro ne
  exact Bool.false_ne_true (miss.symm.trans (decide_eq_true ⟨hlen, ne, h⟩))

/-- The root set is fixed by the tables, the prefix and the message, before x. -/
def badRound (n G : Nat) (A B : Nat → Nat → F) (pref : List F) (v : F) (a : F × F) : F → Bool :=
  collision (decode v a).coeffs (trueRound n G A B pref).coeffs

theorem badRound_bound (n G : Nat) (A B : Nat → Nat → F) (pref : List F) (v : F)
    (a : F × F) (S : List F) (hS : S.Nodup) :
    (S.filter (badRound n G A B pref v a)).length ≤ 2 :=
  collision_bound _ (trueRound n G A B pref).coeffs S hS

/-- The exception at gamma is separate from the quadratic rounds. -/
theorem batch_bound (m G : Nat) (Y T : Nat → Nat → F) (hi vs : List F)
    (S : List F) (hS : S.Nodup) :
    (S.filter (collision vs (values m G Y T hi))).length ≤ G - 1 := by
  simpa only [values, List.length_map, List.length_range] using
    collision_bound vs (values m G Y T hi) S hS

def hit (n G : Nat) (A B : Nat → Nat → F) :
    List F → F → List (F × F) → List F → Bool
  | pref, v, a :: ms, x :: xs =>
    badRound n G A B pref v a x ||
      hit n G A B (pref ++ [x]) ((decode v a).eval x) ms xs
  | _, _, _, _ => false

theorem run_sound (h2 : Char2 F) (n G : Nat) (A B : Nat → Nat → F) :
    ∀ (pref : List F) (v : F) (ms : List (F × F)) (xs : List F),
    pref.length + xs.length = n → ms.length = xs.length →
    hit n G A B pref v ms xs = false →
    run v ms xs = residual n G A B (pref ++ xs) → residual n G A B pref = v
  | pref, v, [], [], _, _, _, h => by simpa [run] using h.symm
  | _, _, [], _ :: _, _, hl, _, _ => by simp at hl
  | _, _, _ :: _, [], _, hl, _, _ => by simp at hl
  | pref, v, a :: ms, x :: xs, hn, hl, good, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hn hl
    simp only [hit, Bool.or_eq_false_iff] at good
    have hlt : pref.length < n := by omega
    have ih := run_sound h2 n G A B (pref ++ [x]) ((decode v a).eval x) ms xs
      (by simp only [List.length_append, List.length_singleton]; omega) hl good.2
      (by simpa only [run, List.append_assoc, List.singleton_append] using h)
    have eq : decode v a = trueRound n G A B pref := by
      have e := eq_on_miss (decode v a).coeffs (trueRound n G A B pref).coeffs x rfl good.1
        (ih.symm.trans (trueRound_eval n G A B pref hlt x).symm)
      exact congrArg UniPoly.mk e
    rw [← trueRound_split n G A B pref hlt, ← eq, decode_split h2]

/-- The honest prover sends coefficients 0 and 2, even on a zero polynomial. -/
def honestMsg (n G : Nat) (A B : Nat → Nat → F) (pref : List F) : F × F :=
  (coeff n G A B pref 0, coeff n G A B pref 2)

omit [DecidableEq F] in
theorem honest_decode (h2 : Char2 F) (n G : Nat) (A B : Nat → Nat → F) (pref : List F)
    (hl : pref.length < n) :
    decode (residual n G A B pref) (honestMsg n G A B pref) = trueRound n G A B pref := by
  have h := trueRound_split n G A B pref hl
  simp only [trueRound, UniPoly.eval, UniPoly.evalCoeffs, zero_mul, one_mul, mul_zero,
    add_zero, add_cancel_left_char2 h2] at h
  unfold decode trueRound honestMsg
  rw [← h, add_assoc, add_self_char2 h2, add_zero]

def messages (send : List F → F × F) : List F → List F → List (F × F)
  | _, [] => []
  | pref, x :: xs => send pref :: messages send (pref ++ [x]) xs

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem messages_length (send : List F → F × F) : ∀ pref xs,
    (messages send pref xs).length = xs.length
  | _, [] => rfl
  | _, _ :: _ => by rw [messages, List.length_cons, messages_length, List.length_cons]

theorem run_complete (h2 : Char2 F) (n G : Nat) (A B : Nat → Nat → F) :
    ∀ (pref xs : List F), pref.length + xs.length = n →
    let ms := messages (honestMsg n G A B) pref xs
    let v := residual n G A B pref
    run v ms xs = residual n G A B (pref ++ xs) ∧ hit n G A B pref v ms xs = false
  | pref, [], _ => by simp [messages, run, hit]
  | pref, x :: xs, hn => by
    rw [List.length_cons] at hn
    have lt : pref.length < n := by omega
    have ih := run_complete h2 n G A B (pref ++ [x]) xs
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [messages, run, hit, badRound, collision, honest_decode h2 n G A B pref lt,
      ne_eq, not_true_eq_false, false_and, and_false, decide_false, Bool.false_or,
      trueRound_eval n G A B pref lt]
    simpa only [List.append_assoc, List.singleton_append] using ih


/-- The exceptional set can be nonempty and proper on the very same tables. With
the honest message and a different incoming scalar, the two polynomials differ by
a nonzero multiple of X. Thus 0 is exceptional and 1 is not. -/
theorem round_nontrivial (h2 : Char2 F) (n G : Nat) (A B : Nat → Nat → F) (pref : List F)
    (hl : pref.length < n) :
    ∃ v a, v ≠ residual n G A B pref ∧ badRound n G A B pref v a zero = true ∧
      badRound n G A B pref v a one = false := by
  let t := residual n G A B pref
  let a := honestMsg n G A B pref
  let v := add t one
  have hv : v ≠ t := by
    intro e
    exact LawfulIntegralDomain.zero_ne_one (add_left_cancel ((add_zero t).trans e.symm))
  refine ⟨v, a, hv, ?_⟩
  unfold badRound
  rw [← honest_decode h2 n G A B pref hl]
  have hz : (decode v a).eval zero = (decode t a).eval zero := by
    simp only [decode, UniPoly.eval, UniPoly.evalCoeffs, zero_mul]
  have ho : (decode v a).eval one ≠ (decode t a).eval one := by
    intro he
    apply hv
    rw [← decode_split h2 v a, ← decode_split h2 t a, hz, he]
  exact ⟨decide_eq_true ⟨rfl, fun e => ho (congrArg (fun cs => rlc cs one) e), hz⟩,
    decide_eq_false fun e => ho e.2.2⟩

end Rounds

section Receiver

variable [LawfulIntegralDomain F] [DecidableEq F]

/-- The two terminal checks in `verify_layout`. No private table is read here. -/
def verify (n m G : Nat) (X Y : Nat → Nat → F) (target : F) (p : Proof F) (c : Coins F) : Bool :=
  decide (c.hi.length = n ∧ c.lo.length = m ∧
    p.hiRounds.length = n ∧ p.familyEvals.length = G ∧ p.loRounds.length = m ∧
    run target p.hiRounds c.hi = combined G X c.hi p.familyEvals ∧
    run (rlc p.familyEvals c.gamma) p.loRounds c.lo = mul (weight G Y c.gamma c.lo) p.tableEval)

/-- A root of a nonzero difference polynomial, in transcript order. For the soundness
analysis only. Neither the receiver nor the proof carries the true family evaluations. -/
def badCoins (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (p : Proof F) (c : Coins F) : Bool :=
  hit n G X (U m Y T) [] target p.hiRounds c.hi ||
    (collision p.familyEvals (values m G Y T c.hi) c.gamma ||
    hit m 1 (loA G Y c.gamma) (loB T c.hi) [] (rlc p.familyEvals c.gamma) p.loRounds c.lo)

def Bad (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (p : Proof F) (c : Coins F) : Prop :=
  badCoins n m G X Y T target p c = true

/-- From the authenticated evaluation, first recover the gamma-weighted sum, then
every U evaluation, and finally the original functional on the committed table. -/
theorem sound (h2 : add (one : F) one = zero) (n m G : Nat) (X Y T : Nat → Nat → F)
    (target : F) (p : Proof F) (c : Coins F)
    (hv : verify n m G X Y target p c = true)
    (ho : p.tableEval = opening T c)
    (hgood : ¬ Bad n m G X Y T target p c) :
    total n m G X Y T = target := by
  obtain ⟨hi, lo, hh, hg, hl, h1, h2'⟩ := of_decide_eq_true hv
  have miss : badCoins n m G X Y T target p c = false := Bool.eq_false_iff.mpr hgood
  simp only [badCoins, Bool.or_eq_false_iff] at miss
  rw [ho, ← lo_end m G Y T c lo] at h2'
  have hb := run_sound h2 m 1 (loA G Y c.gamma) (loB T c.hi) [] _ _ c.lo
    (by simp [lo]) (hl.trans lo.symm) miss.2.2 h2'
  rw [lo_start] at hb
  have hv' := eq_on_miss p.familyEvals (values m G Y T c.hi) c.gamma
    (by simp [values, hg]) miss.2.1 hb.symm
  rw [hv', ← hi_end n m G X Y T c.hi hi] at h1
  rw [← hi_start]
  exact run_sound h2 n G X (U m Y T) [] target _ c.hi
    (by simp [hi]) (hh.trans hi.symm) miss.1 h1

/-- Honest transcript for every choice of challenges, including zero. -/
theorem complete (h2 : add (one : F) one = zero) (n m G : Nat) (X Y T : Nat → Nat → F)
    (target : F) (c : Coins F) (hhi : c.hi.length = n) (hlo : c.lo.length = m)
    (ht : total n m G X Y T = target) :
    ∃ p : Proof F, verify n m G X Y target p c = true ∧ p.tableEval = opening T c ∧
      ¬ Bad n m G X Y T target p c := by
  refine ⟨⟨messages (honestMsg n G X (U m Y T)) [] c.hi, values m G Y T c.hi,
    messages (honestMsg m 1 (loA G Y c.gamma) (loB T c.hi)) [] c.lo, opening T c⟩, ?_⟩
  have H := run_complete h2 n G X (U m Y T) [] c.hi (by simp [hhi])
  have L := run_complete h2 m 1 (loA G Y c.gamma) (loB T c.hi) [] c.lo (by simp [hlo])
  simp only [List.nil_append, hi_start, ht, hi_end n m G X Y T c.hi hhi] at H
  simp only [List.nil_append, lo_start, lo_end m G Y T c hlo] at L
  refine ⟨decide_eq_true ⟨hhi, hlo, (messages_length _ _ _).trans hhi, by simp [values],
    (messages_length _ _ _).trans hlo, H.1, L.1⟩, rfl, ?_⟩
  simp [Bad, badCoins, H.2, L.2, collision]

end Receiver


/-! ## Counting over adaptive strategies -/

/-- The sender knows the challenges so far. In particular, it sends the family vector
after the hi rounds and before learning gamma. -/
structure Strategy (F : Type) where
  hi : List F → F × F
  families : List F → List F
  lo : List F → F → List F → F × F
  table : List F → F → List F → F

def play (P : Strategy F) (c : Coins F) : Proof F :=
  ⟨messages P.hi [] c.hi, P.families c.hi, messages (P.lo c.hi c.gamma) [] c.lo,
    P.table c.hi c.gamma c.lo⟩

private theorem first_coin (S : List F) (k a b : Nat) (bad : F → Bool) (event : List F → Bool)
    (hbad : (S.filter bad).length ≤ a)
    (hrest : ∀ x, bad x = false →
      ((tuples S k).filter (fun xs => event (x :: xs))).length * S.length ≤ b * S.length ^ k) :
    ((tuples S (k + 1)).filter event).length * S.length ≤ (a + b) * S.length ^ (k + 1) := by
  rw [Shared.tuples_succ_filter_length]
  refine Nat.le_trans (sum_split S bad _ (S.length ^ k) (b * S.length ^ k) S.length
    (fun _ _ => filter_tuples_le S _ k) (fun x _ => hrest x)) ?_
  rw [Nat.pow_succ, Nat.add_mul, Nat.mul_comm S.length (b * _), Nat.mul_assoc b]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _

section Count

variable [LawfulIntegralDomain F] [DecidableEq F]

def unpack (n : Nat) (rs : List F) : Coins F :=
  ⟨rs.take n, (rs.drop n).headD zero, (rs.drop n).tail⟩

def hits (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (P : Strategy F) (rs : List F) : Bool :=
  let c := unpack n rs
  badCoins n m G X Y T target (play P c) c

def accepts (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (P : Strategy F) (rs : List F) : Bool :=
  let c := unpack n rs
  let p := play P c
  verify n m G X Y target p c && decide (p.tableEval = opening T c)

theorem hit_count (S : List F) (hS : S.Nodup) (n G : Nat) (A B : Nat → Nat → F)
    (send : List F → F × F) (k : Nat) (pref : List F) (v : F) :
    ((tuples S k).filter fun xs => hit n G A B pref v (messages send pref xs) xs).length * S.length ≤
      (2 * k) * S.length ^ k := by
  induction k generalizing pref v with
  | zero => simp [tuples, messages, hit]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * k)]
    refine first_coin S k 2 (2 * k) _ _
      (badRound_bound n G A B pref v (send pref) S hS) ?_
    intro x good
    simp only [messages, hit, good, Bool.false_or]
    exact ih _ _

/-- The union of the explicit root events is small for every adaptive prover and table,
including tables on which the initial claim is true. -/
theorem bad_count (S : List F) (hS : S.Nodup)
    (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (P : Strategy F) :
    ((tuples S (n + (m + 1))).filter (hits n m G X Y T target P)).length * S.length ≤
      (2 * n + ((G - 1) + 2 * m)) * S.length ^ (n + (m + 1)) := by
  refine count_compose S n (m + 1) _ _ _ _
    (hit_count S hS n G X (U m Y T) P.hi n [] target) ?_
  intro hi hhi good
  have len := tuples_length S n hi hhi
  refine first_coin S m (G - 1) (2 * m) _ _
    (batch_bound m G Y T hi (P.families hi) S hS) ?_
  intro gamma noBatch
  have split : ∀ lo, unpack n (hi ++ gamma :: lo) = ⟨hi, gamma, lo⟩ := by
    intro lo
    unfold unpack
    rw [← len, List.take_left, List.drop_left]
    rfl
  simp only [hits, split, badCoins, play, good, noBatch, Bool.false_or]
  exact hit_count S hS m 1 (loA G Y gamma) (loB T hi) (P.lo hi gamma) m [] _

theorem sound_count (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup)
    (n m G : Nat) (X Y T : Nat → Nat → F) (target : F) (P : Strategy F)
    (hne : total n m G X Y T ≠ target) :
    ((tuples S (n + (m + 1))).filter (accepts n m G X Y T target P)).length * S.length ≤
      (2 * n + ((G - 1) + 2 * m)) * S.length ^ (n + (m + 1)) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _
    (length_filter_mono _ _ _ ?_)) (bad_count S hS n m G X Y T target P)
  intro rs _ ha
  obtain ⟨hv, ho⟩ := Bool.and_eq_true_iff.mp ha
  apply Decidable.byContradiction
  intro miss
  exact hne (sound h2 n m G X Y T target (play P (unpack n rs)) (unpack n rs)
    hv (of_decide_eq_true ho) miss)

end Count

#assert_std_axioms round_nontrivial bad_count sound_count sound complete badRound_bound batch_bound opening_flat

end Dsig.Spine.LinearWiring
