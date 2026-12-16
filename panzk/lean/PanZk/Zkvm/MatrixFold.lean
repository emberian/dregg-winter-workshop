import Dsig.Spine.CarriedMatrixClaim
import PanZk.Zkvm.BinExtVole

/-!
# Public wiring folds with an adaptive frontier

One fixed registration chooses a table on `n` Boolean coordinates. This is
the MLE part of a public query. A general SFQ1 response can involve
several matrices, public constants and products, so it must first be
lowered to claims about those tables.

For positive widths the verifier uses the claim and singleton semantics of
`dsig-slab/src/carried_public.rs`. We supply the honest round polynomials
required by `Dsig.Spine.CarriedMatrixClaim`, even for a false batch.
The counting arguments use fresh independent uniform challenges. A
Fiat–Shamir application separately needs binding of the registry, the
ordered claims before the mixer, and each round before its coin, plus a
reduction justifying its challenge experiment.
-/
namespace PanZk.Zkvm.MatrixFold

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.CarriedMatrixClaim
open Dsig.Crypto.RingSwitchSubfield CommRingOps LawfulCommRing
open Dsig.BinField

set_option autoImplicit false
variable {R : Type} [LawfulIntegralDomain R]

private theorem cube_sum (n : Nat) (f : List Bool → R) :
    boolSum n f = rsum (2 ^ n) (fun y => f (lsbBits n y)) := by
  induction n generalizing f with
  | zero =>
    change f [] = add zero (f [])
    exact (zero_add _).symm
  | succ n ih =>
    rw [boolSum, ih, ih, show 2 ^ (n+1) = 2 * 2 ^ n by rw [Nat.pow_succ]; omega,
      rsum_even_odd]
    simp only [lsbBits_even, lsbBits_odd]

/-- Restricted honest summand of the random linear combination. -/
def paired (M W : List Bool → R) (r : List R) : R :=
  mul (mle r W) (mle r M)

def remaining (n : Nat) (M W : List Bool → R) (p : List R) : R :=
  hsum (n - p.length) (fun t => paired M W (p ++ t))

theorem remaining_start (n : Nat) (M : List Bool → R) (a : R)
    (cs : List (PublicMatrixClaim R)) :
    remaining n M (foldWeight a cs) [] = foldSum n M a cs := by
  unfold remaining hsum paired
  simp only [List.nil_append, List.length_nil, Nat.sub_zero, mle_bits]
  rw [cube_sum]
  unfold foldSum ClaimBatch.batchSum
  exact rsum_congr _ _ _ fun _ _ => mul_comm _ _

theorem remaining_split (n : Nat) (M W : List Bool → R) (p : List R)
    (hp : p.length < n) :
    remaining n M W p =
      add (remaining n M W (p ++ [zero])) (remaining n M W (p ++ [one])) := by
  unfold remaining hsum
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [show n - p.length = n - (p.length + 1) + 1 by omega, boolSum]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, bit,
    Bool.false_eq_true, ↓reduceIte]

theorem remaining_end (n : Nat) (M W : List Bool → R) (p : List R)
    (hp : p.length = n) : remaining n M W p = paired M W p := by
  simp [remaining, hsum, hp, boolSum]

/-- Every honest message is the product of two affine factors summed
    over the untouched suffix. This discharges the degree hypothesis. -/
theorem remaining_deg (n : Nat) (M W : List Bool → R) (p : List R) :
    DegLe 2 (fun x => remaining n M W (p ++ [x])) := by
  have h : IndivDegLe 2 (paired M W) :=
    fun lo hi => (mle_indivDegLe W lo hi).mul (mle_indivDegLe M lo hi)
  simpa only [remaining, List.length_append, List.length_cons, List.length_nil,
    List.append_assoc, List.cons_append, List.nil_append] using
    degLe_roundPoly h (n - (p.length + 1)) p

abbrev Coin (R : Type) := R × List R

/-- The verifier's round strategy only sees the mixer and previous coins.
    The final value may depend on every challenge in this step. -/
structure Step (R : Type) where
  inputs : List (PublicMatrixClaim R)
  emptyRounds : Bool
  rounds : R → List R → UniPoly R
  value : R → List R → R

variable [DecidableEq R]

def Step.ok (s : Step R) (c : Coin R) : Bool :=
  foldAcceptsExact s.inputs s.emptyRounds s.rounds s.value c.1 c.2

def Step.out (s : Step R) (c : Coin R) : PublicMatrixClaim R :=
  foldOutputClaim s.inputs s.value c.1 c.2

/-- Multiplicity is preserved. Only the exact singleton branch has zero cost. -/
def cost (n k : Nat) := if k ≤ 1 then 0 else k - 1 + 2*n

def coins (S : List R) (n : Nat) := coinPairs S (Twist.tuples S n)

theorem one_step (S : List R) (nd : S.Nodup) (pos : 0 < S.length)
    (n : Nat) (M : List Bool → R) (s : Step R)
    (width : ∀ c ∈ s.inputs, c.1.length = n)
    (bad : ∃ c ∈ s.inputs, ¬ c.Holds M) :
    ((coins S n).filter (fun c => s.ok c && decide ((s.out c).Holds M))).length ≤
      cost n s.inputs.length * S.length ^ n := by
  classical
  have none : ((coins S n).filter fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (by simp)
  cases h : s.inputs with
  | nil => simp [h] at bad
  | cons x xs =>
    cases xs with
    | nil =>
      obtain ⟨y, hy, hn⟩ := bad
      have e : y = x := by simpa [h] using hy
      subst y
      simp [Step.out, h, foldOutputClaim, hn, none]
    | cons y ys =>
      let W := fun a => foldWeight a s.inputs
      let G := fun a p => (remaining_deg n M (W a) p).choose
      have hg (a p) := (remaining_deg n M (W a) p).choose_spec
      have B := fold_public_matrix_claims_sound_count S nd pos n M s.inputs width bad
        (fun a => remaining n M (W a)) G
        (fun a => remaining_start n M a s.inputs)
        (fun a p x _ => ((hg a p).2 x).symm)
        (fun a p _ => (hg a p).1)
        (fun a p hp => remaining_split n M (W a) p hp)
        (fun a p hp => remaining_end n M (W a) p hp)
        s.rounds s.value
      cases he : s.emptyRounds with
      | true => simp [Step.ok, h, he, foldAcceptsExact, none]
      | false =>
        simpa [coins, Step.ok, Step.out, foldAcceptsExact, foldOutputClaim,
          PublicMatrixClaim.Holds, cost, h, he] using B

#assert_std_axioms one_step

/-! ## Adaptive folds

Index steps by all *previous* challenge pairs. The public schedule
`budget i` caps the degree charge at step i. A singleton can use zero
budget. We may formally sample an unused point for that branch without
changing the probability. The log contains a step for each distinct
fold, not for every edge that later references its output. -/

abbrev Strategy (R : Type) := List (Coin R) → Step R
abbrev Batch (R : Type) := List (PublicMatrixClaim R)

/-- Witness that the degree cap and all round checks can be satisfied.
    Choice picks one polynomial representation of each honest message. -/
private noncomputable def roundsFor (n : Nat) (M W : List Bool → R) (p : List R) :
    UniPoly R := (remaining_deg n M W p).choose

private theorem honestRun (n : Nat) (M W : List Bool → R) (p rs : List R)
    (len : p.length + rs.length = n) :
    Twist.scRun (roundsFor n M W) (fun _ => 2) p (remaining n M W p) rs =
      some (paired M W (p ++ rs)) := by
  induction rs generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    rw [Twist.scRun, List.append_nil, remaining_end n M W p len]
  | cons x rs ih =>
    have hp : p.length < n := by simp only [List.length_cons] at len; omega
    have eval (y : R) : (roundsFor n M W p).eval y = remaining n M W (p ++ [y]) :=
      ((remaining_deg n M W p).choose_spec.2 y).symm
    have deg : (roundsFor n M W p).coeffs.length ≤ 2 + 1 := (remaining_deg n M W p).choose_spec.1
    rw [Twist.scRun, ite_eq_left ⟨deg, by rw [eval, eval, ← remaining_split _ _ _ _ hp]⟩, eval]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (p ++ [x]) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)

/-- Non-vacuity for arbitrary nonempty batches and positive width.
    The honest strategy works at every mixer and final evaluation point,
    even for repeated queries or a vanishing combined weight. -/
theorem honest_step (n : Nat) (pos : 0 < n) (M : List Bool → R) (cs : Batch R)
    (ne : cs ≠ []) (width : ∀ x ∈ cs, x.1.length = n) (ok : ∀ x ∈ cs, x.Holds M) :
    ∃ s : Step R, s.inputs = cs ∧
      (s.emptyRounds = true ↔ cs.length = 1) ∧
      ∀ c : Coin R, c.2.length = n →
        s.ok c = true ∧ (s.out c).1.length = n ∧ (s.out c).Holds M := by
  classical
  match cs with
  | [] => exact (ne rfl).elim
  | [x] =>
    refine ⟨⟨[x], true, fun _ _ => ⟨[]⟩, fun _ _ => x.2⟩, rfl, by simp, ?_⟩
    intro c _
    simp [Step.ok, Step.out, foldOutputClaim, foldAcceptsExact, width x (by simp), ok x (by simp)]
  | x :: y :: rest =>
    let cs := x :: y :: rest
    let W := fun a => foldWeight a cs
    let P := fun a => roundsFor n M (W a)
    refine ⟨⟨cs, decide (n = 0), P, fun _ r => mle r M⟩, rfl, ?_, ?_⟩
    · simp [Nat.ne_of_gt pos]
    intro c h
    have hr := honestRun n M (W c.1) [] c.2 (by simpa using h)
    have init : remaining n M (W c.1) [] = rlc c.1 (cs.map Prod.snd) :=
      (remaining_start n M c.1 cs).trans (fold_public_matrix_claims_complete n M c.1 cs width ok)
    have weight : mle c.2 (W c.1) = foldWeightAt c.1 cs c.2 :=
      mle_foldWeight c.1 cs c.2 (by rw [h]; exact width)
    rw [init, List.nil_append, paired, weight] at hr
    simp only [Step.ok, Step.out, Nat.ne_of_gt pos, decide_false, cs, foldAcceptsExact,
      foldOutputClaim, Bool.not_false, Bool.true_and, PublicMatrixClaim.Holds, h, and_true]
    change foldAccepts cs P (fun _ r => mle r M) c.1 c.2 = true
    unfold foldAccepts
    change Twist.scRun (P c.1) _ _ _ _ = _ at hr
    rw [hr]
    simp

#assert_std_axioms honest_step

def Allowed (n allowance : Nat) (s : Step R) : Prop :=
  s.inputs ≠ [] ∧ cost n s.inputs.length ≤ allowance ∧
  ∀ c ∈ s.inputs, c.1.length = n

/-- Ghost event, never evaluated by the verifier. -/
def Escape (n allowance : Nat) (M : List Bool → R) (s : Step R) (c : Coin R) : Prop :=
  Allowed n allowance s ∧ (∃ x ∈ s.inputs, ¬ x.Holds M) ∧
    s.ok c = true ∧ (s.out c).Holds M

/-- Store the tape newest-first so that the previous adaptive state
    is literally the tail. -/
def Leaked (n : Nat) (budget : Nat → Nat) (M : List Bool → R)
    (play : Strategy R) : List (Coin R) → Prop
  | [] => False
  | c :: past => Leaked n budget M play past ∨
      Escape n (budget past.length) M (play past.reverse) c

private noncomputable def live (n : Nat) (budget : Nat → Nat) (M : List Bool → R)
    (play : Strategy R) (pref : List (Coin R)) : Bool := by
  classical
  exact decide (Leaked n budget M play pref.reverse)

private theorem flips (S : List R) (nd : S.Nodup) (pos : 0 < S.length)
    (n : Nat) (M : List Bool → R) (budget : Nat → Nat) (play : Strategy R)
    (p : List (Coin R)) (clean : live n budget M play p = false) :
    ((coins S n).filter fun c => live n budget M play (p ++ [c])).length ≤
      budget p.length * S.length ^ n := by
  classical
  have old : ¬ Leaked n budget M play p.reverse := by simpa [live] using clean
  have esc (c) (h : live n budget M play (p ++ [c]) = true) :
      Escape n (budget p.length) M (play p) c := by
    simpa [live, Leaked, old] using h
  by_cases ex : ∃ c, live n budget M play (p ++ [c]) = true
  · obtain ⟨c, hc⟩ := ex
    have ⟨⟨_, lim, len⟩, bad, _, _⟩ := esc c hc
    refine Nat.le_trans ?_ (Nat.le_trans (one_step S nd pos n M (play p) len bad)
      (Nat.mul_le_mul_right _ lim))
    apply Twist.length_filter_mono
    intro r _ hr
    simp [(esc r hr).2.2.1, (esc r hr).2.2.2]
  · rw [List.filter_eq_nil_iff.mpr (fun c _ h => ex ⟨c,h⟩)]
    exact Nat.zero_le _

/-- A legal fold replaces a batch by exactly one output. A previously
    carried claim must either be included among the inputs or kept. Thus
    one shared claim may be consumed repeatedly, and the current batch
    can also contain fresh claims. The ledger is ghost state. -/
inductive Trace (n : Nat) (budget : Nat → Nat) (play : Strategy R)
    (initial : Batch R) : List (Coin R) → Batch R → Batch R → Prop where
  | start : Trace n budget play initial [] initial initial
  | step {past frontier ledger} (c : Coin R) (keep : Batch R)
      (prev : Trace n budget play initial past frontier ledger)
      (shape : Allowed n (budget past.length) (play past.reverse))
      (covers : ∀ x ∈ frontier, x ∈ (play past.reverse).inputs ∨ x ∈ keep)
      (checked : (play past.reverse).ok c = true) :
      Trace n budget play initial (c :: past) ((play past.reverse).out c :: keep)
        ((play past.reverse).inputs ++ ledger)

/-- Without a false-to-true fold, a true final frontier certifies every
    original and intermediate input, including late additions. -/
theorem recover {n : Nat} {budget : Nat → Nat} {play : Strategy R} {initial : Batch R}
    {past : List (Coin R)} {frontier ledger : Batch R} (M : List Bool → R)
    (tr : Trace n budget play initial past frontier ledger)
    (clean : ¬ Leaked n budget M play past)
    (final : ∀ x ∈ frontier, x.Holds M) : ∀ x ∈ ledger, x.Holds M := by
  induction tr with
  | start => exact final
  | @step tape fr log c keep _ shape covers checked ih =>
    have all (x) (hx : x ∈ (play tape.reverse).inputs) : x.Holds M := by
      apply Classical.byContradiction
      intro bad
      exact clean (Or.inr ⟨shape, ⟨x,hx,bad⟩, checked, final _ List.mem_cons_self⟩)
    have old : ∀ x ∈ fr, x.Holds M := by
      intro x hx
      exact (covers x hx).elim (all x) (fun h => final x (List.mem_cons_of_mem _ h))
    have c0 : ¬ Leaked n budget M play tape := fun h => clean (Or.inl h)
    intro x hx
    exact (List.mem_append.mp hx).elim (all x) (ih c0 old x)

#assert_std_axioms recover

/-- One final MLE evaluation at a point of the registered width. -/
def FalseRoot (n : Nat) (budget : Nat → Nat) (M : List Bool → R)
    (play : Strategy R) (initial : Batch R) (tape : List (Coin R)) : Prop :=
  ∃ root ledger, Trace n budget play initial tape.reverse [root] ledger ∧
    root.1.length = n ∧ root.Holds M ∧ ∃ x ∈ ledger, ¬ x.Holds M

noncomputable def falseCount (S : List R) (n rounds : Nat) (budget : Nat → Nat)
    (M : List Bool → R) (play : Strategy R) (initial : Batch R) : Nat := by
  classical
  exact ((Twist.tuples (coins S n) rounds).filter fun tape =>
    decide (FalseRoot n budget M play initial tape)).length

private theorem scale_sum (d : Nat → Nat) (c s k : Nat) :
    Twist.degSum (fun i => d i * c) s k = Twist.degSum d s k * c := by
  induction k generalizing s with
  | zero => simp [Twist.degSum]
  | succ k ih => rw [Twist.degSum, Twist.degSum, ih (s + 1), Nat.add_mul]

/-- A single true root after any adaptive sequence of successful folds
    binds the whole ledger except on at most a sum-of-charges / |S|
    fraction of the fresh public coin tapes. No honest-oracle hypotheses. -/
theorem adaptive_bound (S : List R) (nd : S.Nodup) (pos : 0 < S.length)
    (n rounds : Nat) (budget : Nat → Nat)
    (M : List Bool → R) (play : Strategy R) (initial : Batch R) :
    falseCount S n rounds budget M play initial * S.length ≤
      Twist.degSum budget 0 rounds * (S.length ^ (n + 1)) ^ rounds := by
  classical
  let h := live n budget M play
  have inc : falseCount S n rounds budget M play initial ≤
      ((Twist.tuples (coins S n) rounds).filter h).length := by
    unfold falseCount
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨r, log, tr, _, hr, x, hx, bad⟩ := of_decide_eq_true ha
    unfold h live
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (recover M tr clean (by simpa using hr) x hx)
  have init : h [] = false := by simp [h, live, Leaked]
  have b := Twist.rbr_count (coins S n) h (fun i => budget i * S.length ^ n) rounds
    (fun p _ c => flips S nd pos n M budget play p c) rounds [] (by simp) init
  have len : (coins S n).length = S.length ^ (n + 1) := by
    rw [coins, length_coinPairs, length_tuples_eq, Nat.pow_succ, Nat.mul_comm]
  rw [Twist.countLive_eq_filter_length, len, scale_sum] at b
  simp only [List.nil_append, List.length_nil] at b
  have bp : 0 < S.length ^ n := Nat.pow_pos pos
  apply Nat.le_trans (Nat.mul_le_mul_right S.length inc)
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_right_comm (Twist.degSum budget 0 rounds)]
  exact b

set_option exponentiation.threshold 321 in
/-- Concrete binary schedule. Each actual binary fold adds (1 + 2n)
    to the numerator, regardless of the shape of its two subtrees.
    A single propagated claim may instead take the zero-charge branch. -/
theorem binary_bound (n rounds : Nat) (M : List Bool → BinExt320)
    (play : Strategy BinExt320) (initial : Batch BinExt320) :
    falseCount BinExt320.elems n rounds (fun _ => 1 + 2*n) M play initial * 2^320 ≤
      (rounds * (1 + 2*n)) * ((2^320) ^ (n + 1)) ^ rounds := by
  have b := adaptive_bound BinExt320.elems BinExt320.nodup_elems
    (by rw [BinExt320.length_elems]; exact Nat.pow_pos (by decide))
    n rounds (fun _ => 1 + 2*n) M play initial
  rw [Twist.degSum_const _ (1 + 2*n) _ _ (fun _ _ => rfl), BinExt320.length_elems] at b
  exact b

#assert_std_axioms adaptive_bound
#assert_std_axioms binary_bound

/-! ## Rust quadratic message compression

`round_eval` transmits just the constant and quadratic coefficients. The
third coefficient is determined by the incoming claim in characteristic
two. The sender can choose the pair adaptively at every prefix. -/
abbrev PairSender := List BinExt320 → BinExt320 × BinExt320

def advance (t : BinExt320) (p : BinExt320 × BinExt320) (r : BinExt320) :=
  add p.1 (mul r (add (add t p.2) (mul p.2 r)))

def runningRev (start : BinExt320) (p : PairSender) : List BinExt320 → BinExt320
  | [] => start
  | r :: rs => advance (runningRev start p rs) (p rs.reverse) r

def unpack (start : BinExt320) (p : PairSender) (xs : List BinExt320) : UniPoly BinExt320 :=
  ⟨[(p xs).1, add (runningRev start p xs.reverse) (p xs).2, (p xs).2]⟩

theorem compressed_rounds (start : BinExt320) (p : PairSender) (xs rs : List BinExt320) :
    Twist.scRun (unpack start p) (fun _ => 2) xs (runningRev start p xs.reverse) rs =
      some (runningRev start p (xs ++ rs).reverse) := by
  induction rs generalizing xs with
  | nil => simp [Twist.scRun]
  | cons r rs ih =>
    have eval (x : BinExt320) : (unpack start p xs).eval x =
        advance (runningRev start p xs.reverse) (p xs) x := by
      simp only [advance, unpack, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero]
      rw [mul_comm x (p xs).2]
    have ok : add ((unpack start p xs).eval zero) ((unpack start p xs).eval one) =
        runningRev start p xs.reverse := by
      rw [eval, eval]
      simp only [advance, zero_mul, mul_one, one_mul, add_zero, add_assoc,
        BinExtVole.binExt_add_self]
      rw [← add_assoc, BinExtVole.binExt_add_self, zero_add]
    rw [Twist.scRun, ite_eq_left ⟨Nat.le_refl 3, ok⟩, eval]
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.append_assoc, runningRev, List.reverse_reverse] using ih (xs ++ [r])

#assert_std_axioms compressed_rounds
end PanZk.Zkvm.MatrixFold
