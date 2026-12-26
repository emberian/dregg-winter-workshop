-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.FlatQueryCharge
import Dsig.Prelude.FlatSeals
import Dsig.Prelude.FlatTerminalTooth

/-!
# Flat continuations, verifier completion and joint charging

Binary Jolt §10.4, Theorem 10.6, the two round-escape terms. After the
lazy random oracle has answered the adversary, its record and output
determine a set D of sessions (`Seals.fixed`). This follows from binding
each cut to both neighbouring requests and post-terminal seals, outside
hash failures and guesses of the fresh 32-byte seals (`Seals.guess_bound`).
Those errors, commit sample errors and extraction are separate obligations.

Expose all remaining randomness except one independent terminal bit per
session. Every accepting escape needs one local escape and a passing bit
in **every** session. Counting terminal tapes gives the discount directly,
even when the local escape events depend on shared randomness.
-/

namespace Dsig.Prelude.FlatContinuations

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.OracleComp
open Dsig.Prelude.ProbabilisticRelationalHoare

/-- Sum of rational budgets, allowing different denominators. -/
def sumProb : (m : Nat) → (Fin m → QProb) → QProb
  | 0, _ => .zero
  | m + 1, f => (sumProb m fun i => f i.castSucc).add (f (Fin.last m))

private def larger (x y : QProb) : QProb :=
  if x.num * y.den ≤ y.num * x.den then y else x

/-- Largest session budget, zero for the empty set. -/
def maxProb : (m : Nat) → (Fin m → QProb) → QProb
  | 0, _ => .zero
  | m + 1, f => larger (maxProb m fun i => f i.castSucc) (f (Fin.last m))

theorem le_maxProb {m : Nat} (f : Fin m → QProb) (i : Fin m) :
    (f i).le (maxProb m f) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let a := maxProb m fun j => f j.castSucc
    let b := f (Fin.last m)
    have both : a.le (larger a b) ∧ b.le (larger a b) := by
      unfold larger QProb.le
      split <;> constructor <;> omega
    by_cases h : i.val < m
    · exact QProb.le_trans (ih (fun j => f j.castSucc) ⟨i.val, h⟩) both.1
    · have he : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he]
      exact both.2

theorem maxProb_le {m : Nat} (f : Fin m → QProb) (M : QProb)
    (h : ∀ i, (f i).le M) : (maxProb m f).le M := by
  induction m with
  | zero => simp [maxProb, QProb.zero, QProb.le]
  | succ m ih =>
    rw [maxProb, larger]
    split
    · exact h _
    · exact ih (fun i => f i.castSucc) (fun i => h i.castSucc)

private theorem sumProb_le_common {m den : Nat} (hd : 0 < den)
    (p : Fin m → QProb) (a : Fin m → Nat)
    (h : ∀ i, (p i).le ⟨a i, den, hd⟩) :
    (sumProb m p).le ⟨qsum m a, den, hd⟩ := by
  induction m with
  | zero => simp [sumProb, QProb.le, QProb.zero]
  | succ m ih =>
    rw [sumProb, qsum_succ]
    refine QProb.le_trans (QProb.add_le_add
      (ih (fun i => p i.castSucc) (fun i => a i.castSucc) fun i => h i.castSucc)
      (h (Fin.last m))) ?_
    simp only [QProb.le, QProb.add, Nat.add_mul, Nat.mul_assoc, Nat.le_refl]

private theorem common_le_sumProb {m den : Nat} (hd : 0 < den)
    (a : Fin m → Nat) (p : Fin m → QProb)
    (h : ∀ i, QProb.le ⟨a i, den, hd⟩ (p i)) :
    QProb.le ⟨qsum m a, den, hd⟩ (sumProb m p) := by
  induction m with
  | zero => simp [sumProb, QProb.le]
  | succ m ih =>
    rw [sumProb, qsum_succ]
    refine QProb.le_trans ?_ (QProb.add_le_add
      (ih (fun i => a i.castSucc) (fun i => p i.castSucc) fun i => h i.castSucc)
      (h (Fin.last m)))
    simp only [QProb.le, QProb.add, Nat.add_mul, Nat.mul_assoc, Nat.le_refl]

theorem sessions_le_terminal_factor (m : Nat) : m ≤ 2 ^ (m - 1) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [Nat.succ_sub_one]
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [Nat.pow_succ]; omega

/-- Sum over the escaping session, divided by 2 for each other terminal site. -/
def discounted (m : Nat) (H : Fin m → QProb) : QProb :=
  let s := sumProb m H
  ⟨s.num, s.den * 2 ^ (m - 1), Nat.mul_pos s.denPos (Nat.pow_pos (by decide))⟩

theorem discounted_le {m : Nat} (H : Fin m → QProb) (M : QProb)
    (h : ∀ i, (H i).le M) : (discounted m H).le M := by
  have hs := sumProb_le_common M.denPos H (fun _ => M.num) h
  rw [qsum_const] at hs
  change (sumProb m H).num * M.den ≤ M.num * ((sumProb m H).den * 2 ^ (m - 1))
  refine Nat.le_trans hs ?_
  have hm := Nat.mul_le_mul_right (M.num * (sumProb m H).den) (sessions_le_terminal_factor m)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

/-- The verifier-completion inequality, including the case D is empty. -/
theorem discounted_le_max {m : Nat} (H : Fin m → QProb) :
    (discounted m H).le (maxProb m H) :=
  discounted_le H _ (le_maxProb H)

private theorem tape_ext : {m : Nat} → (x y : Fin (powCoins 2 m)) →
    (∀ i : Fin m, tupleGet x i = tupleGet y i) → x = y
  | 0, x, y, _ => by
    have hx : x.val < 1 := x.isLt
    have hy : y.val < 1 := y.isLt
    exact Fin.ext (by omega)
  | m + 1, x, y, h => by
    have head : (finProdSplit x).1 = (finProdSplit y).1 := h 0
    have tail : (finProdSplit x).2 = (finProdSplit y).2 :=
      tape_ext _ _ (fun i => h i.succ)
    exact (finProdJoin_split x).symm.trans (by rw [head, tail, finProdJoin_split])

private theorem singletonSum {m : Nat} (i : Fin m) :
    qsum m (fun j => if i = j then 1 else 0) = 1 := by
  rw [← listSumNat_finRange]
  exact listSumNat_map_single _ (nodup_finRange m) i (mem_finRange i) 1

private theorem positiveSum {m : Nat} (f : Fin m → Nat) (i : Fin m) (h : 1 ≤ f i) :
    1 ≤ qsum m f := by
  refine Nat.le_trans (Nat.le_of_eq (singletonSum i).symm) (qsum_le_qsum ?_)
  intro j
  split
  · next e => exact e ▸ h
  · exact Nat.zero_le _

private theorem swapSums {a b : Nat} (f : Fin a → Fin b → Nat) :
    qsum a (fun i => qsum b (f i)) = qsum b (fun j => qsum a fun i => f i j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [qsum]
    rw [qsum_add, ih (fun i j => f i j.castSucc)]

/-- One verifier experiment after fixing the submitted transcript and oracle
record. The indices enumerate D. The other draws can include all session
randomness except the independent terminal bits. An escape can be the
union over eligible rounds of escaping and passing the remaining sites. -/
structure Completion (n : Nat) (Ω : Type) where
  m : Nat
  session : Fin m → Session n
  distinct : Function.Injective session
  other : SampleDist Ω
  terminal : Fin m → Ω → Fin 2 → Bool
  thin : ∀ i z a b, terminal i z a = true → terminal i z b = true → a = b
  escape : Fin m → Ω → Fin 2 → Bool
  acceptedEscape : Ω → Fin (powCoins 2 m) → Bool
  requiresChecks : ∀ z t, acceptedEscape z t = true →
    (∀ i, terminal i z (tupleGet t i) = true) ∧
    ∃ i, escape i z (tupleGet t i) = true

namespace Completion

variable {n : Nat} {Ω : Type} (c : Completion n Ω)

/-- Exactly the sessions in D, without repetitions by `distinct`. -/
def Enumerates (D : Session n → Prop) : Prop :=
  ∀ s, (∃ i, c.session i = s) ↔ D s

/-- A fixed enumeration can be used in the terminal-tape experiment even
when the completed chunks change the adjacent certificate requests. -/
theorem enumerates_needsMove_iff {R : Nat} {B : Type} (r : Seals.Record n R B)
    (draw : Fin n → Fin R) (data : Fin (n - 1) → B)
    (stable : ∀ j a b, r.known (Seals.left j) = some a →
      r.known (Seals.right j) = some b → data j = r.boundary j)
    (hg : Seals.guessed r draw = false) :
    c.Enumerates (Seals.needsMove r draw data) ↔ c.Enumerates (Seals.pending r) := by
  rw [Seals.fixed r draw data stable hg]

/-- Count only an escape passing the session's own terminal check. -/
def localCount (i : Fin c.m) (z : Ω) : Nat :=
  countBadFin 2 (fun b => c.escape i z b && c.terminal i z b)

/-- Local probability on the other draws and just this session's bit. -/
def localProb (i : Fin c.m) : QProb :=
  ⟨qsum c.other.card (fun j => c.localCount i (c.other.sample j)),
    c.other.card * 2, Nat.mul_pos c.other.cardPos (by decide)⟩

/-- The local budget H can itself be a sum over rounds. Each event in
`round j` should include the checks from j through the terminal site. -/
theorem localProb_le_rounds (i : Fin c.m) {k : Nat} (round : Fin k → Ω → Fin 2 → Bool)
    (cover : ∀ z b, c.escape i z b = true → c.terminal i z b = true →
      ∃ j, round j z b = true)
    (E : Fin k → QProb)
    (hE : ∀ j, QProb.le
      ⟨qsum c.other.card (fun w => countBadFin 2 (round j (c.other.sample w))),
        c.other.card * 2, Nat.mul_pos c.other.cardPos (by decide)⟩ (E j)) :
    (c.localProb i).le (sumProb k E) := by
  let hit (j : Fin k) (w : Fin c.other.card) := countBadFin 2 (round j (c.other.sample w))
  refine QProb.le_trans ?_ (common_le_sumProb
    (Nat.mul_pos c.other.cardPos (show 0 < 2 by decide))
    (fun j => qsum c.other.card (hit j)) E hE)
  simp only [localProb, QProb.le]
  apply Nat.mul_le_mul_right
  rw [swapSums hit]
  apply qsum_le_qsum
  intro w
  unfold localCount hit countBadFin countBad
  simp only [id_eq]
  rw [swapSums (fun j b => if round j (c.other.sample w) b then 1 else 0)]
  apply qsum_le_qsum
  intro b
  split
  · next yes =>
      obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨j, hj⟩ := cover _ _ he ht
      exact positiveSum _ j (by simp [hj])
  · exact Nat.zero_le _

/-- The verifier draws a uniform tuple of bits independently of the other draws. -/
def experiment : SampleDist Bool where
  card := c.other.card * powCoins 2 c.m
  cardPos := Nat.mul_pos c.other.cardPos (powCoins_pos (by decide) _)
  sample w := c.acceptedEscape (c.other.sample (finProdSplit w).1) (finProdSplit w).2

def probability : QProb :=
  ⟨countBadFin c.experiment.card c.experiment.sample, c.experiment.card, c.experiment.cardPos⟩

/-- At fixed other draws at most one terminal tape passes all checks.
If there is such an accepting escape, at least one local count is positive. -/
theorem terminal_count_le (z : Ω) :
    countBadFin (powCoins 2 c.m) (c.acceptedEscape z) ≤
      qsum c.m (fun i => c.localCount i z) := by
  by_cases h : ∃ t, c.acceptedEscape z t = true
  · obtain ⟨t, ht⟩ := h
    obtain ⟨hall, i, hi⟩ := c.requiresChecks z t ht
    refine Nat.le_trans ?_ (positiveSum _ i ?_)
    · refine Nat.le_trans (qsum_le_qsum ?_) (Nat.le_of_eq (singletonSum t))
      intro u
      by_cases hu : c.acceptedEscape z u = true
      · have he : t = u := tape_ext _ _ fun j =>
          c.thin j z _ _ (hall j) ((c.requiresChecks z u hu).1 j)
        simp [hu, he]
      · simp [hu]
    · unfold localCount countBadFin countBad
      exact positiveSum _ (tupleGet t i) (by simp [hi, hall i])
  · have none : ∀ t, c.acceptedEscape z t ≠ true := fun t ht => h ⟨t, ht⟩
    simp [countBadFin, countBad, none]

theorem probability_le_discounted (H : Fin c.m → QProb)
    (h : ∀ i, (c.localProb i).le (H i)) :
    c.probability.le (discounted c.m H) := by
  have hcount : c.probability.num ≤ qsum c.m (fun i => (c.localProb i).num) := by
    simp only [probability, experiment, countBadFin, countBad, id_eq, localProb]
    rw [qsum_mul_prod, ← swapSums (fun j i => c.localCount i (c.other.sample j))]
    simp only [finProdSplit_join]
    exact qsum_le_qsum fun j => c.terminal_count_le (c.other.sample j)
  by_cases hzero : c.m = 0
  · have hnil : ∀ f : Fin c.m → Nat, qsum c.m f = 0 := by rw [hzero]; intro; rfl
    rw [hnil] at hcount
    unfold QProb.le
    rw [Nat.eq_zero_of_le_zero hcount, Nat.zero_mul]
    exact Nat.zero_le _
  have hsum := common_le_sumProb (Nat.mul_pos c.other.cardPos (show 0 < 2 by decide))
    (fun i => (c.localProb i).num) H h
  have scale : powCoins 2 c.m = 2 * 2 ^ (c.m - 1) := by
    rw [powCoins_eq_pow]
    generalize c.m = m at hzero ⊢
    cases m with
    | zero => contradiction
    | succ m => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]
  change c.probability.num * ((sumProb c.m H).den * 2 ^ (c.m - 1)) ≤
    (sumProb c.m H).num * (c.other.card * powCoins 2 c.m)
  rw [scale, ← Nat.mul_assoc, ← Nat.mul_assoc c.other.card, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hcount) hsum)

/-- The exact joint verifier event costs at most the largest local budget. -/
theorem probability_le_max (H : Fin c.m → QProb)
    (h : ∀ i, (c.localProb i).le (H i)) :
    c.probability.le (maxProb c.m H) :=
  QProb.le_trans (c.probability_le_discounted H h) (discounted_le_max H)

/-- Two sessions attain the bound. A separate fair draw chooses which
session escapes. Its own check costs one bit and the other check costs one
more. Each local probability is 1/4, and the joint event has mass 2/8. -/
theorem tight_two_sessions :
    ∃ v : Completion 2 (Fin 2), v.m = 2 ∧
      (∀ i, v.localProb i = ⟨1, 4, by decide⟩) ∧
      v.probability = ⟨2, 8, by decide⟩ := by
  let v : Completion 2 (Fin 2) := {
    m := 2
    session := Session.chunk
    distinct := fun _ _ he => Session.chunk.inj he
    other := ⟨2, by decide, id⟩
    terminal := fun _ _ b => decide (b = 0)
    thin := by
      intro _ _ a b ha hb
      exact (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm
    escape := fun i z _ => decide (i = z)
    acceptedEscape := fun _ t => (finRange 2).all fun i => decide (tupleGet t i = 0)
    requiresChecks := by
      intro z t ht
      exact ⟨fun i => List.all_eq_true.mp ht i (mem_finRange i), z, by simp⟩
  }
  refine ⟨v, rfl, ?_, ?_⟩
  · change ∀ i : Fin 2, v.localProb i = _
    decide +revert
  · decide +revert

end Completion

variable {n R : Nat} {Q α Ω : Type}

/-- Probability of an adversary escape or, on a clean record, an accepted
verifier escape. Average the conditional probabilities so that the set D
and even the verifier's coin-space size may vary with the submission. -/
def jointCharge (a : SampleDist α) (hit : α → Bool) (finish : α → Completion n Ω) : QProb :=
  let s := sumProb a.card fun i =>
    if hit (a.sample i) then QProbAux.one else (finish (a.sample i)).probability
  ⟨s.num, s.den * a.card, Nat.mul_pos s.denPos a.cardPos⟩

private theorem jointCharge_le (a : SampleDist α) (hit : α → Bool)
    (finish : α → Completion n Ω) (M : QProb)
    (h : ∀ i, hit (a.sample i) = false → (finish (a.sample i)).probability.le M) :
    (jointCharge a hit finish).le
      (QProb.add ⟨countBad a.card a.sample hit, a.card, a.cardPos⟩ M) := by
  let p (i : Fin a.card) :=
    if hit (a.sample i) then QProbAux.one else (finish (a.sample i)).probability
  have hsum := sumProb_le_common M.denPos p
    (fun i => (if hit (a.sample i) then 1 else 0) * M.den + M.num) (by
      intro i
      cases he : hit (a.sample i)
      · simpa [p, he] using h i he
      · simp [p, he, QProb.le, QProbAux.one])
  rw [qsum_add, qsum_mul_right, qsum_const] at hsum
  change (sumProb a.card p).num * (a.card * M.den) ≤
    (countBad a.card a.sample hit * M.den + M.num * a.card) *
      ((sumProb a.card p).den * a.card)
  unfold QProb.le at hsum
  simpa only [countBad, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_right a.card hsum

/-- The two round-escape terms of Theorem 10.6 together. The adversary may
choose the continuation adaptively. Its record and output fix D before any
verifier draw. Each session has its own budget H bounded by M, giving
`q * (d/R) + M` for every number of chunks and certificates. -/
theorem flatCharge_le [DecidableEq Q] (hR : 0 < R) (route : Q → List (Move n))
    (bad : Move n → Q → Fin R → Bool) (d q : Nat) (hsep : Separated route)
    (hDeg : ∀ x m, m ∈ route x → countBadFin R (bad m x) ≤ d)
    {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q)
    (finish : RoTable Q R × α → Completion n Ω) (H : Session n → QProb) (M : QProb)
    (hmax : ∀ s, (H s).le M)
    (hlocal : ∀ w,
      let out := lazyRoRun hR q c [] w
      roRbrHit (queryEscape route bad) out.1 = false →
      ∀ i, ((finish out).localProb i).le (H ((finish out).session i))) :
    (jointCharge (lazyRoDist hR q c)
      (fun out => roRbrHit (queryEscape route bad) out.1) finish).le
        ((QProbAux.scaleNat q ⟨d, R, hR⟩).add M) := by
  refine QProb.le_trans (jointCharge_le _ _ _ M ?_)
    (QProb.add_le_add (queryCharge_le hR route bad d q hsep hDeg c hw hq) (QProbAux.le_refl M))
  intro w hw'
  let v := finish (lazyRoRun hR q c [] w)
  exact QProb.le_trans (v.probability_le_discounted (fun i => H (v.session i)) (hlocal w hw'))
    (discounted_le _ M (fun i => hmax (v.session i)))

end Dsig.Prelude.FlatContinuations

#assert_std_axioms
  Dsig.Prelude.FlatContinuations.queryCharge_le
  Dsig.Prelude.FlatContinuations.discounted_le_max
  Dsig.Prelude.FlatContinuations.Completion.enumerates_needsMove_iff
  Dsig.Prelude.FlatContinuations.Completion.localProb_le_rounds
  Dsig.Prelude.FlatContinuations.Completion.probability_le_discounted
  Dsig.Prelude.FlatContinuations.Completion.probability_le_max
  Dsig.Prelude.FlatContinuations.Completion.tight_two_sessions
  Dsig.Prelude.FlatContinuations.flatCharge_le
  Dsig.Prelude.FlatContinuations.Unsealed.one_certificate_linear_loss
