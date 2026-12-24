-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirFold

/-!
# `Dsig.Crypto.WhirRbr` — a round-by-round state function of the WHIR protocol

A state function on the runs of `Dsig.Crypto.WhirProtocol`: `holds` says whether a prefix of a run
is still live. A run that starts not live (no codeword within the agreement of the committed word
meets every claim) becomes live in a phase for at most `bad` of that phase's challenges, whatever
the message, and a run the verifier accepts is live at its end.

**What the bounds rest on** (`Prox`): for every round, a bound on the codewords within the
agreement of any word of its domain (`ListBound`), and on the challenges without mutual agreement
of any two words of each folded domain (`LineMcaBound`); in zero-knowledge mode the same for the
mask line on round 0's folded domain, with the list bound for pairs (`PairListBound`). Every other
count is proved here.

**The codes.** Round `i` is held to the code of `Dk i · 2^k` coefficients, `Dk i` the coefficients
after its `k` folds: the next round's code, or the final polynomial's length. These are the
dimensions the verifier enforces. They are larger than `schedule.rs`'s `ceil (dim / 2^k)` when that
division is not exact (zero-knowledge schedules).

**The state.** `LD` is a form, the verifier's state and whether an excluded challenge was drawn.
By form, a run is live when an excluded challenge was drawn, or every check so far held and:

* `init`: a codeword within the agreement of the committed word meets every claim;
* `fold i`: a codeword within the agreement of round `i`'s word has, folded by the round's
  challenges so far, the running claim as its weighted sum (or some fold lacked mutual agreement);
* `levelK` (after the mask challenge): a codeword within the agreement of the masked folded word
  has the running claim as its weighted sum;
* `sampled i` (after the next word and its out-of-domain points): the same for round `i`'s folded
  word (or two codewords near the next word have the same values at the points);
* `queried i`: a codeword within the agreement of the next word has the out-of-domain values sent,
  the folded word's values at the queried points, and the running claim as its weighted sum;
* `done`: the verifier accepts.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop CommRingOps LawfulCommRing UniPoly
open Dsig.ConcreteSecurity (words)
open Dsig.ConcreteSecurity.Whir (groundChallenges)
open Dsig.Crypto.LiftWhir (tuples)

set_option autoImplicit false

variable {F : Type} [LawfulField F] [DecidableEq F]

/-! ## What is assumed of the codes -/

open Classical in
/-- At most `e` of the coefficients in `S` lack mutual agreement, for any two words. -/
def LineMcaBound (S : List F) (w : F) (n D A e : Nat) : Prop :=
  ∀ g0 g1 : Nat → F, S.countP (fun z => decide (¬ LineMut w n D A g0 g1 z)) ≤ e

/-- The parameters of the analysis, per round: the agreement `A` and the coefficients `Dk` on the
folded domain, the list bound `ell` of the round's code, the bound `e` on excluded fold challenges;
for the mask line, the pair list bound and the excluded challenges. -/
structure Ana where
  A : Nat → Nat
  Dk : Nat → Nat
  ell : Nat → Nat
  e : Nat → Nat
  ellP : Nat
  eMask : Nat

/-- Variables bound before round `i`. -/
def Params.bound (P : Params F) (i : Nat) : Nat := ((P.rounds.take i).map (·.k)).sum

/-- The generator of round `i`'s folded domain. -/
def Params.wk (P : Params F) (i : Nat) : F := ringPow (P.rd i).w (2 ^ (P.rd i).k)

/-- `U` is a codeword of round `i`'s code within the agreement of the word `f`. -/
def InList0 (P : Params F) (an : Ana) (i : Nat) (f : Nat → F) (U : List F) : Prop :=
  U.length = an.Dk i * 2 ^ (P.rd i).k ∧ an.A i * 2 ^ (P.rd i).k ≤ agree (P.rd i).w (2 ^ (P.rd i).d) f U

/-- `V` is a codeword of round `i`'s folded code within the agreement of the word `v` on the
folded domain. -/
def InListK (P : Params F) (an : Ana) (i : Nat) (v : Nat → F) (V : List F) : Prop :=
  V.length = an.Dk i ∧ an.A i ≤ agree (P.wk i) (P.fibers i) v V

/-- Two codewords within the agreement of `g` in round `i` have the same values at `ω`. -/
def OodCollision (P : Params F) (an : Ana) (i : Nat) (g : Nat → F) (ω : List F) : Prop :=
  ∃ U V, InList0 P an i g U ∧ InList0 P an i g V ∧ U ≠ V ∧ ∀ y ∈ ω, evalCoeffs U y = evalCoeffs V y

/-- **The hypotheses.** `S` lists the field's elements; the rounds' generators and shapes; the code
dimensions the verifier enforces; and, for the codes of every round, a list bound and a bound on
the challenges without mutual agreement. -/
structure Prox (S : List F) (P : Params F) (an : Ana) : Prop where
  nodup : S.Nodup
  two : (add one one : F) ≠ zero
  rounds : 0 < P.rounds.length
  claimVars : P.n ≤ P.m
  gen : ∀ i, i < P.rounds.length → IsGen (P.rd i).w (P.rd i).d
  kd : ∀ i, i < P.rounds.length → (P.rd i).k < (P.rd i).d
  vars : P.bound P.rounds.length ≤ P.m
  dkPos : ∀ i, i < P.rounds.length → 1 ≤ an.Dk i
  dkA : ∀ i, i < P.rounds.length → an.Dk i ≤ an.A i
  link : ∀ i, i + 1 < P.rounds.length → an.Dk i = an.Dk (i + 1) * 2 ^ (P.rd (i + 1)).k
  final : an.Dk (P.rounds.length - 1) = P.finalDim
  fits : ∀ i, i < P.rounds.length → an.Dk i ≤ 2 ^ (P.m - P.bound (i + 1))
  list : ∀ i, i < P.rounds.length →
    ListBound (P.rd i).w (2 ^ (P.rd i).d) (an.Dk i * 2 ^ (P.rd i).k) (an.A i * 2 ^ (P.rd i).k) (an.ell i)
  mca : ∀ i, i < P.rounds.length → ∀ j, j < (P.rd i).k →
    LineMcaBound S (ringPow (P.rd i).w (2 ^ (j + 1))) (2 ^ ((P.rd i).d - (P.rd i).k + ((P.rd i).k - j - 1)))
      (an.Dk i * 2 ^ ((P.rd i).k - j - 1)) (an.A i * 2 ^ ((P.rd i).k - j - 1)) (an.e i)
  pair : P.zk = true → PairListBound (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) an.ellP
  mask : P.zk = true → LineMcaBound S (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) an.eMask

/-! ## The state function -/

inductive Form where
  | init
  | fold (i : Nat)
  | levelK
  | sampled (i : Nat)
  | queried (i : Nat)
  | done
  | dead
  deriving DecidableEq

/-- The state of the analysis after a prefix of a run. -/
structure LD (F : Type) where
  form : Form
  st : VState F
  /-- A challenge the bounds exclude was drawn. -/
  lost : Prop

/-- Variables still unbound. -/
def nvOf (P : Params F) (st : VState F) : Nat := P.m - st.rAll.length

/-- Mutual agreement at every fold made so far in round `i`. -/
def Good (P : Params F) (an : Ana) (i : Nat) (st : VState F) : Prop :=
  GoodFold ((P.rd i).d - (P.rd i).k) (an.Dk i) (an.A i) (P.rd i).k (P.rd i).w st.word st.rs

/-- The run is live. -/
def holds (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) : Prop :=
  match ld.form with
  | .init => ld.lost ∨ ∃ U, InList0 P an 0 ld.st.word U ∧ ∀ cl ∈ x.claims, mleC U (claimPoint P.m cl.1) = cl.2
  | .fold i => ld.lost ∨ ¬ Good P an i ld.st ∨
      (ld.st.ok = true ∧ ∃ U, InList0 P an i ld.st.word U ∧
        wsum (nvOf P ld.st) ld.st.terms ld.st.rAll (foldCs ld.st.rs U) = ld.st.sigma)
  | .levelK => ld.lost ∨
      (ld.st.ok = true ∧ ∃ V, InListK P an 0 (virt P x 0 ld.st) V ∧
        wsum (nvOf P ld.st) ld.st.terms ld.st.rAll V = ld.st.sigma)
  | .sampled i => ld.lost ∨ OodCollision P an (i + 1) ld.st.next ld.st.omegas ∨
      (ld.st.ok = true ∧ ∃ V, InListK P an i (virt P x i ld.st) V ∧
        wsum (nvOf P ld.st) ld.st.terms ld.st.rAll V = ld.st.sigma)
  | .queried i => ld.lost ∨
      (ld.st.ok = true ∧ ∃ U, InList0 P an (i + 1) ld.st.next U ∧
        ld.st.omegas.map (evalCoeffs U) = ld.st.oodAns ∧
        (∀ q ∈ ld.st.qs, evalCoeffs U (P.fiberPoint i q) = virt P x i ld.st q) ∧
        wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U = ld.st.sigma)
  | .done => ld.lost ∨ finalOk P ld.st = true
  | .dead => False

/-- One phase of the analysis: the verifier's step, the next form, and the excluded challenges. -/
def trans (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) (ph : Phase) (m : Msg F) (c : Coin F) : LD F :=
  let st' := vstep P x ld.st ph m c
  let last := P.rounds.length - 1
  let dead : LD F := ⟨.dead, st', ld.lost⟩
  match ld.form, ph with
  | .init, .ood0 => ⟨.init, st', ld.lost⟩
  | .init, .gamma0 => ⟨.fold 0, st', ld.lost⟩
  | .fold i, .fold j =>
    if i = j ∧ ld.st.rs.length < (P.rd i).k then ⟨.fold i, st', ld.lost⟩ else dead
  | .fold i, .mask =>
    if i = 0 ∧ P.zk = true ∧ ld.st.rs.length = (P.rd 0).k then
      ⟨.levelK, st', ld.lost ∨ ¬ Good P an 0 ld.st ∨
        ¬ LineMut (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0)
          (foldWs (P.rd 0).w (P.rd 0).d ld.st.rs ld.st.word) x.mask (c.fs.headD zero)⟩
    else dead
  | .fold i, .ood j =>
    if i = j ∧ ¬ (P.zk = true ∧ i = 0) ∧ ld.st.rs.length = (P.rd i).k ∧ i < last then
      ⟨.sampled i, st', ld.lost ∨ ¬ Good P an i ld.st⟩
    else dead
  | .levelK, .ood j => if j = 0 ∧ 0 < last then ⟨.sampled 0, st', ld.lost⟩ else dead
  | .sampled i, .query j =>
    if i = j then ⟨.queried i, st', ld.lost ∨ OodCollision P an (i + 1) ld.st.next ld.st.omegas⟩ else dead
  | .queried i, .gamma j => if i = j then ⟨.fold (i + 1), st', ld.lost⟩ else dead
  | .fold i, .final j =>
    if i = j ∧ ¬ (P.zk = true ∧ i = 0) ∧ ld.st.rs.length = (P.rd i).k ∧ i = last then
      ⟨.done, st', ld.lost ∨ ¬ Good P an i ld.st⟩
    else dead
  | .levelK, .final j => if j = 0 ∧ last = 0 then ⟨.done, st', ld.lost⟩ else dead
  | _, _ => dead

def LD.init (P : Params F) (x : Stmt F) : LD F := ⟨.init, VState.init P x, False⟩

/-- What a reachable state has, by form: the counts of bound variables, and well-formed terms. -/
def Inv (P : Params F) (x : Stmt F) (ld : LD F) : Prop :=
  (ld.form ≠ .dead → ld.form ≠ .done → ld.st.ok = true →
    claimsOk P x = true ∧ TermsOk P.m ld.st.rAll.length ld.st.terms) ∧
  match ld.form with
  | .init => ld.st.rs = [] ∧ ld.st.rAll = [] ∧ ld.st.terms = []
  | .fold i => i < P.rounds.length ∧ ld.st.rs.length ≤ (P.rd i).k ∧ ld.st.rAll.length = P.bound i + ld.st.rs.length
  | .levelK => P.zk = true ∧ ld.st.rs.length = (P.rd 0).k ∧ ld.st.rAll.length = P.bound 1
  | .sampled i => i + 1 < P.rounds.length ∧ ld.st.rs.length = (P.rd i).k ∧ ld.st.rAll.length = P.bound (i + 1)
  | .queried i => i + 1 < P.rounds.length ∧ ld.st.rs.length = (P.rd i).k ∧ ld.st.rAll.length = P.bound (i + 1)
      ∧ ld.st.qs.length ≤ (P.rd i).t
      ∧ (ld.st.ok = true → ld.st.omegas.length = (P.rd i).s ∧ ld.st.oodAns.length = (P.rd i).s)
  | .done => True
  | .dead => True

/-- The challenges that may make a run live in a phase. -/
def bad (P : Params F) (an : Ana) : Phase → Nat
  | .ood0 => 0
  | .gamma0 => an.ell 0 * (P.maxClaims + P.ood0)
  | .fold i => an.e i + 2 * an.ell i
  | .mask => an.eMask + an.ellP
  | .ood i => an.ell (i + 1) * (an.ell (i + 1) - 1) / 2 * (an.Dk i - 1) ^ (P.rd i).s
  | .query i => (an.A i - 1) ^ (P.rd i).t
  | .gamma i => an.ell (i + 1) * ((P.rd i).s + (P.rd i).t)
  | .final i => (an.A i - 1) ^ (P.rd i).t

/-! ## The invariant -/

theorem inv_init (P : Params F) (x : Stmt F) : Inv P x (LD.init P x) :=
  ⟨fun _ _ h => ⟨h, termsOk_nil _ _⟩, rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem bound_zero (P : Params F) : P.bound 0 = 0 := by simp [Params.bound]

omit [DecidableEq F] in
theorem bound_succ (P : Params F) (i : Nat) (h : i < P.rounds.length) :
    P.bound (i + 1) = P.bound i + (P.rd i).k := by
  unfold Params.bound Params.rd
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Option.getD_some, Nat.add_zero]

omit [DecidableEq F] in
theorem bound_le (P : Params F) (i : Nat) : P.bound i ≤ P.bound P.rounds.length := by
  have h : P.bound P.rounds.length = P.bound i + ((P.rounds.drop i).map (·.k)).sum := by
    unfold Params.bound
    rw [List.take_length, ← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- A check that held after a phase held before it. -/
theorem vstep_ok (P : Params F) (x : Stmt F) (st : VState F) (ph : Phase) (m : Msg F) (c : Coin F)
    (h : (vstep P x st ph m c).ok = true) : st.ok = true := by
  cases ph <;> simp only [vstep, Bool.and_eq_true] at h <;>
    first | exact h | exact h.1 | exact h.1.1 | exact h.1.1.1

theorem length_insertU_le (a : Nat) : ∀ l : List Nat, (insertU a l).length ≤ l.length + 1
  | [] => by simp [insertU]
  | y :: ys => by
    unfold insertU
    split
    · simp
    · split
      · simp
      · have := length_insertU_le a ys
        simp only [List.length_cons]
        omega

theorem length_sortDedup_le : ∀ l : List Nat, (sortDedup l).length ≤ l.length
  | [] => by simp [sortDedup]
  | a :: l => by
    have h1 := length_insertU_le a (sortDedup l)
    have h2 := length_sortDedup_le l
    show (insertU a (sortDedup l)).length ≤ (a :: l).length
    simp only [List.length_cons]
    omega

theorem length_of_mem_words (D : Nat) : ∀ (q : Nat) (w : List Nat), w ∈ words D q → w.length = q
  | 0, w, h => by
    simp only [words, List.mem_singleton] at h
    rw [h]; rfl
  | q + 1, w, h => by
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨_, _, w', hw', rfl⟩ := h
    simp only [List.length_cons, length_of_mem_words D q w' hw']

omit [DecidableEq F] in
/-- The fiber indices of a query challenge, sorted, are at most the round's queries. -/
theorem query_coin_len (S : List F) (P : Params F) (i : Nat) (c : Coin F)
    (hc : c ∈ chal S P (.query i) ∨ c = default) : (sortDedup c.qs).length ≤ (P.rd i).t := by
  rcases hc with hc | rfl
  · simp only [chal, List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    simp only [groundChallenges, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨_, _, w, hw, rfl⟩ := hp
    have := length_sortDedup_le w
    rw [length_of_mem_words _ _ w hw] at this
    exact this
  · exact Nat.zero_le _

/-- A phase keeps the invariant, for a challenge of the phase (or none). -/
theorem inv_trans (S : List F) (P : Params F) (an : Ana) (hX : Prox S P an) (x : Stmt F) (ld : LD F)
    (ph : Phase) (m : Msg F) (c : Coin F) (hcoin : c ∈ chal S P ph ∨ c = default) (h : Inv P x ld) :
    Inv P x (trans P an x ld ph m c) := by
  obtain ⟨hc0, hf0⟩ := h
  have hdead : ∀ (st' : VState F) (l : Prop), Inv P x ⟨.dead, st', l⟩ :=
    fun _ _ => ⟨fun h => absurd rfl h, trivial⟩
  have hdone : ∀ (st' : VState F) (l : Prop), Inv P x ⟨.done, st', l⟩ :=
    fun _ _ => ⟨fun _ h => absurd rfl h, trivial⟩
  cases hform : ld.form with
  | dead => cases ph <;> simp only [trans, hform] <;> exact hdead _ _
  | done => cases ph <;> simp only [trans, hform] <;> exact hdead _ _
  | init =>
    rw [hform] at hf0
    have hc := hc0 (by rw [hform]; exact Form.noConfusion) (by rw [hform]; exact Form.noConfusion)
    obtain ⟨hrs, hrAll, hterms⟩ := hf0
    cases ph with
    | ood0 =>
      simp only [trans, hform]
      exact ⟨fun _ _ hok => hc hok, hrs, hrAll, hterms⟩
    | gamma0 =>
      simp only [trans, hform]
      refine ⟨fun _ _ hok => ?_, hX.rounds, ?_, ?_⟩
      · obtain ⟨hcl, _⟩ := hc (vstep_ok P x ld.st .gamma0 m c hok)
        refine ⟨hcl, ?_⟩
        show TermsOk P.m ld.st.rAll.length (mkTerms one _ 0 _)
        rw [hrAll]
        apply termsOk_mkTerms P.m 0 _ _ _ (Nat.zero_le _)
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨cl, hcl', rfl⟩ := List.mem_map.mp hp
          simp only [claimsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcl
          have hn := hcl.2 cl hcl'
          have hnm := hX.claimVars
          simp only [claimPoint, List.length_append, List.length_replicate]
          omega
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
          exact length_powPoint _ _
      · show ld.st.rs.length ≤ _
        rw [hrs]; exact Nat.zero_le _
      · show ld.st.rAll.length = P.bound 0 + ld.st.rs.length
        rw [hrs, hrAll, bound_zero]; rfl
    | _ => simp only [trans, hform]; exact hdead _ _
  | fold i =>
    rw [hform] at hf0
    have hc := hc0 (by rw [hform]; exact Form.noConfusion) (by rw [hform]; exact Form.noConfusion)
    obtain ⟨hi, hrsk, hrAll⟩ := hf0
    have hb := bound_succ P i hi
    cases ph with
    | fold j =>
      simp only [trans, hform]
      split
      · rename_i hcond
        refine ⟨fun _ _ hok => ?_, hi, ?_, ?_⟩
        · obtain ⟨hcl, hT⟩ := hc (vstep_ok P x ld.st _ m c hok)
          refine ⟨hcl, ?_⟩
          show TermsOk P.m (ld.st.rAll ++ [_]).length ld.st.terms
          exact termsOk_mono hT (by simp)
        · show (ld.st.rs ++ [_]).length ≤ _
          simp only [List.length_append, List.length_singleton]
          omega
        · show (ld.st.rAll ++ [_]).length = P.bound i + (ld.st.rs ++ [_]).length
          simp only [List.length_append, List.length_singleton]
          omega
      · exact hdead _ _
    | mask =>
      simp only [trans, hform]
      split
      · rename_i hcond
        obtain ⟨rfl, hzk, hk⟩ := hcond
        refine ⟨fun _ _ hok => hc (vstep_ok P x ld.st _ m c hok), hzk, hk, ?_⟩
        show ld.st.rAll.length = P.bound 1
        simp only [Nat.zero_add] at hb
        omega
      · exact hdead _ _
    | ood j =>
      simp only [trans, hform]
      split
      · rename_i hcond
        obtain ⟨rfl, _, hk, hlast⟩ := hcond
        refine ⟨fun _ _ hok => hc (vstep_ok P x ld.st _ m c hok), by omega, hk, ?_⟩
        show ld.st.rAll.length = P.bound (i + 1)
        omega
      · exact hdead _ _
    | final j =>
      simp only [trans, hform]
      split
      · exact hdone _ _
      · exact hdead _ _
    | _ => simp only [trans, hform]; exact hdead _ _
  | levelK =>
    rw [hform] at hf0
    have hc := hc0 (by rw [hform]; exact Form.noConfusion) (by rw [hform]; exact Form.noConfusion)
    obtain ⟨hzk, hk, hrAll⟩ := hf0
    cases ph with
    | ood j =>
      simp only [trans, hform]
      split
      · rename_i hcond
        obtain ⟨rfl, hlast⟩ := hcond
        exact ⟨fun _ _ hok => hc (vstep_ok P x ld.st _ m c hok), by omega, hk, hrAll⟩
      · exact hdead _ _
    | final j =>
      simp only [trans, hform]
      split
      · exact hdone _ _
      · exact hdead _ _
    | _ => simp only [trans, hform]; exact hdead _ _
  | sampled i =>
    rw [hform] at hf0
    have hc := hc0 (by rw [hform]; exact Form.noConfusion) (by rw [hform]; exact Form.noConfusion)
    obtain ⟨hi1, hk, hrAll⟩ := hf0
    cases ph with
    | query j =>
      simp only [trans, hform]
      split
      · rename_i hij
        subst hij
        refine ⟨fun _ _ hok => hc (vstep_ok P x ld.st _ m c hok), hi1, hk, hrAll, ?_, fun hok => ?_⟩
        · show (sortDedup c.qs).length ≤ (P.rd i).t
          exact query_coin_len S P i c hcoin
        · simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨hok.1.2, hok.1.1.2⟩
      · exact hdead _ _
    | _ => simp only [trans, hform]; exact hdead _ _
  | queried i =>
    rw [hform] at hf0
    have hc := hc0 (by rw [hform]; exact Form.noConfusion) (by rw [hform]; exact Form.noConfusion)
    obtain ⟨hi1, hk, hrAll, hqs, hoo⟩ := hf0
    cases ph with
    | gamma j =>
      simp only [trans, hform]
      split
      · rename_i hij
        subst hij
        refine ⟨fun _ _ hok => ?_, hi1, Nat.zero_le _, ?_⟩
        · obtain ⟨hcl, hT⟩ := hc hok
          refine ⟨hcl, ?_⟩
          show TermsOk P.m ld.st.rAll.length (ld.st.terms ++ mkTerms _ _ ld.st.rAll.length _)
          apply termsOk_append hT
          apply termsOk_mkTerms
          · have h1 := bound_le P (i + 1)
            have h2 := hX.vars
            omega
          · intro p hp
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
            exact length_powPoint _ _
        · show ld.st.rAll.length = P.bound (i + 1) + ([] : List F).length
          simp [hrAll]
      · exact hdead _ _
    | _ => simp only [trans, hform]; exact hdead _ _

/-! ## Counting query challenges -/

theorem mem_insertU (a y : Nat) : ∀ l : List Nat, y ∈ insertU a l ↔ y = a ∨ y ∈ l
  | [] => by simp [insertU]
  | z :: zs => by
    unfold insertU
    split
    · simp
    · split
      · rename_i h
        subst h
        simp
      · simp only [List.mem_cons, mem_insertU a y zs]
        constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

theorem mem_sortDedup (y : Nat) : ∀ l : List Nat, y ∈ sortDedup l ↔ y ∈ l
  | [] => by simp [sortDedup]
  | a :: l => by
    show y ∈ insertU a (sortDedup l) ↔ _
    rw [mem_insertU, mem_sortDedup y l, List.mem_cons]

theorem all_sortDedup (p : Nat → Bool) (l : List Nat) : (sortDedup l).all p = l.all p := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor <;> intro h q hq
  · exact h q ((mem_sortDedup q l).mpr hq)
  · exact h q ((mem_sortDedup q l).mp hq)

/-- Of the proof-of-work words and `t` fiber indices, those with the word zero and every index in a
set of `a` fibers number at most `a^t`. -/
theorem query_count (g N t : Nat) (p : Nat → Bool) (a : Nat) (ha : (List.range N).countP p ≤ a) :
    (groundChallenges g (words N t)).countP (fun c => c.1 == 0 && (sortDedup c.2).all p) ≤ a ^ t := by
  rw [Dsig.ConcreteSecurity.Whir.groundChallenges_countP g (words N t) (fun w => (sortDedup w).all p)]
  have h : (fun w : List Nat => (sortDedup w).all p) = fun w => w.all p := funext (all_sortDedup p)
  rw [h, Dsig.ConcreteSecurity.countP_all_words]
  exact Nat.pow_le_pow_left ha t

omit [LawfulField F] [DecidableEq F] in
/-- The same over the challenges of a query phase. -/
theorem ground_count (g N t : Nat) (q : Coin F → Bool) (p : Nat → Bool) (a : Nat)
    (ha : (List.range N).countP p ≤ a)
    (hq : ∀ c : Coin F, q c = true → c.pw = 0 ∧ (sortDedup c.qs).all p = true) :
    ((groundChallenges g (words N t)).map fun pr => (⟨[], pr.1, pr.2⟩ : Coin F)).countP q ≤ a ^ t := by
  rw [List.countP_map]
  refine Nat.le_trans (LiftWhir.countP_mono _ _ (fun pr => pr.1 == 0 && (sortDedup pr.2).all p) ?_)
    (query_count g N t p a ha)
  intro pr _ h
  have h' := hq _ h
  simp only at h'
  simp [h'.1, h'.2]

/-! ## The bound of each phase -/

section Flip

open Classical

variable (S : List F) (P : Params F) (an : Ana) (x : Stmt F)

/-- A phase that does not follow the state's form leaves the run not live. -/
theorem not_holds_dead (ld : LD F) (ph : Phase) (m : Msg F) (c : Coin F)
    (h : (trans P an x ld ph m c).form = .dead) : ¬ holds P an x (trans P an x ld ph m c) := by
  intro hh
  unfold holds at hh
  rw [h] at hh
  exact hh

theorem count_dead (C : List (Coin F)) (ld : LD F) (ph : Phase) (m : Msg F) (b : Nat)
    (h : ∀ c, (trans P an x ld ph m c).form = .dead) :
    C.countP (fun c => decide (holds P an x (trans P an x ld ph m c))) ≤ b := by
  have hz : C.countP (fun c => decide (holds P an x (trans P an x ld ph m c))) = 0 :=
    List.countP_eq_zero.mpr fun c _ hc => not_holds_dead P an x ld ph m c (h c) (of_decide_eq_true hc)
  omega

/-- The out-of-domain points of the committed word change nothing. -/
theorem flip_ood0 (ld : LD F) (m : Msg F) (hf : ld.form = .init) (hd : ¬ holds P an x ld) :
    (chal S P .ood0).countP (fun c => decide (holds P an x (trans P an x ld .ood0 m c))) ≤ bad P an .ood0 := by
  apply Nat.le_of_eq
  apply List.countP_eq_zero.mpr
  intro c _ hc
  apply hd
  have h := of_decide_eq_true hc
  simp only [trans, hf] at h
  unfold holds
  rw [hf]
  exact h

/-- A fold: the challenges without mutual agreement, and two roots of the difference of the round
polynomial sent and the true one for each codeword of the list. -/
theorem flip_fold (hX : Prox S P an) (i : Nat) (ld : LD F) (m : Msg F) (hf : ld.form = .fold i)
    (hi : Inv P x ld) (hd : ¬ holds P an x ld) :
    (chal S P (.fold i)).countP (fun c => decide (holds P an x (trans P an x ld (.fold i) m c)))
      ≤ bad P an (.fold i) := by
  by_cases hj : ¬ ld.st.rs.length < (P.rd i).k
  · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hf, hj]
  · have hj := Classical.not_not.mp hj
    unfold holds at hd
    rw [hf] at hd
    have hcommon := hi.1 (by rw [hf]; exact Form.noConfusion) (by rw [hf]; exact Form.noConfusion)
    have hInv := hi.2
    rw [hf] at hInv
    obtain ⟨hil, _, hrAll⟩ := hInv
    have hgood : Good P an i ld.st := Classical.byContradiction fun h => hd (Or.inr (Or.inl h))
    have hno : ¬ (ld.st.ok = true ∧ ∃ U, InList0 P an i ld.st.word U ∧
        wsum (P.m - ld.st.rAll.length) ld.st.terms ld.st.rAll (foldCs ld.st.rs U) = ld.st.sigma) :=
      fun h => hd (Or.inr (Or.inr h))
    have hJm : ld.st.rAll.length < P.m := by
      have h1 := bound_succ P i hil
      have h2 := bound_le P (i + 1)
      have h3 := hX.vars
      omega
    obtain ⟨J, hJlen, hJ⟩ := hX.list i hil ld.st.word
    let c0 : F := m.vals.getD 0 zero
    let c2 : F := m.vals.getD 1 zero
    let q : List F := [c0, CommRingOps.sub (CommRingOps.sub (CommRingOps.sub ld.st.sigma c0) c0) c2, c2]
    let G0 : Nat → F := evenW (2 ^ ((P.rd i).d - (P.rd i).k + ((P.rd i).k - ld.st.rs.length - 1)))
      (foldWs (P.rd i).w ((P.rd i).d - (P.rd i).k + (P.rd i).k) ld.st.rs ld.st.word)
    let G1 : Nat → F := oddW (ringPow (P.rd i).w (2 ^ ld.st.rs.length))
      (2 ^ ((P.rd i).d - (P.rd i).k + ((P.rd i).k - ld.st.rs.length - 1)))
      (foldWs (P.rd i).w ((P.rd i).d - (P.rd i).k + (P.rd i).k) ld.st.rs ld.st.word)
    let LM : F → Prop := fun r =>
      LineMut (ringPow (P.rd i).w (2 ^ (ld.st.rs.length + 1)))
        (2 ^ ((P.rd i).d - (P.rd i).k + ((P.rd i).k - ld.st.rs.length - 1)))
        (an.Dk i * 2 ^ ((P.rd i).k - ld.st.rs.length - 1)) (an.A i * 2 ^ ((P.rd i).k - ld.st.rs.length - 1)) G0 G1 r
    have hsn : ∀ r : F, GoodFold ((P.rd i).d - (P.rd i).k) (an.Dk i) (an.A i) (P.rd i).k (P.rd i).w
        ld.st.word (ld.st.rs ++ [r]) ↔
        GoodFold ((P.rd i).d - (P.rd i).k) (an.Dk i) (an.A i) (P.rd i).k (P.rd i).w ld.st.word ld.st.rs ∧ LM r :=
      fun r => goodFold_snoc _ _ _ _ _ _ _ r hj
    have hmca : S.countP (fun z => decide (¬ LM z)) ≤ an.e i := hX.mca i hil ld.st.rs.length hj G0 G1
    let PU : List F → F → Prop := fun U r => ld.st.ok = true ∧ InList0 P an i ld.st.word U ∧
      wsum (P.m - (ld.st.rAll.length + 1)) ld.st.terms (ld.st.rAll ++ [r]) (foldC r (foldCs ld.st.rs U))
        = evalCoeffs q r
    -- a live state after the phase: the challenge lacks mutual agreement, or a codeword's round
    -- polynomial has the value of the one sent
    have himp : ∀ r : F, holds P an x (trans P an x ld (.fold i) m ⟨[r], 0, []⟩) → ¬ LM r ∨ ∃ U, PU U r := by
      intro r h
      simp only [trans, hf] at h
      split at h
      · unfold holds at h
        rcases h with h | h | h
        · exact absurd (Or.inl h) hd
        · exact Or.inl fun hL => h ((hsn r).mpr ⟨hgood, hL⟩)
        · obtain ⟨hok', U, hU, hs⟩ := h
          simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at hok'
          refine Or.inr ⟨U, hok'.1, hU, ?_⟩
          have hs' := hs
          simp only [vstep, nvOf, List.length_append, List.length_cons, List.length_nil,
            List.headD_cons] at hs'
          rw [foldCs_snoc, quadStep_eval] at hs'
          exact hs'
      · exact absurd h (fun hh => hh)
    have hU2 : ∀ U ∈ J, S.countP (fun r => decide (PU U r)) * 1 ≤ 2 := by
      intro U _
      rw [Nat.mul_one]
      by_cases hU : ld.st.ok = true ∧ InList0 P an i ld.st.word U
      · obtain ⟨hok, hUl⟩ := hU
        obtain ⟨_, hT⟩ := hcommon hok
        obtain ⟨h, hh3, hhX, hhsum⟩ := wsum_round P.m ld.st.terms ld.st.rAll (foldCs ld.st.rs U) hJm hT
        have hne : h ≠ q := by
          intro e
          refine hno ⟨hok, U, hUl, ?_⟩
          rw [← hhsum, e]
          exact quad_sum ld.st.sigma c0 c2
        have hcnt := LiftWhir.evalCoeffs_eq_count_le S hX.nodup 3 h q hh3 rfl hne
        refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_) hcnt
        intro r _ hr
        have h3 := (of_decide_eq_true hr).2.2
        exact decide_eq_true (by rw [← hhX r]; exact h3)
      · have hz : S.countP (fun r => decide (PU U r)) = 0 :=
          List.countP_eq_zero.mpr fun r _ hr => hU ⟨(of_decide_eq_true hr).1, (of_decide_eq_true hr).2.1⟩
        rw [hz]; exact Nat.zero_le _
    have hany := LiftWhir.countP_any_le S J (fun U r => decide (PU U r)) 2 1 hU2
    rw [Nat.mul_one] at hany
    show (S.map fun y => (⟨[y], 0, []⟩ : Coin F)).countP _ ≤ an.e i + 2 * an.ell i
    rw [List.countP_map]
    refine Nat.le_trans (LiftWhir.countP_mono S _
      (fun r => decide (¬ LM r) || J.any (fun U => decide (PU U r))) ?_) ?_
    · intro r _ hr
      rw [Bool.or_eq_true]
      rcases himp r (of_decide_eq_true hr) with h | ⟨U, hU⟩
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (List.any_eq_true.mpr ⟨U, hJ U hU.2.1.1 hU.2.1.2, decide_eq_true hU⟩)
    · refine Nat.le_trans (LiftWhir.countP_or_le S _ _) ?_
      have h2 := Nat.mul_le_mul_right 2 hJlen
      omega

omit [DecidableEq F] in
theorem eq_of_zipWith_sub_zero : ∀ (a b : List F), a.length = b.length →
    (∀ c ∈ List.zipWith (CommRingOps.sub : F → F → F) a b, c = zero) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hz => by
    have hxy : x = y := eq_of_sub_eq_zero (hz (CommRingOps.sub x y) (by simp))
    rw [hxy, eq_of_zipWith_sub_zero a b (by simpa using h) (fun c hc => hz c (by simp [hc]))]

/-- With no fold made, every fold made has mutual agreement. -/
theorem good_nil (i : Nat) (st : VState F) (h : st.rs = []) : Good P an i st := by
  unfold Good
  rw [h]
  unfold GoodFold
  trivial

/-- The new constraints' combination: at most `s + t` roots for each codeword of the next list. -/
theorem flip_gamma (hX : Prox S P an) (i : Nat) (ld : LD F) (m : Msg F) (hf : ld.form = .queried i)
    (hi : Inv P x ld) (hd : ¬ holds P an x ld) :
    (chal S P (.gamma i)).countP (fun c => decide (holds P an x (trans P an x ld (.gamma i) m c)))
      ≤ bad P an (.gamma i) := by
  unfold holds at hd
  rw [hf] at hd
  have hInv := hi.2
  rw [hf] at hInv
  obtain ⟨hi1, _, hrAll, hqs, hoo⟩ := hInv
  have hil : i < P.rounds.length := by omega
  obtain ⟨J, hJlen, hJ⟩ := hX.list (i + 1) hi1 ld.st.next
  -- the points and values of the new constraints, and a codeword's coefficients in the challenge
  let ys : List F := ld.st.omegas ++ ld.st.qs.map (P.fiberPoint i)
  let vals : List F := ld.st.oodAns ++ ld.st.qs.map (virt P x i ld.st)
  let vec : List F → List F := fun U =>
    sub (wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U) ld.st.sigma
      :: List.zipWith CommRingOps.sub (ys.map (evalCoeffs U)) vals
  have hfit : ∀ U, InList0 P an (i + 1) ld.st.next U → U.length ≤ 2 ^ (P.m - ld.st.rAll.length) := by
    intro U hU
    rw [hU.1, ← hX.link i hi1, hrAll]
    exact hX.fits i hil
  -- a live state after the phase gives a codeword of the list whose polynomial vanishes at the challenge
  have hlive : ∀ c, holds P an x (trans P an x ld (.gamma i) m c) →
      ld.st.ok = true ∧ ∃ U, InList0 P an (i + 1) ld.st.next U ∧ evalCoeffs (vec U) (c.fs.headD zero) = zero := by
    intro c h
    simp only [trans, hf, ↓reduceIte] at h
    unfold holds at h
    rcases h with h | h | h
    · exact absurd (Or.inl h) hd
    · exact absurd (good_nil P an (i + 1) _ rfl) h
    · obtain ⟨hok, U, hU, hs⟩ := h
      have hok' : ld.st.ok = true := hok
      refine ⟨hok', U, hU, ?_⟩
      have hUlen := hfit U hU
      have hpts : ∀ p ∈ ys.map (fun y => powPoint y (P.m - ld.st.rAll.length)), p.length = P.m - ld.st.rAll.length := by
        intro p hp
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
        exact length_powPoint _ _
      have he : (ys.map (fun y => powPoint y (P.m - ld.st.rAll.length))).map (mleC U) = ys.map (evalCoeffs U) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro y _
        exact mleC_powPoint U y _ hUlen
      have hs' : add (wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U)
          (combine (c.fs.headD zero) (c.fs.headD zero) (ys.map (evalCoeffs U)))
          = add ld.st.sigma (combine (c.fs.headD zero) (c.fs.headD zero) vals) := by
        show add (wsum (P.m - ld.st.rAll.length) ld.st.terms ld.st.rAll U) _ = _
        rw [← he, ← wsum_mkTerms (P.m - ld.st.rAll.length) _ _ ld.st.rAll.length _ ld.st.rAll U hpts, ← wsum_append]
        exact hs
      have hlen : (ys.map (evalCoeffs U)).length = vals.length := by
        have := (hoo hok').1
        have := (hoo hok').2
        simp only [ys, vals, List.length_map, List.length_append]
        omega
      show add (sub (wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U) ld.st.sigma)
        (mul (c.fs.headD zero) (evalCoeffs (List.zipWith CommRingOps.sub (ys.map (evalCoeffs U)) vals) (c.fs.headD zero))) = zero
      rw [← combine_eq, ← combine_sub _ _ _ _ hlen]
      have hring : ∀ a b p q : F, add (sub a b) (sub p q) = sub (add a p) (add b q) := by
        intro a b p q; field_alg
      rw [hring, hs', sub_self]
  by_cases hok : ¬ ld.st.ok = true
  · have hz : (chal S P (.gamma i)).countP
        (fun c => decide (holds P an x (trans P an x ld (.gamma i) m c))) = 0 :=
      List.countP_eq_zero.mpr fun c _ hc => hok (hlive c (of_decide_eq_true hc)).1
    rw [hz]; exact Nat.zero_le _
  · have hok := Classical.not_not.mp hok
    -- a codeword of the list has a nonzero coefficient
    have hne : ∀ U, InList0 P an (i + 1) ld.st.next U → ∃ a ∈ vec U, a ≠ zero := by
      intro U hU
      apply Classical.byContradiction
      intro hall
      have hz : ∀ a ∈ vec U, a = zero := fun a ha => Classical.byContradiction fun h => hall ⟨a, ha, h⟩
      have h0 : wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U = ld.st.sigma :=
        eq_of_sub_eq_zero (hz _ (by simp [vec]))
      have hlen : (ys.map (evalCoeffs U)).length = vals.length := by
        have := (hoo hok).1
        have := (hoo hok).2
        simp only [ys, vals, List.length_map, List.length_append]
        omega
      have heq := eq_of_zipWith_sub_zero _ _ hlen (fun a ha => hz a (by simp [vec, ha]))
      simp only [ys, vals, List.map_append] at heq
      have hparts := List.append_inj heq (by rw [List.length_map]; exact ((hoo hok).1).trans ((hoo hok).2).symm)
      refine hd (Or.inr ⟨hok, U, hU, hparts.1, ?_, h0⟩)
      intro q hq
      have h2 := hparts.2
      rw [List.map_map] at h2
      exact List.map_inj_left.mp h2 q hq
    have hroots : ∀ U ∈ J, S.countP (fun y => decide (InList0 P an (i + 1) ld.st.next U)
        && decide (evalCoeffs (vec U) y = zero)) * 1 ≤ (P.rd i).s + (P.rd i).t := by
      intro U _
      rw [Nat.mul_one]
      by_cases hU : InList0 P an (i + 1) ld.st.next U
      · have hvlen : (vec U).length ≤ (P.rd i).s + (P.rd i).t + 1 := by
          have := (hoo hok).1
          have := (hoo hok).2
          simp only [vec, ys, vals, List.length_cons, List.length_zipWith, List.length_map, List.length_append]
          omega
        have hsz := schwartzZippel_roots_le_deg ((P.rd i).s + (P.rd i).t) ⟨vec U⟩ S hX.nodup hvlen (hne U hU)
        rw [← List.countP_eq_length_filter] at hsz
        refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_) hsz
        intro y _ hy
        simp only [Bool.and_eq_true] at hy
        exact hy.2
      · have hz : S.countP (fun y => decide (InList0 P an (i + 1) ld.st.next U)
            && decide (evalCoeffs (vec U) y = zero)) = 0 :=
          List.countP_eq_zero.mpr fun y _ hy => by simp [hU] at hy
        rw [hz]; exact Nat.zero_le _
    have hany := LiftWhir.countP_any_le S J
      (fun U y => decide (InList0 P an (i + 1) ld.st.next U) && decide (evalCoeffs (vec U) y = zero))
      ((P.rd i).s + (P.rd i).t) 1 hroots
    rw [Nat.mul_one] at hany
    show (S.map fun y => (⟨[y], 0, []⟩ : Coin F)).countP _ ≤ an.ell (i + 1) * ((P.rd i).s + (P.rd i).t)
    rw [List.countP_map]
    refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_)
      (Nat.le_trans hany (Nat.mul_le_mul_right _ hJlen))
    intro y _ hy
    obtain ⟨_, U, hU, hzero⟩ := hlive ⟨[y], 0, []⟩ (of_decide_eq_true hy)
    apply List.any_eq_true.mpr
    exact ⟨U, hJ U hU.1 hU.2, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hU, hzero⟩⟩

/-- A codeword outside the agreement of round `i`'s folded word, as a count of fibers. -/
theorem agree_lt (i : Nat) (v : Nat → F) (V : List F) (hA : 1 ≤ an.A i)
    (h : ¬ an.A i ≤ agree (P.wk i) (P.fibers i) v V) :
    (List.range (P.fibers i)).countP (fun q => decide (v q = evalCoeffs V (P.fiberPoint i q))) ≤ an.A i - 1 := by
  have h' : agree (P.wk i) (P.fibers i) v V < an.A i := Nat.lt_of_not_le h
  unfold agree at h'
  show (List.range (P.fibers i)).countP (fun q => decide (v q = evalCoeffs V (ringPow (P.wk i) q))) ≤ _
  omega

/-- Under mutual agreement at every fold of round `i`, a codeword within the agreement of the
round's folded word is the fold of a codeword within the agreement of the round's word. -/
theorem lift_round (hX : Prox S P an) (i : Nat) (hi : i < P.rounds.length) (st : VState F)
    (hk : st.rs.length = (P.rd i).k) (hgood : Good P an i st) (V : List F) (hV : V.length = an.Dk i)
    (hA : an.A i ≤ agree (P.wk i) (P.fibers i) (foldWs (P.rd i).w (P.rd i).d st.rs st.word) V) :
    ∃ U, InList0 P an i st.word U ∧ foldCs st.rs U = V := by
  have hkd := hX.kd i hi
  have hd : (P.rd i).d - (P.rd i).k + (P.rd i).k = (P.rd i).d := by omega
  have hgen : IsGen (P.rd i).w ((P.rd i).d - (P.rd i).k + (P.rd i).k) := by rw [hd]; exact hX.gen i hi
  have hA' : an.A i ≤ agree (ringPow (P.rd i).w (2 ^ (P.rd i).k)) (2 ^ ((P.rd i).d - (P.rd i).k))
      (foldWs (P.rd i).w ((P.rd i).d - (P.rd i).k + (P.rd i).k) st.rs st.word) V := by
    rw [hd]; exact hA
  obtain ⟨U, hU, hag, hfold⟩ :=
    lift_fold ((P.rd i).d - (P.rd i).k) (an.Dk i) (an.A i) (hX.dkPos i hi) (hX.dkA i hi) hX.two
      (P.rd i).k (P.rd i).w st.word st.rs hgen hk hgood V hV hA'
  rw [hd] at hag
  exact ⟨U, ⟨hU, hag⟩, hfold⟩

/-- The points of the claims and of the committed word's out-of-domain values cover every variable. -/
theorem claimPts_length (hX : Prox S P an) (hcl : claimsOk P x = true) (omegas : List F) :
    ∀ p ∈ x.claims.map (fun cl => claimPoint P.m cl.1) ++ omegas.map (fun y => powPoint y P.m),
      p.length = P.m := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨cl, hcl', rfl⟩ := List.mem_map.mp hp
    simp only [claimsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcl
    have hn := hcl.2 cl hcl'
    have hnm := hX.claimVars
    simp only [claimPoint, List.length_append, List.length_replicate]
    omega
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    exact length_powPoint _ _

/-- The claims' combination: a codeword that misses a claim meets the combination for at most
`claims + ood0 - 1` challenges. -/
theorem flip_gamma0 (hX : Prox S P an) (ld : LD F) (m : Msg F) (hf : ld.form = .init) (hi : Inv P x ld)
    (hd : ¬ holds P an x ld) :
    (chal S P .gamma0).countP (fun c => decide (holds P an x (trans P an x ld .gamma0 m c))) ≤ bad P an .gamma0 := by
  unfold holds at hd
  rw [hf] at hd
  have hcommon := hi.1 (by rw [hf]; exact Form.noConfusion) (by rw [hf]; exact Form.noConfusion)
  have hInv := hi.2
  rw [hf] at hInv
  obtain ⟨hrs, hrAll, _⟩ := hInv
  obtain ⟨J, hJlen, hJ⟩ := hX.list 0 hX.rounds ld.st.word
  let pts : List (List F) :=
    x.claims.map (fun cl => claimPoint P.m cl.1) ++ ld.st.omegas.map (fun y => powPoint y P.m)
  let vals : List F := x.claims.map (·.2) ++ m.vals
  have hlive : ∀ c, holds P an x (trans P an x ld .gamma0 m c) →
      ld.st.ok = true ∧ m.vals.length = P.ood0 ∧ ld.st.omegas.length = P.ood0 ∧
      ∃ U, InList0 P an 0 ld.st.word U
        ∧ evalCoeffs (pts.map (mleC U)) (c.fs.headD zero) = evalCoeffs vals (c.fs.headD zero) := by
    intro c h
    simp only [trans, hf] at h
    unfold holds at h
    rcases h with h | h | h
    · exact absurd (Or.inl h) hd
    · exact absurd (good_nil P an 0 _ (show (vstep P x ld.st .gamma0 m c).rs = [] from hrs)) h
    · obtain ⟨hok', U, hU, hs⟩ := h
      simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at hok'
      obtain ⟨⟨hok, hv⟩, ho⟩ := hok'
      obtain ⟨hcl, _⟩ := hcommon hok
      refine ⟨hok, hv, ho, U, hU, ?_⟩
      have hpts := claimPts_length S P an x hX hcl ld.st.omegas
      have hs2 : wsum P.m (mkTerms one (c.fs.headD zero) 0 pts) [] U = combine one (c.fs.headD zero) vals := by
        have hs' := hs
        simp only [vstep, nvOf, hrs, hrAll, foldCs, List.length_nil, Nat.sub_zero] at hs'
        exact hs'
      rw [wsum_mkTerms P.m _ _ 0 pts [] U hpts, combine_eq, combine_eq, one_mul, one_mul] at hs2
      exact hs2
  by_cases hok : ¬ (ld.st.ok = true ∧ m.vals.length = P.ood0 ∧ ld.st.omegas.length = P.ood0)
  · have hz : (chal S P .gamma0).countP
        (fun c => decide (holds P an x (trans P an x ld .gamma0 m c))) = 0 :=
      List.countP_eq_zero.mpr fun c _ hc => by
        obtain ⟨h1, h2, h3, _⟩ := hlive c (of_decide_eq_true hc)
        exact hok ⟨h1, h2, h3⟩
    rw [hz]; exact Nat.zero_le _
  · obtain ⟨hok, hv, ho⟩ := Classical.not_not.mp hok
    obtain ⟨hcl, _⟩ := hcommon hok
    have hclen : x.claims.length ≤ P.maxClaims := by
      simp only [claimsOk, Bool.and_eq_true, decide_eq_true_eq] at hcl
      exact hcl.1.2
    have hne : ∀ U, InList0 P an 0 ld.st.word U → pts.map (mleC U) ≠ vals := by
      intro U hU heq
      simp only [pts, vals, List.map_append] at heq
      have hparts := List.append_inj heq (by simp)
      refine hd (Or.inr ⟨U, hU, fun cl hcl' => ?_⟩)
      have h1 := hparts.1
      rw [List.map_map] at h1
      exact List.map_inj_left.mp h1 cl hcl'
    have hroots : ∀ U ∈ J, S.countP (fun y => decide (InList0 P an 0 ld.st.word U)
        && decide (evalCoeffs (pts.map (mleC U)) y = evalCoeffs vals y)) * 1 ≤ P.maxClaims + P.ood0 := by
      intro U _
      rw [Nat.mul_one]
      by_cases hU : InList0 P an 0 ld.st.word U
      · have hcnt := LiftWhir.evalCoeffs_eq_count_le S hX.nodup (x.claims.length + P.ood0)
          (pts.map (mleC U)) vals (by simp [pts, ho]) (by simp [vals, hv]) (hne U hU)
        refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_) (Nat.le_trans hcnt (by omega))
        intro y _ hy
        simp only [Bool.and_eq_true] at hy
        exact hy.2
      · have hz : S.countP (fun y => decide (InList0 P an 0 ld.st.word U)
            && decide (evalCoeffs (pts.map (mleC U)) y = evalCoeffs vals y)) = 0 :=
          List.countP_eq_zero.mpr fun y _ hy => by simp [hU] at hy
        rw [hz]; exact Nat.zero_le _
    have hany := LiftWhir.countP_any_le S J
      (fun U y => decide (InList0 P an 0 ld.st.word U)
        && decide (evalCoeffs (pts.map (mleC U)) y = evalCoeffs vals y))
      (P.maxClaims + P.ood0) 1 hroots
    rw [Nat.mul_one] at hany
    show (S.map fun y => (⟨[y], 0, []⟩ : Coin F)).countP _ ≤ an.ell 0 * (P.maxClaims + P.ood0)
    rw [List.countP_map]
    refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_)
      (Nat.le_trans hany (Nat.mul_le_mul_right _ hJlen))
    intro y _ hy
    obtain ⟨_, _, _, U, hU, hzero⟩ := hlive ⟨[y], 0, []⟩ (of_decide_eq_true hy)
    apply List.any_eq_true.mpr
    exact ⟨U, hJ U hU.1 hU.2, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hU, hzero⟩⟩

/-- The queries: every queried fiber is one where the one codeword with the values sent agrees
with the folded word, though it is outside the folded word's agreement. -/
theorem flip_query (hX : Prox S P an) (i : Nat) (ld : LD F) (m : Msg F) (hf : ld.form = .sampled i)
    (hi : Inv P x ld) (hd : ¬ holds P an x ld) :
    (chal S P (.query i)).countP (fun c => decide (holds P an x (trans P an x ld (.query i) m c)))
      ≤ bad P an (.query i) := by
  unfold holds at hd
  rw [hf] at hd
  have hInv := hi.2
  rw [hf] at hInv
  obtain ⟨hi1, _, _⟩ := hInv
  have hil : i < P.rounds.length := by omega
  -- what a live state after the phase says, for any challenge
  have hlive : ∀ c, holds P an x (trans P an x ld (.query i) m c) →
      ld.st.ok = true ∧ c.pw = 0 ∧ ∃ U, InList0 P an (i + 1) ld.st.next U
        ∧ ld.st.omegas.map (evalCoeffs U) = m.vals
        ∧ (∀ q ∈ sortDedup c.qs, evalCoeffs U (P.fiberPoint i q) = virt P x i ld.st q)
        ∧ wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U = ld.st.sigma := by
    intro c h
    simp only [trans, hf, ↓reduceIte] at h
    unfold holds at h
    rcases h with (h | h) | h
    · exact absurd (Or.inl h) hd
    · exact absurd (Or.inr (Or.inl h)) hd
    · obtain ⟨hok', U, hU, hood, hq, hs⟩ := h
      simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at hok'
      exact ⟨hok'.1.1.1, hok'.2, U, hU, hood, hq, hs⟩
  by_cases hex : ¬ ∃ U, InList0 P an (i + 1) ld.st.next U ∧ ld.st.omegas.map (evalCoeffs U) = m.vals
      ∧ wsum (nvOf P ld.st) ld.st.terms ld.st.rAll U = ld.st.sigma ∧ ld.st.ok = true
  · have hz : (chal S P (.query i)).countP
        (fun c => decide (holds P an x (trans P an x ld (.query i) m c))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro c _ hc
      obtain ⟨hok, _, U, hU, hood, _, hs⟩ := hlive c (of_decide_eq_true hc)
      exact hex ⟨U, hU, hood, hs, hok⟩
    rw [hz]; exact Nat.zero_le _
  · obtain ⟨Us, hUs, hoods, hss, hok⟩ := Classical.not_not.mp hex
    have hlenUs : Us.length = an.Dk i := by rw [hUs.1, ← hX.link i hi1]
    have hout : ¬ an.A i ≤ agree (P.wk i) (P.fibers i) (virt P x i ld.st) Us :=
      fun hA => hd (Or.inr (Or.inr ⟨hok, Us, ⟨hlenUs, hA⟩, hss⟩))
    show ((groundChallenges P.grind (words (P.fibers i) (P.rd i).t)).map
      fun pr => (⟨[], pr.1, pr.2⟩ : Coin F)).countP _ ≤ (an.A i - 1) ^ (P.rd i).t
    refine ground_count _ _ _ _
      (fun q => decide (virt P x i ld.st q = evalCoeffs Us (P.fiberPoint i q))) _
      (agree_lt P an i _ _ (Nat.le_trans (hX.dkPos i hil) (hX.dkA i hil)) hout) ?_
    intro c hc
    obtain ⟨_, hpw, U, hU, hood, hq, _⟩ := hlive c (of_decide_eq_true hc)
    -- the codeword is the one with the values sent, or two codewords of the list agree at the points
    have hUeq : U = Us := Classical.byContradiction fun hne =>
      hd (Or.inr (Or.inl ⟨U, Us, hU, hUs, hne,
        fun y hy => List.map_inj_left.mp (hood.trans hoods.symm) y hy⟩))
    subst hUeq
    refine ⟨hpw, ?_⟩
    rw [List.all_eq_true]
    intro q hq'
    exact decide_eq_true (hq q hq').symm

/-- The mask line: the challenges without mutual agreement, and one root per pair of the list. -/
theorem flip_mask (hX : Prox S P an) (ld : LD F) (m : Msg F) (hf : ld.form = .fold 0) (hi : Inv P x ld)
    (hd : ¬ holds P an x ld) :
    (chal S P .mask).countP (fun c => decide (holds P an x (trans P an x ld .mask m c))) ≤ bad P an .mask := by
  by_cases hc : ¬ (P.zk = true ∧ ld.st.rs.length = (P.rd 0).k)
  · refine count_dead P an x _ ld _ m _ fun c => ?_
    simp only [trans, hf]
    split
    · rename_i h
      exact absurd ⟨h.2.1, h.2.2⟩ hc
    · rfl
  · obtain ⟨hzk, hk⟩ := Classical.not_not.mp hc
    unfold holds at hd
    rw [hf] at hd
    have hInv := hi.2
    rw [hf] at hInv
    obtain ⟨hil, _, _⟩ := hInv
    have hgood : Good P an 0 ld.st := Classical.byContradiction fun h => hd (Or.inr (Or.inl h))
    have hno : ¬ (ld.st.ok = true ∧ ∃ U, InList0 P an 0 ld.st.word U ∧
        wsum (P.m - ld.st.rAll.length) ld.st.terms ld.st.rAll (foldCs ld.st.rs U) = ld.st.sigma) :=
      fun h => hd (Or.inr (Or.inr h))
    have hkd := hX.kd 0 hil
    have hgenk : IsGen (P.wk 0) ((P.rd 0).d - (P.rd 0).k) := by
      have hg : IsGen (P.rd 0).w ((P.rd 0).d - (P.rd 0).k + (P.rd 0).k) := by
        rw [show (P.rd 0).d - (P.rd 0).k + (P.rd 0).k = (P.rd 0).d by omega]
        exact hX.gen 0 hil
      exact isGen_pow hg (by omega)
    have hinj : PtsInj (P.wk 0) (P.fibers 0) := ptsInj_of_isGen hgenk hX.two
    let g0 : Nat → F := foldWs (P.rd 0).w (P.rd 0).d ld.st.rs ld.st.word
    let mu : F := m.vals.headD zero
    obtain ⟨PJ, hPJlen, hPJ⟩ := hX.pair hzk g0 x.mask
    have hmca : S.countP (fun z => decide (¬ LineMut (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) g0 x.mask z))
        ≤ an.eMask := hX.mask hzk g0 x.mask
    let W : List F → F := fun u => wsum (P.m - ld.st.rAll.length) ld.st.terms ld.st.rAll u
    let PP : List F × List F → F → Prop := fun pr β =>
      W pr.1 ≠ ld.st.sigma ∧ evalCoeffs [CommRingOps.sub (W pr.1) ld.st.sigma, CommRingOps.sub (W pr.2) mu] β = zero
    have hring : ∀ a b p q β : F,
        add (CommRingOps.sub a b) (mul β (add (CommRingOps.sub p q) (mul β zero)))
          = CommRingOps.sub (add a (mul β p)) (add b (mul β q)) := by
      intro a b p q β; field_alg
    have himp : ∀ β : F, holds P an x (trans P an x ld .mask m ⟨[β], 0, []⟩) →
        ¬ LineMut (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) g0 x.mask β ∨ ∃ pr ∈ PJ, PP pr β := by
      intro β h
      by_cases hL : ¬ LineMut (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) g0 x.mask β
      · exact Or.inl hL
      · have hL := Classical.not_not.mp hL
        simp only [trans, hf] at h
        split at h
        · unfold holds at h
          rcases h with (h | h | h) | h
          · exact absurd (Or.inl h) hd
          · exact absurd hgood h
          · exact absurd hL h
          · obtain ⟨hok', V, hV, hs⟩ := h
            simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at hok'
            have hok := hok'.1
            have hvirt : virt P x 0 (vstep P x ld.st .mask m ⟨[β], 0, []⟩)
                = fun j => add (g0 j) (mul β (x.mask j)) := by
              funext q
              simp [virt, vstep, hzk, g0]
            have hV2 : an.A 0 ≤ agree (P.wk 0) (P.fibers 0) (fun j => add (g0 j) (mul β (x.mask j))) V := by
              rw [← hvirt]; exact hV.2
            obtain ⟨u0, u1, hu0, hu1, hVeq, hag2⟩ :=
              line_split (P.wk 0) (P.fibers 0) hinj (an.Dk 0) (an.A 0) (hX.dkPos 0 hil) (hX.dkA 0 hil)
                g0 x.mask β hL V hV.1 hV2
            have hag0 : an.A 0 ≤ agree (P.wk 0) (P.fibers 0) g0 u0 := by
              refine Nat.le_trans hag2 ?_
              unfold agree agree2
              exact LiftWhir.countP_mono _ _ _ fun j _ hj => by
                simp only [Bool.and_eq_true] at hj
                exact hj.1
            obtain ⟨U, hU, hfold⟩ := lift_round S P an hX 0 hil ld.st hk hgood u0 hu0 hag0
            have hw0 : W u0 ≠ ld.st.sigma := fun e => hno ⟨hok, U, hU, by rw [hfold]; exact e⟩
            refine Or.inr ⟨(u0, u1), hPJ u0 u1 hu0 hu1 hag2, hw0, ?_⟩
            have hs' := hs
            simp only [vstep, nvOf, List.headD_cons] at hs'
            rw [hVeq, wsum_lin _ _ _ _ _ _ (hu0.trans hu1.symm)] at hs'
            show add (CommRingOps.sub (W u0) ld.st.sigma)
              (mul β (add (CommRingOps.sub (W u1) mu) (mul β zero))) = zero
            rw [hring, hs', sub_self]
        · exact absurd h (fun hh => hh)
    have hP1 : ∀ pr ∈ PJ, S.countP (fun β => decide (PP pr β)) * 1 ≤ 1 := by
      intro pr _
      rw [Nat.mul_one]
      by_cases hw : W pr.1 ≠ ld.st.sigma
      · have hsz := schwartzZippel_roots_le_deg 1
          ⟨[CommRingOps.sub (W pr.1) ld.st.sigma, CommRingOps.sub (W pr.2) mu]⟩ S hX.nodup (by simp)
          ⟨_, List.mem_cons_self, fun e => hw (eq_of_sub_eq_zero e)⟩
        rw [← List.countP_eq_length_filter] at hsz
        refine Nat.le_trans (LiftWhir.countP_mono S _ _ ?_) hsz
        intro β _ hβ
        exact decide_eq_true (of_decide_eq_true hβ).2
      · have hz : S.countP (fun β => decide (PP pr β)) = 0 :=
          List.countP_eq_zero.mpr fun β _ hβ => hw (of_decide_eq_true hβ).1
        rw [hz]; exact Nat.zero_le _
    have hany := LiftWhir.countP_any_le S PJ (fun pr β => decide (PP pr β)) 1 1 hP1
    rw [Nat.mul_one, Nat.mul_one] at hany
    show (S.map fun y => (⟨[y], 0, []⟩ : Coin F)).countP _ ≤ an.eMask + an.ellP
    rw [List.countP_map]
    refine Nat.le_trans (LiftWhir.countP_mono S _
      (fun β => decide (¬ LineMut (P.wk 0) (P.fibers 0) (an.Dk 0) (an.A 0) g0 x.mask β)
        || PJ.any (fun pr => decide (PP pr β))) ?_) ?_
    · intro β _ hβ
      rw [Bool.or_eq_true]
      rcases himp β (of_decide_eq_true hβ) with h | ⟨pr, hpr, hpp⟩
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (List.any_eq_true.mpr ⟨pr, hpr, decide_eq_true hpp⟩)
    · refine Nat.le_trans (LiftWhir.countP_or_le S _ _) ?_
      omega

/-- The next word's out-of-domain points: the points at which two codewords of its list agree. -/
theorem flip_ood (hX : Prox S P an) (i : Nat) (ld : LD F) (m : Msg F)
    (hf : ld.form = .fold i ∨ ld.form = .levelK) (hi : Inv P x ld) (hd : ¬ holds P an x ld) :
    (chal S P (.ood i)).countP (fun c => decide (holds P an x (trans P an x ld (.ood i) m c)))
      ≤ bad P an (.ood i) := by
  by_cases hlive0 : ¬ ∃ c0, (trans P an x ld (.ood i) m c0).form ≠ .dead
  · exact count_dead P an x _ ld _ m _ fun c => Classical.byContradiction fun h => hlive0 ⟨c, h⟩
  · obtain ⟨c0, hc0⟩ := Classical.not_not.mp hlive0
    -- a live state after the phase has two codewords of the next list with the same values
    have hkey : i + 1 < P.rounds.length ∧
        ∀ c, holds P an x (trans P an x ld (.ood i) m c) → OodCollision P an (i + 1) m.word c.fs := by
      rcases hf with hf | hf
      · simp only [trans, hf] at hc0
        split at hc0
        · rename_i hcond
          obtain ⟨_, hnz, hk, hlast⟩ := hcond
          have hInv := hi.2
          rw [hf] at hInv
          obtain ⟨hil, _, _⟩ := hInv
          unfold holds at hd
          rw [hf] at hd
          have hgood : Good P an i ld.st := Classical.byContradiction fun h => hd (Or.inr (Or.inl h))
          refine ⟨by omega, fun c h => ?_⟩
          simp only [trans, hf] at h
          split at h
          · unfold holds at h
            rcases h with (h | h) | h | h
            · exact absurd (Or.inl h) hd
            · exact absurd hgood h
            · exact h
            · obtain ⟨hok, V, hV, hs⟩ := h
              have hvirt : virt P x i (vstep P x ld.st (.ood i) m c)
                  = foldWs (P.rd i).w (P.rd i).d ld.st.rs ld.st.word := by
                funext q
                simp only [virt, hnz, ↓reduceIte, vstep]
              have hV2 : an.A i ≤ agree (P.wk i) (P.fibers i)
                  (foldWs (P.rd i).w (P.rd i).d ld.st.rs ld.st.word) V := by
                rw [← hvirt]; exact hV.2
              obtain ⟨U, hU, hfold⟩ := lift_round S P an hX i hil ld.st hk hgood V hV.1 hV2
              exact absurd (Or.inr (Or.inr ⟨hok, U, hU, by rw [hfold]; exact hs⟩)) hd
          · exact absurd h (fun hh => hh)
        · exact absurd rfl hc0
      · simp only [trans, hf] at hc0
        split at hc0
        · rename_i hcond
          obtain ⟨rfl, hlast⟩ := hcond
          unfold holds at hd
          rw [hf] at hd
          refine ⟨by omega, fun c h => ?_⟩
          simp only [trans, hf] at h
          split at h
          · unfold holds at h
            rcases h with h | h | h
            · exact absurd (Or.inl h) hd
            · exact h
            · exact absurd (Or.inr h) hd
          · exact absurd h (fun hh => hh)
        · exact absurd rfl hc0
    obtain ⟨hi1, hkey⟩ := hkey
    obtain ⟨J, hJlen, hJ⟩ := hX.list (i + 1) hi1 m.word
    let D := an.Dk (i + 1) * 2 ^ (P.rd (i + 1)).k
    let JD : List (List (List F)) := (J.filter (fun u => decide (u.length = D))).map (fun U => [U])
    have hJD : ∀ M ∈ JD, M.length = 1 ∧ ∀ u ∈ M, u.length = D := by
      intro M hM
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hM
      refine ⟨rfl, fun u hu => ?_⟩
      rw [List.mem_singleton.mp hu]
      exact of_decide_eq_true (List.mem_filter.mp hU).2
    have hcnt := LiftWhir.deepBad_count_le 1 D S hX.nodup JD hJD (P.rd i).s
    have hpairs : (LiftWhir.pairs JD).length ≤ an.ell (i + 1) * (an.ell (i + 1) - 1) / 2 := by
      have h2 := LiftWhir.two_mul_length_pairs JD
      have hlen : JD.length ≤ an.ell (i + 1) := by
        simp only [JD, List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) hJlen
      have hmono : JD.length * (JD.length - 1) ≤ an.ell (i + 1) * (an.ell (i + 1) - 1) :=
        Nat.mul_le_mul hlen (by omega)
      omega
    have hD : D = an.Dk i := (hX.link i hi1).symm
    show ((tuples S (P.rd i).s).map fun w => (⟨w, 0, []⟩ : Coin F)).countP _
      ≤ an.ell (i + 1) * (an.ell (i + 1) - 1) / 2 * (an.Dk i - 1) ^ (P.rd i).s
    rw [List.countP_map]
    refine Nat.le_trans (LiftWhir.countP_mono _ _ (LiftWhir.deepBad JD) ?_) (Nat.le_trans hcnt ?_)
    · intro ω _ hy
      obtain ⟨U, V, hU, hV, hne, hag⟩ := hkey ⟨ω, 0, []⟩ (of_decide_eq_true hy)
      have hUm : [U] ∈ JD :=
        List.mem_map.mpr ⟨U, List.mem_filter.mpr ⟨hJ U hU.1 hU.2, decide_eq_true hU.1⟩, rfl⟩
      have hVm : [V] ∈ JD :=
        List.mem_map.mpr ⟨V, List.mem_filter.mpr ⟨hJ V hV.1 hV.2, decide_eq_true hV.1⟩, rfl⟩
      have hne' : [U] ≠ [V] := fun e => hne (by simpa using e)
      apply List.any_eq_true.mpr
      rcases LiftWhir.mem_pairs_or JD [U] [V] hUm hVm hne' with hp | hp
      · refine ⟨([U], [V]), hp, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨hne', fun α hα => by simp [LiftWhir.collide, LiftWhir.deepVec, hag α hα]⟩
      · refine ⟨([V], [U]), hp, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨fun e => hne' e.symm, fun α hα => by simp [LiftWhir.collide, LiftWhir.deepVec, hag α hα]⟩
    · rw [hD]
      exact Nat.mul_le_mul_right _ hpairs

/-- The last queries: the final polynomial has the claim as its weighted sum only when it is
outside the folded word's agreement. -/
theorem flip_final (hX : Prox S P an) (i : Nat) (ld : LD F) (m : Msg F)
    (hf : ld.form = .fold i ∨ ld.form = .levelK)
    (hi : Inv P x ld) (hd : ¬ holds P an x ld) :
    (chal S P (.final i)).countP (fun c => decide (holds P an x (trans P an x ld (.final i) m c)))
      ≤ bad P an (.final i) := by
  -- the final polynomial wins only with every check, its length and the claim
  by_cases hwin : ¬ (ld.st.ok = true ∧ m.vals.length = P.finalDim
      ∧ wsum (nvOf P ld.st) ld.st.terms ld.st.rAll m.vals = ld.st.sigma)
  · -- no challenge makes the run live
    have hz : (chal S P (.final i)).countP
        (fun c => decide (holds P an x (trans P an x ld (.final i) m c))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro c _ hc
      have h := of_decide_eq_true hc
      rcases hf with hf | hf
      · simp only [trans, hf] at h
        split at h
        · unfold holds at h hd
          rw [hf] at hd
          simp only [finalOk, vstep, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with (h | h) | h
          · exact hd (Or.inl h)
          · exact hd (Or.inr (Or.inl h))
          · exact hwin ⟨h.1.1.1.1, h.1.1.1.2, of_decide_eq_true h.2⟩
        · exact h
      · simp only [trans, hf] at h
        split at h
        · unfold holds at h hd
          rw [hf] at hd
          simp only [finalOk, vstep, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with h | h
          · exact hd (Or.inl h)
          · exact hwin ⟨h.1.1.1.1, h.1.1.1.2, of_decide_eq_true h.2⟩
        · exact h
    rw [hz]; exact Nat.zero_le _
  · obtain ⟨hok, hlen, hsum⟩ := Classical.not_not.mp hwin
    by_cases hlive : ¬ ∃ c0, (trans P an x ld (.final i) m c0).form ≠ .dead
    · exact count_dead P an x _ ld _ m _ fun c => Classical.byContradiction fun h => hlive ⟨c, h⟩
    · -- the conditions under which the phase follows the form
      have hlive := Classical.not_not.mp hlive
      have hagree : ¬ an.A i ≤ agree (P.wk i) (P.fibers i) (virt P x i ld.st) m.vals ∧ 1 ≤ an.A i := by
        obtain ⟨c0, hc0⟩ := hlive
        rcases hf with hf | hf
        · simp only [trans, hf] at hc0
          split at hc0
          · rename_i hcond
            obtain ⟨_, hnz, hk, hlast⟩ := hcond
            have hInv := hi.2
            rw [hf] at hInv
            obtain ⟨hil, _, _⟩ := hInv
            have hDk : m.vals.length = an.Dk i := by rw [hlen, ← hX.final, hlast]
            refine ⟨fun hA => ?_, Nat.le_trans (hX.dkPos i hil) (hX.dkA i hil)⟩
            unfold holds at hd
            rw [hf] at hd
            have hgood : Good P an i ld.st := Classical.byContradiction fun h => hd (Or.inr (Or.inl h))
            have hvirt : virt P x i ld.st = foldWs (P.rd i).w (P.rd i).d ld.st.rs ld.st.word := by
              funext q
              simp only [virt, hnz, ↓reduceIte]
            rw [hvirt] at hA
            obtain ⟨U, hU, hfold⟩ := lift_round S P an hX i hil ld.st hk hgood m.vals hDk hA
            exact hd (Or.inr (Or.inr ⟨hok, U, hU, by rw [hfold]; exact hsum⟩))
          · exact absurd rfl hc0
        · simp only [trans, hf] at hc0
          split at hc0
          · rename_i hcond
            obtain ⟨rfl, hlast⟩ := hcond
            have hInv := hi.2
            rw [hf] at hInv
            have h0 : 0 < P.rounds.length := hX.rounds
            have hDk : m.vals.length = an.Dk 0 := by rw [hlen, ← hX.final, hlast]
            refine ⟨fun hA => ?_, Nat.le_trans (hX.dkPos 0 h0) (hX.dkA 0 h0)⟩
            unfold holds at hd
            rw [hf] at hd
            exact hd (Or.inr ⟨hok, m.vals, ⟨hDk, hA⟩, hsum⟩)
          · exact absurd rfl hc0
      show ((groundChallenges P.grind (words (P.fibers i) (P.rd i).t)).map
        fun pr => (⟨[], pr.1, pr.2⟩ : Coin F)).countP _ ≤ (an.A i - 1) ^ (P.rd i).t
      refine ground_count _ _ _ _
        (fun q => decide (virt P x i ld.st q = evalCoeffs m.vals (P.fiberPoint i q))) _
        (agree_lt P an i _ _ hagree.2 hagree.1) ?_
      intro c hc
      have h := of_decide_eq_true hc
      have hfin : finalOk P (vstep P x ld.st (.final i) m c) = true := by
        rcases hf with hf | hf
        · simp only [trans, hf] at h
          split at h
          · unfold holds at h hd
            rw [hf] at hd
            rcases h with (h | h) | h
            · exact absurd (Or.inl h) hd
            · exact absurd (Or.inr (Or.inl h)) hd
            · exact h
          · exact absurd h (fun hh => hh)
        · simp only [trans, hf] at h
          split at h
          · unfold holds at h hd
            rw [hf] at hd
            rcases h with h | h
            · exact absurd (Or.inl h) hd
            · exact h
          · exact absurd h (fun hh => hh)
      simp only [finalOk, vstep, Bool.and_eq_true, decide_eq_true_eq] at hfin
      exact ⟨hfin.1.1.2, hfin.1.2⟩

/-- **The bound of a phase.** From any reachable state that is not live, and whatever the message,
at most `bad` of the phase's challenges make the run live. -/
theorem flip_bound (hX : Prox S P an) (ld : LD F) (ph : Phase) (m : Msg F) (hi : Inv P x ld)
    (hd : ¬ holds P an x ld) :
    (chal S P ph).countP (fun c => decide (holds P an x (trans P an x ld ph m c))) ≤ bad P an ph := by
  cases hform : ld.form with
  | init =>
    cases ph with
    | ood0 => exact flip_ood0 S P an x ld m hform hd
    | gamma0 => exact flip_gamma0 S P an x hX ld m hform hi hd
    | _ => exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform]
  | fold i =>
    cases ph with
    | fold j =>
      by_cases hij : i = j
      · subst hij; exact flip_fold S P an x hX i ld m hform hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, hij]
    | mask =>
      by_cases h0 : i = 0
      · subst h0; exact flip_mask S P an x hX ld m hform hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, h0]
    | ood j =>
      by_cases hij : i = j
      · subst hij; exact flip_ood S P an x hX i ld m (Or.inl hform) hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, hij]
    | final j =>
      by_cases hij : i = j
      · subst hij; exact flip_final S P an x hX i ld m (Or.inl hform) hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, hij]
    | _ => exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform]
  | levelK =>
    cases ph with
    | ood j => exact flip_ood S P an x hX j ld m (Or.inr hform) hi hd
    | final j => exact flip_final S P an x hX j ld m (Or.inr hform) hi hd
    | _ => exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform]
  | sampled i =>
    cases ph with
    | query j =>
      by_cases hij : i = j
      · subst hij; exact flip_query S P an x hX i ld m hform hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, hij]
    | _ => exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform]
  | queried i =>
    cases ph with
    | gamma j =>
      by_cases hij : i = j
      · subst hij; exact flip_gamma S P an x hX i ld m hform hi hd
      · exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform, hij]
    | _ => exact count_dead P an x _ ld _ m _ fun c => by simp [trans, hform]
  | done => exact count_dead P an x _ ld _ m _ fun c => by cases ph <;> simp [trans, hform]
  | dead => exact count_dead P an x _ ld _ m _ fun c => by cases ph <;> simp [trans, hform]

end Flip

/-! ## The statement -/

/-- Challenge `n` of a phase (the default challenge past the phase's last). -/
def coinAt (S : List F) (P : Params F) (ph : Phase) (n : Nat) : Coin F := (chal S P ph).getD n default

omit [DecidableEq F] in
theorem coinAt_mem (S : List F) (P : Params F) (ph : Phase) (n : Nat) :
    coinAt S P ph n ∈ chal S P ph ∨ coinAt S P ph n = default := by
  unfold coinAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (chal S P ph)[n]? with
  | none => exact Or.inr rfl
  | some c => exact Or.inl (List.mem_of_getElem? h)

/-- The messages of a run with the challenges its indices name. -/
def decode (S : List F) (P : Params F) : List Phase → List (Msg F × Nat) → List (Msg F × Coin F)
  | ph :: phs, (m, n) :: tr => (m, coinAt S P ph n) :: decode S P phs tr
  | _, _ => []

/-- The analysis state after a run of phases, the challenges given by their indices. -/
def ldRun (S : List F) (P : Params F) (an : Ana) (x : Stmt F) :
    LD F → List Phase → List (Msg F × Nat) → LD F
  | ld, ph :: phs, (m, n) :: tr => ldRun S P an x (trans P an x ld ph m (coinAt S P ph n)) phs tr
  | ld, _, _ => ld

/-- The state after a prefix of a run. -/
def stateAt (S : List F) (P : Params F) (an : Ana) (x : Stmt F) (tr : List (Msg F × Nat)) : LD F :=
  ldRun S P an x (LD.init P x) (script P) tr

/-- Some codeword within the agreement of the committed word meets every claim. -/
def InLang (P : Params F) (an : Ana) (x : Stmt F) : Prop :=
  ∃ U, InList0 P an 0 x.f0 U ∧ ∀ cl ∈ x.claims, mleC U (claimPoint P.m cl.1) = cl.2

theorem holds_init (P : Params F) (an : Ana) (x : Stmt F) :
    holds P an x (LD.init P x) ↔ InLang P an x := by
  show (False ∨ _) ↔ _
  exact ⟨fun h => h.elim False.elim id, Or.inr⟩

theorem ldRun_nil (S : List F) (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) (phs : List Phase) :
    ldRun S P an x ld phs [] = ld := by
  cases phs <;> rfl

theorem ldRun_snoc (S : List F) (P : Params F) (an : Ana) (x : Stmt F) (ph : Phase) (m : Msg F) (n : Nat) :
    ∀ (pre : List (Msg F × Nat)) (ld : LD F) (phs : List Phase), phs[pre.length]? = some ph →
      ldRun S P an x ld phs (pre ++ [(m, n)])
        = trans P an x (ldRun S P an x ld phs pre) ph m (coinAt S P ph n)
  | [], ld, phs, h => by
    cases phs with
    | nil => simp at h
    | cons p phs =>
      simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.nil_append, ldRun, ldRun_nil]
  | (m', n') :: pre, ld, phs, h => by
    cases phs with
    | nil => simp at h
    | cons p phs =>
      simp only [List.length_cons, List.getElem?_cons_succ] at h
      simp only [List.cons_append, ldRun]
      exact ldRun_snoc S P an x ph m n pre _ phs h

theorem inv_ldRun (S : List F) (P : Params F) (an : Ana) (hX : Prox S P an) (x : Stmt F) :
    ∀ (tr : List (Msg F × Nat)) (ld : LD F) (phs : List Phase), Inv P x ld → Inv P x (ldRun S P an x ld phs tr)
  | [], ld, phs, h => by rw [ldRun_nil]; exact h
  | (m, n) :: tr, ld, phs, h => by
    cases phs with
    | nil => exact h
    | cons p phs =>
      simp only [ldRun]
      exact inv_ldRun S P an hX x tr _ phs (inv_trans S P an hX x ld p m _ (coinAt_mem S P p n) h)

/-- The forms the script goes through end at `done`: a condition on the parameters alone,
decided for a given parameter set. -/
def formStep (P : Params F) : Form × Nat → Phase → Form × Nat
  | (.init, n), .ood0 => (.init, n)
  | (.init, n), .gamma0 => (.fold 0, n)
  | (.fold i, n), .fold j => if i = j ∧ n < (P.rd i).k then (.fold i, n + 1) else (.dead, 0)
  | (.fold i, n), .mask => if i = 0 ∧ P.zk = true ∧ n = (P.rd 0).k then (.levelK, n) else (.dead, 0)
  | (.fold i, n), .ood j =>
    if i = j ∧ ¬ (P.zk = true ∧ i = 0) ∧ n = (P.rd i).k ∧ i < P.rounds.length - 1 then (.sampled i, n) else (.dead, 0)
  | (.levelK, n), .ood j => if j = 0 ∧ 0 < P.rounds.length - 1 then (.sampled 0, n) else (.dead, 0)
  | (.sampled i, n), .query j => if i = j then (.queried i, n) else (.dead, 0)
  | (.queried i, _), .gamma j => if i = j then (.fold (i + 1), 0) else (.dead, 0)
  | (.fold i, n), .final j =>
    if i = j ∧ ¬ (P.zk = true ∧ i = 0) ∧ n = (P.rd i).k ∧ i = P.rounds.length - 1 then (.done, n) else (.dead, 0)
  | (.levelK, n), .final j => if j = 0 ∧ P.rounds.length - 1 = 0 then (.done, n) else (.dead, 0)
  | _, _ => (.dead, 0)

def formsOk (P : Params F) : Bool := decide (((script P).foldl (formStep P) (.init, 0)).1 = .done)

omit [DecidableEq F] in
theorem length_decode_le (S : List F) (P : Params F) :
    ∀ (phs : List Phase) (tr : List (Msg F × Nat)), (decode S P phs tr).length ≤ tr.length
  | [], _ => by simp [decode]
  | _ :: _, [] => by simp [decode]
  | _ :: phs, (_, _) :: tr => by
    simp only [decode, List.length_cons]
    exact Nat.succ_le_succ (length_decode_le S P phs tr)

/-- The analysis keeps the verifier's state. -/
theorem trans_st (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) (ph : Phase) (m : Msg F) (c : Coin F) :
    (trans P an x ld ph m c).st = vstep P x ld.st ph m c := by
  unfold trans
  dsimp only
  split <;> first | rfl | (split <;> rfl)

theorem st_ldRun (S : List F) (P : Params F) (an : Ana) (x : Stmt F) :
    ∀ (tr : List (Msg F × Nat)) (ld : LD F) (phs : List Phase),
      (ldRun S P an x ld phs tr).st = vrun P x ld.st phs (decode S P phs tr)
  | [], ld, phs => by cases phs <;> rfl
  | (m, n) :: tr, ld, phs => by
    cases phs with
    | nil => rfl
    | cons p phs =>
      simp only [ldRun, decode, vrun]
      rw [st_ldRun S P an x tr _ phs, trans_st]

/-- A state and what `formStep` tracks of it: its form, and the challenges of the round so far
unless the form is `dead`. -/
def Tracks (ld : LD F) (t : Form × Nat) : Prop := ld.form = t.1 ∧ (ld.form ≠ .dead → ld.st.rs.length = t.2)

theorem trans_form (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) (ph : Phase) (m : Msg F) (c : Coin F) :
    (trans P an x ld ph m c).form = (formStep P (ld.form, ld.st.rs.length) ph).1 := by
  cases hform : ld.form <;> cases ph <;> simp only [trans, formStep, hform] <;>
    first | rfl | (split <;> rfl)

theorem trans_rs (P : Params F) (x : Stmt F) (ld : LD F) (ph : Phase) (m : Msg F) (c : Coin F)
    (hne : (formStep P (ld.form, ld.st.rs.length) ph).1 ≠ .dead) :
    (vstep P x ld.st ph m c).rs.length = (formStep P (ld.form, ld.st.rs.length) ph).2 := by
  cases hform : ld.form <;> cases ph <;> simp only [formStep, hform] at hne ⊢ <;>
    first
      | exact absurd rfl hne
      | rfl
      | (split
         · simp [vstep]
         · rename_i h; simp only [h, ↓reduceIte] at hne; exact absurd rfl hne)
      | simp [vstep]

theorem formStep_dead (P : Params F) (n : Nat) (ph : Phase) : (formStep P (.dead, n) ph).1 = .dead := by
  cases ph <;> rfl

theorem tracks_trans (P : Params F) (an : Ana) (x : Stmt F) (ld : LD F) (t : Form × Nat) (ph : Phase)
    (m : Msg F) (c : Coin F) (h : Tracks ld t) : Tracks (trans P an x ld ph m c) (formStep P t ph) := by
  obtain ⟨f, n⟩ := t
  obtain ⟨hf, hn⟩ := h
  simp only at hf hn
  subst hf
  by_cases hd : ld.form = .dead
  · have h1 : (trans P an x ld ph m c).form = .dead := by
      rw [trans_form, hd]; exact formStep_dead P _ ph
    refine ⟨?_, fun hne => absurd h1 hne⟩
    rw [h1, hd]; exact (formStep_dead P n ph).symm
  · have hn' := hn hd
    subst hn'
    refine ⟨trans_form P an x ld ph m c, fun hne => ?_⟩
    rw [trans_form] at hne
    rw [trans_st]
    exact trans_rs P x ld ph m c hne

theorem form_ldRun (S : List F) (P : Params F) (an : Ana) (x : Stmt F) :
    ∀ (phs : List Phase) (tr : List (Msg F × Nat)) (ld : LD F) (t : Form × Nat), Tracks ld t →
      phs.length ≤ tr.length → Tracks (ldRun S P an x ld phs tr) (phs.foldl (formStep P) t)
  | [], tr, ld, t, h, _ => by cases tr <;> exact h
  | p :: phs, [], _, _, _, hl => by simp at hl
  | p :: phs, (m, n) :: tr, ld, t, h, hl => by
    simp only [ldRun, List.foldl_cons]
    exact form_ldRun S P an x phs tr _ _ (tracks_trans P an x ld t p m _ h) (by simpa using hl)

/-- A run the verifier accepts is live at its end. -/
theorem accept_holds (S : List F) (P : Params F) (an : Ana) (x : Stmt F) (hforms : formsOk P = true)
    (tr : List (Msg F × Nat)) (h : whirVerifyAt P x (decode S P (script P) tr) = true) :
    holds P an x (stateAt S P an x tr) := by
  simp only [whirVerifyAt, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlen : (script P).length ≤ tr.length := by
    have := length_decode_le S P (script P) tr
    omega
  have hst := st_ldRun S P an x tr (LD.init P x) (script P)
  have hform := form_ldRun S P an x (script P) tr (LD.init P x) (.init, 0) ⟨rfl, fun _ => rfl⟩ hlen
  have hdone : (stateAt S P an x tr).form = .done := by
    unfold stateAt
    rw [hform.1]
    simpa [formsOk] using hforms
  unfold holds
  rw [hdone]
  refine Or.inr ?_
  unfold stateAt
  rw [hst]
  exact h.2

open Classical in
/-- **Round-by-round soundness.** With `holds (stateAt …)` as the state of a prefix of a run:
the empty run of a statement outside the language is not live; from a prefix that is not live,
whatever message the prover sends next, at most `bad` of the phase's challenges make the run live;
and a run the verifier accepts is live. -/
theorem whir_rbr_sound (S : List F) (P : Params F) (an : Ana) (hX : Prox S P an) (x : Stmt F)
    (hforms : formsOk P = true) :
    (¬ InLang P an x → ¬ holds P an x (stateAt S P an x [])) ∧
    (∀ (pre : List (Msg F × Nat)) (ph : Phase) (m : Msg F),
      (script P)[pre.length]? = some ph → ¬ holds P an x (stateAt S P an x pre) →
      (chal S P ph).countP (fun c => decide (holds P an x (trans P an x (stateAt S P an x pre) ph m c)))
        ≤ bad P an ph
      ∧ ∀ n, stateAt S P an x (pre ++ [(m, n)]) = trans P an x (stateAt S P an x pre) ph m (coinAt S P ph n)) ∧
    (∀ tr, whirVerifyAt P x (decode S P (script P) tr) = true → holds P an x (stateAt S P an x tr)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn hh
    unfold stateAt at hh
    rw [ldRun_nil] at hh
    exact hn ((holds_init P an x).mp hh)
  · intro pre ph m hph hd
    refine ⟨?_, fun n => ldRun_snoc S P an x ph m n pre _ _ hph⟩
    exact flip_bound S P an x hX _ ph m (inv_ldRun S P an hX x pre _ _ (inv_init P x)) hd
  · intro tr h
    exact accept_holds S P an x hforms tr h

/-! ## As a round-by-round state function of `Dsig.Piop` -/

/-- The entries of a list that satisfy `p`, counted by index. -/
theorem length_filter_range {α : Type} (d : α) (p : α → Bool) :
    ∀ C : List α, ((List.range C.length).filter (fun i => p (C.getD i d))).length = C.countP p
  | [] => rfl
  | a :: C => by
    have ih := length_filter_range d p C
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.countP_cons]
    have hf : (List.range C.length).filter ((fun i => p ((a :: C).getD i d)) ∘ Nat.succ)
        = (List.range C.length).filter (fun i => p (C.getD i d)) := by
      apply List.filter_congr
      intro i _
      simp
    rw [hf]
    cases hp : p a <;> simp [hp] <;> simpa using ih

/-- Distinct indices of entries that satisfy `p` are at most the entries that do. -/
theorem fin_count {α : Type} (d : α) (C : List α) (p : α → Bool) (L : List (Fin C.length)) (hnd : L.Nodup)
    (h : ∀ ch ∈ L, p (C.getD ch.1 d) = true) : L.length ≤ C.countP p := by
  rw [← length_filter_range d p C, ← List.length_map (f := fun ch : Fin C.length => ch.1)]
  apply nodup_sublist_len_le
  · exact List.Pairwise.map _ (fun a b hab e => hab (Fin.ext e)) hnd
  · intro z hz
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hz
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ch.2, h ch hch⟩

/-- The protocol as a public-coin protocol of `Dsig.Piop`: one round per phase, the challenges of a
phase numbered along `chal`, the language the statements with a codeword within the agreement of
the committed word that meets every claim. -/
def whirIop (S : List F) (P : Params F) (an : Ana) (hpos : ∀ ph, ph ∈ script P → 0 < (chal S P ph).length) :
    PublicCoinIop (Stmt F) (Msg F) (script P).length where
  challengeCard r := (chal S P ((script P).get r)).length
  h_chal_pos := fun r => hpos ((script P).get r) (List.get_mem _ _)
  inLang := InLang P an
  verify x tr := whirVerifyAt P x (decode S P (script P) tr)

open Classical in
/-- **The protocol's round-by-round state function**: `holds` of the state after a prefix, with
`bad` challenges per phase. -/
def whirRbr (S : List F) (P : Params F) (an : Ana) (hX : Prox S P an) (hforms : formsOk P = true)
    (hpos : ∀ ph, ph ∈ script P → 0 < (chal S P ph).length) : RbrStateFunction (whirIop S P an hpos) where
  Live x tr := holds P an x (stateAt S P an x tr)
  badCard r := bad P an ((script P).get r)
  doomed_init x hx := (whir_rbr_sound S P an hX x hforms).1 hx
  accept_implies_live x tr _ h := (whir_rbr_sound S P an hX x hforms).2.2 tr h
  round_flip_bound x r pref m hlen hdoom L hnd hlive := by
    have hph : (script P)[pref.length]? = some ((script P).get r) := by
      rw [hlen]; exact List.getElem?_eq_getElem r.2
    obtain ⟨hcount, hsnoc⟩ := (whir_rbr_sound S P an hX x hforms).2.1 pref _ m hph hdoom
    refine Nat.le_trans ?_ hcount
    apply fin_count default (chal S P ((script P).get r)) _ L hnd
    intro ch hch
    have hl := Classical.not_not.mp (hlive ch hch)
    rw [hsnoc ch.1] at hl
    exact decide_eq_true hl

end Dsig.Crypto.Whir
