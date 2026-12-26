-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCRoundCmp

/-! # The compiled WHIR verifier accepts only what the protocol's verifier accepts

`verifyC_accepts`: when the compiled code, at the model instance, ends live on a statement's
words, claims and a proof, the protocol's verifier `Dsig.Crypto.Whir.whirVerifyAt` accepts the run
the data names (`trOf`), for every choice of round words that the opened leaves are values of
(`OpensTo`).

* `OpensTo g maskW`: round `i`'s word `g i` has, on each opened fiber, the values of the opened
  leaf (`OpensWhole`: the values the proof's opening holds; `OpensCmp`: in a last round whose leaves
  are sent without their pivot values, the leaf the verifier recovers, `recoveredOf`), and the mask
  word has the opening's mask values. For a caller-checked opening, `CallbackAuth` instead
  authenticates the returned folds. `OpenEvidence` supplies actual callback success.
* `virt_cmp`: a recovered leaf folds to the final polynomial's value at the fiber's point.
* `roundsScript_flat`, `vrun_rounds`, `stR`: the protocol's script and the verifier's state, round
  by round.
* `fvOf_eq_virt`: under `OpensTo`, the value the code computes for an opened fiber is the
  protocol's value of that fiber of the round's word.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto
open Dsig.Crypto.Whir (Params Stmt Msg Coin Phase VState vstep vrun script roundScript roundsScript)

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)
variable (E : List F) (Wd : List UInt64)

/-- Round `i`'s leaves are opened whole: every round before the last, round `0`, and the last
round unless the hash mode sends its leaves without their pivot values. -/
def wholeB (i : Nat) : Bool :=
  decide (i + 1 < nR words) || decide (i = 0) || !compressed (V W words claims pf)

/-- **A round's word is what its opening of whole leaves holds.** For every opened fiber (the
`j`-th of the round's sorted fiber indices), the word `f` has at the fiber's `2^k` points the values
of the proof's opening, and in the round with a mask claim the mask word has the opening's mask
value at the fiber. -/
def OpensWhole (f maskW : Nat → F) (i : Nat) : Prop :=
  ∀ j, j < (qsOf words Wd i).length →
    (∀ s, s < 2 ^ kN words i →
      f ((qsOf words Wd i).getD j 0 + s * 2 ^ (dN words i - kN words i))
        = pextM W pf (if i = 0 then 6 else 5) (UInt64.ofNat i) (UInt64.ofNat (j * 2 ^ kN words i + s)))
    ∧ (maskN words i = 1 →
        maskW ((qsOf words Wd i).getD j 0) = pextM W pf 5 (UInt64.ofNat i) (UInt64.ofNat j))

/-- **A round's word is the leaves recovered from its opening**: on every opened fiber it has the
values of the recovered leaf. -/
def OpensCmp (f : Nat → F) (i : Nat) : Prop :=
  ∀ j, j < (qsOf words Wd i).length → ∀ s, s < 2 ^ kN words i →
    f ((qsOf words Wd i).getD j 0 + s * 2 ^ (dN words i - kN words i))
      = (recoveredOf W words claims pf E Wd i j).getD s zero

/-- Local trust boundary for a custom opening. For these replayed queries and coins,
a successful callback binds its result to the folds of the independently given word and
mask. The caller can use a different representation of round zero's leaves. -/
def CallbackAuth (f maskW : Nat → F) (i : Nat) : Prop :=
  ∀ vs, callbackOf W words E Wd i = .ok vs → vs.length = (qsOf words Wd i).length →
    vs = (qsOf words Wd i).map (virtOf W words claims pf E maskW i f)

/-- On the caller branch the only obligation is local authentication of the queried folds.
Other whole leaves have value-by-value openings as before. -/
def OpensChecked (f maskW : Nat → F) (i : Nat) : Prop :=
  if custom (V W words claims pf) (UInt64.ofNat i) then CallbackAuth W words claims pf E Wd f maskW i
  else OpensWhole W words pf Wd f maskW i

/-- Replacing the first-opening callback leaves the field operations used by the domain
generator unchanged, including all the recursive squarings. -/
theorem fsqN_callback (cb : List Nat → List F → Option F → Except UInt64 (List F)) (x n : UInt64) :
    fsqN (V { W with round0 := cb } words claims pf) x n = fsqN (V W words claims pf) x n := by
  generalize hk : n.toNat = k
  induction k generalizing x n with
  | zero =>
    conv => lhs; rw [fsqN]
    conv => rhs; rw [fsqN]
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    conv => lhs; rw [fsqN]
    conv => rhs; rw [fsqN]
    simp only [hn, ↓reduceDIte]
    exact ih (W.fmul x x) (n - 1) (by rw [toNat_pred hn]; omega)

theorem virtOf_callback (cb : List Nat → List F → Option F → Except UInt64 (List F))
    (maskW : Nat → F) (i : Nat) (f : Nat → F) :
    virtOf { W with round0 := cb } words claims pf E maskW i f =
      virtOf W words claims pf E maskW i f := by
  funext q
  unfold virtOf genN gen
  rw [fsqN_callback]

/-- A reference caller that directly holds an authenticated word and its mask. It uses
only the query indices, the folding challenges and the optional mask challenge. -/
def wordCaller (f maskW : Nat → F) : World F Dg S :=
  { W with
    round0 := fun qs rs β =>
      .ok (qs.map fun q =>
        let fold := Whir.foldWs (genN W words claims pf (dN words 0)) (dN words 0) rs f q
        match β with
        | none => fold
        | some b => add fold (mul b (maskW q))) }

/-- This callback succeeds and satisfies the contract in both masking modes. -/
theorem wordCaller_auth (f maskW : Nat → F) :
    CallbackSeen (wordCaller W words claims pf f maskW) words E Wd 0 ∧
    CallbackAuth (wordCaller W words claims pf f maskW) words claims pf E Wd f maskW 0 := by
  let out := (qsOf words Wd 0).map (virtOf (wordCaller W words claims pf f maskW) words claims pf E maskW 0 f)
  have h : callbackOf (wordCaller W words claims pf f maskW) words E Wd 0 = .ok out := by
    unfold callbackOf
    dsimp only [out, wordCaller]
    rw [virtOf_callback]
    apply congrArg Except.ok
    apply List.map_congr_left
    intro q _
    unfold virtOf
    by_cases hm : maskN words 0 = 1 <;> simp only [hm, ↓reduceIte] <;> rfl
  refine ⟨⟨out, h, List.length_map _⟩, fun vs hv _ => ?_⟩
  exact (Except.ok.inj (hv.symm.trans h))

/-- A correct output count by itself does not authenticate any of the returned folds. -/
#tooth callback_wrong_fold : ∀ (f maskW : Nat → F) (i : Nat) (vs : List F),
    callbackOf W words E Wd i = .ok vs → vs.length = (qsOf words Wd i).length →
    ∀ j, j < (qsOf words Wd i).length →
    vs.getD j zero ≠ virtOf W words claims pf E maskW i f ((qsOf words Wd i).getD j 0) →
    ¬ CallbackAuth W words claims pf E Wd f maskW i := by
  intro f maskW i vs hc hn j hj bad auth
  apply bad
  rw [auth vs hc hn, getD_lt _ _ _ (by rw [List.length_map]; exact hj),
    List.getElem_map, getD_lt _ _ _ hj]

/-- **The round words are what the openings hold**: each round's word has, on every opened fiber,
the values of the opened leaf (whole or recovered), and the mask word has the mask values.
On the caller branch the given words must authenticate the folds via `CallbackAuth`. -/
def OpensTo (g : Nat → Nat → F) (maskW : Nat → F) : Prop :=
  ∀ i, i < nR words →
    if wholeB W words claims pf i = true then OpensChecked W words claims pf E Wd (g i) maskW i
    else OpensCmp W words claims pf E Wd (g i) i

/-! ## The script and the run, round by round -/

theorem roundsScript_flat (zk : Bool) (last : Nat) (kf : Nat → Nat) : ∀ (n i0 : Nat),
    roundsScript zk last i0 ((List.range' i0 n).map kf)
      = (List.range' i0 n).flatMap fun i => roundScript zk last i (kf i)
  | 0, _ => rfl
  | n + 1, i0 => by
    simp only [List.range'_succ, List.map_cons, roundsScript, List.flatMap_cons]
    rw [roundsScript_flat zk last kf n (i0 + 1)]

theorem vrun_rounds (P : Params F) (x : Stmt F) (sc : Nat → List Phase) (trf : Nat → List (Msg F × Coin F))
    (hlen : ∀ i, (sc i).length = (trf i).length) : ∀ (n i0 : Nat) (st : VState F),
    vrun P x st ((List.range' i0 n).flatMap sc) ((List.range' i0 n).flatMap trf)
      = (List.range' i0 n).foldl (fun st i => vrun P x st (sc i) (trf i)) st
  | 0, _, st => by simp [vrun_nil]
  | n + 1, i0, st => by
    simp only [List.range'_succ, List.flatMap_cons, List.foldl_cons]
    rw [vrun_append P x _ _ _ _ _ (hlen i0), vrun_rounds P x sc trf hlen n (i0 + 1)]

theorem roundTr_len (g : Nat → Nat → F) (i : Nat) :
    (roundScript (paramsW W words claims pf).zk ((paramsW W words claims pf).rounds.length - 1) i (kN words i)).length
      = (roundTr W words pf E Wd g i).length := by
  unfold roundScript roundTr
  rw [zk_mask, paramsW_len]
  have e : (i < nR words - 1) = (i + 1 < nR words) := by
    apply propext; constructor <;> intro h <;> omega
  simp only [e, decide_eq_true_eq]
  by_cases hm : maskN words i = 1 <;> by_cases hl : i + 1 < nR words <;> simp [hm, hl, scSteps_len]

/-- The verifier's state after the first two phases and `n` rounds of the run. -/
def stR (g : Nat → Nat → F) (maskW : Nat → F) (n : Nat) : VState F :=
  (List.range n).foldl
    (fun st i => vrun (paramsW W words claims pf) ⟨g 0, maskW, claims⟩ st
      (roundScript (paramsW W words claims pf).zk ((paramsW W words claims pf).rounds.length - 1) i (kN words i))
      (roundTr W words pf E Wd g i))
    (vrun (paramsW W words claims pf) ⟨g 0, maskW, claims⟩
      (VState.init (paramsW W words claims pf) ⟨g 0, maskW, claims⟩) [.ood0, .gamma0] (headTr W words pf E))

theorem stR_succ (g : Nat → Nat → F) (maskW : Nat → F) (n : Nat) :
    stR W words claims pf E Wd g maskW (n + 1)
      = vrun (paramsW W words claims pf) ⟨g 0, maskW, claims⟩ (stR W words claims pf E Wd g maskW n)
          (roundScript (paramsW W words claims pf).zk ((paramsW W words claims pf).rounds.length - 1) n (kN words n))
          (roundTr W words pf E Wd g n) := by
  unfold stR
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The verifier's state after the whole run is the state after its rounds. -/
theorem vrun_script (g : Nat → Nat → F) (maskW : Nat → F) :
    vrun (paramsW W words claims pf) ⟨g 0, maskW, claims⟩
        (VState.init (paramsW W words claims pf) ⟨g 0, maskW, claims⟩)
        (script (paramsW W words claims pf)) (trOf W words pf E Wd g)
      = stR W words claims pf E Wd g maskW (nR words) := by
  unfold script trOf stR
  rw [vrun_append _ _ _ _ _ _ _ (by simp [headTr]), paramsW_ks, List.range_eq_range',
    roundsScript_flat, vrun_rounds _ _ _ _ (roundTr_len W words claims pf E Wd g)]

theorem trOf_len (g : Nat → Nat → F) :
    (trOf W words pf E Wd g).length = (script (paramsW W words claims pf)).length := by
  unfold script trOf
  rw [paramsW_ks, List.range_eq_range', roundsScript_flat]
  simp only [List.length_append, List.length_flatMap, headTr, List.length_cons, List.length_nil]
  congr 2
  apply List.map_congr_left
  intro i _
  exact (roundTr_len W words claims pf E Wd g i).symm

/-! ## A fiber's value under `OpensTo` -/

theorem rsOf_len (i : Nat) : (rsOf words E i).length = kN words i := by simp [rsOf]

/-- **The code's value of an opened fiber is the protocol's**, when the round's word has the
opened values on the fiber. -/
theorem fvOf_eq_virt (g : Nat → Nat → F) (maskW : Nat → F) (i : Nat)
    (hopen : OpensWhole W words pf Wd (g i) maskW i)
    (hkd : kN words i ≤ dN words i) (j : Nat)
    (hj : j < (qsOf words Wd i).length) :
    fvOf W words claims pf E Wd i j
      = virtOf W words claims pf E maskW i (g i) ((qsOf words Wd i).getD j 0) := by
  obtain ⟨hval, hmask⟩ := hopen j hj
  have hleaf : sl (openedOf W words pf i (qsOf words Wd i).length) (j * 2 ^ kN words i) (2 ^ kN words i)
      = (List.range (2 ^ (rsOf words E i).length)).map fun s =>
          g i ((qsOf words Wd i).getD j 0 + s * 2 ^ (dN words i - (rsOf words E i).length)) := by
    rw [rsOf_len]
    have hle : j * 2 ^ kN words i + 2 ^ kN words i ≤ (openedOf W words pf i (qsOf words Wd i).length).length := by
      simp only [openedOf, List.length_map, List.length_range]
      have : (j + 1) * 2 ^ kN words i ≤ (qsOf words Wd i).length * 2 ^ kN words i :=
        Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    apply List.ext_getElem
    · rw [sl_length _ _ _ hle]; simp
    · intro s h1 h2
      rw [sl_length _ _ _ hle] at h1
      have hg := sl_getD (openedOf W words pf i (qsOf words Wd i).length) (j * 2 ^ kN words i) (2 ^ kN words i)
        s zero h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [sl_length _ _ _ hle]; exact h1),
        Option.getD_some] at hg
      rw [hg]
      simp only [List.getElem_map, List.getElem_range]
      rw [hval s h1]
      unfold openedOf
      have hlt : j * 2 ^ kN words i + s < (qsOf words Wd i).length * 2 ^ kN words i := by
        have h3 := hle
        simp only [openedOf, List.length_map, List.length_range] at h3
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      rfl
  have hfold := foldLeaf_fiber ((qsOf words Wd i).getD j 0) (rsOf words E i)
    (genN W words claims pf (dN words i)) (dN words i) (g i) (by rw [rsOf_len]; exact hkd)
  unfold fvOf virtOf fiberVal
  rw [hleaf]
  rw [rsOf_len] at hfold ⊢
  by_cases hm : maskN words i = 1
  · simp only [hm, ↓reduceIte]
    rw [hfold, hmask hm]
    rfl
  · simp only [hm, ↓reduceIte]
    rw [hfold]
    rfl

/-- The caller's success is derived from execution. The authentication contract therefore
applies to a real list of the right length, and the read at index `j` is in bounds. -/
theorem checkedFiber_eq_virt (g : Nat → Nat → F) (maskW : Nat → F) (i : Nat)
    (hseen : OpenEvidence W words claims pf E Wd i)
    (hopen : OpensChecked W words claims pf E Wd (g i) maskW i)
    (hkd : kN words i ≤ dN words i) (j : Nat) (hj : j < (qsOf words Wd i).length) :
    checkedFiber W words claims pf E Wd i j
      = virtOf W words claims pf E maskW i (g i) ((qsOf words Wd i).getD j 0) := by
  unfold OpenEvidence at hseen
  unfold OpensChecked at hopen
  unfold checkedFiber
  by_cases hc : custom (V W words claims pf) (UInt64.ofNat i) = true
  · rw [ite_eq_left hc] at hseen hopen ⊢
    obtain ⟨vs, hv, hn⟩ := hseen
    have hv' := hopen vs hv hn
    rw [returnedFolds, hv]
    dsimp only
    rw [hv', getD_lt _ _ _ (by rw [List.length_map]; exact hj), List.getElem_map, getD_lt _ _ _ hj]
  · rw [ite_eq_right hc] at hopen ⊢
    exact fvOf_eq_virt W words claims pf E Wd g maskW i hopen hkd j hj

/-! ## The protocol's state, one round at a time -/

theorem map_getD_range {α β : Type} (l : List α) (z : α) (f : α → β) :
    (List.range l.length).map (fun j => f (l.getD j z)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

theorem flat_rs_len (n : Nat) : ((List.range n).flatMap (rsOf words E)).length = offN words n := by
  unfold offN
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  exact rsOf_len words E i

theorem flat_rs_succ (n : Nat) :
    (List.range (n + 1)).flatMap (rsOf words E) = (List.range n).flatMap (rsOf words E) ++ rsOf words E n := by
  rw [List.range_succ, List.flatMap_append]; simp

/-- **What holds of the protocol's state after `n` rounds**, with `σ` the code's claim and `wacc`
its weights' sum: every check so far held, the claim is `σ`, the weighted sum of the final
polynomial under the terms so far is `wacc`, and the challenges are the rounds'; before the last
round the state is a state between rounds on round `n`'s word, and after it the final polynomial
is recorded. -/
structure RoundsInv (g : Nat → Nat → F) (maskW : Nat → F) (n : Nat) (σ wacc : F) : Prop where
  ok : (stR W words claims pf E Wd g maskW n).ok = true
  sigma : (stR W words claims pf E Wd g maskW n).sigma = σ
  wsum : Whir.wsum (fV words) (stR W words claims pf E Wd g maskW n).terms (rAllOf words E) (finOf W words pf)
    = wacc
  rAll : (stR W words claims pf E Wd g maskW n).rAll = (List.range n).flatMap (rsOf words E)
  mid : n < nR words →
    stR W words claims pf E Wd g maskW n
      = midState true (stR W words claims pf E Wd g maskW n).terms σ ((List.range n).flatMap (rsOf words E))
          (g n) (stR W words claims pf E Wd g maskW n).next []
  fin : n = nR words → (stR W words claims pf E Wd g maskW n).final = finOf W words pf

/-- **A round before the last advances the invariant**: from the code's new claim and weights'
sum, given as `roundCheck_model` states them. -/
theorem inv_next (g : Nat → Nat → F) (maskW : Nat → F) (n : Nat)
    (hseen : OpenEvidence W words claims pf E Wd n)
    (hopen : OpensChecked W words claims pf E Wd (g n) maskW n) (hn : n + 1 < nR words) (hkd : kN words n ≤ dN words n) (σ wacc σ' w' : F)
    (hinv : RoundsInv W words claims pf E Wd g maskW n σ wacc)
    (hpw : pwOf words Wd n = 0)
    (hσ : σ' = add (sigmaAfter W words pf E n σ)
      (Whir.combine (gammaOf words E n) (gammaOf words E n)
        (oodAnsOf W words pf n ++ (List.range (qsOf words Wd n).length).map (checkedFiber W words claims pf E Wd n))))
    (hw' : w' = add wacc
      (Whir.wsum (fV words)
        (Whir.mkTerms (gammaOf words E n) (gammaOf words E n) (offN words (n + 1)) (ptsOf W words claims pf E Wd n))
        (rAllOf words E) (finOf W words pf))) :
    RoundsInv W words claims pf E Wd g maskW (n + 1) σ' w' := by
  have hst := stR_succ W words claims pf E Wd g maskW n
  rw [hinv.mid (by omega), vrun_round_next W words claims pf E Wd maskW g n hn] at hst
  have hfv : (List.range (qsOf words Wd n).length).map (checkedFiber W words claims pf E Wd n)
      = (qsOf words Wd n).map (virtOf W words claims pf E maskW n (g n)) := by
    rw [← map_getD_range (qsOf words Wd n) 0 (virtOf W words claims pf E maskW n (g n))]
    apply List.map_congr_left
    intro j hj
    exact checkedFiber_eq_virt W words claims pf E Wd g maskW n hseen hopen hkd j (List.mem_range.mp hj)
  have hlen : ((List.range n).flatMap (rsOf words E) ++ rsOf words E n).length = offN words (n + 1) := by
    rw [← flat_rs_succ, flat_rs_len]
  rw [hlen] at hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; simp [midState, hpw]
  · rw [hst, hσ, hfv]; rfl
  · rw [hst]
    show Whir.wsum (fV words) (_ ++ _) _ _ = w'
    rw [Whir.wsum_append, hinv.wsum, hw']
    rfl
  · rw [hst, flat_rs_succ]; rfl
  · intro _
    rw [hst, hσ, hfv, flat_rs_succ]
    simp [midState, hpw]
  · intro h; omega

/-- **The last round completes the invariant**, when every opened fiber of the round's word has
the final polynomial's value at the fiber's point. -/
theorem inv_last_virt (g : Nat → Nat → F) (maskW : Nat → F)
    (n : Nat) (hn : n + 1 = nR words) (σ wacc σ' w' : F)
    (hinv : RoundsInv W words claims pf E Wd g maskW n σ wacc)
    (hpw : pwOf words Wd n = 0)
    (hσ : σ' = sigmaAfter W words pf E n σ) (hw' : w' = wacc)
    (hvirt : ∀ j, j < (qsOf words Wd n).length →
      virtOf W words claims pf E maskW n (g n) ((qsOf words Wd n).getD j 0)
        = UniPoly.evalCoeffs (finOf W words pf)
            ((paramsW W words claims pf).fiberPoint n ((qsOf words Wd n).getD j 0))) :
    RoundsInv W words claims pf E Wd g maskW (n + 1) σ' w' := by
  have hst := stR_succ W words claims pf E Wd g maskW n
  rw [hinv.mid (by omega), vrun_round_last W words claims pf E Wd maskW g n hn] at hst
  have hall : ((qsOf words Wd n).all fun q =>
      decide (virtOf W words claims pf E maskW n (g n) q
        = UniPoly.evalCoeffs (finOf W words pf) ((paramsW W words claims pf).fiberPoint n q))) = true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have e : (qsOf words Wd n)[j] = (qsOf words Wd n).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [e, decide_eq_true_eq]
    exact hvirt j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; simp [midState, hpw, hall]
  · rw [hst, hσ]; rfl
  · rw [hst, hw']; exact hinv.wsum
  · rw [hst, flat_rs_succ]; rfl
  · intro h; omega
  · intro _; rw [hst]; rfl

/-- **The last round completes the invariant**, for leaves opened whole. -/
theorem inv_last (g : Nat → Nat → F) (maskW : Nat → F) (n : Nat)
    (hseen : OpenEvidence W words claims pf E Wd n)
    (hopen : OpensChecked W words claims pf E Wd (g n) maskW n) (hn : n + 1 = nR words) (hkd : kN words n ≤ dN words n) (σ wacc σ' w' : F)
    (hinv : RoundsInv W words claims pf E Wd g maskW n σ wacc)
    (hpw : pwOf words Wd n = 0)
    (hσ : σ' = sigmaAfter W words pf E n σ) (hw' : w' = wacc)
    (hfin : ∀ j, j < (qsOf words Wd n).length →
      checkedFiber W words claims pf E Wd n j
        = UniPoly.evalCoeffs (finOf W words pf)
            ((paramsW W words claims pf).fiberPoint n ((qsOf words Wd n).getD j 0))) :
    RoundsInv W words claims pf E Wd g maskW (n + 1) σ' w' :=
  inv_last_virt W words claims pf E Wd g maskW n hn σ wacc σ' w' hinv hpw hσ hw' fun j hj => by
    rw [← checkedFiber_eq_virt W words claims pf E Wd g maskW n hseen hopen hkd j hj]
    exact hfin j hj

/-- **A recovered leaf folds to the final polynomial's value.** In a round after the first, when
the round's word has the recovered leaves on its opened fibers, every opened fiber's value is the
final polynomial at the fiber's point: the leaf was solved for exactly that, and the fold's weights
add up to one, so one of them is not zero. -/
theorem virt_cmp (h2 : (add one one : F) ≠ zero) (g : Nat → Nat → F) (maskW : Nat → F) (i : Nat)
    (hopen : OpensCmp W words claims pf E Wd (g i) i) (hi0 : i ≠ 0)
    (hkd : kN words i ≤ dN words i) (j : Nat) (hj : j < (qsOf words Wd i).length) :
    virtOf W words claims pf E maskW i (g i) ((qsOf words Wd i).getD j 0)
      = UniPoly.evalCoeffs (finOf W words pf)
          ((paramsW W words claims pf).fiberPoint i ((qsOf words Wd i).getD j 0)) := by
  have hm : ¬ maskN words i = 1 := by
    unfold maskN
    simp [hi0]
  have hk : (rsOf words E i).length = kN words i := rsOf_len words E i
  have hL : (recoveredOf W words claims pf E Wd i j).length = 2 ^ (rsOf words E i).length := by
    unfold recoveredOf
    rw [recoverL_length, foldWts_length]
  have hleaf : ((List.range (2 ^ kN words i)).map fun s =>
      g i ((qsOf words Wd i).getD j 0 + s * 2 ^ (dN words i - kN words i)))
      = recoveredOf W words claims pf E Wd i j := by
    apply List.ext_getElem
    · rw [hL, hk]; simp
    · intro s h1 h2'
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hopen j hj s h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
  have hfold := foldLeaf_fiber ((qsOf words Wd i).getD j 0) (rsOf words E i)
    (genN W words claims pf (dN words i)) (dN words i) (g i) (by rw [hk]; exact hkd)
  rw [hk] at hfold
  rw [hleaf, foldLeaf_wdot _ _ _ _ hL] at hfold
  have hrec : wdot
      (foldWts (rsOf words E i)
        (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) ((qsOf words Wd i).getD j 0)))
        (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) (2 ^ (dN words i - kN words i)))))
      (recoveredOf W words claims pf E Wd i j)
      = UniPoly.evalCoeffs (finOf W words pf)
          ((paramsW W words claims pf).fiberPoint i ((qsOf words Wd i).getD j 0)) := by
    unfold recoveredOf
    apply wdot_recoverL
    rw [foldWts_length, foldWts_sum h2]
    exact fun h => LawfulIntegralDomain.zero_ne_one h.symm
  have h3 := (List.cons.inj hfold).1
  unfold virtOf
  simp only [hm, ↓reduceIte]
  rw [← h3]
  exact hrec

/-! ## The code's checks -/

/-- The code's check of the claims is the protocol's. -/
theorem claimsOk_proto (hcl : claimsOk (V W words claims pf) = true) (hK : claims.length < 2 ^ 64)
    (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64) (f0 maskW : Nat → F) :
    Whir.claimsOk (paramsW W words claims pf) ⟨f0, maskW, claims⟩ = true := by
  have hlen := sums_claims_len W words claims pf hcl hK hpt
  unfold claimsOk at hcl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl
  obtain ⟨⟨h1, h2⟩, _⟩ := hcl
  have hKn : (Ops.claim (V W words claims pf) 0 0).toNat = claims.length :=
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hK)
  have h1' := UInt64.le_iff_toNat_le.1 h1
  have h2' := UInt64.le_iff_toNat_le.1 h2
  rw [hKn] at h1' h2'
  unfold Whir.claimsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨h1', h2'⟩, ?_⟩
  intro cl hcl'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl'
  exact hlen j hj

theorem pushed_one_len {t t' : Tok F Dg S} {h : F} (p : Pushed t t' [h]) : t'.s.length = t.s.length + 1 := by
  rw [p.s, List.length_append]; rfl

/-- `claimTerms` that ends live started live, with room for its first three entries. -/
theorem claimTerms_live (c0 ra fb : UInt64) (t : Tok F Dg S)
    (hl : (claimTerms (H := V W words claims pf) c0 ra fb t).err = 0) : t.err = 0 ∧ t.s.length + 3 < cap := by
  unfold claimTerms at hl
  dsimp only at hl
  have h1 := forN_live _ (fun j t0 h => sums_powTerm_live W words claims pf _ _ _ _ _ _ _ h) _ _ _ hl
  have h2 := forN_live _ (fun i t0 h =>
    forN_live _ (fun j t h' => (pushM_live h').1) _ _ _
      (sums_termW_live W words claims pf _ _ _ _ _ (sums_accum_live W words claims pf _ _ _ _ h)).1) _ _ _ h1
  obtain ⟨p3, e3, cap3⟩ := pushM_pushed h2
  obtain ⟨p2, e2, _⟩ := pushM_pushed e3
  obtain ⟨p1, e1, _⟩ := pushM_pushed e2
  refine ⟨e1, ?_⟩
  have l2 : (Ops.push (Ops.push t (Ops.one : V W words claims pf)) (Ops.zero : V W words claims pf)).s.length
      = (Ops.push t (Ops.one : V W words claims pf)).s.length + 1 := pushed_one_len p2
  have l1 : (Ops.push t (Ops.one : V W words claims pf)).s.length = t.s.length + 1 := pushed_one_len p1
  have c3 : (Ops.push (Ops.push t (Ops.one : V W words claims pf)) (Ops.zero : V W words claims pf)).s.length + 1
      < cap := by
    have h := cap3
    rw [pushed_one_len p3] at h
    exact h
  omega

/-- The rounds' checks, each skipped once the evaluation is refused. -/
def roundsTok (c0 w0 ra fb n : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  forN (fun i t => if dead (H := V W words claims pf) t then t
    else roundCheck (H := V W words claims pf) c0 w0 ra fb i t) 0 n t

/-- The token holds, after `pre`, the drawn elements, the sum-check challenges and the final
coefficients, and ends with the claim and the weights' sum; its words hold the drawn words after
`wpre`, fewer than `cap` in all, with a digest beside each. -/
def Laid (pre : List F) (wpre : List UInt64) (t : Tok F Dg S) (σ wacc : F) : Prop :=
  ∃ (xs : List F) (ys : List UInt64),
    t.s = pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs ++ [σ, wacc]
    ∧ t.ws = wpre ++ Wd ++ ys ∧ t.ws.length < cap ∧ t.ds.length = t.ws.length

theorem dead_iff (t : Tok F Dg S) : dead (H := V W words claims pf) t = true ↔ t.err ≠ 0 := by
  show (t.err != 0) = true ↔ _
  simp

theorem roundsTok_zero (c0 w0 ra fb : UInt64) (t : Tok F Dg S) :
    roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat 0) t = t := by
  unfold roundsTok
  rw [forN]
  simp

theorem roundsTok_succ (c0 w0 ra fb : UInt64) (t : Tok F Dg S) (n : Nat) (hn : n < 64) :
    roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat (n + 1)) t
      = (if dead (H := V W words claims pf) (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t)
          then roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t
          else roundCheck (H := V W words claims pf) c0 w0 ra fb (0 + UInt64.ofNat n)
            (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t)) := by
  have hk : (UInt64.ofNat (n + 1)).toNat = n + 1 :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  unfold roundsTok
  rw [forN_snoc _ 0 (UInt64.ofNat (n + 1)) t n hk]

/-- The rounds' checks that end live started live. -/
theorem roundsTok_live (c0 w0 ra fb : UInt64) (t : Tok F Dg S) : ∀ n, n ≤ 54 →
    (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t).err = 0 → t.err = 0
  | 0, _, h => by rw [roundsTok_zero] at h; exact h
  | n + 1, hn, h => by
    rw [roundsTok_succ W words claims pf c0 w0 ra fb t n (by omega)] at h
    by_cases hd : dead (H := V W words claims pf) (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t) = true
    · rw [ite_eq_left hd] at h
      exact absurd h ((dead_iff W words claims pf _).mp hd)
    · exact roundsTok_live c0 w0 ra fb t n (by omega)
        (Classical.byContradiction fun h' => hd ((dead_iff W words claims pf _).mpr h'))

/-- **The rounds keep the invariant.** -/
theorem rounds_inv (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true) (h2 : (add one one : F) ≠ zero)
    (c0 w0 ra fb : UInt64) (pre : List F) (wpre : List UInt64)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hc0 : c0.toNat = pre.length) (hw0 : w0.toNat = wpre.length)
    (hra : ra.toNat = pre.length + E.length)
    (hfb : fb.toNat = pre.length + E.length + (rAllOf words E).length)
    (t3 : Tok F Dg S) (σ0 w0' : F) (hlaid : Laid W words pf E Wd pre wpre t3 σ0 w0')
    (hinv0 : ∀ g maskW, OpensTo W words claims pf E Wd g maskW → RoundsInv W words claims pf E Wd g maskW 0 σ0 w0') :
    ∀ n, n ≤ nR words →
      (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t3).err = 0 →
      ∃ σ wacc, Laid W words pf E Wd pre wpre (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t3) σ wacc
        ∧ (1 ≤ n → (roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t3).s.length < cap)
        ∧ (∀ i, i < n → wholeB W words claims pf i = true →
            OpenEvidence W words claims pf E Wd i)
        ∧ (∀ i, i < n → wholeB W words claims pf i = false →
            CmpBindsAt W words claims pf E Wd (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0)
              (qsOf words Wd i).length)
        ∧ ∀ g maskW, OpensTo W words claims pf E Wd g maskW → RoundsInv W words claims pf E Wd g maskW n σ wacc := by
  obtain ⟨_, hr54, _, _, _, _, _, _, _, _, hrd, _⟩ := wordsOk_nat W words claims pf hw
  intro n
  induction n with
  | zero =>
    intro _ _
    rw [roundsTok_zero]
    exact ⟨σ0, w0', hlaid, fun h => absurd h (by omega), fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), hinv0⟩
  | succ n ih =>
    intro hn hl
    rw [roundsTok_succ W words claims pf c0 w0 ra fb t3 n (by omega)] at hl ⊢
    generalize roundsTok W words claims pf c0 w0 ra fb (UInt64.ofNat n) t3 = tn at hl ih ⊢
    by_cases hd : dead (H := V W words claims pf) tn = true
    · rw [ite_eq_left hd] at hl
      exact absurd hl ((dead_iff W words claims pf tn).mp hd)
    · rw [ite_eq_right hd] at hl ⊢
      have htl : tn.err = 0 := Classical.byContradiction fun h => hd ((dead_iff W words claims pf tn).mpr h)
      obtain ⟨σ, wacc, ⟨xs, ys, hs, hws, hwc, hda⟩, _, hob, hcbs, hinv⟩ := ih (by omega) htl
      have hin : ((0 : UInt64) + UInt64.ofNat n).toNat = n := toNat_zero_add_ofNat n (by omega)
      have hkd := (hrd n (by omega)).2.1
      by_cases hwb : wholeB W words claims pf n = true
      · -- leaves opened whole
        have hwhole : ((0 : UInt64) + UInt64.ofNat n).toNat + 1 < nR words ∨ (0 : UInt64) + UInt64.ofNat n = 0
            ∨ compressed (V W words claims pf) = false := by
          unfold wholeB at hwb
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwb
          rcases hwb with (h | h) | h
          · exact Or.inl (by rw [hin]; exact h)
          · subst h; exact Or.inr (Or.inl (by simp))
          · exact Or.inr (Or.inr h)
        obtain ⟨_, hpw, hbd, xs', σ', w', ys', hs', hws', hwc', hsc', hbr⟩ :=
          rnd_roundCheck W words claims pf E Wd hW hw c0 w0 ra fb (0 + UInt64.ofNat n) tn pre xs wpre ys σ wacc
            hE hWd hs hws hwc hc0 hw0 hra hfb (by rw [hin]; omega) hwhole hl
        rw [hin] at hpw hbr
        obtain ⟨hob1, hda'⟩ := hbd hda
        rw [hin] at hob1
        rw [hs, List.append_assoc _ xs [σ, wacc], List.append_assoc _ (xs ++ [σ, wacc]) xs'] at hs'
        rw [hws, List.append_assoc] at hws'
        refine ⟨σ', w', ⟨_, _, hs', hws', hwc', hda'⟩, fun _ => hsc', fun i hi hwi => ?_, fun i hi hwi => ?_,
          fun g maskW hopen => ?_⟩
        · by_cases hin' : i < n
          · exact hob i hin' hwi
          · have : i = n := by omega
            subst this
            exact hob1
        · by_cases hin' : i < n
          · exact hcbs i hin' hwi
          · have : i = n := by omega
            subst this
            rw [hwb] at hwi
            exact absurd hwi (by decide)
        have hopen' : OpensChecked W words claims pf E Wd (g n) maskW n := by
          have h := hopen n (by omega)
          rw [ite_eq_left hwb] at h
          exact h
        by_cases hlast : n + 1 < nR words
        · rw [ite_eq_left hlast] at hbr
          exact inv_next W words claims pf E Wd g maskW n hob1 hopen' hlast hkd σ wacc σ' w' (hinv g maskW hopen) hpw
            hbr.1 hbr.2
        · rw [ite_eq_right hlast] at hbr
          exact inv_last W words claims pf E Wd g maskW n hob1 hopen' (by omega) hkd σ wacc σ' w' (hinv g maskW hopen) hpw
            hbr.1 hbr.2.1 hbr.2.2
      · -- the last round's leaves sent without their pivot values
        have hnw : ¬ n + 1 < nR words ∧ n ≠ 0 ∧ compressed (V W words claims pf) = true := by
          unfold wholeB at hwb
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hwb
          exact ⟨hwb.1.1, hwb.1.2, by simpa using hwb.2⟩
        have hi0 : (0 : UInt64) + UInt64.ofNat n ≠ 0 := by
          intro h
          have h' := congrArg UInt64.toNat h
          rw [hin] at h'
          exact hnw.2.1 h'
        obtain ⟨hpw, xs', ys', hs', hws', hwc', hsc', hda'⟩ :=
          rnd_roundCheck_cmp W words claims pf E Wd hW hw c0 w0 ra fb (0 + UInt64.ofNat n) tn pre xs wpre ys σ wacc
            hE hWd hs hws hwc hc0 hw0 hra hfb (by rw [hin]; omega) (by rw [hin]; exact hnw.1) hi0 hnw.2.2 hl
        rw [hin] at hpw hs'
        obtain ⟨hcb1, hda''⟩ := hda' hda
        rw [UInt64.zero_add, mrk_ofNat_toNat n (by omega)] at hcb1
        rw [hs, List.append_assoc _ xs [σ, wacc], List.append_assoc _ (xs ++ [σ, wacc]) xs'] at hs'
        rw [hws, List.append_assoc] at hws'
        refine ⟨_, _, ⟨_, _, hs', hws', hwc', hda''⟩, fun _ => hsc', fun i hi hwi => ?_, fun i hi hwi => ?_,
          fun g maskW hopen => ?_⟩
        · by_cases hin' : i < n
          · exact hob i hin' hwi
          · have : i = n := by omega
            subst this
            exact absurd hwi hwb
        · by_cases hin' : i < n
          · exact hcbs i hin' hwi
          · have : i = n := by omega
            subst this
            exact hcb1
        have hopen' : OpensCmp W words claims pf E Wd (g n) n := by
          have h := hopen n (by omega)
          rw [ite_eq_right hwb] at h
          exact h
        exact inv_last_virt W words claims pf E Wd g maskW n (by omega) σ wacc _ _ (hinv g maskW hopen) hpw rfl rfl
          (fun j hj => virt_cmp W words claims pf E Wd h2 g maskW n hopen' hnw.2.1 hkd j hj)

theorem sl_full {α : Type} (l : List α) : sl l 0 l.length = l := by simp [sl]

theorem ofNat_toNat_len (n : Nat) (h : n < cap) : (UInt64.ofNat n).toNat = n := by
  have hc : cap < 2 ^ 33 := by decide
  exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The tokens `checks` goes through: after the challenges' copy, the final coefficients' copy,
the claims' combination, and the rounds. -/
def chk1 (c0 : UInt64) (tc : Tok F Dg S) : Tok F Dg S :=
  forN (fun i t => forN (fun j t => Ops.push t (Ops.get (H := V W words claims pf) t
    (cbOf (V W words claims pf) c0 i + j))) 0 (kOf (V W words claims pf) i) t) 0 (nRounds (V W words claims pf)) tc

def chk2 (c0 : UInt64) (tc : Tok F Dg S) : Tok F Dg S :=
  forN (fun j t => Ops.push t (Ops.pext (H := V W words claims pf) 1 0 j)) 0 (finalDim (V W words claims pf))
    (chk1 W words claims pf c0 tc)

def chk3 (c0 : UInt64) (tc : Tok F Dg S) : Tok F Dg S :=
  claimTerms (H := V W words claims pf) c0 (Ops.len (H := V W words claims pf) tc)
    (Ops.len (H := V W words claims pf) (chk1 W words claims pf c0 tc)) (chk2 W words claims pf c0 tc)

def chk4 (c0 w0 : UInt64) (tc : Tok F Dg S) : Tok F Dg S :=
  roundsTok W words claims pf c0 w0 (Ops.len (H := V W words claims pf) tc)
    (Ops.len (H := V W words claims pf) (chk1 W words claims pf c0 tc)) (nRounds (V W words claims pf))
    (chk3 W words claims pf c0 tc)

/-- `checks` that ends live: the proof's lengths are the schedule's, the rounds end live, and the
last two scratch entries (the weights' sum and the claim) are equal. -/
theorem checks_unfold (c0 w0 : UInt64) (tc : Tok F Dg S)
    (hl : (checks (H := V W words claims pf) c0 w0 tc).err = 0) :
    (chk4 W words claims pf c0 w0 tc).err = 0
      ∧ shapeOk (V W words claims pf) = true
      ∧ toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1)
          = toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2) := by
  unfold checks at hl
  have hsh : shapeOk (V W words claims pf) = true := by
    cases h : shapeOk (V W words claims pf)
    · simp only [h, Bool.not_false, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
  have hl' : (if dead (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) then chk4 W words claims pf c0 w0 tc
      else if (Ops.isZero (Ops.sub (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1)
          (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2)) == 1) = true
        then chk4 W words claims pf c0 w0 tc
        else Ops.fail (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) eFinalClaim).err = 0 := hl
  by_cases hd : dead (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) = true
  · rw [ite_eq_left hd] at hl'
    exact absurd hl' ((dead_iff W words claims pf _).mp hd)
  · rw [ite_eq_right hd] at hl'
    by_cases hz : (Ops.isZero (Ops.sub (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1)
        (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2)) == 1) = true
    · rw [ite_eq_left hz] at hl'
      refine ⟨hl', hsh, ?_⟩
      have hz1 : Ops.isZero (Ops.sub (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1)
          (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2)) = (1 : UInt64) := by
        simpa using hz
      have hz' : (if sub (toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1))
          (toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2)) = (zero : F)
          then (1 : UInt64) else 0) = 1 := hz1
      by_cases he : sub (toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 1))
          (toF (top (H := V W words claims pf) (chk4 W words claims pf c0 w0 tc) 2)) = (zero : F)
      · exact LawfulCommRing.eq_of_sub_eq_zero he
      · rw [ite_eq_right he] at hz'; exact absurd hz' (by decide)
    · rw [ite_eq_right hz] at hl'
      exact absurd hl' (failM_dead _ _)

theorem nRounds_ofNat : nRounds (V W words claims pf) = UInt64.ofNat (nR words) := by
  rw [← nRounds_nat W words claims pf]; exact (UInt64.ofNat_toNat).symm

/-- `checks` that ends live started live. -/
theorem checks_live (hw : wordsOk (V W words claims pf) = true) (c0 w0 : UInt64) (tc : Tok F Dg S)
    (hl : (checks (H := V W words claims pf) c0 w0 tc).err = 0) : tc.err = 0 := by
  obtain ⟨_, hr54, _⟩ := wordsOk_nat W words claims pf hw
  have h4 := (checks_unfold W words claims pf c0 w0 tc hl).1
  unfold chk4 at h4
  rw [nRounds_ofNat] at h4
  have h3 := roundsTok_live W words claims pf _ _ _ _ _ (nR words) hr54 h4
  have h2 := (claimTerms_live W words claims pf _ _ _ _ h3).1
  have h1 := forN_live _ (fun j t h' => (pushM_live h').1) _ _ _ h2
  exact forN_live _ (fun i t h => forN_live _ (fun j t h' => (pushM_live h').1) _ _ _ h) _ _ _ h1

/-- **The checks of an opening accept only what the protocol's verifier accepts.** On a token that
holds the drawn elements `E` after `pre` and the drawn words `Wd` after `wpre`: when `checks` ends
live, the protocol's verifier accepts the run the data names, for every choice of round words that
the openings are values of. -/
theorem checks_accepts (hW : EmbHom W)
    (hw : wordsOk (V W words claims pf) = true) (hcl : claimsOk (V W words claims pf) = true)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (h2 : (add one one : F) ≠ zero)
    (tc : Tok F Dg S) (pre : List F) (wpre : List UInt64)
    (hs : tc.s = pre ++ E) (hws : tc.ws = wpre ++ Wd) (hscap : pre.length < cap) (hwcap : tc.ws.length < cap)
    (hds : tc.ds.length = tc.ws.length)
    (hE : E.length = od0 words + 1 + ((List.range (nR words)).map (coinsN words)).sum)
    (hWd : Wd.length = ((List.range (nR words)).map fun j => grindsN words + tN words j).sum)
    (hl : (checks (H := V W words claims pf) (UInt64.ofNat pre.length) (UInt64.ofNat wpre.length) tc).err = 0) :
    (∀ i, i < nR words → wholeB W words claims pf i = true →
      OpenEvidence W words claims pf E Wd i)
    ∧ (∀ i, i < nR words → wholeB W words claims pf i = false →
      CmpBindsAt W words claims pf E Wd (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0) (qsOf words Wd i).length)
    ∧ ∀ (g : Nat → Nat → F) (maskW : Nat → F), OpensTo W words claims pf E Wd g maskW →
      Whir.whirVerifyAt (paramsW W words claims pf) ⟨g 0, maskW, claims⟩ (trOf W words pf E Wd g) = true := by
  obtain ⟨hr1, hr54, hnm, hm64, hfv16, hfd1, _, _, hod, _, hrd, hoff⟩ := wordsOk_nat W words claims pf hw
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨h4l, _, h4e⟩ := checks_unfold W words claims pf _ _ tc hl
  unfold chk4 at h4l h4e
  rw [nRounds_ofNat] at h4l h4e
  have hc0 : (UInt64.ofNat pre.length).toNat = pre.length := ofNat_toNat_len _ hscap
  have hwl : wpre.length < cap := by
    have h := congrArg List.length hws
    rw [List.length_append] at h
    omega
  have hw0 : (UInt64.ofNat wpre.length).toNat = wpre.length := ofNat_toNat_len _ hwl
  -- the tokens before the rounds are live
  have h3l := roundsTok_live W words claims pf _ _ _ _ _ (nR words) hr54 h4l
  obtain ⟨h2l, h2c⟩ := claimTerms_live W words claims pf _ _ _ _ h3l
  obtain ⟨hp2, h1l⟩ := finalCopy_pushed W words claims pf (chk1 W words claims pf (UInt64.ofNat pre.length) tc) h2l
  obtain ⟨hp1, _⟩ := sumcheckCopy_pushed W words claims pf hw (UInt64.ofNat pre.length) tc
    (by rw [hc0, hs, List.length_append]; omega) h1l
  have hR : ((List.range (nR words)).flatMap fun i =>
      sl tc.s (cbN words (UInt64.ofNat pre.length).toNat i) (kN words i)) = rAllOf words E := by
    unfold rAllOf
    apply flatMap_congr'
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [hc0, rnd_cbN, hs, rnd_sl_shift]
    have hfit := rnd_E_fit words E hE i hi'
    unfold coinsN at hfit
    exact (lay_map_getD_sl E zero (eb words i) (kN words i) (by omega)).symm
  rw [hR] at hp1
  have hrl : (rAllOf words E).length = mV words - fV words := by rw [rnd_rAll_length]; omega
  have hfl : (finOf W words pf).length = fD words := rnd_fin_length W words pf
  have hs1 : (chk1 W words claims pf (UInt64.ofNat pre.length) tc).s = pre ++ E ++ rAllOf words E := by
    have h := hp1.s; rw [hs] at h; exact h
  have hs2 : (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s
      = pre ++ E ++ rAllOf words E ++ finOf W words pf := by
    have h := hp2.s; rw [hs1] at h; exact h
  have hl2 := congrArg List.length hs2
  simp only [List.length_append] at hl2
  have hra : (Ops.len (H := V W words claims pf) tc).toNat = pre.length + E.length := by
    show (UInt64.ofNat tc.s.length).toNat = _
    rw [hs, List.length_append]
    exact ofNat_toNat_len _ (by omega)
  have hfb : (Ops.len (H := V W words claims pf) (chk1 W words claims pf (UInt64.ofNat pre.length) tc)).toNat
      = pre.length + E.length + (rAllOf words E).length := by
    show (UInt64.ofNat (chk1 W words claims pf (UInt64.ofNat pre.length) tc).s.length).toNat = _
    rw [hs1, List.length_append, List.length_append]
    exact ofNat_toNat_len _ (by omega)
  -- the claims' combination
  obtain ⟨xs, c, hp3, _⟩ := claimTerms_model W words claims pf hcl hK hpt hnm (by omega) hm64
    (UInt64.ofNat pre.length) _ _ (chk2 W words claims pf (UInt64.ofNat pre.length) tc)
    (by rw [hra]; omega) (by rw [hfb]; omega) (by rw [hc0]; omega) h3l
  have hγ : (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s.getD
      ((UInt64.ofNat pre.length).toNat + od0 words) zero = E.getD (od0 words) zero := by
    rw [hc0, hs2, List.append_assoc (pre ++ E), rnd_getD_mid pre E _ (od0 words) zero (by omega)]
  have hom : sl (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s (UInt64.ofNat pre.length).toNat (od0 words)
      = omegas0 words E := by
    rw [hc0, hs2, List.append_assoc (pre ++ E)]
    have h1 := rnd_sl_mid pre E (rAllOf words E ++ finOf W words pf) 0 (od0 words) (by omega)
    rw [Nat.add_zero] at h1
    rw [h1]
    have h2 := lay_map_getD_sl E zero 0 (od0 words) (by omega)
    simp only [Nat.zero_add] at h2
    exact h2.symm
  have hrs : sl (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s
      (Ops.len (H := V W words claims pf) tc).toNat (mV words - fV words) = rAllOf words E := by
    rw [hra, hs2, ← hrl]
    have h1 := rnd_sl_mid (pre ++ E) (rAllOf words E) (finOf W words pf) 0 (rAllOf words E).length (by omega)
    rw [Nat.add_zero, List.length_append] at h1
    rw [h1, sl_full]
  have hfs : sl (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s
      (Ops.len (H := V W words claims pf) (chk1 W words claims pf (UInt64.ofNat pre.length) tc)).toNat (fD words)
      = finOf W words pf := by
    rw [hfb, hs2, ← hfl]
    have h1 := sl_append_right (pre ++ E ++ rAllOf words E) (finOf W words pf)
    simp only [List.length_append] at h1
    exact h1
  rw [hγ, hom, hrs, hfs] at hp3
  have hlaid : Laid W words pf E Wd pre wpre (chk3 W words claims pf (UInt64.ofNat pre.length) tc)
      (Whir.combine one (E.getD (od0 words) zero)
        (claims.map (·.2) ++ (List.range (od0 words)).map fun j => pextM W pf 0 0 (UInt64.ofNat j)))
      (Whir.wsum (fV words)
        (Whir.mkTerms one (E.getD (od0 words) zero) 0
          (claims.map (fun cl => Whir.claimPoint (mV words) cl.1)
            ++ (omegas0 words E).map fun y => Whir.powPoint y (mV words)))
        (rAllOf words E) (finOf W words pf)) := by
    have hws1 : (chk1 W words claims pf (UInt64.ofNat pre.length) tc).ws = tc.ws := hp1.ws
    have hws2 : (chk2 W words claims pf (UInt64.ofNat pre.length) tc).ws
        = (chk1 W words claims pf (UInt64.ofNat pre.length) tc).ws := hp2.ws
    have hws3 : (chk3 W words claims pf (UInt64.ofNat pre.length) tc).ws
        = (chk2 W words claims pf (UInt64.ofNat pre.length) tc).ws := hp3.ws
    have hs3 : (chk3 W words claims pf (UInt64.ofNat pre.length) tc).s
        = (chk2 W words claims pf (UInt64.ofNat pre.length) tc).s ++ (xs ++ [c, _, _]) := hp3.s
    refine ⟨xs ++ [c], [], ?_, ?_, ?_, ?_⟩
    · rw [hs3, hs2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · rw [hws3, hws2, hws1, hws, List.append_nil]
    · rw [hws3, hws2, hws1]
      exact hwcap
    · have e3 : (chk3 W words claims pf (UInt64.ofNat pre.length) tc).ds
          = (chk2 W words claims pf (UInt64.ofNat pre.length) tc).ds := hp3.ds
      have e2 : (chk2 W words claims pf (UInt64.ofNat pre.length) tc).ds
          = (chk1 W words claims pf (UInt64.ofNat pre.length) tc).ds := hp2.ds
      have e1 : (chk1 W words claims pf (UInt64.ofNat pre.length) tc).ds = tc.ds := hp1.ds
      rw [e3, e2, e1, hws3, hws2, hws1]
      exact hds
  have hinv0 : ∀ g maskW, OpensTo W words claims pf E Wd g maskW →
      RoundsInv W words claims pf E Wd g maskW 0
        (Whir.combine one (E.getD (od0 words) zero)
          (claims.map (·.2) ++ (List.range (od0 words)).map fun j => pextM W pf 0 0 (UInt64.ofNat j)))
        (Whir.wsum (fV words)
          (Whir.mkTerms one (E.getD (od0 words) zero) 0
            (claims.map (fun cl => Whir.claimPoint (mV words) cl.1)
              ++ (omegas0 words E).map fun y => Whir.powPoint y (mV words)))
          (rAllOf words E) (finOf W words pf)) := by
    intro g maskW _
    have hst : stR W words claims pf E Wd g maskW 0
        = midState (Whir.claimsOk (paramsW W words claims pf) ⟨g 0, maskW, claims⟩)
            (Whir.mkTerms one (E.getD (od0 words) zero) 0
              (claims.map (fun cl => Whir.claimPoint (mV words) cl.1)
                ++ (omegas0 words E).map fun y => Whir.powPoint y (mV words)))
            (Whir.combine one (E.getD (od0 words) zero) (claims.map (·.2) ++ oodAns0 W words pf))
            [] (g 0) (fun _ => zero) [] := by
      unfold stR
      simp only [List.range_zero, List.foldl_nil]
      exact vrun_init W words claims pf E (g 0) maskW
    have hck := claimsOk_proto W words claims pf hcl hK hpt (g 0) maskW
    rw [hck] at hst
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst]; rfl
    · rw [hst]; rfl
    · rw [hst]; rfl
    · rw [hst]; rfl
    · intro _; rw [hst]; rfl
    · intro h; omega
  -- the rounds
  obtain ⟨σ, wacc, ⟨xs4, ys4, hs4, _, _, _⟩, hsc4, hbind, hcbind, hinv⟩ :=
    rounds_inv W words claims pf E Wd hW hw h2 (UInt64.ofNat pre.length) (UInt64.ofNat wpre.length)
      (Ops.len (H := V W words claims pf) tc)
      (Ops.len (H := V W words claims pf) (chk1 W words claims pf (UInt64.ofNat pre.length) tc)) pre wpre
      hE hWd hc0 hw0 hra hfb (chk3 W words claims pf (UInt64.ofNat pre.length) tc) _ _ hlaid hinv0
      (nR words) (Nat.le_refl _) h4l
  have ht1 := top_one W words claims pf _ (pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs4 ++ [σ]) wacc
    (by rw [hs4]; simp only [List.append_assoc, List.cons_append, List.nil_append]) (hsc4 hr1)
  have ht2 := rnd_top_two W words claims pf _ (pre ++ E ++ rAllOf words E ++ finOf W words pf ++ xs4) σ wacc
    hs4 (hsc4 hr1)
  rw [ht1, ht2] at h4e
  refine ⟨hbind, hcbind, fun g maskW hopen => ?_⟩
  -- the last check
  have inv := hinv g maskW hopen
  unfold Whir.whirVerifyAt
  rw [trOf_len, vrun_script, Bool.and_eq_true]
  refine ⟨decide_eq_true rfl, ?_⟩
  unfold Whir.finalOk
  rw [inv.ok, inv.rAll, inv.fin rfl, inv.sigma]
  have hmm : (paramsW W words claims pf).m - ((List.range (nR words)).flatMap (rsOf words E)).length = fV words := by
    rw [flat_rs_len]
    show mV words - offN words (nR words) = fV words
    omega
  rw [hmm]
  have hwsum := inv.wsum
  simp only [Bool.true_and, decide_eq_true_eq]
  rw [← h4e]
  exact hwsum

/-- **A live compiled run gives protocol acceptance.** Assume the four word-arithmetic
laws of `EmbHom`, odd characteristic, claims that fit and an initial token with room and paired
words and digests. The replay supplies `E` and `Wd`. For every choice of round words and mask
satisfying `OpensTo`, the protocol verifier `whirVerifyAt` accepts the proof's messages on these
coins and the given claims.

For a custom first opening, execution yields `CallbackSeen` on the actual queries and coins.
The caller's local `CallbackAuth` contract in `OpensTo` binds that output to the queried folds.
For each built-in opening, the opened leaves (`OpenBindsAt`) or the leaves with recovered
pivots (`CmpBindsAt`) bind to their root up to a collision among the named child pairs. -/
theorem verifyC_accepts (hW : EmbHom W)
    (hK : claims.length < 2 ^ 64) (hpt : ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (h2 : (add one one : F) ≠ zero)
    (t₀ : Tok F Dg S) (hscap : t₀.s.length < cap) (hdsc : t₀.ds.length = t₀.ws.length)
    (hwcap : t₀.ws.length + ((List.range (nR words)).map fun j => grindsN words + tN words j).sum < cap)
    (hl : (verifyC (H := V W words claims pf) t₀).err = 0) :
    ∃ (E : List F) (Wd : List UInt64),
      (coins (H := V W words claims pf) t₀).s = t₀.s ++ E
      ∧ (coins (H := V W words claims pf) t₀).ws = t₀.ws ++ Wd
      ∧ (∀ i, i < nR words → wholeB W words claims pf i = true →
          OpenEvidence W words claims pf E Wd i)
      ∧ (∀ i, i < nR words → wholeB W words claims pf i = false →
          CmpBindsAt W words claims pf E Wd (UInt64.ofNat i) (fun j => (qsOf words Wd i).getD j 0)
            (qsOf words Wd i).length)
      ∧ ∀ (g : Nat → Nat → F) (maskW : Nat → F), OpensTo W words claims pf E Wd g maskW →
          Whir.whirVerifyAt (paramsW W words claims pf) ⟨g 0, maskW, claims⟩ (trOf W words pf E Wd g) = true := by
  unfold verifyC at hl
  have hw : wordsOk (V W words claims pf) = true := by
    cases h : wordsOk (V W words claims pf)
    · simp only [h, Bool.not_false, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
  have hcl : claimsOk (V W words claims pf) = true := by
    cases h : claimsOk (V W words claims pf)
    · simp only [h, Bool.not_false, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
  have hod : (Ops.pword (V W words claims pf) 0 0 0 != WhirC.ood0 (V W words claims pf)) = false := by
    cases h : (Ops.pword (V W words claims pf) 0 0 0 != WhirC.ood0 (V W words claims pf))
    · rfl
    · simp only [h, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
  simp only [hod, Bool.false_eq_true, ↓reduceIte] at hl
  have hl' : (checks (H := V W words claims pf) (UInt64.ofNat t₀.s.length) (UInt64.ofNat t₀.ws.length)
      (coins (H := V W words claims pf) t₀)).err = 0 := hl
  have hcl2 := checks_live W words claims pf hw _ _ _ hl'
  obtain ⟨_, E, Wd, Zd, hs, hws, hdz, hzl, hE, hWd⟩ := coins_shape W words claims pf hw t₀ hcl2
  have hc := checks_accepts W words claims pf E Wd hW hw hcl hK hpt h2 _ t₀.s t₀.ws hs hws hscap
    (by rw [hws, List.length_append, hWd]; exact hwcap)
    (by rw [hdz, hws, List.length_append, List.length_append, hzl, hdsc]) hE hWd hl'
  exact ⟨E, Wd, hs, hws, hc.1, hc.2.1, hc.2.2⟩

end model

#assert_std_axioms fsqN_callback virtOf_callback
#assert_std_axioms checkedFiber_eq_virt callback_wrong_fold wordCaller_auth
#assert_std_axioms verifyC_accepts checks_accepts rounds_inv fvOf_eq_virt

end Dsig.Verifier.WhirCModel
