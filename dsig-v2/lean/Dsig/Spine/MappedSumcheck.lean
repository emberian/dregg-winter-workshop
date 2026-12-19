import Dsig.Piop.TwistSumcheck
import Dsig.Spine.IntMulSound
import Dsig.Spine.Stage
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.MappedSumcheck` — a sum-check over one ring whose challenges are drawn in another

`Dsig.Piop.Twist.sumcheck_flip_bound` counts the challenges of a sum-check over the ring the
sum-check computes in. A BitZ front computes its zero-check over `Z / q` while the transcript draws
elements of the challenge field (`GF(2^320)`), mapped to `Z / q` by `φ`
(`Dsig.Spine.IntMulBitzLift.phi`). This module is the same round-by-round count with the map in
between: the messages are polynomials over `Q`, the run evaluates them at `φ r`, and from a dead
state the challenges `r` of a duplicate-free list that make it live are those whose image is one of
the at most `degAt` points where the sent and the true round polynomials agree. A bound `F` on how
many listed challenges map into any list of `B` residues (`hfib`, `F * B.length`) turns that into
`F * degAt` flips.

* `scRunM`, `scStepM`, `scLiveM`: `Dsig.Piop.Twist.scRun`, `scStep`, `scLive` with the challenge
  mapped by `φ` before the round polynomial is evaluated.
* `sumcheck_flip_boundM`: the count, from `Dsig.Piop.Twist.sumcheck_round_agree_le` over an
  enumeration `enumQ` of `Q`.
* `zeroRedM`, `zeroRedM_sound`: a table claimed to vanish becomes a claim on its extension at the
  mapped challenges (`Dsig.Spine.IntMulSound.zeroRed`), `F` flips a coordinate.
* `powRedM`, `powRedM_sound`: values claimed zero, batched by the powers of one mapped challenge
  (`Dsig.Spine.IntMulSound.powRed`), `F (M - 1)` flips.
* `scRedM`, `scRedM_sound`: the sum-check of a sum of products of tables over `Q`
  (`Dsig.Spine.IntMulSound.scRed` with mapped challenges) as a counted reduction over the drawn
  challenges, `F * D i` flips per round, so `Dsig.Spine.IntMulSound.Red.comp` chains it with the
  reductions over the challenge field.
* `stageRedM`, `stageRedM_sound`, `stageOutM_final`: a stage of the proof machine
  (`Dsig.Spine.Stage.stageRed`) whose families are over `Q`, its coins and challenges drawn in `C`
  and read through `φ`, its claim a context the families are built from (carried through): the BitZ front's zero-check over `F_q` is a family of such a stage, and the
  stage chains with the stages over the challenge field by `Red.comp_sound`.
-/

namespace Dsig.Spine.MappedSumcheck

open Dsig.Piop Dsig.Piop.Twist CommRingOps

set_option autoImplicit false

variable {C Q : Type} [LawfulIntegralDomain Q] [DecidableEq Q]

/-- The rounds of a sum-check over `Q` against the messages `P` (indexed by the challenges drawn
before them), each challenge `r` read as `φ r`: `none` when a round's degree or sum check fails,
else the last claim. -/
def scRunM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) : List C → Q → List C → Option Q
  | _, c, [] => some c
  | pref, c, r :: rs =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1 ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then scRunM P degAt φ (pref ++ [r]) ((P pref).eval (φ r)) rs
    else none

/-- One more round at the end of a run. -/
def scStepM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (pref : List C) (r : C) :
    Option Q → Option Q
  | none => none
  | some c =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1 ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then some ((P pref).eval (φ r))
    else none

theorem scRunM_snoc (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (r : C) :
    ∀ (rs pref : List C) (c : Q),
      scRunM P degAt φ pref c (rs ++ [r]) = scStepM P degAt φ (pref ++ rs) r (scRunM P degAt φ pref c rs)
  | [], pref, c => by
    simp only [List.nil_append, List.append_nil, scRunM, scStepM]
  | a :: rs, pref, c => by
    simp only [List.cons_append, scRunM]
    split
    · rw [scRunM_snoc P degAt φ r rs (pref ++ [a]), List.append_assoc, List.singleton_append]
    · rfl

/-- The state after `pref`: every check passed and the claim is the true partial sum `Tsum pref`. -/
def scLiveM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (Tsum : List C → Q) (claim : Q)
    (pref : List C) : Bool :=
  decide (scRunM P degAt φ [] claim pref = some (Tsum pref))

theorem length_filter_mono' {α : Type} (S : List α) (p q : α → Bool) (h : ∀ x, x ∈ S → p x = true → q x = true) :
    (S.filter p).length ≤ (S.filter q).length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (.tail _ hy))
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simpa using ih'
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd (h x List.mem_cons_self hp) (by rw [hq]; decide)
    · simpa using ih'

/-- **Round-by-round count with mapped challenges.** `Tsum pref` is the true partial sum after
`pref` and `G pref` its restriction to the next variable, of degree at most `degAt`, the true sum
read at `φ r`. From a dead state, at most `F * degAt` of the challenges in a duplicate-free list `S`
make the state live, when at most `F * B.length` of them map into any list `B` of residues. -/
theorem sumcheck_flip_boundM (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (S : List C) (F : Nat)
    (hfib : ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (N : Nat) (degAt : Nat → Nat) (Tsum : List C → Q) (G : List C → UniPoly Q)
    (hG : ∀ pref r, pref.length < N → (G pref).eval (φ r) = Tsum (pref ++ [r]))
    (hGz : ∀ pref, pref.length < N → add ((G pref).eval zero) ((G pref).eval one) = Tsum pref)
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (P : List C → UniPoly Q) (claim : Q) (pref : List C) (hlen : pref.length < N)
    (hdead : scLiveM P degAt φ Tsum claim pref = false) :
    (S.filter (fun r => scLiveM P degAt φ Tsum claim (pref ++ [r]))).length ≤ F * degAt pref.length := by
  have hnil : ∀ (p : C → Bool), (∀ r, r ∈ S → p r = false) → (S.filter p).length ≤ F * degAt pref.length := by
    intro p hp
    have : S.filter p = [] := List.filter_eq_nil_iff.mpr (fun r hr => by rw [hp r hr]; decide)
    rw [this]
    exact Nat.zero_le _
  have hstep : ∀ r, scRunM P degAt φ [] claim (pref ++ [r])
      = scStepM P degAt φ pref r (scRunM P degAt φ [] claim pref) := fun r => by
    rw [scRunM_snoc, List.nil_append]
  cases hrun : scRunM P degAt φ [] claim pref with
  | none =>
    apply hnil
    intro r _
    unfold scLiveM
    rw [hstep, hrun]
    exact decide_eq_false (fun h => by cases h)
  | some c =>
    have hc : c ≠ Tsum pref := by
      intro h
      unfold scLiveM at hdead
      rw [hrun, h] at hdead
      exact absurd hdead (by simp)
    by_cases hchk : (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    · have hfalse : add ((G pref).eval zero) ((G pref).eval one) ≠ c := by
        rw [hGz pref hlen]
        exact fun h => hc h.symm
      -- The residues where the sent and the true round polynomials agree: at most `degAt`.
      let B := enumQ.filter fun x => decide ((P pref).eval x = (G pref).eval x)
      have hB : B.length ≤ degAt pref.length :=
        sumcheck_round_agree_le (degAt pref.length) (P pref) (G pref) c enumQ henum hchk.1 (hdeg pref hlen) hchk.2 hfalse
      refine Nat.le_trans (length_filter_mono' S _ (fun r => B.contains (φ r)) (fun r _ hr => ?_))
        (Nat.le_trans (hfib B) (Nat.mul_le_mul_left F hB))
      unfold scLiveM at hr
      rw [hstep, hrun] at hr
      simp only [scStepM, ite_eq_left hchk] at hr
      have hv := Option.some.inj (of_decide_eq_true hr)
      have hagree : (P pref).eval (φ r) = (G pref).eval (φ r) := by rw [hv, hG pref r hlen]
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hall _, decide_eq_true hagree⟩)
    · apply hnil
      intro r _
      unfold scLiveM
      rw [hstep, hrun]
      simp only [scStepM, ite_eq_right hchk]
      exact decide_eq_false (fun h => by cases h)

/-! ## The sum-check of a sum of products of tables, as a counted reduction -/

open Dsig.Spine.IntMulSound

/-- The sum-check over `Q` of `Σ_{y ∈ {0,1}^N} ts(y)` from the claim `c`, the round messages of
step `k` (decoded from the drawn messages by `dec`), the round degrees `D`, each challenge read by
`φ`: it ends in the claim `c'` on the terms at the mapped challenges. -/
def scRedM {X : Type} (φ : C → Q) (dec : List C → List Q) (k N : Nat) (D : Nat → Nat) (ts : X → List (Term Q))
    (ok : X → Bool) : Red C (X × Q) (X × List C × Q) where
  N := N
  deg := D
  run P xc rs := (scRunM (fun pref => ⟨dec (P pref k)⟩) D φ [] xc.2 rs).map (fun c' => (xc.1, rs, c'))
  live P xc pref := ok xc.1 && decide (scRunM (fun pref => ⟨dec (P pref k)⟩) D φ [] xc.2 pref
    = some (cubeSum (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length)))

/-- The claim of the sum-check: `c` is the sum over the cube. -/
def scInM {X : Type} (N : Nat) (ts : X → List (Term Q)) (ok : X → Bool) (xc : X × Q) : Bool :=
  ok xc.1 && decide (xc.2 = cubeSum (ts xc.1) N)

/-- The claim it ends in: `c'` is the summand at the mapped challenges. -/
def scOutM {X : Type} (φ : C → Q) (N : Nat) (ts : X → List (Term Q)) (ok : X → Bool) (o : X × List C × Q) :
    Bool :=
  ok o.1 && decide (o.2.1.length = N) && decide (o.2.2 = evalMle (ts o.1) (o.2.1.map φ))

/-- **The mapped sum-check is sound with `F * D i` flips** (its `deg` scaled by `F`), for drawn
challenges of which at most `F * B.length` map into any list `B` of elements of `Q`. -/
theorem scRedM_sound {X : Type} (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (F : Nat)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (dec : List C → List Q) (k N : Nat) (D : Nat → Nat) (ts : X → List (Term Q)) (ok : X → Bool)
    (hvalid : ∀ x, TermsValid (ts x)) (hD : ∀ x t, t ∈ ts x → ∀ i, termDeg t i ≤ D i) :
    ({ scRedM φ dec k N D ts ok with deg := fun i => F * D i } : Red C (X × Q) (X × List C × Q)).Sound
      (scInM N ts ok) (scOutM φ N ts ok) where
  start P xc hl := by
    simp only [scRedM, Bool.and_eq_true, scRunM, List.length_nil, Nat.sub_zero, List.map_nil, foldTermsAll] at hl
    simp only [scInM, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl.1, Option.some.inj (of_decide_eq_true hl.2)⟩
  finish P xc rs hlen hacc := by
    simp only [Red.accepts, scRedM] at hacc hlen
    simp only [scRedM, Bool.and_eq_true, decide_eq_true_eq]
    revert hacc
    cases hrun : scRunM (fun pref => (⟨dec (P pref k)⟩ : UniPoly Q)) D φ [] xc.2 rs with
    | none => intro h; cases h
    | some c' =>
      intro hacc
      simp only [Option.map_some, scOutM, Bool.and_eq_true, decide_eq_true_eq] at hacc
      refine ⟨hacc.1.1, ?_⟩
      rw [hacc.2, hlen, Nat.sub_self, ← evalTerms_foldTermsAll]
      show some _ = some (add zero _)
      rw [LawfulCommRing.zero_add]
  flip S hS P xc pref hlen hdead := by
    simp only [scRedM] at hlen hdead ⊢
    cases hok : ok xc.1 with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      exact sumcheck_flip_boundM enumQ henum hall φ S F (hfib S hS) N D
        (fun pref => cubeSum (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length))
        (fun pref => roundPoly (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length - 1))
        (fun pref r hlen => by
          show (roundPoly (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length - 1)).eval (φ r)
            = cubeSum (foldTermsAll (ts xc.1) ((pref ++ [r]).map φ)) (N - (pref ++ [r]).length)
          rw [roundPoly_eval (foldTermsAll_valid _ (hvalid xc.1)), List.map_append, List.map_cons, List.map_nil,
            foldTermsAll_snoc]
          congr 1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
        (fun pref hlen => by
          obtain ⟨m, hm⟩ : ∃ m, N - pref.length = m + 1 := ⟨N - pref.length - 1, by omega⟩
          show add ((roundPoly (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length - 1)).eval zero)
              ((roundPoly (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length - 1)).eval one)
            = cubeSum (foldTermsAll (ts xc.1) (pref.map φ)) (N - pref.length)
          rw [roundPoly_eval (foldTermsAll_valid _ (hvalid xc.1)), roundPoly_eval (foldTermsAll_valid _ (hvalid xc.1)),
            hm, cubeSum_succ, show m + 1 - 1 = m by omega])
        (fun pref _ => roundPoly_length _ _ _ (fun t ht => by
          have := foldTermsAll_deg (D := D) (pref.map φ) (s := 0)
            (fun t ht i => by rw [Nat.zero_add]; exact hD xc.1 t ht i) t ht 0
          simpa only [Nat.zero_add, Nat.add_zero, List.length_map] using this))
        _ xc.2 pref hlen (by simpa only [scLiveM] using hdead)

/-! ## A vanishing table, at mapped challenges -/

/-- The state of `zeroRed` after the drawn challenges `pref`, read through `φ`. -/
def zeroLiveM (φ : C → Q) (v : Nat → Q) (n : Nat) (pref : List C) : Bool := zeroLive v n (pref.map φ)

/-- `Dsig.Spine.IntMulSound.zeroRed` with the challenges read through `φ`. -/
def zeroRedM {X : Type} (φ : C → Q) (n : Nat) (tab : X → Nat → Q) (ok : X → Bool) : Red C X (X × List C) where
  N := n
  deg := fun _ => 1
  run _ x rs := some (x, rs)
  live _ x pref := ok x && zeroLiveM φ (tab x) n pref

/-- **A table claimed to vanish, at mapped challenges**: `F` flips a coordinate (its `deg` scaled by
`F`), for drawn challenges of which at most `F * B.length` map into any list `B`. -/
theorem zeroRedM_sound {X : Type} (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (F : Nat)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (n : Nat) (tab : X → Nat → Q) (ok : X → Bool) :
    ({ zeroRedM φ n tab ok with deg := fun _ => F * 1 } : Red C X (X × List C)).Sound
      (fun x => ok x && allZero (tab x) n)
      (fun o => ok o.1 && decide (o.2.length = n) && decide (mle (tab o.1) (o.2.map φ) = zero)) where
  start _ x hl := by
    simp only [zeroRedM, zeroLiveM, zeroLive, List.map_nil, List.length_nil, Nat.sub_zero] at hl
    exact hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, zeroRedM, Bool.and_eq_true] at hacc
    simp only [zeroRedM, zeroLiveM, zeroLive, Bool.and_eq_true]
    refine ⟨hacc.1.1, ?_⟩
    rw [List.length_map, show n - rs.length = 0 by simp only [zeroRedM] at hlen; omega]
    simp only [allZero, Nat.pow_zero, List.range_one, List.all_cons, List.all_nil, Bool.and_true]
    exact hacc.2
  flip S hS _ x pref hlen hdead := by
    simp only [zeroRedM] at hlen hdead ⊢
    cases hok : ok x with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and, zeroLiveM] at hdead ⊢
      -- The residues that keep the table vanishing: at most one.
      let B := enumQ.filter fun s => zeroLive (tab x) n (pref.map φ ++ [s])
      have hB : B.length ≤ 1 :=
        zero_flip_bound enumQ henum (tab x) n (pref.map φ) (by rw [List.length_map]; exact hlen) hdead
      refine Nat.le_trans (length_filter_mono' S _ (fun r => B.contains (φ r)) (fun r _ hr => ?_))
        (Nat.le_trans (hfib S hS B) (Nat.mul_le_mul_left F hB))
      rw [List.map_append, List.map_cons, List.map_nil] at hr
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hall _, hr⟩)

/-! ## Claims batched by the powers of one mapped challenge -/

/-- `Dsig.Spine.IntMulSound.powRed` with its challenge read through `φ`. -/
def powRedM {X : Type} (φ : C → Q) (M : Nat) (cs : X → List Q) (ok : X → Bool) : Red C X (X × Q) where
  N := 1
  deg := fun _ => M - 1
  run _ x rs := some (x, (rs.map φ).headD zero)
  live _ x pref := match pref with
    | [] => ok x && (cs x).all (fun c => decide (c = zero))
    | η :: _ => ok x && decide (UniPoly.eval ⟨cs x⟩ (φ η) = zero)

/-- **Batched values, mapped**: `F (M - 1)` flips. -/
theorem powRedM_sound {X : Type} (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (F : Nat)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (M : Nat) (cs : X → List Q) (ok : X → Bool) (hM : ∀ x, (cs x).length ≤ M) :
    ({ powRedM φ M cs ok with deg := fun _ => F * (M - 1) } : Red C X (X × Q)).Sound
      (fun x => ok x && (cs x).all (fun c => decide (c = zero)))
      (fun o => ok o.1 && decide (UniPoly.eval ⟨cs o.1⟩ o.2 = zero)) where
  start _ _ hl := hl
  finish P x rs hlen hacc := by
    simp only [powRedM] at hlen
    match rs, hlen with
    | [η], _ => simpa only [Red.accepts, powRedM, List.map_cons, List.map_nil, List.headD] using hacc
  flip S hS P x pref hlen hdead := by
    simp only [powRedM] at hlen
    match pref, hlen with
    | [], _ =>
      simp only [powRedM, List.nil_append] at hdead ⊢
      cases hok : ok x with
      | false => simp only [Bool.false_and]; exact filter_false_length S _
      | true =>
        simp only [hok, Bool.true_and] at hdead ⊢
        have hnz : ∃ c ∈ (⟨cs x⟩ : UniPoly Q).coeffs, c ≠ zero := by
          apply Decidable.byContradiction
          intro hno
          have : (cs x).all (fun c => decide (c = zero)) = true := List.all_eq_true.mpr fun c hc =>
            decide_eq_true (Decidable.byContradiction fun h => hno ⟨c, hc, h⟩)
          rw [this] at hdead; cases hdead
        -- The residues where the batch vanishes: at most `M - 1`.
        let B := enumQ.filter fun t => decide (UniPoly.eval ⟨cs x⟩ t = zero)
        have hB : B.length ≤ M - 1 :=
          schwartzZippel_roots_le_deg (M - 1) ⟨cs x⟩ enumQ henum
            (by show (cs x).length ≤ M - 1 + 1; have := hM x; omega) hnz
        refine Nat.le_trans (length_filter_mono' S _ (fun r => B.contains (φ r)) (fun r _ hr => ?_))
          (Nat.le_trans (hfib S hS B) (Nat.mul_le_mul_left F hB))
        exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hall _, hr⟩)

/-! ## A stage over `Q` at mapped challenges -/

section Stage

open Dsig.Spine.IntMulSound (Red Red.step Red.comp Red.Sound Red.comp_sound Red.step_sound_of_iff)
open Dsig.Spine.Stage (Family StageOk stageOkB stageOkB_iff diffTab batchTerms batchTerms_valid batchTerms_deg
  batched_iff_zero finalBatch evalMle_batch)
open Dsig.Spine.LinearBatch (comb coefEq)

/-- The stage's summand at the mapped coins, or nothing for families the stage does not take. -/
noncomputable def stageTermsM (φ : C → Q) (b N : Nat) (D : Nat → Nat) (o : List (Family Q) × List C) :
    List (Term Q) :=
  if stageOkB b N D o.1 then batchTerms (coefEq (o.2.map φ)) o.1 else []

/-- The context the mapped sum-check carries: families the stage takes, `b` coins. -/
noncomputable def stageCtxM (b N : Nat) (D : Nat → Nat) (o : List (Family Q) × List C) : Bool :=
  stageOkB b N D o.1 && decide (o.2.length = b)

/-- **The stage over `Q`, its coins and challenges drawn in `C` and read through `φ`**
(`Dsig.Spine.Stage.stageRed` with `zeroRedM` and `scRedM`): `F` flips per coin and `F * D i` per
round. The claim is a context `x` (the challenges and messages before the stage, carried through)
whose families are `fams x`. The prover's round messages are tag `1`, decoded by `dec`. -/
noncomputable def stageRedM {X : Type} (φ : C → Q) (dec : List C → List Q) (F b N : Nat) (D : Nat → Nat)
    (fams : X → List (Family Q)) : Red C X ((X × List C) × List C × Q) :=
  ({ zeroRedM φ b (fun x => diffTab (fams x)) (fun x => stageOkB b N D (fams x)) with deg := fun _ => F * 1 } :
      Red C X (X × List C)).comp
    ((Red.step 0 (fun o _ => some (o, comb (coefEq (o.2.map φ)) ((fams o.1).map (·.claim))))
        (fun o => stageOkB b N D (fams o.1) && decide (o.2.length = b)
          && decide (mle (diffTab (fams o.1)) (o.2.map φ) = zero))).comp
      ({ scRedM φ dec 1 N D (fun o : (X × List C) => stageTermsM φ b N D (fams o.1, o.2))
          (fun o => stageCtxM b N D (fams o.1, o.2)) with deg := fun i => F * D i } :
        Red C ((X × List C) × Q) ((X × List C) × List C × Q)))

/-- The stage's input claim: the families are ones it takes and every claim holds. -/
noncomputable def stageInM (b N : Nat) (D : Nat → Nat) (fams : List (Family Q)) : Bool :=
  stageOkB b N D fams && allZero (diffTab fams) b

/-- The stage's output claim on the context `x`, the coins, the point and the final claim. -/
noncomputable def stageOutM {X : Type} (φ : C → Q) (b N : Nat) (D : Nat → Nat) (fams : X → List (Family Q))
    (o : (X × List C) × List C × Q) : Bool :=
  scOutM φ N (fun o : (X × List C) => stageTermsM φ b N D (fams o.1, o.2))
    (fun o => stageCtxM b N D (fams o.1, o.2)) o

/-- **The mapped stage is round-by-round sound**, for drawn challenges of which at most
`F * B.length` map into any list `B` of residues (`Dsig.Spine.IntMulBitzLift.fib_phiQ` at
`GF(2^320)`). Hypotheses: `enumQ` enumerates `Q`; `hD1` the round degrees cover the selector. -/
theorem stageRedM_sound {X : Type} (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (F : Nat)
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (dec : List C → List Q) (b N : Nat) (D : Nat → Nat) (hD1 : ∀ i, 1 ≤ D i) (fams : X → List (Family Q)) :
    (stageRedM φ dec F b N D fams).Sound (fun x => stageInM b N D (fams x)) (stageOutM φ b N D fams) := by
  refine Red.comp_sound (zeroRedM_sound enumQ henum hall φ F hfib b (fun x => diffTab (fams x))
      (fun x => stageOkB b N D (fams x)))
    (Red.comp_sound (midB := scInM N (fun o : (X × List C) => stageTermsM φ b N D (fams o.1, o.2))
      (fun o => stageCtxM b N D (fams o.1, o.2))) ?_ ?_)
  · refine Red.step_sound_of_iff 0 _ _ _ (fun o => ?_)
    show (stageCtxM b N D (fams o.1, o.2) && decide (comb (coefEq (o.2.map φ)) ((fams o.1).map (·.claim))
        = cubeSum (stageTermsM φ b N D (fams o.1, o.2)) N))
      = (stageOkB b N D (fams o.1) && decide (o.2.length = b) && decide (mle (diffTab (fams o.1)) (o.2.map φ) = zero))
    unfold stageCtxM stageTermsM
    cases hb : stageOkB b N D (fams o.1) with
    | false => rfl
    | true =>
      have hok := (stageOkB_iff b N D (fams o.1)).1 hb
      simp only [Bool.true_and, ite_true]
      congr 1
      exact decide_eq_decide.mpr (batched_iff_zero b N D (fams o.1, o.2.map φ) hok)
  · refine scRedM_sound enumQ henum hall φ F hfib dec 1 N D _ _ (fun o => ?_) (fun o t ht i => ?_)
    · unfold stageTermsM
      split
      · rename_i hb
        exact batchTerms_valid _ _ (fun f hf => ((((stageOkB_iff b N D _).1 hb).2 f hf).2).1)
      · intro t ht; exact absurd ht List.not_mem_nil
    · unfold stageTermsM at ht
      split at ht
      · rename_i hb
        exact batchTerms_deg D hD1 _ _ (fun f hf => ((((stageOkB_iff b N D _).1 hb).2 f hf).2).2) t ht i
      · exact absurd ht List.not_mem_nil

/-- **What the mapped stage's output claim says**: the final value is the batch of each family's
selector times its true value at its prefix of the mapped point. -/
theorem stageOutM_final {X : Type} (φ : C → Q) (b N : Nat) (D : Nat → Nat) (fams : X → List (Family Q))
    (o : (X × List C) × List C × Q) (hout : stageOutM φ b N D fams o = true) :
    o.2.2 = finalBatch (coefEq (o.1.2.map φ)) (fams o.1.1) (o.2.1.map φ)
      ((fams o.1.1).map fun f => evalMle f.terms ((o.2.1.map φ).take f.vars)) := by
  unfold stageOutM scOutM stageCtxM at hout
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hout
  obtain ⟨⟨⟨hb, _⟩, hlen⟩, hval⟩ := hout
  have hok := (stageOkB_iff b N D _).1 hb
  rw [hval]
  unfold stageTermsM
  simp only [hb, ite_true]
  exact evalMle_batch _ _ _ (fun f hf => by rw [List.length_map, hlen]; exact (hok.2 f hf).1)

end Stage

end Dsig.Spine.MappedSumcheck

#assert_std_axioms Dsig.Spine.MappedSumcheck.sumcheck_flip_boundM Dsig.Spine.MappedSumcheck.scRedM_sound
  Dsig.Spine.MappedSumcheck.zeroRedM_sound Dsig.Spine.MappedSumcheck.powRedM_sound
  Dsig.Spine.MappedSumcheck.stageRedM_sound Dsig.Spine.MappedSumcheck.stageOutM_final
