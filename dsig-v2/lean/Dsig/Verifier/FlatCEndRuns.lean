import Dsig.Verifier.FlatCEnd
import Dsig.Verifier.WordRowsCEnd
import Dsig.Verifier.ArxCEnd
import Dsig.Verifier.ClaimBatchCEnd

/-! # The flat sequence's run clauses from the receivers' own End theorems

`Dsig.Verifier.FlatCEnd.Call.run` asks, of each `fl_run`, that the run's receiver accepted at the
model and handed on the model's scratch list and challenges. Here that clause follows, for each
kind, from the receiver's own trust hypothesis at the run's arena:

* `run_of_wordRows` (kind `0`): `WordRowsCEnd.OpsSound`;
* `run_of_arx` (kind `2`): `ArxCEnd.OpsSound`;
* `run_of_wiring` (kind `3`): `WiringCEnd.OpsSound` at the run's `a`, `b`;
* `run_of_intMul` (kind `1`): the multiplier has no End module yet, so this takes the conclusion
  an `IntMulCEnd.accepts` would give (the model's run accepts and Rust's scratch list reads as
  the model's) as its hypothesis `hacc`;
* `batch_of_claimBatch`: `Call.batch` from `ClaimBatchCEnd.OpsSound` at the batch's arena.

Each also takes what the flat glue itself supplies: that the evaluation's record of the run is
that arena's scratch list (`hS`) and its draw record the model's challenges (`hC`); for the batch,
that the reduced claim Rust hands on is the arena's last value at the drawn point (`hred`). -/

namespace Dsig.Verifier.FlatCEnd

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS
open Dsig.Verifier.FlatCModel

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- A scratch list of handles that reads, entry by entry, as `s` is `s` under `val`. -/
theorem map_val_eq (val : UInt64 → F) (scr : List UInt64) (s : List F) (hl : scr.length = s.length)
    (hv : ∀ j, j < s.length → val (scr.getD j 0) = s.getD j zero) : scr.map val = s := by
  refine List.ext_getElem (by rw [List.length_map, hl]) fun j h1 h2 => ?_
  have := hv j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [List.getElem_map, this]

variable (E : FlatEnv F) (A : FArena F)

/-- **A word-rows run meets its clause** when its receiver's kernels meet theirs. -/
theorem run_of_wordRows (k kind a b : UInt64) (hk : kind = 0) (cxk : UInt64) (Ak : WiringCEnd.Arena F)
    (hs : WordRowsCEnd.OpsSound cxk (E.wr k.toNat) Ak) (hok : Ak.ok = true)
    (hS : A.runS k.toNat = Ak.scr.map Ak.val) (hC : A.runCh k.toNat = (runOf E k kind a b).ch) :
    Call.run E A k kind a b := by
  obtain ⟨h1, h2, h3⟩ := WordRowsCEnd.accepts cxk (E.wr k.toNat) Ak hs hok
  have W := FlatFS.wordRows_st (E.wr k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (WordRowsCDyn.St F) F)
  refine ⟨?_, ?_, hC⟩
  · simp only [runOf, eq_true hk, ↓reduceIte]
    exact (congrArg WordRowsCDyn.St.ok W).trans h1
  · simp only [runOf, eq_true hk, ↓reduceIte]
    exact hS.trans ((map_val_eq _ _ _ h2 h3).trans (congrArg WordRowsCDyn.St.s W).symm)

/-- **A multiplier run meets its clause** when the model's run accepts and Rust's scratch list
reads as the model's (`hacc`: what `IntMulCEnd.accepts` is to give, from the multiplier's own
`OpsSound`). -/
theorem run_of_intMul (k kind a b : UInt64) (hk : kind = 1) (Ak : WiringCEnd.Arena F)
    (hacc : (IntMulC.receive (H := IntMulCSound.Model (E.im k.toNat)) (⟨[], 0, true⟩ : IntMulCSound.St F)).ok = true ∧
      Ak.scr.map Ak.val =
        (IntMulC.receive (H := IntMulCSound.Model (E.im k.toNat)) (⟨[], 0, true⟩ : IntMulCSound.St F)).s)
    (hS : A.runS k.toNat = Ak.scr.map Ak.val) (hC : A.runCh k.toNat = (runOf E k kind a b).ch) :
    Call.run E A k kind a b := by
  have h0 : ¬kind = 0 := by rw [hk]; decide
  have W := FlatFS.intMul_st (E.im k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (IntMulCSound.St F) F)
  refine ⟨?_, ?_, hC⟩
  · simp only [runOf, h0, eq_true hk, ↓reduceIte]
    exact (congrArg IntMulCSound.St.ok W).trans hacc.1
  · simp only [runOf, h0, eq_true hk, ↓reduceIte]
    exact hS.trans (hacc.2.trans (congrArg IntMulCSound.St.s W).symm)

/-- **A hash-prover run meets its clause** when its receiver's kernels meet theirs. -/
theorem run_of_arx (k kind a b : UInt64) (hk : kind = 2) (cxk : UInt64) (Ak : WiringCEnd.Arena F)
    (hs : ArxCEnd.OpsSound cxk (E.ax k.toNat) Ak) (hok : Ak.ok = true)
    (hS : A.runS k.toNat = Ak.scr.map Ak.val) (hC : A.runCh k.toNat = (runOf E k kind a b).ch) :
    Call.run E A k kind a b := by
  have h0 : ¬kind = 0 := by rw [hk]; decide
  have h1 : ¬kind = 1 := by rw [hk]; decide
  obtain ⟨g1, g2⟩ := ArxCEnd.accepts cxk (E.ax k.toNat) Ak hs hok
  have W := FlatFS.arx_st (E.ax k.toNat) E.lim (⟨⟨[], 0, 0, true⟩, []⟩ : Sh (ArxCSound.St F) F)
  refine ⟨?_, ?_, hC⟩
  · simp only [runOf, h0, h1, eq_true hk, ↓reduceIte]
    exact (congrArg ArxCSound.St.ok W).trans g1
  · simp only [runOf, h0, h1, eq_true hk, ↓reduceIte]
    exact hS.trans (g2.trans (congrArg ArxCSound.St.s W).symm)

/-- **A wiring run meets its clause** when its receiver's kernels meet theirs. -/
theorem run_of_wiring (k kind a b : UInt64) (hk : kind = 3) (cxk : UInt64) (Ak : WiringCEnd.Arena F)
    (hs : WiringCEnd.OpsSound cxk (E.wi k.toNat) Ak a b) (hok : Ak.ok = true)
    (hS : A.runS k.toNat = Ak.scr.map Ak.val) (hC : A.runCh k.toNat = (runOf E k kind a b).ch) :
    Call.run E A k kind a b := by
  have h0 : ¬kind = 0 := by rw [hk]; decide
  have h1 : ¬kind = 1 := by rw [hk]; decide
  have h2 : ¬kind = 2 := by rw [hk]; decide
  obtain ⟨g1, g2, g3⟩ := WiringCEnd.accepts cxk (E.wi k.toNat) Ak hs hok
  have W := FlatFS.wiring_st (E.wi k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (WiringCDyn.St F) F) a b
  refine ⟨?_, ?_, hC⟩
  · simp only [runOf, h0, h1, h2, eq_true hk, ↓reduceIte]
    exact (congrArg WiringCDyn.St.ok W).trans g1
  · simp only [runOf, h0, h1, h2, eq_true hk, ↓reduceIte]
    exact hS.trans ((map_val_eq _ _ _ g2 g3).trans (congrArg WiringCDyn.St.s W).symm)

/-- **The claim batch meets its clause** when its receiver's kernels meet theirs: on claims `cs`
whose points have the claim view's length (`hp`, the glue's check), with the batch's arena `Ab`
over the claims' values, and Rust's reduced claim the arena's last value at the model's drawn
point (`hred`, the glue's). `hne`: the model's run leaves a value (its scratch list ends with the
reduced value: the shape `ClaimBatchCRun` proves of the run). -/
theorem batch_of_claimBatch (cs : List (List F × F)) (hp : pointsOk E cs = true) (cxb t0 : UInt64)
    (Ab : ClaimBatchCEnd.Arena F)
    (hs : ClaimBatchCEnd.OpsSound cxb (E.cbEnv (cs.flatMap (·.1))) Ab t0 (cs.map (·.2)) (UInt64.ofNat cs.length) false)
    (hok : Ab.ok = true) (hne : 0 < (batchRun E cs).st.s.length)
    (hred : A.reduced = some ((reducedOf (E.cbEnv (cs.flatMap (·.1))) (batchRun E cs).st).1, Ab.last)) :
    Call.batch E A cs := by
  obtain ⟨g1, g2, g3⟩ := ClaimBatchCEnd.accepts cxb (E.cbEnv (cs.flatMap (·.1))) Ab hs hok
  have W : (batchRun E cs).st = ClaimBatchC.receive (H := ClaimBatchCDyn.Model (E.cbEnv (cs.flatMap (·.1))))
      (⟨cs.map (·.2), 0, true⟩ : ClaimBatchCDyn.St F) (UInt64.ofNat cs.length) false :=
    FlatFS.claimBatch_st _ E.lim _ _ _
  refine ⟨hp, (congrArg ClaimBatchCDyn.St.ok W).trans g1, ?_⟩
  rw [hred]
  congr 1
  rw [W] at hne ⊢
  unfold reducedOf ClaimBatchCEnd.Arena.last
  rw [g2, g3 _ (by omega)]

#assert_std_axioms map_val_eq run_of_wordRows run_of_intMul run_of_arx run_of_wiring batch_of_claimBatch

end Dsig.Verifier.FlatCEnd
