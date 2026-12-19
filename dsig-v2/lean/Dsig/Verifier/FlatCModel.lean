import Dsig.Verifier.FlatC
import Dsig.Verifier.FlatFS

/-! # The flat verifier at the model: one transcript, the receivers in sequence

`Dsig.Verifier.FlatC.verify` is the sequence of the flat slab verifier. Here its operations act on
`FlatSt` (`model`): the transcript is the log of `FlatFS` (words absorbed, challenges drawn); `run`
runs the compiled receiver of the run's kind (`WordRowsC.receive`, `IntMulC.receive`,
`ArxC.receive`, `WiringC.receive`) at its logging instance (`FlatFS`) over that run's environment,
from an empty scratch list, and appends its log; `claim` reads the run's scratch list and drawn
challenges; `batch` runs `ClaimBatchC.receive` at its logging instance with the claims' points as
its point and their values as its scratch list. The runs' environments (`FlatEnv`) give each
receiver its statement words, its prover's messages and its challenges; that the challenges are
the transcript's is `FsHolds` of the whole log (`Accepts`), so a run accepted here is the
Fiat–Shamir verifier's run, not an evaluation at free points.

* `verify_eq`: at the model, `verify` binds (`bindStep`), runs every run in order (`runStep`, a
  fold over the runs) and ends (`finish`).
* `verify_log`, `verify_claims`, `verify_ok`, `verify_reduced`: the log is the binding words, then
  per run its counter, its header words and its receiver's log, then the claim batch's log; the
  claims are every run's outputs at their lifted points, in order; the verdict is every run's and
  the claim batch's; the reduced claim is the claim batch's `(ρ, e)` on exactly those claims.
* With `FlatFS.wiring_st`, `wordRows_st`, `intMul_st`, `arx_st`, `claimBatch_st` each run's verdict and
  outputs are the receiver's model run at its environment, whose soundness theorems
  (`WiringCRunSound.receive_sound`, `WordRowsCRunSound.receive_sound_lanes`,
  `IntMulCReceiveSound`, `ClaimBatchCRun.receive_sound`) apply. The claim batch's inputs ARE the
  runs' outputs (`verify_reduced`): the links that `LeafSound.wordKey_leaf` takes as `hlinkW` /
  `hlinkR` hold here by construction. -/

namespace Dsig.Verifier.FlatCModel

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS
open Dsig.Emit.Duplex (Duplex Permutation)

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- The environments of the runs and of the claim batch, and the field's limbs. -/
structure FlatEnv (F : Type) [LawfulField F] where
  /-- The flat statement's words (`FlatC`'s table). -/
  w : UInt64 → UInt64
  lim : Limbs F
  /-- Run `k`'s environment, by its kind. -/
  wr : Nat → WordRowsCDyn.Env F
  im : Nat → IntMulCSound.Env F
  ax : Nat → ArxCSound.Env F
  wi : Nat → WiringCDyn.Env F
  /-- The claim batch's words, zero test, prover's messages and challenges. -/
  cbw : UInt64 → UInt64
  cbIsZ : F → Bool
  cbIsZ_ok : ∀ v, cbIsZ v = true → v = CommRingOps.zero
  cbP : List F → Nat → List F
  cbch : List F

/-- The claim batch's environment on the claims' points `pts`. -/
def FlatEnv.cbEnv (E : FlatEnv F) (pts : List F) : ClaimBatchCDyn.Env F :=
  ⟨E.cbw, E.cbIsZ, E.cbIsZ_ok, pts, E.cbP, E.cbch⟩

/-- What a run hands on: its log, its verdict, its scratch list and the challenges it drew. -/
structure RunOut (F : Type) where
  log : List (TOp F)
  ok : Bool
  s : List F
  ch : List F

/-- The challenges `0 .. d` of `ch`, zero past its end (what the model's `draw` pushed). -/
def drawnOf (ch : List F) (d : Nat) : List F := (List.range d).map fun i => ch.getD i zero

/-- **Run `k`** of kind `kind`: the compiled receiver at its logging instance, from an empty
scratch list and an empty log. -/
noncomputable def runOf (E : FlatEnv F) (k kind a b : UInt64) : RunOut F :=
  if kind = 0 then
    let env := E.wr k.toNat
    let r := WordRowsC.receive (H := WrH env E.lim) (⟨⟨[], 0, true⟩, []⟩ : Sh (WordRowsCDyn.St F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d⟩
  else if kind = 1 then
    let env := E.im k.toNat
    let r := IntMulC.receive (H := ImH env E.lim) (⟨⟨[], 0, true⟩, []⟩ : Sh (IntMulCSound.St F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d⟩
  else if kind = 2 then
    let env := E.ax k.toNat
    let r := ArxC.receive (H := AxH env E.lim) (⟨⟨[], 0, 0, true⟩, []⟩ : Sh (ArxCSound.St F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d⟩
  else if kind = 3 then
    let env := E.wi k.toNat
    let r := WiringC.receive (H := WiH env E.lim) (⟨⟨[], 0, true⟩, []⟩ : Sh (WiringCDyn.St F) F) a b
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d⟩
  else ⟨[], false, [], []⟩

/-- The `n` challenges of `ch` that start `b` before its end (`ch.length - b .. ch.length - b + n`),
zero past its end. -/
def rangeOf (ch : List F) (b n : UInt64) : List F :=
  (List.range n.toNat).map (fun u => ch.getD (ch.length - b.toNat + u) zero)

/-- A claim's point: `rangeOf ch b n`, then `rangeOf ch b' n'`, then the low `m` bits of `sel` as
`0` and `1` (`layout.lift`, `block_table_point`). -/
def pointOf (ch : List F) (b n b' n' sel m : UInt64) : List F :=
  rangeOf ch b n ++ rangeOf ch b' n' ++
    (List.range m.toNat).map (fun u => if sel.toNat.testBit u then one else zero)

/-- A claim: output `j` of the scratch list `s` (counted from its end) at
`pointOf ch b n b' n' sel m`. -/
def claimOf (s ch : List F) (j b n b' n' sel m : UInt64) : List F × F :=
  (pointOf ch b n b' n' sel m, s.getD (s.length - 1 - j.toNat) zero)

/-- The state of the flat evaluation: the transcript's log, the verdict, the last run's scratch
list and drawn challenges, the claims collected, the reduced claim once batched, and whether the
transcript was aligned for the opening. -/
structure FlatSt (F : Type) where
  log : List (TOp F)
  ok : Bool
  s : List F
  ch : List F
  claims : List (List F × F)
  reduced : Option (List F × F)
  aligned : Bool

/-- The start of an evaluation. -/
def FlatSt.init : FlatSt F := ⟨[], true, [], [], [], none, false⟩

/-- The claim batch's run on the claims `cs` (not deferred, from an empty log). -/
noncomputable def batchRun (E : FlatEnv F) (cs : List (List F × F)) :
    Sh (ClaimBatchCDyn.St F) F :=
  ClaimBatchC.receive (H := CbH (E.cbEnv (cs.flatMap (·.1))) E.lim)
    (⟨⟨cs.map (·.2), 0, true⟩, []⟩ : Sh (ClaimBatchCDyn.St F) F) (UInt64.ofNat cs.length) false

/-- The claims `cs` are ones the claim batch takes: each point has the claim view's `n` (word 1)
coordinates. -/
def pointsOk (E : FlatEnv F) (cs : List (List F × F)) : Bool :=
  cs.all fun c => c.1.length == (E.cbw 1).toNat

/-- The reduced claim of the claim batch's run `r` at the environment `env`: the committed point
`ρ` (the challenges after `γ`) and the value `e` it pushed last. -/
def reducedOf (env : ClaimBatchCDyn.Env F) (r : ClaimBatchCDyn.St F) : List F × F :=
  ((drawnOf env.ch r.d).drop 1, r.s.getD (r.s.length - 1) zero)

/-- The batch's effect: the claim batch on the claims, when their points have the claim view's
length. -/
noncomputable def batchSt (E : FlatEnv F) (t : FlatSt F) : FlatSt F :=
  if pointsOk E t.claims then
    let r := batchRun E t.claims
    let red := reducedOf (E.cbEnv (t.claims.flatMap Prod.fst)) r.st
    { t with log := t.log ++ r.log, ok := t.ok && r.st.ok, reduced := some red }
  else { t with ok := false }

/-- The tokens of the model at `E`. -/
abbrev MTk (_ : FlatEnv F) : Type := FlatSt F

noncomputable instance model (E : FlatEnv F) : FlatC.Ops (MTk E) where
  word := E.w
  absorbWord t w := { t with log := t.log ++ [.absorb w] }
  align t := { t with aligned := true }
  run t k kind a b _ _ _ :=
    let r := runOf E k kind a b
    { t with log := t.log ++ r.log, ok := t.ok && r.ok, s := r.s, ch := r.ch }
  sealRun t := t
  claim t j b n b' n' sel m := { t with claims := t.claims ++ [claimOf t.s t.ch j b n b' n' sel m] }
  batch t := batchSt E t
  hbatch t _ := { t with ok := false }
  fold t _ := { t with ok := false }
  fail t := { t with ok := false }

section defs

variable {E : FlatEnv F}

@[simp] theorem word_def (i : UInt64) : FlatC.Ops.word (MTk E) i = E.w i := rfl
@[simp] theorem absorbWord_def (t : FlatSt F) (w : UInt64) :
    FlatC.Ops.absorbWord (T := MTk E) t w = { t with log := t.log ++ [.absorb w] } := rfl
@[simp] theorem align_def (t : FlatSt F) : FlatC.Ops.align (T := MTk E) t = { t with aligned := true } := rfl
@[simp] theorem run_def (t : FlatSt F) (k kind a b base sends prods : UInt64) :
    FlatC.Ops.run (T := MTk E) t k kind a b base sends prods =
      { t with
        log := t.log ++ (runOf E k kind a b).log, ok := t.ok && (runOf E k kind a b).ok,
        s := (runOf E k kind a b).s, ch := (runOf E k kind a b).ch } := rfl
@[simp] theorem sealRun_def (t : FlatSt F) : FlatC.Ops.sealRun (T := MTk E) t = t := rfl
@[simp] theorem claim_def (t : FlatSt F) (j b n b' n' sel m : UInt64) :
    FlatC.Ops.claim (T := MTk E) t j b n b' n' sel m =
      { t with claims := t.claims ++ [claimOf t.s t.ch j b n b' n' sel m] } := rfl
@[simp] theorem batch_def (t : FlatSt F) : FlatC.Ops.batch (T := MTk E) t = batchSt E t := rfl
@[simp] theorem hbatch_def (t : FlatSt F) (o : UInt64) :
    FlatC.Ops.hbatch (T := MTk E) t o = { t with ok := false } := rfl
@[simp] theorem fold_def (t : FlatSt F) (o : UInt64) :
    FlatC.Ops.fold (T := MTk E) t o = { t with ok := false } := rfl

end defs

/-! ## The loops as lists -/

/-- The indices `i .. e`. -/
def idx (i e : UInt64) : List UInt64 :=
  if _h : i < e then i :: idx (i + 1) e else []
termination_by (e - i).toNat
decreasing_by exact FlatC.sub_succ_lt _h

section loops

variable (E : FlatEnv F)

theorem absorbFrom_eq (o e i : UInt64) (t : FlatSt F) :
    FlatC.absorbFrom (T := MTk E) o e i t = { t with log := t.log ++ ((idx i e).map fun j => .absorb (E.w (o + j))) } := by
  rw [FlatC.absorbFrom, idx]
  by_cases h : i < e
  · simp only [h, ↓reduceDIte]
    rw [absorbFrom_eq o e (i + 1)]
    simp only [FlatC.rd, word_def, absorbWord_def, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append]
  · simp only [h, ↓reduceDIte, List.map_nil, List.append_nil]
termination_by (e - i).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-- Claim `j` of the descriptors at `o` (seven words each). -/
def claimAt (s ch : List F) (o j : UInt64) : List F × F :=
  let q := o + 7 * j
  claimOf s ch (E.w q) (E.w (q + 1)) (E.w (q + 2)) (E.w (q + 3)) (E.w (q + 4)) (E.w (q + 5)) (E.w (q + 6))

theorem claimsFrom_eq (o c j : UInt64) (t : FlatSt F) :
    FlatC.claimsFrom (T := MTk E) o c j t =
      { t with claims := t.claims ++ (idx j c).map (claimAt E t.s t.ch o) } := by
  rw [FlatC.claimsFrom, idx]
  by_cases h : j < c
  · simp only [h, ↓reduceDIte]
    rw [claimsFrom_eq o c (j + 1)]
    simp only [FlatC.rd, word_def, claim_def, claimAt, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append]
  · simp only [h, ↓reduceDIte, List.map_nil, List.append_nil]
termination_by (c - j).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-- Run `k`'s record, at word `o`: its receiver's output, the log it adds (its counter, its
header words, its receiver's log) and the claims it adds. -/
structure RunRes (F : Type) where
  out : RunOut F
  log : List (TOp F)
  claims : List (List F × F)

/-- What run `k`, whose record is at word `o`, does. -/
noncomputable def runRes (o k : UInt64) : RunRes F :=
  let h := E.w (o + 6)
  let r := runOf E k (E.w o) (E.w (o + 1)) (E.w (o + 2))
  let oc := o + 7 + h
  ⟨r, (.absorb k :: (idx 0 h).map fun j => .absorb (E.w (o + 7 + j))) ++ r.log,
    (idx 0 (E.w oc)).map (claimAt E r.s r.ch (oc + 1))⟩

/-- A run's effect on the state. -/
def runApply (rr : RunRes F) (t : FlatSt F) : FlatSt F :=
  { t with
    log := t.log ++ rr.log, ok := t.ok && rr.out.ok, s := rr.out.s, ch := rr.out.ch,
    claims := t.claims ++ rr.claims }

theorem runAt_eq (o k : UInt64) (t : FlatSt F) :
    FlatC.runAt (T := MTk E) o k t = runApply (runRes E o k) t := by
  simp only [FlatC.runAt, FlatC.rd]
  rw [claimsFrom_eq, absorbFrom_eq]
  simp only [word_def, absorbWord_def, run_def, sealRun_def, runApply, runRes, List.append_assoc,
    List.cons_append, List.nil_append]

/-- Run `k`'s result, its record at word `rd (oT + k)`. -/
noncomputable def runK (oT k : UInt64) : RunRes F := runRes E (E.w (oT + k)) k

theorem runsFrom_eq (oT n k : UInt64) (t : FlatSt F) :
    FlatC.runsFrom (T := MTk E) oT n k t = (idx k n).foldl (fun t k => runApply (runK E oT k) t) t := by
  rw [FlatC.runsFrom, idx]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte, List.foldl_cons]
    rw [runsFrom_eq oT n (k + 1), FlatC.rd, runAt_eq]
    rfl
  · simp only [h, ↓reduceDIte, List.foldl_nil]
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-! ## What the fold of the runs carries -/

omit [LawfulField F] in
theorem fold_runs {F : Type} (rs : List (RunRes F)) (t : FlatSt F) :
    let t' := rs.foldl (fun t rr => runApply rr t) t
    t'.log = t.log ++ rs.flatMap (·.log) ∧ t'.claims = t.claims ++ rs.flatMap (·.claims) ∧
      t'.ok = (t.ok && rs.all (·.out.ok)) ∧ t'.reduced = t.reduced ∧ t'.aligned = t.aligned := by
  induction rs generalizing t with
  | nil => simp
  | cons rr rs ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (runApply rr t)
    simp only [List.foldl_cons] at h1 h2 h3 h4 h5 ⊢
    refine ⟨?_, ?_, ?_, h4, h5⟩
    · rw [h1]; simp only [runApply, List.flatMap_cons, List.append_assoc]
    · rw [h2]; simp only [runApply, List.flatMap_cons, List.append_assoc]
    · rw [h3]; simp only [runApply, List.all_cons, Bool.and_assoc]

end loops

/-! ## The flat verifier at the model -/

section verify

variable (E : FlatEnv F)

/-- The binding words' log: words `3 .. 3 + nB`. -/
def bindLog : List (TOp F) := (idx 0 (E.w 1)).map fun j => .absorb (E.w (3 + j))

/-- Every run's result, in order. -/
noncomputable def runs : List (RunRes F) := (idx 0 (E.w 2)).map (runK E (3 + E.w 1))

/-- The end: the claim batch (ending `1`) on the claims, then the transcript aligned. The hiding
ending (`2`) is refused here: this model's runs are the transparent ones (`sealRun` is nothing,
their receivers multiply values in the clear), and the hiding claim batch and bank fold are not
modelled at it. -/
noncomputable def finish (t : FlatSt F) : FlatSt F :=
  FlatC.Ops.align (T := MTk E) (FlatC.finish (T := MTk E) (E.w 0) (3 + E.w 1 + E.w 2) t)

/-- **The flat verifier at the model**: on words it runs, the binding words absorbed, every run's
result applied in order, then the end. -/
theorem verify_eq (t : FlatSt F) (hw : FlatC.wordsOk (MTk E) = true) :
    FlatC.verify (T := MTk E) t =
      finish E ((runs E).foldl (fun t rr => runApply rr t) { t with log := t.log ++ bindLog E }) := by
  simp only [FlatC.verify, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, FlatC.rd]
  rw [runsFrom_eq, absorbFrom_eq, runs, List.foldl_map]
  rfl

/-- The state after binding and running, before the end. -/
noncomputable def mid : FlatSt F :=
  (runs E).foldl (fun t rr => runApply rr t) (⟨bindLog E, true, [], [], [], none, false⟩ : FlatSt F)

theorem mid_spec :
    (mid E).log = bindLog E ++ (runs E).flatMap (·.log) ∧
      (mid E).claims = (runs E).flatMap (·.claims) ∧
      (mid E).ok = (runs E).all (·.out.ok) := by
  obtain ⟨h1, h2, h3, -, -⟩ := fold_runs (runs E) (⟨bindLog E, true, [], [], [], none, false⟩ : FlatSt F)
  exact ⟨h1, by rw [mid, h2, List.nil_append], by rw [mid, h3, Bool.true_and]⟩

/-- **What the flat verifier computes**, from the start, on words it runs:
* the transcript's log is the binding words, then each run's counter, header words and receiver's
  log, then (ending `1`) the claim batch's log; the transcript is then aligned for the opening;
* the claims are every run's outputs at their lifted points, in order;
* ending `0`, it accepts iff every run's receiver accepts; ending `1`, iff besides the claims'
  points have the claim view's length and the claim batch accepts on them; the hiding ending `2`
  is refused at this model, whose runs are the transparent ones;
* ending `1`, the reduced claim is the claim batch's `(ρ, e)`, its point the claims' points and its
  starting values the claims' values. -/
theorem verify_spec (hw : FlatC.wordsOk (MTk E) = true) :
    let r := FlatC.verify (T := MTk E) FlatSt.init
    let cs := (runs E).flatMap (·.claims)
    let b := batchRun E cs
    r.aligned = true ∧ r.claims = cs ∧
    (E.w 0 ≠ 1 → r.log = bindLog E ++ (runs E).flatMap (·.log) ∧
      r.ok = ((runs E).all (·.out.ok) && E.w 0 != 2) ∧ r.reduced = none) ∧
    (E.w 0 = 1 →
      (r.ok = ((runs E).all (·.out.ok) && pointsOk E cs && b.st.ok)) ∧
      (pointsOk E cs = true →
        r.log = bindLog E ++ (runs E).flatMap (·.log) ++ b.log ∧
        r.reduced = some (reducedOf (E.cbEnv (cs.flatMap (·.1))) b.st))) := by
  intro r cs b
  have hr : r = finish E (mid E) := by
    simp only [r, verify_eq E _ hw, mid, FlatSt.init, List.nil_append]
  obtain ⟨h1, h2, h3⟩ := mid_spec E
  have hrd : (mid E).reduced = none := by
    simp only [mid]; exact (fold_runs (runs E) _).2.2.2.1
  rw [hr]
  by_cases hm : E.w 0 = 1
  · have hb : (E.w 0 == 1) = true := by simp [hm]
    simp only [finish, FlatC.finish, hb, ↓reduceIte, batch_def, align_def]
    refine ⟨trivial, ?_, fun h => absurd hm h, fun _ => ?_⟩
    · unfold batchSt; split <;> exact h2
    · unfold batchSt
      simp only [h2, cs, b]
      by_cases hp : pointsOk E ((runs E).flatMap (·.claims)) = true
      · simp only [hp, ↓reduceIte, h1, h3, Bool.and_true, List.append_assoc, true_implies]
        refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, false_implies, and_true]
  · have hb : (E.w 0 == 1) = false := by simp [hm]
    by_cases hh : E.w 0 = 2
    · have hb2 : (E.w 0 == 2) = true := by simp [hh]
      simp only [finish, FlatC.finish, hb, hb2, Bool.false_eq_true, ↓reduceIte, align_def, hbatch_def,
        fold_def]
      exact ⟨trivial, h2, fun _ => ⟨h1, by simp [hh], hrd⟩, fun h => absurd h hm⟩
    · have hb2 : (E.w 0 == 2) = false := by simp [hh]
      have hb2' : (E.w 0 != 2) = true := by simp [hh]
      simp only [finish, FlatC.finish, hb, hb2, Bool.false_eq_true, ↓reduceIte, align_def]
      exact ⟨trivial, h2, fun _ => ⟨h1, by rw [h3, hb2', Bool.and_true], hrd⟩, fun h => absurd h hm⟩

/-- **The flat verifier accepts**: the compiled sequence accepts at the model, and every challenge
in its log is the duplex's draw over everything absorbed before it, from the fresh transcript
`d0`. This is `Solana.SlotLeaf.FlatSystem.check` for the transparent path up to the opening,
which starts from `alignD (fsState E.lim r.log d0)` on the reduced claim (ending `1`) or on the
claims (ending `0`). -/
def Accepts [Permutation] (d0 : Duplex) : Prop :=
  (FlatC.verify (T := MTk E) FlatSt.init).ok = true ∧
    FsHolds E.lim (FlatC.verify (T := MTk E) FlatSt.init).log d0

end verify

#assert_std_axioms absorbFrom_eq claimsFrom_eq runAt_eq runsFrom_eq fold_runs verify_eq mid_spec
  verify_spec

end Dsig.Verifier.FlatCModel
