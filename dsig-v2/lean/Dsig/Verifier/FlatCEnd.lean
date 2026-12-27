import Dsig.Verifier.FlatCDraws
import Dsig.Verifier.FlatCModel

/-! # The compiled flat sequence, with the trust in Rust named

`FlatC.verifyC` (`fl_verify`) is `FlatC.verify` at `instTk cx`, whose operations are the bodiless
externs `fl_*` that `dsig-slab/src/flat_lean.rs` supplies over one evaluation (`Flat`, the
address `cx`). As `Dsig.Verifier.ClaimBatchCEnd`, `WiringCEnd`, `WordRowsCEnd` and `ArxCEnd` do
for the receivers, this module states what those externs must do, per call, in one named
hypothesis `OpsSound`, for the transparent endings (`0` and `1`), and concludes that when Rust's
evaluation did not fail the model's run (`FlatCModel.model`) accepts and Rust hands the opening
the model's claims.

The flat sequence's token carries nothing (every `fl_*` returns the token it was given: the
state is the evaluation's), so there are no handles here, and a call's clause is about what the
evaluation holds at its end:

* `FArena`: whether the evaluation did not fail, what each run handed on when it ended (its
  scratch list's values and the challenges it drew, by run index), the claims collected, and the
  claim batch's reduced claim.
* `Hom`, `verify_hom`: a map of tokens between two instances of `FlatC.Ops` with the same words
  that commutes with every operation carries `verify`.
* `Call.run`: run `k`'s receiver accepted at the model and handed on the model's scratch list and
  challenges. It is the receiver's own End theorem at run `k`'s arena (`WordRowsCEnd.accepts`,
  `IntMulCEnd.accepts`, `ArxCEnd.accepts`, `WiringCEnd.accepts`: `Dsig.Verifier.FlatCEndRuns`)
  together with the arena's record of its draws.
* `Call.claim`: the claim Rust appended is the last run's output `j` at its point (the glue's
  `fl_claim`, which assembles the point from the run's draws and the selector's bits).
* `Call.batch`: the claim batch on the claims so far accepted at the model and Rust's reduced
  claim is the model's (`ClaimBatchCEnd.accepts` at the batch's arena).
* `absorbWord`, `align`, `sealRun` have no clause: they act on Rust's transcript alone, whose
  contract is the transcript's (`FlatFS.FsHolds` of the log, the other half of
  `FlatCModel.Accepts`), not this module's. `hbatch`, `fold` and `fail` are never called by an
  evaluation of a transparent ending that did not fail (their clause is `False`).
* `pair`, `sndHom`, `run_model`, `OpsSound`, `accepts`: as in the receivers' End modules.

The hiding ending (`2`) is `Dsig.Verifier.FlatCHidEnd`. A hiding run's Rust values are carried, and a
product of two carried values is the proof's padded wire, so its clauses are read under a mask bank
at which the product facts hold. -/

namespace Dsig.Verifier.FlatCEnd

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS
open Dsig.Verifier.FlatCModel

set_option autoImplicit false

/-! ## A map of instances carries the sequence -/

section hom

/-- A map of tokens between two instances of the flat sequence's operations, with the same words,
that commutes with every operation. -/
structure Hom {T₁ T₂ : Type} [FlatC.Ops T₁] [FlatC.Ops T₂] (ψ : T₁ → T₂) : Prop where
  word : ∀ i, FlatC.Ops.word T₁ i = FlatC.Ops.word T₂ i
  absorbWord : ∀ t w, ψ (FlatC.Ops.absorbWord t w) = FlatC.Ops.absorbWord (ψ t) w
  align : ∀ t, ψ (FlatC.Ops.align t) = FlatC.Ops.align (ψ t)
  run : ∀ t k kind a b base sends prods,
    ψ (FlatC.Ops.run t k kind a b base sends prods) = FlatC.Ops.run (ψ t) k kind a b base sends prods
  sealRun : ∀ t, ψ (FlatC.Ops.sealRun t) = FlatC.Ops.sealRun (ψ t)
  claim : ∀ t j b n b' n' sel m, ψ (FlatC.Ops.claim t j b n b' n' sel m) = FlatC.Ops.claim (ψ t) j b n b' n' sel m
  batch : ∀ t, ψ (FlatC.Ops.batch t) = FlatC.Ops.batch (ψ t)
  hbatch : ∀ t o, ψ (FlatC.Ops.hbatch t o) = FlatC.Ops.hbatch (ψ t) o
  fold : ∀ t n, ψ (FlatC.Ops.fold t n) = FlatC.Ops.fold (ψ t) n
  fail : ∀ t, ψ (FlatC.Ops.fail t) = FlatC.Ops.fail (ψ t)

variable {T₁ T₂ : Type} [FlatC.Ops T₁] [FlatC.Ops T₂] {ψ : T₁ → T₂} (hψ : Hom ψ)
include hψ

theorem rd_hom (i : UInt64) : FlatC.rd T₁ i = FlatC.rd T₂ i := hψ.word i

theorem absorbFrom_hom (o e i : UInt64) (t : T₁) :
    ψ (FlatC.absorbFrom o e i t) = FlatC.absorbFrom o e i (ψ t) := by
  conv => lhs; rw [FlatC.absorbFrom]
  conv => rhs; rw [FlatC.absorbFrom]
  by_cases h : i < e
  · simp only [h, ↓reduceDIte]
    rw [absorbFrom_hom o e (i + 1), hψ.absorbWord, rd_hom hψ]
  · simp only [h, ↓reduceDIte]
termination_by (e - i).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem claimsFrom_hom (o c j : UInt64) (t : T₁) :
    ψ (FlatC.claimsFrom o c j t) = FlatC.claimsFrom o c j (ψ t) := by
  conv => lhs; rw [FlatC.claimsFrom]
  conv => rhs; rw [FlatC.claimsFrom]
  by_cases h : j < c
  · simp only [h, ↓reduceDIte]
    rw [claimsFrom_hom o c (j + 1), hψ.claim]
    simp only [rd_hom hψ]
  · simp only [h, ↓reduceDIte]
termination_by (c - j).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem runAt_hom (o k : UInt64) (t : T₁) : ψ (FlatC.runAt o k t) = FlatC.runAt o k (ψ t) := by
  simp only [FlatC.runAt]
  rw [claimsFrom_hom hψ, hψ.sealRun, hψ.run, absorbFrom_hom hψ, hψ.absorbWord]
  simp only [rd_hom hψ]

theorem runsFrom_hom (oT n k : UInt64) (t : T₁) :
    ψ (FlatC.runsFrom oT n k t) = FlatC.runsFrom oT n k (ψ t) := by
  conv => lhs; rw [FlatC.runsFrom]
  conv => rhs; rw [FlatC.runsFrom]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    rw [runsFrom_hom oT n (k + 1), runAt_hom hψ, rd_hom hψ]
  · simp only [h, ↓reduceDIte]
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem kindsOk_hom (oT n k : UInt64) : FlatC.kindsOk T₁ oT n k = FlatC.kindsOk T₂ oT n k := by
  conv => lhs; rw [FlatC.kindsOk]
  conv => rhs; rw [FlatC.kindsOk]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    rw [kindsOk_hom oT n (k + 1)]
    simp only [rd_hom hψ]
  · simp only [h, ↓reduceDIte]
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem wordsOk_hom : FlatC.wordsOk T₁ = FlatC.wordsOk T₂ := by
  simp only [FlatC.wordsOk, kindsOk_hom hψ, rd_hom hψ]

/-- **The flat sequence is straight-line in its operations**: a map of instances carries it. -/
theorem verify_hom (t : T₁) : ψ (FlatC.verify t) = FlatC.verify (ψ t) := by
  simp only [FlatC.verify, wordsOk_hom hψ]
  split
  · exact hψ.fail t
  · simp only [FlatC.finish, rd_hom hψ]
    rw [hψ.align]
    split
    · rw [hψ.batch, runsFrom_hom hψ, absorbFrom_hom hψ]
    · split
      · rw [hψ.fold, hψ.hbatch, runsFrom_hom hψ, absorbFrom_hom hψ]
      · rw [runsFrom_hom hψ, absorbFrom_hom hψ]

end hom

/-! ## What Rust's evaluation holds, and what each call must do -/

variable {F : Type} [LawfulField F]

/-- What Rust's flat evaluation (`flat_lean::Flat`) holds at its end: whether it did not fail,
run `k`'s scratch list's values and drawn challenges when that run ended, the claims collected
(points and values), and the claim batch's reduced claim. -/
structure FArena (F : Type) where
  ok : Bool
  runS : Nat → List F
  runCh : Nat → List F
  claims : List (List F × F)
  reduced : Option (List F × F)

/-- The last run's scratch values and challenges: nothing before the first run. -/
def FArena.last (A : FArena F) : Option Nat → List F × List F
  | none => ([], [])
  | some k => (A.runS k, A.runCh k)

namespace Call

variable (cx : UInt64) (E : FlatEnv F) (A : FArena F)

/-- `fl_run` of run `k`: its receiver accepted at the model, and what the run handed on (its
scratch list's values, the challenges it drew) is the model's. -/
def run (k kind a b : UInt64) : Prop :=
  (runOf E k kind a b).ok = true ∧ A.runS k.toNat = (runOf E k kind a b).s ∧
    A.runCh k.toNat = (runOf E k kind a b).ch

/-- `fl_claim`, appending Rust's claim number `pos`: output `j` of the last run (`cur`) at its
point. -/
def claim (j b n b' n' sel m : UInt64) (pos : Nat) (cur : Option Nat) : Prop :=
  A.claims[pos]? = some (claimOf (A.last cur).1 (A.last cur).2 j b n b' n' sel m)

/-- `fl_batch` on the claims `cs` collected so far: their points have the claim view's length,
the claim batch accepted at the model, and Rust's reduced claim is the model's. -/
def batch (cs : List (List F × F)) : Prop :=
  pointsOk E cs = true ∧ (batchRun E cs).st.ok = true ∧
    A.reduced = some (reducedOf (E.cbEnv (cs.flatMap (·.1))) (batchRun E cs).st)

end Call

/-! ## The paired run -/

section pair

/-- Rust's evaluation reads as the model's state `σ` after the run `cur`: every check so far
held, the claims so far are Rust's first claims, the last run's outputs are Rust's, and a reduced
claim is Rust's. -/
def Inv (A : FArena F) (σ : FlatSt F) (cur : Option Nat) : Prop :=
  σ.ok = true ∧ (∀ p, p < σ.claims.length → A.claims[p]? = σ.claims[p]?) ∧ (σ.s, σ.ch) = A.last cur ∧
    ∀ r, σ.reduced = some r → A.reduced = some r

/-- A token of the paired run: Rust's token, the model's state, the last run's index, and whether
every call that made it met its clause (then Rust's evaluation reads as the model's, `Inv`). -/
structure PT (A : FArena F) where
  t : UInt64
  σ : FlatSt F
  cur : Option Nat
  g : Prop
  inv : g → Inv A σ cur

/-- The tokens of the paired run of the evaluation `cx` against the model `E`. -/
abbrev PairT (_cx : UInt64) (_E : FlatEnv F) (A : FArena F) : Type := PT A

variable (cx : UInt64) (E : FlatEnv F) (A : FArena F)

/-- `run` in the paired run. -/
noncomputable def pRun (tk : PT A) (k kind a b base sends prods : UInt64) : PT A where
  t := FlatC.cRun cx tk.t k kind a b base sends prods
  σ := FlatC.Ops.run (T := MTk E) tk.σ k kind a b base sends prods
  cur := some k.toNat
  g := tk.g ∧ Call.run E A k kind a b
  inv := fun ⟨gt, hr, hs, hc⟩ => by
    obtain ⟨i1, i2, -, i4⟩ := tk.inv gt
    refine ⟨?_, i2, ?_, i4⟩
    · show (tk.σ.ok && (runOf E k kind a b).ok) = true
      rw [i1, hr]; rfl
    · show ((runOf E k kind a b).s, (runOf E k kind a b).ch) = (A.runS k.toNat, A.runCh k.toNat)
      rw [hs, hc]

/-- `claim` in the paired run. -/
def pClaim (tk : PT A) (j b n b' n' sel m : UInt64) : PT A where
  t := FlatC.cClaim cx tk.t j b n b' n' sel m
  σ := { tk.σ with claims := tk.σ.claims ++ [claimOf tk.σ.s tk.σ.ch j b n b' n' sel m] }
  cur := tk.cur
  g := tk.g ∧ Call.claim A j b n b' n' sel m tk.σ.claims.length tk.cur
  inv := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, i2, i3, i4⟩ := tk.inv gt
    refine ⟨i1, fun p hp => ?_, i3, i4⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hp
    rcases Nat.lt_or_ge p tk.σ.claims.length with hlt | hge
    · rw [List.getElem?_append_left hlt]; exact i2 p hlt
    · have hpe : p = tk.σ.claims.length := by omega
      subst hpe
      have hs : (A.last tk.cur).1 = tk.σ.s := by rw [← i3]
      have hch : (A.last tk.cur).2 = tk.σ.ch := by rw [← i3]
      rw [hc, hs, hch, List.getElem?_append_right (Nat.le_refl _)]
      simp

/-- `batch` in the paired run. -/
noncomputable def pBatch (tk : PT A) : PT A where
  t := FlatC.cBatch cx tk.t
  σ := batchSt E tk.σ
  cur := tk.cur
  g := tk.g ∧ Call.batch E A tk.σ.claims
  inv := fun ⟨gt, hp, hb, hr⟩ => by
    obtain ⟨i1, i2, i3, -⟩ := tk.inv gt
    unfold batchSt
    simp only [hp, ↓reduceIte]
    refine ⟨?_, i2, i3, fun r hrr => ?_⟩
    · show (tk.σ.ok && (batchRun E tk.σ.claims).st.ok) = true
      rw [i1, hb]; rfl
    · rw [hr]; exact hrr

/-- **The paired run's operations.** Each is the extern's call on Rust's token beside the model's
operation (`FlatCModel.model`) on its state, recording its `Call` clause; `word` (the control
flow) is the model's. -/
noncomputable instance pair : FlatC.Ops (PairT cx E A) where
  word := E.w
  absorbWord tk w := ⟨FlatC.cAbsorbWord cx tk.t w, FlatC.Ops.absorbWord (T := MTk E) tk.σ w, tk.cur, tk.g, tk.inv⟩
  align tk := ⟨FlatC.cAlign cx tk.t, FlatC.Ops.align (T := MTk E) tk.σ, tk.cur, tk.g, tk.inv⟩
  run := pRun cx E A
  sealRun tk := ⟨FlatC.cSeal cx tk.t, tk.σ, tk.cur, tk.g, tk.inv⟩
  claim := pClaim cx A
  batch := pBatch cx E A
  hbatch tk o := ⟨FlatC.cHBatch cx tk.t o, { tk.σ with ok := false }, tk.cur, False, False.elim⟩
  fold tk n := ⟨FlatC.cFold cx tk.t n, { tk.σ with ok := false }, tk.cur, False, False.elim⟩
  fail tk := ⟨FlatC.cFail cx tk.t, { tk.σ with ok := false }, tk.cur, False, False.elim⟩

/-- **The model's run is the paired run's second component.** -/
theorem sndHom : Hom (T₁ := PairT cx E A) (T₂ := MTk E) (fun tk => PT.σ tk) where
  word _ := rfl
  absorbWord _ _ := rfl
  align _ := rfl
  run _ _ _ _ _ _ _ _ := rfl
  sealRun _ := rfl
  claim _ _ _ _ _ _ _ _ := rfl
  batch _ := rfl
  hbatch _ _ := rfl
  fold _ _ := rfl
  fail _ := rfl

/-- The paired run's first token: the model's start at Rust's token `t0`. -/
def start (t0 : UInt64) : PT A :=
  ⟨t0, FlatSt.init, none, True, fun _ => ⟨rfl, fun _ hp => absurd hp (Nat.not_lt_zero _), rfl,
    fun _ hr => by simp [FlatSt.init] at hr⟩⟩

/-- The paired run of the flat sequence. -/
noncomputable def run (t0 : UInt64) : PT A := FlatC.verify (T := PairT cx E A) (start A t0)

/-- **The paired run's model component is `verify` at the model** (`verify_hom`). -/
theorem run_model (t0 : UInt64) : (run cx E A t0).σ = FlatC.verify (T := MTk E) FlatSt.init :=
  verify_hom (sndHom cx E A) (start A t0)

/-- **The trust in Rust's operations, for one evaluation of `fl_verify`** with a transparent
ending. `cx` is the evaluation, `E` the model's environment (the flat words, each run's
environment, the claim batch's), `A` what the evaluation holds at its end, `t0` the token
`fl_verify` is given.

* `word`: `fl_word` reads the words `E.w`.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause
  (each `fl_run` its receiver's End theorem and draw record, each `fl_claim` the glue's assembly
  of the point, `fl_batch` the claim batch's End theorem), and neither the hiding operations nor
  `fl_fail` was called.
* `done`: if the evaluation did not fail, Rust collected as many claims as the run appended.

Who discharges it: `flat_lean::Flat` and its driver `verify_transparent`, with the receivers'
own `OpsSound` for each run. -/
structure OpsSound (t0 : UInt64) : Prop where
  word : ∀ i, FlatC.cWord cx i = E.w i
  calls : A.ok = true → (run cx E A t0).g
  done : A.ok = true → A.claims.length = (run cx E A t0).σ.claims.length

/-- The paired run reads the words `fl_word` reads. -/
theorem pair_word {t0 : UInt64} (hs : OpsSound cx E A t0) (i : UInt64) :
    FlatC.Ops.word (PairT cx E A) i = FlatC.cWord cx i := (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, the claims Rust hands the
opening are the model's, and a reduced claim of the model's is Rust's. With
`FlatCModel.verify_spec` this is: every run's receiver accepted at its environment, and for the
batched ending the claim batch accepted on exactly those claims. The other half of
`FlatCModel.Accepts`, that the challenges are the transcript's, is the transcript's contract. -/
theorem accepts {t0 : UInt64} (hs : OpsSound cx E A t0) (hok : A.ok = true) :
    (FlatC.verify (T := MTk E) FlatSt.init).ok = true ∧
      A.claims = (FlatC.verify (T := MTk E) FlatSt.init).claims ∧
      ∀ r, (FlatC.verify (T := MTk E) FlatSt.init).reduced = some r → A.reduced = some r := by
  obtain ⟨i1, i2, -, i4⟩ := (run cx E A t0).inv (hs.calls hok)
  have hd := hs.done hok
  rw [run_model] at i1 i2 i4 hd
  refine ⟨i1, List.ext_getElem? fun p => ?_, i4⟩
  rcases Nat.lt_or_ge p (FlatC.verify (T := MTk E) FlatSt.init).claims.length with hlt | hge
  · exact i2 p hlt
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none hge]


open Dsig.Emit.Duplex (Permutation Duplex)
open Dsig.Verifier.FlatCDraws

/-- Replay the recorded absorbs and check all the words returned by draws.
The log is an argument so the replay can run on an actual recording. -/
def replayLog [Permutation] (lim : Limbs F) (log : List (TOp F)) (d0 : Duplex) : Bool :=
  decide ((Dsig.Emit.Duplex.run (log.flatMap (toOps lim)) d0).1 = log.flatMap (drawnWords lim))

theorem accepts_of_replay [Permutation] {t0 : UInt64} (hs : OpsSound cx E A t0)
    (hok : A.ok = true) (hl : E.lim.Lawful) (d0 : Duplex)
    (h : replayLog E.lim (FlatC.verify (T := MTk E) FlatSt.init).log d0 = true) :
    Accepts E d0 :=
  ⟨(accepts cx E A hs hok).1, (fsHolds_iff_run _ hl _ _).1.mpr (of_decide_eq_true h)⟩

theorem replayed_runs [Permutation] {t0 : UInt64} (hs : OpsSound cx E A t0)
    (hok : A.ok = true) (hl : E.lim.Lawful) (d0 : Duplex)
    (h : replayLog E.lim (FlatC.verify (T := MTk E) FlatSt.init).log d0 = true)
    (hw : FlatC.wordsOk (MTk E) = true) :
    ∀ k (hk : k < (runs E).length),
      ((runs E)[k]).out.ok = true ∧
      FsHolds E.lim ((runs E)[k]).log (before E d0 k) ∧
      ∃ k' kind a b, ((runs E)[k]).out = runOf E k' kind a b ∧
        (kind ≠ 2 → ((runs E)[k]).out.ch = fsDraws E.lim ((runs E)[k]).log (before E d0 k)) :=
  accepts_runs E d0 hw (accepts_of_replay cx E A hs hok hl d0 h)

end pair

#assert_std_axioms verify_hom sndHom run_model pair_word accepts

end Dsig.Verifier.FlatCEnd
