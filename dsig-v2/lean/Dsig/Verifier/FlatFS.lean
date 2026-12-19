import Dsig.Emit.Duplex
import Dsig.Verifier.WiringCRecv
import Dsig.Verifier.WiringCDyn
import Dsig.Verifier.WordRowsCRecv
import Dsig.Verifier.WordRowsCRun
import Dsig.Verifier.ClaimBatchCRecv
import Dsig.Verifier.IntMulCRecord
import Dsig.Verifier.ArxCSound
import Dsig.Verifier.ArxCRecord

/-! # The compiled receivers on one transcript: the logging instances

Each compiled receiver's model (`WiringCDyn.model`, `WordRowsCDyn.model`, `ClaimBatchCDyn.model`,
`IntMulCSound.model`) takes its challenges as a given list `env.ch` and absorbs nothing. Here each
receiver's class gets a second instance at the same environment whose token also keeps the
transcript's log (`Sh`): what the operation absorbs (the limb words of every value received or
absorbed, every word absorbed) and every challenge it pushes. Every operation is the model's on
the token's `st`, so the projection `Sh.st` is a map of instances (`wiringHom`, `wordRowsHom`,
`claimBatchHom`, `intMulHom`, `arxHom`, each field `rfl`), and each module's own `receive_hom`
gives that the run of the SAME compiled `receive` at the logging instance is, on `st`, the model's
run: `wiring_st`, `wordRows_st`, `claimBatch_st`, `intMul_st`, `arx_st`.

The log is what the flat verifier (`Dsig.Verifier.FlatC.verify`, `Dsig.Verifier.FlatCModel`)
hands to the transcript. `FsHolds lim log d0` says that replaying it on the word duplex
(`Dsig.Emit.Duplex`, the transcript `BinTranscript` runs and `BinPcsVerify.Transcript.duplex`
wraps) from `d0`, every logged challenge is the decoding of the `lim.width` words the duplex draws
there: the challenges are the transcript's, not given. `fsHolds_iff_run` states it as the port
relation of `Dsig.Verifier.LeafLay.TranscriptHolds`: the words `Duplex.run` draws over the log's
schedule are the logged challenges' limbs.

The field is a parameter: `Limbs F` is how an element is absorbed (`enc`, its limb words, `c₀`
first, as `BinTranscript::absorb_ext`) and drawn (`dec` of `width` drawn words, as
`challenge_field`); `GF(2^320)` has five limbs and `GF(2^192)` three. -/

namespace Dsig.Verifier.FlatFS

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Emit.Duplex (Duplex Permutation)

set_option autoImplicit false

/-- How a field element meets the transcript: absorbed as `enc` (its limb words), drawn as `dec`
of `width` words. -/
structure Limbs (F : Type) where
  width : Nat
  enc : F → List UInt64
  dec : List UInt64 → F

/-- Limbs that are a bijection between elements and `width`-word strings (every word string is
canonical, as for the binary fields' limb encodings). -/
structure Limbs.Lawful {F : Type} (lim : Limbs F) : Prop where
  enc_len : ∀ v, (lim.enc v).length = lim.width
  dec_enc : ∀ v, lim.dec (lim.enc v) = v
  enc_dec : ∀ ws, ws.length = lim.width → lim.enc (lim.dec ws) = ws

/-- An entry of the transcript's log: a word absorbed, or a challenge drawn (its value). -/
inductive TOp (F : Type) where
  | absorb (w : UInt64)
  | draw (v : F)

/-- The log entries of absorbing the values `vs`. -/
def absorbVals {F : Type} (lim : Limbs F) (vs : List F) : List (TOp F) :=
  vs.flatMap fun v => (lim.enc v).map .absorb

/-- A token of a logging instance: the model's state and the transcript's log. -/
structure Sh (S F : Type) where
  st : S
  log : List (TOp F)

/-! ## The transcript the log stands for -/

/-- `n` words drawn from the duplex. -/
def drawN [Permutation] : Nat → Duplex → List UInt64 × Duplex
  | 0, d => ([], d)
  | n + 1, d =>
    let (w, d1) := Dsig.Emit.Duplex.draw d
    let (ws, d2) := drawN n d1
    (w :: ws, d2)

section fs

variable {F : Type} [Permutation] (lim : Limbs F)

/-- **The challenges are the transcript's**: replaying the log on the duplex from `d`, every
logged challenge is `dec` of the `width` words drawn at its place. -/
def FsHolds : List (TOp F) → Duplex → Prop
  | [], _ => True
  | .absorb w :: l, d => FsHolds l (Dsig.Emit.Duplex.absorb d w)
  | .draw v :: l, d => lim.dec (drawN lim.width d).1 = v ∧ FsHolds l (drawN lim.width d).2

/-- The duplex after replaying the log from `d` (draws read `width` words each). -/
def fsState : List (TOp F) → Duplex → Duplex
  | [], d => d
  | .absorb w :: l, d => fsState l (Dsig.Emit.Duplex.absorb d w)
  | .draw _ :: l, d => fsState l (drawN lim.width d).2

/-- The duplex schedule of a log entry. -/
def toOps : TOp F → List Dsig.Emit.Duplex.Op
  | .absorb w => [.absorb w]
  | .draw _ => List.replicate lim.width .draw

/-- The words a log entry's challenge is drawn as. -/
def drawnWords : TOp F → List UInt64
  | .absorb _ => []
  | .draw v => lim.enc v

theorem fsHolds_append (l₁ l₂ : List (TOp F)) (d : Duplex) :
    FsHolds lim (l₁ ++ l₂) d ↔ FsHolds lim l₁ d ∧ FsHolds lim l₂ (fsState lim l₁ d) := by
  induction l₁ generalizing d with
  | nil => simp [FsHolds, fsState]
  | cons e l ih =>
    cases e with
    | absorb w => simp only [List.cons_append, FsHolds, fsState, ih]
    | draw v => simp only [List.cons_append, FsHolds, fsState, ih, and_assoc]

theorem fsState_append (l₁ l₂ : List (TOp F)) (d : Duplex) :
    fsState lim (l₁ ++ l₂) d = fsState lim l₂ (fsState lim l₁ d) := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons e l ih => cases e <;> simp only [List.cons_append, fsState, ih]

theorem run_append (a b : List Dsig.Emit.Duplex.Op) (d : Duplex) :
    Dsig.Emit.Duplex.run (a ++ b) d =
      ((Dsig.Emit.Duplex.run a d).1 ++ (Dsig.Emit.Duplex.run b (Dsig.Emit.Duplex.run a d).2).1,
        (Dsig.Emit.Duplex.run b (Dsig.Emit.Duplex.run a d).2).2) := by
  induction a generalizing d with
  | nil => rfl
  | cons o a ih =>
    cases o with
    | absorb w => simp only [List.cons_append, Dsig.Emit.Duplex.run, ih]
    | draw => simp only [List.cons_append, Dsig.Emit.Duplex.run, ih, List.cons_append]

theorem run_drawN (n : Nat) (d : Duplex) :
    Dsig.Emit.Duplex.run (List.replicate n .draw) d = drawN n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, Dsig.Emit.Duplex.run, drawN, ih]

theorem drawN_length (n : Nat) (d : Duplex) : (drawN n d).1.length = n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp only [drawN, List.length_cons, ih]

/-- **The port relation.** With lawful limbs, the challenges are the transcript's exactly when the
duplex, run on the log's schedule, draws the logged challenges' limbs (the form of
`LeafLay.TranscriptHolds`), and it ends where the log's replay ends. -/
theorem fsHolds_iff_run (hl : lim.Lawful) (log : List (TOp F)) (d : Duplex) :
    (FsHolds lim log d ↔
      (Dsig.Emit.Duplex.run (log.flatMap (toOps lim)) d).1 = log.flatMap (drawnWords lim)) ∧
      (Dsig.Emit.Duplex.run (log.flatMap (toOps lim)) d).2 = fsState lim log d := by
  induction log generalizing d with
  | nil => simp [FsHolds, fsState, Dsig.Emit.Duplex.run]
  | cons e l ih =>
    cases e with
    | absorb w =>
      simp only [List.flatMap_cons, toOps, List.singleton_append, Dsig.Emit.Duplex.run, drawnWords,
        List.nil_append, FsHolds, fsState]
      exact ih _
    | draw v =>
      simp only [List.flatMap_cons, toOps, drawnWords, FsHolds, fsState]
      rw [run_append, run_drawN]
      obtain ⟨h1, h2⟩ := ih (drawN lim.width d).2
      refine ⟨?_, h2⟩
      rw [h1]
      constructor
      · rintro ⟨hv, hr⟩
        rw [hr, ← hv, hl.enc_dec _ (drawN_length _ _)]
      · intro h
        have hlen : (drawN lim.width d).1.length = (lim.enc v).length := by
          rw [drawN_length, hl.enc_len]
        obtain ⟨ha, hb⟩ := List.append_inj h hlen
        exact ⟨by rw [ha, hl.dec_enc], hb⟩

end fs

/-! ## Wiring -/

section wiring

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.WiringC (RecvOps)

/-- The handles of the wiring's logging instance at `env`. -/
def WiH (_ : WiringCDyn.Env F) (_ : Limbs F) : Type := F

noncomputable instance wiShadow (env : WiringCDyn.Env F) (lim : Limbs F) :
    RecvOps (WiH env lim) (Sh (WiringCDyn.St F) F) where
  mul := (WiringCDyn.model env).mul
  add := (WiringCDyn.model env).add
  zero := (WiringCDyn.model env).zero
  one := (WiringCDyn.model env).one
  coord := (WiringCDyn.model env).coord
  eq := (WiringCDyn.model env).eq
  word := (WiringCDyn.model env).word
  push t h := { t with st := (WiringCDyn.model env).push t.st h }
  get t i := (WiringCDyn.model env).get t.st i
  len t := (WiringCDyn.model env).len t.st
  isZero := (WiringCDyn.model env).isZero
  addEqMul := (WiringCDyn.model env).addEqMul
  recv t tag k :=
    let st := (WiringCDyn.model env).recv t.st tag k
    ⟨st, t.log ++ absorbVals lim (st.s.drop t.st.s.length)⟩
  draw t := ⟨(WiringCDyn.model env).draw t.st, t.log ++ [.draw (env.ch.getD t.st.d zero)]⟩
  assertZero t h := { t with st := (WiringCDyn.model env).assertZero t.st h }

/-- The projection to the model is a map of instances. -/
theorem wiringHom (env : WiringCDyn.Env F) (lim : Limbs F) :
    WiringCRecv.RHom (H₁ := WiH env lim) (H₂ := WiringCDyn.Model env) (fun x => x)
      (Sh.st (S := WiringCDyn.St F) (F := F)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, addEqMul := fun _ _ _ _ _ => rfl,
    recv := fun _ _ _ => rfl, draw := fun _ => rfl, assertZero := fun _ _ => rfl }

/-- **The wiring's compiled receiver on the transcript is its model run.** -/
theorem wiring_st (env : WiringCDyn.Env F) (lim : Limbs F) (t : Sh (WiringCDyn.St F) F) (bw nB : UInt64) :
    (WiringC.receive (H := WiH env lim) t bw nB).st = WiringC.receive (H := WiringCDyn.Model env) t.st bw nB :=
  WiringCRecv.receive_hom (wiringHom env lim) t bw nB

end wiring

/-! ## Word rows -/

section wordRows

variable {F : Type} [LawfulField F]

open Dsig.Verifier.WordRowsC (RecvOps)

/-- The handles of the word rows' logging instance at `env`. -/
def WrH (_ : WordRowsCDyn.Env F) (_ : Limbs F) : Type := F

noncomputable instance wrShadow (env : WordRowsCDyn.Env F) (lim : Limbs F) :
    RecvOps (WrH env lim) (Sh (WordRowsCDyn.St F) F) where
  mul := (WordRowsCDyn.model env).mul
  add := (WordRowsCDyn.model env).add
  zero := (WordRowsCDyn.model env).zero
  one := (WordRowsCDyn.model env).one
  coord := (WordRowsCDyn.model env).coord
  eq := (WordRowsCDyn.model env).eq
  word := (WordRowsCDyn.model env).word
  push t h := { t with st := (WordRowsCDyn.model env).push t.st h }
  get t i := (WordRowsCDyn.model env).get t.st i
  len t := (WordRowsCDyn.model env).len t.st
  isZero := (WordRowsCDyn.model env).isZero
  addEqMul := (WordRowsCDyn.model env).addEqMul
  strideSum t zb K wb n base stride count :=
    { t with st := (WordRowsCDyn.model env).strideSum t.st zb K wb n base stride count }
  recv t tag k :=
    let st := (WordRowsCDyn.model env).recv t.st tag k
    ⟨st, t.log ++ absorbVals lim (st.s.drop t.st.s.length)⟩
  draw t := ⟨(WordRowsCDyn.model env).draw t.st, t.log ++ [.draw (env.ch.getD t.st.d zero)]⟩
  assertZero t h := { t with st := (WordRowsCDyn.model env).assertZero t.st h }
  node := (WordRowsCDyn.model env).node
  inv := (WordRowsCDyn.model env).inv

theorem wordRowsHom (env : WordRowsCDyn.Env F) (lim : Limbs F) :
    WordRowsCRecv.RHom (H₁ := WrH env lim) (H₂ := WordRowsCDyn.Model env) (fun x => x)
      (Sh.st (S := WordRowsCDyn.St F) (F := F)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, addEqMul := fun _ _ _ _ _ => rfl,
    strideSum := fun _ _ _ _ _ _ _ _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl, node := fun _ => rfl, inv := rfl }

/-- **The word rows' compiled receiver on the transcript is its model run.** -/
theorem wordRows_st (env : WordRowsCDyn.Env F) (lim : Limbs F) (t : Sh (WordRowsCDyn.St F) F) :
    (WordRowsC.receive (H := WrH env lim) t).st = WordRowsC.receive (H := WordRowsCDyn.Model env) t.st :=
  WordRowsCRecv.receive_hom (wordRowsHom env lim)
    (WordRowsCRun.recvOk_words (H₁ := WrH env lim) (H₂ := WordRowsCDyn.Model env) fun _ => rfl) t

end wordRows

/-! ## The claim batch -/

section claimBatch

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.ClaimBatchC (RecvOps)

/-- The handles of the claim batch's logging instance at `env`. -/
def CbH (_ : ClaimBatchCDyn.Env F) (_ : Limbs F) : Type := F

noncomputable instance cbShadow (env : ClaimBatchCDyn.Env F) (lim : Limbs F) :
    RecvOps (CbH env lim) (Sh (ClaimBatchCDyn.St F) F) where
  mul := (ClaimBatchCDyn.model env).mul
  add := (ClaimBatchCDyn.model env).add
  zero := (ClaimBatchCDyn.model env).zero
  one := (ClaimBatchCDyn.model env).one
  coord := (ClaimBatchCDyn.model env).coord
  eq := (ClaimBatchCDyn.model env).eq
  word := (ClaimBatchCDyn.model env).word
  push t h := { t with st := (ClaimBatchCDyn.model env).push t.st h }
  get t i := (ClaimBatchCDyn.model env).get t.st i
  len t := (ClaimBatchCDyn.model env).len t.st
  isZero := (ClaimBatchCDyn.model env).isZero
  recv t tag k :=
    let st := (ClaimBatchCDyn.model env).recv t.st tag k
    ⟨st, t.log ++ absorbVals lim (st.s.drop t.st.s.length)⟩
  draw t := ⟨(ClaimBatchCDyn.model env).draw t.st, t.log ++ [.draw (env.ch.getD t.st.d zero)]⟩
  assertZero t h := { t with st := (ClaimBatchCDyn.model env).assertZero t.st h }
  absorb t _ h := { t with log := t.log ++ absorbVals lim [h] }
  absorbWord t _ w := { t with log := t.log ++ [.absorb w] }

theorem claimBatchHom (env : ClaimBatchCDyn.Env F) (lim : Limbs F) :
    ClaimBatchCRecv.RHom (H₁ := CbH env lim) (H₂ := ClaimBatchCDyn.Model env) (fun x => x)
      (Sh.st (S := ClaimBatchCDyn.St F) (F := F)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl, absorb := fun _ _ _ => rfl, absorbWord := fun _ _ _ => rfl }

/-- **The claim batch's compiled receiver on the transcript is its model run.** -/
theorem claimBatch_st (env : ClaimBatchCDyn.Env F) (lim : Limbs F) (t : Sh (ClaimBatchCDyn.St F) F)
    (K : UInt64) (defer : Bool) :
    (ClaimBatchC.receive (H := CbH env lim) t K defer).st =
      ClaimBatchC.receive (H := ClaimBatchCDyn.Model env) t.st K defer :=
  ClaimBatchCRecv.receive_hom (claimBatchHom env lim) t K defer

end claimBatch

/-! ## The multiplier -/

section intMul

variable {F : Type} [LawfulCommRing F]

/-- The handles of the multiplier's logging instance at `env`. -/
def ImH (_ : IntMulCSound.Env F) (_ : Limbs F) : Type := F

noncomputable instance imShadow (env : IntMulCSound.Env F) (lim : Limbs F) :
    IntMulC.Ops (ImH env lim) (Sh (IntMulCSound.St F) F) where
  mul := (IntMulCSound.model env).mul
  add := (IntMulCSound.model env).add
  sub := (IntMulCSound.model env).sub
  zero := (IntMulCSound.model env).zero
  one := (IntMulCSound.model env).one
  isZero := (IntMulCSound.model env).isZero
  frob := (IntMulCSound.model env).frob
  gpow := (IntMulCSound.model env).gpow
  basis := (IntMulCSound.model env).basis
  eqIdx t := (IntMulCSound.model env).eqIdx t.st
  word := (IntMulCSound.model env).word
  push t h := { t with st := (IntMulCSound.model env).push t.st h }
  get t i := (IntMulCSound.model env).get t.st i
  len t := (IntMulCSound.model env).len t.st
  recv t tag k :=
    let st := (IntMulCSound.model env).recv t.st tag k
    ⟨st, t.log ++ absorbVals lim (st.s.drop t.st.s.length)⟩
  draw t := ⟨(IntMulCSound.model env).draw t.st, t.log ++ [.draw (env.ch.getD t.st.d zero)]⟩
  assertZero t h := { t with st := (IntMulCSound.model env).assertZero t.st h }

theorem intMulHom (env : IntMulCSound.Env F) (lim : Limbs F) :
    IntMulCRecord.Hom (H₁ := ImH env lim) (H₂ := IntMulCSound.Model env) (fun x => x)
      (Sh.st (S := IntMulCSound.St F) (F := F)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, sub := fun _ _ => rfl, zero := rfl, one := rfl,
    frob := fun _ _ => rfl, gpow := fun _ => rfl, basis := fun _ _ => rfl,
    eqIdx := fun _ _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl,
    get := fun _ _ => rfl, len := fun _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl }

/-- **The multiplier's compiled receiver on the transcript is its model run.** -/
theorem intMul_st (env : IntMulCSound.Env F) (lim : Limbs F) (t : Sh (IntMulCSound.St F) F) :
    (IntMulC.receive (H := ImH env lim) t).st = IntMulC.receive (H := IntMulCSound.Model env) t.st :=
  IntMulCRecord.receive_hom (intMulHom env lim) t

end intMul

/-! ## The hash prover -/

section arx

variable {F : Type} [LawfulField F]

/-- The handles of the hash prover's logging instance at `env`. -/
def AxH (_ : ArxCSound.Env F) (_ : Limbs F) : Type := F

noncomputable instance axShadow (env : ArxCSound.Env F) (lim : Limbs F) :
    ArxC.Ops (AxH env lim) (Sh (ArxCSound.St F) F) where
  mul := (ArxCSound.model env).mul
  add := (ArxCSound.model env).add
  sub := (ArxCSound.model env).sub
  zero := (ArxCSound.model env).zero
  one := (ArxCSound.model env).one
  inv := (ArxCSound.model env).inv
  node := (ArxCSound.model env).node
  skipPt := (ArxCSound.model env).skipPt
  pinPt := (ArxCSound.model env).pinPt
  eqIdx t := (ArxCSound.model env).eqIdx t.st
  word := (ArxCSound.model env).word
  push t h := { t with st := (ArxCSound.model env).push t.st h }
  get t i := (ArxCSound.model env).get t.st i
  len t := (ArxCSound.model env).len t.st
  recv t tag k :=
    let st := (ArxCSound.model env).recv t.st tag k
    ⟨st, t.log ++ absorbVals lim (st.s.drop t.st.s.length)⟩
  draw t := ⟨(ArxCSound.model env).draw t.st, t.log ++ [.draw (env.ch.getD t.st.d zero)]⟩
  assertZero t h := { t with st := (ArxCSound.model env).assertZero t.st h }
  eqPush t b n := { t with st := (ArxCSound.model env).eqPush t.st b n }
  dot t := (ArxCSound.model env).dot t.st
  vadd t x y z n := { t with st := (ArxCSound.model env).vadd t.st x y z n }
  msum t := (ArxCSound.model env).msum t.st

theorem arxHom (env : ArxCSound.Env F) (lim : Limbs F) :
    ArxCRecord.Hom (H₁ := AxH env lim) (H₂ := ArxCSound.Model env) (fun x => x)
      (Sh.st (S := ArxCSound.St F) (F := F)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, sub := fun _ _ => rfl, zero := rfl, one := rfl,
    inv := fun _ => rfl, node := fun _ => rfl, skipPt := fun _ => rfl, pinPt := fun _ => rfl,
    eqIdx := fun _ _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl, assertZero := fun _ _ => rfl,
    eqPush := fun _ _ _ => rfl, dot := fun _ _ _ _ => rfl, vadd := fun _ _ _ _ _ => rfl,
    msum := fun _ _ _ _ => rfl }

/-- **The hash prover's compiled receiver on the transcript is its model run.** -/
theorem arx_st (env : ArxCSound.Env F) (lim : Limbs F) (t : Sh (ArxCSound.St F) F) :
    (ArxC.receive (H := AxH env lim) t).st = ArxC.receive (H := ArxCSound.Model env) t.st :=
  ArxCRecord.receive_hom (arxHom env lim) t

end arx

#assert_std_axioms fsHolds_append fsState_append run_append run_drawN drawN_length fsHolds_iff_run
#assert_std_axioms wiring_st wordRows_st claimBatch_st intMul_st arx_st

end Dsig.Verifier.FlatFS
