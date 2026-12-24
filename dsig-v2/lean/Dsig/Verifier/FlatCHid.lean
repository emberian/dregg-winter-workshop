import Dsig.Verifier.FlatFS

/-! # The compiled receivers in the hiding mode, and their value under the mask bank

In the hiding mode (`dsig-slab` `hidden::Recorder`) a receiver's run carries values: what the
prover sends is padded by a slot of the mask bank (the wire value `v` stands for `v + b(s)`), a
check of a carried value is a query on the bank that the opening proves later, and a check of a
public value is decided at once. Here each compiled receiver's class (`WiringC.RecvOps`,
`WordRowsC.RecvOps`, `ClaimBatchC.RecvOps`, `IntMulC.Ops`, `ArxC.Ops`) gets a hiding instance whose handles
are `BH F`: a public value, or a carried one given by its value as a function of the bank. Its
token keeps the transcript's log (`Sh`), as the logging instances of `FlatFS` do, and the queries
recorded so far.

* `BH`, `BH.eval b`: a handle and its value under the bank `b`; `BH.lift` applies a function of
  field values pointwise (carried when an argument is), so `eval_lift` holds for every operation.
* `HSt`: the scratch list, the challenges drawn, the verdict of the public checks, the queries.
* `wiHid`, `wrHid`, `cbHid`, `imHid`, `axHid`: the hiding instances. A received value is `pad v s`, or
  public, from the environment's wire values and bank slots `Ph` (`hrecv`); the log absorbs the
  wire values.
* `toWi b`, `toWr b`, `toCb b`, `toIm b`, `toAx b`: the clear state the hiding state stands for under the
  bank `b`: the scratch list evaluated, the verdict joined with every query's value being zero.
* `wiring_hid`, `wordRows_hid`, `claimBatch_hid`, `intMul_hid`, `arx_hid`: **the hiding run of the same
  compiled `receive`, evaluated under the bank, is the model run at the clear environment**
  (`clear b`: each received value `v + b(s)`), by each module's `receive_hom`. So the hiding
  run's public checks hold and its queries are zero under `b` exactly when the clear run accepts.

The public part of a carried value (`BH.pubv`) is what `absorb` logs (the claim batch absorbs its
claims' values as the mode binds them). For a product of two carried values the Rust takes the
proof's padded product wire, whose public part is that wire; this model's `mul` takes no token,
so its public part is the product of the public parts. That enters only the log's absorbed
words, never a verdict or a value under the bank; the products' values are what the product check
(`Dsig.Verifier.SealCModel.check_binds`) binds.

The wiring, the word rows and the claim batch skip work at a zero (`isZero`). They ask it only of
products and sums of the point's coordinates, which are public, and the Rust arena answers exactly
for a public value. So the instances take the bank `b` and their test is the exact one of the
value under it (`zeroB`); on a public handle no bank enters it. A message sent in the clear (the
multiplier's columns, the claim batch's last value) has no slot in `Ph` and is received public
(`BH.wire`). -/

namespace Dsig.Verifier.FlatCHid

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Handles -/

section handles

variable {F : Type} [LawfulCommRing F]

/-- A handle of the hiding mode: carried or public, its public part (the value itself when
public), and its value as a function of the mask bank. -/
structure BH (F : Type) where
  car : Bool
  pubv : F
  v : (Nat → F) → F

/-- The handle's value under the bank `b`. -/
def BH.eval (b : Nat → F) (h : BH F) : F := if h.car then h.v b else h.pubv

/-- A public value. -/
def BH.pub (c : F) : BH F := ⟨false, c, fun _ => c⟩

/-- The wire value `v` padded by bank slot `s`: `v + b(s)`. -/
def BH.pad (v : F) (s : Nat) : BH F := ⟨true, v, fun b => add v (b s)⟩

/-- A function of field values applied to handles: carried when an argument is. -/
def BH.lift (cs : List (BH F)) (g : List F → F) : BH F :=
  ⟨cs.any (·.car), g (cs.map (·.pubv)), fun b => g (cs.map (BH.eval b))⟩

/-- `g` of two handles. -/
def BH.lift2 (a c : BH F) (g : F → F → F) : BH F :=
  BH.lift [a, c] fun l => g (l.getD 0 zero) (l.getD 1 zero)

/-- `g` of one handle. -/
def BH.lift1 (a : BH F) (g : F → F) : BH F := BH.lift [a] fun l => g (l.getD 0 zero)

@[simp] theorem eval_pub (b : Nat → F) (c : F) : (BH.pub c).eval b = c := rfl
@[simp] theorem eval_pad (b : Nat → F) (v : F) (s : Nat) : (BH.pad v s).eval b = add v (b s) := rfl

theorem eval_lift (b : Nat → F) (cs : List (BH F)) (g : List F → F) :
    (BH.lift cs g).eval b = g (cs.map (BH.eval b)) := by
  unfold BH.lift BH.eval
  by_cases h : cs.any (·.car) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hc' : c.car = false := by
      cases hcc : c.car
      · rfl
      · exact absurd (List.any_eq_true.2 ⟨c, hc, hcc⟩) h
    simp [hc']

@[simp] theorem eval_lift2 (b : Nat → F) (a c : BH F) (g : F → F → F) :
    (BH.lift2 a c g).eval b = g (a.eval b) (c.eval b) := by
  unfold BH.lift2; rw [eval_lift]; rfl

@[simp] theorem eval_lift1 (b : Nat → F) (a : BH F) (g : F → F) :
    (BH.lift1 a g).eval b = g (a.eval b) := by
  unfold BH.lift1; rw [eval_lift]; rfl

theorem eval_of_pub (b : Nat → F) (h : BH F) (hc : h.car = false) : h.eval b = h.pubv := by
  simp [BH.eval, hc]

/-- Entry `i` of a scratch list of handles, public zero past its end. -/
def getH (l : List (BH F)) (i : Nat) : BH F := l.getD i (BH.pub zero)

theorem eval_getH (b : Nat → F) (l : List (BH F)) (i : Nat) :
    (getH l i).eval b = (l.map (BH.eval b)).getD i zero := by
  unfold getH
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- A received wire value: padded by its bank slot, or public when the message is sent in the clear
(the multiplier's columns, the claim batch's last value). -/
def BH.wire (p : F × Option Nat) : BH F :=
  match p.2 with
  | some s => BH.pad p.1 s
  | none => BH.pub p.1

/-- A received wire value under the bank. -/
def padv (b : Nat → F) (p : F × Option Nat) : F :=
  match p.2 with
  | some s => add p.1 (b s)
  | none => p.1

theorem eval_wire (b : Nat → F) (p : F × Option Nat) : (BH.wire p).eval b = padv b p := by
  obtain ⟨v, s⟩ := p; cases s <;> rfl

/-- The exact zero test. -/
noncomputable def zeroB (v : F) : Bool := @decide (v = zero) (Classical.propDecidable _)

theorem zeroB_ok (v : F) (h : zeroB v = true) : v = zero := @of_decide_eq_true _ (Classical.propDecidable _) h

/-- Received value `i` of the message `l` (wire values with their slots), public zero past it. -/
def rcv (l : List (F × Option Nat)) (i : Nat) : BH F :=
  match l[i]? with
  | some p => BH.wire p
  | none => BH.pub zero

theorem eval_rcv (b : Nat → F) (l : List (F × Option Nat)) (i : Nat) :
    (rcv l i).eval b = (l.map (padv b)).getD i zero := by
  unfold rcv
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some p => exact eval_wire b p

/-- Every query's value under the bank is zero. -/
noncomputable def qsOk (b : Nat → F) (qs : List (BH F)) : Bool :=
  qs.all fun q => @decide (q.eval b = zero) (Classical.propDecidable _)

theorem qsOk_append (b : Nat → F) (qs : List (BH F)) (h : BH F) :
    qsOk b (qs ++ [h]) = (qsOk b qs && @decide (h.eval b = zero) (Classical.propDecidable _)) := by
  simp [qsOk, List.all_append]

/-- The hiding state: the scratch list, the challenges drawn, the verdict of the public checks,
the queries recorded (each states that its value under the bank is zero), and the messages
received (the hash prover's receiver numbers its messages by this count). -/
structure HSt (F : Type) where
  s : List (BH F)
  d : Nat
  ok : Bool
  qs : List (BH F)
  n : Nat

/-- The empty hiding state. -/
def HSt.init : HSt F := ⟨[], 0, true, [], 0⟩

end handles

/-! ## The operations every hiding instance shares -/

section shared

variable {F : Type} [LawfulCommRing F]

/-- Push a handle. -/
def hpush (t : Sh (HSt F) F) (h : BH F) : Sh (HSt F) F := { t with st := { t.st with s := t.st.s ++ [h] } }

/-- Receive the next `k` values of message `tag` (wire values and slots `Ph`): pushed padded, their
wire values absorbed. -/
def hrecv (lim : Limbs F) (ch : List F) (Ph : List F → Nat → List (F × Option Nat)) (t : Sh (HSt F) F)
    (tag k : UInt64) : Sh (HSt F) F :=
  let l := (List.range k.toNat).map fun i => rcv (Ph (ch.take t.st.d) tag.toNat) i
  ⟨{ t.st with s := t.st.s ++ l }, t.log ++ absorbVals lim (l.map (·.pubv))⟩

/-- Draw the next challenge: pushed public, logged. -/
def hdraw (ch : List F) (t : Sh (HSt F) F) : Sh (HSt F) F :=
  ⟨{ t.st with s := t.st.s ++ [BH.pub (ch.getD t.st.d zero)], d := t.st.d + 1 },
    t.log ++ [.draw (ch.getD t.st.d zero)]⟩

/-- Check `h = 0`: a query on the bank when carried, decided when public. -/
noncomputable def hassert (t : Sh (HSt F) F) (h : BH F) : Sh (HSt F) F :=
  if h.car then { t with st := { t.st with qs := t.st.qs ++ [h] } }
  else { t with st := { t.st with ok := t.st.ok && @decide (h.pubv = zero) (Classical.propDecidable _) } }

/-- The clear message of `Ph` under the bank: each padded value `v + b(s)`, each public one itself. -/
def clearP (b : Nat → F) (Ph : List F → Nat → List (F × Option Nat)) (c : List F) (tag : Nat) : List F :=
  (Ph c tag).map (padv b)

theorem recv_eval (b : Nat → F) (lim : Limbs F) (ch : List F) (Ph : List F → Nat → List (F × Option Nat))
    (t : Sh (HSt F) F) (tag k : UInt64) :
    (hrecv lim ch Ph t tag k).st.s.map (BH.eval b) = t.st.s.map (BH.eval b) ++
      (List.range k.toNat).map fun i => (clearP b Ph (ch.take t.st.d) tag.toNat).getD i zero := by
  simp only [hrecv, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact eval_rcv b _ i

theorem assert_ok (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    ((hassert t h).st.ok && qsOk b (hassert t h).st.qs) =
      ((t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)) := by
  unfold hassert
  by_cases hc : h.car = true
  · simp only [hc, ↓reduceIte, qsOk_append, Bool.and_assoc]
  · have hc' : h.car = false := by simpa using hc
    have he := eval_of_pub b h hc'
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rw [he]
    cases t.st.ok <;> cases qsOk b t.st.qs <;> simp

theorem assert_s (t : Sh (HSt F) F) (h : BH F) : (hassert t h).st.s = t.st.s := by
  unfold hassert; split <;> rfl

theorem assert_d (t : Sh (HSt F) F) (h : BH F) : (hassert t h).st.d = t.st.d := by
  unfold hassert; split <;> rfl

end shared

/-! ## Wiring -/

section wiring

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.WiringC (RecvOps)

/-- The handles of the wiring's hiding instance. -/
def WiB (_ : WiringCDyn.Env F) (_ : List F → Nat → List (F × Option Nat)) (_ : Limbs F) (_ : Nat → F) : Type := BH F

noncomputable instance wiHid (env : WiringCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    RecvOps (WiB env Ph lim b) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  zero := BH.pub zero
  one := BH.pub one
  coord i := BH.pub (env.ch.getD i.toNat zero)
  eq b n i := BH.pub (eqVec (WiringCSound.vec env.ch b n) i.toNat)
  word := env.w
  push := hpush
  get t i := getH t.st.s i.toNat
  len t := UInt64.ofNat t.st.s.length
  isZero h := zeroB (BH.eval b h)
  addEqMul a h b n i := BH.lift2 a h fun x y => add x (mul y (eqVec (WiringCSound.vec env.ch b n) i.toNat))
  recv := hrecv lim env.ch Ph
  draw := hdraw env.ch
  assertZero := hassert

/-- The clear environment under the bank `b`: each padded value `v + b(s)`, the zero test exact. -/
noncomputable def wiClear (env : WiringCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) : WiringCDyn.Env F :=
  { env with isZ := zeroB, isZ_ok := zeroB_ok, P := clearP b Ph }

/-- The clear state a hiding state stands for under the bank. -/
noncomputable def toWi (b : Nat → F) (t : Sh (HSt F) F) : WiringCDyn.St F :=
  ⟨t.st.s.map (BH.eval b), t.st.d, t.st.ok && qsOk b t.st.qs⟩

theorem toWi_assert (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    toWi b (hassert t h) = ⟨t.st.s.map (BH.eval b), t.st.d,
      (t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)⟩ := by
  unfold toWi; rw [assert_s, assert_d, assert_ok]

theorem wiringHid (env : WiringCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    WiringCRecv.RHom (H₁ := WiB env Ph lim b) (H₂ := WiringCDyn.Model (wiClear env Ph b)) (BH.eval b) (toWi b) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    coord := fun _ => rfl
    eq := fun _ _ _ => rfl
    word := fun _ => rfl
    push := fun t h => by
      simp only [toWi, WiringC.Ops.push, hpush, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [toWi, WiringC.Ops.len]
    isZero := fun _ => rfl
    addEqMul := fun a h _ _ _ => eval_lift2 b a h _
    recv := fun t tag k => by
      simp only [toWi, WiringC.RecvOps.recv, recv_eval]
      rfl
    draw := fun t => by simp [toWi, hdraw, WiringC.RecvOps.draw, List.map_append, wiClear]
    assertZero := fun t h => toWi_assert b t h }

/-- **The wiring's hiding run, under the bank, is its clear model run.** -/
theorem wiring_hid (env : WiringCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F)
    (t : Sh (HSt F) F) (bw nB : UInt64) :
    toWi b (WiringC.receive (H := WiB env Ph lim b) t bw nB) =
      WiringC.receive (H := WiringCDyn.Model (wiClear env Ph b)) (toWi b t) bw nB :=
  WiringCRecv.receive_hom (wiringHid env Ph lim b) t bw nB

end wiring

/-! ## Word rows -/

section wordRows

variable {F : Type} [LawfulField F]

open Dsig.Verifier.WordRowsC (RecvOps)

/-- The wiring operations on handles at the challenges `ch` and words `w` (what word rows'
`strideSum` runs over its scratch list). -/
def WbH (_ : List F) (_ : UInt64 → UInt64) (_ : Nat → F) : Type := BH F

noncomputable instance wbOps (ch : List F) (w : UInt64 → UInt64) (b : Nat → F) : WiringC.Ops (WbH ch w b) (List (BH F)) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  zero := BH.pub zero
  one := BH.pub one
  coord i := BH.pub (ch.getD i.toNat zero)
  eq b n i := BH.pub (eqVec (WiringCSound.vec ch b n) i.toNat)
  word := w
  push t h := t ++ [@id (BH F) h]
  get t i := getH t i.toNat
  len t := UInt64.ofNat t.length
  isZero h := zeroB (BH.eval b h)
  addEqMul a h b n i := BH.lift2 a h fun x y => add x (mul y (eqVec (WiringCSound.vec ch b n) i.toNat))

/-- `wbOps` under the bank is the wiring's model at the same challenges and words. -/
theorem wbHom (ch : List F) (w : UInt64 → UInt64) (b : Nat → F) :
    WiringCRecord.Hom (H₁ := WbH ch w b) (T₁ := List (BH F)) (H₂ := WiringCSound.Model (⟨ch, w, zeroB, zeroB_ok⟩ : WiringCSound.Env F)) (BH.eval b) (List.map (BH.eval b)) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    coord := fun _ => rfl
    eq := fun _ _ _ => rfl
    word := fun _ => rfl
    push := fun t h => by simp only [WiringC.Ops.push, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [WiringC.Ops.len]
    isZero := fun _ => rfl
    addEqMul := fun a h _ _ _ => eval_lift2 b a h _ }

/-- The handles of the word rows' hiding instance. -/
def WrB (_ : WordRowsCDyn.Env F) (_ : List F → Nat → List (F × Option Nat)) (_ : Limbs F) (_ : Nat → F) : Type := BH F

noncomputable instance wrHid (env : WordRowsCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    RecvOps (WrB env Ph lim b) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  zero := BH.pub zero
  one := BH.pub one
  coord i := BH.pub (env.ch.getD i.toNat zero)
  eq b n i := BH.pub (eqVec (WiringCSound.vec env.ch b n) i.toNat)
  word := env.w
  push := hpush
  get t i := getH t.st.s i.toNat
  len t := UInt64.ofNat t.st.s.length
  isZero h := zeroB (BH.eval b h)
  addEqMul a h b n i := BH.lift2 a h fun x y => add x (mul y (eqVec (WiringCSound.vec env.ch b n) i.toNat))
  strideSum t zb K wb n base stride count :=
    { t with st := { t.st with s := (WiringC.strideSum (H := WbH env.ch env.w b) t.st.s zb K wb n base stride count) } }
  recv := hrecv lim env.ch Ph
  draw := hdraw env.ch
  assertZero := hassert
  node i := BH.pub (env.nd i)
  inv h := BH.lift1 h LawfulField.inv

/-- The clear environment under the bank `b`. -/
noncomputable def wrClear (env : WordRowsCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) : WordRowsCDyn.Env F :=
  { env with isZ := zeroB, isZ_ok := zeroB_ok, P := clearP b Ph }

/-- The clear state a hiding state stands for under the bank. -/
noncomputable def toWr (b : Nat → F) (t : Sh (HSt F) F) : WordRowsCDyn.St F :=
  ⟨t.st.s.map (BH.eval b), t.st.d, t.st.ok && qsOk b t.st.qs⟩

theorem toWr_assert (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    toWr b (hassert t h) = ⟨t.st.s.map (BH.eval b), t.st.d,
      (t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)⟩ := by
  unfold toWr; rw [assert_s, assert_d, assert_ok]

theorem wordRowsHid (env : WordRowsCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    WordRowsCRecv.RHom (H₁ := WrB env Ph lim b) (H₂ := WordRowsCDyn.Model (wrClear env Ph b)) (BH.eval b) (toWr b) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    coord := fun _ => rfl
    eq := fun _ _ _ => rfl
    word := fun _ => rfl
    push := fun t h => by simp only [toWr, WordRowsC.Ops.push, hpush, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [toWr, WordRowsC.Ops.len]
    isZero := fun _ => rfl
    addEqMul := fun a h _ _ _ => eval_lift2 b a h _
    strideSum := fun t zb K wb n base stride count => by
      simp only [toWr, WordRowsC.Ops.strideSum]
      rw [WiringCRecord.strideSum_hom (wbHom env.ch env.w b)]
      rfl
    recv := fun t tag k => by
      simp only [toWr, WordRowsC.RecvOps.recv, recv_eval]
      rfl
    draw := fun t => by simp [toWr, hdraw, WordRowsC.RecvOps.draw, List.map_append, wrClear]
    assertZero := fun t h => toWr_assert b t h
    node := fun _ => rfl
    inv := by
      have h : BH.eval b (WordRowsCRecv.invArg (WrB env Ph lim b)) =
          WordRowsCRecv.invArg (WordRowsCDyn.Model (wrClear env Ph b)) := by
        show BH.eval b (BH.lift2 (BH.lift2 (BH.pub (env.nd 2)) (BH.pub (env.nd 2)) mul) (BH.pub (env.nd 2)) add) = _
        rw [eval_lift2, eval_lift2]; rfl
      exact (eval_lift1 b _ LawfulField.inv).trans (congrArg LawfulField.inv h) }

/-- **The word rows' hiding run, under the bank, is its clear model run.** -/
theorem wordRows_hid (env : WordRowsCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F)
    (t : Sh (HSt F) F) :
    toWr b (WordRowsC.receive (H := WrB env Ph lim b) t) =
      WordRowsC.receive (H := WordRowsCDyn.Model (wrClear env Ph b)) (toWr b t) :=
  WordRowsCRecv.receive_hom (wordRowsHid env Ph lim b)
    (WordRowsCRun.recvOk_words (H₁ := WrB env Ph lim b) (H₂ := WordRowsCDyn.Model (wrClear env Ph b)) fun _ => rfl) t

end wordRows

/-! ## The claim batch -/

section claimBatch

variable {F : Type} [LawfulCommRing F]

open Dsig.Verifier.ClaimBatchC (RecvOps)

/-- The handles of the claim batch's hiding instance. -/
def CbB (_ : ClaimBatchCDyn.Env F) (_ : List F → Nat → List (F × Option Nat)) (_ : Limbs F) (_ : Nat → F) : Type := BH F

noncomputable instance cbHid (env : ClaimBatchCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    RecvOps (CbB env Ph lim b) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  zero := BH.pub zero
  one := BH.pub one
  coord i := BH.pub (env.x.getD i.toNat zero)
  eq b n i := BH.pub (eqVec (WiringCSound.vec env.x b n) i.toNat)
  word := env.w
  push := hpush
  get t i := getH t.st.s i.toNat
  len t := UInt64.ofNat t.st.s.length
  isZero h := zeroB (BH.eval b h)
  recv := hrecv lim env.ch Ph
  draw := hdraw env.ch
  assertZero := hassert
  absorb t _ h := { t with log := t.log ++ absorbVals lim [h.pubv] }
  absorbWord t _ w := { t with log := t.log ++ [.absorb w] }

/-- The clear environment under the bank `b`. -/
noncomputable def cbClear (env : ClaimBatchCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) : ClaimBatchCDyn.Env F :=
  { env with isZ := zeroB, isZ_ok := zeroB_ok, P := clearP b Ph }

/-- The clear state a hiding state stands for under the bank. -/
noncomputable def toCb (b : Nat → F) (t : Sh (HSt F) F) : ClaimBatchCDyn.St F :=
  ⟨t.st.s.map (BH.eval b), t.st.d, t.st.ok && qsOk b t.st.qs⟩

theorem toCb_assert (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    toCb b (hassert t h) = ⟨t.st.s.map (BH.eval b), t.st.d,
      (t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)⟩ := by
  unfold toCb; rw [assert_s, assert_d, assert_ok]

theorem claimBatchHid (env : ClaimBatchCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    ClaimBatchCRecv.RHom (H₁ := CbB env Ph lim b) (H₂ := ClaimBatchCDyn.Model (cbClear env Ph b)) (BH.eval b) (toCb b) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    coord := fun _ => rfl
    eq := fun _ _ _ => rfl
    word := fun _ => rfl
    push := fun t h => by simp only [toCb, ClaimBatchC.Ops.push, hpush, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [toCb, ClaimBatchC.Ops.len]
    isZero := fun _ => rfl
    recv := fun t tag k => by
      simp only [toCb, ClaimBatchC.RecvOps.recv, recv_eval]
      rfl
    draw := fun t => by simp [toCb, hdraw, ClaimBatchC.RecvOps.draw, List.map_append, cbClear]
    assertZero := fun t h => toCb_assert b t h
    absorb := fun _ _ _ => rfl
    absorbWord := fun _ _ _ => rfl }

/-- **The claim batch's hiding run, under the bank, is its clear model run.** -/
theorem claimBatch_hid (env : ClaimBatchCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F)
    (b : Nat → F) (t : Sh (HSt F) F) (K : UInt64) (defer : Bool) :
    toCb b (ClaimBatchC.receive (H := CbB env Ph lim b) t K defer) =
      ClaimBatchC.receive (H := ClaimBatchCDyn.Model (cbClear env Ph b)) (toCb b t) K defer :=
  ClaimBatchCRecv.receive_hom (claimBatchHid env Ph lim b) t K defer

end claimBatch

/-! ## The multiplier -/

section intMul

variable {F : Type} [LawfulCommRing F]

open Dsig.BinField (npow sqIter)

/-- The `n` entries of `s` from `b`, public zero past the end. -/
def vecH (s : List (BH F)) (b n : Nat) : List (BH F) := (List.range n).map fun k => getH s (b + k)

theorem vecH_eval (bk : Nat → F) (s : List (BH F)) (b n : Nat) :
    (vecH s b n).map (BH.eval bk) = IntMulCSound.vec (s.map (BH.eval bk)) b n := by
  simp only [vecH, IntMulCSound.vec, List.map_map]
  apply List.map_congr_left
  intro k _
  exact eval_getH bk s (b + k)

/-- The handles of the multiplier's hiding instance. -/
def ImB (_ : IntMulCSound.Env F) (_ : List F → Nat → List (F × Option Nat)) (_ : Limbs F) : Type := BH F

noncomputable instance imHid (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) :
    IntMulC.Ops (ImB env Ph lim) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  sub a c := BH.lift2 a c sub
  zero := BH.pub zero
  one := BH.pub one
  isZero _ := false
  frob h j := BH.lift1 h fun x => sqIter x j.toNat
  gpow o := BH.pub (npow env.g (IntMulCSound.weight env o))
  basis t j := BH.pub (sqIter (env.basis t.toNat) j.toNat)
  eqIdx t b n i := BH.lift (vecH t.st.s b.toNat n.toNat) fun l => Dsig.Piop.Twist.eqTab l i.toNat
  word := env.w
  push := hpush
  get t i := getH t.st.s i.toNat
  len t := UInt64.ofNat t.st.s.length
  recv := hrecv lim env.ch Ph
  draw := hdraw env.ch
  assertZero := hassert

/-- The clear environment under the bank `b`. -/
def imClear (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) : IntMulCSound.Env F :=
  { env with P := clearP b Ph }

theorem weight_clear (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) (o : UInt64) :
    IntMulCSound.weight (imClear env Ph b) o = IntMulCSound.weight env o := by
  unfold IntMulCSound.weight; rfl

/-- The clear state a hiding state stands for under the bank. -/
noncomputable def toIm (b : Nat → F) (t : Sh (HSt F) F) : IntMulCSound.St F :=
  ⟨t.st.s.map (BH.eval b), t.st.d, t.st.ok && qsOk b t.st.qs⟩

theorem toIm_assert (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    toIm b (hassert t h) = ⟨t.st.s.map (BH.eval b), t.st.d,
      (t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)⟩ := by
  unfold toIm; rw [assert_s, assert_d, assert_ok]

theorem intMulHid (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    IntMulCRecord.Hom (H₁ := ImB env Ph lim) (H₂ := IntMulCSound.Model (imClear env Ph b)) (BH.eval b) (toIm b) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    sub := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    frob := fun h _ => eval_lift1 b h _
    gpow := fun o => by
      have h1 : (IntMulC.Ops.gpow (H := ImB env Ph lim) o : BH F) =
          BH.pub (npow env.g (IntMulCSound.weight env o)) := rfl
      have h2 : (IntMulC.Ops.gpow (H := IntMulCSound.Model (imClear env Ph b)) o : F) =
          npow env.g (IntMulCSound.weight env o) := by
        rw [← weight_clear env Ph b o]; rfl
      rw [h1, eval_pub, h2]
    basis := fun _ _ => rfl
    eqIdx := fun t bb n i => by
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift, vecH_eval]
      rfl
    word := fun _ => rfl
    push := fun t h => by simp only [toIm, IntMulC.Ops.push, hpush, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [toIm, IntMulC.Ops.len]
    recv := fun t tag k => by
      simp only [toIm, IntMulC.Ops.recv, recv_eval]
      rfl
    draw := fun t => by simp [toIm, hdraw, IntMulC.Ops.draw, List.map_append, imClear]
    assertZero := fun t h => toIm_assert b t h }

/-- **The multiplier's hiding run, under the bank, is its clear model run.** -/
theorem intMul_hid (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F)
    (t : Sh (HSt F) F) :
    toIm b (IntMulC.receive (H := ImB env Ph lim) t) =
      IntMulC.receive (H := IntMulCSound.Model (imClear env Ph b)) (toIm b t) :=
  IntMulCRecord.receive_hom (intMulHid env Ph lim b) t

end intMul

/-! ## The hash prover -/

section arx

variable {F : Type} [LawfulField F]

open Dsig.Piop.Twist (eqTab sumTo sumTo_congr)

theorem vecH_evalA (bk : Nat → F) (s : List (BH F)) (b n : Nat) :
    (vecH s b n).map (BH.eval bk) = ArxCSound.vec (s.map (BH.eval bk)) b n := by
  simp only [vecH, ArxCSound.vec, List.map_map]
  apply List.map_congr_left
  intro k _
  exact eval_getH bk s (b + k)

theorem getD_vec_append (l : List F) (x y n i : Nat) (hi : i < n) :
    (ArxCSound.vec l x n ++ ArxCSound.vec l y n).getD i zero = l.getD (x + i) zero ∧
      (ArxCSound.vec l x n ++ ArxCSound.vec l y n).getD (n + i) zero = l.getD (y + i) zero := by
  have hl : (ArxCSound.vec l x n).length = n := by simp [ArxCSound.vec]
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [ArxCSound.vec, hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
    simp [ArxCSound.vec, hi]

/-- The handles of the hash prover's hiding instance. -/
def AxB (_ : ArxCSound.Env F) (_ : List F → Nat → List (F × Option Nat)) (_ : Limbs F) : Type := BH F

noncomputable instance axHid (env : ArxCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) :
    ArxC.Ops (AxB env Ph lim) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  sub a c := BH.lift2 a c sub
  zero := BH.pub zero
  one := BH.pub one
  inv a := BH.lift1 a LawfulField.inv
  node i := BH.pub (env.node i.toNat)
  skipPt j := BH.pub (env.skipPt j.toNat)
  pinPt i := BH.pub (env.pinPt i.toNat)
  eqIdx t b n i := BH.lift (vecH t.st.s b.toNat n.toNat) fun l => eqTab l i.toNat
  word := env.w
  push := hpush
  get t i := getH t.st.s i.toNat
  len t := UInt64.ofNat t.st.s.length
  recv t _ k :=
    let l := (List.range k.toNat).map fun i => rcv (Ph (env.ch.take t.st.d) t.st.n) i
    ⟨{ t.st with s := t.st.s ++ l, n := t.st.n + 1 }, t.log ++ absorbVals lim (l.map (·.pubv))⟩
  draw := hdraw env.ch
  assertZero := hassert
  eqPush t b n := { t with st := { t.st with s := (t.st.s ++
    (List.range (2 ^ n.toNat)).map (fun i => BH.lift (vecH t.st.s b.toNat n.toNat) fun l => eqTab l i)) } }
  dot t xb yb n := BH.lift (vecH t.st.s xb.toNat n.toNat ++ vecH t.st.s yb.toNat n.toNat) fun l =>
    sumTo (fun i => mul (l.getD i zero) (l.getD (n.toNat + i) zero)) n.toNat
  vadd t xb yb zb n := { t with st := { t.st with s := (t.st.s ++ (List.range n.toNat).map (fun i =>
    BH.lift [getH t.st.s (xb.toNat + i), getH t.st.s (yb.toNat + i), getH t.st.s (zb.toNat + i)] fun l =>
      add (add (l.getD 0 zero) (l.getD 1 zero)) (l.getD 2 zero))) } }
  msum t xb x n := BH.lift (vecH t.st.s xb.toNat n.toNat) fun l =>
    sumTo (fun b => if x.toNat.testBit b then l.getD b zero else zero) n.toNat

/-- The clear environment under the bank `b`: the `k`-th message is `Ph`'s `k`-th, each value
`v + b(s)`. -/
def axClear (env : ArxCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (b : Nat → F) : ArxCSound.Env F :=
  { env with P := clearP b Ph }

/-- The clear state a hiding state stands for under the bank. -/
noncomputable def toAx (b : Nat → F) (t : Sh (HSt F) F) : ArxCSound.St F :=
  ⟨t.st.s.map (BH.eval b), t.st.d, t.st.n, t.st.ok && qsOk b t.st.qs⟩

theorem toAx_assert (b : Nat → F) (t : Sh (HSt F) F) (h : BH F) :
    toAx b (hassert t h) = ⟨t.st.s.map (BH.eval b), t.st.d, t.st.n,
      (t.st.ok && qsOk b t.st.qs) && @decide (h.eval b = zero) (Classical.propDecidable _)⟩ := by
  have hn : (hassert t h).st.n = t.st.n := by unfold hassert; split <;> rfl
  unfold toAx; rw [assert_s, assert_d, assert_ok, hn]

theorem arxHid (env : ArxCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F) :
    ArxCRecord.Hom (H₁ := AxB env Ph lim) (H₂ := ArxCSound.Model (axClear env Ph b)) (BH.eval b) (toAx b) :=
  { mul := fun a c => eval_lift2 b a c _
    add := fun a c => eval_lift2 b a c _
    sub := fun a c => eval_lift2 b a c _
    zero := rfl
    one := rfl
    inv := fun a => eval_lift1 b a _
    node := fun _ => rfl
    skipPt := fun _ => rfl
    pinPt := fun _ => rfl
    eqIdx := fun t bb n i => by
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift, vecH_evalA]
      rfl
    word := fun _ => rfl
    push := fun t h => by simp only [toAx, ArxC.Ops.push, hpush, List.map_append]; rfl
    get := fun t i => eval_getH b _ _
    len := fun t => by simp [toAx, ArxC.Ops.len]
    recv := fun t tag k => by
      simp only [toAx, ArxC.Ops.recv, List.map_append, List.map_map]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro i _
      exact eval_rcv b _ i
    draw := fun t => by simp [toAx, hdraw, ArxC.Ops.draw, List.map_append, axClear]
    assertZero := fun t h => toAx_assert b t h
    eqPush := fun t bb n => by
      simp only [toAx, ArxC.Ops.eqPush, List.map_append, List.map_map]
      congr 2
      apply List.map_congr_left
      intro i _
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift, vecH_evalA]
    dot := fun t x y n => by
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift, List.map_append, vecH_evalA, vecH_evalA]
      apply sumTo_congr
      intro i hi
      obtain ⟨e1, e2⟩ := getD_vec_append (t.st.s.map (BH.eval b)) x.toNat y.toNat n.toNat i hi
      rw [e1, e2]
      rfl
    vadd := fun t x y z n => by
      simp only [toAx, ArxC.Ops.vadd, List.map_append, List.map_map]
      congr 2
      apply List.map_congr_left
      intro i _
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift]
      simp only [List.map_cons, List.map_nil, eval_getH]
      rfl
    msum := fun t x m n => by
      show BH.eval b (BH.lift _ _) = _
      rw [eval_lift, vecH_evalA]
      apply sumTo_congr
      intro j hj
      split
      · simp [ArxCSound.vec, hj, toAx, List.getElem?_map]
      · rfl }

/-- **The hash prover's hiding run, under the bank, is its clear model run.** -/
theorem arx_hid (env : ArxCSound.Env F) (Ph : List F → Nat → List (F × Option Nat)) (lim : Limbs F) (b : Nat → F)
    (t : Sh (HSt F) F) :
    toAx b (ArxC.receive (H := AxB env Ph lim) t) =
      ArxC.receive (H := ArxCSound.Model (axClear env Ph b)) (toAx b t) :=
  ArxCRecord.receive_hom (arxHid env Ph lim b) t

end arx

#assert_std_axioms eval_lift recv_eval assert_ok wiring_hid wordRows_hid claimBatch_hid intMul_hid arx_hid

end Dsig.Verifier.FlatCHid
