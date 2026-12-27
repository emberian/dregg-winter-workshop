import Dsig.Sidecar.Eval
import Dsig.Curves.FieldProg

/-!
# `Dsig.Sidecar.Compile` — field programs to layered quadratic circuits

A circuit is assembled from *gadgets*:

* `bool s`: input slot `s` satisfies `x * x = x` (one zero check over the input; over a prime
  field that is `x = 0 ∨ x = 1`);
* `lin cs`: `Σ c * input[s] = 0` over input slots (one zero check over the input; slot `0` is
  the one, so `(0, c)` is a constant term);
* `prog ins ops eqs zeros`: a straight-line field program (`FieldProg.FOp`) run on registers
  initialised from the committed input slots `ins`; register `r` is asserted equal to input slot
  `s` for each `(r, s) ∈ eqs` and to zero for each `r ∈ zeros`. A selection `.sel s k i j` reads
  its bit from input slot `bit s k` (a committed bit wire), so the programs of the binary circuit
  (`Edwards.addProg`, `Ladder.stepOps`, …) compile unchanged.

Each register is held lazily as a quadratic form `Σ coeff * V_h[left] * V_h[right]` over one
height `h` (`Rep.form h ts`), or as a constant. Additions and scalings combine forms without new
wires; a product of two forms first puts each non-linear operand into a new wire one height up
(`mat`) and relays the lower operand up to the higher one, then multiplies the two linear forms
(`mulLin`). An assertion is a zero check over the height of its form. Programs between committed
checkpoints therefore cost one height per multiplicative level, and a segment's depth is a
property of its program; the depth of the circuit is the largest height any gadget reaches.

`compile_sound`: on every input on which the compiled circuit `Holds`, every gadget's meaning
(`Gadget.Sem`) holds; for a program that is: every asserted register has the value `evalProg`
gives it from the committed inputs (with the selection bits read from their slots).
-/

namespace Dsig.Sidecar

open Dsig.Curves.FieldProg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Builder state: the wires of every height (entry `0`, the input, is unused) and the zero
checks so far, each with the height it reads. -/
structure St (q : Nat) where
  hs : List (Array (List (Term q)))
  checks : List (Nat × List (Term q))

/-- A register: a constant, or `Σ coeff * V_h[left] * V_h[right]` over height `h`. -/
inductive Rep (q : Nat) where
  | const (c : Fin q)
  | form (h : Nat) (ts : List (Term q))
  deriving DecidableEq

/-- What the circuit asserts. -/
inductive Gadget (q : Nat) where
  | bool (s : Nat)
  | lin (cs : List (Nat × Fin q))
  | prog (ins : List Nat) (ops : List FOp) (eqs : List (Nat × Nat)) (zeros : List Nat)

/-! ## Meaning of a gadget -/

section Sem

variable {q : Nat} [NeZero q]

/-- The trace words a program's selections read: bit `k < 64` of word `s` is whether input slot
`bit s k` is one. -/
def wOf (bit : Nat → Nat → Nat) (input : Nat → Fin q) (s : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun k => decide (input (bit s k) = 1))).setWidth 64

theorem bitOf_wOf (bit : Nat → Nat → Nat) (input : Nat → Fin q) (s k : Nat) (hk : k < 64) :
    bitOf (wOf bit input s) k = decide (input (bit s k) = 1) := by
  unfold bitOf wOf
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hk, List.getD_eq_getElem?_getD]

/-- The selection bits of `ops` are zero or one. -/
def SelBool (bit : Nat → Nat → Nat) (input : Nat → Fin q) (ops : List FOp) : Prop :=
  ∀ op ∈ ops, ∀ s k i j, op = .sel s k i j → k < 64 → input (bit s k) = 0 ∨ input (bit s k) = 1

def linSum (input : Nat → Fin q) : List (Nat × Fin q) → Fin q
  | [] => 0
  | c :: cs => c.2 * input c.1 + linSum input cs

/-- What a gadget asserts of the input. -/
def Gadget.Sem (bit : Nat → Nat → Nat) (input : Nat → Fin q) : Gadget q → Prop
  | .bool s => input s * input s = input s
  | .lin cs => linSum input cs = 0
  | .prog ins ops eqs zeros => SelBool bit input ops →
      (∀ e ∈ eqs, (evalProg (wOf bit input) (ins.map input) ops).getD e.1 0 = input e.2) ∧
        ∀ z ∈ zeros, (evalProg (wOf bit input) (ins.map input) ops).getD z 0 = 0

end Sem

namespace Compile

variable {q : Nat} [NeZero q]

/-! ## The builder -/

def wiresAt (S : St q) (h : Nat) : Array (List (Term q)) := S.hs.getD h #[]

/-- Heights up to `h` exist, a new height starting with the one wire. -/
def grow (S : St q) (h : Nat) : St q :=
  { S with hs := S.hs ++ List.replicate (h + 1 - S.hs.length) #[[oneTerm]] }

/-- A wire among the last 64 of `a` with terms `ts`, if any. -/
def findWire (a : Array (List (Term q))) (ts : List (Term q)) : Option Nat :=
  (List.range' (a.size - min a.size 64) (min a.size 64)).find? fun i => decide (a[i]? = some ts)

/-- A wire at an existing height `h` with terms `ts` over height `h - 1`, and its index: a recent
wire with the same terms, or a new one. -/
def alloc (S : St q) (h : Nat) (ts : List (Term q)) : St q × Nat :=
  match findWire (wiresAt S h) ts with
  | some i => (S, i)
  | none => ({ S with hs := S.hs.set h ((wiresAt S h).push ts) }, (wiresAt S h).size)

def addCheck (S : St q) (h : Nat) (ts : List (Term q)) : St q :=
  let S := grow S (h + 1)
  { S with checks := (h, ts) :: S.checks }

/-- A form over the one wire on the left of every term: `Σ coeff * V[right]`. -/
def isLin (ts : List (Term q)) : Bool := ts.all (·.left == 0)

def scale (c : Fin q) (ts : List (Term q)) : List (Term q) := ts.map fun t => ⟨t.left, t.right, c * t.coeff⟩

/-- The product of two linear forms. -/
def mulLin (a b : List (Term q)) : List (Term q) :=
  a.flatMap fun x => b.map fun y => ⟨x.right, y.right, x.coeff * y.coeff⟩

def wireTerm (w : Nat) : Term q := ⟨0, w, 1⟩

/-- Put the form `ts` over height `h` into a new wire at height `h + 1`. -/
def mat (S : St q) (h : Nat) (ts : List (Term q)) : St q × List (Term q) :=
  let r := alloc (grow S (h + 1)) (h + 1) ts
  (r.1, [wireTerm r.2])

/-- Relay a form `n` heights up. -/
def liftN : Nat → St q → Nat → List (Term q) → St q × List (Term q)
  | 0, S, _, ts => (S, ts)
  | n + 1, S, h, ts => let r := mat S h ts; liftN n r.1 (h + 1) r.2

def _root_.Dsig.Sidecar.Rep.height : Rep q → Nat
  | .const _ => 0
  | .form h _ => h

/-- The terms of `r` over height `b ≥ r.height`. -/
def toH (S : St q) (r : Rep q) (b : Nat) : St q × List (Term q) :=
  match r with
  | .const c => (S, [⟨0, 0, c⟩])
  | .form h ts => liftN (b - h) S h ts

def linearize (S : St q) (r : Rep q) : St q × Rep q :=
  match r with
  | .const c => (S, .const c)
  | .form h ts => if isLin ts then (S, .form h ts) else let m := mat S h ts; (m.1, .form (h + 1) m.2)

/-- `x + sg * y` for two forms, over the higher of their heights. -/
def addForms (S : St q) (x y : Rep q) (sg : Fin q) : St q × Rep q :=
  let h := max x.height y.height
  let a := toH S x h
  let b := toH a.1 y h
  (b.1, .form h (a.2 ++ scale sg b.2))

def addR (S : St q) (x y : Rep q) (sg : Fin q) : St q × Rep q :=
  match x, y with
  | .const a, .const b => (S, .const (a + sg * b))
  | x, y => addForms S x y sg

/-- The product of two forms. -/
def mulForms (S : St q) (x y : Rep q) : St q × Rep q :=
  if x = y then
    let l := linearize S x
    let a := toH l.1 l.2 l.2.height
    (a.1, .form l.2.height (mulLin a.2 a.2))
  else
    let lx := linearize S x
    let ly := linearize lx.1 y
    let h := max lx.2.height ly.2.height
    let a := toH ly.1 lx.2 h
    let b := toH a.1 ly.2 h
    (b.1, .form h (mulLin a.2 b.2))

def mulR (S : St q) (x y : Rep q) : St q × Rep q :=
  match x, y with
  | .const a, .const b => (S, .const (a * b))
  | .const a, .form h ts => (S, .form h (scale a ts))
  | .form h ts, .const b => (S, .form h (scale b ts))
  | .form h ts, .form h' ts' => mulForms S (.form h ts) (.form h' ts')

/-- Input slot `s`. -/
def slotRep (s : Nat) : Rep q := .form 0 [wireTerm s]

def reg (regs : List (Rep q)) (i : Nat) : Rep q := regs.getD i (.const 0)

/-- One instruction; a selection by bit `k < 64` of word `s` reads input slot `bit s k`. -/
def compileOp (bit : Nat → Nat → Nat) (S : St q) (regs : List (Rep q)) : FOp → St q × Rep q
  | .add i j => addR S (reg regs i) (reg regs j) 1
  | .sub i j => addR S (reg regs i) (reg regs j) (-1)
  | .mul i j => mulR S (reg regs i) (reg regs j)
  | .const c => (S, .const (Fin.ofNat q c))
  | .sel s k i j =>
    if k < 64 then
      let d := addR S (reg regs i) (reg regs j) (-1)
      let m := mulR d.1 (slotRep (bit s k)) d.2
      addR m.1 (reg regs j) m.2 1
    else (S, reg regs j)

def compileOps (bit : Nat → Nat → Nat) : St q → List (Rep q) → List FOp → St q × List (Rep q)
  | S, regs, [] => (S, regs)
  | S, regs, op :: ops => let r := compileOp bit S regs op; compileOps bit r.1 (regs ++ [r.2]) ops

def assertZero (S : St q) (r : Rep q) : St q :=
  match r with
  | .const c => addCheck S 0 [⟨0, 0, c⟩]
  | .form h ts => addCheck S h ts

def assertEq (S : St q) (r : Rep q) (s : Nat) : St q :=
  let d := addR S r (slotRep s) (-1)
  assertZero d.1 d.2

def compileGadget (bit : Nat → Nat → Nat) (S : St q) : Gadget q → St q
  | .bool s => addCheck S 0 [⟨s, s, 1⟩, ⟨0, s, -1⟩]
  | .lin cs => addCheck S 0 (cs.map fun c => ⟨0, c.1, c.2⟩)
  | .prog ins ops eqs zeros =>
    let r := compileOps bit S (ins.map slotRep) ops
    let S := eqs.foldl (fun S e => assertEq S (reg r.2 e.1) e.2) r.1
    zeros.foldl (fun S z => assertZero S (reg r.2 z)) S

def init : St q := ⟨[#[]], []⟩

def build (bit : Nat → Nat → Nat) (gs : List (Gadget q)) : St q := gs.foldl (compileGadget bit) init

/-- The circuit of a finished state: height `h + 1` holds the wires of entry `h + 1`, and its
layer the zero checks that read height `h`. -/
def toCircuit (F : St q) (inSize : Nat) (link : Nat × Nat) (pub : List Nat) : QCircuit q :=
  { inSize, linkRange := link, pubBits := pub,
    layers := (List.range (F.hs.length - 1)).map fun h =>
      { wires := (wiresAt F (h + 1)).toList, checks := (F.checks.filter (·.1 == h)).map (·.2) } }

/-! ## Invariants of the builder -/

def OneInv (S : St q) : Prop := ∀ h, 1 ≤ h → h < S.hs.length → (wiresAt S h)[0]? = some [oneTerm]
def CheckInv (S : St q) : Prop := ∀ c ∈ S.checks, c.1 + 1 < S.hs.length
def Inv (S : St q) : Prop := 1 ≤ S.hs.length ∧ OneInv S ∧ CheckInv S

/-- `S'` extends `S`: heights, wires and checks are kept. -/
def Ext (S S' : St q) : Prop :=
  S.hs.length ≤ S'.hs.length ∧
    (∀ (h w : Nat) (ts : List (Term q)), (wiresAt S h)[w]? = some ts → (wiresAt S' h)[w]? = some ts) ∧
    ∀ c ∈ S.checks, c ∈ S'.checks

theorem Ext.refl (S : St q) : Ext S S := ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ h => h⟩

theorem Ext.trans {S1 S2 S3 : St q} (a : Ext S1 S2) (b : Ext S2 S3) : Ext S1 S3 :=
  ⟨Nat.le_trans a.1 b.1, fun h w ts e => b.2.1 h w ts (a.2.1 h w ts e), fun c hc => b.2.2 c (a.2.2 c hc)⟩

theorem wiresAt_ge {S : St q} {h : Nat} (hh : S.hs.length ≤ h) : wiresAt S h = #[] := by
  simp [wiresAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hh]

theorem grow_length (S : St q) (h : Nat) : (grow S h).hs.length = S.hs.length + (h + 1 - S.hs.length) := by
  simp [grow]

theorem wiresAt_grow_lt {S : St q} {h h' : Nat} (hh : h' < S.hs.length) : wiresAt (grow S h) h' = wiresAt S h' := by
  simp only [wiresAt, grow, List.getD_eq_getElem?_getD, List.getElem?_append_left hh]

theorem wiresAt_grow_new {S : St q} {h h' : Nat} (h1 : S.hs.length ≤ h') (h2 : h' ≤ h) :
    wiresAt (grow S h) h' = #[[oneTerm]] := by
  simp only [wiresAt, grow, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right h1, List.getElem?_replicate]
  simp only [show h' - S.hs.length < h + 1 - S.hs.length by omega, ite_true, Option.getD_some]

theorem grow_ext (S : St q) (h : Nat) : Ext S (grow S h) := by
  refine ⟨by rw [grow_length]; omega, fun h' w ts e => ?_, fun c hc => hc⟩
  by_cases hh : h' < S.hs.length
  · rw [wiresAt_grow_lt hh]; exact e
  · rw [wiresAt_ge (by omega)] at e; simp at e

theorem grow_inv {S : St q} (hI : Inv S) (h : Nat) : Inv (grow S h) := by
  obtain ⟨h1, h2, h3⟩ := hI
  refine ⟨by rw [grow_length]; omega, fun h' a b => ?_, fun c hc => ?_⟩
  · by_cases hh : h' < S.hs.length
    · rw [wiresAt_grow_lt hh]; exact h2 h' a hh
    · rw [grow_length] at b; rw [wiresAt_grow_new (by omega) (by omega)]; rfl
  · have := h3 c hc; rw [grow_length]; omega

theorem grow_length_ge (S : St q) (h : Nat) : h < (grow S h).hs.length := by rw [grow_length]; omega

theorem findWire_spec {a : Array (List (Term q))} {ts : List (Term q)} {i : Nat}
    (h : findWire a ts = some i) : a[i]? = some ts := by
  have := List.find?_some h
  simpa using this

theorem wiresAt_set {S : St q} {h : Nat} (hh : h < S.hs.length) (a : Array (List (Term q))) (h' : Nat) :
    wiresAt { S with hs := S.hs.set h a } h' = if h' = h then a else wiresAt S h' := by
  simp only [wiresAt, List.getD_eq_getElem?_getD]
  by_cases e : h' = h
  · subst e; simp [List.getElem?_set_self hh]
  · rw [List.getElem?_set_ne (Ne.symm e)]; simp [e]

theorem alloc_spec {S : St q} (hI : Inv S) {h : Nat} (hh : h < S.hs.length) (h1 : 1 ≤ h) (ts : List (Term q)) :
    Inv (alloc S h ts).1 ∧ Ext S (alloc S h ts).1 ∧ (alloc S h ts).1.hs.length = S.hs.length ∧
      (wiresAt (alloc S h ts).1 h)[(alloc S h ts).2]? = some ts := by
  unfold alloc
  split
  · rename_i i e
    exact ⟨hI, Ext.refl S, rfl, findWire_spec e⟩
  · obtain ⟨i1, i2, i3⟩ := hI
    have hz : 0 < (wiresAt S h).size := by
      have := i2 h h1 hh
      rcases Nat.eq_zero_or_pos (wiresAt S h).size with e | e
      · rw [Array.getElem?_eq_none (by omega)] at this; simp at this
      · exact e
    refine ⟨⟨by simpa using i1, fun h' a b => ?_, fun c hc => by simpa using i3 c hc⟩,
      ⟨by simp, fun h' w ts' e => ?_, fun c hc => hc⟩, by simp, ?_⟩
    · simp only [List.length_set] at b
      rw [wiresAt_set hh]
      split
      · rename_i e; subst e; rw [Array.getElem?_push]; simp only [show (0 = (wiresAt S h').size) = False by
          simp; omega, ite_false]; exact i2 h' a b
      · exact i2 h' a b
    · rw [wiresAt_set hh]
      split
      · rename_i e'; subst e'
        rw [Array.getElem?_push]
        have : w < (wiresAt S h').size := by
          rcases Nat.lt_or_ge w (wiresAt S h').size with l | l
          · exact l
          · rw [Array.getElem?_eq_none l] at e; simp at e
        simp only [show (w = (wiresAt S h').size) = False by simp; omega, ite_false]; exact e
      · exact e
    · rw [wiresAt_set hh]; simp

/-! ## Values -/

/-- Height values of a finished state, layer by layer from the input. -/
def valF (F : St q) (input : Nat → Fin q) : Nat → Nat → Fin q
  | 0 => input
  | h + 1 => fun w => sumTerms (valF F input h) ((wiresAt F (h + 1)).toList.getD w [])

theorem valF_wire {F : St q} {input : Nat → Fin q} {h w : Nat} {ts : List (Term q)}
    (e : (wiresAt F (h + 1))[w]? = some ts) : valF F input (h + 1) w = sumTerms (valF F input h) ts := by
  simp only [valF, List.getD_eq_getElem?_getD, Array.getElem?_toList, e, Option.getD_some]

/-- The one wire is one at every height of `F`. -/
def Ctx (F : St q) (input : Nat → Fin q) : Prop := ∀ h, h < F.hs.length → valF F input h 0 = 1

theorem ctx_of {F : St q} {input : Nat → Fin q} (h1 : input 0 = 1) (hI : OneInv F) : Ctx F input := by
  intro h hh
  induction h with
  | zero => exact h1
  | succ h ih =>
    rw [valF_wire (hI (h + 1) (by omega) hh)]
    simp only [sumTerms_cons, sumTerms_nil, oneTerm, ih (by omega)]
    grind

/-- Every check of `F` vanishes. -/
def AllChecks (F : St q) (input : Nat → Fin q) : Prop := ∀ c ∈ F.checks, sumTerms (valF F input c.1) c.2 = 0

def repVal (F : St q) (input : Nat → Fin q) : Rep q → Fin q
  | .const c => c
  | .form h ts => sumTerms (valF F input h) ts

def RepOk (S : St q) : Rep q → Prop
  | .const _ => True
  | .form h _ => h < S.hs.length

def RepLin : Rep q → Prop
  | .const _ => True
  | .form _ ts => isLin ts = true

theorem RepOk.mono {S S' : St q} (e : Ext S S') {r : Rep q} (h : RepOk S r) : RepOk S' r := by
  cases r with
  | const => trivial
  | form h' ts => exact Nat.lt_of_lt_of_le h e.1

theorem repOk_height {S : St q} (hI : Inv S) {r : Rep q} (h : RepOk S r) : r.height < S.hs.length := by
  cases r with
  | const => exact hI.1
  | form => exact h

/-! ## Linear forms -/

def linVal (V : Nat → Fin q) : List (Term q) → Fin q
  | [] => 0
  | t :: ts => t.coeff * V t.right + linVal V ts

theorem sumTerms_lin (V : Nat → Fin q) (h0 : V 0 = 1) : ∀ ts : List (Term q), isLin ts = true →
    sumTerms V ts = linVal V ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [isLin, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [sumTerms_cons, linVal, h.1, h0, sumTerms_lin V h0 ts h.2]
    grind

theorem isLin_append (a b : List (Term q)) : isLin (a ++ b) = (isLin a && isLin b) := by
  simp [isLin, List.all_append]

theorem isLin_scale (c : Fin q) (ts : List (Term q)) : isLin (scale c ts) = isLin ts := by
  simp only [isLin, scale, List.all_map]; rfl

theorem sumTerms_scale (V : Nat → Fin q) (c : Fin q) : ∀ ts : List (Term q),
    sumTerms V (scale c ts) = c * sumTerms V ts
  | [] => by simp [scale]; grind
  | t :: ts => by
    simp only [scale, List.map_cons, sumTerms_cons] at *
    rw [show List.map (fun t => (⟨t.left, t.right, c * t.coeff⟩ : Term q)) ts = scale c ts from rfl,
      sumTerms_scale V c ts]
    grind

theorem sumTerms_row (V : Nat → Fin q) (h0 : V 0 = 1) (x : Term q) : ∀ b : List (Term q), isLin b = true →
    sumTerms V (b.map fun y => (⟨x.right, y.right, x.coeff * y.coeff⟩ : Term q)) =
      x.coeff * V x.right * sumTerms V b
  | [], _ => by simp; grind
  | y :: b, h => by
    simp only [isLin, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, sumTerms_cons, sumTerms_row V h0 x b h.2, h.1, h0]
    grind

theorem sumTerms_mulLin (V : Nat → Fin q) (h0 : V 0 = 1) : ∀ (a b : List (Term q)), isLin a = true →
    isLin b = true → sumTerms V (mulLin a b) = sumTerms V a * sumTerms V b
  | [], _, _, _ => by simp [mulLin]; grind
  | x :: a, b, ha, hb => by
    simp only [isLin, List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    simp only [mulLin, List.flatMap_cons, sumTerms_append, sumTerms_cons]
    rw [show a.flatMap (fun x => b.map fun y => (⟨x.right, y.right, x.coeff * y.coeff⟩ : Term q)) = mulLin a b from rfl,
      sumTerms_mulLin V h0 a b ha.2 hb, sumTerms_row V h0 x b hb, ha.1, h0]
    grind

/-! ## Materialising and relaying -/

theorem mat_spec {S : St q} (hI : Inv S) (h : Nat) (ts : List (Term q)) :
    Inv (mat S h ts).1 ∧ Ext S (mat S h ts).1 ∧ h + 1 < (mat S h ts).1.hs.length ∧
      isLin (mat S h ts).2 = true ∧
      ∀ F input, Ext (mat S h ts).1 F → Ctx F input →
        sumTerms (valF F input (h + 1)) (mat S h ts).2 = sumTerms (valF F input h) ts := by
  have g := grow_inv hI (h + 1)
  have gl := grow_length_ge S (h + 1)
  obtain ⟨a1, a2, a3, a4⟩ := alloc_spec g gl (by omega) ts
  refine ⟨a1, (grow_ext S _).trans a2, by simp only [mat]; omega, rfl, fun F input eF cF => ?_⟩
  simp only [mat, sumTerms_cons, sumTerms_nil, wireTerm]
  rw [valF_wire (eF.2.1 _ _ _ a4), cF (h + 1) (by have := eF.1; simp only [mat] at this; omega)]
  grind

theorem liftN_spec : ∀ (n : Nat) {S : St q} (h : Nat) (ts : List (Term q)), Inv S → h < S.hs.length →
    Inv (liftN n S h ts).1 ∧ Ext S (liftN n S h ts).1 ∧ h + n < (liftN n S h ts).1.hs.length ∧
      (isLin ts = true ∨ 0 < n → isLin (liftN n S h ts).2 = true) ∧
      ∀ F input, Ext (liftN n S h ts).1 F → Ctx F input →
        sumTerms (valF F input (h + n)) (liftN n S h ts).2 = sumTerms (valF F input h) ts
  | 0, S, h, ts, hI, hh => ⟨hI, Ext.refl S, hh, fun e => by rcases e with e | e; exact e; omega,
      fun _ _ _ _ => rfl⟩
  | n + 1, S, h, ts, hI, hh => by
    obtain ⟨m1, m2, m3, m4, m5⟩ := mat_spec hI h ts
    obtain ⟨l1, l2, l3, l4, l5⟩ := liftN_spec n (h + 1) (mat S h ts).2 m1 m3
    simp only [liftN]
    refine ⟨l1, m2.trans l2, by omega, fun _ => l4 (Or.inl m4), fun F input eF cF => ?_⟩
    rw [show h + (n + 1) = h + 1 + n by omega, l5 F input eF cF, m5 F input (l2.trans eF) cF]

theorem toH_spec {S : St q} (hI : Inv S) (r : Rep q) (hr : RepOk S r) (b : Nat) (hb : r.height ≤ b)
    (hbl : b < S.hs.length) :
    Inv (toH S r b).1 ∧ Ext S (toH S r b).1 ∧ (RepLin r ∨ r.height < b → isLin (toH S r b).2 = true) ∧
      ∀ F input, Ext (toH S r b).1 F → Ctx F input →
        sumTerms (valF F input b) (toH S r b).2 = repVal F input r := by
  cases r with
  | const c =>
    refine ⟨hI, Ext.refl S, fun _ => rfl, fun F input eF cF => ?_⟩
    simp only [toH, repVal, sumTerms_cons, sumTerms_nil, cF b (Nat.lt_of_lt_of_le hbl eF.1)]
    grind
  | form h ts =>
    simp only [Rep.height] at hb
    obtain ⟨l1, l2, l3, l4, l5⟩ := liftN_spec (b - h) h ts hI hr
    refine ⟨l1, l2, fun e => l4 (by rcases e with e | e; exact Or.inl e; exact Or.inr (by simp [Rep.height] at e; omega)),
      fun F input eF cF => ?_⟩
    have := l5 F input eF cF
    rw [show h + (b - h) = b by omega] at this
    exact this

theorem linearize_spec {S : St q} (hI : Inv S) (r : Rep q) (hr : RepOk S r) :
    Inv (linearize S r).1 ∧ Ext S (linearize S r).1 ∧ RepOk (linearize S r).1 (linearize S r).2 ∧
      RepLin (linearize S r).2 ∧
      ∀ F input, Ext (linearize S r).1 F → Ctx F input → repVal F input (linearize S r).2 = repVal F input r := by
  cases r with
  | const c => exact ⟨hI, Ext.refl S, trivial, trivial, fun _ _ _ _ => rfl⟩
  | form h ts =>
    simp only [linearize]
    split
    · rename_i e
      exact ⟨hI, Ext.refl S, hr, e, fun _ _ _ _ => rfl⟩
    · obtain ⟨m1, m2, m3, m4, m5⟩ := mat_spec hI h ts
      exact ⟨m1, m2, m3, m4, fun F input eF cF => m5 F input eF cF⟩

/-! ## Additions and products -/

theorem addForms_spec {S : St q} (hI : Inv S) (x y : Rep q) (hx : RepOk S x) (hy : RepOk S y) (sg : Fin q) :
    Inv (addForms S x y sg).1 ∧ Ext S (addForms S x y sg).1 ∧ RepOk (addForms S x y sg).1 (addForms S x y sg).2 ∧
      ∀ F input, Ext (addForms S x y sg).1 F → Ctx F input →
        repVal F input (addForms S x y sg).2 = repVal F input x + sg * repVal F input y := by
  have hxl := repOk_height hI hx
  have hyl := repOk_height hI hy
  obtain ⟨a1, a2, _, a4⟩ := toH_spec hI x hx (max x.height y.height) (Nat.le_max_left _ _) (by omega)
  obtain ⟨b1, b2, _, b4⟩ := toH_spec a1 y (hy.mono a2) (max x.height y.height) (Nat.le_max_right _ _)
    (by have := a2.1; omega)
  refine ⟨b1, a2.trans b2, by simp only [addForms, RepOk]; have := a2.1; have := b2.1; omega,
    fun F input eF cF => ?_⟩
  simp only [addForms]
  change sumTerms _ (_ ++ _) = _
  rw [sumTerms_append, sumTerms_scale, a4 F input (b2.trans eF) cF, b4 F input eF cF]

theorem addR_spec {S : St q} (hI : Inv S) (x y : Rep q) (hx : RepOk S x) (hy : RepOk S y) (sg : Fin q) :
    Inv (addR S x y sg).1 ∧ Ext S (addR S x y sg).1 ∧ RepOk (addR S x y sg).1 (addR S x y sg).2 ∧
      ∀ F input, Ext (addR S x y sg).1 F → Ctx F input →
        repVal F input (addR S x y sg).2 = repVal F input x + sg * repVal F input y := by
  cases x with
  | const a =>
    cases y with
    | const b => exact ⟨hI, Ext.refl S, trivial, fun _ _ _ _ => rfl⟩
    | form h ts => exact addForms_spec hI _ _ hx hy sg
  | form h ts => exact addForms_spec hI _ _ hx hy sg

theorem mulForms_spec {S : St q} (hI : Inv S) (x y : Rep q) (hx : RepOk S x) (hy : RepOk S y) :
    Inv (mulForms S x y).1 ∧ Ext S (mulForms S x y).1 ∧ RepOk (mulForms S x y).1 (mulForms S x y).2 ∧
      ∀ F input, Ext (mulForms S x y).1 F → Ctx F input →
        repVal F input (mulForms S x y).2 = repVal F input x * repVal F input y := by
  unfold mulForms
  split
  · rename_i e; subst e
    dsimp only
    obtain ⟨l1, l2, l3, l4, l5⟩ := linearize_spec hI x hx
    have hl := repOk_height l1 l3
    obtain ⟨a1, a2, a3, a4⟩ := toH_spec l1 _ l3 _ (Nat.le_refl _) hl
    refine ⟨a1, l2.trans a2, Nat.lt_of_lt_of_le hl a2.1, fun F input eF cF => ?_⟩
    change sumTerms _ (mulLin _ _) = _
    have h0 := cF (linearize S x).2.height (Nat.lt_of_lt_of_le hl (a2.trans eF).1)
    rw [sumTerms_mulLin _ h0 _ _ (a3 (Or.inl l4)) (a3 (Or.inl l4)), a4 F input eF cF,
      l5 F input (a2.trans eF) cF]
  · dsimp only
    obtain ⟨l1, l2, l3, l4, l5⟩ := linearize_spec hI x hx
    obtain ⟨m1, m2, m3, m4, m5⟩ := linearize_spec l1 y (hy.mono l2)
    have hxl := repOk_height m1 (l3.mono m2)
    have hyl := repOk_height m1 m3
    have hm : max (linearize S x).2.height (linearize (linearize S x).1 y).2.height <
        (linearize (linearize S x).1 y).1.hs.length := by omega
    obtain ⟨a1, a2, a3, a4⟩ := toH_spec m1 _ (l3.mono m2) _ (Nat.le_max_left _ _) hm
    obtain ⟨b1, b2, b3, b4⟩ := toH_spec a1 _ (m3.mono a2) _ (Nat.le_max_right _ _) (Nat.lt_of_lt_of_le hm a2.1)
    refine ⟨b1, l2.trans (m2.trans (a2.trans b2)), Nat.lt_of_lt_of_le hm (a2.trans b2).1,
      fun F input eF cF => ?_⟩
    change sumTerms _ (mulLin _ _) = _
    have h0 := cF _ (Nat.lt_of_lt_of_le hm (a2.trans (b2.trans eF)).1)
    rw [sumTerms_mulLin _ h0 _ _ (a3 (Or.inl l4)) (b3 (Or.inl m4)), a4 F input (b2.trans eF) cF,
      b4 F input eF cF, l5 F input (m2.trans (a2.trans (b2.trans eF))) cF,
      m5 F input (a2.trans (b2.trans eF)) cF]

theorem mulR_spec {S : St q} (hI : Inv S) (x y : Rep q) (hx : RepOk S x) (hy : RepOk S y) :
    Inv (mulR S x y).1 ∧ Ext S (mulR S x y).1 ∧ RepOk (mulR S x y).1 (mulR S x y).2 ∧
      ∀ F input, Ext (mulR S x y).1 F → Ctx F input →
        repVal F input (mulR S x y).2 = repVal F input x * repVal F input y := by
  cases x with
  | const a =>
    cases y with
    | const b => exact ⟨hI, Ext.refl S, trivial, fun _ _ _ _ => rfl⟩
    | form h ts => exact ⟨hI, Ext.refl S, hy, fun F input _ _ => by simp [mulR, repVal, sumTerms_scale]⟩
  | form h ts =>
    cases y with
    | const b => exact ⟨hI, Ext.refl S, hx, fun F input _ _ => by simp [mulR, repVal, sumTerms_scale]; grind⟩
    | form h' ts' => exact mulForms_spec hI _ _ hx hy

/-! ## Instructions and programs -/

theorem slotRep_ok {S : St q} (hI : Inv S) (s : Nat) : RepOk S (slotRep s) := hI.1

theorem slotRep_val {F : St q} {input : Nat → Fin q} (cF : Ctx F input) (hF : 1 ≤ F.hs.length) (s : Nat) :
    repVal F input (slotRep s) = input s := by
  have := cF 0 hF
  simp only [valF] at this
  simp only [slotRep, repVal, valF, sumTerms_cons, sumTerms_nil, wireTerm, this]
  grind

theorem reg_ok {S : St q} {regs : List (Rep q)} (h : ∀ r ∈ regs, RepOk S r) (i : Nat) : RepOk S (reg regs i) := by
  simp only [reg, List.getD_eq_getElem?_getD]
  cases e : regs[i]? with
  | none => trivial
  | some r => exact h r (List.mem_of_getElem? e)

theorem getD_map_val (F : St q) (input : Nat → Fin q) (regs : List (Rep q)) (i : Nat) :
    (regs.map (repVal F input)).getD i 0 = repVal F input (reg regs i) := by
  simp only [reg, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases regs[i]? <;> rfl

theorem bitOf_wOf_ge (bit : Nat → Nat → Nat) (input : Nat → Fin q) (s k : Nat) (hk : 64 ≤ k) :
    bitOf (wOf bit input s) k = false := by
  unfold bitOf wOf
  rw [BitVec.getLsbD_setWidth]
  simp [show ¬ k < 64 by omega]

def SelOk (bit : Nat → Nat → Nat) (input : Nat → Fin q) (op : FOp) : Prop :=
  ∀ s k i j, op = .sel s k i j → k < 64 → input (bit s k) = 0 ∨ input (bit s k) = 1

theorem compileOp_spec (bit : Nat → Nat → Nat) {S : St q} (hI : Inv S) (regs : List (Rep q))
    (hr : ∀ r ∈ regs, RepOk S r) (op : FOp) :
    Inv (compileOp bit S regs op).1 ∧ Ext S (compileOp bit S regs op).1 ∧
      RepOk (compileOp bit S regs op).1 (compileOp bit S regs op).2 ∧
      ∀ F input, Ext (compileOp bit S regs op).1 F → Ctx F input → SelOk bit input op →
        repVal F input (compileOp bit S regs op).2 = evalOp (wOf bit input) (regs.map (repVal F input)) op := by
  cases op with
  | add i j =>
    obtain ⟨a1, a2, a3, a4⟩ := addR_spec hI _ _ (reg_ok hr i) (reg_ok hr j) 1
    refine ⟨a1, a2, a3, fun F input eF cF _ => ?_⟩
    simp only [compileOp, evalOp, getD_map_val, a4 F input eF cF]; grind
  | sub i j =>
    obtain ⟨a1, a2, a3, a4⟩ := addR_spec hI _ _ (reg_ok hr i) (reg_ok hr j) (-1)
    refine ⟨a1, a2, a3, fun F input eF cF _ => ?_⟩
    simp only [compileOp, evalOp, getD_map_val, a4 F input eF cF]; grind
  | mul i j =>
    obtain ⟨a1, a2, a3, a4⟩ := mulR_spec hI _ _ (reg_ok hr i) (reg_ok hr j)
    exact ⟨a1, a2, a3, fun F input eF cF _ => by simp only [compileOp, evalOp, getD_map_val, a4 F input eF cF]⟩
  | const c => exact ⟨hI, Ext.refl S, trivial, fun _ _ _ _ _ => rfl⟩
  | sel s k i j =>
    by_cases hk : k < 64
    · obtain ⟨d1, d2, d3, d4⟩ := addR_spec hI _ _ (reg_ok hr i) (reg_ok hr j) (-1)
      obtain ⟨m1, m2, m3, m4⟩ := mulR_spec d1 _ _ (slotRep_ok d1 (bit s k)) d3
      obtain ⟨r1, r2, r3, r4⟩ := addR_spec m1 _ _ ((reg_ok hr j).mono (d2.trans m2)) m3 1
      simp only [compileOp, hk, ite_true]
      refine ⟨r1, d2.trans (m2.trans r2), r3, fun F input eF cF hsel => ?_⟩
      have hF : 1 ≤ F.hs.length := Nat.le_trans r1.1 eF.1
      rw [r4 F input eF cF, m4 F input (r2.trans eF) cF, d4 F input (m2.trans (r2.trans eF)) cF,
        slotRep_val cF hF]
      simp only [evalOp, getD_map_val, bitOf_wOf bit input s k hk]
      by_cases hb : input (bit s k) = 1
      · simp only [hb, decide_true, ite_true]; grind
      · have h0 : input (bit s k) = 0 := by
          rcases hsel s k i j rfl hk with h | h
          · exact h
          · exact absurd h hb
        simp only [h0]; grind
    · simp only [compileOp, hk, ite_false]
      exact ⟨hI, Ext.refl S, reg_ok hr j, fun F input _ _ _ => by
        simp only [evalOp, getD_map_val, bitOf_wOf_ge bit input s k (by omega)]; rfl⟩

theorem compileOps_spec (bit : Nat → Nat → Nat) : ∀ (ops : List FOp) (S : St q) (regs : List (Rep q)),
    Inv S → (∀ r ∈ regs, RepOk S r) →
    Inv (compileOps bit S regs ops).1 ∧ Ext S (compileOps bit S regs ops).1 ∧
      (∀ r ∈ (compileOps bit S regs ops).2, RepOk (compileOps bit S regs ops).1 r) ∧
      ∀ F input, Ext (compileOps bit S regs ops).1 F → Ctx F input → SelBool bit input ops →
        (compileOps bit S regs ops).2.map (repVal F input) =
          evalProg (wOf bit input) (regs.map (repVal F input)) ops
  | [], S, regs, hI, hr => ⟨hI, Ext.refl S, hr, fun _ _ _ _ _ => rfl⟩
  | op :: ops, S, regs, hI, hr => by
    obtain ⟨o1, o2, o3, o4⟩ := compileOp_spec bit hI regs hr op
    have hr' : ∀ r ∈ regs ++ [(compileOp bit S regs op).2], RepOk (compileOp bit S regs op).1 r := by
      intro r hm
      rcases List.mem_append.1 hm with h | h
      · exact (hr r h).mono o2
      · rw [List.mem_singleton.1 h]; exact o3
    obtain ⟨p1, p2, p3, p4⟩ := compileOps_spec bit ops _ _ o1 hr'
    refine ⟨p1, o2.trans p2, p3, fun F input eF cF hsel => ?_⟩
    simp only [compileOps, evalProg]
    rw [p4 F input eF cF (fun o ho => hsel o (List.mem_cons_of_mem _ ho)), List.map_append, List.map_singleton,
      o4 F input (p2.trans eF) cF (hsel op (List.mem_cons_self ..))]

/-! ## Assertions and gadgets -/

theorem addCheck_spec {S : St q} (hI : Inv S) (h : Nat) (ts : List (Term q)) :
    Inv (addCheck S h ts) ∧ Ext S (addCheck S h ts) ∧ (h, ts) ∈ (addCheck S h ts).checks := by
  have g := grow_inv hI (h + 1)
  have gl := grow_length_ge S (h + 1)
  have ge := grow_ext S (h + 1)
  refine ⟨⟨g.1, g.2.1, fun c hc => ?_⟩, ⟨ge.1, ge.2.1, fun c hc => List.mem_cons_of_mem _ (ge.2.2 c hc)⟩,
    List.mem_cons_self ..⟩
  rcases List.mem_cons.1 hc with e | e
  · subst e; exact gl
  · exact g.2.2 c e

theorem checks_vanish {S F : St q} {input : Nat → Fin q} (e : Ext S F) (hc : AllChecks F input) {h : Nat}
    {ts : List (Term q)} (m : (h, ts) ∈ S.checks) : sumTerms (valF F input h) ts = 0 :=
  hc _ (e.2.2 _ m)

theorem assertZero_spec {S : St q} (hI : Inv S) (r : Rep q) (hr : RepOk S r) :
    Inv (assertZero S r) ∧ Ext S (assertZero S r) ∧
      ∀ F input, Ext (assertZero S r) F → Ctx F input → AllChecks F input → repVal F input r = 0 := by
  cases r with
  | const c =>
    obtain ⟨c1, c2, c3⟩ := addCheck_spec hI 0 [⟨0, 0, c⟩]
    refine ⟨c1, c2, fun F input eF cF hc => ?_⟩
    have := checks_vanish eF hc c3
    have h0 := cF 0 (Nat.le_trans c1.1 eF.1)
    simp only [sumTerms_cons, sumTerms_nil, h0] at this
    simp only [repVal]; grind
  | form h ts =>
    obtain ⟨c1, c2, c3⟩ := addCheck_spec hI h ts
    exact ⟨c1, c2, fun F input eF cF hc => checks_vanish eF hc c3⟩

theorem assertEq_spec {S : St q} (hI : Inv S) (r : Rep q) (hr : RepOk S r) (s : Nat) :
    Inv (assertEq S r s) ∧ Ext S (assertEq S r s) ∧
      ∀ F input, Ext (assertEq S r s) F → Ctx F input → AllChecks F input → repVal F input r = input s := by
  obtain ⟨d1, d2, d3, d4⟩ := addR_spec hI r (slotRep s) hr (slotRep_ok hI s) (-1)
  obtain ⟨z1, z2, z3⟩ := assertZero_spec d1 _ d3
  refine ⟨z1, d2.trans z2, fun F input eF cF hc => ?_⟩
  have hz := z3 F input eF cF hc
  have hF : 1 ≤ F.hs.length := Nat.le_trans hI.1 (d2.trans (z2.trans eF)).1
  rw [d4 F input (z2.trans eF) cF, slotRep_val cF hF] at hz
  grind

theorem assertEqs_spec (rs : List (Rep q)) : ∀ (eqs : List (Nat × Nat)) (S : St q), Inv S →
    (∀ r ∈ rs, RepOk S r) →
    Inv (eqs.foldl (fun S e => assertEq S (reg rs e.1) e.2) S) ∧ Ext S (eqs.foldl (fun S e => assertEq S (reg rs e.1) e.2) S) ∧
      ∀ F input, Ext (eqs.foldl (fun S e => assertEq S (reg rs e.1) e.2) S) F → Ctx F input → AllChecks F input →
        ∀ e ∈ eqs, repVal F input (reg rs e.1) = input e.2
  | [], S, hI, _ => ⟨hI, Ext.refl S, fun _ _ _ _ _ _ h => nomatch h⟩
  | e :: eqs, S, hI, hr => by
    obtain ⟨a1, a2, a3⟩ := assertEq_spec hI (reg rs e.1) (reg_ok hr e.1) e.2
    obtain ⟨b1, b2, b3⟩ := assertEqs_spec rs eqs _ a1 (fun r h => (hr r h).mono a2)
    refine ⟨b1, a2.trans b2, fun F input eF cF hc e' he => ?_⟩
    rcases List.mem_cons.1 he with h | h
    · subst h; exact a3 F input (b2.trans eF) cF hc
    · exact b3 F input eF cF hc e' h

theorem assertZeros_spec (rs : List (Rep q)) : ∀ (zs : List Nat) (S : St q), Inv S →
    (∀ r ∈ rs, RepOk S r) →
    Inv (zs.foldl (fun S z => assertZero S (reg rs z)) S) ∧ Ext S (zs.foldl (fun S z => assertZero S (reg rs z)) S) ∧
      ∀ F input, Ext (zs.foldl (fun S z => assertZero S (reg rs z)) S) F → Ctx F input → AllChecks F input →
        ∀ z ∈ zs, repVal F input (reg rs z) = 0
  | [], S, hI, _ => ⟨hI, Ext.refl S, fun _ _ _ _ _ _ h => nomatch h⟩
  | z :: zs, S, hI, hr => by
    obtain ⟨a1, a2, a3⟩ := assertZero_spec hI (reg rs z) (reg_ok hr z)
    obtain ⟨b1, b2, b3⟩ := assertZeros_spec rs zs _ a1 (fun r h => (hr r h).mono a2)
    refine ⟨b1, a2.trans b2, fun F input eF cF hc z' hz => ?_⟩
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact a3 F input (b2.trans eF) cF hc
    · exact b3 F input eF cF hc z' h

theorem sumTerms_lin_slots (input : Nat → Fin q) (h0 : input 0 = 1) : ∀ cs : List (Nat × Fin q),
    sumTerms input (cs.map fun c => (⟨0, c.1, c.2⟩ : Term q)) = linSum input cs
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, sumTerms_cons, linSum, sumTerms_lin_slots input h0 cs, h0]; grind

theorem compileGadget_spec (bit : Nat → Nat → Nat) {S : St q} (hI : Inv S) (g : Gadget q) :
    Inv (compileGadget bit S g) ∧ Ext S (compileGadget bit S g) ∧
      ∀ F input, Ext (compileGadget bit S g) F → Ctx F input → AllChecks F input → g.Sem bit input := by
  cases g with
  | bool s =>
    obtain ⟨c1, c2, c3⟩ := addCheck_spec hI 0 [⟨s, s, 1⟩, ⟨0, s, -1⟩]
    refine ⟨c1, c2, fun F input eF cF hc => ?_⟩
    have := checks_vanish eF hc c3
    have h0 := cF 0 (Nat.le_trans c1.1 eF.1)
    simp only [valF] at this h0
    simp only [sumTerms_cons, sumTerms_nil, h0] at this
    simp only [Gadget.Sem]; grind
  | lin cs =>
    obtain ⟨c1, c2, c3⟩ := addCheck_spec hI 0 (cs.map fun c => ⟨0, c.1, c.2⟩)
    refine ⟨c1, c2, fun F input eF cF hc => ?_⟩
    have := checks_vanish eF hc c3
    have h0 := cF 0 (Nat.le_trans c1.1 eF.1)
    simp only [valF] at this h0
    simp only [Gadget.Sem]
    rw [← sumTerms_lin_slots input h0 cs]; exact this
  | prog ins ops eqs zeros =>
    have hr0 : ∀ r ∈ ins.map (slotRep (q := q)), RepOk S r := by
      intro r hm; obtain ⟨s, _, rfl⟩ := List.mem_map.1 hm; exact slotRep_ok hI s
    obtain ⟨p1, p2, p3, p4⟩ := compileOps_spec bit ops S _ hI hr0
    obtain ⟨e1, e2, e3⟩ := assertEqs_spec _ eqs _ p1 p3
    obtain ⟨z1, z2, z3⟩ := assertZeros_spec _ zeros _ e1 (fun r h => (p3 r h).mono e2)
    refine ⟨z1, p2.trans (e2.trans z2), fun F input eF cF hc hsel => ?_⟩
    have hF : 1 ≤ F.hs.length := Nat.le_trans hI.1 (p2.trans (e2.trans (z2.trans eF))).1
    have hv := p4 F input (e2.trans (z2.trans eF)) cF hsel
    have hins : (ins.map slotRep).map (repVal F input) = ins.map input := by
      simp only [List.map_map]; apply List.map_congr_left; intro s _; exact slotRep_val cF hF s
    rw [hins] at hv
    refine ⟨fun e he => ?_, fun z hz => ?_⟩
    · rw [← hv, getD_map_val]; exact e3 F input (z2.trans eF) cF hc e he
    · rw [← hv, getD_map_val]; exact z3 F input eF cF hc z hz

theorem build_spec (bit : Nat → Nat → Nat) : ∀ (gs : List (Gadget q)) (S : St q), Inv S →
    Inv (gs.foldl (compileGadget bit) S) ∧ Ext S (gs.foldl (compileGadget bit) S) ∧
      ∀ F input, Ext (gs.foldl (compileGadget bit) S) F → Ctx F input → AllChecks F input →
        ∀ g ∈ gs, g.Sem bit input
  | [], S, hI => ⟨hI, Ext.refl S, fun _ _ _ _ _ _ h => nomatch h⟩
  | g :: gs, S, hI => by
    obtain ⟨a1, a2, a3⟩ := compileGadget_spec bit hI g
    obtain ⟨b1, b2, b3⟩ := build_spec bit gs _ a1
    refine ⟨b1, a2.trans b2, fun F input eF cF hc g' hg => ?_⟩
    rcases List.mem_cons.1 hg with h | h
    · subst h; exact a3 F input (b2.trans eF) cF hc
    · exact b3 F input eF cF hc g' h

theorem init_inv : Inv (init : St q) :=
  ⟨by simp [init], fun h a b => by simp [init] at b; omega, fun c hc => by simp [init] at hc⟩

/-- Every height of a built state above the input starts with the one wire. -/
theorem build_oneInv (bit : Nat → Nat → Nat) (gs : List (Gadget q)) : OneInv (build bit gs) :=
  (build_spec bit gs init init_inv).1.2.1

/-! ## The finished circuit -/

theorem toCircuit_layerAt (F : St q) (inSize : Nat) (link : Nat × Nat) (pub : List Nat) (h : Nat) :
    (toCircuit F inSize link pub).layerAt h =
      if h < F.hs.length - 1 then
        { wires := (wiresAt F (h + 1)).toList, checks := (F.checks.filter (·.1 == h)).map (·.2) }
      else ⟨[], []⟩ := by
  simp only [QCircuit.layerAt, toCircuit, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hh : h < F.hs.length - 1
  · have hl : h < (List.range (F.hs.length - 1)).length := by simpa using hh
    simp only [hh, ite_true, List.getElem?_eq_getElem hl, List.getElem_range, Option.map_some, Option.getD_some]
  · have hl : (List.range (F.hs.length - 1)).length ≤ h := by simp; omega
    simp only [hh, ite_false, List.getElem?_eq_none hl, Option.map_none, Option.getD_none]

theorem toCircuit_val (F : St q) (inSize : Nat) (link : Nat × Nat) (pub : List Nat) (input : Nat → Fin q) :
    ∀ h, (toCircuit F inSize link pub).val input h = valF F input h
  | 0 => rfl
  | h + 1 => by
    funext w
    simp only [QCircuit.val, valF, toCircuit_val F inSize link pub input h, toCircuit_layerAt]
    by_cases hh : h < F.hs.length - 1
    · simp only [hh, ite_true]
    · simp only [hh, ite_false, wiresAt_ge (show F.hs.length ≤ h + 1 by omega)]

/-- Recover the constant wire and every emitted check, including checks
whose height is not the last one. -/
theorem compiled_checks (bit : Nat → Nat → Nat) (gs : List (Gadget q)) (inSize : Nat) (link : Nat × Nat)
    (pub : List Nat) (input : Nat → Fin q) (h : (toCircuit (build bit gs) inSize link pub).Holds input) :
    Ctx (build bit gs) input ∧ AllChecks (build bit gs) input := by
  have b1 := (build_spec bit gs init init_inv).1
  refine ⟨ctx_of h.1 (build_oneInv bit gs), ?_⟩
  change (toCircuit (gs.foldl (compileGadget bit) init) inSize link pub).Holds input at h
  intro c hc
  have hl := b1.2.2 c hc
  have hl' : c.1 < (gs.foldl (compileGadget bit) init).hs.length - 1 := by omega
  have := h.2 c.1 (by simp only [toCircuit, List.length_map, List.length_range]; exact hl') c.2 (by
    rw [toCircuit_layerAt]; simp only [hl', ite_true]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨c, ⟨hc, rfl⟩, rfl⟩)
  rwa [toCircuit_val] at this

/-- **Compiler soundness.** On every input on which the compiled circuit holds, every gadget's
meaning holds. -/
theorem compile_sound_aux (bit : Nat → Nat → Nat) (gs : List (Gadget q)) (inSize : Nat) (link : Nat × Nat)
    (pub : List Nat) (input : Nat → Fin q) (h : (toCircuit (build bit gs) inSize link pub).Holds input) :
    ∀ g ∈ gs, g.Sem bit input := by
  obtain ⟨ctx, checks⟩ := compiled_checks bit gs inSize link pub input h
  exact (build_spec bit gs init init_inv).2.2 _ input (Ext.refl _) ctx checks

end Compile

open Compile in
/-- **The compiled circuit** of a list of gadgets. -/
def compile {q : Nat} [NeZero q] (bit : Nat → Nat → Nat) (gs : List (Gadget q)) (inSize : Nat)
    (link : Nat × Nat) (pub : List Nat) : QCircuit q :=
  toCircuit (build bit gs) inSize link pub

theorem compile_pubBits {q : Nat} [NeZero q] (bit : Nat → Nat → Nat) (gs : List (Gadget q)) (inSize : Nat)
    (link : Nat × Nat) (pub : List Nat) : (compile bit gs inSize link pub).pubBits = pub := rfl

/-- **Compiler soundness.** On every input on which the compiled circuit `Holds`, every gadget
holds: booleanity and linear relations of the input slots, and for every program, under the
condition that its selection bits are `0` or `1`, each asserted register has the value `evalProg`
gives it from the committed input slots. -/
theorem compile_sound {q : Nat} [NeZero q] (bit : Nat → Nat → Nat) (gs : List (Gadget q)) (inSize : Nat)
    (link : Nat × Nat) (pub : List Nat) (input : Nat → Fin q) (h : (compile bit gs inSize link pub).Holds input) :
    ∀ g ∈ gs, g.Sem bit input :=
  Compile.compile_sound_aux bit gs inSize link pub input h


/-- Successful array evaluation of the emitted layers establishes gadget semantics. -/
theorem check_compiled_sound {q : Nat} [NeZero q] (bit : Nat → Nat → Nat) (gs : List (Gadget q))
    (inSize : Nat) (link : Nat × Nat) (pub : List Nat) (a : Array (Fin q))
    (h : checkWitness (compile bit gs inSize link pub) a = true) :
    ∀ g ∈ gs, g.Sem bit (readInput a) :=
  compile_sound bit gs inSize link pub _ (checkWitness_sound h)

end Dsig.Sidecar
