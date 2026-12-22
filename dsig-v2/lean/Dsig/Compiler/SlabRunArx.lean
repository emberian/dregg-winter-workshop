import Dsig.Compiler.SlabRun
import Dsig.Compiler.SlabCallArx

/-!
# `Dsig.Compiler.SlabRunArx` — running a circuit's add-rotate-xor call blocks

A circuit whose call blocks are `arx` blocks (`arxCo`, as `ofArxBlock` writes) and packed `arx2`
blocks (`arxCoPacked`, `ofPackedBlock`) is run by `Circuit.run` with `arxFns`: an instance's output words are the
program evaluated at its input words.

A packed block's relation is a function of its input words (`arxCoPacked`: every bit of a port word
is a value bit). An `arx` block of width `W` fixes only the low `W` bits of its output words; the
run writes each output value zero above bit `W`, and those are the canonical outputs
(`ArxCall.canon`). `arxFns_ok` is `FnOkOn` for them, so `Circuit.run_eq_on` says: for every
satisfying witness whose `arx` output words are `W`-bit values, running the definitions from its
input words gives it. `dsig_slab::slab_circuit::LoadedSlabCircuit::run` writes the same words.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- An `arx` or packed call block, by its program and families. -/
inductive ArxCall where
  | arx (width : Nat) (prog : Arx.Prog width) (families : List Family)
  | packed (prog : Arx.Prog 32) (families : List Family)

def ArxCall.block : ArxCall → CallBlock
  | .arx W p fs => ⟨arxCo W p, fs⟩
  | .packed p fs => ⟨arxCoPacked p, fs⟩

/-- An `arx` instance's output words: the program at the low `W` bits of the input words, each
value zero above bit `W`. -/
def arxRun (W : Nat) (prog : Arx.Prog W) (i : List (BitVec 64)) : List (BitVec 64) :=
  (prog.eval (i.map (·.setWidth W))).map (·.setWidth 64)

/-- A packed instance's output words: the program at the values the input words hold, packed. -/
def packedRun (prog : Arx.Prog 32) (i : List (BitVec 64)) : List (BitVec 64) :=
  packList (prog.eval (unpackList i))

def ArxCall.run : ArxCall → List (BitVec 64) → List (BitVec 64)
  | .arx W p _ => arxRun W p
  | .packed p _ => packedRun p

/-- The output words the run writes: `W`-bit values for an `arx` block, any for a packed one. -/
def ArxCall.canon : ArxCall → List (BitVec 64) → Prop
  | .arx W _ _, o => ∀ x ∈ o, x.toNat < 2 ^ W
  | .packed .., _ => True

/-- The function of each block of a list of call blocks. -/
def arxFns (l : List ArxCall) : Fns := fun k => (l[k]?).map ArxCall.run

/-- Block `k`'s output words are canonical. -/
def arxCanon (l : List ArxCall) (k : Nat) (o : List (BitVec 64)) : Prop := ∀ a, l[k]? = some a → a.canon o

theorem setWidth_setWidth_of_lt {W : Nat} (x : BitVec 64) (h : x.toNat < 2 ^ W) :
    (x.setWidth W).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt]

/-- **The blocks' functions give their canonical outputs.** -/
theorem arxFns_ok (base : SlabCircuit) (l : List ArxCall) :
    FnOkOn ⟨base, l.map ArxCall.block⟩ (arxFns l) (arxCanon l) := by
  intro k b run hb hrun i o hrel hcan
  simp only [List.getElem?_map] at hb
  simp only [arxFns] at hrun
  cases ha : l[k]? with
  | none => simp [ha] at hb
  | some a =>
    simp only [ha, Option.map_some, Option.some.injEq] at hb hrun
    subst hb hrun
    have hc := hcan a ha
    cases a with
    | arx W p xs =>
      have hrel' : o.map (·.setWidth W) = p.eval (i.map (·.setWidth W)) := hrel
      show o = (p.eval (i.map (·.setWidth W))).map (·.setWidth 64)
      rw [← hrel', List.map_map]
      apply List.ext_getElem (by simp)
      intro n h1 _
      simp only [List.getElem_map, Function.comp_apply]
      exact (setWidth_setWidth_of_lt _ (hc _ (List.getElem_mem h1))).symm
    | packed p xs => exact hrel

/-- **Running a circuit of arx call blocks gives its canonical witness**: for every satisfying
witness whose `arx` output words are values of the block's width, the run from its input words is
it on every word. Who discharges `hok`: the emitter, which writes an order only when
`Circuit.runOkFast` accepts it (`Circuit.runOk_of_fast`). -/
theorem arx_run_eq (base : SlabCircuit) (l : List ArxCall) (inputs : List Nat) (ds : List Def)
    (hok : (Circuit.mk base (l.map ArxCall.block)).runOk (arxFns l) inputs ds = true)
    (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64)
    (hs : (Circuit.mk base (l.map ArxCall.block)).Sat pubIo w)
    (hcan : (Circuit.mk base (l.map ArxCall.block)).Canon (arxCanon l) w)
    (hw0 : ∀ i ∈ inputs, w0 i = w i) :
    ∀ k, k < base.numWords → (Circuit.mk base (l.map ArxCall.block)).run (arxFns l) ds w0 k = w k :=
  Circuit.run_eq_on _ _ (arxFns_ok base l) inputs ds hok pubIo w w0 hs hcan hw0

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.arx_run_eq
