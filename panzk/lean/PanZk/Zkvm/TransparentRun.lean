import PanZk.Zkvm.SemVmRefine

/-! # Straight-line verifier programs over a child's transcript streams

A transparent SemVM child proof is verified by replaying a word duplex: every
value the prover sent is absorbed as words, every challenge is drawn as words,
and the schedule of absorbs and draws is fixed by the child's program and
shape (`dsig_binfield::BinTranscript` has no labels and no lengths). A
coprocessor's verifier is then a function of two word streams, the absorbed
words and the drawn words, that computes in `GF(2^320)` and states checks.

This file fixes that function's form and its compilation to a SemVM region:

* `VOp` is one step of a verifier program: take a field value from a stream at
  a fixed word offset, a constant, an affine combination, a product, a check
  that a value is zero, a check that a stream word is a fixed public word.
* `accepts prog S` is the reference meaning on streams `S`.
* `compileOps ncarry prog` is the list of region operations Rust loads.
  Stream `s` is read from the heap at the cell pointer held in value `s` of
  the lane (`arg0`, `arg1`, then the carried inputs); word `w` of a stream is
  half `w % 2` of cell `base + w / 2`.
* `runSrc` is the region with exactly those operations.

`TransparentRunSound` proves, for every program, heap and lane input, that an
accepting run of the compiled operations implies `accepts` on the streams the
heap holds at the lane's pointers. What ties those streams to one duplex run
is the replay region's statement, not this file's. -/

namespace PanZk.Zkvm.TransparentRun

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open Dsig.BinField

set_option autoImplicit false

/-- One step of a verifier program. Value-producing steps append one field
value each; a step names earlier values by their position in that list. -/
inductive VOp where
  /-- The field value whose five limbs are words `off .. off + 4` of `stream`. -/
  | input (stream off : Nat)
  | const (c : BinExt320)
  /-- `c + Σ κ_i · x_i`. -/
  | lin (c : BinExt320) (ts : List (Nat × BinExt320))
  | mul (a b : Nat)
  /-- The check that value `a` is zero. -/
  | zero (a : Nat)
  /-- The check that word `off` of `stream` is the public word `w`. -/
  | word (stream off : Nat) (w : BitVec 64)
  deriving DecidableEq, Repr

/-- Word `off` of each stream. -/
abbrev Streams := Nat → Nat → BitVec 64

/-- The field value at word offset `off` of stream `s`. -/
def extAt (S : Streams) (s off : Nat) : BinExt320 :=
  BinExt320.ofWords (S s off).toNat (S s (off + 1)).toNat (S s (off + 2)).toNat
    (S s (off + 3)).toNat (S s (off + 4)).toNat

/-- The values computed so far and whether every check so far held. -/
structure VSt where
  regs : List BinExt320
  ok : Bool

def VSt.x (st : VSt) (i : Nat) : BinExt320 := st.regs.getD i 0

def vstep (S : Streams) (st : VSt) : VOp → VSt
  | .input s off => { st with regs := st.regs ++ [extAt S s off] }
  | .const c => { st with regs := st.regs ++ [c] }
  | .lin c ts => { st with regs := st.regs ++ [ts.foldl (fun acc t => acc + t.2 * st.x t.1) c] }
  | .mul a b => { st with regs := st.regs ++ [st.x a * st.x b] }
  | .zero a => { st with ok := st.ok && decide (st.x a = 0) }
  | .word s off w => { st with ok := st.ok && decide (S s off = w) }

def run (prog : List VOp) (S : Streams) : VSt := prog.foldl (vstep S) ⟨[], true⟩

/-- **The reference meaning**: every check of `prog` holds on the streams `S`. -/
def accepts (prog : List VOp) (S : Streams) : Prop := (run prog S).ok = true

instance (prog : List VOp) (S : Streams) : Decidable (accepts prog S) := by
  unfold accepts; infer_instance

/-- A step's stream index is below `n`. -/
def VOp.wf (n : Nat) : VOp → Bool
  | .input s _ => decide (s < n)
  | .word s _ _ => decide (s < n)
  | _ => true

/-- Every stream index of `prog` names `arg0`, `arg1` or one of the `ncarry`
carried inputs of the lane. -/
def wellFormed (ncarry : Nat) (prog : List VOp) : Bool := prog.all (VOp.wf (2 + ncarry))

/-- Every word the step reads from stream `s` is below word `n`. -/
def VOp.readsBelow (s n : Nat) : VOp → Bool
  | .input s' off => s' != s || decide (off + 5 ≤ n)
  | .word s' off _ => s' != s || decide (off < n)
  | _ => true

/-- Every word `prog` reads from stream `s` is below word `n`. The emitter
checks it for stream 1 against the call table's drawn words, so a step reads
no drawn word the replay chain leaves unconstrained. -/
def readsBelow (s n : Nat) (prog : List VOp) : Bool := prog.all (VOp.readsBelow s n)

/-- Word values a step's compiled operations append. -/
def VOp.words : VOp → Nat
  | .input .. => 12
  | .zero .. => 10
  | .word .. => 7
  | _ => 0

/-- The read of cell `base_s + c` under the lane's constant-one value `one`,
with the three operations' first fresh value id `nw`: the cell's two words are
values `nw + 2` and `nw + 3`. -/
def readCellOps (one s c nw : Nat) : List SOp :=
  [.const (BitVec.ofNat 64 c), .add s nw, .consRead one (nw + 1)]

/-- The operations of one step. `one` is the id of the lane's constant one and
`nw` the next fresh word value id. -/
def compileOp (one nw : Nat) : VOp → List SOp
  | .input s off =>
    let c := off / 2
    let ws := [nw + 2, nw + 3, nw + 6, nw + 7, nw + 10, nw + 11]
    readCellOps one s c nw ++ readCellOps one s (c + 1) (nw + 4) ++ readCellOps one s (c + 2) (nw + 8) ++
      [.extFromWords ((ws.drop (off % 2)).take 5)]
  | .const c => [.extLin c []]
  | .lin c ts => [.extLin c (ts.map fun t => (t.1, 0, t.2))]
  | .mul a b => [.extMul a b]
  | .zero a =>
    [.extToWords a, .or nw (nw + 1), .or (nw + 5) (nw + 2), .or (nw + 6) (nw + 3), .or (nw + 7) (nw + 4),
      .neZero (nw + 8), .trap (nw + 9)]
  | .word s off w =>
    readCellOps one s (off / 2) nw ++
      [.const w, .xor (nw + 2 + off % 2) (nw + 4), .neZero (nw + 5), .trap (nw + 6)]

def compileFrom (one : Nat) : Nat → List VOp → List SOp
  | _, [] => []
  | nw, op :: rest => compileOp one nw op ++ compileFrom one (nw + op.words) rest

/-- The operations of a verifier region with `ncarry` carried inputs: the
constant one (value `2 + ncarry`), then the program's steps. -/
def compileOps (ncarry : Nat) (prog : List VOp) : List SOp :=
  .const 1#64 :: compileFrom (2 + ncarry) (3 + ncarry) prog

/-- Word `w` of the stream at cell pointer `base` of a heap. -/
def heapStream (heap : BitVec 64 → BitVec 64 × BitVec 64) (base : BitVec 64) (w : Nat) : BitVec 64 :=
  let cell := heap (base + BitVec.ofNat 64 (w / 2))
  if w % 2 = 0 then cell.1 else cell.2

/-- The streams a lane names: stream `s` starts at the cell pointer in its
value `s` (`arg0`, `arg1`, then the carried inputs). -/
def laneStreams (heap : BitVec 64 → BitVec 64 × BitVec 64) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) :
    Streams :=
  fun s w => heapStream heap (([a0, a1] ++ cs).getD s 0#64) w

/-- The region that runs `prog`. Its return value is the constant one. -/
def runSrc (regionId : Nat) (name : String) (ncarry : Nat) (prog : List VOp) : SemSrc :=
  SP.regionC regionId name 1 ncarry do
    modify fun st => { st with
      nvals := st.nvals + 1 + (prog.map VOp.words).sum
      nexts := st.nexts + (prog.filter fun op => op.words = 0 || op matches .input ..).length
      ops := (compileOps ncarry prog).reverse ++ st.ops }
    pure (2 + ncarry)

end PanZk.Zkvm.TransparentRun
