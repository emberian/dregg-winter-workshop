import PanZk.Solana.Fold
import PanZk.Solana.BankStep
import PanZk.Zkvm.WordCompile

/-!
# The Join program of the Solana bank fold: words and rows

`joinCircuit` is the one Join program the recursive cycle registers for the fold of
`PanZk.Solana.Fold`. Its declared inputs are the left state (`Fold.stateWords` words), then the
right state; its declared outputs, from `outputOffset = 2 * stateWords`, are the joined state
(`Program::join_from_lean_wprg`). It publishes no other word. `FoldJoin.joinCircuit_jact` states
what every satisfying trace does: one of the three actions of `Fold.JAct`.

Three selector words `fC`, `fK`, `fH` (concatenate, close a bank, chain) are each `0` or all-ones
and at least one is all-ones (`boolRow`, `oneRow`). A mode's conditions and its output words are
rows gated by its selector (`gatedRow`): `s ∧ L = 0`, so `L = 0` when the mode is selected. The
gadgets the modes share run ungated on their own words, which a mode's gated rows tie to state
words: one adder (`n` of a concatenation, `k` of a close or a chain), the 1024 coordinate adders
(the joined `acc` of a concatenation, the child's lattice vector of a close), the opening hash
`SHA-256(inner ‖ serialize raw)` and the bank hash. Every gadget is satisfiable for any words it
reads, so the prover fills them in every mode.

An addition row leaves its carries in the high half of the sum word, so a compression's output
word or a Step's accumulator word holds its value in the low bits only. Where a mode ties such a
word to another, it compares exactly the bits `Fold.dec` reads: the low halves of a hash word
(`lowRow`), the low 16 bits of a coordinate (`laneRow`). A trace's state words then follow from the
registers the bank fixes, whatever its children's high halves hold.

Both hashes are stated as SHA-256 add-rotate-xor instances, as the bank circuits state them: the
opening is a `Sha256ArxChain` chain of 33 instances with `BankSlab.rawLinkRows` tying its message to
`serialize accX`, the bank hash is `BankSlab.bankRows accS` with `BankSlab.bankInsts` (35). A cycle
program is a `WordCircuit`, which has AND rows only, so `Sha256ArxChain.instsRows` discharges the
68 instances with one compression region each (`shaRows`).

Words: the two input states and the output state, then the selectors, the order check of a
concatenation (the zero tests of both `n`, the address bytes and their borrow chain, the selects
of `first` and `last`), the shared adder, the bound on the closed bank's number of changes, the
coordinate adders (`accX` the left operand, which is the opened parent vector in a close), the
opening chain's words, the bank hash's words, then the 68 compression regions.
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (wd addRow sumLin)
open PanZk.Passkey.Sha256ArxChain (hashRows chainInsts instsRows)
open PanZk.Zkvm.WordCompile (WordCircuit slabRowToWord)
open PanZk.Solana.Fold (stateWords tagAt h0At hAt kAt nAt firstAt lastAt activeAt accAt)

set_option autoImplicit false

/-! ## Words -/

/-- Word `i` of the left state. -/
def lW (i : Nat) : Nat := i
/-- Word `i` of the right state. -/
def rW (i : Nat) : Nat := stateWords + i
/-- Word `i` of the joined state. -/
def oW (i : Nat) : Nat := 2 * stateWords + i

def wBase : Nat := 3 * stateWords
/-- The selectors: concatenate, close, chain. -/
def fC : Nat := wBase
def fK : Nat := wBase + 1
def fH : Nat := wBase + 2
/-- Carries of `n + (2^64 - 1)` for the left and the right `n`: the top bit is `n ≠ 0`. -/
def nzA : Nat := wBase + 3
def nzB : Nat := wBase + 4
/-- Both `n` nonzero, and that under the concatenation selector. -/
def gW : Nat := wBase + 5
def hW : Nat := wBase + 6
/-- The 32 bytes of the left `last` and of the right `first`, and the borrow chain over them. -/
def byteA (p : Nat) : Nat := wBase + 7 + p
def byteB (p : Nat) : Nat := wBase + 39 + p
def ltC : Nat := wBase + 71
/-- Select temporaries of `first` and `last`. -/
def selF (j : Nat) : Nat := wBase + 103 + j
def selL (j : Nat) : Nat := wBase + 111 + j
/-- The shared adder `addX + addY = addS`. -/
def addX : Nat := wBase + 119
def addY : Nat := wBase + 120
def addS : Nat := wBase + 121
/-- Carries of the closed bank's `n + (2^64 - 65537)`. -/
def boundC : Nat := wBase + 122
/-- Coordinate adders `accX i + (right acc i) = accS i`, carries `accC i`. -/
def accX (i : Fin 1024) : Nat := wBase + 123 + i.val
def accC (i : Fin 1024) : Nat := wBase + 1147 + i.val
def accS (i : Fin 1024) : Nat := wBase + 2171 + i.val
/-- The opening chain: initial hash value, 528 message words, the 33 instances' outputs. -/
def openIv : Nat := wBase + 3195
def openMsg (j : Nat) : Nat := wBase + 3203 + j
def openOut : Nat := wBase + 3731
/-- The bank hash's words (`BankSlab.bankWords`). -/
def bankBase : Nat := wBase + 3995
/-- The 68 compression regions. -/
def shaBase : Nat := bankBase + PanZk.Solana.BankSlab.bankWords
def joinWords : Nat := shaBase + 936 * 68

/-! ## Row shapes -/

/-- Bit 0 of word `i` is `v` when `g` is all-ones. -/
def bitRow (g i : Nat) (v : Bool) : SlabAndRow :=
  gatedRow (.sel g) ((SlabLin.shift i (.sll 63)).xor
    (SlabLin.const (if v then 0x8000000000000000#64 else 0#64)))

/-- Word `a` is `b` when `g` is all-ones. -/
def eqRow (g a : Nat) (b : SlabLin) : SlabAndRow := gatedRow (.sel g) ((wd a).xor b)

/-- The low halves of words `a` and `b` agree when `g` is all-ones. -/
def lowRow (g a b : Nat) : SlabAndRow :=
  gatedRow (.sel g) ((SlabLin.shift a (.sll 32)).xor (SlabLin.shift b (.sll 32)))

/-- The low 16 bits of words `a` and `b` agree when `g` is all-ones: the same coordinate of
`(Z/2^16)^1024`, which is all `Fold.dec` reads of an accumulator word. -/
def laneRow (g a b : Nat) : SlabAndRow :=
  gatedRow (.sel g) ((SlabLin.shift a (.sll 48)).xor (SlabLin.shift b (.sll 48)))

/-- All-ones when the top bit of word `c` is set, otherwise zero. -/
def mask (c : Nat) : SlabLin := SlabLin.shift c (.sar 63)

/-! ## Rows -/

def modeRows : List SlabAndRow := [boolRow fC, boolRow fK, boolRow fH, oneRow [fC, fK, fH]]

/-- `accS i = accX i + (right acc i)` modulo `2^64`. -/
def accRows : List SlabAndRow :=
  (List.finRange 1024).flatMap fun i =>
    [addRow (wd (accX i)) (wd (rW (accAt + i.val))) (accC i),
     SlabAndRow.eqLin (wd (accS i)) (sumLin (wd (accX i)) (wd (rW (accAt + i.val))) (accC i))]

/-- SHA-256 of `inner ‖ serialize (accX)`: 2080 bytes in 33 blocks. -/
def openRows : List SlabAndRow :=
  hashRows (openIv + ·) openMsg 2080 33 ++ PanZk.Solana.BankSlab.rawLinkRows accX openMsg

def openInsts : List (List Nat × List Nat) := chainInsts (openIv + ·) openMsg openOut 33

/-- The 68 compressions as rows. -/
def shaRows : List SlabAndRow :=
  instsRows (openInsts ++ PanZk.Solana.BankSlab.bankInsts bankBase) shaBase

/-- Concatenate two runs of changes. -/
def concatRows : List SlabAndRow :=
  [bitRow fC (lW tagAt) false, bitRow fC (rW tagAt) false, bitRow fC (lW activeAt) false,
   bitRow fC (rW activeAt) false,
   carryRow (wd (lW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzA,
   carryRow (wd (rW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzB,
   ⟨mask nzA, mask nzB, wd gW⟩, ⟨wd fC, wd gW, wd hW⟩, topBitRow (.sel hW) ltC 1#64,
   eqRow fC (oW tagAt) SlabLin.zero, eqRow fC (oW activeAt) SlabLin.zero,
   eqRow fC addX (wd (lW nAt)), eqRow fC addY (wd (rW nAt)), eqRow fC (oW nAt) (wd addS)] ++
  (List.range 32).map (fun p => BankStep.byteRow (lW lastAt) p (byteA p)) ++
  (List.range 32).map (fun p => BankStep.byteRow (rW firstAt) p (byteB p)) ++
  BankStep.ltRows ((List.range 32).map fun p => (wd (byteA p), wd (byteB p))) ltC ++
  (List.range 8).flatMap (fun j =>
    [⟨mask nzA, (wd (lW (firstAt + j))).xor (wd (rW (firstAt + j))), wd (selF j)⟩,
     eqRow fC (oW (firstAt + j)) ((wd (rW (firstAt + j))).xor (wd (selF j))),
     ⟨mask nzB, (wd (rW (lastAt + j))).xor (wd (lW (lastAt + j))), wd (selL j)⟩,
     eqRow fC (oW (lastAt + j)) ((wd (lW (lastAt + j))).xor (wd (selL j)))]) ++
  (List.finRange 1024).flatMap fun i =>
    [laneRow fC (accX i) (lW (accAt + i.val)), laneRow fC (oW (accAt + i.val)) (accS i)]

/-- Close a bank. -/
def closeRows : List SlabAndRow :=
  [bitRow fK (lW tagAt) true, bitRow fK (rW tagAt) false, bitRow fK (rW activeAt) false,
   carryRow (wd (rW nAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 65537))) SlabLin.zero boundC,
   topBitRow (.sel fK) boundC 0#64,
   eqRow fK (oW tagAt) (SlabLin.const 1#64),
   eqRow fK addX (wd (lW kAt)), eqRow fK addY (SlabLin.const 1#64), eqRow fK (oW kAt) (wd addS)] ++
  (List.range 8).flatMap fun j =>
    [lowRow fK (openOut + 8 * 32 + j) (lW (hAt + j)),
     lowRow fK (PanZk.Solana.BankSlab.innerMsg bankBase j) (lW (hAt + j)),
     eqRow fK (oW (h0At + j)) (wd (lW (h0At + j))),
     lowRow fK (oW (hAt + j)) (PanZk.Solana.BankSlab.digestBase bankBase + j)]

/-- Chain two chains of banks. -/
def chainRows : List SlabAndRow :=
  [bitRow fH (lW tagAt) true, bitRow fH (rW tagAt) true,
   eqRow fH (oW tagAt) (SlabLin.const 1#64),
   eqRow fH addX (wd (lW kAt)), eqRow fH addY (wd (rW kAt)), eqRow fH (oW kAt) (wd addS)] ++
  (List.range 8).flatMap fun j =>
    [lowRow fH (lW (hAt + j)) (rW (h0At + j)),
     eqRow fH (oW (h0At + j)) (wd (lW (h0At + j))), eqRow fH (oW (hAt + j)) (wd (rW (hAt + j)))]

def joinRows : List SlabAndRow :=
  modeRows ++ addNoOverflowRows addX addY addS ++ accRows ++ concatRows ++ closeRows ++
    chainRows ++ openRows ++ PanZk.Solana.BankSlab.bankRows accS bankBase ++ shaRows

/-! ## The program -/

/-- **The Join program.** -/
def joinCircuit : WordCircuit :=
  { numWords := joinWords, inputWords := 2 * stateWords, outputOffset := 2 * stateWords,
    outputWords := stateWords, andRows := joinRows.map slabRowToWord, mulRows := [] }

theorem joinWords_eq : joinWords = 72365 := rfl

end PanZk.Solana.FoldJoin
