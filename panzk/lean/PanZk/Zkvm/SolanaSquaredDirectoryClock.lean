-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Trees

/-! The program of the first shape in a directory's key. Both branches consume
the frame, config and place of a leg and return the ordinary 17 words. Tag 0
is the end of a batch, which counts one up and sets the slot. Tag 1 is a
drained clock edit. A pending queue still uses the edit child.

What a closing pays to check a program's proof grows with the words of the
program's regions, however few of its lanes run. So both are written out here
and neither is rows of a circuit.

The latter's heap is the first 216 cells of the ordinary edit child with
word 11 set to 1. No receipt, signature or path arena is needed. The only
mutable bytes in the 397-byte state are the clock. Expiry is at read time.
The metadata slot can lag after a seal, so it is set, not incremented. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryClock

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open DirectoryFrame (Wire commitM resultM)
open DirectoryEditChild
open DirectoryIndex (Node sameNodeM zeroNodeM checkCanonicalM)
open PanZk.Zkvm.MlDsaBook (sameL)

set_option autoImplicit false

def block (x : Nat → Wire) (i : Nat) := dwFrom x (4*i)

def authorityM (x : Nat → Wire) (top : Node) (zero : Wire) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let home := nodeAt x 348
  checkCanonicalM home
  let topC ← commitD50M top zero
  let homeC ← commitD50M home zero
  let roster ← chainM z (⟨x 424, x 425, zero, zero⟩ ::
    (List.finRange 10).map (fun i => block x (96 + i.val)))
  let auth ← chainM z [topC, homeC, dwFrom x 366, ⟨x 370, x 371, x 372, zero⟩, roster]
  sameD auth (block x 13)
  sameD (← chainM z [block x 13, block x 14]) (block x 3)
  requireW (← ~w (← eqD (block x 4) z))

/-- Match all 20 observations made by native replay, including the zero
fee and the empty-queue deadline. Only the preimage clock is spliced. -/
def replayM (x : Nat → Wire) (zero : Wire) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let one ← constW 1#64
  let op ← constW 4#64
  let deadline ← constW 0xffffffffffffffff#64
  requireLeW (x 65) (x 9)
  sameD (block x 16) ⟨op, x 65, x 9, zero⟩
  sameD (block x 17) z
  sameD (block x 18) ⟨zero, zero, zero, one⟩
  sameD (block x 19) ⟨zero, deadline, x 199, x 199⟩
  let stmt ← hashClockM (x 9) zero
  let edit ← hashEditM (nodeAt x 348) op stmt z zero
  sameD (block x 20) edit
  sameL ((List.range 50).map (fun i => x (134+i))) ((List.range 50).map (fun i => x (84+i)))

/-- The clock does not spend a nullifier or edit either tree. Check both
openings against the same roots, including the depth-32 allocation limit. -/
def rootsM (sf : StateFieldsW) (m : MetaW) : SemM Unit := do
  sameNodeM m.gapRoot sf.gapRoot
  sameNodeM m.recRoot sf.recRoot
  sameD m.nfRoot sf.nfRoot
  requireLtW m.liveCount (← constW 0xffffffff#64)
  requireEqW m.nextFree (← addKW m.liveCount 1#64)

def metadataM (x : Nat → Wire) (sf : StateFieldsW) (zero : Wire) : SemM Unit := do
  let m := metaAt x 184
  let t := metaAt x 216
  openMetaM (block x 10) m zero
  openMetaM (block x 11) t zero
  rootsM sf m
  rootsM sf t
  requireEqW t.liveCount m.liveCount
  requireEqW t.metaSlot (x 9)
  requireEqW t.mailCount m.mailCount
  sameD t.mailRoot m.mailRoot
  sameD t.v2Chain (← hashD m.v2Chain (block x 20))

def frameM (x : Nat → Wire) (a b zeroBlock preRoot config : DW) (zero : Wire) : SemM Wire := do
  let cfg ← chainM zeroBlock [block x 3, block x 4, block x 5, block x 6]
  sameD cfg config
  let pre ← commitM (block x 7) (block x 8) (block x 9) cfg
  sameD pre preRoot
  sameD (block x 7) (← hashD a (block x 10))
  let directory ← hashD b (block x 11)
  let post ← commitM directory (block x 8) (block x 9) cfg
  sameD post (block x 15)
  resultM post (block x 0) (block x 1) (block x 12) (x 8) (x 9) zero

def tickM : SemM Wire := do
  let zero ← constW 0#64
  let inputs := (← cellsM zero 216).toArray
  let x := fun i => if i < 432 then inputs[i]?.getD zero else zero
  let ws := fun i => x (84+i)
  replayM x zero
  let a ← hash397M ws (x 65) zero
  let b ← hash397M ws (x 9) zero
  let sf ← extractStateFieldsM ws zero
  sameNodeM sf.queueHead (← zeroNodeM)
  authorityM x sf.toprfKey zero
  metadataM x sf zero
  frameM x a b ⟨zero, zero, zero, zero⟩ (dwAt 2) (dwAt 6) zero

/-- One batch more, in bytes 273 to 281 of the state's preimage, which lie in the words 34 and 35. No other byte moves. -/
def sequenceM (w w' : Nat → Wire) : SemM Unit := do
  let old ← extractWordM w 273
  let new ← extractWordM w' 273
  requireEqW new (← addKW old 1#64)
  let low ← constW 0xff#64
  let high ← constW 0xffffffffffffff00#64
  requireEqW (← andW (w' 34) low) (← andW (w 34) low)
  requireEqW (← andW (w' 35) high) (← andW (w 35) high)
  sameL ((List.range 34).map w') ((List.range 34).map w)
  sameL ((List.range 14).map (fun i => w' (36+i))) ((List.range 14).map (fun i => w (36+i)))

/-- The end of a batch: the queue is empty, the slot does not go back, the batch counts one up and nothing else of the
state moves, nor its metadata. The heap is laid as a clock's as far as the two preimages, which end at the word 184. -/
def sealM : SemM Wire := do
  let zero ← constW 0#64
  let inputs := (← cellsM zero 92).toArray
  let x := fun i => if i < 184 then inputs[i]?.getD zero else zero
  let w := fun i => x (84+i)
  let w' := fun i => x (134+i)
  requireLeW (x 65) (x 9)
  sequenceM w w'
  let a ← hash397M w (x 65) zero
  let b ← hash397M w' (x 9) zero
  let queue ← extractNodeM w 165
  sameNodeM queue (← zeroNodeM)
  sameD (block x 11) (block x 10)
  frameM x a b ⟨zero, zero, zero, zero⟩ (dwAt 2) (dwAt 6) zero

def dispatchM : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let tag := (← consReadW (← constW 5#64).toConsPtr).2
  requireLeW tag one
  let callee ← addW tag one
  callW callee zero zero ((dwAt 2).wires ++ (dwAt 6).wires)

def book : SemBook :=
  { name := "ssq_directory_seal_clock", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [SemM.regionC 0 "directory_seal_clock" 1 8 dispatchM,
             SemM.regionC 1 "directory_seal" 1 8 sealM,
             SemM.regionC 2 "directory_clock" 1 8 tickM] }

#assert_std_axioms authorityM replayM rootsM metadataM frameM tickM sequenceM sealM dispatchM book
end PanZk.Zkvm.SolanaSquared.DirectoryClock
