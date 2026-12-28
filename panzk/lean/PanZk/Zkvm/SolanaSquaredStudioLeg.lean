-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredStudio
import PanZk.Zkvm.SolanaSquaredDirectoryLeg

/-!
# Studio legs of the shared account

The child named by the Studio pin must authenticate the guest request.
The outer program checks the record, both paths of every tree write and
the instance of the collection. It accepts neither a host verdict nor an
empty child. Register only with a descriptor of the hiding guest verifier.
-/
namespace PanZk.Zkvm.SolanaSquared.Studio

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open DirectoryFrame (commitM resultM)

set_option autoImplicit false

/-- One output of the pinned child. A public byte of a seven-word
digest occupies its own word. The binding uses whole little-endian
words, including the high zeros in its last word. -/
inductive OutputField where
  | byte (x : Option (W .u64)) (shift : UInt8)
  | whole (x : W .u64)

def Request.fields (r : Request) : List OutputField :=
  (r.publicIO.flatMap fun d => (List.range 50).map fun i =>
    .byte d[i/8]? (UInt8.ofNat (8*(i%8)))) ++ (r.whole ++ r.binding).map OutputField.whole

def OutputField.readM (z mask : W .u64) : OutputField → SemM (W .u64)
  | .byte x shift => do andW (← shrW (x.getD z) shift) mask
  | .whole x => pure x

def compareM (out z mask : W .u64) (i : Nat) : List OutputField → SemM Unit
  | [] => pure ()
  | f :: fs => do
    requireEqW (← f.readM z mask) (← wordM out i)
    compareM out z mask (i+1) fs

def receiveM (base : W .u64) (shape : DW) (r : Request) : SemM Unit := do
  let out ← childM base
  sameD shape (← fourM (fun i => wordM out (0+i)) 0)
  let z ← constW 0#64
  let mask ← constW 255#64
  compareM out z mask nameWords r.fields

/-- The common directory header, then the four descriptor names (Agate,
Bloom, Weave and handover), then the update tape. The registry also
commits to all 50 bytes of the original collection key. -/
def boundEntry (mint : Bool) : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let words := (← cellsM zero 44).toArray
  let w := fun i => words[i]?.getD zero
  let block := fun i => (⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3)⟩ : DW)
  let inst := block 12
  let registry ← chainM z [block 20, ⟨w 84,w 85,w 86,zero⟩, block 13, block 14, block 15, block 16]
  sameD registry (block 6)
  let config ← chainM z [block 3, block 4, block 5, registry]
  sameD config (dwAt 6)
  sameD (← commitM (block 7) (block 8) (block 9) config) (dwAt 2)
  sameD (block 17) (block 7)
  sameD (block 18) (block 9)
  sameD (block 19) config
  let (post, request) ← transitionM mint 68 mint
  request.checkAccount inst
  let mut shape := block 16
  for i in [0:3] do
    let selected ← eqW request.program (← constW (BitVec.ofNat 64 i))
    shape ← muxD selected (block (13+i)) shape
  requireW (← ~w (← eqD shape z))
  requireLtW zero (w 10)
  receiveM (w 10) shape request
  resultM post (block 0) (block 1) inst (w 8) (w 9) zero

def boundBook (mint : Bool) : SemBook :=
  { name := if mint then "studio_mint_bound" else "studio_move_bound"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry mint)] ++
      (if mint then [SemM.regionC 10 "studio_climb" 1 15 climbM] else []) }

#assert_std_axioms climbM transitionM Request.commit receiveM boundEntry boundBook

end PanZk.Zkvm.SolanaSquared.Studio
