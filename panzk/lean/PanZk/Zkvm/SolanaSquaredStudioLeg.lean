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

/-- The receiver returns the verified descriptor, then one word per
public byte and the seven little-endian words of the 50-byte context.
The last context word is compared in full, including the high zeros. -/
def receiveM (base : W .u64) (shape : DW) (r : Request) : SemM Unit := do
  let out ← childM base
  sameD shape (← fourM (fun i => wordM out (0+i)) 0)
  let z ← constW 0#64
  let mask ← constW 255#64
  let mut atWord := nameWords
  for d in r.publicIO do
    for i in [0:50] do
      let x ← shrW (d.getD (i/8) z) (UInt8.ofNat (8*(i%8)))
      requireEqW (← andW x mask) (← wordM out atWord)
      atWord := atWord + 1
  for x in r.binding do
    requireEqW x (← wordM out atWord)
    atWord := atWord + 1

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
  let (post, request) ← transitionM mint 68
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
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry mint)] }

#assert_std_axioms transitionM Request.commit receiveM boundEntry boundBook

end PanZk.Zkvm.SolanaSquared.Studio
