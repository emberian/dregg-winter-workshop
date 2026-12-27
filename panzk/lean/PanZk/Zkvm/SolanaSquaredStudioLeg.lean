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
open DirectoryFrame (commitM requireChildM resultM)

set_option autoImplicit false

/-- The common 52-word directory header followed by the Studio tape.
Calling the same entry without a matching proof must fail in the VM. -/
def boundEntry (mint : Bool) : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let words := (← cellsM zero 32).toArray
  let w := fun i => words[i]?.getD zero
  let block := fun i => (⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3)⟩ : DW)
  let tx := block 0
  let key := block 1
  let inst := block 12
  let shape := block 6
  let config ← chainM z [block 3, block 4, block 5, shape]
  sameD config (dwAt 6)
  let pre ← commitM (block 7) (block 8) (block 9) config
  sameD pre (dwAt 2)
  sameD (block 13) (block 7)
  sameD (block 14) (block 9)
  sameD (block 15) config
  let (post, request) ← transitionM mint 52
  request.checkAccount inst
  let code ← constW (if mint then 4#64 else 5#64)
  let bound ← chainM pre [inst, tx, key, ⟨w 8,w 9,code,zero⟩]
  requireW (← ~w (← eqD shape z))
  requireLtW zero (w 10)
  requireChildM (w 10) shape config bound (← hashD post (← request.commit))
  resultM post tx key inst (w 8) (w 9) zero

def boundBook (mint : Bool) : SemBook :=
  { name := if mint then "studio_mint_bound" else "studio_move_bound"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "studio_bound" 1 8 (boundEntry mint)] }

#assert_std_axioms transitionM Request.commit boundEntry boundBook

end PanZk.Zkvm.SolanaSquared.Studio
