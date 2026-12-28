-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryLeg

/-! Candidate edit leg, separate from the emitted directory state programs.
The shared proof in SolanaSquaredDirectoryBookSound checks both versions. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.ObliviousDirectoryAccount

set_option autoImplicit false

/-- In the web variant the 26 cells after the observations hold the debt,
credential shape, five directory blocks and six web policy blocks, in order.
The web receiver has a zero place. Its debt is bound to the transaction by
the edit receiver, which checks the original place and the entire fact. -/
def editTrailerM (web : Bool) (start : Nat) (authority config : DW) (base zero : Wire) :
    SemM (List DW) := do
  if web then
    let z : DW := ⟨zero, zero, zero, zero⟩
    let more := (← cellsM (← constW (BitVec.ofNat 64 start)) 26).toArray
    let y := fun i => more[i]?.getD zero
    let b := fun i => (⟨y (4*i), y (4*i+1), y (4*i+2), y (4*i+3)⟩ : DW)
    whenW (← ~w (← eqD (b 0) z)) (do
      let policy ← chainM z [b 7, b 8, b 9, b 10, b 11, b 12]
      let dir ← chainM z [b 2, b 3, b 4, b 5, b 6, policy]
      sameD authority (← chainM z [dir, b 1])
      requireW (← ~w (← eqD (b 12) z))
      requireLtW zero base
      requireChildM base (b 12) config z (b 0))
    return [b 0]
  else
    return []

/-- The existing edit body with a compile-time choice of trailer. -/
def editWithM (web : Bool) (c keyC : Dsig.Compiler.SlabCircuit.SlabCircuit) : SemM Wire := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let header := (← cellsM zero 26).toArray
  let x := fun i => header[i]?.getD zero
  let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
  let tx := block 0
  let key := block 1
  let nonce := x 8
  let slot := x 9
  let config ← chainM z [block 3, block 4, block 5, block 6]
  sameD config (dwAt 6)
  let pre ← commitM (block 7) (block 8) (block 9) config
  sameD pre (dwAt 2)
  let data ← constW 26#64
  let values := (← cellsM data ((c.numWords + 1) / 2)).toArray
  let w := fun i => values[i]?.getD zero
  let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
  Mosaic.rows c w
  requireEqW slot (w 2)
  let a ← editDigestM w 20 (w 1) zero
  let b ← editDigestM w 70 (w 2) zero
  sameD (block 7) (← hashD a (block 10))
  let directory ← hashD b (block 11)
  let extra ← editTrailerM web (26 + (c.numWords + 1) / 2) (block 3) config (x 11) zero
  let fact ← chainM z ([← Mosaic.constantKey keyC, a, b, block 10, block 11,
    dg 0, dg 4, dg 8, dg 12, dg 16] ++ extra)
  let post ← commitM directory (block 8) (block 9) config
  let code ← constW Kind.edit.code
  let bound ← chainM pre [block 12, tx, key, ⟨nonce, slot, code, zero⟩]
  requireW (← ~w (← eqD (block 4) z))
  requireLtW zero (x 10)
  requireChildM (x 10) (block 4) config bound (← hashD post fact)
  resultM post tx key (block 12) nonce slot zero

/-- Uninstalled two-receiver directory leg. The registered book and emitter
continue to use `entryM .edit` and the original ten-block fact. -/
def webEditEntryM := editWithM true Edit.policyCircuit Edit.circuit

def webEditBook : SemBook :=
  { name := "ssq_directory_edit_web", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "directory_edit_web" 1 8 webEditEntryM] }

#assert_std_axioms editTrailerM editWithM webEditBook

end PanZk.Zkvm.SolanaSquared.DirectoryFrame
