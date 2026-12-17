import PanZk.Solana.FoldAbsorb
import PanZk.Zkvm.WordCompile

/-!
# The fold's fixed Step program: words and rows

`stepCircuit` is the one Step program the recursive cycle (`PanZk.Zkvm.CycleSound`) registers for
folding Solana banks. It reads one state of `Fold.stateWords` words (words `0 .. 1293`, the
declared inputs; no public words) and writes the next state at `outputOffset = 1294`. Between
them, six parts run in a fixed order, each through its own copy of the state:

| part | from | to | action |
|---|---|---|---|
| `beginRows` | input | `stage 1` | `Act.begin` |
| `openRows` | `stage 1` | `stage 2` | `Act.openChange` |
| `absorbRows` | `stage 2` | `stage 3` | `Act.chunkPush` or `Act.chunkRoot` (16 compressions) |
| `mergeRows` | `stage 3` | `stage 4` | `Act.mergePush` or `Act.mergeRoot` (1 compression) |
| `finishRows` | `stage 4` | `stage 5` | `Act.finishOld` or `Act.finishNew` (32 compressions) |
| `closeRows` | `stage 5` | output | `Act.close` |

Each part acts or copies its state, as its private flag words say; nothing in the circuit depends
on a bank's number of changes or on its account sizes. The BLAKE3 compressions (49) all go through
`FoldRows.comp`. The constants (`LatticeSlab.constRows`) sit after the state copies.

This module holds the circuit value only, so that an emitter can import it without
`PanZk.Zkvm.CycleSound`; `FoldStep.stepCircuit_acts` states what it proves.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit
open PanZk.Zkvm.WordCompile (WordCircuit slabRowToWord)
open PanZk.Solana.Fold
open PanZk.Solana.LatticeSlab (constRows constWords)

set_option autoImplicit false

/-! ## Layout -/

/-- The output state. -/
def outB : Nat := stateWords
/-- The constant words. -/
def constB : Nat := 2 * stateWords
/-- The state copy after part `k` (`1 ≤ k ≤ 5`). -/
def stageB (k : Nat) : Nat := constB + constWords + stateWords * (k - 1)
def beginB : Nat := stageB 6
def openB : Nat := beginB + beginWords
def absorbB : Nat := openB + openWords
def mergeB : Nat := absorbB + absorbWords
def finishB : Nat := mergeB + mergeWords
def closeB : Nat := finishB + finishWords
def stepWords : Nat := closeB + closeWords

theorem stepWords_eq : stepWords = 52464 := rfl

/-! ## The circuit -/

def stepRows : List SlabAndRow :=
  constRows constB ++
  beginRows 0 (stageB 1) beginB ++
  openRows (stageB 1) (stageB 2) openB ++
  absorbRows constB (stageB 2) (stageB 3) absorbB ++
  mergeRows constB (stageB 3) (stageB 4) mergeB ++
  finishRows constB (stageB 4) (stageB 5) finishB ++
  closeRows (stageB 5) outB closeB

/-- **The fold's Step program.** Inputs: the state (`stateWords` words); outputs: the next state
at `stateWords`. -/
def stepCircuit : WordCircuit :=
  { numWords := stepWords, inputWords := stateWords, outputOffset := outB, outputWords := stateWords,
    andRows := stepRows.map slabRowToWord, mulRows := [] }

end PanZk.Solana.FoldStep
