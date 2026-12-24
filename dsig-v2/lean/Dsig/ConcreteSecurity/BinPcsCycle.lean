/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.ConcreteSecurity.BinPcsPlan

/-!
# `BinPcs`: the shapes of the recursive cycle

The keys of a recursive cycle (`dsig-sheetpan`, `transition::wrap::compact_params`) open their
tables at rate `1/16` with a nine-variable final word: `27` variables folded `[6, 3, 3]` for a
chain and `28` folded `[6, 4, 3]` for a tree, both to the classical tier with 22 grinding bits.
These two shapes are outside the plan table of `BinPcsShipped`, where Rust computes them by the
same accounting. Here each is a valid shape that meets its target under the accounting of
`Dsig.ConcreteSecurity.BinPcsPlan` (the Johnson radius with the `[CWYZ26]` affine fold, no
proximity conjecture) and misses it with one query fewer, by kernel reduction, and so has the
verifier statement `Row.OpeningSound`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

/-- The opening shapes of a chain registration and of a tree registration. -/
def cycleRows : List Row :=
  [ ⟨27, .classical128, 4, [6, 3, 3], 9, 22, 270465, 3440, 116081, 87⟩,
    ⟨28, .classical128, 4, [6, 4, 3], 9, 22, 270465, 3440, 116081, 87⟩ ]

theorem cycleRows_meet : cycleRows.all Row.meets = true := by decide +kernel

theorem cycleRows_tight : cycleRows.all Row.tight = true := by decide +kernel

/-- At both shapes, under `[CWYZ26]`, the verifier accepts a claim false on every list member on
at most `2^-184` of its coins and grinding words. -/
theorem cycleRows_opening_sound : ∀ r ∈ cycleRows, r.OpeningSound :=
  rows_opening_sound cycleRows cycleRows_meet

#assert_std_axioms cycleRows_meet cycleRows_tight cycleRows_opening_sound

end Dsig.ConcreteSecurity.BinPcsPlan
