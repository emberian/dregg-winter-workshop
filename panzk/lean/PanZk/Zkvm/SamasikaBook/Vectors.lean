-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.VrfThreshold

/-!
# Known answers of the consensus rules, for the Rust engine

One line each: `t stake total threshold`; `m j` and the sixteen entries of `missTable`'s row `j`; `a` (small parameters) and `b`
(`ssqParams`) with the numbers of a summary after one block more, over gaps from one slot to more than a whole window.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.Samasika

/-- Parameters under which a short chain crosses epochs, and leaves the grace period. -/
def smallParams : Params where
  subWindowSlots := 4
  slotsPerEpoch := 48
  seedCutoff := 32
  graceSubWindows := 3
  settleSubWindows := 1
  forkSubWindows := 10

def vectors (_ : Unit) : String := Id.run do
  let mut out := ""
  for (s, t) in [(0, 0), (0, 100), (5, 0), (1 <<< 63, 1), ((1 <<< 32) + 1, 0), (1, 1), (1, 2), (50, 100), (1, 1000000), (1, 5000000000), (999999, 1000000), (4611686018427387903, 4611686018427387904), (3, 18446744073709551615), (18446744073709551615, 18446744073709551615), (123456789, 987654321)] do
    out := out ++ s!"t {s} {t} {thresholdValue s t}\n"
  for j in List.range 8 do
    out := out ++ s!"m {j} {String.intercalate " " ((List.range 16).map fun d => toString (missEntry j d))}\n"
  let z := SolanaSquared.Book.Dg.zero
  -- Most gaps are under one and a half sub-windows; every thirteenth may be longer than a whole window.
  for (tag, q, near) in [("a", smallParams, 3), ("b", ssqParams, 24576)] do
    let mut s := genesis q z z z
    let mut x := 7
    for i in List.range 160 do
      x := (x * 1103515245 + 12345) % 2147483648
      let gap := if i % 13 = 12 then 1 + x / 16 % (14 * q.subWindowSlots) else 1 + x / 16 % near
      s := Samasika.stepDensity q s (s.globalSlot + gap)
      out := out ++ s!"{tag} {s.chainLength} {s.globalSlot} {s.epoch} {s.slotInEpoch} {s.minWindowDensity} {String.intercalate " " (s.subWindows.map toString)}\n"
  return out

end PanZk.Zkvm.Samasika.Book
