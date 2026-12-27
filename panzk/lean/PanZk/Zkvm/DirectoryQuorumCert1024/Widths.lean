-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Regions

/-!
# The widths of the certificate's lanes

Building this module prints, for each region `20` to `31`, the words of a lane as the region compiler
gives them (`(SemReg.compile src).circuit.numWords`), the lanes a certificate takes
(`QuorumCertBook.certLanes`), and their product; then the three sums. The numbers are the compiler's:
nothing here is an estimate. Regions `17` and `12` are the edit child's and are not compiled here; their
lanes are in `certLanes` and their widths are measured where they are defined.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl

/-- One region's line: its number, name, lane width, rows, operations, carried words. -/
def widthRow (s : SemSrc) : Nat × String :=
  let r := SemReg.compile s
  (r.circuit.numWords,
    s!"{s.regionId} {s.name} words={r.circuit.numWords} andRows={r.circuit.andRows.length} mulRows={r.circuit.mulRows.length} effects={r.effects.length} ops={s.ops.length} ncarry={s.ncarry}")

#eval do
  let mut lanes := 0
  let mut laneWords := 0
  for s in certSrcs do
    let (w, line) := widthRow s
    let n := ((certLanes.find? fun (p : String × Nat) => p.1 == s.name).map fun (p : String × Nat) => p.2).getD 0
    lanes := lanes + n
    laneWords := laneWords + n * w
    IO.println s!"{line} lanes={n} laneWords={n * w}"
  IO.println s!"regions 20..31: lanes={lanes} laneWords={laneWords}"
  IO.println s!"arena cells of a certificate={certCells} words={2 * certCells}"
  let sponge := ((certLanes.find? fun (p : String × Nat) => p.1 == "dir_ts12_sponge").map fun (p : String × Nat) => p.2).getD 0
  IO.println s!"region 17 lanes of a certificate={sponge}"

end PanZk.Zkvm.QuorumCertBook
