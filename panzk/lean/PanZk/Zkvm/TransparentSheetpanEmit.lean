import PanZk.Zkvm.TransparentSheetpan
import PanZk.Zkvm.TransparentLinks

/-! # The cycle's codeword lookup verifier as `dsig-sheetpan` pieces

`lake exe transparent-sheetpan-emit <dir>` writes, for each shape of the
recursive cycle's codeword lookup (`dsig-sheetpan` `transition::wrap::successor::codeword`),
the pointer link's transparent verifier (`TransparentLinks.verify`) lowered
by `TransparentSheetpan`:

the same for the recursive step's canopy lookup (`canopy_link`):

* `<name>.spg`: the template (`TransparentSheetpan.tmpl`), one region;
* `<name>.sps`: little-endian 64-bit words, `SPS1`, then the shape the
  program is for (its length, then `PointerLinkCo::transparent_shape` with
  every segment's selector zero), the cells, the region's lane variables,
  the schedule (its length, then per step `tag a b`: `0 cell n` absorb,
  `1 w 0` absorb a word, `2 cell 0` draw) and the export cells (their
  number, then the cells).

The selectors are zero because a registration places the segments, and a
shape's table width is one of those it serves: both enter the program only
in the constant coordinates its claims are lifted by, which the verifying
key replaces by its own layout's (`dsig-sheetpan` `link_replay` matches a
link's shape without them). -/

namespace PanZk.Zkvm.TransparentSheetpanEmit

open PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentSheetpan PanZk.Zkvm.TransparentLinks
open Dsig.Sheetpan.Gen

/-- The lookup of `2^entry` tuples of five words (8-word entries in a
segment of `entry + 9` variables) by `2^lanes` reads of 8-word rows, one
port a row: value words 0..5, address 5, enable 7. -/
def tupleLink (bitVars entry lanes : Nat) (widths : List Nat) : Link :=
  { bitVars, shared := false, indexed := true,
    parts := [{ seg := { vars := entry + 9, sel := 0 }, entryVars := entry, slotVars := 9,
                columns := [0, 64, 128, 192, 256] }],
    widths,
    hosts := [{ seg := { vars := lanes + 9, sel := 0 }, laneVars := lanes, strideVars := 9,
                ptrSeg := { vars := lanes + 6, sel := 0 },
                ports := [{ enWord := 7, valWords := [0, 1, 2, 3, 4], addrWord := some 5 }] }] }

/-- `PointerLinkCo::transparent_shape` of a link, its selectors as given. -/
def shapeWords (L : Link) : List Nat :=
  let seg := fun (s : Seg) => [s.vars, s.sel]
  [L.bitVars, if L.shared then 1 else 0, if L.indexed then 1 else 0, L.parts.length, L.ncols]
    ++ L.parts.flatMap (fun p => seg p.seg ++ [p.entryVars, p.slotVars] ++ p.columns)
    ++ [L.widths.length] ++ L.widths ++ [L.hosts.length]
    ++ L.hosts.flatMap fun h =>
      seg h.seg ++ [h.laneVars, h.strideVars] ++ seg h.ptrSeg ++ [h.ports.length]
        ++ h.ports.flatMap fun p => p.enWord :: p.coordWords

/-- The recursive step's Merkle canopy lookup (`dsig-sheetpan` `circuit_layout::verifier_coprocessors`):
`2^18` words of the `canopy` arena read by 128 lanes of 64 words of `canopy_q`,
seventeen ports a lane (value word `2 p`, address word `2 p + 1`), all enabled
by word 34. -/
def canopyLink : Link :=
  { bitVars := 28, shared := false, indexed := true,
    parts := [{ seg := { vars := 24, sel := 0 }, entryVars := 18, slotVars := 6, columns := [0] }],
    widths := [4, 4, 4, 3, 3],
    hosts := [{ seg := { vars := 19, sel := 0 }, laneVars := 7, strideVars := 12,
                ptrSeg := { vars := 18, sel := 0 },
                ports := (List.range 17).map fun p => { enWord := 34, valWords := [2 * p], addrWord := some (2 * p + 1) } }] }

/-- The two cycle shapes: one opening's 2^13 tuples and 2^7 reads in a
27-variable table, a tree key's two openings in a 28-variable one; and the
step's canopy. -/
def shapes : List (String × Link) :=
  [("tuple_link_13_7", tupleLink 27 13 7 [5, 4, 4]), ("tuple_link_14_8", tupleLink 28 14 8 [4, 4, 3, 3]),
   ("canopy_link", canopyLink)]

-- The widths are `PointerLinkCo::chunk_widths` of the entry variables, and
-- both shapes are ones `PointerLinkCo::new` accepts.
#guard shapes.all fun (_, L) => L.ok && (parse (shapeWords L)).isSome

def words (ws : List Nat) : ByteArray :=
  ws.foldl (fun b w => wordBytes b w.toUInt64) ByteArray.empty

def evWords : Ev → List Nat
  | .absorb c n => [0, c, n]
  | .word w => [1, w.toNat, 0]
  | .draw c => [2, c, 0]

def emit (dir name : String) (L : Link) : IO Unit := do
  let (_, st) := build {} (verify L)
  let prog := st.prog
  let some sched := schedule prog st | throw (IO.userError s!"{name}: no schedule")
  let l := lower prog
  let ex := exportCells l
  IO.FS.writeBinFile s!"{dir}/{name}.spg" (tmpl prog).bytes
  let shape := shapeWords L
  IO.FS.writeBinFile s!"{dir}/{name}.sps" (words (
    [0x31535053, shape.length] ++ shape ++ [l.next, laneVars l, sched.length] ++ sched.flatMap evWords
      ++ [ex.length] ++ ex))
  IO.println s!"{name}: {prog.length} steps, {l.next} cells, {l.rows.size} rows, {sched.length} transcript steps, {ex.length} exports"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  for (name, L) in shapes do
    emit dir name L

end PanZk.Zkvm.TransparentSheetpanEmit

def main (args : List String) : IO Unit := PanZk.Zkvm.TransparentSheetpanEmit.main args
