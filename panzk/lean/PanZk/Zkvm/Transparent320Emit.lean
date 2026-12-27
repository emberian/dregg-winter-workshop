-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Transparent320Book
import PanZk.Zkvm.Transparent320Opening
import PanZk.Zkvm.SemVmLinkChecks

/-! # SVD5 registration for a hiding slab

One ties record, then one lowered program. The book reads its own
descriptor and publishes its six-word name followed by the public words
and the four words of binding. Addresses are words unless marked cells. -/

namespace PanZk.Zkvm.Transparent320

open SemVmRegionsEmit TransparentMachine TransparentOpeningNative
open Dsig.BinField

set_option autoImplicit false

def descriptor320 (c : TransparentHiding.Circuit) (calls : List (Nat × Bool))
    (lanes : Nat) (wiring : List (Nat × Nat)) (seg : Seg bin320) : Option (Array Nat) := do
  guard (seg.loads.length % 2 == 0 && seg.gates.length % 2 == 0 && seg.gates.all (·.fits))
  let sp := sponges bin320 c.sh
  let aliases := (aliases320 c.sh).toArray
  let consts := seg.loads.filterMap fun l => match l with | .const x => some x | _ => none
  let call := 16
  let sponge := call + upTo 2 calls.length / 2
  let segs := sponge + upTo 2 sp.length / 2
  let loads := segs + 8
  let gates := loads + 1 + seg.loads.length/2
  let words := gates + seg.gates.length/2
  let endTies := words + aliases.size + wiring.length + c.stated.length
  let data := 2 * (endTies + seg.words.length)
  let len := upTo 16 (data + 5 + 5*consts.length)
  let drawn := len + upTo 2 (calls.map Prod.fst).sum
  let exports := drawn + upTo 2 (17 * (calls.filter Prod.snd).length)
  let trees := exports + upTo 2 (6*64*c.publicWords + 5*64*(c.sh.queries+1))
  let columns := trees + upTo 2 (sp.map fun p => p.1.sum + 17).sum
  let packs := columns + 320
  let out := upTo 4 (packs + aliases.size) / 2
  let file := upTo 4 (out + (6 + upTo 2 c.stated.length) / 2)
  let h : Head := {
    blocks := len/16, self := 0, calls := (2*call, 2*call+calls.length), absorbed := len, drawn
    segs := (segs, loads), file, out, exports, sponges := (2*sponge, 2*sponge+sp.length), trees
    lanes := len + lanes, columns, packs, stop := file + 8 + 4*seg.registers }
  let pad (a : Array Nat) (n : Nat) := a ++ Array.replicate (n-a.size) 0
  let mut a := (h.words.toArray.set! 0 (magic320 + h.blocks)) ++
    (calls.map fun p => p.1 + if p.2 then 256 else 0).toArray
  a := pad a (2*sponge) ++ (sp.map fun p => p.1.sum + p.2 * 2^32).toArray
  a := pad a (2*segs) ++ #[loads, loads+1, 0, 0, words, endTies, 0, 0,
    loads+1, gates, gates, words, endTies, data/2, 0, 0, data, data]
  let mut k := data+5
  for l in seg.loads do
    let at_ ← match l with
      | .const _ => pure k
      | .word 0 i => do guard (len+i+5 ≤ drawn); pure (len+i)
      | .word 1 i => do guard (drawn+i+5 ≤ exports); pure (drawn+i)
      | .word 2 i => do guard (exports+i+5 ≤ trees); pure (exports+i)
      | .word 3 i => do guard (trees+i+5 ≤ columns); pure (trees+i)
      | .word 4 i => do guard (i%5 == 0 && i/5 < 320); pure (2^62 + columns + i/5)
      | .word 5 i => do guard (i+5 ≤ aliases.size); pure (packs+i)
      | _ => none
    if let .const _ := l then k := k+5
    a := a.push at_
  a := a ++ (seg.gates.map Gate.word).toArray
  guard (a.size == 2*words)
  for t in aliases, i in [0:aliases.size] do
    a := a ++ match t with
      | some j => #[2^62 + packs + i, trees + j]
      | none => #[packs+i, 0]
  for (i,j) in wiring do a := a ++ #[2^62 + len+i, len+j]
  for t in c.stated, j in [0:c.stated.length] do a := a ++ #[2^62 + 2*out+6+j, len+t]
  for (s,i,w) in seg.words do
    guard (s == 0 && len+i < drawn)
    a := a ++ #[len+i, w.toNat]
  guard (a.size == data)
  a := pad a (data+5)
  for x in consts do a := a ++ (x.val.map (·.val)).toArray
  guard (a.size == k && k ≤ len && h.stop < 2^47 && h.blocks < 2^32)
  return pad a len

def emit (dir : String) : IO Unit := do
  let some c := circuit (TransparentEmit.rows (← IO.FS.readFile s!"{dir}/shape.txt"))
    | throw (IO.userError "malformed Standard128 Pool5Spend registration")
  let ((lanes, wiring, nw, validSlots), st) := TransparentVm.build {} (program c)
  unless validSlots && nw == c.bank.size do throw (IO.userError s!"unexpected mask bank: {c.bank.size} words for {nw}")
  let some seg := lower 2 st.prog | throw (IO.userError "cannot lower Standard128 program")
  IO.println s!"{seg.loads.length} loads, {seg.gates.length} gates, {seg.registers} registers, {st.calls.length} duplex calls"
  let some d := descriptor320 c st.calls lanes wiring seg | throw (IO.userError "SVD5 shape out of bounds")
  let regs := book.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError "inconsistent verifier320 ports")
  let bytes := d.foldl (init := ByteArray.empty) fun b w =>
    (List.range 8).foldl (init := b) fun b i => b.push (w >>> (8*i)).toUInt8
  IO.FS.writeBinFile s!"{dir}/verifier.desc" bytes
  IO.FS.writeBinFile s!"{dir}/verifier.sembook" (encodeSemBookWith book regs)
  IO.println s!"{d.size} descriptor words, {(sponges bin320 c.sh).length} sponges"

end PanZk.Zkvm.Transparent320
