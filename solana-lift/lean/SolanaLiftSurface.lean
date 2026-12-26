-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Artifact
import SolanaLift.Surface.Examples.Finance14
import SolanaLift.Surface.Examples.Kernels
import SolanaLift.Surface.Examples.SerializedPay
import SolanaLift.Surface.SkewTick
import Dsig.Verifier.SlbcCheckC
import Dsig.Compiler.MosaicVk

/-!
# Programs of `SolanaLift.Surface` as files

`solana-lift-surface emit OUT_DIR [NAME...]` compiles the example programs. `solana-lift-surface check NAME CASES EVERY`
evaluates the meaning of a program, and of its term after each pass, on every `EVERY`-th line of a file of recorded
calls, one of `name|instruction data|owner:signer:writable:lamports:account data|account data after, or !`, and counts
the lines on which each is wrong.

`solana-lift-surface emit-slab OUT_DIR [NAME...]` writes the same programs as circuits (`SolanaLift.Surface.Circuits.examples`):
`NAME.slbc`, and `NAME.slrn`, the order in which a prover computes the words from the first public ones. Before it
writes, it runs each circuit's calls: the words of the order (`runWords`, which
are those of `slabRun`: `runWords_eq_slabRun`) have to pass the compiled check on the circuit's bytes
(`SlbcCheckC`), with the state after the call that the meaning gives, and the check has to refuse them with any bit of that
state changed. It also writes `NAME.calls`, the public words of each call, for the Rust tests.
`tick.skw` contains one three-region key and the runs for 3, 250 and 0 ticks, plus the 250 ticks in three segments.
-/

open SolanaLift.Surface Trjitt Trjitt.Sbpf

def programs : List (String × Program) := [("finance14", Finance14.finance14), ("finance14-short", Finance14.finance14Short), ("round61", Kernels.round61), ("mul6", Kernels.mul6), ("books", Kernels.books), ("pay-all", Kernels.payAll), ("tick", SkewTick.walk)]

def hex (s : String) : ByteArray := Id.run do
  let d (c : Char) : UInt8 := if c.isDigit then (c.toNat - 48).toUInt8 else (c.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut b := ByteArray.empty
  for i in [0:cs.size / 2] do b := b.push (d cs[2 * i]! * 16 + d cs[2 * i + 1]!)
  return b

/-- The input of a call with one writable account. -/
def inputOf (data ix : ByteArray) : GuestMem := Id.run do
  let zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
  let id : ByteArray := ⟨Array.replicate 32 42⟩
  let w (n : Nat) : ByteArray := ⟨(List.range 8).toArray.map fun i => (n >>> (8 * i)).toUInt8⟩
  let b := w 1 ++ ⟨#[0xff, 0, 1, 0, 0, 0, 0, 0]⟩ ++ zeros 32 ++ id ++ w 10000000 ++ w data.size ++ data ++ zeros 10240 ++ w 0 ++ w ix.size ++ ix ++ id
  return { rodata := ⟨0, .empty, false⟩, stack := ⟨0x200000000, zeros 4096, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, b, true⟩ }

/-- The meaning of every stage on recorded cases. -/
def check (p : Program) (h : Hints) (file : String) (every : Nat) : IO Unit := do
  let (t1, n) := p.body.lower (.fail 1) p.vars
  let t2 := (t1.opt (fun _ => true) atStart).1.trees none
  let (t3, n, _) := t2.expand h.plan n 0
  let t4 := (t3.again [] n).1
  let t5 := ((t4.opt h.keep atStart).1.opt h.keep atStart).1
  let ts := [t1, t2, t3, t4, t5] ++ (p.body.term h p.vars).toList
  let mut bad := Array.replicate (ts.length + 1) 0
  let mut n := 0
  for (l, i) in (← IO.FS.lines file).toList.zipIdx do
    if i % every != 0 then continue
    n := n + 1
    let f := (l.splitOn "|").toArray
    let data := hex ((f[2]!.splitOn ":").getLast!)
    let m := inputOf data (hex f[1]!)
    let e : Env := fun x => if x = 0 then 0x400000000 else if x = 2 then 0x200001000 else 0
    let out (r : Res) : String := match r with
      | .ok m => toString (m.input.data.extract 96 (96 + data.size))
      | .fail => "!"
      | .more => "more" | .stuck => "stuck"
    let want := if f[3]! == "!" then "!" else toString (hex f[3]!)
    let r0 := match p.body.eval (fun _ _ _ => none) 100 e m with | .done r => out r | .next .. => "next"
    if r0 != want then bad := bad.modify 0 (· + 1)
    for (t, k) in ts.zipIdx do
      if out (t.run (fun _ _ _ => none) 100 [] e m) != want then
        if bad[k + 1]! == 0 then IO.println s!"stage {k + 1} first wrong: {l.take 200}"
        bad := bad.modify (k + 1) (· + 1)
  IO.println s!"  {n} cases of {file}; wrong in the statement and after each pass: {bad}"

/-- The compiled check on a circuit's bytes, a witness and public words. -/
def slbcCheck (bytes : ByteArray) (w pub : Array UInt64) : Bool :=
  let _ : Dsig.Verifier.SlbcCheckC.Src Unit :=
    ⟨fun p => if h : p.toNat < bytes.size then bytes[p.toNat].toUInt64 else 0, fun i => w.getD i.toNat 0, fun k => pub.getD k.toNat 0⟩
  Dsig.Verifier.SlbcCheckC.check Unit (.ofNat bytes.size) (.ofNat pub.size)

/-- A program as a circuit, or what is wrong with it. -/
def emitSlab (out : String) (e : Circuits.Example) : IO Bool := do
  match e.program.compileSlab e.rounds e.layout with
  | .error m => IO.eprintln s!"{e.name}: {m}"; return false
  | .ok (c, ds) =>
    let bytes := Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c.base
    let ins := (List.range (e.layout.args + e.layout.states)).map fun i => (i, i)
    let mut lines := #[]
    let mut refused := 0
    for (as, pre) in e.calls do
      -- the state after the call, by the program's meaning
      let some after := e.program.evalWords e.rounds (e.layout.words as pre) | IO.eprintln s!"{e.name}: a call is refused"; return false
      let post := ((e.layout.zip after).filter fun (c, _) => c == .state).map (·.2)
      let w := (runWords c ds (as ++ pre)).map UInt64.ofBitVec
      let words (post : List (BitVec 64)) : Array UInt64 := ((as ++ pre ++ post).map UInt64.ofBitVec).toArray
      unless e.layout.words as post == after && slbcCheck bytes w (words post) do IO.eprintln s!"{e.name}: the check refuses a call"; return false
      if e.name == "surface_pay3" then
        let ports := c.base.pubIoWords
        unless ports.length = (words post).size ∧ ports.Nodup ∧ (ports.all fun i => i < w.size) do
          IO.eprintln "surface_pay3: incomplete, repeated or out-of-bounds public words"
          return false
        unless Circuits.Pay.replay as pre post do
          IO.eprintln "surface_pay3: loaded ELF and checked slab disagree on serialized accounts"
          return false
        let changed := as.set 5 13
        let changedPost := [57,35,13]
        let wAlt := (runWords c ds (changed ++ pre)).map UInt64.ofBitVec
        let pubAlt := ((changed ++ pre ++ changedPost).map UInt64.ofBitVec).toArray
        unless slbcCheck bytes wAlt pubAlt && Circuits.Pay.replay changed pre changedPost do
          IO.eprintln "surface_pay3: second instruction did not pay 30 and 13"
          return false
        IO.println "surface_pay3: ELF agrees with checked witnesses on all serialized bytes for both instructions"
      for i in [0:post.length] do
        for bit in [0, 17, 63] do
          let bad := words (post.modify i (· ^^^ 1#64 <<< bit))
          -- with the honest words, and with the public ones moved into them
          let w' := (c.base.pubIoWords.toArray.zip bad).foldl (fun w (k, x) => w.setIfInBounds k x) w
          if slbcCheck bytes w bad || slbcCheck bytes w' bad then IO.eprintln s!"{e.name}: the check admits another state"; return false
          refused := refused + 2
      lines := lines.push (" ".intercalate ((words post).toList.map toString))
    let mosArt := Dsig.Compiler.MosaicVk.MosaicVkArtifact.ofCircuit c
    unless Dsig.Compiler.MosaicVk.admitsMosaicRegistration c (fun _ => none)
        (List.range (e.layout.args + e.layout.states)) ds mosArt.desc mosArt.gbfStructureRoot do
      IO.eprintln s!"{e.name}: Mosaic VK registration check failed"; return false
    let mosBytes := ByteArray.mk (Dsig.Compiler.MosaicVk.encodeMosVkArtifact mosArt).toArray
    IO.FS.writeBinFile s!"{out}/{e.name}.slbc" bytes
    IO.FS.writeBinFile s!"{out}/{e.name}.slrn" (Dsig.Compiler.SlabCall.encodeRun c ins ds)
    IO.FS.writeBinFile s!"{out}/{e.name}.mosvk" mosBytes
    IO.FS.writeFile s!"{out}/{e.name}.calls" ("\n".intercalate lines.toList ++ "\n")
    IO.println s!"{e.name}: {c.base.numWords} words, {c.base.andRows.length} AND rows, {c.base.mulRows.length} products, {bytes.size} bytes, mosvk {mosBytes.size} bytes; {e.calls.length} calls pass, {refused} changed ones are refused"
    return true

def main (args : List String) : IO UInt32 := do
  match args with
  | "emit" :: out :: names =>
    for (n, p) in programs do
      if !names.isEmpty && !names.contains n then continue
      match p.compile with
      | .error e => IO.eprintln s!"{n}: {e}"; return 1
      | .ok c =>
        IO.FS.writeBinFile s!"{out}/{n}.so" c.elf
        IO.println s!"{n}: {c.elf.size} bytes, {c.slots.length} slots; {c.note}"
    return 0
  | "emit-slab" :: out :: names =>
    for e in Circuits.examples do
      if !names.isEmpty && !names.contains e.name then continue
      unless ← emitSlab out e do return 1
    if names.isEmpty || names.contains "tick" then
      match SkewTick.fixture with
      | .error e => IO.eprintln s!"tick: {e}"; return 1
      | .ok bytes =>
        IO.FS.writeBinFile s!"{out}/tick.skw" bytes
        IO.println s!"tick: one key, three whole runs, three segments, {bytes.size} bytes"
    return 0
  | ["check", name, file, every] =>
    let some (_, p) := programs.find? (·.1 == name) | IO.eprintln s!"no program {name}"; return 1
    match p.compile with
    | .error e => IO.eprintln s!"{name}: {e}"; return 1
    | .ok c => check p c.hints file (every.toNat?.getD 1); return 0
  | _ => IO.eprintln "solana-lift-surface emit OUT_DIR [NAME...] | emit-slab OUT_DIR [NAME...] | check NAME CASES EVERY"; return 1
