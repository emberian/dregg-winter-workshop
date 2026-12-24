-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Artifact
import SolanaLift.Surface.Examples.Finance14
import SolanaLift.Surface.Examples.Kernels

/-!
# Programs of `SolanaLift.Surface` as files

`solana-lift-surface emit OUT_DIR [NAME...]` compiles the example programs. `solana-lift-surface check NAME CASES EVERY`
evaluates the meaning of a program, and of its term after each pass, on every `EVERY`-th line of a file of recorded
calls, one of `name|instruction data|owner:signer:writable:lamports:account data|account data after, or !`, and counts
the lines on which each is wrong.
-/

open SolanaLift.Surface Trjitt Trjitt.Sbpf

def programs : List (String × Program) := [("finance14", Finance14.finance14), ("finance14-short", Finance14.finance14Short), ("round61", Kernels.round61), ("mul6", Kernels.mul6), ("books", Kernels.books), ("pay-all", Kernels.payAll)]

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
  | ["check", name, file, every] =>
    let some (_, p) := programs.find? (·.1 == name) | IO.eprintln s!"no program {name}"; return 1
    match p.compile with
    | .error e => IO.eprintln s!"{name}: {e}"; return 1
    | .ok c => check p c.hints file (every.toNat?.getD 1); return 0
  | _ => IO.eprintln "solana-lift-surface emit OUT_DIR [NAME...] | check NAME CASES EVERY"; return 1
