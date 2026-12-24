-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Mxfp4Dot

/-! `mxfp4-dot-vectors FILE`: rows of blocks and what `Dreggference.Moe.Mxfp4Dot.rounded` makes of them, a line each: the two rows in hex,
17 bytes a block, and the BF16 in hex, or `nan`. -/

open Dreggference.Moe.Mxfp4 Dreggference.Moe.Mxfp4Dot

def hex (l : List UInt8) : String :=
  String.ofList (l.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def row (bs : List Block) : String := hex (bs.flatMap fun b => b.payload.toList ++ [b.scale])

def line (xs ws : List Block) : String :=
  let bits := match rounded xs ws with
    | some v => hex [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)]
    | none => "nan"
  s!"{row xs} {row ws} {bits}\n"

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A block with a scale byte in `least .. least + spread - 1`. -/
def block (least spread : Nat) (s : UInt64) : Block × UInt64 := Id.run do
  let mut s := s
  let mut bytes : Array UInt8 := #[]
  for _ in [0:16] do
    s := next s
    bytes := bytes.push (s >>> 33).toUInt8
  s := next s
  let all := bytes
  (⟨Vector.ofFn fun i => all.getD i.val 0, UInt8.ofNat (least + (s >>> 33).toNat % spread)⟩, s)

def blocks (n least spread : Nat) (s : UInt64) : List Block × UInt64 := Id.run do
  let mut s := s
  let mut out := []
  for _ in [0:n] do
    let (b, t) := block least spread s
    out := b :: out
    s := t
  (out, s)

def main : List String → IO Unit
  | [file] => do
    let big := uniform 0x77 254
    let half := unit
    let mut out := ""
    -- One product at every shift: subnormals, the first normal numbers, the largest, infinity; and both signs.
    for a in [0:255] do
      out := out ++ line [half (UInt8.ofNat a)] [half 103] ++ line [uniform 0xff (UInt8.ofNat a)] [uniform 0x77 131]
    out := out ++ line [big, big, half 0] [big, uniform 0xff 254, half 0]
    out := out ++ line [uniform 0 254] [big] ++ line [uniform 0x88 9] [uniform 0xff 103]
    out := out ++ line [uniform 0 255] [big] ++ line [half 9, half 9] [half 9, uniform 0 255]
    -- Ties and near ties: 257 halves of a unit are eight bits and a half, and a far smaller block breaks the tie either way.
    for (tail, far) in [(0x00, 60), (0x01, 60), (0x09, 60)] do
      for k in [0:8] do
        let part : Block := ⟨Vector.ofFn fun i => if i.val < k then 0x77 else if i.val = k then 0x01 else 0, 120⟩
        out := out ++ line [part, half 112, uniform (UInt8.ofNat tail) (UInt8.ofNat far)] [uniform 0x77 120, half 120, half 103]
    let mut s : UInt64 := 1
    for (n, least, spread) in [(1, 103, 28), (2, 110, 8), (4, 100, 20), (8, 90, 60), (4, 0, 255), (65, 103, 29)] do
      for _ in [0:20] do
        let (x, t) := blocks n least spread s
        let (w, u) := blocks n 103 29 t
        out := out ++ line x w
        s := u
    -- Both rows with any scale.
    for _ in [0:40] do
      let (x, t) := blocks 5 0 255 s
      let (w, u) := blocks 5 0 255 t
      out := out ++ line x w
      s := u
    IO.FS.writeFile file out
  | _ => throw (IO.userError "mxfp4-dot-vectors FILE")
