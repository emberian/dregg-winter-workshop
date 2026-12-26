-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Elf
import Dsig.Compiler.MosaicVk

/-! The static Mosaic descriptor of a registered RVCFGK01 book. One lane of
each region, then the public instruction and ROM tables (eight and four
words per entry, each with at least two entries). Run capacities and the
execution layout belong to the proof statement, never to registration.
The structure digest covers *all* key bytes, including the memory image,
SLBC constraints and port indices. -/

namespace RvLift.Cfg

open Dsig.Compiler.MosaicVk Dsig.Piop.MosaicGbf2Acc

private def countAt (b : ByteArray) (pos : Nat) : Option Nat := do
  guard (pos + 4 ≤ b.size)
  return (Elf.le b pos 4).toNat

/-- Read just the dimensions, skipping each length-delimited body in place.
This is not an SLBC validator. The Rust receiver loads each region separately. -/
def staticLayout? (key : ByteArray) : Option MosaicSubcubeDesc := do
  guard (key.extract 0 8 == "RVCFGK01".toUTF8)
  let n ← countAt key 56
  guard (n > 0)
  let text ← countAt key 64
  let p := 68 + 56 * text
  let rom ← countAt key p
  let q := p + 4 + 16 * rom
  let image ← countAt key q
  let mut pos := q + 4 + image
  let mut specs := #[]
  for i in [0:n] do
    guard ((← countAt key pos) == i)
    -- id, kind, leader pc, instruction count, SLBC size
    let size ← countAt key (pos + 17)
    guard (size ≥ 32)
    let words ← countAt key (pos + 21 + 8)
    specs := specs.push (i, subcubeLogBits words)
    pos := pos + 21 + size
    -- Number of u32 words per port, including the enable and any address.
    for width in [9, 4, 5, 3, 3] do
      let count ← countAt key pos
      pos := pos + 4 + 4 * width * count
  guard (pos == key.size)
  return packMosaicLayout (specs.toList ++
    [(n, subcubeLogBits (8 * max 2 text)), (n+1, subcubeLogBits (4 * max 2 rom))])

def bookRoot (key : ByteArray) : List UInt8 :=
  Dsig.Emit.turboShake256List (ssqGbfStructTag ++ key.data.toList) 0x1F 32

/-- The contents of cfg.mosvk and the 32 bytes following RVCFGW01.
An ill-framed book yields two empty arrays, never a registration. -/
def mosaic (key : ByteArray) : ByteArray × ByteArray := Id.run do
  let some d := staticLayout? key | return (.empty, .empty)
  unless d.valid && d.fitsWire do return (.empty, .empty)
  let root := bookRoot key
  let vk := deriveMosaicVk d root
  return (ByteArray.mk (encodeMosVkArtifact ⟨d, root, vk⟩).toArray, ByteArray.mk vk.toArray)

theorem mosaic_roundtrip {key : ByteArray} {d : MosaicSubcubeDesc}
    (h : staticLayout? key = some d) (hv : d.valid = true) (hf : d.fitsWire = true) :
    decodeMosVkArtifact (mosaic key).1.data.toList =
      some ⟨d, bookRoot key, (mosaic key).2.data.toList⟩ := by
  simp [mosaic, h, hv, hf]
  exact decodeMosVkArtifact_encode d (bookRoot key) hf (turboShake256List_length _ _ _)

end RvLift.Cfg
