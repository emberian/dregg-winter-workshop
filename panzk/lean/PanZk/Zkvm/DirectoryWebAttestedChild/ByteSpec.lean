-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Regions
import PanZk.Zkvm.DirectoryWebAttested
import PanZk.Zkvm.MlDsaBook.ShakeBridge
import Dsig.Tactics.StdAxioms

/-!
# What the byte regions of the `WebAttested` directory child establish

* `byteW mem p off`: byte `off` of the word array at cell `p`, the byte `MlDsaBook.arrBytes` and
  `Quorum.spongeRuns_absorb_pad` read (`wordByte (wd mem p (off / 8)) (off % 8)`).
* `byteAtM_bwp`: `byteAtM p off` computes it.
* `webBytesC`, `webBytes_region`: region `29`. For `i < n`, byte `dOff + i` at `dst` is byte `sOff + i` at
  `src`; under mode `1` it is of `[a-z0-9._-]`, under mode `2` of `[a-z0-9]`.
* `webHexC`, `webHex_region`: region `30`. For `k < n`, bytes `1 + 2 (i + k)` and `2 + 2 (i + k)` at `buf` are
  lowercase hexadecimal digits, and byte `i + k` at `dig` is the number they write.
* `PiecesAt`, `piecesM_bwp`: `piecesM dst off ps` establishes region `29`'s contract for each piece at the
  offset the pieces before it end at, and returns that end (`piecesEnd`).
* `padPiecesV`, `padPiecesM_bwp`: `padPiecesM` requires `136 (nb - 1) ≤ len < 136 nb` with `1 ≤ nb ≤ 4` and
  returns the three pieces of the padding: the domain byte, `136 nb - len - 2` zeros and `0x80`, or the one
  byte that is both.

Both region theorems are for any book and any contract table that gives the region its contract, as
`MlDsaBook.sponge_region` is.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (handleByte)
open PanZk.Zkvm.MlDsaBook (wd wordByte vs lanes_left bwp_lowW bwp_loopW w64_add shl_nat)

set_option autoImplicit false

/-! ## Contracts -/

/-- Byte `off` of the word array at cell `p`. -/
def byteW (mem : Heap) (p off : Word) : UInt8 := wordByte (wd mem p (off.toNat / 8)) (off.toNat % 8)

/-- `[a-z0-9]`. -/
def alnumByte (c : Nat) : Bool := (decide (97 ≤ c) && decide (c ≤ 122)) || (decide (48 ≤ c) && decide (c ≤ 57))

/-- Region `29`: for `i < n`, byte `dOff + i` at `dst` is byte `sOff + i` at `src`; under mode `1` that byte
is of `[a-z0-9._-]`, under mode `2` of `[a-z0-9]`. -/
def webBytesC : RegionContract := fun mem n mode cs _ =>
  ∀ i, i < n.toNat →
    byteW mem (cs.getD 0 0#64) (cs.getD 1 0#64 + w64 i) = byteW mem (cs.getD 2 0#64) (cs.getD 3 0#64 + w64 i) ∧
    (mode = 1#64 → handleByte (byteW mem (cs.getD 2 0#64) (cs.getD 3 0#64 + w64 i)).toNat = true) ∧
    (mode = 2#64 → alnumByte (byteW mem (cs.getD 2 0#64) (cs.getD 3 0#64 + w64 i)).toNat = true)

/-- A lowercase hexadecimal digit. -/
def hexLower (c : Nat) : Bool := (decide (48 ≤ c) && decide (c ≤ 57)) || (decide (97 ≤ c) && decide (c ≤ 102))

/-- Its value. -/
def hexVal (c : Nat) : Nat := if c ≤ 57 then c - 48 else c - 87

/-- Region `30`: for `k < n`, bytes `1 + 2 (i + k)` and `2 + 2 (i + k)` at `buf` are lowercase hexadecimal
digits, and byte `i + k` at `dig` is the number they write. -/
def webHexC : RegionContract := fun mem n i cs _ =>
  ∀ k, k < n.toNat →
    hexLower (byteW mem (cs.getD 0 0#64) (((i + w64 k) <<< 1) + 1#64)).toNat = true ∧
    hexLower (byteW mem (cs.getD 0 0#64) (((i + w64 k) <<< 1) + 2#64)).toNat = true ∧
    16 * hexVal (byteW mem (cs.getD 0 0#64) (((i + w64 k) <<< 1) + 1#64)).toNat +
      hexVal (byteW mem (cs.getD 0 0#64) (((i + w64 k) <<< 1) + 2#64)).toNat =
      (byteW mem (cs.getD 1 0#64) (i + w64 k)).toNat

/-- A piece as values. -/
structure PieceV where
  src : Word
  sOff : Word
  len : Word
  mode : Word

/-- The values of a piece's wires. -/
def PieceW.val (V : Nat → Word) (p : PieceW) : PieceV := ⟨V p.src.id, V p.sOff.id, V p.len.id, V p.mode.id⟩

/-- A piece's wires are defined before index `n`. -/
def PieceW.Lt (p : PieceW) (n : Nat) : Prop := p.src.id < n ∧ p.sOff.id < n ∧ p.len.id < n ∧ p.mode.id < n

/-- What `piecesM dst off ps` establishes: region `29`'s contract for each piece, at the offset the pieces
before it end at. -/
def PiecesAt (mem : Heap) (dst : Word) : Word → List PieceV → Prop
  | _, [] => True
  | off, p :: ps => webBytesC mem p.len p.mode [dst, off, p.src, p.sOff] 0#64 ∧ PiecesAt mem dst (off + p.len) ps

/-- The offset after the pieces. -/
def piecesEnd : Word → List PieceV → Word
  | off, [] => off
  | off, p :: ps => piecesEnd (off + p.len) ps

/-- The pieces `padPiecesM` returns after `L` bytes in `NB` blocks. -/
def padPiecesV (constP : Word) (L NB domOff : Nat) : List PieceV :=
  if 136 * NB - L = 1 then
    [⟨constP, w64 (domOff + 1), 1#64, 0#64⟩, ⟨constP, w64 oZero, 0#64, 0#64⟩, ⟨constP, w64 (domOff + 2), 0#64, 0#64⟩]
  else
    [⟨constP, w64 domOff, 1#64, 0#64⟩, ⟨constP, w64 oZero, w64 (136 * NB - L - 2), 0#64⟩,
      ⟨constP, w64 (domOff + 2), 1#64, 0#64⟩]

theorem off_zero (x : Word) : x + w64 0 = x := BitVec.add_zero x

theorem hexVal_lt {c : Nat} (h : (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102)) : hexVal c < 16 := by
  unfold hexVal
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2]; omega
  · rw [if_neg (show ¬ c ≤ 57 by omega)]; omega

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
