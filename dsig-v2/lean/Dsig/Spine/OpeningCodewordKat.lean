import Dsig.Spine.OpeningExtract
import Dsig.Spine.OpeningCodewordKatData

/-!
# `Dsig.Spine.OpeningCodewordKat` — `codeword0` on the codewords `pcs::commit` writes

`OpeningExtract.codeword0` is the Lean statement of the stage-`0` codeword. The cases of
`OpeningCodewordKatData` are parameter descriptors, packed word tables and the stage-`0` codewords
the Rust commitment computed for them (`pcs_verify_kat.rs`, `codeword0_kat_file_is_current`).
`agrees` recomputes each codeword with `codeword0` at the plan row the descriptor names and
compares every symbol.
-/

namespace Dsig.Spine.OpeningCodewordKat

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtract (codeword0)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhexGo : List Char → List UInt8 → List UInt8
  | a :: b :: rest, acc => unhexGo rest ((16 * hexVal a + hexVal b).toUInt8 :: acc)
  | _, acc => acc.reverse

def unhex (s : String) : Bytes := unhexGo s.toList []

/-- The little-endian 64-bit words of a byte string. -/
def words (bs : Bytes) : Array GF2_64 := ((chunks 8 bs).map fun c => GF2_64.ofNat (leNat c)).toArray

/-- One case: `codeword0` at the descriptor's row, on the case's words, is the case's codeword,
symbol by symbol (each a `GF2_64` word in the extension's first limb). -/
def agrees (line : String) : Bool :=
  match line.splitOn " " with
  | ["codeword", desc, ws, cw] =>
    match rowOf (unhex desc), suiteOf (unhex desc) with
    | some r, some ms =>
      let w := words (unhex ws)
      let want := words (unhex cw)
      let got := codeword0 r fun y => w.getD y zero
      descriptor ms r == unhex desc && w.size == 2 ^ wordVars r && want.size == 2 ^ d0 r
        && got.size == want.size
        && (List.range want.size).all fun i => got.getD i zero == ofLimb0 (want.getD i zero)
    | _, _ => false
  | _ => false

#guard codewordLines.length == 2 && codewordLines.all agrees

/-- `line` with its last hexadecimal digit changed. -/
def changed (line : String) : String :=
  match line.toList.reverse with
  | c :: rest => String.ofList ((if c == '0' then '1' else '0') :: rest).reverse
  | [] => line

-- A case whose last codeword digit is changed does not agree.
#guard codewordLines.all fun l => !agrees (changed l)

end Dsig.Spine.OpeningCodewordKat
