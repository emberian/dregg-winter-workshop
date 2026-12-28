-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program

/-!
# The byte regions of the `WebAttested` directory child

The child's entry holds every byte string it hashes as a word array in the arena, and checks each one
piece by piece against bytes it already knows. This file is the programs for that, with the constant bytes:

* `byteAtM p off`: byte `off` of the word array at cell `p` (eight bytes a word, two words a cell);
* `webBytesProg`, region `29` (`directory_web_bytes`): `n` bytes of one word array equal `n` bytes of
  another, each from its own byte offset; under mode `1` the bytes are of `[a-z0-9._-]`, under mode `2`
  of `[a-z0-9]`;
* `webHexProg`, region `30` (`directory_web_hex`): `n` bytes are written as `2 n` lowercase hexadecimal
  digits;
* `piecesM dst off ps`: one call of region `29` for each piece, at running offsets;
* `padPiecesM`: the three pieces of a sponge padding;
* `constBlob`: the constant bytes the entry lays from cell `cConst` and compares its buffers with.

The request the child fixes is
`GET path HTTP/1.1\r\nHost: host\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n`:
pqtlsn's seats accept the last request of a session only with exactly one `Connection: close`
(`pqtlsn-tls/src/request.rs`, `check_request`).

What the regions establish is in `Bytes.lean`.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.MlDsaBook (lowW loopW)

set_option autoImplicit false

/-! ## Region numbers and fixed cells -/

/-- The entry. -/
def ridEntry : Nat := 0
/-- `directory_web_bytes`. -/
def ridBytes : Nat := 29
/-- `directory_web_hex`. -/
def ridHex : Nat := 30

/-- Cells `38, 39` (header block `19`): the digest region `28` compares the value's words with. -/
def cWebWords : Nat := 38
/-- The registration statement and the lookup tag: cells `56 .. 63`. -/
def cStmt : Nat := 56
/-- `origin`: cells `64 .. 79`, 256 bytes. -/
def cOrigin : Nat := 64
/-- `handle`: cells `80 .. 87`, 128 bytes. -/
def cHandle : Nat := 80
/-- The constant bytes: cells `88 .. 115`. -/
def cConst : Nat := 88
/-- The number of constant cells. -/
def nConstCells : Nat := 28

/-! ## Constant bytes -/

/-- The bytes of an ASCII literal. -/
def strU8 (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/-- Eight bytes as one little-endian word. -/
def word8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Word :=
  BitVec.ofNat 64 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat +
    256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))))

/-- Bytes as little-endian words, eight at a time; a tail of fewer than eight is dropped. -/
def packWords : List UInt8 → List Word
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => word8 b0 b1 b2 b3 b4 b5 b6 b7 :: packWords rest
  | _ => []

/-- The first word of a literal of at most eight bytes, zero above it. -/
def strWord (s : String) : Word := (packWords (strU8 s ++ List.replicate 8 0)).getD 0 0#64

def kTpl : List UInt8 := strU8 "pqtlsn/request-template"
def kSrv : List UInt8 := strU8 "pqtlsn/server"
def kSats : List UInt8 := strU8 "pqtlsn/sats"
def kResp : List UInt8 := strU8 "pqtlsn/resp/v1"
def kIdn : List UInt8 := strU8 "DRGNAME/WEB/IDENTITY/v1"
def kWeb : List UInt8 := strU8 "WEB:"
def kGet : List UInt8 := strU8 "GET "
def kUsers : List UInt8 := strU8 "/users/"
def kBsky : List UInt8 := strU8 "/xrpc/app.bsky.actor.getProfile?actor="
def kWell : List UInt8 := strU8 "/.well-known/dregg/"
def kJson : List UInt8 := strU8 ".json"
def kHttp : List UInt8 := strU8 " HTTP/1.1\r\nHost: "
def kTail : List UInt8 :=
  strU8 "\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"
def kGhHost : List UInt8 := strU8 "api.github.com"
def kBsHost : List UInt8 := strU8 "public.api.bsky.app"
/-- Keccak-256's padding bytes: the first of several, the only one, the last of several. -/
def kPadK : List UInt8 := [0x01, 0x81, 0x80]
/-- TurboSHAKE's, under the domain byte `0x1F`. -/
def kPadT : List UInt8 := [0x1F, 0x9F, 0x80]
/-- `X25519MLKEM768`, little-endian. -/
def kGroup : List UInt8 := [0xEC, 0x11]
/-- `TLS_CHACHA20_POLY1305_SHA256`, little-endian. -/
def kSuite : List UInt8 := [0x03, 0x13]
def kQuote : List UInt8 := [0x22]

/-- Zero bytes after the constants: a padding has at most 134. -/
def nZero : Nat := 157

/-- The constant bytes, as the prover lays them from cell `cConst` and the entry checks them. -/
def constBlob : List UInt8 :=
  kTpl ++ kSrv ++ kSats ++ kResp ++ kIdn ++ kWeb ++ kGet ++ kUsers ++ kBsky ++ kWell ++ kJson ++ kHttp ++
    kTail ++ kGhHost ++ kBsHost ++ kPadK ++ kPadT ++ kGroup ++ kSuite ++ kQuote ++ List.replicate nZero 0

def oTpl : Nat := 0
def oSrv : Nat := oTpl + kTpl.length
def oSats : Nat := oSrv + kSrv.length
def oResp : Nat := oSats + kSats.length
def oIdn : Nat := oResp + kResp.length
def oWeb : Nat := oIdn + kIdn.length
def oGet : Nat := oWeb + kWeb.length
def oUsers : Nat := oGet + kGet.length
def oBsky : Nat := oUsers + kUsers.length
def oWell : Nat := oBsky + kBsky.length
def oJson : Nat := oWell + kWell.length
def oHttp : Nat := oJson + kJson.length
def oTail : Nat := oHttp + kHttp.length
def oGhHost : Nat := oTail + kTail.length
def oBsHost : Nat := oGhHost + kGhHost.length
def oPadK : Nat := oBsHost + kBsHost.length
def oPadT : Nat := oPadK + kPadK.length
def oGroup : Nat := oPadT + kPadT.length
def oSuite : Nat := oGroup + kGroup.length
def oQuote : Nat := oSuite + kSuite.length
def oZero : Nat := oQuote + kQuote.length

/-- The 56 words of the 28 constant cells. -/
def constWords : List Word := packWords constBlob

#guard constBlob.length == 448
#guard constWords.length == 2 * nConstCells
#guard oZero + nZero == 448
#guard kTail.length == 69 && kHttp.length == 17 && kBsky.length == 38 && kWell.length == 19
#guard oZero == 291 && oPadK == 280 && oPadT == 283

/-! ## Bytes of a word array -/

/-- A constant. -/
def litW (k : Nat) : SemM (W .u64) := constW (BitVec.ofNat 64 k)

/-- Byte `off` of the word array at cell `p`: eight bytes a word, two words a cell, little-endian. -/
def byteAtM (p off : W .u64) : SemM (W .u64) := do
  let ci ← shrW off 4
  let a ← p +w ci
  let c ← consReadW a.toConsPtr
  let s3 ← shrW off 3
  let hi ← bit0W s3
  let w ← muxW hi c.2 c.1
  let s2 ← shrW off 2
  let b2 ← bit0W s2
  let w32 ← shrW w 32
  let w1 ← muxW b2 w32 w
  let s1 ← shrW off 1
  let b1 ← bit0W s1
  let w16 ← shrW w1 16
  let w2 ← muxW b1 w16 w1
  let b0 ← bit0W off
  let w8 ← shrW w2 8
  let w3 ← muxW b0 w8 w2
  lowW 8 w3

/-- Region `29` (`directory_web_bytes`): `arg0 = n`, `arg1 = mode`, carried `[dst, dOff, src, sOff]`. Byte
`dOff + i` of the array at `dst` is byte `sOff + i` of the array at `src`, for `i < n`. Mode `1`: those bytes
are of `[a-z0-9._-]`; mode `2`: of `[a-z0-9]`. -/
def webBytesProg : SemM (W .u64) := do
  let n ← arg0W
  let mode ← arg1W
  let dst ← carryInW 0
  let dOff ← carryInW 1
  let src ← carryInW 2
  let sOff ← carryInW 3
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let x ← byteAtM dst dOff
    let y ← byteAtM src sOff
    requireEqW x y
    let ca ← constW 97#64
    let cz ← constW 122#64
    let c0 ← constW 48#64
    let c9 ← constW 57#64
    let geA ← ca <=w y
    let leZ ← y <=w cz
    let lower ← geA &&w leZ
    let ge0 ← c0 <=w y
    let le9 ← y <=w c9
    let digit ← ge0 &&w le9
    let alnum ← lower ||w digit
    let cDash ← constW 45#64
    let cDot ← constW 46#64
    let cUnder ← constW 95#64
    let isDash ← y === cDash
    let isDot ← y === cDot
    let isUnder ← y === cUnder
    let p0 ← isDash ||w isDot
    let punct ← p0 ||w isUnder
    let handleOk ← alnum ||w punct
    let m1 ← mode === one
    let m2 ← mode === two
    let notM1 ← ~w m1
    let notM2 ← ~w m2
    let ok1 ← notM1 ||w handleOk
    let ok2 ← notM2 ||w alnum
    requireW ok1
    requireW ok2
    pure zero)
  let n' ← n -w one
  let d' ← addKW dOff 1#64
  let s' ← addKW sOff 1#64
  loopW (BitVec.ofNat 64 ridBytes) more n' mode [dst, d', src, s'] zero

/-- The value of a lowercase hexadecimal digit; any other byte is refused. -/
def hexValM (c : W .u64) : SemM (W .u64) := do
  let c0 ← constW 48#64
  let c9 ← constW 57#64
  let ca ← constW 97#64
  let cf ← constW 102#64
  let ge0 ← c0 <=w c
  let le9 ← c <=w c9
  let digit ← ge0 &&w le9
  let geA ← ca <=w c
  let leF ← c <=w cf
  let letter ← geA &&w leF
  let ok ← digit ||w letter
  requireW ok
  let vd ← c -w c0
  let c87 ← constW 87#64
  let vl ← c -w c87
  muxW digit vd vl

/-- Region `30` (`directory_web_hex`): `arg0 = n`, `arg1 = i`, carried `[buf, dig]`. For `k < n`, bytes
`1 + 2 (i + k)` and `2 + 2 (i + k)` of the array at `buf` are the two lowercase hexadecimal digits of byte
`i + k` of the array at `dig`. -/
def webHexProg : SemM (W .u64) := do
  let n ← arg0W
  let i ← arg1W
  let buf ← carryInW 0
  let dig ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let _ ← withGuard more (do
    let i2 ← shlW i 1
    let o1 ← addKW i2 1#64
    let o2 ← addKW i2 2#64
    let c1 ← byteAtM buf o1
    let c2 ← byteAtM buf o2
    let d ← byteAtM dig i
    let v1 ← hexValM c1
    let v2 ← hexValM c2
    let hi ← shlW v1 4
    let v ← hi +w v2
    requireEqW v d
    pure zero)
  let n' ← n -w one
  let i' ← addKW i 1#64
  loopW (BitVec.ofNat 64 ridHex) more n' i' [buf, dig] zero

def webBytesSrc : SemSrc := SemM.regionC ridBytes "directory_web_bytes" 1 4 webBytesProg
def webHexSrc : SemSrc := SemM.regionC ridHex "directory_web_hex" 1 2 webHexProg

/-! ## Pieces -/

/-- `len` bytes of the array at `src` from byte `sOff`, under `mode`. -/
structure PieceW where
  src : W .u64
  sOff : W .u64
  len : W .u64
  mode : W .u64

/-- The array at `dst` holds the pieces one after another from byte `off`; returns the offset after them. -/
def piecesM (dst : W .u64) : W .u64 → List PieceW → SemM (W .u64)
  | off, [] => pure off
  | off, p :: ps => do
    let k ← constW (BitVec.ofNat 64 ridBytes)
    let _ ← callW k p.len p.mode [dst, off, p.src, p.sOff]
    let off' ← off +w p.len
    piecesM dst off' ps

/-- The pieces of a sponge padding after `len` bytes in `nb` blocks of 136 bytes: `136 (nb - 1) ≤ len <
136 nb`, then the domain byte, zeros and `0x80`, or the one byte that is both. `domOff` is where the three
padding bytes of the hash are among the constants. -/
def padPiecesM (constP zero one two four : W .u64) (len nb : W .u64) (domOff : Nat) : SemM (List PieceW) := do
  requireLeW one nb
  requireLeW nb four
  let h7 ← shlW nb 7
  let h3 ← shlW nb 3
  let hi ← h7 +w h3
  let c136 ← constW 136#64
  let lo ← hi -w c136
  requireLeW lo len
  requireLtW len hi
  let tail ← hi -w len
  let single ← tail === one
  let domA ← litW (domOff + 1)
  let domB ← litW domOff
  let domO ← muxW single domA domB
  let zl ← tail -w two
  let zlen ← muxW single zero zl
  let lastLen ← muxW single zero one
  let zOff ← litW oZero
  let lastOff ← litW (domOff + 2)
  pure ([⟨constP, domO, one, zero⟩, ⟨constP, zOff, zlen, zero⟩, ⟨constP, lastOff, lastLen, zero⟩] : List PieceW)

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
