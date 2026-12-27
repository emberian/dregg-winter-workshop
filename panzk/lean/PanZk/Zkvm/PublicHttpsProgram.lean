-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Quorum
import PanZk.WitnessedCall.RecordBook
import PanZk.Zkvm.FpPcsLink

/-! # Public HTTPS regions shared by the directory and agent books

The enclosing book supplies the entry at zero and chooses where the digest
of the selected answer is stored. Region numbers 1 through 28 are fixed.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (cellsW sameL shiftL lowW powW)
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD hashD chainM muxD amountM)

set_option autoImplicit false

/-! ## Region IDs -/

def ridQuorum : Nat := 1
def ridSponge : Nat := 2
def ridRecord : Nat := 19
def ridTree : Nat := 24
def ridRecLeaf : Nat := 25
def ridDataLeaf : Nat := 26
def ridHttpHead : Nat := 27
def ridJsonExtract : Nat := 28

/-- Expected `wordsD (answer_words value |>.take T.words)` (4 words). -/
def cWordsDg : Nat := 92

/-! ## Low-level helpers -/

abbrev U := W .u64

def lit (k : Nat) : SemM U := constW (BitVec.ofNat 64 k)

def cellM (i : Nat) : SemM DW := do
  let p ← lit i
  readD p

/-- The witness stores sponge outputs every 11 cells and path segments every
three. Both strides can put a four-word value at an odd cell. Unlike a hash
allocation, the next pair is always at p + 1, including when p is odd. -/
def readLinearD (p : U) : SemM DW := do
  let a ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let b ← consReadW q.toConsPtr
  pure ⟨a.1, a.2, b.1, b.2⟩

/-- Pack bit-width-bounded little-endian fields into 64-bit words (matching `Notarized.pack`). -/
def packFields (pieces : List (Nat × U)) : SemM (List U) := do
  let mut words := []
  let mut bits := 0
  let mut current ← lit 0
  for (width, v) in pieces do
    let high ← if bits == 0 then pure v else shlW v (UInt8.ofNat bits)
    let w ← current ^w high
    if bits + width < 64 then
      current := w
      bits := bits + width
    else
      words := w :: words
      current ← if bits + width == 64 then lit 0 else shrW v (UInt8.ofNat (64 - bits))
      bits := bits + width - 64
  pure (if bits == 0 then words.reverse else (current :: words).reverse)

/-- Single-block Keccak-256 via relocated `Quorum.sponge` (region `2`, `has = false`, `base = 0`),
writing output words to `outPtr` (11 cells) and returning the 4-word digest. -/
def keccak1 (outPtr : U) (label : String) (fields : List (Nat × U)) (delimit := true) : SemM DW := do
  let mut parts := []
  for b in label.toList do
    let w ← lit b.toNat
    parts := (8, w) :: parts
  let zero ← lit 0
  let one ← lit 1
  let stop ← constW 0x8000000000000000#64
  let body ← packFields (parts.reverse ++ fields ++ (if delimit then [(8, one)] else []))
  let ks ← lit ridSponge
  let _ ← callW ks zero one (body ++ List.replicate (16 - body.length) zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, outPtr, zero])
  readLinearD outPtr

def full (ws : List U) : List (Nat × U) := ws.map fun x => (64, x)

/-- Extract a 32-byte (4-word) field at statement offset `offset` from `m[0..52]`
(after the 21-byte FIPS 204 context prefix). -/
def stmtField (m : List U) (offset : Nat) : SemM (List U) := do
  let first := (21 + offset) / 8
  let bits := 8 * ((21 + offset) % 8)
  let w := (m.drop first).take 5
  let x ← if bits == 0 then pure w else shiftL bits w
  pure (x.take 4)

/-- Read byte `pos` from a `RecordBook` plaintext stream at `rbase` (16 bytes per cell, LE). -/
def readStreamByte (rbase pos : U) : SemM U := do
  let cellIdx ← shrW pos 4
  let addr ← rbase +w cellIdx
  let c ← consReadW addr.toConsPtr
  let s3 ← shrW pos 3
  let hiWord ← bit0W s3
  let w0 ← muxW hiWord c.2 c.1
  let s2 ← shrW pos 2
  let b2 ← bit0W s2
  let w0s ← shrW w0 32
  let w1 ← muxW b2 w0s w0
  let s1 ← shrW pos 1
  let b1 ← bit0W s1
  let w1s ← shrW w1 16
  let w2 ← muxW b1 w1s w1
  let b0 ← bit0W pos
  let w2s ← shrW w2 8
  let w3 ← muxW b0 w2s w2
  lowW 8 w3

/-- Extract byte `k` (`0 ≤ k < 32`) from a 4-word block `d` (LE). -/
def readBlockByte (d : DW) (k : U) : SemM U := do
  let s4 ← shrW k 4
  let b4 ← bit0W s4
  let s3 ← shrW k 3
  let b3 ← bit0W s3
  let lo ← muxW b3 d.b d.a
  let hi ← muxW b3 d.d d.c
  let w0 ← muxW b4 hi lo
  let s2 ← shrW k 2
  let b2 ← bit0W s2
  let w0s ← shrW w0 32
  let w1 ← muxW b2 w0s w0
  let s1 ← shrW k 1
  let b1 ← bit0W s1
  let w1s ← shrW w1 16
  let w2 ← muxW b1 w1s w1
  let b0 ← bit0W k
  let w2s ← shrW w2 8
  let w3 ← muxW b0 w2s w2
  lowW 8 w3

/-! ## Regions 24–26: `pqtlsn` response Merkle tree (using region `2` sponge, zero extra `firstHalf`) -/

/-- Return cell `(rootPtr, (nextRecPtr, nextOutPtr))` packed as two `consAllocW` cells. -/
def treeRet (h : DW) (nextRec nextOut : U) : SemM U := do
  let root ← allocD h
  let tail ← consAllocW nextRec nextOut
  let r ← consAllocW root.fromHashPtr tail.fromConsPtr
  pure r.fromConsPtr

/-- Region `24` (`pqtlsn_tree`): `arg0 = p`, `arg1 = n`, carry `[level, i, location, bound, outPtr]`. -/
def treeProg : SemM U := do
  let p ← arg0W
  let n ← arg1W
  let level ← carryInW 0
  let i ← carryInW 1
  let location ← carryInW 2
  let bound ← carryInW 3
  let outPtr ← carryInW 4
  let one ← lit 1
  let leaf ← n === one
  let branch ← ~w leaf
  let recId ← lit ridRecLeaf
  let dataId ← lit ridDataLeaf
  let data ← neZeroW level
  let atData ← leaf &&w data
  let isRecord ← ~w data
  let atRecord ← leaf &&w isRecord
  let dataLeaf ← withGuard atData (callW dataId p i [location, bound, outPtr])
  let recLeaf ← withGuard atRecord (callW recId p i [location, bound, outPtr])
  let r ← muxW data dataLeaf recLeaf
  let mut cut := one
  for j in [1:16] do
    let k ← lit (2 ^ j)
    let below ← k <w n
    cut ← muxW below k cut
  let next ← i +w cut
  let rest ← n -w cut
  let k ← lit ridTree
  let both ← withGuard branch (do
    let l ← callW k p cut [level, i, location, bound, outPtr]
    let a ← consReadW l.toConsPtr
    let aTail ← consReadW a.2.toConsPtr
    let x ← readD a.1
    let q ← callW k aTail.1 rest [level, next, location, bound, aTail.2]
    let b ← consReadW q.toConsPtr
    let bTail ← consReadW b.2.toConsPtr
    let y ← readD b.1
    let h ← keccak1 bTail.2 "pqtlsn/node" (full (x.wires ++ y.wires))
    let nextOut ← addKW bTail.2 11#64
    treeRet h bTail.1 nextOut)
  muxW leaf r both

/-- Region `25` (`pqtlsn_record`): `arg0 = p`, `arg1 = i`, carry `[adv, count, outPtr]`. -/
def recordProg : SemM U := do
  let p ← arg0W
  let i ← arg1W
  let adv ← carryInW 0
  let count ← carryInW 1
  let outPtr ← carryInW 2
  let header ← consReadW p.toConsPtr
  let one ← lit 1
  let zero ← lit 0
  let maxLen ← lit 16624
  requireLeW one header.2
  requireLeW header.2 maxLen
  let j ← i +w one
  let more ← j <w count
  let i2 ← shlW i 1
  let i4 ← shlW i 2
  let index ← i2 +w i4
  let info ← adv +w index
  let kind ← consReadW info.toConsPtr
  let close ← lit 21
  let closed ← kind.2 === close
  let past ← more &&w closed
  trapWhenW past
  let rounded ← addKW header.2 63#64
  let chunks ← shrW rounded 6
  let leaves ← chunks +w one
  let k ← lit ridTree
  let root ← callW k p leaves [one, zero, i, header.2, outPtr]
  let result ← consReadW root.toConsPtr
  let resTail ← consReadW result.2.toConsPtr
  let cells ← shlW chunks 2
  let endPtr ← p +w cells
  let next ← addKW endPtr 2#64
  let tail ← consAllocW next resTail.2
  let ret ← consAllocW result.1 tail.fromConsPtr
  pure ret.fromConsPtr

/-- Same chunk word delimiter logic as `Notarized.chunkWords`. -/
def chunkWords (p bytes : U) : SemM (List U) := do
  let zero ← lit 0
  let one ← lit 1
  let count ← shrW bytes 3
  let tail ← lowW 3 bytes
  let shift ← shlW tail 3
  let pad ← powW shift 0 6 one
  let data ← cellsW p 0 4
  let mut words := []
  for j in [0:9] do
    let i ← lit j
    let last ← i === count
    let after ← count <w i
    let x := data.getD j zero
    withGuard last (requireLtW x pad)
    withGuard after (requireEqW x zero)
    let extra ← muxW last pad zero
    let w ← x ^w extra
    words := w :: words
  pure words.reverse

/-- Region `26` (`pqtlsn_leaf`): `arg0 = p`, `arg1 = i`, carry `[r, len, outPtr]`. -/
def leafProg : SemM U := do
  let p ← arg0W
  let i ← arg1W
  let r ← carryInW 0
  let len ← carryInW 1
  let outPtr ← carryInW 2
  let one ← lit 1
  let nextOut ← addKW outPtr 11#64
  let chunk ← neZeroW i
  let header ← ~w chunk
  let hd ← withGuard header (do
    let h ← consReadW p.toConsPtr
    requireZeroFieldW 40 24 h.1
    let rounded ← addKW len 63#64
    let count ← shrW rounded 6
    let cells ← shlW count 2
    let endPtr ← p +w cells
    let tagPtr ← endPtr +w one
    let tag ← consReadW tagPtr.toConsPtr
    let d ← keccak1 outPtr "pqtlsn/rhdr" [(32, r), (40, h.1), (64, tag.1), (64, tag.2)]
    treeRet d p nextOut)
  let ct ← withGuard chunk (do
    let j ← i -w one
    let offset ← shlW j 6
    let left ← len -w offset
    let fullSize ← lit 64
    let tail ← left <w fullSize
    let bytes ← muxW tail left fullSize
    let delta ← shlW j 2
    let q ← p +w delta
    let start ← q +w one
    let words ← chunkWords start bytes
    let d ← keccak1 outPtr "pqtlsn/chunk" ([(32, r), (32, j)] ++ full words) false
    treeRet d p nextOut)
  muxW header hd ct

/-! ## Region 27: `http_head` (strict HTTP/1.1 200 OK + Content-Length check, refuses Transfer-Encoding) -/

/-- Match `idx` against a fixed ASCII string: returns `1` mask iff `idx < s.length` and `b == s[idx]`. -/
def byteMatchesStr (idx b : U) (s : String) : SemM (W .mask) := do
  let mut hit ← isZeroW (← lit 1)  -- false mask
  let bytes := s.toList
  for k in [:bytes.length] do
    let atK ← idx === (← lit k)
    let eqB ← b === (← lit (bytes[k]!).toNat)
    let ok ← atK &&w eqB
    hit ← hit ||w ok
  pure hit

/-- Region `27` (`http_head`): `arg0 = pos`, `arg1 = rlen`,
carry `[rbase, phase, linePos, clMatch, clVal, sawCL, teMatch]`.
Matches `PanZk.WitnessedCall.readResponse` strictly for HTTP/1.1 200 with unique canonical
decimal `Content-Length`, RFC 9110 `tchar` header names followed by `": "`, printable ASCII
header values, and zero `Transfer-Encoding` headers.
Phases:
  `0`: `"HTTP/1.1 200 "`
  `1`: printable reason phrase until `\r`
  `2`: `\n` after status/header line
  `3`: header name (`tchar` until `':'`, or empty `\r` -> phase `6`)
  `4`: canonical decimal `Content-Length` digits (`sawCL = 1`: first digit, `2`: saw `'0'`, `3`: saw `[1-9]`)
  `5`: printable ASCII header value until `\r`
  `6`: final `\n`; require `sawCL ∈ {2, 3}` and `pos + 1 + clVal == rlen`
  `7`: required `' '` after `Content-Length:` -> phase `4`
  `8`: required `' '` after other header `:` -> phase `5`. -/
def httpHeadProg : SemM U := do
  let pos ← arg0W
  let rlen ← arg1W
  let rbase ← carryInW 0
  let phase ← carryInW 1
  let linePos ← carryInW 2
  let clMatch ← carryInW 3
  let clVal ← carryInW 4
  let sawCL ← carryInW 5
  let teMatch ← carryInW 6
  let zero ← lit 0
  let one ← lit 1
  let two ← lit 2
  let three ← lit 3
  let four ← lit 4
  let five ← lit 5
  let six ← lit 6
  let seven ← lit 7
  let eight ← lit 8
  -- Must not hit EOF before finishing headers
  requireLtW pos rlen
  let b ← readStreamByte rbase pos
  let pos1 ← pos +w one
  -- Lowercase ASCII letter
  let geA ← (← lit 65) <=w b
  let leZ ← b <=w (← lit 90)
  let isUpper ← geA &&w leZ
  let bPlus32 ← addKW b 32#64
  let lowerB ← muxW isUpper bPlus32 b
  let isCR ← b === (← lit 13)
  let isLF ← b === (← lit 10)
  let isColon ← b === (← lit 58)
  let isSpace ← b === (← lit 32)
  let isPrintLo ← (← lit 32) <=w b
  let isPrintHi ← b <=w (← lit 126)
  let isPrint ← isPrintLo &&w isPrintHi
  let isDigLo ← (← lit 48) <=w b
  let isDigHi ← b <=w (← lit 57)
  let isDig ← isDigLo &&w isDigHi
  let isZeroDig ← b === (← lit 48)
  -- RFC 9110 §5.6.2 `tchar` (exact match with `Statement.isTchar`)
  let isLowerRange ← (← (← lit 94) <=w b) &&w (← b <=w (← lit 122))
  let isSymRange ← (← (← lit 35) <=w b) &&w (← b <=w (← lit 39))
  let isTcharOther ←
    (← (← (← b === (← lit 33)) ||w isSymRange) ||w (← (← b === (← lit 42)) ||w (← b === (← lit 43)))) ||w
    (← (← (← b === (← lit 45)) ||w (← b === (← lit 46))) ||w (← (← b === (← lit 124)) ||w (← b === (← lit 126))))
  let isTchar ← (← isDig ||w isUpper) ||w (← isLowerRange ||w isTcharOther)

  let p0 ← phase === zero
  let p1 ← phase === one
  let p2 ← phase === two
  let p3 ← phase === three
  let p4 ← phase === four
  let p5 ← phase === five
  let p6 ← phase === six
  let p7 ← phase === seven
  let p8 ← phase === eight

  -- Phase 0: exact prefix "HTTP/1.1 200 " (bytes 0..12)
  let prefOk ← byteMatchesStr pos b "HTTP/1.1 200 "
  withGuard p0 (requireW prefOk)
  let at12 ← pos === (← lit 12)
  let p0Next ← muxW at12 one zero

  -- Phase 1: printable reason until \r
  let p1Ok ← isCR ||w isPrint
  withGuard p1 (requireW p1Ok)
  let p1Next ← muxW isCR two one

  -- Phase 2: expect \n, then begin next header line (phase 3)
  withGuard p2 (requireW isLF)

  -- Phase 3: RFC 9110 token header name until ':' (or empty line \r -> phase 6)
  let lp0 ← isZeroW linePos
  let endHdrs ← lp0 &&w isCR
  let notEndHdrs ← ~w endHdrs
  let p3Body ← p3 &&w notEndHdrs
  let p3Valid ← isColon ||w isTchar
  withGuard p3Body (requireW p3Valid)
  let clByteOk ← byteMatchesStr linePos lowerB "content-length"
  let teByteOk ← byteMatchesStr linePos lowerB "transfer-encoding"
  let clWasOn ← neZeroW clMatch
  let teWasOn ← neZeroW teMatch
  let clHit ← clWasOn &&w (← linePos === (← lit 14))
  let teHit ← teWasOn &&w (← linePos === (← lit 17))
  let p3Colon ← p3Body &&w isColon
  withGuard p3Colon (requireW (← neZeroW linePos))
  let teBad ← p3Colon &&w teHit
  trapWhenW teBad
  let clFound ← p3Colon &&w clHit
  let saw0 ← isZeroW sawCL
  withGuard clFound (requireW saw0)
  let clNextM ← clWasOn &&w clByteOk
  let teNextM ← teWasOn &&w teByteOk
  let p3PhaseNoEnd ← muxW isColon (← muxW clHit seven eight) three
  let p3Next ← muxW endHdrs six p3PhaseNoEnd

  -- Phase 7 & 8: mandatory single SP after ':' (matching `readHeader` splitOn ": ")
  withGuard p7 (requireW isSpace)
  withGuard p8 (requireW isSpace)

  -- Phase 4: canonical decimal Content-Length digits (no leading zero unless "0", no whitespace)
  let sawOne ← sawCL === one
  let sawZero ← sawCL === two
  let sawPos ← sawCL === three
  let sawDone ← sawZero ||w sawPos
  let p4CR ← p4 &&w isCR
  withGuard p4CR (requireW sawDone)
  let p4Dig ← p4 &&w isDig
  let p4CanDig ← sawOne ||w sawPos
  let p4DigOk ← isDig &&w p4CanDig
  let p4Valid ← isCR ||w p4DigOk
  withGuard p4 (requireW p4Valid)
  -- clVal * 10 + (b - 48)
  let cl2 ← shlW clVal 1
  let cl8 ← shlW clVal 3
  let cl10 ← cl2 +w cl8
  let digVal ← b -w (← lit 48)
  let clNew ← cl10 +w digVal
  withGuard p4Dig (requireLtW clVal (← lit 1000000))
  let p4Next ← muxW isCR two four

  -- Phase 5: printable ASCII header value until \r (matches `readHeader` `v.all isPrint`)
  let p5Ok ← isCR ||w isPrint
  withGuard p5 (requireW p5Ok)
  let p5Next ← muxW isCR two five

  -- Phase 6: final \n; require sawCL ∈ {2, 3} and pos + 1 + clVal == rlen
  withGuard p6 (do
    requireW isLF
    requireW sawDone
    let total ← pos1 +w clVal
    requireEqW total rlen)

  -- Compute next carry values
  let phase' ←
    muxW p0 p0Next (
    ← muxW p1 p1Next (
    ← muxW p2 three (
    ← muxW p3 p3Next (
    ← muxW p7 four (
    ← muxW p8 five (
    ← muxW p4 p4Next p5Next))))))
  let lp1 ← linePos +w one
  let lpP3 ← muxW isColon zero lp1
  let linePos' ← muxW p2 zero (← muxW p3 lpP3 zero)
  let clMatch' ← muxW p2 one (← muxW p3 (← muxW clNextM one zero) clMatch)
  let teMatch' ← muxW p2 one (← muxW p3 (← muxW teNextM one zero) teMatch)
  let clVal' ← muxW clFound zero (← muxW p4Dig clNew clVal)
  let sawAfterDig ← muxW sawOne (← muxW isZeroDig two three) three
  let sawCL' ← muxW clFound one (← muxW p4Dig sawAfterDig sawCL)

  let more ← ~w p6
  let self ← lit ridHttpHead
  let r ← withGuard more (callNextW self pos1 rlen [rbase, phase', linePos', clMatch', clVal', sawCL', teMatch'])
  muxW more r pos1

/-! ## Region 28: `json_extract` (JSON token scan + pinned path match + `answer_words` hashing) -/

/-- Pack stack frame `(kind ∈ {1,2}, prevMatchDepth, elemIdx)` into one 64-bit word:
  bits `0..1`: kind (`1` = obj, `2` = arr);
  bits `2..9`: prevMatchDepth (`< 256`);
  bits `10..41`: elemIdx (`< 2^32`). -/
def packFrame (kind prevMatch elemIdx : U) : SemM U := do
  let pm ← shlW prevMatch 2
  let ei ← shlW elemIdx 10
  let a ← kind ^w pm
  a ^w ei

def unpackFrame (fw : U) : SemM (U × U × U) := do
  let kind ← lowW 2 fw
  let pm0 ← shrW fw 2
  let pm ← lowW 8 pm0
  let ei ← shrW fw 10
  pure (kind, pm, ei)

/-- Shift `b` left by `8 * byteIdx` (`0 ≤ byteIdx < 8`). -/
def shlByte (b byteIdx : U) : SemM U := do
  let b0 ← bit0W byteIdx
  let w1 ← muxW b0 (← shlW b 8) b
  let s1 ← shrW byteIdx 1
  let b1 ← bit0W s1
  let w2 ← muxW b1 (← shlW w1 16) w1
  let s2 ← shrW byteIdx 2
  let b2 ← bit0W s2
  muxW b2 (← shlW w2 32) w2

/-- EOF acceptance check and scalar-accept mask for `jsonExtractProg`. -/
def jsonCheckEof (wordsDgCell : Nat) (atEof : W .mask)
    (state depth found capPos curWord wordsEmitted maxWords valLen zero one two four five : U)
    (wordsAcc : DW) (scalarKind : U) : SemM (W .mask × W .mask × W .mask × W .mask) := do
  -- Strict RFC 8259 scalar acceptance states: 4 (true/false/null), 13 (0), 14 (int), 16 (frac), 19 (exp)
  let skAccept ←
    (← (← scalarKind === four) ||w (← (← scalarKind === (← lit 13)) ||w (← scalarKind === (← lit 14)))) ||w
    (← (← scalarKind === (← lit 16)) ||w (← scalarKind === (← lit 19)))

  -- At EOF: must be at depth 0, in AFTER_VAL (state 5) or accepting IN_SCALAR (state 4, root scalar),
  -- with found == 2 (or root scalar finishing capture), and wordsAcc == wordsDgCell!
  let s4 ← state === four
  let s5 ← state === five
  let eofScalarFinish ← atEof &&w s4
  let foundIsOne ← found === one
  let eofRootCap ← eofScalarFinish &&w foundIsOne
  -- Flush any partial final word on root scalar EOF finish
  let eofRem ← lowW 3 capPos
  let eofHasPartial ← neZeroW eofRem
  let eofRoom ← wordsEmitted <w maxWords
  let eofFlushCond ← eofHasPartial &&w eofRoom
  let eofDoFlush ← eofRootCap &&w eofFlushCond
  let eofFlushed ← withGuard eofDoFlush (hashD wordsAcc ⟨curWord, zero, zero, zero⟩)
  let eofFinalAcc ← muxD eofDoFlush eofFlushed wordsAcc
  let eofFinalFound ← muxW eofRootCap two found
  withGuard atEof (do
    requireEqW depth zero
    let okState ← s5 ||w s4
    requireW okState
    withGuard s4 (requireW skAccept)
    withGuard eofRootCap (requireEqW capPos valLen)
    requireEqW eofFinalFound two
    let wantDg ← cellM wordsDgCell
    sameD eofFinalAcc wantDg)
  pure (skAccept, s4, s5, foundIsOne)

/-- Byte-classification masks and scalar start state for one JSON byte `b`. -/
structure JsonByteFlags where
  isWS : W .mask
  isLBrace : W .mask
  isRBrace : W .mask
  isLBrack : W .mask
  isRBrack : W .mask
  isQuote : W .mask
  isBackslash : W .mask
  isColon : W .mask
  isComma : W .mask
  isZeroDig : W .mask
  isDig19 : W .mask
  isDig : W .mask
  isMinus : W .mask
  isPlus : W .mask
  isDot : W .mask
  isExpE : W .mask
  isLowerT : W .mask
  isLowerF : W .mask
  isLowerN : W .mask
  isScalarStart : W .mask
  skStart : U
  isDelim : W .mask

def jsonByteClass (b one five : U) : SemM JsonByteFlags := do
  let isWS ← (← (← b === (← lit 32)) ||w (← b === (← lit 9))) ||w (← (← b === (← lit 10)) ||w (← b === (← lit 13)))
  let isLBrace ← b === (← lit 123)
  let isRBrace ← b === (← lit 125)
  let isLBrack ← b === (← lit 91)
  let isRBrack ← b === (← lit 93)
  let isQuote ← b === (← lit 34)
  let isBackslash ← b === (← lit 92)
  let isColon ← b === (← lit 58)
  let isComma ← b === (← lit 44)
  let isZeroDig ← b === (← lit 48)
  let isDig19 ← (← (← lit 49) <=w b) &&w (← b <=w (← lit 57))
  let isDig ← isZeroDig ||w isDig19
  let isMinus ← b === (← lit 45)
  let isPlus ← b === (← lit 43)
  let isDot ← b === (← lit 46)
  let isExpE ← (← b === (← lit 101)) ||w (← b === (← lit 69))
  let isLowerT ← b === (← lit 116)
  let isLowerF ← b === (← lit 102)
  let isLowerN ← b === (← lit 110)
  let isScalarStart ← (← isDig ||w isMinus) ||w (← (← isLowerT ||w isLowerF) ||w isLowerN)
  let skStart ←
    muxW isLowerT one (
    ← muxW isLowerF five (
    ← muxW isLowerN (← lit 9) (
    ← muxW isMinus (← lit 12) (
    ← muxW isZeroDig (← lit 13) (← lit 14)))))
  let isDelim ← isWS ||w (← (← isComma ||w isRBrace) ||w isRBrack)
  pure ⟨isWS, isLBrace, isRBrace, isLBrack, isRBrack, isQuote, isBackslash, isColon, isComma,
    isZeroDig, isDig19, isDig, isMinus, isPlus, isDot, isExpE, isLowerT, isLowerF, isLowerN,
    isScalarStart, skStart, isDelim⟩

/-- Strict RFC 8259 scalar continuation DFA check + next scalar state. -/
def jsonScalarDfa (s4Cont : W .mask) (scalarKind b one two three four five six seven : U)
    (f : JsonByteFlags) : SemM U := do
  let isLowerR ← b === (← lit 114)
  let isLowerU ← b === (← lit 117)
  let isLowerE ← b === (← lit 101)
  let isLowerA ← b === (← lit 97)
  let isLowerL ← b === (← lit 108)
  let isLowerS ← b === (← lit 115)
  let tr1 ← (← scalarKind === one) &&w isLowerR
  let tr2 ← (← scalarKind === two) &&w isLowerU
  let tr3 ← (← scalarKind === three) &&w isLowerE
  let fa5 ← (← scalarKind === five) &&w isLowerA
  let fa6 ← (← scalarKind === six) &&w isLowerL
  let fa7 ← (← scalarKind === seven) &&w isLowerS
  let fa8 ← (← scalarKind === (← lit 8)) &&w isLowerE
  let nu9 ← (← scalarKind === (← lit 9)) &&w isLowerU
  let nu10 ← (← scalarKind === (← lit 10)) &&w isLowerL
  let nu11 ← (← scalarKind === (← lit 11)) &&w isLowerL
  let nm12 ← scalarKind === (← lit 12)
  let nm13 ← scalarKind === (← lit 13)
  let nm14 ← scalarKind === (← lit 14)
  let nm15 ← scalarKind === (← lit 15)
  let nm16 ← scalarKind === (← lit 16)
  let nm17 ← scalarKind === (← lit 17)
  let nm18 ← scalarKind === (← lit 18)
  let nm19 ← scalarKind === (← lit 19)
  let go2 := tr1
  let go3 := tr2
  let go4 ← (← tr3 ||w fa8) ||w nu11
  let go6 := fa5
  let go7 := fa6
  let go8 := fa7
  let go10 := nu9
  let go11 := nu10
  let go13 ← nm12 &&w f.isZeroDig
  let go14 ← (← nm12 &&w f.isDig19) ||w (← nm14 &&w f.isDig)
  let go15 ← (← nm13 ||w nm14) &&w f.isDot
  let go16 ← (← nm15 ||w nm16) &&w f.isDig
  let go17 ← (← (← nm13 ||w nm14) ||w nm16) &&w f.isExpE
  let go18 ← nm17 &&w (← f.isPlus ||w f.isMinus)
  let go19 ← (← (← nm17 ||w nm18) ||w nm19) &&w f.isDig
  let skContOk ←
    (← (← (← go2 ||w go3) ||w (← go4 ||w go6)) ||w (← (← go7 ||w go8) ||w (← go10 ||w go11))) ||w
    (← (← (← go13 ||w go14) ||w (← go15 ||w go16)) ||w (← (← go17 ||w go18) ||w go19))
  withGuard s4Cont (requireW skContOk)
  muxW go2 two (
  ← muxW go3 three (
  ← muxW go4 four (
  ← muxW go6 six (
  ← muxW go7 seven (
  ← muxW go8 (← lit 8) (
  ← muxW go10 (← lit 10) (
  ← muxW go11 (← lit 11) (
  ← muxW go13 (← lit 13) (
  ← muxW go14 (← lit 14) (
  ← muxW go15 (← lit 15) (
  ← muxW go16 (← lit 16) (
  ← muxW go17 (← lit 17) (
  ← muxW go18 (← lit 18) (← lit 19))))))))))))))

/-- Next parser state multiplex for `jsonExtractProg`. -/
def jsonNextStateW (wsSkipState : W .mask) (state : U)
    (s0Obj s0Arr s0Str s0Sca s1Close s17Quote s2Close s2Elem s3KeyClose s3ValClose s3Char
      s4End s4Cont s5Comma topIsObj s5Close : W .mask)
    (zero one two three four five six seven : U) : SemM U := do
  muxW wsSkipState state (
  ← muxW s0Obj one (
  ← muxW s0Arr two (
  ← muxW s0Str three (
  ← muxW s0Sca four (
  ← muxW s1Close five (
  ← muxW s17Quote three (
  ← muxW s2Close five (
  ← muxW s2Elem zero (
  ← muxW s3KeyClose six (
  ← muxW s3ValClose five (
  ← muxW s3Char three (
  ← muxW s4End five (
  ← muxW s4Cont four (
  ← muxW s5Comma (← muxW topIsObj seven two) (
  ← muxW s5Close five zero)))))))))))))))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
/-- Region `28` (`json_extract`): `arg0 = pos`, `arg1 = rlen`,
carry (22 words):
  `0`: `rbase`
  `1`: `state` (0=EXPECT_VAL, 1=EXPECT_KEY_OR_END, 2=EXPECT_ELEM_OR_END, 3=IN_STR, 4=IN_SCALAR, 5=AFTER_VAL, 6=EXPECT_COLON, 7=EXPECT_KEY_ONLY)
  `2`: `stackPtr` (0 = empty)
  `3`: `depth`
  `4`: `matchDepth`
  `5`: `pathPtr`
  `6`: `pathLen`
  `7`: `keyPos`
  `8`: `keyOk` (0/1)
  `9`: `strFlags` (bit0 = isKey, bit1 = escaped)
  `10`: `found` (0=not started, 1=capturing, 2=done)
  `11`: `capDepth`
  `12`: `capPos` (bytes captured so far)
  `13`: `curWord` (current 8-byte LE word being packed)
  `14`: `wordsEmitted` (number of words already hashed into `wordsAcc`, starts at 1 for `valLen` when `maxWords > 0`)
  `15`: `maxWords` (`T.words`)
  `16`: `valLen` (claimed total byte length of matched value)
  `17..20`: `wordsAcc` (4 words = running `wordsD` hash chain)
  `21`: `scalarKind` (scalar parser state). -/
def jsonExtractProg (wordsDgCell : Nat := cWordsDg) : SemM U := do
  let pos ← arg0W
  let rlen ← arg1W
  let rbase ← carryInW 0
  let state ← carryInW 1
  let stackPtr ← carryInW 2
  let depth ← carryInW 3
  let matchDepth ← carryInW 4
  let pathPtr ← carryInW 5
  let pathLen ← carryInW 6
  let keyPos ← carryInW 7
  let keyOk ← carryInW 8
  let strFlags ← carryInW 9
  let found ← carryInW 10
  let capDepth ← carryInW 11
  let capPos ← carryInW 12
  let curWord ← carryInW 13
  let wordsEmitted ← carryInW 14
  let maxWords ← carryInW 15
  let valLen ← carryInW 16
  let wordsAcc : DW := dwAt 19  -- carryIn 17..20 are wire indices 2+17..2+20 = 19..22!
  let scalarKind ← carryInW 21
  let zero ← lit 0
  let one ← lit 1
  let two ← lit 2
  let three ← lit 3
  let four ← lit 4
  let five ← lit 5
  let six ← lit 6
  let seven ← lit 7

  let atEof ← pos === rlen
  let notEof ← ~w atEof

  let (skAccept, s4, s5, foundIsOne) ←
    jsonCheckEof wordsDgCell atEof state depth found capPos curWord wordsEmitted maxWords valLen
      zero one two four five wordsAcc scalarKind

  -- Non-EOF: read byte `b` at `pos`
  let b ← withGuard notEof (readStreamByte rbase pos)
  let pos1 ← pos +w one

  let bf ← jsonByteClass b one five

  let s0 ← state === zero
  let s1 ← state === one
  let s2 ← state === two
  let s3 ← state === three
  let s6 ← state === six
  let s7 ← state === seven

  -- Read current path segment at `matchDepth` (when `matchDepth < pathLen`):
  -- each segment is 3 cells (6 words): cell 0 = (tag, param), cells 1..2 = keyWords[0..3]
  let hasSeg ← matchDepth <w pathLen
  let md2 ← shlW matchDepth 1
  let segOff ← md2 +w matchDepth  -- 3 * matchDepth
  let segAddr ← pathPtr +w segOff
  let readSegCond ← notEof &&w hasSeg
  let segHead ← withGuard readSegCond (consReadW segAddr.toConsPtr)
  let segTag := segHead.1
  let segParam := segHead.2
  let segKeyPtr ← addKW segAddr 1#64
  let segKey ← withGuard readSegCond (readLinearD segKeyPtr)
  let wantSegByte ← readBlockByte segKey keyPos

  -- Read top stack frame when `depth > 0`
  let hasStack ← neZeroW depth
  let readStackCond ← notEof &&w hasStack
  let topCell ← withGuard readStackCond (consReadW stackPtr.toConsPtr)
  let (topKind, topPrevMatch, topElemIdx) ← unpackFrame topCell.1
  let topPrevPtr := topCell.2

  -- Helper: skip whitespace in states 0, 1, 2, 5, 6, 7
  let wsSkipState ← (← (← (← s0 ||w s1) ||w (← s2 ||w s5)) ||w (← s6 ||w s7)) &&w bf.isWS
  let active ← notEof &&w (← ~w wsSkipState)

  -- === State 0: EXPECT_VAL ===
  let a0 ← active &&w s0
  let startCap ← a0 &&w (← (← (← depth === pathLen) &&w (← matchDepth === pathLen)) &&w (← found === zero))
  let capNow0 ← startCap ||w foundIsOne
  let s0Obj ← a0 &&w bf.isLBrace
  let s0Arr ← a0 &&w bf.isLBrack
  let s0Str ← a0 &&w bf.isQuote
  let s0Sca ← a0 &&w bf.isScalarStart
  withGuard a0 (requireW (← (← bf.isLBrace ||w bf.isLBrack) ||w (← bf.isQuote ||w bf.isScalarStart)))
  let pushObjWord ← packFrame one matchDepth zero
  let pushArrWord ← packFrame two matchDepth zero
  let pushWord ← muxW s0Obj pushObjWord pushArrWord
  let s0Open ← s0Obj ||w s0Arr
  let newStack0 ← withGuard s0Open (consAllocW pushWord stackPtr)

  -- === State 1 / 7: EXPECT_KEY_OR_END (1) / EXPECT_KEY_ONLY (7) ===
  let a1 ← active &&w s1
  let a7 ← active &&w s7
  let a17 ← a1 ||w a7
  let s1Close ← a1 &&w bf.isRBrace
  let s17Quote ← a17 &&w bf.isQuote
  withGuard a1 (requireW (← bf.isRBrace ||w bf.isQuote))
  withGuard a7 (requireW bf.isQuote)
  let topIsObj ← topKind === one
  let topIsArr ← topKind === two
  withGuard s1Close (requireW (← hasStack &&w topIsObj))

  -- === State 2: EXPECT_ELEM_OR_END ===
  let a2 ← active &&w s2
  let s2Close ← a2 &&w bf.isRBrack
  let s2Elem ← a2 &&w (← ~w bf.isRBrack)
  withGuard s2Close (do
    requireW (← hasStack &&w topIsArr)
    requireEqW topElemIdx zero)
  let md1 ← matchDepth +w one
  let depthEqMd1 ← depth === md1
  let arrStepMatch ← (← (← depthEqMd1 &&w hasSeg) &&w (← segTag === two)) &&w (← topElemIdx === segParam)

  -- === State 3: IN_STR ===
  let a3 ← active &&w s3
  let isKeyM ← bit0W strFlags
  let isEscM ← bit0W (← shrW strFlags 1)
  let notEscM ← ~w isEscM
  withGuard a3 (requireLeW (← lit 32) b)
  -- Keys carry raw unescaped bytes (prevents escape-aliasing vs `JObj.get?`).
  withGuard (← a3 &&w isKeyM) (requireW (← ~w bf.isBackslash))
  -- Value string escapes must be RFC 8259 simple escapes: \" \\ \/ \b \f \n \r \t (matches `JsonRead.lexStep`).
  let isValidEsc ←
    (← (← bf.isQuote ||w bf.isBackslash) ||w (← (← b === (← lit 47)) ||w (← b === (← lit 98)))) ||w
    (← (← bf.isLowerF ||w bf.isLowerN) ||w (← (← b === (← lit 114)) ||w bf.isLowerT))
  withGuard (← a3 &&w isEscM) (requireW isValidEsc)
  let s3Close ← (← a3 &&w notEscM) &&w bf.isQuote
  let s3KeyClose ← s3Close &&w isKeyM
  let s3ValClose ← s3Close &&w (← ~w isKeyM)
  let s3StartEsc ← (← a3 &&w notEscM) &&w bf.isBackslash
  let s3Char ← a3 &&w (← ~w s3Close)
  let s3KeyChar ← s3Char &&w isKeyM
  let notBs ← ~w bf.isBackslash
  let rawKeyByte ← notEscM &&w notBs
  let keyByteOk ← (← rawKeyByte &&w (← keyPos <w segParam)) &&w (← b === wantSegByte)
  let keyOkNz ← neZeroW keyOk
  let keyOkNext3 ← muxW (← s3KeyChar &&w keyOkNz) (← muxW keyByteOk one zero) keyOk
  let keyFullMatch ← (← keyOkNz &&w (← keyPos === segParam)) &&w (← depthEqMd1 &&w (← hasSeg &&w (← segTag === one)))

  -- === State 4: IN_SCALAR (strict RFC 8259 true/false/null/number DFA in `scalarKind`) ===
  let a4 ← active &&w s4
  let s4End ← a4 &&w bf.isDelim
  let s4Cont ← a4 &&w (← ~w bf.isDelim)
  withGuard s4End (requireW skAccept)
  let skNext ← jsonScalarDfa s4Cont scalarKind b one two three four five six seven bf

  -- === State 5: AFTER_VAL ===
  let a5 ← active &&w s5
  -- If depth == 0 and non-ws byte seen -> TRAP (trailing garbage!)
  withGuard a5 (requireW hasStack)
  let s5Comma ← a5 &&w bf.isComma
  let s5RBrace ← a5 &&w bf.isRBrace
  let s5RBrack ← a5 &&w bf.isRBrack
  withGuard a5 (requireW (← (← bf.isComma ||w bf.isRBrace) ||w bf.isRBrack))
  withGuard s5RBrace (requireEqW topKind one)
  withGuard s5RBrack (requireEqW topKind two)
  let isArrComma ← s5Comma &&w topIsArr
  let nextElemIdx ← topElemIdx +w one
  let nextElemWord ← packFrame two topPrevMatch nextElemIdx
  let nextArrStack ← withGuard isArrComma (consAllocW nextElemWord topPrevPtr)

  -- === State 6: EXPECT_COLON ===
  let a6 ← active &&w s6
  withGuard a6 (requireW bf.isColon)

  -- === Value byte emission & capture finish ===
  let capturing := foundIsOne
  let emitOnS0 ← a0 &&w capNow0
  let s12Close ← s1Close ||w s2Close
  let s34Emit ← a3 ||w s4Cont
  let s5Close ← s5RBrace ||w s5RBrack
  let s5Emit ← s5Comma ||w s5Close
  let otherKind ← (← (← (← s12Close ||w s34Emit) ||w s5Emit) ||w a6) ||w s17Quote
  let emitOnOther ← capturing &&w otherKind
  let emitOnWS ← capturing &&w wsSkipState
  let doEmit ← (← emitOnS0 ||w emitOnOther) ||w emitOnWS

  -- Emit byte `b` into `(capPos, curWord, wordsEmitted, wordsAcc)`:
  let byteIdx ← lowW 3 capPos
  let shiftedB ← shlByte b byteIdx
  let curWordWithB ← curWord ^w shiftedB
  let capPos1 ← capPos +w one
  let wordFull ← byteIdx === seven
  let hasRoom ← wordsEmitted <w maxWords
  let doPushFull ← (← doEmit &&w wordFull) &&w hasRoom
  let accPushed ← withGuard doPushFull (hashD wordsAcc ⟨curWordWithB, zero, zero, zero⟩)
  let accAfterEmit ← muxD doPushFull accPushed wordsAcc
  let curWordAfterEmit ← muxW doEmit (← muxW wordFull zero curWordWithB) curWord
  let capPosAfterEmit ← muxW doEmit capPos1 capPos
  let emittedPlus1 ← wordsEmitted +w one
  let emittedAfterEmit ← muxW doPushFull emittedPlus1 wordsEmitted

  -- Did capture JUST finish on this step?
  let anyClose ← s12Close ||w s5Close
  let depthAfterClose ← depth -w one
  let finContainer ← (← capturing &&w anyClose) &&w (← depthAfterClose === capDepth)
  let finStr ← (← capturing &&w s3ValClose) &&w (← depth === capDepth)
  let finSca ← (← capturing &&w s4End) &&w (← depth === capDepth)
  let capFinish ← (← finContainer ||w finStr) ||w finSca
  withGuard capFinish (requireEqW capPosAfterEmit valLen)

  -- If `capFinish` and partial trailing word (`capPosAfterEmit % 8 != 0`) and `emittedAfterEmit < maxWords`: flush it!
  let finRem ← lowW 3 capPosAfterEmit
  let doFlushFin ← (← capFinish &&w (← neZeroW finRem)) &&w (← emittedAfterEmit <w maxWords)
  let accFlushed ← withGuard doFlushFin (hashD accAfterEmit ⟨curWordAfterEmit, zero, zero, zero⟩)
  let wordsAcc' ← muxD doFlushFin accFlushed accAfterEmit
  let curWord' ← muxW capFinish zero curWordAfterEmit
  let emittedFinPlus1 ← emittedAfterEmit +w one
  let emitted' ← muxW doFlushFin emittedFinPlus1 emittedAfterEmit
  let found' ← muxW capFinish two (← muxW startCap one found)
  let capDepth' ← muxW startCap depth capDepth
  let capPos' := capPosAfterEmit

  -- === Next state / stack / depth / matchDepth / pos ===
  -- Notice `s2Elem` and `s4End` do NOT advance `pos` (they re-process byte `b` in state 0 / state 5)!
  let noAdvance ← s2Elem ||w s4End
  let nextPos ← muxW noAdvance pos pos1
  let nextState ← jsonNextStateW wsSkipState state s0Obj s0Arr s0Str s0Sca s1Close s17Quote
    s2Close s2Elem s3KeyClose s3ValClose s3Char s4End s4Cont s5Comma topIsObj s5Close
    zero one two three four five six seven

  let nextStack ←
    muxW s0Open newStack0.fromConsPtr (
    ← muxW anyClose topPrevPtr (
    ← muxW isArrComma nextArrStack.fromConsPtr stackPtr))
  let depthPlus1 ← depth +w one
  let nextDepth ←
    muxW s0Open depthPlus1 (
    ← muxW anyClose depthAfterClose depth)
  let resetMatch ← anyClose ||w s5Comma
  let nextMatchDepth ←
    muxW s2Elem (← muxW arrStepMatch md1 matchDepth) (
    ← muxW s3KeyClose (← muxW keyFullMatch md1 matchDepth) (
    ← muxW resetMatch topPrevMatch matchDepth))
  let keyPosPlus1 ← keyPos +w one
  let nextKeyPos ← muxW s17Quote zero (← muxW s3KeyChar keyPosPlus1 keyPos)
  let nextKeyOk ← muxW s17Quote one keyOkNext3
  let nextStrFlags ←
    muxW s0Str zero (
    ← muxW s17Quote one (
    ← muxW s3Char (← muxW isEscM (← muxW isKeyM one zero) (← muxW s3StartEsc (← muxW isKeyM three two) strFlags)) strFlags))

  let nextScalarKind ← muxW s0Sca bf.skStart (← muxW s4Cont skNext zero)
  let self ← lit ridJsonExtract
  let _ ← withGuard notEof (callNextW self nextPos rlen
    ([rbase, nextState, nextStack, nextDepth, nextMatchDepth, pathPtr, pathLen,
      nextKeyPos, nextKeyOk, nextStrFlags, found', capDepth', capPos', curWord',
      emitted', maxWords, valLen] ++ wordsAcc'.wires ++ [nextScalarKind]))
  pure zero

/-- Shared 28-region public-request uncooperative HTTPS verification stack (`regions 1..28`,
zero `.tread` table reads, response-only `SATS_0` — zero `CATS_0`):
* `1..18`: relocated `PanZk.WitnessedCall.Quorum.book` (`ridQuorum = 1`, `ridSponge = 2`)
* `19..23`: relocated `PanZk.WitnessedCall.RecordBook.recordBook` (`ridRecord = 19`)
* `24..26`: `pqtlsn` response Merkle tree (`ridTree = 24`, `ridRecLeaf = 25`, `ridDataLeaf = 26`)
* `27`: strict HTTP/1.1 200 OK + unique `Content-Length` header check (`ridHttpHead = 27`)
* `28`: JSON token scan + pinned path match + `wordsD` digest (`ridJsonExtract = 28`,
  comparing against the 4-word digest in cell `wordsDgCell`).

Reusable by any entry region at id `0` (e.g., `AgentFulfilBook` `entryProg` or a `WebAttested`
directory child) with zero duplication of regions or soundness proofs. -/
def publicHttpsSrcs (wordsDgCell : Nat := cWordsDg) : List SemSrc :=
  PanZk.Zkvm.FpPcsLink.relocate ridQuorum PanZk.WitnessedCall.Quorum.book ++
  PanZk.Zkvm.FpPcsLink.relocate ridRecord PanZk.WitnessedCall.RecordBook.recordBook ++
  [SemM.regionC ridTree "pqtlsn_tree" 1 5 treeProg,
   SemM.regionC ridRecLeaf "pqtlsn_record" 1 3 recordProg,
   SemM.regionC ridDataLeaf "pqtlsn_leaf" 1 3 leafProg,
   SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg,
   SemM.regionC ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg wordsDgCell)]

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
