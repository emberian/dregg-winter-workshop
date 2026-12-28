-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.ByteSpec
import PanZk.Zkvm.DirectoryWebAttestedChild.Owed

/-!
# The entry of the `WebAttested` directory child: what an accepted run of it establishes on the heap

`WebEntryFacts sponge H Q mem pre cfg ret v` is every check `webEntryM` makes, as a statement about the heap `mem`,
the carried `config` digest `cfg` and the returned cell `ret`, for the values `v : WebVals` the entry read
and computed. Its fields are in the entry's order:

1. the four chains from `cfg` down to the policy block (`webC`, whose sixth block is the child's own
   descriptor pin, header block `4`), with their blocks asked, and `2 ≤ t`;
2. the quorum call at `(n, t)` over the heap from the quorum base, and the pinned seat digests in the
   quorum's cells;
3. the lengths, the endpoint choice (`isGh`, `isBs` and what is selected by them), the small statement
   fields, the path of the endpoint's field, the constants, the handle's first and last byte;
4. the five preimages as pieces (`PiecesAt`), their paddings, the four sponge calls, and the statement's bytes
   as pieces of the digests and of the fields;
5. the record opening contract and actual calls to the tree, HTTP and JSON regions;
6. the challenge of `stmt`, the quoted hexadecimal value as pieces and region `30`'s contract, and the chain
   of the value's words;
7. the four sponge states of the identity, the one picked, and the name key;
8. the settled root `chain H [commitD50 H nameKey, commitD50 H stmt, identity]`, and that the carried
   `bound` is zero.

`webEntryM_bwp` proves it of the program, for any contract table that gives regions `1`, `2`, `19`, `24`,
`27`, `28`, `29`, `30` the contracts named; `webEntry_region` is the entry's region theorem for
`webContracts sponge H (webEntryC sponge H Q)`, and `directoryWebChild_facts` the statement for an accepted run of
the book.

What the facts mean for the name and the call is `Meaning.lean`.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node Canonical)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm ts12Perm50 strBytes d50Bytes dgBytes leBytesN
  clampOpenDomain commitD50 SegW framedSegs ts12Hash50M_bwp clampOpenDomainM_bwp absorbPermM_bwp)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.MlDsaBook (wd vs vs_length getD_vs cellsW bwp_cellsW bwp_sameL bwp_lowW below_nil Below.mono')
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## The values and the facts -/

/-- What the entry read and computed. -/
structure WebVals where
  /-- The 112 header words. -/
  x : Nat → Word
  /-- The first four words of `origin`. -/
  ow : Nat → Word
  /-- The six words of the path's one segment. -/
  pc : Nat → Word
  /-- Words `14 .. 17` of the response advice: record pointer, stream base, stream length, advice entries. -/
  loc : Nat → Word
  /-- `stmt` (words `0 .. 6`) and `tag` (`7 .. 13`). -/
  e : Nat → Word
  /-- The ten words of the value buffer. -/
  vw : Nat → Word
  /-- The 68 words of the identity's padded preimage. -/
  iw : List Word
  ghLow : Word
  bsLow : Word
  isGh : Word
  isBs : Word
  p1Off : Word
  p1Len : Word
  p2Len : Word
  hostSrc : Word
  hostOff : Word
  hostLen : Word
  reqLen : Word
  tplLen : Word
  srvLen : Word
  idnLen : Word
  rLo : Word
  tplPad : List PieceV
  srvPad : List PieceV
  idnPad : List PieceV
  tplDig : Word
  srvDig : Word
  acc0 : Dg
  s1 : List Word
  s2 : List Word
  s3 : List Word
  s4 : List Word
  ident : Dg
  nameKey : D50

/-- Header block `i`. -/
def WebVals.blk (v : WebVals) (i : Nat) : Dg := ⟨v.x (4 * i), v.x (4 * i + 1), v.x (4 * i + 2), v.x (4 * i + 3)⟩

/-- The registration statement. -/
def WebVals.stmt (v : WebVals) : D50 := ⟨v.e 0, v.e 1, v.e 2, v.e 3, v.e 4, v.e 5, v.e 6⟩

/-- The lookup tag. -/
def WebVals.tag (v : WebVals) : D50 := ⟨v.e 7, v.e 8, v.e 9, v.e 10, v.e 11, v.e 12, v.e 13⟩

/-- The bytes the challenge hashes: the label and the 50-byte statement, each behind its length. -/
def chalBytes (stmt : D50) : List UInt8 :=
  leBytesN 8 (BitVec.ofNat 64 (strBytes "solana-squared.web-challenge/v1").length) ++
    strBytes "solana-squared.web-challenge/v1" ++ (leBytesN 8 (BitVec.ofNat 64 50) ++ (d50Bytes stmt ++ []))

/-- Word `i` of the sponge state after as many blocks as `nb` says. -/
def pickW (nb : Word) (s1 s2 s3 s4 : List Word) (i : Nat) : Word :=
  if nb = 1#64 then s1.getD i 0#64 else if nb = 2#64 then s2.getD i 0#64
  else if nb = 3#64 then s3.getD i 0#64 else s4.getD i 0#64

/-- A sponge call's carried words: the zero state, `half = 0`, `has`, the output cell, base `0`. -/
def spongeCarry (out : Word) : List Word :=
  List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, out, 0#64]

/-- **What an accepted run of the entry establishes.** -/
structure WebEntryFacts (sponge : SpongeRel) (H : Comp) (Q : Asked) (mem : Heap) (pre cfg : Dg) (ret : Word)
    (v : WebVals) : Prop where
  hdr : ∀ i, i < 112 → v.x i = wd mem 0#64 i
  preZero : pre = Dg.zero
  -- 1
  cfgVal : cfg = chain H [v.blk 0, v.blk 1, v.blk 2, v.blk 3]
  cfgChain : ChainIn H Q Dg.zero [v.blk 0, v.blk 1, v.blk 2, v.blk 3]
  authVal : v.blk 0 = chain H [v.blk 5, v.blk 6]
  authChain : ChainIn H Q Dg.zero [v.blk 5, v.blk 6]
  webChain : ChainIn H Q Dg.zero [v.blk 12, v.blk 13, v.blk 14, v.blk 15, v.blk 16, v.blk 4]
  dirVal : v.blk 5 = chain H [v.blk 7, v.blk 8, v.blk 9, v.blk 10, v.blk 11,
    chain H [v.blk 12, v.blk 13, v.blk 14, v.blk 15, v.blk 16, v.blk 4]]
  dirChain : ChainIn H Q Dg.zero [v.blk 7, v.blk 8, v.blk 9, v.blk 10, v.blk 11,
    chain H [v.blk 12, v.blk 13, v.blk 14, v.blk 15, v.blk 16, v.blk 4]]
  tTwo : 2 ≤ (v.x 48).toNat
  -- 2
  qEven : (v.x 68).getLsbD 0 = false
  qSmall : extractField64 32 32 (v.x 68) = 0#64
  rEven : (v.x 69).getLsbD 0 = false
  rSmall : extractField64 32 32 (v.x 69) = 0#64
  quorum : ∃ r, ranAt sponge 1#64 mem (v.x 49) (v.x 48) [v.x 68] r
  pins : ∀ i, i < 16 → wd mem (v.x 68) (2 * 154 + i) =
    ((v.blk 13).words ++ ((v.blk 14).words ++ ((v.blk 15).words ++ (v.blk 16).words))).getD i 0#64
  -- 3
  lens : 1 ≤ (v.x 73).toNat ∧ (v.x 73).toNat ≤ 253 ∧ 1 ≤ (v.x 74).toNat ∧ (v.x 74).toNat ≤ 127
  owAt : ∀ i, i < 4 → v.ow i = wd mem 0#64 (2 * cOrigin + i)
  ghLow : v.ghLow.toNat = (v.ow 1).toNat % 2 ^ 16
  bsLow : v.bsLow.toNat = (v.ow 1).toNat % 2 ^ 32
  isGh : v.isGh = maskOf (decide (v.x 73 = 10#64)) &&&
    (maskOf (decide (v.ow 0 = strWord "github.c")) &&& maskOf (decide (v.ghLow = strWord "om")))
  isBs : v.isBs = maskOf (decide (v.x 73 = 12#64)) &&&
    (maskOf (decide (v.ow 0 = strWord "bsky.net")) &&& maskOf (decide (v.bsLow = strWord "work")))
  p1Off : v.p1Off = if v.isGh.getLsbD 0 then w64 oUsers else if v.isBs.getLsbD 0 then w64 oBsky else w64 oWell
  p1Len : v.p1Len = if v.isGh.getLsbD 0 then w64 kUsers.length
    else if v.isBs.getLsbD 0 then w64 kBsky.length else w64 kWell.length
  p2Len : v.p2Len = if (v.isGh ||| v.isBs).getLsbD 0 then 0#64 else w64 kJson.length
  hostSrc : v.hostSrc = if (v.isGh ||| v.isBs).getLsbD 0 then w64 cConst else w64 cOrigin
  hostOff : v.hostOff = if v.isGh.getLsbD 0 then w64 oGhHost else if v.isBs.getLsbD 0 then w64 oBsHost else 0#64
  hostLen : v.hostLen = if v.isGh.getLsbD 0 then w64 kGhHost.length
    else if v.isBs.getLsbD 0 then w64 kBsHost.length else v.x 73
  reqLen : v.reqLen = v.p1Len + v.x 74 + v.p2Len + v.hostLen + w64 (kGet.length + kHttp.length + kTail.length)
  tplLen : v.tplLen = v.reqLen + w64 (kTpl.length + 8)
  srvLen : v.srvLen = v.hostLen + w64 (kSrv.length + 33)
  idnLen : v.idnLen = v.x 73 + v.x 74 + w64 (kIdn.length + 8 + kWeb.length)
  time : (v.x 50).toNat ≤ (v.x 88).toNat ∧ (v.x 88).toNat ≤ (v.x 51).toNat
  rLo : v.rLo.toNat = v.reqLen.toNat % 2 ^ 8
  sReq : v.x 89 = ((v.reqLen >>> 8) <<< 16) ^^^ (v.rLo <<< 24)
  sHost : v.x 90 = v.hostLen
  sId : v.x 91 = v.x 73 + 4#64
  sBind : (v.x 96).toNat ≤ (v.x 49).toNat
  sSplit : (v.x 97).toNat ≤ 2 ∨ (v.x 97 - 5#64).toNat ≤ 1
  pcAt : ∀ i, i < 6 → v.pc i = wd mem (v.x 75) i
  pc0 : v.pc 0 = 1#64
  pc1 : v.pc 1 = if v.isGh.getLsbD 0 then 3#64 else if v.isBs.getLsbD 0 then 11#64 else 9#64
  pc2 : v.pc 2 = if v.isGh.getLsbD 0 then strWord "bio"
    else if v.isBs.getLsbD 0 then strWord "descript" else strWord "challeng"
  pc3 : v.pc 3 = if v.isGh.getLsbD 0 then 0#64 else if v.isBs.getLsbD 0 then strWord "ion" else strWord "e"
  pc4 : v.pc 4 = 0#64
  pc5 : v.pc 5 = 0#64
  consts : ∀ i, i < 2 * nConstCells → wd mem 0#64 (2 * cConst + i) = constWords.getD i 0#64
  hFirst : PiecesAt mem (w64 cHandle) 0#64 [⟨w64 cHandle, 0#64, 1#64, 2#64⟩]
  hLast : PiecesAt mem (w64 cHandle) (v.x 74 - 1#64) [⟨w64 cHandle, v.x 74 - 1#64, 1#64, 2#64⟩]
  -- 4
  tplBlocks : 1 ≤ (v.x 84).toNat ∧ (v.x 84).toNat ≤ 4 ∧ 136 * (v.x 84).toNat - 136 ≤ v.tplLen.toNat ∧
    v.tplLen.toNat < 136 * (v.x 84).toNat
  tplPad : v.tplPad = padPiecesV (w64 cConst) v.tplLen.toNat (v.x 84).toNat oPadK
  tplPieces : PiecesAt mem (v.x 80) 0#64
    ([⟨w64 cConst, w64 oTpl, w64 kTpl.length, 0#64⟩, ⟨44#64, 8#64, 4#64, 0#64⟩,
      ⟨w64 cConst, w64 oGet, w64 kGet.length, 0#64⟩, ⟨w64 cConst, v.p1Off, v.p1Len, 0#64⟩,
      ⟨w64 cHandle, 0#64, v.x 74, 0#64⟩, ⟨w64 cConst, w64 oJson, v.p2Len, 0#64⟩,
      ⟨w64 cConst, w64 oHttp, w64 kHttp.length, 0#64⟩, ⟨v.hostSrc, v.hostOff, v.hostLen, 0#64⟩,
      ⟨w64 cConst, w64 oTail, w64 kTail.length, 0#64⟩, ⟨w64 cConst, w64 oZero, 4#64, 0#64⟩] ++ v.tplPad)
  srvBlocks : 1 ≤ (v.x 85).toNat ∧ (v.x 85).toNat ≤ 4 ∧ 136 * (v.x 85).toNat - 136 ≤ v.srvLen.toNat ∧
    v.srvLen.toNat < 136 * (v.x 85).toNat
  srvPad : v.srvPad = padPiecesV (w64 cConst) v.srvLen.toNat (v.x 85).toNat oPadK
  srvPieces : PiecesAt mem (v.x 80 + 34#64) 0#64
    ([⟨w64 cConst, w64 oSrv, w64 kSrv.length, 0#64⟩, ⟨45#64, 0#64, 1#64, 0#64⟩,
      ⟨v.hostSrc, v.hostOff, v.hostLen, 0#64⟩, ⟨46#64, 0#64, 32#64, 0#64⟩] ++ v.srvPad)
  satsPieces : PiecesAt mem (v.x 80 + 60#64) 0#64
    [⟨w64 cConst, w64 oSats, w64 kSats.length, 0#64⟩, ⟨v.x 69 + v.x 72, 0#64, 32#64, 0#64⟩,
      ⟨w64 cConst, w64 oPadK, 1#64, 0#64⟩, ⟨w64 cConst, w64 oZero, 91#64, 0#64⟩,
      ⟨w64 cConst, w64 (oPadK + 2), 1#64, 0#64⟩]
  respPieces : PiecesAt mem (v.x 80 + 69#64) 0#64
    [⟨w64 cConst, w64 oResp, w64 kResp.length, 0#64⟩, ⟨v.x 68 + 128#64, 39#64, 32#64, 0#64⟩,
      ⟨35#64, 0#64, 4#64, 0#64⟩, ⟨50#64, 0#64, 32#64, 0#64⟩, ⟨w64 cConst, w64 oPadK, 1#64, 0#64⟩,
      ⟨w64 cConst, w64 oZero, 52#64, 0#64⟩, ⟨w64 cConst, w64 (oPadK + 2), 1#64, 0#64⟩]
  idnBlocks : 1 ≤ (v.x 86).toNat ∧ (v.x 86).toNat ≤ 4 ∧ 136 * (v.x 86).toNat - 136 ≤ v.idnLen.toNat ∧
    v.idnLen.toNat < 136 * (v.x 86).toNat
  idnPad : v.idnPad = padPiecesV (w64 cConst) v.idnLen.toNat (v.x 86).toNat oPadT
  idnPieces : PiecesAt mem (v.x 80 + 78#64) 0#64
    ([⟨w64 cConst, w64 oIdn, w64 kIdn.length, 0#64⟩, ⟨45#64, 8#64, 8#64, 0#64⟩,
      ⟨w64 cConst, w64 oWeb, w64 kWeb.length, 0#64⟩, ⟨w64 cOrigin, 0#64, v.x 73, 0#64⟩,
      ⟨w64 cHandle, 0#64, v.x 74, 1#64⟩] ++ v.idnPad)
  tplSponge : ∃ r, ranAt sponge 2#64 mem (v.x 80) (v.x 84) (spongeCarry (v.x 80 + 112#64)) r
  srvSponge : ∃ r, ranAt sponge 2#64 mem (v.x 80 + 34#64) (v.x 85) (spongeCarry (v.x 80 + 156#64)) r
  satsSponge : ∃ r, ranAt sponge 2#64 mem (v.x 80 + 60#64) 1#64 (spongeCarry (v.x 80 + 189#64)) r
  respSponge : ∃ r, ranAt sponge 2#64 mem (v.x 80 + 69#64) 1#64 (spongeCarry (v.x 80 + 200#64)) r
  tplDig : v.tplDig = (v.x 80 + 112#64) +
    ((((v.x 84 - 1#64) <<< 3) + ((v.x 84 - 1#64) <<< 1)) + (v.x 84 - 1#64))
  srvDig : v.srvDig = (v.x 80 + 156#64) +
    ((((v.x 85 - 1#64) <<< 3) + ((v.x 85 - 1#64) <<< 1)) + (v.x 85 - 1#64))
  stmA : PiecesAt mem (v.x 68 + 128#64) 103#64
    [⟨44#64, 0#64, 8#64, 0#64⟩, ⟨w64 cConst, w64 oGroup, 2#64, 0#64⟩, ⟨w64 cConst, w64 oSuite, 2#64, 0#64⟩,
      ⟨v.srvDig, 0#64, 32#64, 0#64⟩, ⟨v.tplDig, 0#64, 32#64, 0#64⟩]
  stmB : PiecesAt mem (v.x 68 + 128#64) 211#64 [⟨v.x 80 + 189#64, 0#64, 32#64, 0#64⟩]
  stmC : PiecesAt mem (v.x 68 + 128#64) 339#64
    [⟨w64 cConst, w64 oPadK, 1#64, 0#64⟩, ⟨48#64, 0#64, 1#64, 0#64⟩, ⟨48#64, 8#64, 1#64, 0#64⟩,
      ⟨24#64, 8#64, 1#64, 0#64⟩, ⟨24#64, 0#64, 1#64, 0#64⟩]
  stmD : PiecesAt mem (v.x 68 + 128#64) 376#64 [⟨v.x 80 + 200#64, 0#64, 32#64, 0#64⟩]
  -- 5
  record : ∃ r, recordRun H sponge mem (v.x 72) 0#64 [v.x 69] r
  count : 1 ≤ (v.x 70).toNat ∧ (v.x 70).toNat ≤ 65535
  locAt : ∀ i, i < 4 → v.loc i = wd mem (v.x 69 + v.x 72) (2 * 7 + i)
  tree : ∃ tr, ranAt sponge 24#64 mem (v.x 69 + v.loc 0) (v.x 70)
      [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr ∧
    (mem (mem (mem tr).2).1).1 = 0#64 ∧ recAt mem (mem tr).1 = v.blk 25
  acc0 : v.acc0 = H Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨66#64, 0#64, 0#64, 0#64⟩
  read : ∃ bs rj, ranAt sponge 27#64 mem 0#64 (v.loc 2) [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs ∧
    ranAt sponge 28#64 mem bs (v.loc 2)
      ([v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, v.x 75, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 1#64,
        10#64, 66#64] ++ (v.acc0.words ++ [0#64])) rj
  -- 6
  eAt : ∀ i, i < 16 → v.e i = wd mem 0#64 (2 * cStmt + i)
  chal : ∃ c : D50, c = ts12Perm50 keccakP12Perm 0x1F (chalBytes v.stmt) ∧ (⟨c.a, c.b, c.c, c.d⟩ : Dg) = v.blk 26
  vwAt : ∀ i, i < 10 → v.vw i = wd mem (v.x 81) i
  vw8 : (v.vw 8).toNat < 65536
  vw9 : v.vw 9 = 0#64
  quoteA : PiecesAt mem (v.x 81) 0#64 [⟨w64 cConst, w64 oQuote, 1#64, 0#64⟩]
  quoteB : PiecesAt mem (v.x 81) 65#64 [⟨w64 cConst, w64 oQuote, 1#64, 0#64⟩]
  hex : ∃ r, webHexC mem 32#64 0#64 [v.x 81, 52#64] r
  words : v.blk 19 = chainFrom H v.acc0
      [⟨v.vw 0, 0#64, 0#64, 0#64⟩, ⟨v.vw 1, 0#64, 0#64, 0#64⟩, ⟨v.vw 2, 0#64, 0#64, 0#64⟩,
        ⟨v.vw 3, 0#64, 0#64, 0#64⟩, ⟨v.vw 4, 0#64, 0#64, 0#64⟩, ⟨v.vw 5, 0#64, 0#64, 0#64⟩,
        ⟨v.vw 6, 0#64, 0#64, 0#64⟩, ⟨v.vw 7, 0#64, 0#64, 0#64⟩, ⟨v.vw 8, 0#64, 0#64, 0#64⟩] ∧
    ChainIn H Q v.acc0
      [⟨v.vw 0, 0#64, 0#64, 0#64⟩, ⟨v.vw 1, 0#64, 0#64, 0#64⟩, ⟨v.vw 2, 0#64, 0#64, 0#64⟩,
        ⟨v.vw 3, 0#64, 0#64, 0#64⟩, ⟨v.vw 4, 0#64, 0#64, 0#64⟩, ⟨v.vw 5, 0#64, 0#64, 0#64⟩,
        ⟨v.vw 6, 0#64, 0#64, 0#64⟩, ⟨v.vw 7, 0#64, 0#64, 0#64⟩, ⟨v.vw 8, 0#64, 0#64, 0#64⟩]
  -- 7
  iwAt : v.iw.length = 68 ∧ ∀ i, i < 68 → v.iw.getD i 0#64 = wd mem (v.x 80 + 78#64) i
  s1 : v.s1 = keccakP12Perm (List.zipWith (· ^^^ ·) (v.iw.take 17) ((List.replicate 25 0#64).take 17) ++
    (List.replicate 25 0#64).drop 17)
  s2 : v.s2 = keccakP12Perm (List.zipWith (· ^^^ ·) ((v.iw.drop 17).take 17) (v.s1.take 17) ++ v.s1.drop 17)
  s3 : v.s3 = keccakP12Perm (List.zipWith (· ^^^ ·) ((v.iw.drop 34).take 17) (v.s2.take 17) ++ v.s2.drop 17)
  s4 : v.s4 = keccakP12Perm (List.zipWith (· ^^^ ·) ((v.iw.drop 51).take 17) (v.s3.take 17) ++ v.s3.drop 17)
  ident : v.ident = ⟨pickW (v.x 86) v.s1 v.s2 v.s3 v.s4 0, pickW (v.x 86) v.s1 v.s2 v.s3 v.s4 1,
    pickW (v.x 86) v.s1 v.s2 v.s3 v.s4 2, pickW (v.x 86) v.s1 v.s2 v.s3 v.s4 3⟩
  nameKey : v.nameKey = clampOpenDomain (ts12Perm50 keccakP12Perm 0x1F
    (strBytes "DRGNAME/WEB/LOCATOR/v1" ++ (dgBytes v.ident ++ (d50Bytes v.tag ++ []))))
  -- 8
  settled : recAt mem (mem ret).1 = chain H [commitD50 H v.nameKey, commitD50 H v.stmt, v.ident]
  settledAsked : ChainIn H Q Dg.zero [commitD50 H v.nameKey, commitD50 H v.stmt, v.ident]
  nameAsked : Q ⟨v.nameKey.a, v.nameKey.b, v.nameKey.c, v.nameKey.d⟩ ⟨v.nameKey.e, v.nameKey.f, v.nameKey.g, 0#64⟩
  stmtAsked : Q ⟨v.stmt.a, v.stmt.b, v.stmt.c, v.stmt.d⟩ ⟨v.stmt.e, v.stmt.f, v.stmt.g, 0#64⟩

/-- The entry's contract: the facts hold for some values. -/
def webEntryC (sponge : SpongeRel) (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs ret =>
  ∃ v : WebVals, WebEntryFacts sponge H Q mem (dgAt cs 0) (dgAt cs 4) ret v

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
