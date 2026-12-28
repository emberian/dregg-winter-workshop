-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Regions
import PanZk.Zkvm.PublicHttpsProgram
import PanZk.Zkvm.DirectoryEditChild.Preimage
import PanZk.Zkvm.FpPcsLinkSound

/-!
# The `WebAttested` directory child: its entry and its book

`directoryWebChildBook` (`ssq_directory_web_child`, a state book of `StateAbi ⟨4, 0⟩`, carrying `bound` and
`config` as the directory edit child does) is 31 regions:

* `0`, `directory_web_child` (`webEntryM`), written here;
* `1 .. 28`, `Sovereign.FulfilBook.publicHttpsSrcs 38` as the agent lane exports it
  (`PanZk.Zkvm.PublicHttpsProgram`): the pqtlsn quorum (`1 .. 18`, `2` its Keccak-f sponge), one direction's
  records (`19 .. 23`), the response record tree (`24 .. 26`), `http_head` (`27`) and `json_extract` (`28`,
  comparing with the digest in cells `38, 39`). None of them is defined, copied or changed here;
* `29`, `directory_web_bytes`, and `30`, `directory_web_hex` (`Regions.lean`).

The entry holds `origin` and `handle` as bytes in its own cells. Every byte string it hashes is a word array
in the arena that it checks piece by piece with region `29` (`piecesM`): against constant bytes
(`constBlob`), against `origin` and `handle`, against lengths it computed, and against the signed statement.

**How the public request is bound.** The request never enters the arena as TLS records. The 387 signed bytes
carry `template` at offset 126, which for one request without private ranges is
`Keccak-256("pqtlsn/request-template" ‖ be32 len ‖ request ‖ be32 0)` (`pqtlsn_wire::template`,
`digest::template_digest`). The agent book takes that digest from its pinned `PublicCall`. This entry
recomputes it: it lays the preimage with the request `GET path HTTP/1.1 … Connection: close … ` of
`(origin, handle)` in the arena, hashes it with region `2`, and requires the 32 bytes to be the statement's bytes `126 .. 158`.

What the entry does, in order (`webEntryM`):

1. opens `config = chain [authority, editPin, gatePin, studioPin]` (the directory account's, as the edit
   child and the leg open it), `authority = chain [dirAuthority, credShape]` and
   `dirAuthority = chain [top, home, treasury, lease, roster, webC]` with
   `webC = chain [⟨t, n, earliest, latest⟩, pin 0, pin 1, pin 2, pin 3, webPin]`, and requires `2 ≤ t`.
   `webPin` is the descriptor of this child's verifier: the leg opens the same chains down to it and
   compares it with the name the verifier returns, so a directory pins its web policy and the program that
   checks it in one block;
2. calls the quorum (`1`) on `(n, t)` and requires the pins in the quorum's cells to be the pinned ones;
3. requires of the statement's bytes: the time (inside the window), the group `0x11EC`, the suite `0x1303`,
   the engine `1`, a binding of at most `n`, a known split, `n` and `t`;
4. chooses the endpoint of `origin` and lays the request template's preimage, the server identifier's,
   the response secret's commitment's, the response records' commitment's and the web identity's;
   hashes the first four (Keccak-256, region `2`) and requires each digest in the statement;
5. opens the response records (`19`), their tree (`24`), reads the head (`27`) and the JSON value at the
   endpoint's field (`28`);
6. computes the challenge of `stmt`, requires the prover's 66-byte value to be the quoted lowercase
   hexadecimal of its first 32 bytes (`30`), and the digest of its words to be the one region `28` compared;
7. computes `nameKey = clamp(TurboSHAKE("DRGNAME/WEB/LOCATOR/v1" ‖ identity ‖ tag))` with
   `identity = TurboSHAKE("DRGNAME/WEB/IDENTITY/v1" ‖ le64 (4 + |origin|) ‖ "WEB:" ‖ origin ‖ handle)`;
8. settles `chain [commitD50 nameKey, commitD50 stmt, identity]`.

The carried `bound` words are required to be zero: a transcript is not of a place, and one run serves every
leg that needs this name, statement and identity (replay of a registration is stopped by the fee nullifier
in `stmt`).

`emit` writes `directory_web_child.semstate` after the checks the edit child's emitter makes and after
`FpPcsLink.relocatable` accepts both relocated books, which is what `FpPcsLink.relocate_sound` asks.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node)
open PanZk.Zkvm.MlDsaBook (cellsW sameL lowW)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (SegW strBytes framedSegs ts12Hash50M clampOpenDomainM
  commitD50M absorbPermM)

set_option autoImplicit false

/-! ## Two small pieces -/

/-- The constants, one wire each. -/
def constsM : List Word → SemM (List Wire)
  | [] => pure []
  | c :: cs => do
    let w ← constW c
    let r ← constsM cs
    pure (w :: r)

/-- Word `i` of the state after the first, second, third or fourth block, as `nb` is `1`, `2`, `3` or more. -/
def pickM (is1 is2 is3 : W .mask) (s1 s2 s3 s4 : List Wire) (zero : Wire) (i : Nat) : SemM Wire := do
  let a ← muxW is3 (s3.getD i zero) (s4.getD i zero)
  let b ← muxW is2 (s2.getD i zero) a
  muxW is1 (s1.getD i zero) b

/-! ## Region 0 -/

set_option maxRecDepth 8192 in
/-- The entry `directory_web_child`. Carried: `bound` (words `0 .. 3`) and `config` (`4 .. 7`).

Cells (two words each):
* `0 .. 55`, the header, 28 blocks of four words: `0` authority, `1` editPin, `2` gatePin, `3` studioPin,
  `4` webPin, `5` dirAuthority, `6` credShape, `7 .. 11` the other five blocks of `dirAuthority`, `12`
  `⟨t, n, earliest, latest⟩`, `13 .. 16` the pins, `17` `⟨qBase, rBase, respCount, treeOut⟩`, `18`
  `⟨respAdv, originLen, handleLen, pathPtr⟩`, `19` the value's word digest, `20` `⟨bufs, valBuf, 0, 0⟩`, `21`
  `⟨tplBlocks, srvBlocks, idnBlocks, 0⟩`, `22` `⟨time, be32 reqLen, hostLen, 4 + originLen⟩`, `23` the SHA-256
  of the server's key, `24` `⟨binding, split, 0, 0⟩`, `25` the record tree's root, `26` the challenge's
  first four words, `27` unused;
* `56 .. 63`: `stmt` (seven words) and `tag` (seven words);
* `64 .. 79` `origin`, `80 .. 87` `handle`, `88 .. 115` the constants;
* from `bufs`: the template preimage (34 cells), the server preimage (26), the secret commitment's (9), the
  record commitment's (9), the identity's (34), then the sponge outputs of the first four (44, 33, 11, 11);
* at `valBuf`, five cells: the 66 bytes of the quoted challenge, zero after them. -/
def webEntryM : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let four ← constW 4#64
  let hdr ← cellsW zero 0 56
  let x := fun (i : Nat) => hdr.getD i zero
  let block := fun (i : Nat) => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
  let z : DW := ⟨zero, zero, zero, zero⟩
  -- 1. The pinned configuration and the policy in it.
  let cfg ← chainM z [block 0, block 1, block 2, block 3]
  sameD cfg (dwAt 6)
  -- No place: a run is a fact about the configuration, the name key, the statement and the identity.
  sameD (dwAt 2) z
  let auth ← chainM z [block 5, block 6]
  sameD auth (block 0)
  let webC ← chainM z [block 12, block 13, block 14, block 15, block 16, block 4]
  let dirAuth ← chainM z [block 7, block 8, block 9, block 10, block 11, webC]
  sameD dirAuth (block 5)
  let t := x 48
  let n := x 49
  let earliest := x 50
  let latest := x 51
  requireLeW two t
  -- 2. The quorum, on the pinned seats.
  let qBase := x 68
  let rBase := x 69
  let respCount := x 70
  let treeOut := x 71
  let qOdd ← bit0W qBase
  trapWhenW qOdd
  requireZeroFieldW 32 32 qBase
  let rOdd ← bit0W rBase
  trapWhenW rOdd
  requireZeroFieldW 32 32 rBase
  let kq ← constW 1#64
  let _ ← callW kq n t [qBase]
  let stm ← addKW qBase 128#64
  let pinsAt ← cellsW qBase 154 8
  sameL pinsAt ((block 13).wires ++ ((block 14).wires ++ ((block 15).wires ++ (block 16).wires)))
  -- 3. Lengths, the endpoint of `origin`, and the words the statement's small fields are compared with.
  let respAdv := x 72
  let originLen := x 73
  let handleLen := x 74
  let pathPtr := x 75
  let bufs := x 80
  let valBuf := x 81
  let tplBlocks := x 84
  let srvBlocks := x 85
  let idnBlocks := x 86
  let sTime := x 88
  let sReq := x 89
  let sHost := x 90
  let sId := x 91
  let sBind := x 96
  let sSplit := x 97
  let c253 ← constW 253#64
  let c127 ← constW 127#64
  requireLeW one originLen
  requireLeW originLen c253
  requireLeW one handleLen
  requireLeW handleLen c127
  let ow ← cellsW zero cOrigin 2
  let c10 ← constW 10#64
  let c12 ← constW 12#64
  let gh0 ← constW (strWord "github.c")
  let gh1 ← constW (strWord "om")
  let bs0 ← constW (strWord "bsky.net")
  let bs1 ← constW (strWord "work")
  let ghLen ← originLen === c10
  let ghA ← (ow.getD 0 zero) === gh0
  let ghLow ← lowW 16 (ow.getD 1 zero)
  let ghB ← ghLow === gh1
  let ghAB ← ghA &&w ghB
  let isGh ← ghLen &&w ghAB
  let bsLen ← originLen === c12
  let bsA ← (ow.getD 0 zero) === bs0
  let bsLow ← lowW 32 (ow.getD 1 zero)
  let bsB ← bsLow === bs1
  let bsAB ← bsA &&w bsB
  let isBs ← bsLen &&w bsAB
  let named ← isGh ||w isBs
  let constP ← litW cConst
  let originP ← litW cOrigin
  let handleP ← litW cHandle
  let oUsersW ← litW oUsers
  let oBskyW ← litW oBsky
  let oWellW ← litW oWell
  let p1OffB ← muxW isBs oBskyW oWellW
  let p1Off ← muxW isGh oUsersW p1OffB
  let lUsers ← litW kUsers.length
  let lBsky ← litW kBsky.length
  let lWell ← litW kWell.length
  let p1LenB ← muxW isBs lBsky lWell
  let p1Len ← muxW isGh lUsers p1LenB
  let lJson ← litW kJson.length
  let p2Len ← muxW named zero lJson
  let hostSrc ← muxW named constP originP
  let oGhW ← litW oGhHost
  let oBsW ← litW oBsHost
  let hostOffB ← muxW isBs oBsW zero
  let hostOff ← muxW isGh oGhW hostOffB
  let lGh ← litW kGhHost.length
  let lBs ← litW kBsHost.length
  let hostLenB ← muxW isBs lBs originLen
  let hostLen ← muxW isGh lGh hostLenB
  let r1 ← p1Len +w handleLen
  let r2 ← r1 +w p2Len
  let r3 ← r2 +w hostLen
  let reqLen ← addKW r3 (BitVec.ofNat 64 (kGet.length + kHttp.length + kTail.length))
  let tplLen ← addKW reqLen (BitVec.ofNat 64 (kTpl.length + 8))
  let srvLen ← addKW hostLen (BitVec.ofNat 64 (kSrv.length + 33))
  let i1 ← originLen +w handleLen
  let idnLen ← addKW i1 (BitVec.ofNat 64 (kIdn.length + 8 + kWeb.length))
  requireLeW earliest sTime
  requireLeW sTime latest
  let rHi ← shrW reqLen 8
  let rLo ← lowW 8 reqLen
  let rHi16 ← shlW rHi 16
  let rLo24 ← shlW rLo 24
  let beW ← rHi16 ^w rLo24
  requireEqW sReq beW
  requireEqW sHost hostLen
  let idScope ← addKW originLen 4#64
  requireEqW sId idScope
  requireLeW sBind n
  let early ← sSplit <=w two
  let c5 ← constW 5#64
  let later ← sSplit -w c5
  let late ← later <=w one
  let known ← early ||w late
  requireW known
  -- The field of the endpoint, as the one path segment region 28 follows.
  let pc ← cellsW pathPtr 0 3
  requireEqW (pc.getD 0 zero) one
  let c3 ← constW 3#64
  let c11 ← constW 11#64
  let c9 ← constW 9#64
  let fLenB ← muxW isBs c11 c9
  let fLen ← muxW isGh c3 fLenB
  requireEqW (pc.getD 1 zero) fLen
  let fBio ← constW (strWord "bio")
  let fDes0 ← constW (strWord "descript")
  let fDes1 ← constW (strWord "ion")
  let fCha0 ← constW (strWord "challeng")
  let fCha1 ← constW (strWord "e")
  let f0B ← muxW isBs fDes0 fCha0
  let f0 ← muxW isGh fBio f0B
  let f1B ← muxW isBs fDes1 fCha1
  let f1 ← muxW isGh zero f1B
  sameL [pc.getD 2 zero, pc.getD 3 zero, pc.getD 4 zero, pc.getD 5 zero] [f0, f1, zero, zero]
  -- The constants.
  let cw ← cellsW zero cConst nConstCells
  let kws ← constsM constWords
  sameL cw kws
  -- The handle's bytes: `[a-z0-9._-]` (checked where the identity is laid), `[a-z0-9]` at both ends.
  let hLast ← handleLen -w one
  let _ ← piecesM handleP zero [⟨handleP, zero, one, two⟩]
  let _ ← piecesM handleP hLast [⟨handleP, hLast, one, two⟩]
  -- 4. The preimages.
  let tplBuf := bufs
  let srvBuf ← addKW bufs 34#64
  let satsBuf ← addKW bufs 60#64
  let respBuf ← addKW bufs 69#64
  let idnBuf ← addKW bufs 78#64
  let tplOut ← addKW bufs 112#64
  let srvOut ← addKW bufs 156#64
  let satsOut ← addKW bufs 189#64
  let respOut ← addKW bufs 200#64
  let c44 ← constW 44#64
  let c45 ← constW 45#64
  let c46 ← constW 46#64
  let c8 ← constW 8#64
  let c32 ← constW 32#64
  let oTplW ← litW oTpl
  let lTpl ← litW kTpl.length
  let oGetW ← litW oGet
  let lGet ← litW kGet.length
  let oJsonW ← litW oJson
  let oHttpW ← litW oHttp
  let lHttp ← litW kHttp.length
  let oTailW ← litW oTail
  let lTail ← litW kTail.length
  let oZeroW ← litW oZero
  let tplPad ← padPiecesM constP zero one two four tplLen tplBlocks oPadK
  let _ ← piecesM tplBuf zero
    (([⟨constP, oTplW, lTpl, zero⟩, ⟨c44, c8, four, zero⟩, ⟨constP, oGetW, lGet, zero⟩,
      ⟨constP, p1Off, p1Len, zero⟩, ⟨handleP, zero, handleLen, zero⟩, ⟨constP, oJsonW, p2Len, zero⟩,
      ⟨constP, oHttpW, lHttp, zero⟩, ⟨hostSrc, hostOff, hostLen, zero⟩, ⟨constP, oTailW, lTail, zero⟩,
      ⟨constP, oZeroW, four, zero⟩] : List PieceW) ++ tplPad)
  let oSrvW ← litW oSrv
  let lSrv ← litW kSrv.length
  let srvPad ← padPiecesM constP zero one two four srvLen srvBlocks oPadK
  let _ ← piecesM srvBuf zero
    (([⟨constP, oSrvW, lSrv, zero⟩, ⟨c45, zero, one, zero⟩, ⟨hostSrc, hostOff, hostLen, zero⟩,
      ⟨c46, zero, c32, zero⟩] : List PieceW) ++ srvPad)
  let respAdvAbs ← rBase +w respAdv
  let oSatsW ← litW oSats
  let lSats ← litW kSats.length
  let oPadKW ← litW oPadK
  let oPadKLast ← litW (oPadK + 2)
  let c91 ← constW 91#64
  let _ ← piecesM satsBuf zero
    [⟨constP, oSatsW, lSats, zero⟩, ⟨respAdvAbs, zero, c32, zero⟩, ⟨constP, oPadKW, one, zero⟩,
      ⟨constP, oZeroW, c91, zero⟩, ⟨constP, oPadKLast, one, zero⟩]
  let oRespW ← litW oResp
  let lResp ← litW kResp.length
  let c39 ← constW 39#64
  let c35 ← constW 35#64
  let c50 ← constW 50#64
  let c52 ← constW 52#64
  let _ ← piecesM respBuf zero
    [⟨constP, oRespW, lResp, zero⟩, ⟨stm, c39, c32, zero⟩, ⟨c35, zero, four, zero⟩, ⟨c50, zero, c32, zero⟩,
      ⟨constP, oPadKW, one, zero⟩, ⟨constP, oZeroW, c52, zero⟩, ⟨constP, oPadKLast, one, zero⟩]
  let oIdnW ← litW oIdn
  let lIdn ← litW kIdn.length
  let oWebW ← litW oWeb
  let lWeb ← litW kWeb.length
  let idnPad ← padPiecesM constP zero one two four idnLen idnBlocks oPadT
  let _ ← piecesM idnBuf zero
    (([⟨constP, oIdnW, lIdn, zero⟩, ⟨c45, c8, c8, zero⟩, ⟨constP, oWebW, lWeb, zero⟩,
      ⟨originP, zero, originLen, zero⟩, ⟨handleP, zero, handleLen, one⟩] : List PieceW) ++ idnPad)
  -- The four Keccak-256 digests, by the quorum's sponge over the whole arena (base 0).
  let ks ← constW 2#64
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let st0 := List.replicate 25 zero
  let _ ← callW ks tplBuf tplBlocks (st0 ++ [zero, yes, tplOut, zero])
  let _ ← callW ks srvBuf srvBlocks (st0 ++ [zero, yes, srvOut, zero])
  let _ ← callW ks satsBuf one (st0 ++ [zero, yes, satsOut, zero])
  let _ ← callW ks respBuf one (st0 ++ [zero, yes, respOut, zero])
  let tb ← tplBlocks -w one
  let tb8 ← shlW tb 3
  let tb2 ← shlW tb 1
  let tb10 ← tb8 +w tb2
  let tb11 ← tb10 +w tb
  let tplDig ← tplOut +w tb11
  let sb ← srvBlocks -w one
  let sb8 ← shlW sb 3
  let sb2 ← shlW sb 1
  let sb10 ← sb8 +w sb2
  let sb11 ← sb10 +w sb
  let srvDig ← srvOut +w sb11
  -- The statement's bytes (`stm` holds the 21 bytes of the signing context before them).
  let c103 ← constW 103#64
  let oGroupW ← litW oGroup
  let oSuiteW ← litW oSuite
  let _ ← piecesM stm c103
    [⟨c44, zero, c8, zero⟩, ⟨constP, oGroupW, two, zero⟩, ⟨constP, oSuiteW, two, zero⟩,
      ⟨srvDig, zero, c32, zero⟩, ⟨tplDig, zero, c32, zero⟩]
  let c211 ← constW 211#64
  let _ ← piecesM stm c211 [⟨satsOut, zero, c32, zero⟩]
  let c339 ← constW 339#64
  let c48 ← constW 48#64
  let c24 ← constW 24#64
  let _ ← piecesM stm c339
    [⟨constP, oPadKW, one, zero⟩, ⟨c48, zero, one, zero⟩, ⟨c48, c8, one, zero⟩, ⟨c24, c8, one, zero⟩,
      ⟨c24, zero, one, zero⟩]
  let c376 ← constW 376#64
  let _ ← piecesM stm c376 [⟨respOut, zero, c32, zero⟩]
  -- 5. The response: records, their tree, the head, the value.
  let kr ← constW 19#64
  let _ ← callW kr respAdv zero [rBase]
  let maxCount ← constW 65535#64
  requireLeW one respCount
  requireLeW respCount maxCount
  let loc ← cellsW respAdvAbs 7 2
  let recPtrAbs ← rBase +w (loc.getD 0 zero)
  let streamBase ← rBase +w (loc.getD 1 zero)
  let streamLen := loc.getD 2 zero
  let advAbs ← rBase +w (loc.getD 3 zero)
  let kt ← constW 24#64
  let treeRes ← callW kt recPtrAbs respCount [zero, zero, advAbs, respCount, treeOut]
  let tPair ← consReadW treeRes.toConsPtr
  let tTail ← consReadW tPair.2.toConsPtr
  let endRec ← consReadW tTail.1.toConsPtr
  requireEqW endRec.1 zero
  let merkleRoot ← readD tPair.1
  sameD merkleRoot (block 25)
  let kh ← constW 27#64
  let bodyStart ← callW kh zero streamLen [streamBase, zero, zero, zero, zero, zero, zero]
  let c66 ← constW 66#64
  let acc0 ← hashD z ⟨c66, zero, zero, zero⟩
  let kj ← constW 28#64
  let _ ← callW kj bodyStart streamLen
    ([streamBase, zero, zero, zero, zero, pathPtr, one, zero, zero, zero, zero, zero, zero, zero, one, c10,
      c66] ++ (acc0.wires ++ [zero]))
  -- 6. The challenge of `stmt`, and the value as the prover wrote it.
  let e ← cellsW zero cStmt 8
  let ev := fun (i : Nat) => e.getD i zero
  let stmtN : Node := ⟨⟨ev 0, ev 1, ev 2, ev 3⟩, ev 4, ev 5, ev 6⟩
  let tagN : Node := ⟨⟨ev 7, ev 8, ev 9, ev 10⟩, ev 11, ev 12, ev 13⟩
  let chal ← ts12Hash50M (framedSegs "solana-squared.web-challenge/v1" [(50, [.node stmtN])]) zero
  sameD chal.lo (block 26)
  let vw ← cellsW valBuf 0 5
  let c65536 ← constW 65536#64
  requireLtW (vw.getD 8 zero) c65536
  requireEqW (vw.getD 9 zero) zero
  let oQuoteW ← litW oQuote
  let c65 ← constW 65#64
  let _ ← piecesM valBuf zero [⟨constP, oQuoteW, one, zero⟩]
  let _ ← piecesM valBuf c65 [⟨constP, oQuoteW, one, zero⟩]
  let kx ← constW (BitVec.ofNat 64 ridHex)
  let _ ← callW kx c32 zero [valBuf, c52]
  let vb := fun (i : Nat) => (⟨vw.getD i zero, zero, zero, zero⟩ : DW)
  let wordsDg ← chainM acc0 [vb 0, vb 1, vb 2, vb 3, vb 4, vb 5, vb 6, vb 7, vb 8]
  sameD wordsDg (block 19)
  -- 7. The name key.
  let iw ← cellsW idnBuf 0 34
  let s1 ← absorbPermM (iw.take 17) st0
  let s2 ← absorbPermM ((iw.drop 17).take 17) s1
  let s3 ← absorbPermM ((iw.drop 34).take 17) s2
  let s4 ← absorbPermM ((iw.drop 51).take 17) s3
  let c3b ← constW 3#64
  let is1 ← idnBlocks === one
  let is2 ← idnBlocks === two
  let is3 ← idnBlocks === c3b
  let id0 ← pickM is1 is2 is3 s1 s2 s3 s4 zero 0
  let id1 ← pickM is1 is2 is3 s1 s2 s3 s4 zero 1
  let id2 ← pickM is1 is2 is3 s1 s2 s3 s4 zero 2
  let id3 ← pickM is1 is2 is3 s1 s2 s3 s4 zero 3
  let rawKey ← ts12Hash50M [.bytes (strBytes "DRGNAME/WEB/LOCATOR/v1"), .dw ⟨id0, id1, id2, id3⟩, .node tagN] zero
  let nameKey ← clampOpenDomainM rawKey
  -- 8. The settled root.
  let nameC ← commitD50M nameKey zero
  let stmtC ← commitD50M stmtN zero
  let settled ← chainM z [nameC, stmtC, ⟨id0, id1, id2, id3⟩]
  let rootPtr ← allocD settled
  let retCell ← consAllocW rootPtr.fromHashPtr zero
  pure retCell.fromConsPtr

/-! ## The book -/

def webEntrySrc : SemSrc := SemM.regionC ridEntry "directory_web_child" 1 8 webEntryM

/-- The 31 regions: the entry, the shared public-request regions `1 .. 28`, and the two byte regions. -/
def directoryWebChildBook : SemBook :=
  { name := "ssq_directory_web_child"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [webEntrySrc] ++
      (PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook.publicHttpsSrcs cWebWords ++ [webBytesSrc, webHexSrc]) }

#guard directoryWebChildBook.srcs.map SemSrc.regionId == List.range 31
#guard checkUniqueRegionIds directoryWebChildBook

/-- Write `directory_web_child.semstate`. Refuses a book whose costs, region numbers, chains or port widths
are not a state book's, and one whose relocated regions `FpPcsLink.relocatable` does not accept. -/
def emit (dir : String) : IO Unit := do
  let b := directoryWebChildBook
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == ridEntry) &&
      b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
    throw (IO.userError "invalid directory_web_child state book")
  unless PanZk.Zkvm.FpPcsLink.relocatable 1 PanZk.WitnessedCall.Quorum.book &&
      PanZk.Zkvm.FpPcsLink.relocatable 19 PanZk.WitnessedCall.RecordBook.recordBook do
    throw (IO.userError "directory_web_child: a relocated book is not one relocate_sound covers")
  IO.FS.writeBinFile s!"{dir}/directory_web_child.semstate" (encodeStateBook b ⟨4, 0⟩)

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
