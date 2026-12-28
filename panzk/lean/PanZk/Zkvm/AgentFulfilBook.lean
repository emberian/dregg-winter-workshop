-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsProgram
import PanZk.Zkvm.SovereignBook.Program
import PanZk.Zkvm.SolanaSquaredFold

/-!
# Public-request uncooperative HTTPS `Move::Fulfil` book for `ClosingBook` lane 18 (`StateAbi ⟨4, 17⟩`)

The fulfilment shape pairs with the ordinary sovereign agent shape.
The entry checks a committed public-call tag, public-only flag and signed template
digest. The constructor checks the request template itself. The VM does not
open that template. The record verifier runs in the response direction and
the witness layout has no field for the client traffic secret.

## Program layout (`30` regions, zero `.tread` table reads, one `firstHalf`)
| Regions | Role |
|---|---|
| `0` | `agent_fulfil_entry` (`StateAbi ⟨4, 17⟩`): opens `Terms`, `before`, `after`, `due` (`Way::Call`), `PublicCall` (with `public_only = 1` and `path` segments), computes `askContext` via Keccak-256, checks statement bindings, checks keeper payout `out[1]` and `tx` binding `[me, keeper]` |
| `1..18` | `FpPcsLink.relocate 1 Quorum.book`: `(t, N)` ML-DSA-87 `pqtlsn` quorum (`1 ≤ t ≤ N ≤ 4`, `2t > N`, distinct SHA3-256 pins, Keccak-256 `seat_keys`, `SharedRelayed` statement); region `2` (`sponge`) is reused for every Keccak-256 call in the book |
| `19..23` | `FpPcsLink.relocate 19 RecordBook.recordBook`: response-only (`arg1 = 0`, `SATS_0` only) TLS 1.3 HKDF-SHA256 + ChaCha20-Poly1305 AEAD decryption, `KeyUpdate`, and `close_notify` |
| `24..26` | `pqtlsn` response Merkle tree (`pqtlsn_tree`, `pqtlsn_record`, `pqtlsn_leaf`) over the exact same response record cells as `RecordBook`, using region `2` (`sponge`) |
| `27` | `http_head`: validates `HTTP/1.1 200 ` status line and headers, refuses `Transfer-Encoding`, enforces unique exact decimal `Content-Length` matching the decrypted response stream length |
| `28` | `json_extract`: scans the body to EOF with a persistent `consAllocW` stack, matches the pinned `PublicCall` path, and hashes `answer_words(value).take(T.words)` into `Letter.words` |
| `29` | `without`: removes the fulfilled `Due` from `before.dues` (`cOld 7` → `cNew 7`) |
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (cellsW sameL shiftL lowW powW)
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD hashD chainM muxD amountM)

set_option autoImplicit false

/-! ## Region IDs -/

def ridEntry : Nat := 0
def ridWithout : Nat := 29

/-! ## Fixed heap cells (cells `0..72` match `SovereignBook` verbatim!) -/

def cT (i : Nat) : Nat := 2 * i
def cTx : Nat := 14
def cAt : Nat := 16
def cMe : Nat := 18
def cInst : Nat := 20
def cOld (i : Nat) : Nat := 22 + 2 * i
def cNew (i : Nat) : Nat := 42 + 2 * i
def cArg : Nat := 62          -- [duesListPtr, duesLen, dueIdx, 0]
def cX (i : Nat) : Nat := 64 + 2 * i  -- Due.blocks (4 blocks)
def cSalt : Nat := 72         -- transaction salt
def cKeeper : Nat := 74       -- keeper narrow key (4 words)
/-- `PublicCall` blocks (6 blocks = 12 cells: `76..88`):
  0: `tagD 9 n t`
  1: `seat_keys` (4 words)
  2: `server_id` (4 words)
  3: `template` (4 words, public-only)
  4: `[group, 1 (public_only), pathLen, 0]`
  5: `path_dg` (4 words) -/
def cCall (i : Nat) : Nat := 76 + 2 * i
/-- `[quorumBase, recBase, respRecCount, respTreeOutBase]` -/
def cFulfil : Nat := 88
/-- `[pathPtr, valLen, respAdvLocal, 0]` -/
def cJsonArg : Nat := 90
/-- Fixed scratch buffers for entry Keccak-256 calls (cells `96..146`):
  * `cCtxBuf` (`96..113`, 17 cells = 34 words): 2-block padded `askPreimage`
  * `cCtxOut` (`113..135`, 22 cells = 2 × 11): 2-block sponge output (`askContext` at `124..126`)
  * `cSatsOut` (`135..146`, 11 cells): 1-block sponge output for `pqtlsn/sats`
  * `cRespOut` (`146..157`, 11 cells): 1-block sponge output for `pqtlsn/resp/v1` -/
def cCtxBuf : Nat := 96
def cCtxOut : Nat := 113
def cSatsOut : Nat := 135
def cRespOut : Nat := 146

def zD (zero : U) : DW := ⟨zero, zero, zero, zero⟩

def tagM (n : Nat) (a b : U) : SemM DW := do
  let t ← constW 0x2f5447412f515353#64
  let k ← lit n
  pure ⟨t, k, a, b⟩

def keepM : List Nat → SemM Unit
  | [] => pure ()
  | i :: l => do
    let n ← cellM (cNew i)
    let o ← cellM (cOld i)
    sameD n o
    keepM l

/-! ## Region 29 uses the ordinary agent book's payment removal loop. -/

def withoutProg := PanZk.Zkvm.SolanaSquared.Sovereign.Book.withoutProgAt ridWithout

/-! ## Region 0: `agent_fulfil_entry` (`StateAbi ⟨4, 17⟩`) -/

/-- Check the 34-word (2-block) `askPreimage` buffer at `cCtxBuf` matches
`Keccak256("solana-squared.agent-call/v1" ‖ wide(me) ‖ episode ‖ place ‖ wide(request) ‖ wide(keeper))`,
and hash it via relocated `Quorum.sponge` (region `2`, `count = 2`, `has = true`, `base = 0`). -/
def checkAskContext (me req kpr : DW) (ep pl : U) : SemM DW := do
  let zero ← lit 0
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let stop ← constW 0x8000000000000000#64
  let d0 ← constW 0x732d616e616c6f73#64
  let d1 ← constW 0x612e646572617571#64
  let d2 ← constW 0x6c61632d746e6567#64
  let d3 ← constW 0x0000000031762f6c#64
  let w3 ← d3 ^w (← shlW me.a 32)
  let w4 ← (← shrW me.a 32) ^w (← shlW me.b 32)
  let w5 ← (← shrW me.b 32) ^w (← shlW me.c 32)
  let w6 ← (← shrW me.c 32) ^w (← shlW me.d 32)
  let w7 ← shrW me.d 32
  let w9 ← shlW ep 48
  let w10 ← (← shrW ep 16) ^w (← shlW pl 48)
  let w11 ← (← shrW pl 16) ^w (← shlW req.a 48)
  let w12 ← (← shrW req.a 16) ^w (← shlW req.b 48)
  let w13 ← (← shrW req.b 16) ^w (← shlW req.c 48)
  let w14 ← (← shrW req.c 16) ^w (← shlW req.d 48)
  let w15 ← shrW req.d 16
  let w24 ← constW 0x0000000000010000#64
  let expected : List U :=
    [d0, d1, d2, w3, w4, w5, w6, w7, zero, w9, w10, w11, w12, w13, w14, w15, zero, zero,
     kpr.a, kpr.b, kpr.c, kpr.d, zero, zero, w24, zero, zero, zero, zero, zero, zero, zero, zero, stop]
  let bufPtr ← lit cCtxBuf
  let got ← cellsW bufPtr 0 17
  sameL got expected
  let ks ← lit ridSponge
  let two ← lit 2
  let outPtr ← lit cCtxOut
  let _ ← callW ks bufPtr two (List.replicate 25 zero ++ [zero, yes, outPtr, zero])
  let ctxDgPtr ← lit (cCtxOut + 11)
  readLinearD ctxDgPtr

/-- Each path segment is encoded canonically. Keys have at most 32 bytes
and zero padding. An array index fits the 32-bit stack field and carries
no key bytes. In particular, a key cannot wrap the five-bit byte selector. -/
def checkSegment (zero tag param : U) (key : DW) : SemM Unit := do
  let one ← lit 1
  let isKey ← tag === one
  let isIdx ← tag === (← lit 2)
  requireW (← isKey ||w isIdx)
  withGuard isIdx (do
    requireLeW param (← lit 0xffffffff)
    sameD key (zD zero))
  withGuard isKey (do
    requireLeW param (← lit 32)
    let whole ← shrW param 3
    let tail ← lowW 3 param
    let bound ← powW (← shlW tail 3) 0 6 one
    for j in [0:4] do
      let i ← lit j
      let word := key.wires.getD j zero
      withGuard (← i === whole) (requireLtW word bound)
      withGuard (← whole <w i) (requireEqW word zero))

/-- Hash `pathLen ≤ 8` `PathSeg` records at `pathPtr` (3 cells per segment: `(tag, param)`, `keyWords[0..3]`)
into `path_dg`. -/
def checkPathDigest (zero pathPtr pathLen : U) : SemM DW := do
  let z := zD zero
  let mut acc := z
  for j in [0:8] do
    let inRange ← (← lit j) <w pathLen
    let segPtr ← addKW pathPtr (BitVec.ofNat 64 (3 * j))
    let head ← withGuard inRange (consReadW segPtr.toConsPtr)
    let keyPtr ← addKW segPtr 1#64
    let keyW ← withGuard inRange (readLinearD keyPtr)
    withGuard inRange (checkSegment zero head.1 head.2 keyW)
    let segDg ← withGuard inRange (chainM z [⟨head.1, head.2, zero, zero⟩, keyW])
    let nextAcc ← withGuard inRange (hashD acc segDg)
    acc ← muxD inRange nextAcc acc
  pure acc

/-- Region `0` (`agent_fulfil_entry`, `StateAbi ⟨4, 17⟩`): public-request fulfilment program. -/
def entryProg : SemM U := do
  let pre : DW := dwAt 2
  let terms : DW := dwAt 6
  let zero ← lit 0
  let one ← lit 1
  let three ← lit 3
  let z := zD zero

  -- 1. Open Terms (7 blocks), Agent before (10 blocks), Agent after (10 blocks)
  let t0 ← cellM (cT 0)
  let t1 ← cellM (cT 1)
  let t2 ← cellM (cT 2)
  let t3 ← cellM (cT 3)
  let t4 ← cellM (cT 4)
  let t5 ← cellM (cT 5)
  let t6 ← cellM (cT 6)
  let tt ← tagM 4 zero zero
  let td ← chainM z [tt, t0, t1, t2, t3, t4, t5, t6]
  sameD td terms
  let ta ← tagM 3 zero zero
  let o0 ← cellM (cOld 0)
  let o1 ← cellM (cOld 1)
  let o2 ← cellM (cOld 2)
  let o3 ← cellM (cOld 3)
  let o4 ← cellM (cOld 4)
  let o5 ← cellM (cOld 5)
  let o6 ← cellM (cOld 6)
  let o7 ← cellM (cOld 7)
  let o8 ← cellM (cOld 8)
  let o9 ← cellM (cOld 9)
  let od ← chainM z [ta, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
  sameD od pre
  let n0 ← cellM (cNew 0)
  let n1 ← cellM (cNew 1)
  let n2 ← cellM (cNew 2)
  let n3 ← cellM (cNew 3)
  let n4 ← cellM (cNew 4)
  let n5 ← cellM (cNew 5)
  let n6 ← cellM (cNew 6)
  let n7 ← cellM (cNew 7)
  let n8 ← cellM (cNew 8)
  let n9 ← cellM (cNew 9)
  let nd ← chainM z [ta, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9]

  let at_ ← cellM cAt
  amountM at_.b
  let moveTag ← lit 9
  requireEqW at_.c moveTag
  let tx ← cellM cTx
  let me ← cellM cMe
  let inst ← cellM cInst
  let keeper ← cellM cKeeper

  -- 2. Open Due (`Way::Call(ask)`) and remove it from `before.dues` via `without` (region 29)
  let x0 ← cellM (cX 0)
  let reqNar ← cellM (cX 1)
  let reqHi ← cellM (cX 2)
  let x3 ← cellM (cX 3)
  requireEqW x0.a three
  sameD reqHi z
  requireEqW x3.c one
  requireEqW x3.d zero
  let dueDg ← chainM z [x0, reqNar, reqHi, x3]
  let arg ← cellM cArg
  requireEqW o1.c arg.b
  requireLtW arg.c arg.b
  let kw ← lit ridWithout
  let _ ← callW kw arg.a arg.b ([arg.c] ++ (z.wires ++ (z.wires ++ dueDg.wires)))

  -- 3. Check inbox room, fee = min(T.least, due.lamports), gain = -(due.lamports - fee), tx = [me, keeper]
  requireLtW o1.a t1.b
  let leastLt ← t0.a <w x0.b
  let fee ← muxW leastLt t0.a x0.b
  let payout ← x0.b -w fee
  let gain ← zero -w payout
  requireEqW at_.d gain
  let inboxCnt ← o1.a +w one
  let inboxFees ← o1.b +w fee
  let duesCnt ← o1.c -w one
  amountM fee
  amountM inboxFees
  sameD n1 ⟨inboxCnt, inboxFees, duesCnt, o1.d⟩
  keepM [0, 2, 3, 4, 6, 8, 9]
  let salt ← cellM cSalt
  let txHead ← hashD salt z
  let expectedTx ← chainM z [txHead, me, keeper]
  sameD tx expectedTx
  -- Enforce `me ≠ keeper` (matching `Move::asks` `touched.count(me) == 1`)
  let diffA ← neZeroW (← me.a ^w keeper.a)
  let diffB ← neZeroW (← me.b ^w keeper.b)
  let diffC ← neZeroW (← me.c ^w keeper.c)
  let diffD ← neZeroW (← me.d ^w keeper.d)
  let diffLo ← diffA ||w diffB
  let diffHi ← diffC ||w diffD
  let diffAll ← diffLo ||w diffHi
  requireW diffAll

  -- 4. Open `PublicCall` from `due.to` (`reqNar`) — requires `tagD 9 n t` and `public_only = 1`!
  let cc0 ← cellM (cCall 0)
  let ccSeatKeys ← cellM (cCall 1)
  let ccServerId ← cellM (cCall 2)
  let ccTemplate ← cellM (cCall 3)
  let ccMeta ← cellM (cCall 4)       -- [group, 1 (public_only), pathLen, 0]
  let ccPathDg ← cellM (cCall 5)
  let seatsN := cc0.c
  let threshT := cc0.d
  let expectedTag9 ← tagM 9 seatsN threshT
  sameD cc0 expectedTag9
  requireEqW ccMeta.b one            -- the committed flag must be public
  requireLeW one ccMeta.c
  requireLeW ccMeta.c (← lit 8)
  requireEqW ccMeta.d zero
  let pubCallDg ← chainM z [cc0, ccSeatKeys, ccServerId, ccTemplate, ccMeta, ccPathDg]
  sameD pubCallDg reqNar

  -- 5. Verify path segments at `pathPtr` hash to `ccPathDg`
  let jsonArg ← cellM cJsonArg       -- [pathPtr, valLen, respAdvLocal, 0]
  let pathDg ← checkPathDigest zero jsonArg.a ccMeta.c
  sameD pathDg ccPathDg

  -- 6. Verify `(t, N)` ML-DSA-87 quorum via relocated `Quorum.book` (region 1)
  let ful ← cellM cFulfil            -- [quorumBase, recBase, respRecCount, respTreeOutBase]
  let qBase := ful.a
  let rBase := ful.b
  let respCount := ful.c
  let treeOutBase := ful.d
  trapWhenW (← bit0W qBase)
  requireZeroFieldW 32 32 qBase
  trapWhenW (← bit0W rBase)
  requireZeroFieldW 32 32 rBase
  let kq ← lit ridQuorum
  let _ ← callW kq seatsN threshT [qBase]

  -- 7. Read signed 387-byte statement from `qBase + 128` and check EVERY pinned field + `askContext`!
  let m ← cellsW qBase 128 26
  let askCtx ← checkAskContext me reqNar keeper x3.a x3.b
  sameL askCtx.wires (← stmtField m 50)       -- context
  -- group (stmt[90..92] -> m[111..113]: top byte of m[13] + low byte of m[14])
  let gLo ← shrW (m.getD 13 zero) 56
  let gHi ← shlW (← lowW 8 (m.getD 14 zero)) 8
  let stmtGroup ← gLo ^w gHi
  requireEqW stmtGroup ccMeta.a
  sameL ccServerId.wires (← stmtField m 94)   -- server_id
  sameL ccTemplate.wires (← stmtField m 126)  -- template (public-only!)
  sameL ccSeatKeys.wires (← stmtField m 254)  -- seat_keys

  -- 8. Verify `SATS_0` commitment + response-only TLS 1.3 decryption via relocated `RecordBook` (region 19, `arg1 = 0` ONLY!)
  --    Only the server traffic secret is used in this call.
  let respAdvAbs ← rBase +w jsonArg.c
  let sats ← cellsW respAdvAbs 0 2
  let satsOutPtr ← lit cSatsOut
  let satsCommit ← keccak1 satsOutPtr "pqtlsn/sats" (full sats)
  sameL satsCommit.wires (← stmtField m 190)  -- sats_commit
  let kr ← lit ridRecord
  let _ ← callW kr jsonArg.c zero [rBase]     -- arg1 = 0 (Direction::Response ONLY!)

  -- 9. Verify `pqtlsn` response record Merkle tree (`resp_commit`) over the EXACT same response record cells!
  let maxCount ← lit 65535
  requireLeW one respCount
  requireLeW respCount maxCount
  let loc ← cellsW respAdvAbs 7 2             -- [recPtrLocal, baseLocal, streamLen, advLocal]
  let recPtrAbs ← rBase +w (loc.getD 0 zero)
  let streamBaseAbs ← rBase +w (loc.getD 1 zero)
  let streamLen := loc.getD 2 zero
  let advAbs ← rBase +w (loc.getD 3 zero)
  let kt ← lit ridTree
  let treeRes ← callW kt recPtrAbs respCount [zero, zero, advAbs, respCount, treeOutBase]
  let tPair ← consReadW treeRes.toConsPtr
  let tTail ← consReadW tPair.2.toConsPtr
  let endRec ← consReadW tTail.1.toConsPtr
  requireEqW endRec.1 zero
  let merkleRoot ← readD tPair.1
  let sid ← stmtField m 18
  let respOutPtr ← lit cRespOut
  let respCommit ← keccak1 respOutPtr "pqtlsn/resp/v1" (full sid ++ [(32, respCount)] ++ full merkleRoot.wires)
  sameL respCommit.wires (← stmtField m 355)  -- resp_commit

  -- 10. Validate HTTP/1.1 200 OK + Content-Length (`http_head`, region 27) and extract JSON path (`json_extract`, region 28)
  let kh ← lit ridHttpHead
  let bodyStart ← callW kh zero streamLen [streamBaseAbs, zero, zero, zero, zero, zero, zero]
  -- Initialize `wordsAcc`: if `T.words > 0`, first word is `valLen` (matching `call::answer_words`)!
  let hasWords ← neZeroW t1.c
  let firstAcc ← withGuard hasWords (hashD z ⟨jsonArg.b, zero, zero, zero⟩)
  let initAcc ← muxD hasWords firstAcc z
  let initEmitted ← muxW hasWords one zero
  let kj ← lit ridJsonExtract
  let _ ← callW kj bodyStart streamLen
    ([streamBaseAbs, zero, zero, zero, zero, jsonArg.a, ccMeta.c,
      zero, zero, zero, zero, zero, zero, zero, initEmitted, t1.c, jsonArg.b] ++ initAcc.wires ++ [zero])

  -- 11. Build answer `Letter { sender: due.to, words: cWordsDg, fee }` and check `new.inbox`!
  let wordsDg ← cellM cWordsDg
  let letterDg ← chainM z [reqNar, ⟨zero, zero, zero, fee⟩, wordsDg]
  let newInbox ← hashD o5 letterDg
  sameD n5 newInbox

  -- 12. Return `StateAbi ⟨4, 17⟩` `(post_ptr, [9, gain, 0, tx[4], nonce, slot, me[4], inst[4]])`
  let post ← allocD nd
  let l16 ← consAllocW inst.d zero
  let l15 ← consAllocW inst.c l16.fromConsPtr
  let l14 ← consAllocW inst.b l15.fromConsPtr
  let l13 ← consAllocW inst.a l14.fromConsPtr
  let l12 ← consAllocW me.d l13.fromConsPtr
  let l11 ← consAllocW me.c l12.fromConsPtr
  let l10 ← consAllocW me.b l11.fromConsPtr
  let l9 ← consAllocW me.a l10.fromConsPtr
  let l8 ← consAllocW at_.b l9.fromConsPtr
  let l7 ← consAllocW at_.a l8.fromConsPtr
  let l6 ← consAllocW tx.d l7.fromConsPtr
  let l5 ← consAllocW tx.c l6.fromConsPtr
  let l4 ← consAllocW tx.b l5.fromConsPtr
  let l3 ← consAllocW tx.a l4.fromConsPtr
  let l2 ← consAllocW zero l3.fromConsPtr
  let l1 ← consAllocW at_.d l2.fromConsPtr
  let l0 ← consAllocW at_.c l1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr l0.fromConsPtr
  pure ret.fromConsPtr

/-! ## The 30-region `StateAbi ⟨4, 17⟩` book and shared 28-region `publicHttpsSrcs` -/

def abi : StateAbi := ⟨4, 17⟩

def book : SemBook where
  name := "solana_squared_agent_fulfil"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs :=
    [SemM.regionC ridEntry "agent_fulfil_entry" 1 8 entryProg] ++
    publicHttpsSrcs cWordsDg ++
    [SemM.regionC ridWithout "agent_fulfil_without" 1 13 withoutProg]

#guard book.srcs.map SemSrc.regionId == List.range 30

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
