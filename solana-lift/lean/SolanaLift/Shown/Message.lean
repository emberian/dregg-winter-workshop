-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Keys

/-!
# A Solana message, and the accounts it writes

What `dsig_solana_wire::claim_run` reads of a message (`Message`, `instruction`, `plan`), how the evidence of a transaction begins (`begin`), and the digest that the ledger keeps of an account
(`leaf`). A message that is not one for this ledger is refused by `gErr` and not by ending: that it is none may be what is shown (`Stuck`).
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def fShort := fBase + 8
def fMsg := fBase + 9
def fInstr := fBase + 10
def fWritten := fBase + 11
def fPlan := fBase + 12
def fContent := fBase + 13
def fLeaf := fBase + 14

/-- Lamports are fewer than this. -/
def limit_ : UInt64 := 0x4000000000000000
def maxWord : UInt64 := 0xffffffffffffffff

/-- Zero where the two keys are one. The word that takes more registers to reach is read first. -/
def keyDiff (a b : E) (oa ob : Nat := 0) : E :=
  let d (i : Nat) : E := if a.need < b.need then .bin .xor (w8 b (ob + 8 * i)) (w8 a (oa + 8 * i)) else .bin .xor (w8 a (oa + 8 * i)) (w8 b (ob + 8 * i))
  .bin .or (.bin .or (.bin .or (d 0) (d 1)) (d 2)) (d 3)
/-- Zero where the key is this constant. -/
def keyIs (a : E) (k : List UInt64) (o : Nat := 0) : E :=
  let d (i : Nat) : E := .bin .xor (w8 a (o + 8 * i)) (.lit (k.getD i 0))
  .bin .or (.bin .or (.bin .or (d 0) (d 1)) (d 2)) (d 3)
def keyOf (s : String) : List UInt64 := (List.range 4).map fun i => word (String.ofList ((s.toList.drop (8 * i)).take 8))

def systemKey : List UInt64 := [0, 0, 0, 0]
def bridgeKey : List UInt64 := keyOf "SolanaSquared bridge program v1."
def belowKey : List UInt64 := keyOf "SolanaSquared account gone below"
def budgetKey : List UInt64 := [0x321721e56f460603, 0xe79bc372baadecff, 0x6b12f7c5bbe58cbc, 0x000000403a9b432c]
/-- The precompiles: a message that pays for one's signatures has a fee that this does not know. -/
def precompiles : List (List UInt64) := [
  SealedQueue.ed25519Key, [0xf0cc50f020fcc604, 0xf58c9f1c21d78455, 0x1e6a16bb8547c19e, 0x0000002012e83028], [0xb571ea2fec0d9206, 0x03a92d744d8123b7, 0x565d79db5fe7831c, 0x000000208047758e]]

/-- Whether the key at `a` is a token program's: zero where it is. -/
def tokenDiff (a : E) (o : Nat := 0) (i : Nat) : E := keyIs a (Crossing.tokenKeys.getD i []) o

/-- A quotient or a remainder of two words of the heap, to a third. A divisor of zero ends the program. -/
def divOp (op : Bop) (out a b : Nat) : Stm := put out (.bin op (at_ a) (at_ b))

/-! ## Parts of a message -/

def v0 := g + 4096
/-- The message's place and length; its keys, how many, how many sign and are read alone, what it is for, where its instructions are and how many. -/
def mAt := v0
def mLen := v0 + 8
def mKeys := v0 + 16
def mN := v0 + 24
def mSign := v0 + 32
def mRoS := v0 + 40
def mRoU := v0 + 48
def mLife := v0 + 56
def mBody := v0 + 64
def mIxs := v0 + 72
def rVal := v0 + 80
def rB := v0 + 88
def rW := v0 + 96
/-- Of an instruction: where it is; its program's place, its accounts, its data and where the next is. -/
def xPos := v0 + 128
def xProg := v0 + 136
def xAcc := v0 + 144
def xNa := v0 + 152
def xDat := v0 + 160
def xNd := v0 + 168
def xNext := v0 + 176

def mKey (i : E) : E := at_ mKeys + .bin .lsh i 5
def nextByte (out : Nat) (r : List Step) : List Step := [.ask fails (lt (at_ gFrom) (at_ gEnd)), .run (put out (w1 (at_ gFrom))), .run (pass 1)] ++ r

/-- A length of one to three bytes, written the one way there is, to `rVal`. -/
def shortF : Stm := steps <| nextByte rVal [
  only (.mk .ge (at_ rVal) 0x80) <| .run (put rVal (.bin .and (at_ rVal) 0x7f)) :: nextByte rB [
    .ask fails (ne (at_ rB) 0), .run (put rVal (.bin .or (at_ rVal) (.bin .lsh (.bin .and (at_ rB) 0x7f) 7))),
    only (.mk .ge (at_ rB) 0x80) <| nextByte rB [
      .ask fails (ne (at_ rB) 0), .ask fails (le (at_ rB) 3), .run (put rVal (.bin .or (at_ rVal) (.bin .lsh (at_ rB) 14)))]]]

/-- The message of `mLen` bytes at `mAt`, in its parts. -/
def msgF : Stm :=
  let m := at_ mAt
  steps [
    .run (put gFrom m), .run (put gEnd (m + at_ mLen)), .ask fails (le 3 (at_ mLen)), .ask fails (lt (w1 m) 0x80),
    .run (put mSign (w1 m)), .run (put mRoS (w1 m 1)), .run (put mRoU (w1 m 2)), .run (pass 3),
    callF fShort, .run (put mN (at_ rVal)), .ask fails (le (at_ mN) 64), .ask fails (le (.bin .lsh (at_ mN) 5 + 32) left_),
    .run (put mKeys (at_ gFrom)), .run (put mLife (at_ mKeys + .bin .lsh (at_ mN) 5)), .run (put gFrom (at_ mLife + 32)),
    callF fShort, .run (put mIxs (at_ rVal)), .run (put mBody (at_ gFrom - m)),
    .ask fails (ne (at_ mSign) 0), .ask fails (lt (at_ mRoS) (at_ mSign)), .ask fails (le (at_ mSign + at_ mRoU) (at_ mN))]

/-- Whether the message writes the account at place `i`, as 1 or 0. -/
def writable (out : Nat) (i : E) : Stm := .all [
  put out 0, when (lt i (at_ mSign)) <| when (lt (i + at_ mRoS) (at_ mSign)) <| put out 1,
  .unless (lt i (at_ mSign)) <| when (lt (i + at_ mRoU) (at_ mN)) <| put out 1]

/-- The instruction at `xPos`. -/
def instrF : Stm := steps <| [
  .run (put gFrom (at_ mAt + at_ xPos)), .run (put gEnd (at_ mAt + at_ mLen))] ++ nextByte xProg [
  callF fShort, .run (put xNa (at_ rVal)), .ask fails (le (at_ xNa) left_), .run (put xAcc (at_ gFrom)), .run (pass (at_ xNa)),
  callF fShort, .run (put xNd (at_ rVal)), .ask fails (le (at_ xNd) left_), .run (put xDat (at_ gFrom)), .run (pass (at_ xNd)), .run (put xNext (at_ gFrom - at_ mAt))]

/-! ## What a message is to this ledger -/

/-- The places that are programs, a bit for each. -/
def pProgs := v0 + 192
def pCalls := v0 + 200
def pFee := v0 + 208
def pI := v0 + 216
def pJ := v0 + 224
def pPriced := v0 + 232
def pLimit := v0 + 240
def pHas := v0 + 248
def pImages := v0 + 256
def pA := v0 + 264
def pB := v0 + 272
def pC := v0 + 280
def pD := v0 + 288
def pMillion := v0 + 296
def pOk := v0 + 304

/-- A place, its key; whether the message writes an account there: any that is no program. And which of the ledger's programs the key is, `wIx` one more than its number or zero. -/
def wI := v0 + 320
def wK := v0 + 328
def wIs := v0 + 336
def wIx := v0 + 344

def programOf (k : E) : Stm := .all <| put wIx 0 :: (List.range maxPrograms).map fun i =>
  .unless (le (hd hPrograms) (lit i)) <| .unless (ne (keyDiff k claims 0 (hw (hProgram + 4 * i))) 0) <| put wIx (lit (i + 1))

def writtenF : Stm := .all [
  programOf (at_ wK), put wIs 1, .unless (eq (at_ wIx) 0) <| put wIs 0, when (eq (.bin .and (.bin .rsh (at_ pProgs) (at_ wI)) 1) 1) <| put wIs 0,
  when (eq (keyIs (at_ wK) systemKey) 0) <| put wIs 0, when (eq (keyIs (at_ wK) bridgeKey) 0) <| put wIs 0]
def written (i : E) : Stm := .all [put wI i, put wK (mKey i), .call fWritten]

/-- The parts of the message, the programs that it runs and its fee: `Message` and `plan`. `pCalls` of its accounts have legs. -/
def planF : Stm :=
  let k := mKey (at_ xProg)
  let lo (e : E) : E := .bin .and e (.lit 0xffffffff)
  steps [
    callF fMsg,
    -- It was written for this ledger, and each account is named once.
    .ask fails (eq (w8 (at_ mLife)) (hd hChain)), .ask fails (eq (w8 (at_ mLife) 8) (hd (hChain + 1))), .ask fails (eq (w8 (at_ mLife) 16) (hd (hChain + 2))),
    .run (put pI 1),
    only (lt 1 (at_ mN)) [rounds [
      .run (put pJ 0), rounds [.ask fails (ne (keyDiff (mKey (at_ pI)) (mKey (at_ pJ))) 0), .run (put pJ (at_ pJ + 1))] (lt (at_ pJ) (at_ pI)), .run (put pI (at_ pI + 1))] (lt (at_ pI) (at_ mN))],
    .run (put xPos (at_ mBody)), .run (put pProgs 0), .run (put pPriced 0), .run (put pHas 0), .run (put pI 0),
    only (ne (at_ mIxs) 0) [rounds [
      callF fInstr, .ask fails (lt (at_ xProg) (at_ mN)), .run (put pProgs (.bin .or (at_ pProgs) (.bin .lsh 1 (at_ xProg)))),
      .ask fails (ne (keyIs k (precompiles.getD 0 [])) 0), .ask fails (ne (keyIs k (precompiles.getD 1 [])) 0), .ask fails (ne (keyIs k (precompiles.getD 2 [])) 0),
      .ask fails (le (at_ xNa) 32), .run (put pJ 0),
      only (ne (at_ xNa) 0) [rounds [.ask fails (lt (w1 (at_ xAcc + at_ pJ)) (at_ mN)), .run (put pJ (at_ pJ + 1))] (lt (at_ pJ) (at_ xNa))],
      only (eq (keyIs k budgetKey) 0) [
        .run (put pOk 0),
        .run (when (eq (at_ xNd) 5) <| when (eq (w1 (at_ xDat)) 2) <| .all [
          put pOk 1, put pHas 1, put pLimit (w4 (at_ xDat) 1), .unless (le (at_ pLimit) 1400000) <| put pLimit 1400000]),
        .run (when (eq (at_ xNd) 9) <| when (eq (w1 (at_ xDat)) 3) <| put pOk 1 ++ put pPriced (w8 (at_ xDat) 1)),
        .ask fails (eq (at_ pOk) 1)],
      .run (put xPos (at_ xNext)), .run (put pI (at_ pI + 1))] (lt (at_ pI) (at_ mIxs))],
    .ask fails (eq (at_ xPos) (at_ mLen)),
    -- The price of a unit, in millionths, times the units: by halves, and divided so.
    .run (put pFee 0),
    only (ne (at_ pPriced) 0) [
      .ask fails (eq (at_ pHas) 1), .run (put pMillion 1000000), .run (put pA (.bin .rsh (at_ pPriced) 32 * at_ pLimit)), .run (divOp .div pB pA pMillion), .run (divOp .mod pA pA pMillion),
      .ask fails (le (at_ pB) (.lit 0xffffffff)), .run (put pA (.bin .lsh (at_ pA) 32 + lo (at_ pPriced) * at_ pLimit)), .run (divOp .div pC pA pMillion), .run (divOp .mod pD pA pMillion),
      .run (put pFee (.bin .lsh (at_ pB) 32)), .run (.unless (eq (at_ pD) 0) <| put pC (at_ pC + 1)), .ask fails (le (at_ pC) (.lit maxWord - at_ pFee)), .run (put pFee (at_ pFee + at_ pC))],
    .ask fails (le (at_ pFee) (.lit maxWord - at_ mSign * 5000)), .run (put pFee (at_ pFee + at_ mSign * 5000)),
    .run (put pI 0), .run (put pImages 0),
    .run (.loop (.all [written (at_ pI), put pImages (at_ pImages + at_ wIs), put pI (at_ pI + 1)]) (lt (at_ pI) (at_ mN))),
    .run (writable pOk 0), .ask fails (eq (at_ pOk) 1), .run (written 0), .run (.unless (eq (at_ pCalls) 0) <| put wIs 1), .ask fails (eq (at_ wIs) 1),
    .ask fails (le (at_ pImages) (at_ pCalls + lit maxImages))]

/-! ## The digest of an account -/

/-- How many bytes an account has that is the owner's at `nOwn`, one more; or zero, of an address where nothing is and of a shell. In the bridge's hands it is whose it was (`crossing::content`). -/
def nOwn := v0 + 352
def nDat := v0 + 360
def nLenv := v0 + 368
def nRes := v0 + 376
def sealedLen := 64

def contentF : Stm := .all [
  when (eq (keyIs (at_ nOwn) bridgeKey) 0) <| .unless (lt (at_ nLenv) (lit sealedLen)) <| put nOwn (at_ nDat + 32) ++ put nLenv (at_ nLenv - lit sealedLen),
  put nRes (at_ nLenv + 1), when (eq (keyIs (at_ nOwn) belowKey) 0) <| put nRes 0,
  when (eq (keyIs (at_ nOwn) systemKey) 0) <| when (eq (at_ nLenv) 0) <| put nRes 0]

/-- An account's words, its key; its digest in the ledger, at `eOut_`. -/
def eImg := v0 + 400
def eKey := v0 + 408
def eDat := v0 + 416
def eN := v0 + 424
def eTok := v0 + 432
def eHole := v0 + 440
def eOut_ := v0 + 448
def eBlk := v0 + 480
def eAsset := v0 + 512
def eMint := v0 + 520
def eMark := v0 + 528
def eGo := v0 + 536

/-- Word `i` of an account's. -/
def im (p : Nat) (i : Nat) : E := w8 (at_ p) (8 * i)
def setIm (p : Nat) (i : Nat) (v : E) : Stm := .st .b8 (at_ p) (8 * i) v

/-- What names a mint's tokens. -/
def assetOf (mint : E) : Stm := .all [chain0, link_ mint, linkW 2 0 0 0, put eAsset (at_ gChain)]
def block (a b c d : E) : Stm := .all [put eBlk a, put (eBlk + 8) b, put (eBlk + 16) c, put (eBlk + 24) d]

def leafF : Stm :=
  let d := at_ eDat
  let own : E := at_ eImg + lit (8 * iOwner)
  steps [
    .run (put eDat (mem + im eImg iAt)), .run (put eN (im eImg iLen)), .run (put eHole 0), .run (block 1 (im eImg iLamports) 0 0),
    .ask fails (lt (im eImg iLamports) (.lit limit_)),
    only (ne (im eImg iMark) 0) [
      .run (put eMark (im eImg iMark - 1)), .run (Crossing.marked (at_ eMark) own d (at_ eN))],
    only (eq (im eImg iMark) 0) [
      .run (put eTok 0), .run (.unless (ne (tokenDiff own 0 0) 0) <| put eTok 1), .run (.unless (ne (tokenDiff own 0 1) 0) <| put eTok 1),
      only (eq (at_ eTok) 1) [
        .run (put eGo 0),
        .run (when (eq (at_ eN) 82) <| .all [put eGo 1, assetOf (at_ eKey), put eHole 36, block 3 (im eImg iLamports) (at_ eAsset) (w8 d 36)]),
        only (eq (at_ eN) 165) [
          .ask fails (le (w4 d 72) 1), .ask fails (le (w4 d 109) 1), .ask fails (le (w4 d 129) 1), .run (put eGo 1),
          .run (.unless (eq (w1 d 108) 0) <| .unless (eq (w4 d 109) 1) <| .all [assetOf d, put eHole 64, block 2 (im eImg iLamports) (at_ eAsset) (w8 d 64)])],
        .ask fails (eq (at_ eGo) 1), .ask fails (lt (at_ (eBlk + 24)) (.lit limit_)),
        -- Lamports alone name no mint, and what names one is not zero.
        .run (.unless (eq (at_ eBlk) 1) <| when (eq (at_ (eBlk + 16)) 0) <| put eGo 0), .ask fails (eq (at_ eGo) 1)],
      .run (begin fAbsorb "solana-squared.account/v1"), .run (part fAbsorb own 32), .run (part fAbsorb (lit gZero) 1), .run (absorbWord fAbsorb (at_ eN)),
      .run (.unless (ne (at_ eHole) 0) <| absorb fAbsorb d (at_ eN)),
      .run (.unless (eq (at_ eHole) 0) <| .all [absorb fAbsorb d (at_ eHole), absorb fAbsorb (lit gZero) 8, absorb fAbsorb (d + at_ eHole + 8) (at_ eN - at_ eHole - 8)]),
      .run (finish fPermute)],
    .run (.all [copy 32 (lit eOut_) (lit lanes), chain0, link_ (at_ eKey), link_ (lit eOut_), link_ (lit eBlk), link_ (lit gZero), link_ (lit gZero), link_ (lit gZero), copy 32 (lit eOut_) (lit gChain)])]

/-! ## The evidence of a transaction begins -/

def bLenv := v0 + 544
def bSigned := v0 + 552
def bI := v0 + 560
def bCall := v0 + 568
def bImg := v0 + 576
def bPos := v0 + 584
def bP := v0 + 592
/-- Leg `j`, and account `j` that the message writes. There are no more than these. -/
def callAt (j : E) : E := hp hCall + .bin .and j 7 * lit (8 * callWords)
def imageAt (j : E) : E := hp hImage + .bin .and j 15 * lit (8 * imageWords)

/-- `begin`: the message is at the front of the memory and the accounts as they were are where their data goes. The data goes on at `gFrom`: the message's bytes (2), those of the accounts (4), the slot,
and for each account of a key with a leg its key, its commitment after and what it takes in. With `bSigned` its signers have signed it. -/
def beginF : Stm :=
  let h (o : Nat) : E := w8 (mem + at_ bPos) o
  let img (i : Nat) (v : E) : Stm := .st .b8 (at_ bP) (8 * i) v
  .all [
    must 800 (eq (hd hSolana) 1), has 801 14, put mAt mem, put mLen (w2 (at_ gFrom)), put bLenv (w4 (at_ gFrom) 2), setHd hSlot (w8 (at_ gFrom) 6), pass 14,
    must 802 (le (at_ mLen) (lit messageLen)), must 802 (le left_ (lit (72 * maxCalls))), put pCalls 0,
    .unless (eq left_ 0) <| .loop (.all [
      has 802 72, put bP (callAt (at_ pCalls)), copy 72 (at_ bP) (at_ gFrom), .st .b8 (at_ bP) 72 0, pass 72, put pCalls (at_ pCalls + 1)]) (ne left_ 0),
    setHd hCalls (at_ pCalls), .call fPlan, must 803 (eq (at_ gErr) 0), setHd hFee (at_ pFee), setHd hOrdered (1 - at_ bSigned),
    .unless (eq (at_ bSigned) 0) <| .all [
      put bI 0, .loop (.all [signedBy (mKey (at_ bI)) (at_ mAt) (at_ mLen), put bI (at_ bI + 1)]) (lt (at_ bI) (at_ mSign))],
    -- The legs are of the message's accounts, each once, in its order. Every other account that is no program is written.
    put bI 0, put bCall 0, put bImg 0, put bPos (lit messageLen + hd hStack + hd hHeap),
    .loop (.all [
      written (at_ bI),
      .unless (le (at_ pCalls) (at_ bCall)) <| .unless (ne (keyDiff (callAt (at_ bCall)) (at_ wK)) 0) <| put wIs 0 ++ put bCall (at_ bCall + 1),
      .unless (eq (at_ wIs) 0) <| .all [
        must 804 (lt (at_ bImg) (lit maxImages)), must 805 (le (at_ bPos + 72) memLen), must 806 (le (h 0) 1), must 807 (le (h 48) (h 56)), must 807 (eq (.bin .and (h 56) 7) 0),
        must 808 (le (h 56) (memLen - (at_ bPos + 72))),
        .unless (eq (h 0) 1) <| .all [must 809 (eq (h 8) 0), allZero 809 32 (mem + at_ bPos) 16, must 809 (eq (h 48) 0), must 809 (eq (h 64) 0)],
        put bP (imageAt (at_ bImg)), zero (8 * imageWords) (at_ bP), img iIndex (at_ bI), img iLamports (h 8), copy 32 (at_ bP) (mem + at_ bPos) (8 * iOwner) 16, img iAt (at_ bPos + 72), img iLen (h 48),
        img iCap (h 56), img iThere (h 0), img iMark (h 64), img (iWas + 1) (h 8),
        put nOwn (at_ bP + lit (8 * iOwner)), put nDat (mem + at_ bPos + 72), put nLenv (h 48), .call fContent, img iWas (at_ nRes),
        put bPos (at_ bPos + 72 + h 56), put bImg (at_ bImg + 1)],
      put bI (at_ bI + 1)]) (lt (at_ bI) (at_ mN)),
    -- `claim_run` takes a table behind the images, of the accounts that come up from a ledger inside, from `data` to `input`. Here there is none.
    must 810 (eq (at_ bCall) (at_ pCalls)), must 811 (eq (at_ bPos - (lit messageLen + hd hStack + hd hHeap)) (at_ bLenv)),
    setHd hMessage (at_ mLen), setHd hNext (at_ mBody), setHd hLeft (at_ mIxs), setHd hImages (at_ bImg), setHd hData (at_ bPos), setHd hInput (at_ bPos), setHd hAt 0,
    setHd hTrace 0, setHd hPhase (lit pBefore)]
def fBegin := fBase + 15

/-- Accounts: payer (signer), claims, instructions sysvar. Data: the signatures' instruction, or 255 where nobody signed it here, for an entry of the queue ordered it. -/
def begin_ : Stm := .all [
  opened, must 812 (eq (at_ countAt) 3), must 813 (lt 1 ixl), SealedQueue.isKey 814 (acct 2) aKey SealedQueue.instructionsKey, idle,
  put bSigned 1, when (eq (w1 ixd 1) 0xff) <| put bSigned 0, from_ 2, .call fBegin]

def messageParts : List Stm := [shortF, msgF, instrF, writtenF, planF, contentF, leafF, beginF]

end SolanaLift.Shown
