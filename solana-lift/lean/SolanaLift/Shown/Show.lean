-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Machine
import SolanaLift.Vault.Escape

/-!
# A transaction shown, and an entry of the queue that does not run

`CLAIMS_PROGRAM` hashes a sealed program, `CLAIMS_GO` carries a message on, and `CLAIMS_STUCK` and `CLAIMS_OPENED` show that an entry of the queue does not stay in the ledger
(`dsig_solana_wire::claim_run::stuck`, Lean `stuckOf`): its message is none for this ledger, or an account that it writes belongs to a verifier key, or it ran before, or it is carried out on the accounts that paths open
under the state's root and stops. A whole account goes back if its place is taken
or this instance has no Solana runtime.
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## A sealed account -/

/-- The account of a sealed key or program, in words of its data: its name, digest, phase and length (`wire::VK_*`). The words of what is sealed start at a multiple of eight. -/
def vkTag : UInt64 := word "WPRGVK01"
def vkDigest := 40
def vkPhase := 72
def vkTotal := 76
def vkHeader := 84
def vkWords := 88

/-- The program that is sealed in the account at `a`, in its parts: `Prog::read`. -/
def sealedProgram (a : E) : Stm :=
  let w (i : Nat) : E := w8 (at_ pgAt) (8 * i)
  .all [
    owned 840 a, must 841 (.mk .ge (w8 a aLen) (lit (vkWords + 72))), must 842 (eq (w8 a aData) (.lit vkTag)), must 842 (eq (w1 a (aData + vkPhase)) 1),
    put pgAt (a + lit (aData + vkWords)), put pgN (w4 a (aData + vkTotal)), must 843 (le 76 (at_ pgN)), must 843 (le (at_ pgN + lit vkHeader) (w8 a aLen)),
    -- How many words follow the head.
    put pgRoN (.bin .rsh (at_ pgN - 4) 3 - 9),
    must 844 (eq (w 0) (.lit programTag)), need 844 [eq (w 5) 0, eq (w 5) 1, eq (w 5) 3], must 844 (ne (w 7) 0), must 844 (le (w 7) (at_ pgRoN)), must 844 (lt (w 6) (w 7)),
    must 844 (le (w 8) (.lit 0xffffffff)), must 844 (eq (.bin .rsh (w 8 + 7) 3) (at_ pgRoN - w 7)),
    put pgVer (w 5), put pgEntry (w 6), put pgN (w 7), put pgCode (at_ pgAt + 72), put pgRo (at_ pgCode + .bin .lsh (w 7) 3), put pgRoN (w 8)]

/-- The words of a record of a program, and of what is hashed: the front, the code, the length of the data and the data. -/
def y0 := g + 7700
def yRec := y0
def yFront := y0 + 8
def yFrom := y0 + 128
def yTo := y0 + 136
def yTotal := y0 + 144
def yLeft := y0 + 152
def yRo := y0 + 160
def yX := y0 + 168
def yDiv := y0 + 176
def frontLen := 105

/-- The word at `x` is raised to the one at `y`, or lowered. -/
def raise (x y : Nat) : Stm := .unless (.mk .ge (at_ x) (at_ y)) <| put x (at_ y)
def lower (x y : Nat) : Stm := .unless (le (at_ x) (at_ y)) <| put x (at_ y)
/-- Of the `n` bytes at `a` that begin at byte `start` of a message, those that are in this block: from `yX` to the end of the block, or of the bytes. -/
def ofBlock (start a n : E) : Stm := .all [
  put yX start, raise yX yFrom, put sLeft (start + n), lower sLeft yTo, raise sLeft yX, put sLeft (at_ sLeft - at_ yX), put sFrom (a + (at_ yX - start)), .call fAbsorb]

/-- Hash a sealed program for so many units. Accounts: payer (signer), the sealed program, its record, System program. Data: the units. -/
def program : Stm :=
  let r := at_ yRec
  let s := acct 1
  let code : E := .bin .lsh (at_ pgN) 3
  .all [
    must 850 (eq (at_ countAt) 4), must 851 (eq ixl 5), isSystem 852 (acct 3), sealedProgram s, put yRec (acct 2),
    put yX (keyDiff r pid aOwner 0),
    .unless (eq (at_ yX) 0) <| .all [
      putName 0 "SSQPRGRC", create (acct 0) r [(lit (nameAt 0), 8), (s + lit (aData + vkDigest), 32)] (lit recordLen),
      .st .b8 r (hw 0) (.lit recordTag), copy 32 r s (hw rcSealed) (aData + vkDigest), copy 32 r (at_ pgAt) (hw rcKey) 8],
    owned 853 r, must 854 (eq (w8 r aLen) (lit recordLen)), must 855 (eq (w8 r (hw 0)) (.lit recordTag)), same 856 32 r s (hw rcSealed) (aData + vkDigest), same 857 32 r (at_ pgAt) (hw rcKey) 8,
    .unless (eq (w8 r (hw rcDone)) 1) <| .all [
      -- The front: the label, the key, the version and the entry, and how long the code is, each after its length.
      put yFront 25, putText (yFront + 8) "solana-squared.program/v1", .st .b8 (lit yFront) 33 32, copy 32 (lit yFront) (at_ pgAt) 41 8, .st .b8 (lit yFront) 73 16, .st .b8 (lit yFront) 81 (at_ pgVer),
      .st .b8 (lit yFront) 89 (at_ pgEntry), .st .b8 (lit yFront) 97 code, put yRo (at_ pgRoN), put yTotal (lit (frontLen + 8) + code + at_ pgRoN),
      copy 200 (lit lanes) r 0 (hw rcState), put yLeft (w4 ixd 1), put yDiv (lit prBlock), divOp .div yLeft yLeft yDiv, put yTo (w8 r (hw rcAt)),
      .unless (eq (at_ yLeft) 0) <| .loop (.all [
        put sPos 0, put yFrom (at_ yTo), put yTo (at_ yTo + 136), lower yTo yTotal,
        ofBlock 0 (lit yFront) (lit frontLen), ofBlock (lit frontLen) (at_ pgCode) code, ofBlock (lit frontLen + code) (lit yRo) 8, ofBlock (lit (frontLen + 8) + code) (at_ pgRo) (at_ pgRoN),
        put yLeft (at_ yLeft - 1),
        .unless (eq (at_ yTo - at_ yFrom) 136) <| .all [
          finish fPermute, zero 56 r (hw rcDigest), copy 50 r (lit lanes) (hw rcDigest), .st .b8 r (hw rcDone) 1, put yLeft 0]]) (ne (at_ yLeft) 0),
      .st .b8 r (hw rcAt) (at_ yTo), .unless (eq (w8 r (hw rcDone)) 1) <| copy 200 r (lit lanes) (hw rcState)]]

/-! ## A message goes on -/

/-- The statement about the call in question (Lean `stuckOf`), and nothing is in question any more. -/
def stuckBlocks : Stm := .all [chain0, link_ (hp hRoot), link_ (hp hTo), link_ (hp hWhat), linkW 11 (hd hLamports) (hd hKind) 0, holds]
def stops : Stm := .all [stuckBlocks, zero (8 * 19) claims (hw hStuck), setHd hPhase (lit pIdle)]

/-- Carry the transaction on. Data: the compute units to spend. Accounts: payer (signer), claims, and the sealed program that its present instruction runs, when it runs one. -/
def go : Stm :=
  let p (i : Nat) : Test := eq (at_ gPhase) (lit i)
  .all [
    opened, need 860 [eq (at_ countAt) 2, eq (at_ countAt) 3], must 861 (eq ixl 5), must 862 (ne (hd hPhase) (lit pIdle)), put pgAt 0,
    .unless (eq (at_ countAt) 2) <| .all [
      sealedProgram (acct 2), put gFound 0,
      .all ((List.range maxPrograms).map fun i => .unless (le (hd hPrograms) (lit i)) <| .unless (ne (keyDiff (acct 2) claims (aData + vkDigest) (hw (hSealed + 4 * i))) 0) <| put gFound 1), must 863 (eq (at_ gFound) 1)],
    put gUnits 0, .unless (le (w4 ixd 1) (lit prCall)) <| put gUnits (w4 ixd 1 - lit prCall),
    put mAt mem, put mLen (hd hMessage), .call fMsg, must 864 (eq (at_ gErr) 0),
    .loop (.all [
      put gPhase (hd hPhase), put gErr 0, put gAgain 0,
      when (p pWalk) (.call fWalk), when (p pRun) (.call fRun), when (p pBefore) (.call fLeaves), when (p pAfter) (.call fLeaves),
      when (eq (at_ gErr) 0) <| .unless (eq (hd hPhase) (lit pIdle)) <| .unless (lt (lit pAfter) (hd hPhase)) <| put gAgain 1]) (ne (at_ gAgain) 0),
    -- That the message stops is the statement, where that is in question; else it is refused.
    when (eq (at_ gErr) (lit fails)) <| must 865 (eq (hd hStuck) 1) ++ stops]
where
  gPhase := y0 + 184
  gAgain := y0 + 192
  gFound := y0 + 200

/-! ## A call that does not run -/

def kLeaf := y0 + 216
def kWhy := y0 + 256
def kKind := y0 + 264
def kNew := y0 + 272
def kRec := y0 + 424
def kI := y0 + 432
def kGood := y0 + 440
/-- The digest of an account of the System program without data. -/
def emptyData : List UInt64 := [0x8d0d4daa0a22a69f, 0xd2225da9f93fa9ce, 0x2963a44310df515a, 0x6125b3c4f7c0e17f]

/-- Follow the same counted path as a withdrawal, from the deepest tree out. A transaction
is a set element with digest `compress (place tx) 0`. An account uses the record at `kLeaf`.
The shared reader uses scratch space only after the message and record are read. -/
def openLeaf (key : E) (done : Bool := false) : Stm := .all [
  zero 32 (lit gZero), comp (lit Crossing.zHome) (lit gZero) key,
  (if done then comp (lit Crossing.xNode) (lit Crossing.zHome) (lit gZero)
   else copy 32 (lit Crossing.xNode) (lit kLeaf)),
  put Crossing.xAt (at_ gFrom), put Crossing.xLeft left_, Crossing.rise,
  put gFrom (at_ Crossing.xAt), copy 32 (lit kLeaf) (lit Crossing.xNode)]

/-- The digest of the record of six blocks that the data has next, at `kLeaf`; `kRec` is where it is. -/
def record : Stm := .all [
  has 871 192, put kRec (at_ gFrom), pass 192, chain0, link_ (at_ kRec) 0, link_ (at_ kRec) 32, link_ (at_ kRec) 64, link_ (at_ kRec) 96, link_ (at_ kRec) 128, link_ (at_ kRec) 160, copy 32 (lit kLeaf) (lit gChain)]

/-- `NO_ACCOUNTS` has no payload. Its authority is the instance flag in the head. -/
def noAccountsCheck : Stm := .all [must 877 (eq left_ 0), must 879 (ne (hd hSolana) 1)]

/-- Say that a call does not run, or begin to show it (`claim_run::stuck::stuck`). Data: the state's roots of accounts, of done transactions and of the registry; its vault, fees, inbox, slot and bond pool;
whom the call is for, its lamports, its message's salt; why; and what that asks for. Accounts: payer (signer), claims. -/
def stuck : Stm :=
  let d (i : Nat) : E := w8 ixd (97 + 8 * i)
  -- The words of the head that say what is in question, kept here until something is shown.
  let n (i : Nat) : Nat := kNew + 8 * i
  let is (i : Nat) (s : Stm) : Stm := when (eq (at_ kWhy) (lit i)) s
  .all [
    opened, must 872 (eq (at_ countAt) 2), must 873 (le 210 ixl), idle,
    chain0, link_ (dat 1), link_ (dat 33), linkW (d 1) (d 2) 0 0, copy 32 (lit kLeaf) (lit gChain), chain0, link_ (lit kLeaf), link_ (dat 65), linkW (d 0) (d 3) (d 4) 0,
    put kWhy (w1 ixd 209), put kKind 1, is 6 (put kKind 2), is 7 (put kKind 2),
    put (n 0) 0, copy 32 (lit (n 1)) (lit gChain), copy 32 (lit (n 5)) (dat 1), copy 32 (lit (n 9)) (dat 137), copy 32 (lit (n 13)) (dat 177), put (n 17) (w8 ixd 169), put (n 18) (at_ kKind),
    copy (8 * 19) claims (lit (n 0)) (hw hStuck), from_ 210, must 874 (le (at_ kWhy) 7),
    is 7 <| .all [noAccountsCheck, stops],
    is 6 <| .all [
      record,
      -- Lamports at its own address have room for more.
      same 875 32 (at_ kRec) (dat 137), put kGood 0, .unless (ne (keyIs (at_ kRec) emptyData 32) 0) <| .unless (ne (w8 (at_ kRec) 64) 1) <|
        .unless (ne (.bin .or (w8 (at_ kRec) 80) (w8 (at_ kRec) 88)) 0) <| .unless (lt (.lit maxWord - w8 (at_ kRec) 72) (w8 ixd 169)) <| .unless (.mk .ge (w8 (at_ kRec) 72 + w8 ixd 169) (.lit limit_)) <| put kGood 1,
      must 875 (eq (at_ kGood) 0), openLeaf (dat 137), same 876 32 (lit kLeaf) (dat 1), must 877 (eq left_ 0), stops],
    is 0 <| .all [must 877 (eq left_ 0), allZero 878 32 (dat 177), stops],
    is 1 <| .all [must 877 (eq left_ 0), must 879 (ne (hd hSolana) 1), stops],
    .unless (lt (at_ kWhy) 2) <| when (lt (at_ kWhy) 6) <| .all [
      must 880 (eq (hd hSolana) 1), has 881 2, put mAt mem, put mLen (w2 (at_ gFrom)), must 882 (le (at_ mLen) (lit messageLen)),
      framed "solana-squared.tx/v1" [(at_ mAt, at_ mLen)], same 883 32 (lit lanes) (dat 177),
      is 5 <| .all [
        put bSigned 0, .call fBegin, must 884 (eq (hd hCalls) 0), must 884 (eq (hd hSlot) (d 3)), same 884 32 (mKey 0) (dat 137), setHd hStuck 1, setHd hPhase (lit pOpens)],
      .unless (eq (at_ kWhy) 5) <| .all [
        pass 2, put yRec (at_ gFrom), put pCalls 0, .call fPlan, put yLeft (at_ gErr), put gFrom (at_ yRec), put gEnd (ixd + ixl),
        is 2 <| must 885 (ne (at_ yLeft) 0),
        .unless (eq (at_ kWhy) 2) <| must 886 (eq (at_ yLeft) 0),
        is 3 <| .all [
          has 887 1, put kI (w1 (at_ gFrom)), pass 1, must 888 (lt (at_ kI) (at_ mN)), record, written (at_ kI), must 889 (eq (at_ wIs) 1),
          -- Only a verifier account at this very address blocks the write.
          same 890 32 (at_ kRec) (mKey (at_ kI)), put kGood 0, .unless (eq (w8 (at_ kRec) 64) 0) <| .unless (lt 3 (w8 (at_ kRec) 64)) <| put kGood 1, must 890 (eq (at_ kGood) 0),
          openLeaf (mKey (at_ kI)), same 891 32 (lit kLeaf) (dat 1)],
        is 4 <| .all [
          -- The transaction's digest, among those that are done.
          copy 32 (lit oSalt) (dat 177), steps (exits ++ owedOf), must 892 (eq (at_ gErr) 0), put kI 0,
          .loop (.all [written (at_ kI), .unless (eq (at_ wIs) 0) <| comp (lit oTx) (lit oTx) (at_ wK), put kI (at_ kI + 1)]) (lt (at_ kI) (at_ mN)),
          put gFrom (at_ yRec), put gEnd (ixd + ixl), openLeaf (lit oTx) true, same 893 32 (lit kLeaf) (dat 33)],
        must 877 (eq left_ 0), stops]]]

/-- Open the next account of the message under the state's root: that it is as it was written into the memory, or that nothing is there. An empty account may be shown by the lone record of a different address. The counted path follows. After the last one the call's
lamports go to the account that pays for the message. -/
def openedPath : Stm :=
  let p := hp hImage
  .all [
    opened, must 894 (eq (at_ countAt) 2), must 895 (le 1 ixl), must 896 (eq (hd hPhase) (lit pOpens)), must 897 (lt (hd hAt) (hd hImages)),
    put mAt mem, put mLen (hd hMessage), .call fMsg, must 864 (eq (at_ gErr) 0), put eImg (imageAt (hd hAt)), put eKey (mKey (im eImg iIndex)), zero 32 (lit eOut_),
    .unless (ne (im eImg iThere) 1) <| .call fLeaf ++ must 898 (eq (at_ gErr) 0), copy 32 (lit kLeaf) (lit eOut_), from_ 1,
    when (eq (keyIs (lit kLeaf) [0, 0, 0, 0]) 0) <| .all [
      has 895 1, put kI (w1 (at_ gFrom)), pass 1,
      when (eq (at_ kI) 1) <| .all [record, must 898 (ne (keyDiff (at_ kRec) (at_ eKey)) 0)]],
    openLeaf (at_ eKey), must 895 (eq left_ 0), same 899 32 (lit kLeaf) (hp hAcc),
    setHd hAt (hd hAt + 1),
    .unless (lt (hd hAt) (hd hImages)) <| .all [
      put kGood 0, .unless (lt (.lit maxWord - w8 p (8 * iLamports)) (hd hLamports)) <| .unless (.mk .ge (w8 p (8 * iLamports) + hd hLamports) (.lit limit_)) <| put kGood 1,
      put kI 0, .unless (eq (at_ kGood) 0) <| put kI (w8 p (8 * iLamports) + hd hLamports),
      .st .b8 p (8 * iThere) 1, .st .b8 p (8 * iLamports) (at_ kI), .st .b8 p (8 * (iWas + 1)) (at_ kI),
      .unless (eq (at_ kGood) 1) stops, .unless (eq (at_ kGood) 0) <| setHd hPhase (lit pBefore)]]

end SolanaLift.Shown
