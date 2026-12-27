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
    owned 840 a, must 841 (.mk .ge (w8 a aLen) (lit (vkWords + 80))), must 842 (eq (w8 a aData) (.lit vkTag)), must 842 (eq (w1 a (aData + vkPhase)) 1),
    put pgAt (a + lit (aData + vkWords)), put pgN (w4 a (aData + vkTotal)), must 843 (le 84 (at_ pgN)), must 843 (le (at_ pgN + lit vkHeader) (w8 a aLen)),
    -- How many words follow the ten-word head.
    put pgRoN (.bin .rsh (at_ pgN - 4) 3 - 10),
    must 844 (eq (w 0) (.lit programTag)), need 844 [eq (w 5) 0, eq (w 5) 1, eq (w 5) 3], must 844 (ne (w 7) 0), must 844 (le (w 7) (at_ pgRoN)), must 844 (lt (w 6) (w 7)),
    must 844 (le (w 8) (.lit 0xffffffff)), must 844 (eq (.bin .rsh (w 8 + 7) 3) (at_ pgRoN - w 7)),
    must 844 (le (.lit 0x100000000) (w 9)),
    when (eq (w 5) 3) <| must 844 (eq (w 9) (.lit 0x100000000)),
    .unless (eq (w 5) 3) <| .all [
      must 844 (le (w 9 - .lit 0x100000000) (w 8)),
      must 844 (le (.bin .lsh (w 7) 3) (w 8 - (w 9 - .lit 0x100000000)))],
    put pgVer (w 5), put pgEntry (w 6), put pgN (w 7), put pgCode (at_ pgAt + 80), put pgRo (at_ pgCode + .bin .lsh (w 7) 3), put pgRoN (w 8), put pgText (w 9)]

/-- Heap workspace for streaming the `solana-squared.program/v2` Merkle trees (`Record::hash`), disjoint from `Notes.q0` (`g + 8400`). -/
def y0 := g + 16000
def yRec := y0
def yLeft := y0 + 8
def yDiv := y0 + 16
def yUsed := y0 + 24
def yDepth := y0 + 32
def yBuf := y0 + 40
def yLen := y0 + 48
def yX := y0 + 56
def yOff := y0 + 64
def yCopyN := y0 + 72
def yK := y0 + 80
def yW := y0 + 88
def yDone := y0 + 96
def yStackLen := y0 + 104
def yShape := y0 + 112
def yLeaf := y0 + 144
def yState := y0 + 208
def yPhase := yState + 0
def yIdx := yState + 8
def yLvl := yState + 16
def yCarry := yState + 24
def yFlags := yState + 32
def yCur := yState + 40
def yEmpty := yState + 72
def yCodeRoot := yState + 104
def yStack := yState + 136
def yStepPhase := y0 + 1208
def yStepCarry := y0 + 1216
def ySpanBytes := 1224

/-- Move to the next tree (code -> ro -> final) once the current tree's root is at `src`. -/
def finishTree (src : E) : Stm := .all [
  when (lt (at_ yStepPhase) 2) <| .all [
    copy 32 (lit yCodeRoot) src,
    put yPhase 2, put yIdx 0, put yLvl 0, put yCarry 0, zero 32 (lit yCur), zero 32 (lit yEmpty)],
  .unless (lt (at_ yStepPhase) 2) <| .all [
    copy 32 (lit yCur) src,
    put yPhase 4, put yIdx 0, put yLvl 0, put yCarry 0, zero 32 (lit yEmpty)]]

/-- Finish a leaf/merge write at `yIdx`: if all `yUsed` leaves were processed, either take the exact power-of-two root or enter tail padding. -/
def leafAdvance : Stm :=
  when (eq (at_ yIdx) (at_ yUsed)) <| .all [
    put yX (.bin .lsh 1 (at_ yDepth)),
    when (eq (at_ yUsed) (at_ yX)) <| .all [
      must 858 (lt (at_ yDepth) 27),
      finishTree (lit yStack + .bin .lsh (at_ yDepth) 5)],
    when (ne (at_ yUsed) (at_ yX)) <| .all [
      put yPhase (at_ yPhase + 1), put yLvl 0, put yCarry 0]]

/-- One streaming permutation step of `CLAIMS_PROGRAM` (`Record::hash`), pure heap. -/
def programLoop : Stm :=
  .loop (.all [
    put yStepPhase (at_ yPhase), put yStepCarry (at_ yCarry),
    must 858 (le (at_ yStepPhase) 4),
    when (eq (at_ yStepPhase) 4) <| .all [
      when (lt (at_ yLeft) 2) <| put yLeft 0,
      when (.mk .ge (at_ yLeft) 2) <| .all [
        put yStackLen 4096,
        when (ne (.bin .and (at_ yFlags) 1) 0) <| .all [
          put yStackLen 65536,
          when (eq (at_ pgVer) 0) <| put yStackLen 131072],
        .st .b8 (lit yShape) 0 (at_ pgVer),
        .st .b8 (lit yShape) 8 (at_ pgN),
        .st .b8 (lit yShape) 16 (at_ pgEntry),
        .st .b8 (lit yShape) 24 (at_ pgRoN),
        framed "solana-squared.program/v2" [
          (at_ pgAt + 8, 32), (lit yShape, 32), (lit yCodeRoot, 32), (lit yCur, 32), (lit yStackLen, 8), (lit pgText, 8)],
        put yDone 1, put yLeft 0]],
    when (lt (at_ yStepPhase) 4) <| .all [
      put yLeft (at_ yLeft - 1),
      put yBuf (at_ pgCode), put yLen (.bin .lsh (at_ pgN) 3),
      .unless (lt (at_ yStepPhase) 2) <| .all [put yBuf (at_ pgRo), put yLen (at_ pgRoN)],
      put yUsed 1, when (ne (at_ yLen) 0) <| put yUsed (.bin .rsh (at_ yLen + 63) 6),
      put yDepth 0, put yK 1,
      .unless (.mk .ge (at_ yK) (at_ yUsed)) <| .loop (.all [put yDepth (at_ yDepth + 1), put yK (.bin .lsh (at_ yK) 1)]) (lt (at_ yK) (at_ yUsed)),
      when (eq (.bin .and (at_ yStepPhase) 1) 0) <| .all [
        when (eq (at_ yStepCarry) 0) <| .all [
          zero 64 (lit yLeaf), put yOff (.bin .lsh (at_ yIdx) 6),
          when (lt (at_ yOff) (at_ yLen)) <| .all [
            put yCopyN (at_ yLen - at_ yOff), when (lt 64 (at_ yCopyN)) <| put yCopyN 64,
            put yCopyN (at_ yCopyN),
            must 859 (le (at_ yCopyN) 64),
            .sys Vault.sysMemcpy [lit yLeaf, at_ yBuf + at_ yOff, at_ yCopyN],
            when (eq (at_ yStepPhase) 0) <| .all [
              put yK 0, put yCopyN (.bin .rsh (at_ yCopyN) 3),
              .unless (eq (at_ yCopyN) 0) <| .loop (.all [
                put yW (at_ yFlags),
                when (ne (.bin .and (at_ yW) 2) 0) <| put yFlags (.bin .and (at_ yFlags) (.lit 0xfffffffffffffffd)),
                when (eq (.bin .and (at_ yW) 2) 0) <| .all [
                  must 859 (lt (at_ yK) 8),
                  put yX (w8 (lit yLeaf + .bin .lsh (at_ yK) 3)),
                  put yW (.bin .and (at_ yX) 0xff),
                  when (eq (at_ yW) 0x8d) <| put yFlags (.bin .or (at_ yFlags) 1),
                  when (eq (at_ yW) 0x85) <| when (eq (.bin .and (.bin .rsh (at_ yX) 12) 15) 1) <| put yFlags (.bin .or (at_ yFlags) 1),
                  when (eq (at_ yW) 0x18) <| put yFlags (.bin .or (at_ yFlags) 2)],
                put yK (at_ yK + 1)]) (lt (at_ yK) (at_ yCopyN))]],
          comp (lit yCur) (lit yLeaf) (lit yLeaf) 0 0 32,
          put yLvl 0,
          when (eq (.bin .and (at_ yIdx) 1) 1) <| put yCarry 1,
          when (eq (.bin .and (at_ yIdx) 1) 0) <| .all [
            copy 32 (lit yStack) (lit yCur),
            put yIdx (at_ yIdx + 1),
            leafAdvance]],
        when (ne (at_ yStepCarry) 0) <| .all [
          must 858 (lt (at_ yLvl) 27),
          comp (lit yCur) (lit yStack + .bin .lsh (at_ yLvl) 5) (lit yCur),
          put yLvl (at_ yLvl + 1),
          put yW (.bin .and (.bin .rsh (at_ yIdx) (at_ yLvl)) 1),
          when (eq (at_ yW) 1) <| put yCarry 1,
          when (eq (at_ yW) 0) <| .all [
            put yX (at_ yLvl),
            must 858 (lt (at_ yX) 27),
            copy 32 (lit yStack + .bin .lsh (at_ yX) 5) (lit yCur),
            put yIdx (at_ yIdx + 1), put yCarry 0,
            leafAdvance]]],
      when (ne (.bin .and (at_ yStepPhase) 1) 0) <| .all [
        when (eq (at_ yStepCarry) 0) <| .all [
          zero 32 (lit yLeaf),
          comp (lit yEmpty) (lit yLeaf) (lit yLeaf),
          copy 32 (lit yCur) (lit yEmpty),
          put yLvl 0, put yCarry 1],
        when (eq (at_ yStepCarry) 1) <| .all [
          put yW (.bin .and (.bin .rsh (at_ yUsed) (at_ yLvl)) 1),
          when (eq (at_ yW) 1) <| .all [
            must 858 (lt (at_ yLvl) 27),
            comp (lit yCur) (lit yStack + .bin .lsh (at_ yLvl) 5) (lit yCur)],
          when (eq (at_ yW) 0) <| comp (lit yCur) (lit yCur) (lit yEmpty),
          put yLvl (at_ yLvl + 1),
          put yW (at_ yLvl),
          when (ne (at_ yW) (at_ yDepth)) <| put yCarry 2,
          when (eq (at_ yW) (at_ yDepth)) <| finishTree (lit yCur)],
        when (eq (at_ yStepCarry) 2) <| .all [
          comp (lit yEmpty) (lit yEmpty) (lit yEmpty),
          put yCarry 1]]]]) (ne (at_ yLeft) 0)

/-- Hash a sealed program for so many units (`solana-squared.program/v2`). Accounts: payer (signer), the sealed program, its record, System program. Data: the units. -/
def program : Stm :=
  let r := at_ yRec
  let s := acct 1
  .all [
    must 850 (eq (at_ countAt) 4), must 851 (eq ixl 5), isSystem 852 (acct 3), sealedProgram s, put yRec (acct 2),
    put yX (keyDiff r pid aOwner 0),
    .unless (eq (at_ yX) 0) <| .all [
      putName 0 "SSQPRGRC", create (acct 0) r [(lit (nameAt 0), 8), (s + lit (aData + vkDigest), 32)] (lit recordLen),
      .st .b8 r (hw 0) (.lit recordTag), copy 32 r s (hw rcSealed) (aData + vkDigest), copy 32 r (at_ pgAt) (hw rcKey) 8],
    owned 853 r, must 854 (eq (w8 r aLen) (lit recordLen)), must 855 (eq (w8 r (hw 0)) (.lit recordTag)), same 856 32 r s (hw rcSealed) (aData + vkDigest), same 857 32 r (at_ pgAt) (hw rcKey) 8,
    .unless (eq (w8 r (hw rcDone)) 1) <| .all [
      .sys Vault.sysMemcpy [lit yState, r + lit (hw rcPhase), lit rcStateBytes],
      put yDone 0, put yLeft (w4 ixd 1), put yDiv (lit prBlock), divOp .div yLeft yLeft yDiv,
      .unless (eq (at_ yLeft) 0) programLoop,
      .sys Vault.sysMemcpy [r + lit (hw rcPhase), lit yState, lit rcStateBytes],
      when (eq (at_ yDone) 1) <| .all [zero 56 r (hw rcDigest), copy 50 r (lit lanes) (hw rcDigest), .st .b8 r (hw rcDone) 1]]]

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
