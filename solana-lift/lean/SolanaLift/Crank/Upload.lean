-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Layout

/-!
# A check is opened, and its proof written

`open_` makes a check of an account that its payer made, of the size that the key and the proof take. `write` takes the proof in pieces, in any order, each once: a piece that is there stays as it is.
`soundF` says of a key's own numbers that they are those of a key, and counts the words of a check under it before the proof (`machine::state_words`).
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- The words of the sealed key whose account is `a`: where they are, and how many. -/
def sealed (r : Nat) (a : E) (at' n : Nat) : Stm := .all [
  owned r a, must r (ge (w8 a aLen) (lit sWords)), must r (eq (w8 a aData) (.lit sealTag)), must r (eq (w1 a (aData + sPhase)) 1),
  put n (w4 a (aData + sTotal) + lit sHeader), must r (le (lit sWords) (at_ n)), must r (le (at_ n) (w8 a aLen)),
  put n (shr (at_ n - lit sWords) 3), put at' (a + lit (aData + sWords))]

def sFolds := V 0 0
def sI := V 0 1
def sA := V 0 2
def sEnd := V 0 3

/-- A table of the key: `n` words from where its word `at'` says. -/
def tableIn (r at' : Nat) (n : E) : Stm := inside r (k at') n (at_ mKeyN)

/-- The numbers of the key at `mKey` are those of a key; else the program ends. `mState` is how many words a check under it has before the proof. -/
def soundF : Stm :=
  let absorbed := k kAbsorbed
  let header := k kHeader
  let draws := k kDraws
  let last := k kFinalVars
  let vars : E := w8 (at_ sA) (8 * kStageVars)
  let steps : E := at_ sFolds + last + 1
  .all [
    must 700 (ge (at_ mKeyN) (lit keyWords)), must 701 (eq (k 0) (.lit keyMagic)), must 702 (le draws 65536), must 703 (le (k kRegs) (lit none_)),
    must 704 (ge (k kStatementLen) 4), must 704 (le (k kStatementLen) 32), must 705 (le header absorbed), inside 706 (k kStatement) (k kStatementLen) header,
    inside 707 (k kRoot) 4 header, must 708 (lt (k kDomain) (lit factorVars)), must 709 (ge (k kStages) 1), must 709 (le (k kStages) 8),
    must 710 (ge (k kQueries) 1), must 710 (le (k kQueries) (lit maxQueries)), must 711 (le last 6), inside 712 (k kQueryDraws) (k kQueries) draws,
    inside 713 (k kFinalAt) ((shl 1 last + 1) * 3) absorbed, must 714 (lt (k kStart) (k (kOps + 1))),
    -- A leaf has room for 32 values of the base field, or 16 of the other.
    put sFolds 0, put sI 0,
    .loop (.all [
        put sA (at_ mKey + shl (at_ sI) 3), must 715 (ge vars 1), must 715 (le vars 5), .unless (eq (at_ sI) 0) (must 715 (le vars 4)),
        inside 716 (w8 (at_ sA) (8 * kStageRoots)) 4 absorbed, put sFolds (at_ sFolds + vars), put sI (at_ sI + 1)]) (lt (at_ sI) (k kStages)),
    -- The last point is of the code after every fold and the final polynomial's variables, which has two positions at least.
    must 717 (lt (at_ sFolds + last) (k kDomain)),
    tableIn 718 kHeaderAt header, tableIn 718 kTurns (k (kTurns + 1)),
    must 718 (le (k (kConsts + 1)) (at_ mKeyN)), tableIn 718 kConsts (k (kConsts + 1) * 3), tableIn 718 kScalars (k (kScalars + 1)),
    must 718 (le (shr (k (kOps + 1)) 2) (at_ mKeyN)), tableIn 718 kOps (shr (k (kOps + 1) + 3) 2),
    tableIn 718 kFrobX 128, tableIn 718 kFrobY 9, tableIn 718 kSteps (steps * k kDomain - shr (steps * (steps - 1)) 1), tableIn 718 kFolds (at_ sFolds),
    put sI (at_ mKey + shl (k kFolds) 3), put sEnd (at_ sI + shl (at_ sFolds) 3),
    .loop (inside 719 (w8 (at_ sI)) 6 draws ++ put sI (at_ sI + 8)) (lt (at_ sI) (at_ sEnd)),
    -- The drawn words and the registers make room for what comes after the check.
    put mState (draws + k kRegs * 3), must 719 (ge (at_ mState) (lit (statementWords + toldWords))),
    put mState (at_ mState + lit (cLen + frobWords + queryWords + factorWords))]

abbrev yW := V 1 0
abbrev yN := V 1 1
abbrev yI := V 1 2
abbrev yFrom := V 1 3
abbrev yLen := V 1 4
abbrev yAt := V 1 5
abbrev yMark := V 1 6
/-- Where the proof begins in the check, in words. -/
abbrev yBase := V 1 7

/-- Data: what the payer calls the proof, 8 bytes. Accounts: payer (signer), sealed key, the check's account, new and zero. -/
def open_ : Stm :=
  let c := acct 2
  .all [
    must 730 (eq (at_ countAt) 3), must 731 (eq ixl 9), signer 732 (acct 0), owned 733 c, must 734 (ne (acct 1) c),
    sealed 735 (acct 1) mKey mKeyN, .call fSound,
    -- The proof's own words come after those that are the key's.
    put yFrom (k kStatement + 4), put yW (shr (w8 c aLen) 3), put yN (at_ mState + at_ yFrom), must 736 (lt (at_ yN) (at_ yW)),
    must 737 (le (at_ yW - at_ yN) (lit (maxPieces * piece / 8))), allZero 738 (8 * cLen) c aData,
    copy 32 c (acct 0) (Settle.cw cPayer) aKey, copy 32 c (acct 1) (Settle.cw cKey) (aData + sDigest),
    .st .b8 c (Settle.cw cProof) (at_ yW - at_ mState), .st .b8 c (Settle.cw cAbsorbed) (k kAbsorbed), .st .b8 c (Settle.cw cId) (w8 ixd 1),
    .st .b8 c (Settle.cw cFrom) (at_ yFrom), .st .b8 c (Settle.cw 0) (.lit Settle.checkTag)]

/-- The check `c` of `payer`, who signs: `payer` opened it. -/
def opened (payer c : E) : Stm := .all [
  owned 740 c, signer 741 payer, must 742 (ge (w8 c aLen) (lit (8 * cLen))), must 743 (eq (w8 c aData) (.lit Settle.checkTag)), same 744 32 c payer (Settle.cw cPayer) aKey]

/-- What `write` asks before it writes: where the piece goes and how long it is, and where its mark is. -/
def writeAsks : Stm :=
  let c := acct 1
  .all [
    must 750 (eq (at_ countAt) 2), must 751 (lt 13 ixl), opened (acct 0) c, must 752 (eq (w8 c (Settle.cw cId)) (w8 ixd 1)),
    -- The words that are the payer's to write are those from `yFrom` on.
    put yW (shr (w8 c aLen) 3), must 753 (le (w8 c (Settle.cw cProof)) (at_ yW)), put yBase (at_ yW - w8 c (Settle.cw cProof)),
    must 753 (le (w8 c (Settle.cw cFrom)) (at_ yW - at_ yBase)), put yFrom (at_ yBase + w8 c (Settle.cw cFrom)), must 753 (le (lit cLen) (at_ yFrom)),
    put yLen (shl (at_ yW - at_ yFrom) 3), put yI (w4 ixd 9), put yAt (at_ yI * lit piece),
    must 754 (lt (at_ yAt) (at_ yLen)), minTo yN (at_ yLen - at_ yAt) (lit piece), must 755 (eq (at_ yN) (ixl - 13)), must 756 (lt (at_ yI) (lit maxPieces)),
    put yMark (c + lit (Settle.cw cMarks) + shl (shr (at_ yI) 6) 3)]

/-- Data: which proof, 8 bytes, which piece of it, 4 bytes, then the piece. Accounts: payer (signer), check. -/
def write : Stm := writeAsks ++
  .unless (eq (band (shr (w8 (at_ yMark)) (band (at_ yI) 63)) 1) 1)
    (copyN (acct 1 + lit aData + shl (at_ yFrom) 3 + at_ yAt) (ixd + 13) (at_ yN) ++ .st .b8 (at_ yMark) 0 (bor (w8 (at_ yMark)) (shl 1 (band (at_ yI) 63))))

/-- The account of an earlier check becomes that of a new one, for a proof that the same payer calls by a greater number, under the same key: whose it is and the key's own numbers stay, and all else of the words
before the proof is zero as in a new account. A transaction that names the proof that is there does nothing, and one that names an earlier one is refused. Data: what the payer calls the proof, 8 bytes, and how
many words it has, 4 bytes. Accounts: payer (signer), check. The account becomes as long as the proof needs, by no more than an instruction may; its payer has seen to the rent. -/
def again : Stm :=
  let c := acct 1
  .all [
    must 760 (eq (at_ countAt) 2), must 761 (eq ixl 13), opened (acct 0) c, must 762 (le (w8 c (Settle.cw cId)) (w8 ixd 1)),
    .unless (eq (w8 c (Settle.cw cId)) (w8 ixd 1)) <| .all [
      put yW (shr (w8 c aLen) 3), must 763 (le (w8 c (Settle.cw cProof)) (at_ yW)), put yBase (at_ yW - w8 c (Settle.cw cProof)), must 763 (le (lit cLen) (at_ yBase)),
      put yN (w4 ixd 9), put yFrom (w8 c (Settle.cw cFrom)), must 764 (lt (at_ yFrom) (at_ yN)), must 764 (le (at_ yN - at_ yFrom) (lit (maxPieces * piece / 8))),
      -- What it grows by is zero when the instruction begins.
      put yLen (shl (at_ yBase + at_ yN) 3), must 765 (le (at_ yLen) (w8 c aLen + lit growth)), .st .b8 c aLen (at_ yLen),
      zero (8 * (cAbsorbed - cPhase)) c (Settle.cw cPhase), fillZero (c + lit (Settle.cw cMarks)) (shl (at_ yBase - lit cMarks) 3),
      .st .b8 c (Settle.cw cProof) (at_ yN), .st .b8 c (Settle.cw cId) (w8 ixd 1)]]

end SolanaLift.Crank
