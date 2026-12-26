-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Notes
import SolanaLift.Vault.OutFrozen

/-!
# A shielded note leaves a frozen vault

`dsig_solana_wire::note_out` (Lean `PanZk.Zkvm.ShieldedFrozenExit`, `Moves.note`). The owner of a note shows a spend of it. The spend's root is one that the settled state keeps, neither of its nullifiers was
spent when the state was settled, neither left since, and the account's port has the lamports. That is more hashing than one transaction has units for, so it is a run, an account of its own: `open_` begins it with
the spend, the account's record and its key, `items` reads the notes' state and then one block of the nullifiers after another, and `out` pays, on the receipt of the verifier's program that the key names.

What a note's nullifier is scoped to is the ledger's instance, which a vault does not have at hand: whoever opens a run shows what the ledger is made of (`instance_`, `dsig_solana_wire::ledger_name`).
-/

namespace SolanaLift.Shown.Notes.Leaving
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Crossing (vault xVault xLander xKey xAt xLeft xAmount xFrom xBytes xLen key brought)
open SolanaLift.Vault.Life (vNamespace)

set_option autoImplicit false

def opOpen := 90
def opItems := 91
def opOut := 92
def opClose := 93

/-! ## The run -/

def runTag := "SSQNOTE1"
def markTag := "SSQNFOUT"
/-- Key `i` of the run: its payer, the vault, the account, who is paid, the verifier's program, the digest that it seals the circuit under, the statement, the two nullifiers, the root, the account's
commitment and the root of the map of closed blocks. -/
def nk (i : Nat) : Nat := aData + 8 + 32 * i
def nOpen := aData + 392
/-- Its numbers: the port's lamports, those that leave, the least tier, the first epoch and the last, the blocks to read, those that are, and what is read next. -/
def nw (i : Nat) : Nat := aData + 448 + 8 * i
def nLen := 512

def b0 := q0 + 4300
/-- What the ledger is made of. -/
def bKeys := b0
def bKeysN := b0 + 8
def bBook := b0 + 16
def bHas := b0 + 24
def bPart (i : Nat) : Nat := b0 + 32 + 16 * i
def bToken := b0 + 80
def bRent := b0 + 88
def bFloors := b0 + 96
def bId := b0 + 104
def bInst := b0 + 160
def bCode := b0 + 192
def bZero := b0 + 248
/-- The spend and the key, in the data, and the lamports of the port. -/
def bSpend := b0 + 280
def bKey := b0 + 288
def bPort := b0 + 296
def bAt50 := b0 + 304
def bRun := b0 + 360
def bWhole := b0 + 368
/-- A header of an account without bytes. -/
def bNone := b0 + 376
def bReceipt := b0 + 480
def bReceiptLen := b0 + 568
def bBy := b0 + 576
def bFloorsN := b0 + 608

def nrun : E := at_ bRun
def nd (o : Nat) : E := w8 nrun o

/-! ## Which ledger it is (`ledger_name::instance`) -/

/-- What the ledger's programs are, framed after the id of `idLen` bytes. -/
def programs (label : String) (idLen : Nat) : Stm :=
  let long (i : Nat) : E × E := (at_ (bPart i), at_ (bPart i + 8))
  framed label [(lit bId, lit idLen), long 0, long 1, long 2, (at_ bToken, 32), (at_ bBook + 48, 1), (at_ bRent, 17)]

/-- The instance that is the ledger of the vault, at `bInst`: the vault has it, or a name of it and of the keys, or is at an address that is of the ledger's code. -/
def instance_ : Stm :=
  let flag (o : Nat) : Stm := .all [has 1000 1, put o (w1 (at_ gFrom)), pass 1, must 1000 (le (at_ o) 1)]
  let x (i : Nat) : E := field vault (vExecution + 8 * i)
  .all [
    has 1000 1, put bKeysN (.bin .lsh (w1 (at_ gFrom)) 5), pass 1, has 1000 (at_ bKeysN), put bKeys (at_ gFrom), pass (at_ bKeysN), has 1000 49, put bBook (at_ gFrom), pass 49,
    flag bHas, .unless (eq (at_ bHas) 0) <| .all [
      .all ((List.range 3).map fun i => long (bPart i) (bPart i + 8)), has 1000 49, put bToken (at_ gFrom), put bRent (at_ gFrom + 32), pass 49],
    flag bFloors, put bFloorsN (at_ bFloors * 50), .unless (eq (at_ bFloors) 0) <| .all [has 1000 50, put bFloors (at_ gFrom), pass 50],
    copy 32 (lit bId) vault 0 aKey, zero 24 (lit bId) 32,
    .unless (eq (at_ bHas) 0) <| .all [
      programs "solana-squared.chain/v1" 50, copy 50 (lit bAt50) (lit lanes), framedTo (lit bId) "solana-squared.step-solana/v1" [(lit bId, 50), (lit bAt50, 50)] 50],
    .unless (eq (at_ bFloors) 0) <| framedTo (lit bId) "solana-squared.step-floors/v1" [(lit bId, 50), (at_ bFloors, 50)] 50,
    framedTo (lit bInst) "solana-squared.step-instance/v1" [(lit bId, 50), (at_ bBook, 48)],
    .ite (eq (.bin .or (.bin .or (x 0) (x 1)) (.bin .or (x 2) (x 3))) 0)
      (.all [
        must 1001 (eq (at_ bKeysN) 0), .unless (eq (at_ bHas) 0) <| programs "solana-squared.chain-code/v1" 0 ++ copy 50 (lit bAt50) (lit lanes),
        framedTo (lit bCode) "solana-squared.step-code/v1" [(at_ bBook, 48), (at_ bBook + 48, 1), (lit bAt50, at_ bHas * 50), (at_ bFloors, at_ bFloorsN)] 50,
        framed "solana-squared.namespace/v1" [(vault + lit (aData + vNamespace), 8), (lit bCode, 50)], same 1002 24 (lit lanes) vault 0 (aData + vNamespace + 8)])
      (.ite (eq (at_ bKeysN) 0) (same 1002 32 (lit bInst) vault 0 (aData + vExecution))
        (.all [putName 0 "SSQKEYS1", hash (lit bZero) [(lit (nameAt 0), 8), (lit bInst, 32), (at_ bKeys, at_ bKeysN)], same 1002 32 (lit bZero) vault 0 (aData + vExecution)]))]

/-! ## A run begins -/

/-- Data: a salt that tells the run from the payer's others; what the ledger is made of; whom the spend pays, how many lamports, its root, its nullifiers and the notes it makes; the account's key; and the opening of
its record. Accounts: payer (signer), the frozen vault, the run, System program. -/
def open_ : Stm :=
  let s := at_ bSpend
  let k := at_ bKey
  let out : E := w8 s 32
  .all [
    must 1010 (eq (at_ countAt) 4), must 1010 (le 9 ixl), isSystem 1011 (acct 3), put xVault (acct 1), put bRun (acct 2), isFrozen vault, from_ 9, instance_,
    has 1012 (lit (232 + keyLen)), put bSpend (at_ gFrom), put bKey (at_ gFrom + 232), put qO (at_ bKey), pass (lit (232 + keyLen)),
    -- The account of the last settled state.
    put xAt (at_ gFrom), put xLeft (at_ gEnd - at_ gFrom), Out.settled, .call Crossing.fAccount, must 1012 (eq (at_ xLeft) 0),
    differ 1013 32 s s 72 104, need 1014 [eq (w8 Crossing.rec_ 64) 5, eq (w8 Crossing.rec_ 64) 6],
    .call fVk, same 1015 32 (lit lanes) Crossing.rec_ 0 32, must 1015 (eq (w8 k kShape) (lit levels)), must 1015 (eq (w8 k (kShape + 8)) (lit depth)), need 1015 [eq (w1 k kTier) 1, eq (w1 k kTier) 2],
    put bPort 0, .unless (eq (w8 Crossing.rec_ 160) 0) <| put bPort (w8 Crossing.rec_ 168),
    must 1016 (ne out 0), must 1016 (lt out limit), must 1016 (le out (at_ bPort)),
    -- What the verifier's receipt is for.
    zero 32 (lit bZero), framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(lit bInst, 32), (Crossing.rec_, 32)],
    framedTo (lit qBind) "solana-squared.shielded-exit/v1" [(lit qScope, 32), (s, 32), (s + 32, 8), (lit bZero, 8)],
    pD 0 s 40, pD 4 (lit qScope), .all ((List.range 5).map fun j => pD (8 + 4 * j) s (72 + 32 * j)), pD 28 (lit bZero), pW 32 out, pD 33 (lit qBind), pRoot 37,
    putName 0 runTag, create (acct 0) nrun [(lit (nameAt 0), 8), (vault + lit aKey, 32), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen),
    .st .b8 nrun aData (.lit (word runTag)), copy 32 nrun (acct 0) (nk 0) aKey, copy 32 nrun vault (nk 1) aKey, copy 32 nrun Crossing.rec_ (nk 2) 0, copy 32 nrun s (nk 3) 0, copy 32 nrun k (nk 4) kVerifier,
    copy 32 nrun k (nk 5) kSealed, copy 32 nrun (lit pOut) (nk 6), copy 64 nrun s (nk 7) 72, copy 32 nrun s (nk 9) 40, copy 32 nrun Crossing.rec_ (nk 10) 128,
    .st .b8 nrun (nw 0) (at_ bPort), .st .b8 nrun (nw 1) out, .st .b8 nrun (nw 2) (w1 k kTier), .st .b8 nrun (nw 7) 1]

/-! ## The state, and the blocks -/

/-- The account is a run. -/
def isRun (a : E) : Stm := .all [put bRun a, owned 1020 nrun, must 1021 (eq (w8 nrun aLen) (lit nLen)), must 1021 (eq (w8 nrun aData) (.lit (word runTag)))]
/-- The first account signs, and the second is its run. -/
def ofPayer : Stm := .all [signer 1022 (acct 0), isRun (acct 1), same 1023 32 nrun (acct 0) (nk 0) aKey]

/-- The notes' state, which is what the account's commitment is of: the digest of the notes' tree as it grows, the roots, and of the nullifiers the ladder, the two active epochs' digests, the open blocks and the root
of the map. The digest of the tree is at `qI` after it, and the roots from there on up to `qJ`. -/
def stateRead : Stm :=
  let a := at_ qI
  let r := at_ qJ
  let word_ (i : Nat) : E := w8 r (8 * i)
  .all [
    put a_ (at_ gFrom), has 1030 52, put qK (.bin .lsh (w2 a 50) 5), must 1030 (le (at_ qK) (lit (32 * anchors))), pass 52, has 1030 (at_ qK), pass (at_ qK), put qJ (at_ gFrom), has 1030 (lit (132 + 594 + 32)), pass (lit (132 + 594 + 32)),
    framed "solana-squared.routed-nullifiers/v2" [(r, 32), (r + 32, 50), (r + 82, 50), (r + 132, 594), (r + 726, 32)], copy 50 (lit qA50) (lit lanes),
    framed "solana-squared.shielded/v3" [(a, 50), (a + 52, at_ qK), (lit qA50, 50)], same 1031 32 (lit lanes) nrun 0 (nk 10),
    must 1031 (eq (word_ 0) (lit levels)), must 1031 (eq (word_ 1) (lit depth)), must 1031 (le (word_ 2) (word_ 3)), must 1031 (lt (word_ 3) limit), must 1031 (eq (w8 r 132) (word_ 3)),
    copy 32 nrun r (nk 11) 726, copy 50 nrun r nOpen 140, .st .b8 nrun (nw 3) (word_ 2), .st .b8 nrun (nw 4) (word_ 3),
    -- How many blocks there are before the epoch of the state: none of them is so far on.
    put cBorn (word_ 2), put cH (word_ 3), put cLeft (.lit 0x8000000000000000), .call fCover, .st .b8 nrun (nw 5) (.lit 0x8000000000000000 - at_ cLeft)]
where a_ := qI

/-- The spend's root is among those of the state. -/
def rooted : Stm :=
  let r := at_ qJ
  .all [
    put qU 0, put qL (at_ qI + 52), .unless (eq (at_ qL) r) <| .loop (.all [.unless (ne (keyDiff (at_ qL) nrun 0 (nk 9)) 0) <| put qU 1, put qL (at_ qL + 32)]) (ne (at_ qL) r), must 1032 (eq (at_ qU) 1)]

def state : Stm := .all [stateRead, rooted, .st .b8 nrun (nw 7) 2]

/-- The value at `qRt` is inside a gap of the tree under the root at `nNext`: read are the gap's place and ends, and its path. -/
def unspent : Stm := .all [
  gap, has 1040 (lit pathLen), put nPath (at_ gFrom), pass (lit pathLen), must 1041 (eq (.bin .rsh (at_ nGap) (lit depth)) 0), leaf50 (at_ nLo) (at_ nHi), over (at_ nGap) (at_ nPath), same 1042 50 (lit qX) (at_ nNext)]

/-- The root of the next block, at `nNext`. The closed blocks of the cover come first, each with the root of its tree and its path in the map, from the leaf up; the open one of the first level is last. -/
def blockRoot : Stm := .all [
  must 1043 (eq (nd (nw 7)) 2),
  .ite (lt (nd (nw 6)) (nd (nw 5)))
    (.all [
      put cBorn (nd (nw 3)), put cH (nd (nw 4)), put cLeft (nd (nw 6)), .call fCover, must 1043 (eq (at_ cHit) 1), has 1044 51, put nNext (at_ gFrom), pass 50,
      value (at_ nNext), copy 32 (lit mVal) (lit bCv), place (at_ cL) (at_ cAt), entry (lit qPl) (lit mVal), put mI (w1 (at_ gFrom)), pass 1, has 1044 (.bin .lsh (at_ mI) 5),
      .unless (eq (at_ mI) 0) <| .loop (.all [put mI (at_ mI - 1), put mO (at_ gFrom), pass 32, .call fBranch]) (ne (at_ mI) 0), same 1045 32 (lit bCv) nrun 0 (nk 11)])
    (.all [put nNext (nrun + lit nOpen), put cL 0, put cAt (nd (nw 4))])]

/-- The nullifier that is key `i` of the run is not in that block. -/
def absent (i : Nat) : Stm := .all [routed (nrun + lit (nk i)) (at_ cL) (at_ cAt), unspent]

/-- And the block is read. -/
def blockRead : Stm := .all [
  .st .b8 nrun (nw 6) (nd (nw 6) + 1), .unless (le (nd (nw 6)) (nd (nw 5))) <| .st .b8 nrun (nw 7) 3]

/-- One block: neither nullifier is in it. -/
def block : Stm := .all [blockRoot, absent 7, absent 8, blockRead]

/-- Data: a 0 and what the run reads next, or a 1 and where that begins in an account and how many bytes. Accounts: the run's payer (signer), the run, and that account. -/
def items : Stm := .all [
  need 1050 [eq (at_ countAt) 2, eq (at_ countAt) 3], ofPayer, put (bNone + aLen) 0, put xFrom (lit bNone), .unless (eq (at_ countAt) 2) <| put xFrom (acct 2), must 1051 (ne (at_ xFrom) nrun),
  put xAt (ixd + 1), put xLeft (ixl - 1), brought, put bAt50 (at_ xBytes), put (bAt50 + 8) (at_ xLen), put gFrom (at_ bAt50), put gEnd (at_ bAt50 + at_ (bAt50 + 8)),
  .unless (ne (nd (nw 7)) 1) state, .unless (eq (at_ gFrom) (at_ gEnd)) <| .loop block (ne (at_ gFrom) (at_ gEnd))]

/-! ## A run pays -/

/-- `sol_get_return_data`. -/
def sysReturned : UInt32 := 0x5d2245e4

/-- That a nullifier of the account at `Out.oKey` left, made now at an address of the whole key and the whole nullifier: a second time there is one already. -/
def mark (r : E) (i : Nat) : Stm := .all [
  putName 0 markTag, create (at_ xLander) r [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit Out.oKey, 32), (nrun + lit (nk (7 + i)), 32)] 8, .st .b8 r aData (.lit (word markTag))]

/-- Accounts: who wrote the account of the proof (signer), the vault, the run, the record of what left the account, whom it is paid to, the records of the two nullifiers, System program, the verifier's program, the
account of the proof. -/
def out : Stm :=
  let b := lit bReceipt
  .all [
    must 1060 (eq (at_ countAt) 10), must 1060 (eq ixl 1), isSystem 1061 (acct 7), put xLander (acct 0), put xVault (acct 1), put Out.oWent (acct 3), put xKey (acct 4), otherKey 1062 key vault, otherKey 1062 key Out.went_,
    isFrozen vault, isRun (acct 2),
    -- The account of the proof is its writer's, who signs here: the verifier gives its receipt to nobody else.
    ixAccount 0 (acct 0) true true, ixAccount 1 (acct 9) true false, .st .b1 (lit ixData) 0 7, invoke (acct 8 + lit aKey) 2 1 .none,
    zero 88 b, .ask sysReturned [b, 80, lit bBy] bReceiptLen, must 1063 (eq (at_ bReceiptLen) 80),
    must 1064 (eq (nd (nw 7)) 3), same 1064 32 nrun vault (nk 1) aKey, same 1064 32 nrun key (nk 3) aKey, same 1063 32 (lit bBy) nrun 0 (nk 4), must 1063 (eq (w8 b) (.lit (word "PQVERF02"))),
    same 1063 32 b nrun 8 (nk 5), same 1063 32 b nrun 40 (nk 6), must 1063 (eq (w2 b 72) 1), need 1063 [eq (w1 b 74) 1, eq (w1 b 74) 2], must 1063 (le (nd (nw 2)) (w1 b 74)), must 1063 (eq (w1 b 75) 0),
    put xAmount (nd (nw 1)), copy 32 (lit Out.oKey) nrun 0 (nk 2), put Out.oPaid 0,
    Out.wentIn Out.oKey (.all [
      put Out.oPaid (w8 Out.went_ Crossing.wPaid), .unless (eq (w8 Out.went_ Crossing.wLegs) 0) <| same 1065 32 Out.went_ nrun Crossing.wStands (nk 10)]),
    must 1066 (le (at_ Out.oPaid) (nd (nw 0))), must 1066 (le (at_ xAmount) (nd (nw 0) - at_ Out.oPaid)),
    mark (acct 5) 0, mark (acct 6) 1, Out.wentOut Out.oKey (at_ Out.oPaid + at_ xAmount), .st .b8 Out.went_ Crossing.wShown (w8 Out.went_ Crossing.wShown + 2), Out.paysOut]

/-- Accounts: the run's payer (signer), the run, whose lamports the payer has back. -/
def shut : Stm := .all [must 1070 (eq (at_ countAt) 2), must 1070 (eq ixl 1), ofPayer, close nrun (acct 0)]

def instructions : List (Nat × Stm) := [(opOpen, open_), (opItems, items), (opOut, out), (opClose, shut)]

end SolanaLift.Shown.Notes.Leaving
