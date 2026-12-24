-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# What the settled ledger has, and whose accounts cross to it

`READ`: whoever calls the program is told, as return data, how many batches are settled, and an account of the settled ledger or the salt of a message that ran in it, each by a path under the ledger's root
(`dsig_solana_wire::wind_out::account` and `ran`; Lean `read_true`, `ran_true`). It writes no account.

`MOVER` records that the accounts of a program cross to a vault (`Crossing.crosses` reads that record): nobody can change the program, and the vault's ledger has it with the code that it has here.
-/

namespace SolanaLift.Vault.Calls
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opRead := 82

/-- `sol_set_return_data`. -/
def sysReturn : UInt32 := 0xa226d3eb

/-- What is told: the number of batches, then up to six digests. -/
def rSay := own + 1200
def rLen := own + 1400
def rWhat := own + 1408
def rLeft := own + 1416
def rNext := own + 1424
/-- The root of the transactions done. -/
def rDone := own + 1432

/-- The node at `xNode` with the 32 siblings at `path` for the place `zPlace`, from the leaf up. -/
def climb (path : E) : Stm :=
  let n := lit xNode
  .loop (
    let s := path + .bin .lsh (at_ zLevel) 5
    .all [
      put zOne (.bin .and (.bin .rsh (at_ zPlace) (at_ zLevel)) 1),
      .unless (ne (at_ zOne) 0) <| compress fPermute n n s,
      .unless (ne (at_ zOne) 1) <| compress fPermute n s n,
      put zLevel (at_ zLevel + 1)]) (lt (at_ zLevel) 32)

/-- The salt of the message of a transaction that the ledger has done is what is told. Data: the roots of the accounts and of the registry; the ledger's vault, fees, slot and bond pool; the salt, the digest of what
the transaction owed; how many accounts it touched, and each; the siblings of its place among those done. -/
def ran : Stm :=
  let n := lit xNode
  let o := ixd + 2
  let count := w1 o 160
  .all [
    must 760 (le 161 (at_ xLeft)), must 761 (eq (at_ xLeft) (lit (161 + 1024) + .bin .lsh count 5)),
    copy 32 (lit (rSay + 8)) o 0 96, put rLen 40,
    compress fPermute n o o 0 96 128, zero 32 (lit xDigest), compress fPermute n (lit xDigest) n,
    put rLeft count, put rNext (o + 161),
    .unless (eq (at_ rLeft) 0) <| .loop (.all [compress fPermute n n (at_ rNext), put rNext (at_ rNext + 32), put rLeft (at_ rLeft - 1)]) (ne (at_ rLeft) 0),
    put zPlace (w4 n), put zLevel 0, climb (at_ rNext),
    -- The accounts, the done and the fees with the entries taken in; that, the registry and the rest.
    copy 32 (lit rDone) n, zero 32 (lit xDigest), compress fPermute n (lit xDigest) o, compress fPermute n n (lit rDone),
    put xDigest (w8 o 72), put (xDigest + 8) (at_ zInbox), compress fPermute n n (lit xDigest),
    zero 32 (lit xDigest), compress fPermute n (lit xDigest) n, compress fPermute n n o 0 0 32,
    put xDigest (w8 o 64), put (xDigest + 8) (w8 o 80), put (xDigest + 16) (w8 o 88), compress fPermute n n (lit xDigest),
    same 762 32 n (lit zState)]

/-- Data: 0 and the opening of an account's record (`accountF`), or 1 and what `ran` reads. Accounts: vault. -/
def read : Stm := .all [
  must 763 (eq (at_ countAt) 1), must 764 (le 2 ixl), put xVault (acct 0), isVault vault,
  copy 32 (lit zState) vault 0 (aData + vState), allZero 765 18 vault (aData + vState + 32), put zInbox (field vault vInbox),
  put rSay (field vault vSeq), put rWhat (w1 ixd 1), must 766 (le (at_ rWhat) 1), put xAt (ixd + 2), put xLeft (ixl - 2),
  .unless (ne (at_ rWhat) 0) <| .all [.call fAccount, must 767 (eq (at_ xLeft) 0), copy 192 (lit (rSay + 8)) rec_, put rLen 200],
  .unless (ne (at_ rWhat) 1) ran,
  .sys sysReturn [lit rSay, at_ rLen]]

/-! ## Programs whose accounts cross -/

def opMover := 76

def mNamed := own + 1480
def mI := own + 1488
def mFound := own + 1496
def mRent := own + 1504
/-- Of the sealed program its words after the nine it begins with, of the ELF its bytes and their number, and the parts that are compared. -/
def mWords := own + 1512
def mRest := own + 1520
def mElf := own + 1528
def mLen := own + 1536
def mCode := own + 1544
def mCodeLen := own + 1552
def mRo := own + 1560
def mRoLen := own + 1568
def mCmp := own + 1576
def mDigest := own + 1584

/-- `BPFLoaderUpgradeab1e11111111111111111111111`, whose programs are fixed once nobody has their upgrade authority. -/
def loaderKey : List UInt64 := [0xb0a1884e91f6a802, 0x2bae63f73e1510e2, 0xd224c1163db9c200, 0x00008004107a53c0]

/-- An account of claims, in words (`claim_run::Head`): how long it is, the rent that its programs are told, how many they are, their addresses and the digests that they are sealed under. -/
def claimsWords := 1345
def hVault := 5
def hInst := 9
def hRent := 430
def hPrograms := 433
def hProgram := 434
def hSealed := 450

/-- A sealed key (`wire::VK_*`): the digest, whether it is sealed, its length, and where its words begin. -/
def kDigest := 40
def kSealed := 72
def kLen := 76
def kWords := 88

/-- Bytes at two places are the same. -/
def sameBytes (r : Nat) (a b n : E) : Stm := .sys sysMemcmp [a, b, n, lit mCmp] ++ must r (eq (w4 (lit mCmp)) 0)

/-- The program number `i` of an ELF, read from `mElf`: its bytes go to `at_`, `n`. Its header is at 64 and 56 bytes long. -/
def segment (r i place n : Nat) : Stm :=
  let h := 64 + 56 * i
  let e := at_ mElf
  .all [must r (.mk .ge (at_ mLen) (lit (h + 40))), must r (le (w8 e (h + 8)) (at_ mLen)), must r (le (w8 e (h + 32)) (at_ mLen - w8 e (h + 8))),
    put place (e + w8 e (h + 8)), put n (w8 e (h + 32))]

/-- The sealed program at `s` is the ELF whose bytes begin at `mElf`: the same code, read-only data and entry (`crossing::strict_elf`, `Prog::is`). -/
def sealedIs (s : E) : Stm :=
  let w (i : Nat) : E := w8 s (aData + kWords + 8 * i)
  let e := at_ mElf
  .all [
    -- Nine words, the code's and the read-only data's.
    must 790 (.mk .ge (w4 s (aData + kLen)) (lit (4 + 72))), must 790 (le (w4 s (aData + kLen) + 84) (w8 s aLen)), put mRest (.bin .rsh (w4 s (aData + kLen) - 4) 3 - 9),
    must 791 (eq (w 0) (.lit (word "SSQPROG1"))), must 792 (eq (w 5) 3), must 793 (ne (w 7) 0), must 793 (le (w 7) (at_ mRest)), must 793 (lt (w 6) (w 7)),
    must 794 (le (w 8) (.lit 0xffffffff)), must 794 (eq (.bin .rsh (w 8 + 7) 3) (at_ mRest - w 7)), put mWords (s + lit (aData + kWords + 72)),
    must 795 (.mk .ge (at_ mLen) 104), must 795 (eq (w4 e) (.lit 0x464c457f)), must 795 (eq (w4 e 48) 3),
    -- The read-only data is a segment of its own before the code's, or there is none.
    segment 796 0 mCode mCodeLen, put mRo e, put mRoLen 0, put mI 0,
    .unless (ne (w4 e 68) 4) <| .all [put mRo (at_ mCode), put mRoLen (at_ mCodeLen), segment 797 1 mCode mCodeLen, put mI 1],
    .unless (ne (at_ mI) 0) <| must 798 (eq (w4 e 68) 1), .unless (ne (at_ mI) 1) <| must 798 (eq (w4 e 124) 1),
    must 799 (le (.lit 0x100000000) (w8 e 24)), must 799 (eq (.bin .rsh (w8 e 24 - .lit 0x100000000) 3) (w 6)),
    must 801 (eq (at_ mCodeLen) (.bin .lsh (w 7) 3)), sameBytes 802 (at_ mWords) (at_ mCode) (at_ mCodeLen),
    must 803 (eq (at_ mRoLen) (w 8)), sameBytes 804 (at_ mWords + at_ mCodeLen) (at_ mRo) (at_ mRoLen)]

/-- The vault's ledger runs the program, with the code that it has here: claims that were opened for the vault say so, and the keys in the data with the ledger's name are what the vault names. -/
def ledgerHas : Stm :=
  let c := acct 2
  let s := acct 3
  let cw (i : Nat) : Nat := aData + 8 * i
  .all [
    owned 780 c, owned 780 s, must 781 (.mk .ge (w8 c aLen) (lit (8 * claimsWords))), must 781 (eq (w8 c aData) (.lit (word "SSQCLM02"))), same 782 32 c vault (cw hVault) aKey,
    putName 0 "SSQKEYS1", hash (lit mDigest) [(lit (nameAt 0), 8), (c + lit (cw hInst), 32), (ixd + 1, ixl - 1)], same 783 32 (lit mDigest) vault 0 (aData + vExecution),
    -- An account that has enough by the ledger's rent has enough here.
    need 784 [eq (w8 c (cw (hRent + 1))) (.lit 0x3FF0000000000000), eq (w8 c (cw (hRent + 1))) (.lit 0x4000000000000000)], put mRent (w8 c (cw hRent)),
    .unless (ne (w8 c (cw (hRent + 1))) (.lit 0x4000000000000000)) <| .all [must 784 (lt (at_ mRent) (.lit 0x8000000000000000)), put mRent (at_ mRent + at_ mRent)],
    rent, must 785 (le (at_ perByteAt) (at_ mRent)),
    must 786 (.mk .ge (w8 s aLen) (lit kWords)), must 786 (eq (w8 s aData) (.lit (word "WPRGVK01"))), must 787 (eq (w1 s (aData + kSealed)) 1),
    same 788 32 s (acct 4) (aData + kWords + 8) aKey,
    put mFound 0,
    .all <| (List.range 4).map fun i =>
      let d (j : Nat) : E := .bin .or (.bin .xor (w8 c (cw (hProgram + 4 * i + j))) (w8 (acct 4) (aKey + 8 * j))) (.bin .xor (w8 c (cw (hSealed + 4 * i + j))) (w8 s (aData + kDigest + 8 * j)))
      .unless (le (w8 c (cw hPrograms)) (lit i)) <| .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) (put mFound 1),
    must 789 (eq (at_ mFound) 1), sealedIs s]

/-- Data: the digests of the keys that the vault names. Accounts: payer (signer), vault, claims opened for it, the sealed program, the program, its code, the record, System program. Where a vault trusts its
committee for what its ledger is, who opened it says so. -/
def mover : Stm :=
  let program := acct 4
  let code := acct 5
  .all [
    must 770 (eq (at_ countAt) (lit 8)), isSystem 771 (acct 7), must 772 (eq (.bin .and (ixl - 1) 31) 0), put xVault (acct 1), isVault vault, must 773 (ne (w1 vault (aData + vEntries)) 1),
    -- The runtime's records: a program names its code, and code whose authority is none is there for good.
    SealedQueue.isKey 774 program aOwner loaderKey, SealedQueue.isKey 775 code aOwner loaderKey, must 776 (eq (w8 program aLen) 36), must 777 (eq (w4 program aData) 2),
    same 778 32 program code (aData + 4) aKey, must 779 (.mk .ge (w8 code aLen) 45), must 779 (eq (w4 code aData) 3), must 779 (eq (w1 code (aData + 12)) 0),
    put mElf (code + lit (aData + 45)), put mLen (w8 code aLen - 45),
    put mNamed (.bin .or (.bin .or (field vault vExecution) (field vault (vExecution + 8))) (.bin .or (field vault (vExecution + 16)) (field vault (vExecution + 24)))),
    .unless (ne (at_ mNamed) 0) <| .all [signer 805 (acct 0), same 806 32 (acct 0) vault aKey (aData + Life.vAuthority)],
    .unless (eq (at_ mNamed) 0) ledgerHas,
    putName 0 "SSQMOVER", create (acct 0) (acct 6) [(lit (nameAt 0), 8), (vault + lit aKey, 32), (program + lit aKey, 32)] 8,
    .st .b8 (acct 6) aData (.lit (word "SSQMOVER"))]

end SolanaLift.Vault.Calls
