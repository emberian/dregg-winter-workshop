-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Queue

/-!
# Entries hidden until their place is fixed

`dsig_solana_wire::sealed`, `PanZk.Zkvm.SolanaSquaredBook.Mempool`: `SEAL` posts a commitment and an envelope (`Turn.post`), and `RESOLVE` says of the first entries that wait
what each became, in their order: one that was never hidden (`Turn.pass`), opened (`Turn.opened`), no envelope (`Turn.refused`), or out of time (`Turn.expired`). The second and
the third are the key holders' to say, by signatures over the outcomes that the runtime has checked in an instruction of the same transaction.
-/

namespace SolanaLift.Vault.SealedQueue
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opSeal := 84
def opResolve := 85

def tClear := 0
def tOpened := 1
def tNone := 2
def tExpired := 3

def maxSigners := 16
def maxMessage := 1280

/-! ## Posting -/

def qVault := own
def qI := own + 8
def qKeys := own + 512

/-- Data: lamports, who has them back, the commitment, the envelope. Accounts: payer (signer), vault, the record, System program, then the message's signers in its order. -/
def post : Stm :=
  let signers : E := at_ countAt - 4
  .all [
  must 101 (le 4 (at_ countAt)), must 100 (lt (lit 73) ixl), must 102 (le signers (lit maxSigners)), isSystem 103 (acct 3),
  put qVault (acct 1), isLive (at_ qVault), must 104 (ne (field (at_ qVault) vKeys) 0),
  -- The signers' keys, one after another.
  put qI 0, must 101 (lt (at_ qI) signers),
  .loop (
    let a := w8 (lit table + .bin .lsh (at_ qI + 4) 3)
    .all [signer 105 a, copy 32 (lit qKeys + .bin .lsh (at_ qI) 5) a 0 aKey, put qI (at_ qI + 1)]) (lt (at_ qI) signers),
  putName 0 "SSQSIGN1", hash (lit (own + 32)) [(lit (nameAt 0), 8), (lit qKeys, .bin .lsh signers 5)],
  putName 0 "SSQENVL1", hash (lit (own + 64)) [(lit (nameAt 0), 8), (ixd + 73, ixl - 73)],
  put ePayer (acct 0), put eVault (at_ qVault), put eRecord (acct 2), put eAmount (w8 ixd 1),
  copy 32 (lit eTo) (lit qKeys), zero 18 (lit eTo) 32, copy 32 (lit eBack) ixd 0 9, put eKind (lit kSealed), copy 32 (lit eWhat) ixd 0 41,
  put eMessage (lit (own + 32)), put eMessageLen 64, .call fEnqueue,
  transfer (acct 0) (acct 1) (at_ eAmount)]

/-! ## The holders' word -/

/-- `Sysvar1nstructions1111111111111111111111111` and `Ed25519SigVerify111111111111111111111111111`. -/
def instructionsKey : List UInt64 := [0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb]
def ed25519Key : List UInt64 := [0xbefb937cd6467d03, 0xff408d838f42f912, 0x648af42749747005, 0x000000804470cafc]

def isKey (r : Nat) (a : E) (o : Nat) (k : List UInt64) : Stm := .all <| k.zipIdx.map fun (w, i) => must r (eq (w8 a (o + 8 * i)) (.lit w))

/-- The word that is signed: a tag, the vault, the first entry's number and the digest of the outcomes. -/
def wWord := own + 1024
def wVault := own
def wData := own + 40
def wLen := own + 48
def wI := own + 56
def wEntry := own + 64
def wKey := own + 72
def wK := own + 80
def wFound := own + 88
def wSeen := own + 96
def wHolders := own + 104
def wN := own + 112
def wSys := own + 120
def wCount := own + 128
def wEnd := own + 136

/-- `wHolders` are the `wN` keys of a roster of `n`, whose hash under `tag` is in the vault at `root`, and `t` of them signed the `len` bytes at `wWord` in the instruction of the transaction
whose number is byte `i` of the data: every signature there is of one of them and of those bytes. -/
def vouchedBy (tag : String) (i : Nat) (n t : E) (root len : Nat) : Stm :=
  let sysd := at_ wSys + lit aData
  let o (k : Nat) : E := w2 (at_ wEntry) (2 * k)
  .all [
    must 120 (eq (at_ wN) n),
    putName 0 tag, hash (lit (own + 160)) [(lit (nameAt 0), 8), (at_ wHolders, .bin .lsh (at_ wN) 5)],
    same 121 32 (lit (own + 160)) (at_ wVault) 0 root,
    isKey 122 (at_ wSys) aKey instructionsKey,
    -- The instructions of the transaction: how many, where each is; and of one its accounts, its program and its data.
    must 123 (lt (w1 ixd i) (w2 sysd)),
    put wData (sysd + w2 (sysd + .bin .lsh (w1 ixd i) 1) 2),
    put wData (at_ wData + 2 + w2 (at_ wData) * 33),
    isKey 124 (at_ wData) 0 ed25519Key,
    put wLen (w2 (at_ wData) 32), put wData (at_ wData + 34),
    must 125 (ne (at_ wLen) 0), put wCount (w1 (at_ wData)),
    must 126 (le (2 + at_ wCount * 14) (at_ wLen)),
    put wI 0, put wSeen 0, put wEntry (at_ wData + 2),
    .unless (eq (at_ wCount) 0) <| .loop (.all [
        -- Signature, key and message are all in this instruction.
        must 127 (eq (o 1) 0xffff), must 127 (eq (o 3) 0xffff), must 127 (eq (o 6) 0xffff),
        must 128 (le (o 2 + 32) (at_ wLen)), must 128 (le (o 4 + o 5) (at_ wLen)),
        must 129 (eq (o 5) (lit len)), same 129 len (at_ wData + o 4) (lit wWord),
        -- Whose it is: the first key that it is.
        put wK 0, put wFound 0, put wKey (at_ wHolders),
        .unless (eq (at_ wN) 0) <| .loop (
          let d (j : Nat) : E := .bin .xor (w8 (at_ wData + o 2) (8 * j)) (w8 (at_ wKey) (8 * j))
          .all [
            .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| .unless (ne (at_ wFound) 0) <| put wFound (.bin .lsh 1 (at_ wK)),
            put wK (at_ wK + 1), put wKey (at_ wKey + 32)]) (lt (at_ wK) (at_ wN)),
        must 130 (ne (at_ wFound) 0),
        put wSeen (.bin .or (at_ wSeen) (at_ wFound)),
        put wEntry (at_ wEntry + 14), put wI (at_ wI + 1)]) (lt (at_ wI) (at_ wCount)),
    -- How many.
    put wK 0,
    .unless (eq (at_ wSeen) 0) <| .loop (
      put wK (at_ wK + .bin .and (at_ wSeen) 1) ++ put wSeen (.bin .rsh (at_ wSeen) 1)) (ne (at_ wSeen) 0),
    must 131 (le t (at_ wK))]

/-- The key holders' word, of 80 bytes. -/
def vouched : Stm := vouchedBy "SSQHOLD1" 1 (w1 (at_ wVault) (aData + vHoldersN)) (w1 (at_ wVault) (aData + vHoldersT)) (aData + vHolders) 80

/-! ## Turns -/

def rAt := own + 200
def rI := own + 208
def rRecord := own + 216
def rOut := own + 224
def rEnd := own + 232
def rTag := own + 240
def rLate := own + 248
def rKey := own + 256
def rMsg := own + 264
def rMsgLen := own + 272
def rSaid := own + 280
def rChain := own + 288
def rSalt := own + 320
def rDigest := own + 352
def rMine := own + 384

/-- The salt that an opened message goes on under, at `rSalt`: its own, when those whose keys it begins with are those who sent the entry, else zero.

A message begins with how many sign, two more counts and how many keys; the keys follow. -/
def openedSalt : Stm :=
  let m := at_ rMsg
  let d (i : Nat) : E := .bin .xor (w8 (lit rDigest) (8 * i)) (w8 (at_ rRecord) (aData + depositLen + 8 * i))
  .all [
    zero 32 (lit rSalt), put rMine 0,
    .unless (lt (at_ rMsgLen) 4) <| .unless (.mk .ge (w1 m 3) 0x80) <| .unless (lt (at_ rMsgLen) (4 + w1 m 3 * 32)) <|
      .unless (eq (w1 m) 0) <| .unless (.mk .ge (w1 m) 0x80) <| .unless (lt (w1 m 3) (w1 m)) <| .all [
        putName 0 "SSQSIGN1", hash (lit rDigest) [(lit (nameAt 0), 8), (m + 4, .bin .lsh (w1 m) 5)],
        .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put rMine 1],
    .unless (ne (at_ rMine) 1) <| .all [
      begin fAbsorb "solana-squared.tx/v1", part fAbsorb m (at_ rMsgLen), finish fPermute, copy 32 (lit rSalt) (lit lanes)]]

/-- The sealed entry goes on as a call under the salt at `rSalt`. -/
def asCall : Stm := .all [
  .st .b8 (at_ rRecord) (aData + dKind) (lit kCall),
  compress fPermute (at_ rRecord) (at_ rRecord) (lit rSalt) (aData + dData) (aData + dBack) 0]

/-- Which outcome an entry may have: a clear one passes, and a hidden one is opened in time or refused on the holders' word, or has expired after it. It writes nothing. -/
def turnTests : Stm :=
  let kind : E := w8 (at_ rRecord) (aData + dKind)
  .all [
    need 144 [ne (at_ rTag) (lit tClear), ne kind (lit kSealed)], need 145 [eq (at_ rTag) (lit tClear), eq kind (lit kSealed)],
    need 146 [ne (at_ rTag) (lit tOpened), eq (at_ rLate) 0], need 147 [ne (at_ rTag) (lit tOpened), ne (at_ rSaid) 0],
    need 152 [ne (at_ rTag) (lit tNone), ne (at_ rSaid) 0], need 154 [ne (at_ rTag) (lit tExpired), eq (at_ rLate) 1]]

/-- One entry, the next one that waits, becomes what the next outcome says. -/
def turn : Stm :=
  let r := at_ rRecord
  let v := at_ wVault
  let left : E := at_ rEnd - at_ rOut
  .all [
    put rRecord (w8 (lit table + .bin .lsh (at_ rI) 3)),
    must 140 (ne (at_ rOut) (at_ rEnd)), put rTag (w1 (at_ rOut)), put rOut (at_ rOut + 1), must 141 (le (at_ rTag) (lit tExpired)),
    -- The vault's entry of this number: the program made it at this address.
    putName 0 "SSQDEPST", findPda [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit rAt, 8)], isPda 142 r, owned 143 r, must 156 (.mk .ge (w8 r aLen) (lit depositLen)), must 155 (eq (w8 r aData) (.lit (word "SSQDEPST"))),
    put rLate 0, put rSalt (w8 r (aData + dSlot)),
    -- A slot past the largest is never reached.
    .unless (lt (.lit 0xffffffffffffffff - at_ rSalt) (field v vKeys)) <| .unless (le slotNow (at_ rSalt + field v vKeys)) <| put rLate 1,
    turnTests,
    .unless (ne (at_ rTag) (lit tOpened)) <| .all [
      -- Who sent it is after the entry.
      must 157 (.mk .ge (w8 r aLen) (lit (depositLen + 32))),
      must 148 (le 34 left), put rKey (at_ rOut), put rMsgLen (w2 (at_ rOut) 32), put rMsg (at_ rOut + 34), put rOut (at_ rOut + 34),
      must 148 (le (at_ rMsgLen) left), put rOut (at_ rOut + at_ rMsgLen), must 149 (le (at_ rMsgLen) (lit maxMessage)),
      putName 0 "SSQSEAL1",
      hash (lit rDigest) [(lit (nameAt 0), 8), (v + lit aKey, 32), (r + lit (aData + depositLen), 32), (at_ rKey, 32), (at_ rMsg, at_ rMsgLen)],
      same 150 32 (lit rDigest) r 0 (aData + dData),
      openedSalt, asCall],
    .unless (ne (at_ rTag) (lit tNone)) <| .all [zero 32 (lit rSalt), asCall],
    .unless (ne (at_ rTag) (lit tExpired)) <| .all [zero 32 (lit rSalt), asCall],
    -- Its link: the chain is of what the entries became.
    link (lit rChain) (lit rChain) (lit rAt) (r + lit (aData + dAmount)) (r + lit (aData + dTo)) (r + lit (aData + dKind)) (r + lit (aData + dData)),
    copy 32 r (lit rChain) (aData + dChain) 0,
    put rAt (at_ rAt + 1), put rI (at_ rI + 1)]

/-- Data: which instruction has the holders' signatures, how many holders and their keys, or two zeros where no outcome is theirs to say; then the outcomes. Accounts: vault,
instructions sysvar, the entries' records in their order. Anybody's call, also at a frozen vault. -/
def resolve : Stm := .all [
  must 110 (le (lit 3) (at_ countAt)), must 111 (le 3 ixl), put wVault (acct 0), put wSys (acct 1), isVault (at_ wVault),
  put wN (w1 ixd 2), put wHolders (ixd + 3), must 112 (le (at_ wN) 32), must 113 (le (3 + .bin .lsh (at_ wN) 5) ixl),
  put rOut (ixd + 3 + .bin .lsh (at_ wN) 5), put rEnd (ixd + ixl),
  -- The difference is of a count that is no more than the entries, whatever the vault says.
  put rAt (field (at_ wVault) vResolved), must 114 (le (at_ rAt) (field (at_ wVault) vDeposits)), must 114 (le (at_ countAt - 2) (field (at_ wVault) vDeposits - at_ rAt)),
  put rSaid (at_ wN),
  .unless (eq (at_ wN) 0) <| .all [
    put wWord (.lit (word "SSQOPEN1")), copy 32 (lit (wWord + 8)) (at_ wVault) 0 aKey, put (wWord + 40) (at_ rAt),
    hash (lit (wWord + 48)) [(at_ rOut, at_ rEnd - at_ rOut)],
    vouched],
  clock, copy 32 (lit rChain) (at_ wVault) 0 (aData + vChain), put rI 2,
  .loop turn (lt (at_ rI) (at_ countAt)),
  must 115 (eq (at_ rOut) (at_ rEnd)),
  .st .b8 (at_ wVault) (aData + vResolved) (at_ rAt), copy 32 (at_ wVault) (lit rChain) (aData + vChain) 0]

end SolanaLift.Vault.SealedQueue
