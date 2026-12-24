-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Queue

/-!
# Accounts that go down to a vault's instance and come home

`dsig_solana_wire::crossing`, `PanZk.Zkvm.AccountHomes`. An account leaves in two steps, `TAKE` and `SEAL`, between which its program gives it to the bridge (`Step.leave`): what
is left is a shell with the number of the departure, which is the deposit's and so one that no other has. It lands (`LAND`, `Step.land`) by an exit whose digest has that number
in it, or by the exit that gives that deposit back; out of a dead instance by its place in the last state (`ESCAPE`, `Step.escape`), or as it left when no batch took it in
(`RECLAIM`, `Step.reclaim`). `BACK` gives it to its program.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opTake := 70
def opSeal := 71
def opLand := 72
def opBack := 73
def opEscape := 74
def opReclaim := 75

/-! ## The shell -/

def sVault := 8
def sKey := 40
def sOwner := 72
def sPayer := 104
def sLander := 136
def sGrowth := 168
def sMark := 176
def sPhase := 184
def sData := 192

def pTaken := 1
def pAway := 2
def pHome := 3
def pFetched := 4
/-- The longest account that crosses. -/
def maxData := growth - sData

def shellTag : UInt64 := word "SSQSHELL"

/-- The words of these handlers. Pointers to the accounts first. -/
def xKey := own
def xSigner := own + 8
def xPayer := own + 16
def xShell := own + 24
def xVault := own + 32
def xRecord := own + 40
def xLander := own + 48
def xAmount := own + 56
def xEmpty := own + 64
/-- An account's bytes and their number. -/
def xBytes := own + 72
def xLen := own + 80
def xOwner := own + 88
/-- Whether what lands is told anew, and else as it left. -/
def xTold := own + 96
def xMark := own + 104
def xAt := own + 112
def xLeft := own + 120
def xBatch := own + 128
def xFrom := own + 136
def xMover := own + 144
def xNeed := own + 152
def xBump := own + 160
def xTo := own + 168
def xSponsor := own + 176
/-- A digest, twice. -/
def xDigest := own + 192
def xNode := own + 224

def key := at_ xKey
def shell := at_ xShell
def vault := at_ xVault
def sf (o : Nat) : Nat := aData + o

/-- The shell is that of the account: only `TAKE` makes an account at its address, and only for that one. -/
def isShell : Stm := .all [
  owned 200 shell, must 201 (.mk .ge (w8 shell aLen) (lit sData)), must 202 (eq (w8 shell (sf 0)) (.lit shellTag)), same 203 32 shell key (sf sKey) aKey]
def ofVault : Stm := same 204 32 shell vault (sf sVault) aKey
def inPhase (r n : Nat) : Stm := must r (eq (w1 shell (sf sPhase)) (lit n))

def tokenKeys : List (List UInt64) := [
  [0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a],
  [0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe]]

/-- Of each two of these accounts, by their numbers, one is not the other: who sends an instruction may name one twice. -/
def apart (r : Nat) (ps : List (Nat × Nat)) : Stm := .all <| ps.map fun (i, j) => must r (ne (acct i) (acct j))

/-- Whether the owner in the shell is a token program, as 1 or 0. -/
def tokens (out : Nat) : Stm := .all <| put out 0 :: tokenKeys.map fun k =>
  let d (i : Nat) : E := .bin .xor (w8 shell (sf sOwner + 8 * i)) (.lit (k.getD i 0))
  .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) (put out 1)

/-- The digest a ledger keeps of an account that is away under `mark`: at `lanes`. -/
def marked (mark owner bytes len : E) : Stm := .all [
  begin fAbsorb "solana-squared.guest/v1", absorbWord fAbsorb 8, absorbWord fAbsorb mark, part fAbsorb owner 32, part fAbsorb bytes len, finish fPermute]

/-- `signer` signs, and is the address of the program `owner` for that, of the seed `crossing` and the bump at `xBump`. -/
def signs (owner : E) : Stm := .all [
  signer 210 (at_ xSigner), putName 0 "crossing", slicesOf [(lit (nameAt 0), 8), (lit xBump, 1)],
  .sys sysCreatePda [lit slices, 2, owner, lit pdaAt], isPda 211 (at_ xSigner)]

/-- The accounts of `owner` cross to the vault: the record `m` says so. -/
def crosses (m owner : E) : Stm := .all [
  owned 212 m, putName 0 "SSQMOVER", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (owner, 32)], isPda 213 m]

/-! ## Leaving -/

/-- The bridge has a copy of the account in a new shell, one shell an account. -/
def copied : Stm := .all [
  putName 0 "SSQSHELL", create (at_ xPayer) shell [(lit (nameAt 0), 8), (key + lit aKey, 32)] (w8 key aLen + lit sData),
  .st .b8 shell (sf 0) (.lit shellTag), copy 32 shell vault (sf sVault) aKey, copy 32 shell key (sf sKey) aKey, copy 32 shell key (sf sOwner) aOwner,
  copy 32 shell (at_ xPayer) (sf sPayer) aKey, .st .b1 shell (sf sPhase) (lit pTaken),
  copyN (shell + lit (sf sData)) (key + lit aData) (w8 key aLen)]

/-- The account goes into the vault's queue: its program has given it up. -/
def sealedIn : Stm := .all [
  -- Four that are none of them another.
  must 226 (ne (at_ xPayer) key), must 227 (ne (at_ xRecord) key), must 228 (ne (at_ xRecord) shell), isShell, inPhase 220 pTaken, ofVault, owned 221 key, must 222 (eq (w8 key aLen) 0), put xAmount (w8 key aLamports), rent,
  -- What it needs here when it is home again.
  .unless (eq (.bin .or (.bin .or (w8 shell (sf sOwner)) (w8 shell (sf sOwner + 8))) (.bin .or (w8 shell (sf sOwner + 16)) (w8 shell (sf sOwner + 24)))) 0) <|
    must 223 (le (least (w8 shell aLen - lit sData)) (at_ xAmount)),
  isLive vault, put xMark (field vault vDeposits),
  marked (at_ xMark) (shell + lit (sf sOwner)) (shell + lit (sf sData)) (w8 shell aLen - lit sData), copy 32 (lit xDigest) (lit lanes),
  put ePayer (at_ xPayer), put eVault vault, put eRecord (at_ xRecord), put eAmount (at_ xAmount), copy 32 (lit eTo) key 0 aKey, zero 18 (lit eTo) 32,
  copy 32 (lit eBack) shell 0 aKey, put eKind (lit kAccount), copy 32 (lit eWhat) (lit xDigest),
  -- The digest is in the record as well, where whoever runs the ledger reads it.
  put eMessage (lit xDigest), put eMessageLen 32, .call fEnqueue,
  .st .b8 shell (sf sMark) (at_ xMark), .st .b1 shell (sf sPhase) (lit pAway),
  -- The address stays taken for what an empty account costs, which its payer gets back.
  rent, transfer (at_ xPayer) key (least 0), debit 224 key (at_ xAmount), credit 225 vault (at_ xAmount)]

/-- Data: the bump of the program's signing address. Accounts: the account, that address (signer), payer (signer), shell, vault, the record that the program's accounts cross,
System program. Of an address where nothing is: no data, the address itself for the one that signs, and the record of the deposit in place of the program's. -/
def take : Stm := .all [
  must 230 (eq (at_ countAt) 7), put xKey (acct 0), put xSigner (acct 1), put xPayer (acct 2), put xShell (acct 3), put xVault (acct 4), put xRecord (acct 5),
  isSystem 231 (acct 6), must 232 (le ixl 2), must 242 (ne shell key), put xEmpty 0,
  .unless (ne ixl 1) <| .all [
    signer 233 key, sameKey 234 (at_ xSigner) key, allZero 235 32 key aOwner, must 236 (eq (w8 key aLen) 0), put xEmpty 1],
  isLive vault,
  -- Who reads a vault of entries alone has Solana's instructions, and an account's bytes are in none of them.
  must 237 (ne (w1 vault (aData + vEntries)) 1),
  must 238 (eq (w1 key aExecutable) 0), must 239 (ne (w1 key aWritable) 0), must 240 (le (w8 key aLen) (lit maxData)), must 241 (ne (w8 key aLamports) 0),
  .unless (eq (at_ xEmpty) 1) <| .all [put xBump (w1 ixd 1), signs (key + lit aOwner), crosses (at_ xRecord) (key + lit aOwner)],
  copied,
  .unless (ne (at_ xEmpty) 1) <| .all [assignToMe key, .call fSealedIn]]
where fSealedIn := 6

/-- Accounts: the account, payer (signer), shell, vault, the record of the deposit, System program. -/
def seal_ : Stm := .all [
  must 230 (eq (at_ countAt) 6), must 232 (eq ixl 1), put xKey (acct 0), put xPayer (acct 1), put xShell (acct 2), put xVault (acct 3), put xRecord (acct 4),
  isSystem 231 (acct 5), sealedIn]

/-! ## Home -/

/-- The account at `key` is home with `xAmount` lamports, which are out of the vault, and, when `xTold`, with the owner at `xOwner` and the `xLen` bytes at `xBytes`. `xLander` pays for
a shell that grows. Of a token account the shell has all of it until it is fetched. -/
def landedF : Stm := .all [
  tokens xNeed,
  .unless (eq (at_ xNeed) 0) <| .all [
    .unless (ne (at_ xTold) 1) <| .all [
      -- It is of the mint whose tokens it left here.
      same 250 32 (at_ xOwner) shell 0 (sf sOwner), must 251 (eq (at_ xLen) 165), same 252 32 (at_ xBytes) shell 0 (sf sData),
      must 253 (eq (w8 shell aLen) (lit (sData + 165))), copyN (shell + lit (sf sData)) (at_ xBytes) (at_ xLen)],
    .st .b8 shell (sf sLander) (at_ xAmount), .st .b1 shell (sf sPhase) (lit pHome), credit 254 shell (at_ xAmount)],
  .unless (ne (at_ xNeed) 0) <| .all [
    .unless (ne (at_ xTold) 1) <| .all [
      must 256 (le (at_ xLen) (lit maxData)), rent, put xNeed 0,
      .unless (le (least (at_ xLen + lit sData)) (w8 shell aLamports)) <| put xNeed (least (at_ xLen + lit sData) - w8 shell aLamports),
      -- Who pays has no data, as the System program asks of whoever gives lamports.
      .unless (eq (at_ xNeed) 0) <| .all [must 257 (eq (w8 (at_ xLander) aLen) 0), transfer (at_ xLander) shell (at_ xNeed)],
      .st .b8 shell aLen (at_ xLen + lit sData),
      copy 32 shell (at_ xOwner) (sf sOwner) 0, copyN (shell + lit (sf sData)) (at_ xBytes) (at_ xLen),
      copy 32 shell (at_ xLander) (sf sLander) aKey, .st .b8 shell (sf sGrowth) (at_ xNeed)],
    .st .b1 shell (sf sPhase) (lit pHome), credit 255 key (at_ xAmount)]]

/-- What the data at `xAt`, of which `xLeft` bytes are left, brings: in itself after a 0, or in the account `xFrom` after a 1 and where they begin and how many. -/
def brought : Stm := .all [
  must 260 (ne (at_ xLeft) 0), put xNeed (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1), must 261 (le (at_ xNeed) 1),
  .unless (ne (at_ xNeed) 0) <| put xBytes (at_ xAt) ++ put xLen (at_ xLeft),
  .unless (ne (at_ xNeed) 1) <| .all [
    must 262 (eq (at_ xLeft) 8), must 263 (le (w4 (at_ xAt) + w4 (at_ xAt) 4) (w8 (at_ xFrom) aLen)),
    put xBytes (at_ xFrom + lit aData + w4 (at_ xAt)), put xLen (w4 (at_ xAt) 4)],
  must 264 (le (at_ xLen) (lit maxData))]

/-- The account that has the bytes is none that is written before they are copied: what lands would be other bytes than those that the exit or the state is of. An account given twice has one
header, so its address says which it is. -/
def fromApart (r : Nat) (written : List E) : Stm := .all <| written.map fun a => must r (ne (at_ xFrom) a)

/-- Whose an account comes home as, the next 32 bytes: its program's when it left; nobody's; or another program's, whose accounts cross to the vault too, as the account number `mover` says. -/
def ownerOf (mover : E) : Stm :=
  let d (i : Nat) : E := .bin .xor (w8 (at_ xOwner) (8 * i)) (w8 shell (sf sOwner + 8 * i))
  .all [
    must 265 (.mk .ge (at_ xLeft) 32), put xOwner (at_ xAt), put xAt (at_ xAt + 32), put xLeft (at_ xLeft - 32),
    .unless (eq (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <|
      .unless (eq (.bin .or (.bin .or (w8 (at_ xOwner)) (w8 (at_ xOwner) 8)) (.bin .or (w8 (at_ xOwner) 16) (w8 (at_ xOwner) 24))) 0) <| .all [
        must 266 (lt mover (at_ countAt)), put xMover (w8 (lit table + .bin .lsh mover 3)), crosses (at_ xMover) (at_ xOwner)]]

/-- Fields of a claim, after the opcode: the batch, the exit's place in it, lamports, kind, data and path; and of a batch's record. -/
def cSeq := 1
def cIndex := 9
def cAmount := 13
def cKind := 21
def cWhat := 29
def cPath := 61
def claimLen := cPath + 32 * 8
def bExits := 40
def bPayer := 104
def bLeft := 136
def bClaimed := 144
def batchLen := bClaimed + 32

/-- The batch whose number the claim has, a record of this program, and a place in it. -/
def exitPlace : Stm := .all [
  isVault vault, putName 0 "SSQBATCH", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (ixd + lit cSeq, 8)], isPda 270 (at_ xBatch), owned 271 (at_ xBatch),
  must 272 (lt (w4 ixd cIndex) 256), must 273 (eq (w8 (at_ xBatch) aLen) (lit batchLen))]

/-- The root of the claim's path from the leaf that is its exit to the 32 bytes at `xTo`: at `xNode`. -/
def exitRootF : Stm := .all [
  putName 1 "SSQEXIT2",
  hash (lit xNode) [(lit (nameAt 1), 8), (vault + lit aKey, 32), (ixd + lit cSeq, 8), (ixd + lit cIndex, 4), (at_ xTo, 32), (ixd + lit cAmount, 8), (ixd + lit cKind, 8), (ixd + lit cWhat, 32)],
  putName 1 "SSQENOD1",
  .all <| (List.range 8).map fun l =>
    let sib : E := ixd + lit (cPath + 32 * l)
    let odd := Test.mk .ne (.bin .and (.bin .rsh (w4 ixd cIndex) (lit l)) 1) 0
    .all [
      slicesOf [(lit (nameAt 1), 8), (lit xNode, 32), (sib, 32)],
      .unless odd.not <| slicesOf [(lit (nameAt 1), 8), (sib, 32), (lit xNode, 32)],
      .sys sysKeccak [lit slices, 3, lit xNode]]]

/-- The exit is claimed, for the first time: its lamports are at `xAmount`, and `xLeft` is what the batch still has to pay. -/
def exitTaken : Stm :=
  let batch := at_ xBatch
  let bit : E := .bin .and (.bin .rsh (w1 (batch + .bin .rsh (w4 ixd cIndex) 3) (sf bClaimed)) (.bin .and (w4 ixd cIndex) 7)) 1
  .all [
    must 275 (eq bit 0), same 276 32 (at_ xSponsor) batch aKey (sf bPayer),
    .st .b1 (batch + .bin .rsh (w4 ixd cIndex) 3) (sf bClaimed)
      (.bin .or (w1 (batch + .bin .rsh (w4 ixd cIndex) 3) (sf bClaimed)) (.bin .lsh 1 (.bin .and (w4 ixd cIndex) 7))),
    put xAmount (w8 ixd cAmount), must 277 (le (at_ xAmount) (w8 batch (sf bLeft))), put xLeft (w8 batch (sf bLeft) - at_ xAmount),
    .st .b8 batch (sf bLeft) (at_ xLeft),
    -- Exits come out of what batches were let pay, never out of deposits no batch took yet.
    must 278 (le (at_ xAmount) (.lit 0xffffffffffffffff - field vault vClaimed)), must 279 (le (field vault vClaimed + at_ xAmount) (field vault vExited)),
    .st .b8 vault (aData + vClaimed) (field vault vClaimed + at_ xAmount)]

/-- One exit of a settled batch, to the 32 bytes at `xTo`, is claimed. -/
def takeExit : Stm := .all [exitPlace, .call fExitRoot, same 274 32 (lit xNode) (at_ xBatch) 0 (sf bExits), exitTaken]
where fExitRoot := 9

/-- Where the accounts of `land` are noted. -/
def landNotes : List (Nat × Nat) := [(xLander, 0), (xVault, 1), (xBatch, 2), (xSponsor, 3), (xKey, 4), (xShell, 5), (xFrom, 7)]
def note (l : List (Nat × Nat)) : Stm := .all <| l.map fun (x, i) => put x (acct i)

/-- What `land` asks of what it is given. It writes nothing. -/
def landTests : Stm := .all [
  must 280 (.mk .ge (at_ countAt) 8), must 281 (.mk .ge ixl (lit claimLen)), signer 282 (at_ xLander), fromApart 289 [vault, at_ xBatch, shell], isShell, inPhase 283 pAway, ofVault,
  need 284 [eq (w8 ixd cKind) (lit kAccount), eq (w8 ixd cKind) (lit kBack)],
  -- A departure given back is this shell's.
  need 287 [ne (w8 ixd cKind) (lit kBack), eq (w8 ixd cWhat) (w8 shell (sf sMark))],
  -- None of those that give or get lamports is the vault, the batch's record or the shell.
  apart 292 [(0, 1), (3, 1), (4, 1), (0, 2), (3, 2), (4, 2), (0, 5), (3, 5), (4, 5)]]

/-- Data: a claim, then, unless the exit gives the departure back, the account's owner and its bytes. Accounts: lander (signer), vault, batch record, who paid for it, the account, shell,
System program, the account that has the bytes, and the record that the accounts of a new owner cross. -/
def land : Stm := note landNotes ++ (landTests ++ .all [
  .unless (ne (w8 ixd cKind) (lit kAccount)) <| .all [
    -- The account as it is now, of this shell's number.
    put xAt (ixd + lit claimLen), put xLeft (ixl - lit claimLen), ownerOf 8, brought,
    marked (w8 shell (sf sMark)) (at_ xOwner) (at_ xBytes) (at_ xLen), same 285 32 (lit lanes) ixd 0 cWhat, put xTo (key + lit aKey), put xTold 1],
  .unless (ne (w8 ixd cKind) (lit kBack)) <| .all [
    -- This shell's departure given back, whose bytes it has.
    must 286 (eq ixl (lit claimLen)), allZero 287 24 ixd (cWhat + 8), put xTo (shell + lit aKey), put xTold 0],
  takeExit, put xEmpty (at_ xLeft), debit 288 vault (at_ xAmount), .call fLanded,
  .unless (ne (at_ xEmpty) 0) <| close (at_ xBatch) (at_ xSponsor)])
where fLanded := 7

/-- The shell goes, and what was paid for it back to who paid. -/
def closed : Stm := .all [
  .unless (eq (w8 shell (sf sGrowth)) 0) <| .all [
    put xNeed (w8 shell (sf sGrowth)), debit 290 shell (at_ xNeed), credit 291 (at_ xLander) (at_ xNeed)],
  close shell (at_ xPayer)]

/-- Data: the bump of the program's signing address; none of an empty address, which goes to the System program. Accounts: the account, that address (signer), shell, who paid for the
shell, who paid for its growth. The first call gives the account to its program, the second closes the shell. -/
def back : Stm :=
  let nobodys : E := .bin .or (.bin .or (w8 shell (sf sOwner)) (w8 shell (sf sOwner + 8))) (.bin .or (w8 shell (sf sOwner + 16)) (w8 shell (sf sOwner + 24)))
  .all [
    must 300 (eq (at_ countAt) 5), put xKey (acct 0), put xSigner (acct 1), put xShell (acct 2), put xPayer (acct 3), put xLander (acct 4), isShell,
    must 301 (le ixl 2), put xEmpty 0, .unless (ne nobodys 0) <| put xEmpty 1,
    .unless (ne ixl 1) <| must 302 (eq (at_ xEmpty) 1),
    .unless (ne ixl 2) <| put xBump (w1 ixd 1) ++ signs (shell + lit (sf sOwner)),
    same 303 32 (at_ xPayer) shell aKey (sf sPayer),
    .unless (eq (w8 shell (sf sGrowth)) 0) <| same 304 32 (at_ xLander) shell aKey (sf sLander),
    need 305 [eq (w1 shell (sf sPhase)) (lit pHome), eq (w1 shell (sf sPhase)) (lit pFetched)],
    put xTold (w1 shell (sf sPhase)),
    .unless (ne (at_ xTold) (lit pFetched)) closed,
    .unless (ne (at_ xTold) (lit pHome)) <| .all [
      owned 306 key, must 309 (eq (w8 key aLen) 0), rent,
      -- What keeping the address cost goes back, but for what the account needs to be kept at its size here.
      put xLen (w8 shell aLen - lit sData), put xNeed 0,
      .unless (le (w8 key aLamports) (least (at_ xLen))) <| put xNeed (w8 key aLamports - least (at_ xLen)),
      .unless (le (at_ xNeed) (least 0)) <| put xNeed (least 0),
      debit 307 key (at_ xNeed), credit 308 (at_ xPayer) (at_ xNeed),
      -- Room it was given below and no program: zeros, as the rest of its place in the input is.
      .unless (ne (at_ xEmpty) 1) <| .st .b8 key aLen (at_ xLen),
      copy 32 key shell aOwner (sf sOwner),
      .unless (ne (at_ xEmpty) 1) closed,
      .unless (eq (at_ xEmpty) 1) <| .st .b1 shell (sf sPhase) (lit pFetched)]]

/-! ## Out of a dead instance -/

/-- `amount` more of the `most` lamports the vault has for what the field `o` counts, out of the vault for the caller to give. -/
def draw (o : Nat) (amount most : E) : Stm := .all [
  must 310 (le amount (.lit 0xffffffffffffffff - field vault o)), must 311 (le (field vault o + amount) most),
  .st .b8 vault (aData + o) (field vault o + amount), debit 312 vault amount]

def reclaimNotes : List (Nat × Nat) := [(xVault, 0), (xRecord, 1), (xLander, 2), (xKey, 3), (xShell, 4)]

/-- What `reclaim` asks of what it is given. It writes nothing. -/
def reclaimTests : Stm :=
  let r := at_ xRecord
  .all [
    must 320 (eq (at_ countAt) 5), must 321 (eq ixl 1), isFrozen vault, isShell, inPhase 322 pAway, ofVault,
    owned 323 r, must 324 (.mk .ge (w8 r aLen) (lit depositLen)), must 325 (eq (w8 r aData) (.lit (word "SSQDEPST"))),
    -- The record is of this departure, and no batch took it in.
    must 327 (eq (w8 r (aData + dKind)) (lit kAccount)), must 328 (eq (w8 r (aData + dIndex)) (w8 shell (sf sMark))),
    must 329 (.mk .ge (w8 shell (sf sMark)) (field vault vInbox)), same 330 32 (at_ xLander) r aKey (aData + dPayer),
    must 331 (le (field vault vTaken) (field vault vDeposited)),
    -- The vault is none of those that lamports go to.
    must 332 (ne key vault), must 333 (ne (at_ xLander) vault)]

/-- Accounts: vault, the record of the deposit, who paid for it, the account, shell. As it left. -/
def reclaim : Stm :=
  let r := at_ xRecord
  note reclaimNotes ++ (reclaimTests ++ .all [
    putName 0 "SSQDEPST", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (r + lit (aData + dIndex), 8)], isPda 326 r, put xAmount (w8 r (aData + dAmount)),
    draw vReclaimed (at_ xAmount) (field vault vDeposited - field vault vTaken), put xTold 0, .call fLanded, close r (at_ xLander)])
where fLanded := 7

end SolanaLift.Vault.Crossing
