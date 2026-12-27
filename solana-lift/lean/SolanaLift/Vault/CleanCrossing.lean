-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean

/-!
# Accounts that go down to a proof vault's ledger and come home (`crossing.so`)

The vault of a proof network has seven instructions (`Clean`), and none of them moves an account. This program has the accounts of other programs while they are in
the ledger. It keeps the shell of `Crossing` (the account's bytes, the number of its departure, its phase) and asks the vault for what the vault does: an entry of
its queue, the close of one, and the ways out of a frozen vault. It calls the System program, SPL Token and the program that owns the vault it is given, and no other.

**An entry does not say who made it.** `Clean.enqueue` records what it is told, and whoever sends it chooses `refund_to`, `l2_recipient` and the payload. The one field
that nobody chooses freely is `mint` with an amount: the vault checks that so many tokens came into its reserve. So this program has a mint for each vault, at
`[SSQXTIKT, vault]`, of which the mint's address is its own authority, and it mints one ticket for each departure and gives it to the vault with the entry.
An entry of that mint is a departure that this program made; an entry of any other mint that names an account is a deposit.

**Going down.** `TAKE` and `SEAL` are the program's, as in `Crossing`: between them it empties its account and gives it up. They are what `solana_crossing::cross`
sends, and neither knows of the vault's queue. `SEND`, by whoever paid for the shell, puts the account in the queue as two entries: its lamports (entry `mark - 1`,
which the vault's reserve counts), and the ticket (entry `mark`) with `SSQXACC1`, the owner and the digest `marked mark owner data`. The bytes stay in the shell.

**Coming home.** The ledger's exit for an account is a call of this program by the ledger's bridge: `LAND`, which the trampoline makes with the address
`[SSQCALLR, vault, bridge]` signing, and which the vault paid the account's lamports for. It has the digest of what the account became, or says that the departure
is given back. `FILL`, anybody's, gives the bytes of that digest. `BACK` is the program's again. Out of a frozen vault: `RECLAIM` where no batch took the departure in
(the vault's instruction 6 gives the lamports back to the shell), `ESCAPE` by a receipt of the last state (instruction 7 pays the account).

The entry of the lamports names the shell to have what it cost back, and every way home closes that entry before the account is home, so the shell is closed with
all that was paid for it.
-/

namespace SolanaLift.Vault.CleanCrossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opMover := 76
def opOpen := 79
def opSend := 80
def opFill := 81
def opEscapeBelow := 82

/-- The program has the account and no entry is made yet; and the digest of what comes home is known and its bytes are not. -/
def pSealed := 5
def pLanded := 6

/-! ## Words and room of these handlers -/

/-- The vault's program, the ticket's mint, and the bump of the mint's address. -/
def zVp := own + 264
def zMint := own + 272
def zBump := own + 280

/-- An instruction of another program with up to sixteen accounts: theirs, what the runtime reads of each, and its data. -/
def zBase : Nat := own + 8192
def zMetas := zBase
def zInfos := zBase + 256
def zData := zBase + 1152
example : zData + 512 ≤ heap + 32768 ∧ Clean.cEffRecip + 64 ≤ zBase ∧ xNode + 32 ≤ zVp ∧ zBump + 8 ≤ tokenAt := by decide

/-- Account `i` of the instruction is the one with the header `a`. -/
def zAccount (i : Nat) (a : E) (writable signs : Bool) : Stm :=
  let m := zMetas + 16 * i
  let f := zInfos + 56 * i
  .all [put m (a + lit aKey), .st .b1 (lit m) 8 (if writable then 1 else 0), .st .b1 (lit m) 9 (if signs then 1 else 0),
    put f (a + lit aKey), put (f + 8) (a + lit aLamports), put (f + 16) (w8 a aLen), put (f + 24) (a + lit aData), put (f + 32) (a + lit aOwner),
    put (f + 40) 0, .st .b1 (lit f) 48 (w1 a aSigner), .st .b1 (lit f) 49 (w1 a aWritable), .st .b1 (lit f) 50 (w1 a aExecutable)]

/-- Invoke the program whose address is at `program` with the `n` accounts and the `len` bytes that are written, signed by `seeds` seeds at `seedsAt` or by none. -/
def zInvoke (program : E) (n len : Nat) (seeds : Option Nat) : Stm := .all [
  put ixAt program, put (ixAt + 8) (lit zMetas), put (ixAt + 16) (lit n), put (ixAt + 24) (lit zData), put (ixAt + 32) (lit len),
  put signersAt (lit seedsAt), put (signersAt + 8) (lit (seeds.getD 0)),
  .sys sysInvoke [lit ixAt, lit zInfos, lit n, lit signersAt, if seeds.isSome then 1 else 0]]

def seed (i : Nat) (a n : E) : Stm := .st .b8 (lit seedsAt) (16 * i) a ++ .st .b8 (lit seedsAt) (16 * i + 8) n

/-- The vault's program, called. -/
def vaultProgram : E := at_ zVp + lit aKey
def toVault (n len : Nat) : Stm := zInvoke vaultProgram n len none

/-! ## The vault -/

/-- A vault of the seven instructions, which is not this program's: its bytes are what the program that owns it wrote. -/
def cleanVault : Stm := .all [
  must 11 (eq (w8 vault aLen) (lit Clean.vaultV3Len)), must 12 (eq (w8 vault aData) (.lit (word "SSQVAULT"))),
  differ 10 32 vault pid aOwner 0]

/-- And `zVp` is the program that owns it, so a call of that program is never a call of this one. -/
def vaultOf : Stm := cleanVault ++ same 14 32 vault (at_ zVp) aOwner aKey

def live : Stm := must 13 (eq (w1 vault (aData + Clean.v3Frozen)) 0)

/-- Zero where the account `a` is the vault program's. -/
def notOf (a : E) : E :=
  let d (i : Nat) : E := .bin .xor (w8 a (aOwner + 8 * i)) (w8 (at_ zVp) (aKey + 8 * i))
  .bin .or (.bin .or (.bin .or (d 0) (d 1)) (d 2)) (d 3)

/-- The entry that has the account's lamports is the one before its ticket: `xRecord` is at its address, whether it is there still or not. -/
def solRecord (r : Nat) : Stm := .all [
  put xAt (w8 shell (sf sMark) - 1),
  putName 1 "SSQINBOX", Life.findPdaBy vaultProgram [(lit (nameAt 1), 8), (vault + lit aKey, 32), (lit xAt, 8)], isPda r (at_ xRecord)]

/-- That entry is closed: a batch took it in, and what was paid for it goes to the shell, which is also the account that would have a forced entry's fee.
Where somebody closed it before, it went there then. -/
def closeRecord (r : Nat) : Stm := .all [
  solRecord r,
  .unless (ne (notOf (at_ xRecord)) 0) <| .all [
    zAccount 0 vault false false, zAccount 1 (at_ xRecord) true false, zAccount 2 shell true false, zAccount 3 shell true false,
    .st .b1 (lit zData) 0 (lit Clean.opCloseConsumedInbox), toVault 4 1]]

/-- The ticket's mint of the vault: `zMint` is at its address, and `zBump` has the bump. -/
def ticketSeeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32)]
def isTicket (r : Nat) : Stm := .all [putName 0 "SSQXTIKT", findPda ticketSeeds, isPda r (at_ zMint), put zBump (w1 (lit bumpAt))]

/-- The first 113 bytes of an entry for the vault's queue: of `amount` of the mint at `mint` or of lamports, for the account, and `refund` has what it cost back. -/
def entry (mint : Option E) (amount refund : E) : Stm := .all [
  fillZero (lit zData) 192, .st .b1 (lit zData) 0 (lit Clean.opEnqueue),
  (match mint with | some m => copy 32 (lit zData) m 1 aKey | none => .skip),
  .st .b8 (lit zData) 33 amount, copy 32 (lit zData) refund 41 aKey, copy 32 (lit zData) key 73 aKey]

/-! ## Which programs, and the ticket -/

/-- Accounts: who opened the vault (signer), vault, the record, the program, its code, System program. The program is there for good: a program that became another
above would find in its accounts what it never wrote. That the ledger has it is the word of whoever opened the vault. -/
def mover : Stm :=
  let program := acct 3
  let code := acct 4
  .all [
    must 770 (eq (at_ countAt) 6), must 771 (eq ixl 1), put xVault (acct 1), cleanVault, isSystem 772 (acct 5),
    signer 773 (acct 0), same 774 32 (acct 0) vault aKey (aData + Clean.v3Authority),
    SealedQueue.isKey 775 program aOwner Calls.loaderKey, SealedQueue.isKey 775 code aOwner Calls.loaderKey, must 776 (eq (w8 program aLen) 36), must 777 (eq (w4 program aData) 2),
    same 778 32 program code (aData + 4) aKey, must 779 (.mk .ge (w8 code aLen) 45), must 779 (eq (w4 code aData) 3), must 779 (eq (w1 code (aData + 12)) 0),
    putName 0 "SSQMOVER", create (acct 0) (acct 2) [(lit (nameAt 0), 8), (vault + lit aKey, 32), (program + lit aKey, 32)] 8,
    .st .b8 (acct 2) aData (.lit (word "SSQMOVER"))]

/-- Accounts: payer (signer), vault, the mint, System program, SPL Token. Anybody's, once: the mint of the vault's tickets, with no decimals and nobody to freeze, whose
authority is its own address. Only this program signs for that. -/
def open_ : Stm := .all [
  must 900 (eq (at_ countAt) 5), must 901 (eq ixl 1), put xVault (acct 1), cleanVault, isSystem 902 (acct 3),
  SealedQueue.isKey 903 (acct 4) aKey Life.tokenKey,
  putName 0 "SSQXTIKT", create (acct 0) (acct 2) ticketSeeds (lit Clean.mintMinLen), copy 32 (acct 2) (acct 4) aOwner aKey,
  -- `InitializeMint2`.
  tokenId Life.tokenKey, zAccount 0 (acct 2) true false,
  .st .b1 (lit zData) 0 20, .st .b1 (lit zData) 1 0, copy 32 (lit zData) (acct 2) 2 aKey, .st .b1 (lit zData) 34 0,
  zInvoke (lit tokenAt) 1 35 none]

/-! ## Leaving -/

/-- The program has given the account up: it is this program's, and empty. -/
def sealedIn : Stm := .all [
  isShell, inPhase 220 pTaken, ofVault, owned 221 key, must 222 (eq (w8 key aLen) 0), .st .b1 shell (sf sPhase) (lit pSealed)]

/-- Data: the bump of the program's signing address. Accounts: the account, that address (signer), payer (signer), shell, vault, the record that the program's accounts
cross, System program. Of an address where nothing is: no data, the address itself for the one that signs, and any account in the record's place. -/
def take : Stm := .all [
  must 230 (eq (at_ countAt) 7), put xKey (acct 0), put xSigner (acct 1), put xPayer (acct 2), put xShell (acct 3), put xVault (acct 4), put xRecord (acct 5),
  isSystem 231 (acct 6), must 232 (le ixl 2), must 242 (ne shell key), put xEmpty 0,
  .unless (ne ixl 1) <| .all [
    signer 233 key, sameKey 234 (at_ xSigner) key, allZero 235 32 key aOwner, must 236 (eq (w8 key aLen) 0), put xEmpty 1],
  cleanVault, live,
  must 238 (eq (w1 key aExecutable) 0), must 239 (ne (w1 key aWritable) 0), must 240 (le (w8 key aLen) (lit maxData)), must 241 (ne (w8 key aLamports) 0),
  .unless (eq (at_ xEmpty) 1) <| .all [put xBump (w1 ixd 1), signs (key + lit aOwner), crosses (at_ xRecord) (key + lit aOwner)],
  copied,
  .unless (ne (at_ xEmpty) 1) <| .all [assignToMe key, sealedIn]]

/-- Accounts: the account, payer (signer), shell, vault, and two that are not read. -/
def seal_ : Stm := .all [
  must 230 (eq (at_ countAt) 6), must 232 (eq ixl 1), put xKey (acct 0), put xPayer (acct 1), put xShell (acct 2), put xVault (acct 3), sealedIn]

/-- Whether nobody owned the account when it left, as zero. -/
def nobodys : E := .bin .or (.bin .or (w8 shell (sf sOwner)) (w8 shell (sf sOwner + 8))) (.bin .or (w8 shell (sf sOwner + 16)) (w8 shell (sf sOwner + 24)))

def sendApart : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (8, 9), (7, 8), (7, 9)]

/-- Accounts: who paid for the shell (signer), the account, shell, vault, the entry of its lamports, the entry of its ticket, System program, the ticket's mint, a
token account of that mint which the payer has, the vault's reserve of the mint, SPL Token, the vault's program. The account is in the vault's queue. -/
def send : Stm := .all [
  must 930 (eq (at_ countAt) 12), must 931 (eq ixl 1), apart 934 sendApart,
  put xPayer (acct 0), put xKey (acct 1), put xShell (acct 2), put xVault (acct 3), put zMint (acct 7), put zVp (acct 11),
  signer 932 (at_ xPayer), isSystem 933 (acct 6), SealedQueue.isKey 940 (acct 10) aKey Life.tokenKey,
  isShell, inPhase 935 pSealed, ofVault, owned 936 key, must 937 (eq (w8 key aLen) 0), same 945 32 (at_ xPayer) shell aKey (sf sPayer),
  vaultOf, live, isTicket 939,
  put xAmount (w8 key aLamports), must 941 (ne (at_ xAmount) 0), rent,
  -- What it needs here when it is home again.
  .unless (eq nobodys 0) <| must 223 (le (least (w8 shell aLen - lit sData)) (at_ xAmount)),
  must 942 (le (Clean.vf vault Clean.v3InboxSeq) (.lit 0xfffffffffffffff0)), put xMark (Clean.vf vault Clean.v3InboxSeq + 1),
  marked (at_ xMark) (shell + lit (sf sOwner)) (shell + lit (sf sData)) (w8 shell aLen - lit sData), copy 32 (lit xDigest) (lit lanes),
  -- Its lamports go by the payer's hand, who lends the address what an empty account costs.
  debit 943 key (at_ xAmount), credit 944 (at_ xPayer) (at_ xAmount), transfer (at_ xPayer) key (least 0),
  zAccount 0 (at_ xPayer) true true, zAccount 1 vault true false, zAccount 2 (acct 4) true false, zAccount 3 (acct 6) false false,
  entry none (at_ xAmount) shell, toVault 4 113,
  -- One ticket, `MintTo`, and it goes to the vault with the entry that says what the account is.
  tokenId Life.tokenKey, zAccount 0 (at_ zMint) true false, zAccount 1 (acct 8) true false, zAccount 2 (at_ zMint) false true,
  .st .b1 (lit zData) 0 7, .st .b8 (lit zData) 1 1,
  putName 0 "SSQXTIKT", seed 0 (lit (nameAt 0)) 8, seed 1 (vault + lit aKey) 32, seed 2 (lit zBump) 1,
  zInvoke (lit tokenAt) 3 9 (some 3),
  zAccount 0 (at_ xPayer) true true, zAccount 1 vault true false, zAccount 2 (acct 5) true false, zAccount 3 (acct 6) false false,
  zAccount 4 (acct 8) true false, zAccount 5 (at_ zMint) false false, zAccount 6 (acct 9) true false, zAccount 7 (acct 10) false false,
  entry (some (at_ zMint)) 1 (at_ xPayer),
  .st .b8 (lit zData) 113 (.lit (word "SSQXACC1")), copy 32 (lit zData) shell 121 (sf sOwner), copy 32 (lit zData) (lit xDigest) 153 0,
  toVault 8 185,
  -- The vault made the two entries, and no other.
  must 946 (eq (Clean.vf vault Clean.v3InboxSeq) (at_ xMark + 1)),
  .st .b8 shell (sf sMark) (at_ xMark), .st .b8 shell (sf sGrowth) (at_ xAmount), .st .b1 shell (sf sPhase) (lit pAway)]

/-! ## Home -/

/-- Whose the account comes home as, the next 32 bytes: its program's when it left; nobody's; or another program's, whose accounts cross to the vault too, as the
account number `mover` says. Never this program's. -/
def newOwner (mover : Nat) : Stm :=
  let d (i : Nat) : E := .bin .xor (w8 (at_ xOwner) (8 * i)) (w8 shell (sf sOwner + 8 * i))
  .all [
    must 265 (.mk .ge (at_ xLeft) 32), put xOwner (at_ xAt), put xAt (at_ xAt + 32), put xLeft (at_ xLeft - 32), differ 267 32 (at_ xOwner) pid 0 0,
    .unless (eq (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <|
      .unless (eq (.bin .or (.bin .or (w8 (at_ xOwner)) (w8 (at_ xOwner) 8)) (.bin .or (w8 (at_ xOwner) 16) (w8 (at_ xOwner) 24))) 0) <| .all [
        must 266 (lt (lit mover) (at_ countAt)), put xMover (acct mover), owned 212 (at_ xMover),
        putName 0 "SSQMOVER", findPda [(lit (nameAt 0), 8), (shell + lit (sf sVault), 32), (at_ xOwner, 32)], isPda 213 (at_ xMover)]]

/-- The shell has the account as it is now: the owner at `xOwner` and the `xLen` bytes at `xBytes`. `xLander` pays for a shell that grows, and has that back when the
shell is closed. -/
def filledF : Stm := .all [
  rent, put xNeed 0,
  .unless (le (least (at_ xLen + lit sData)) (w8 shell aLamports)) <| put xNeed (least (at_ xLen + lit sData) - w8 shell aLamports),
  -- Who pays has no data, as the System program asks of whoever gives lamports.
  .unless (eq (at_ xNeed) 0) <| .all [must 257 (eq (w8 (at_ xLander) aLen) 0), transfer (at_ xLander) shell (at_ xNeed)],
  .st .b8 shell aLen (at_ xLen + lit sData),
  copy 32 shell (at_ xOwner) (sf sOwner) 0, copyN (shell + lit (sf sData)) (at_ xBytes) (at_ xLen),
  copy 32 shell (at_ xLander) (sf sLander) aKey, .st .b8 shell (sf sGrowth) (at_ xNeed),
  .st .b1 shell (sf sPhase) (lit pHome)]

def fFilled : Nat := 5

/-- Data: whether the account is told anew, and its digest. Accounts: the address by which the trampoline signs for the ledger's bridge (signer), vault, the account,
shell, the entry of its lamports, the vault's program. The vault has paid the account by now, in the same call of the trampoline. -/
def land : Stm := .all [
  must 950 (eq (at_ countAt) 6), must 951 (eq ixl 34), must 952 (le (w1 ixd 1) 1),
  put xVault (acct 1), put xKey (acct 2), put xShell (acct 3), put xRecord (acct 4), put zVp (acct 5),
  vaultOf, signer 954 (acct 0),
  putName 0 "SSQCALLR", putText xNode "SolanaSquared bridge program v1.",
  Life.findPdaBy (vault + lit (aData + Clean.v3Trampoline)) [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit xNode, 32)], isPda 955 (acct 0),
  isShell, inPhase 956 pAway, ofVault,
  closeRecord 957, .st .b8 shell (sf sGrowth) 0,
  .ite (eq (w1 ixd 1) 1)
    (copy 32 shell ixd (sf sLander) 2 ++ .st .b1 shell (sf sPhase) (lit pLanded))
    (.st .b1 shell (sf sPhase) (lit pHome))]

/-- Data: the account's owner and its bytes, as `brought` reads them. Accounts: who pays for a shell that grows (signer), the account, shell, System program, the
account that has the bytes, and the record that the accounts of a new owner cross. Anybody's: the bytes are those of the digest that landed. -/
def fill : Stm := .all [
  must 960 (.mk .ge (at_ countAt) 5), put xLander (acct 0), put xKey (acct 1), put xShell (acct 2), put xFrom (acct 4),
  signer 961 (at_ xLander), isSystem 962 (acct 3), fromApart 963 [shell], must 964 (ne (at_ xLander) shell),
  isShell, inPhase 965 pLanded,
  put xAt (ixd + 1), put xLeft (ixl - 1), newOwner 5, brought,
  marked (w8 shell (sf sMark)) (at_ xOwner) (at_ xBytes) (at_ xLen), same 285 32 (lit lanes) shell 0 (sf sLander),
  .call fFilled]

/-- Data: the bump of the program's signing address; none of an empty address, which goes to the System program. Accounts: the account, that address (signer), shell,
who paid for the shell, who paid for its growth. The first call gives the account to its program, the second closes the shell. An account that was sealed and never sent
goes back as it is. -/
def back : Stm := .all [
  must 300 (eq (at_ countAt) 5), put xKey (acct 0), put xSigner (acct 1), put xShell (acct 2), put xPayer (acct 3), put xLander (acct 4), isShell,
  must 301 (le ixl 2), put xEmpty 0, .unless (ne nobodys 0) <| put xEmpty 1,
  .unless (ne ixl 1) <| must 302 (eq (at_ xEmpty) 1),
  .unless (ne ixl 2) <| put xBump (w1 ixd 1) ++ signs (shell + lit (sf sOwner)),
  same 303 32 (at_ xPayer) shell aKey (sf sPayer),
  put xTold (w1 shell (sf sPhase)),
  need 305 [eq (at_ xTold) (lit pHome), eq (at_ xTold) (lit pSealed), eq (at_ xTold) (lit pFetched)],
  .unless (eq (w8 shell (sf sGrowth)) 0) <| same 304 32 (at_ xLander) shell aKey (sf sLander),
  .unless (ne (at_ xTold) (lit pFetched)) Crossing.closed,
  .unless (eq (at_ xTold) (lit pFetched)) <| .all [
    owned 306 key, must 309 (eq (w8 key aLen) 0), rent,
    -- What keeping the address cost goes back, but for what the account needs to be kept at its size here. One that was never sent was lent nothing.
    put xLen (w8 shell aLen - lit sData), put xNeed 0,
    .unless (le (w8 key aLamports) (least (at_ xLen))) <| put xNeed (w8 key aLamports - least (at_ xLen)),
    .unless (le (at_ xNeed) (least 0)) <| put xNeed (least 0),
    .unless (ne (at_ xTold) (lit pSealed)) <| put xNeed 0,
    debit 307 key (at_ xNeed), credit 308 (at_ xPayer) (at_ xNeed),
    -- Room it was given below and no program: zeros, as the rest of its place in the input is.
    .unless (ne (at_ xEmpty) 1) <| .st .b8 key aLen (at_ xLen),
    copy 32 key shell aOwner (sf sOwner),
    .unless (ne (at_ xEmpty) 1) Crossing.closed,
    .unless (eq (at_ xEmpty) 1) <| .st .b1 shell (sf sPhase) (lit pFetched)]]

/-! ## Out of a frozen vault -/

/-- Accounts: vault, the entry of the account's lamports, the account, shell, the vault's program. As it left: no batch took the departure in, and none will. The
vault's instruction 6 gives the shell the lamports and what the entry cost; where somebody sent that before, the frozen vault's count of entries taken says so. -/
def reclaim : Stm := .all [
  must 320 (eq (at_ countAt) 5), must 321 (eq ixl 1),
  put xVault (acct 0), put xRecord (acct 1), put xKey (acct 2), put xShell (acct 3), put zVp (acct 4),
  vaultOf, isShell, inPhase 323 pAway, ofVault, solRecord 324, put xAmount (w8 shell (sf sGrowth)),
  .ite (eq (notOf (at_ xRecord)) 0)
    (.all [
      zAccount 0 vault true false, zAccount 1 (at_ xRecord) true false, zAccount 2 shell true false,
      .st .b1 (lit zData) 0 (lit Clean.opReclaimUnconsumedInbox), toVault 3 1])
    (.all [must 325 (eq (w1 vault (aData + Clean.v3Frozen)) 1), must 326 (le (Clean.vf vault Clean.v3ConsumedSeq) (at_ xAt))]),
  .st .b8 shell (sf sGrowth) 0, debit 327 shell (at_ xAmount), credit 328 key (at_ xAmount),
  .st .b1 shell (sf sPhase) (lit pHome)]

/-- Data: the account's owner and its bytes, as for `fill`. Accounts: payer (signer), vault, the receipt, the vault's record that the receipt is used, the account,
System program (these six are the vault's instruction 7), shell, the entry of the account's lamports, the vault's program, the account that has the bytes, and the
record that the accounts of a new owner cross. The receipt is of the vault's last state, pays the account, and names the digest of what it is there. One that went on into a ledger inside the vault's (`below`) is named with that ledger and its
address besides (`Shown.EscapeItem.home`, which has seen how it went there), and its data begin with the ledger's name. -/
def escapeOf (below : Bool) : Stm :=
  let rcpt := acct 2
  let used := acct 3
  let begins := if below then 33 else 1
  .all [
    must 340 (.mk .ge (at_ countAt) 10), apart 346 [(0, 1), (0, 3), (0, 4), (0, 6), (1, 3), (1, 4), (1, 6), (3, 4), (3, 6), (2, 6), (2, 4)],
    put xPayer (acct 0), put xLander (acct 0), put xVault (acct 1), put xKey (acct 4), put xShell (acct 6), put xRecord (acct 7), put zVp (acct 8), put xFrom (acct 9),
    signer 341 (at_ xPayer), isSystem 342 (acct 5), fromApart 345 [shell, vault, used, key],
    vaultOf, isShell, inPhase 344 pAway, ofVault,
    -- The vault pays, unless it has: its record of the receipt is there then.
    .unless (eq (notOf used) 0) <| .all [
      zAccount 0 (at_ xPayer) true true, zAccount 1 vault true false, zAccount 2 rcpt false false, zAccount 3 used true false, zAccount 4 key true false,
      zAccount 5 (acct 5) false false, .st .b1 (lit zData) 0 (lit Clean.opEscapeFrozen), toVault 6 1],
    must 347 (eq (w1 vault (aData + Clean.v3Frozen)) 1), must 348 (eq (notOf used) 0), must 348 (eq (w8 used aData) (.lit (word "SSQESCAP"))),
    putName 0 "SSQESCAP", Life.findPdaBy vaultProgram [(lit (nameAt 0), 8), (vault + lit aKey, 32), (rcpt + lit (aData + 200), 32)], isPda 349 used,
    -- The receipt, as the vault reads it: whose it is stands beside the circuit in what the vault pinned (355).
    must 351 (.mk .ge (w8 rcpt aLen) (lit Clean.receiptMinLen)), must 352 (eq (w8 rcpt aData) 2),
    allZero 353 56 rcpt (aData + 392), allZero 354 80 rcpt (aData + 312),
    putName 0 "SSQEVK01", hash (lit xNode) [(lit (nameAt 0), 8), (rcpt + lit aOwner, 32), (rcpt + lit (aData + 8), 32), (rcpt + lit (aData + 136), 32)],
    same 355 32 (lit xNode) vault 0 (aData + Clean.v3EscapeVkHash), same 356 32 rcpt vault (aData + 136) aKey, same 357 32 rcpt vault (aData + 168) (aData + Clean.v3StateRoot),
    -- It pays lamports, to this account.
    allZero 358 32 rcpt (aData + 232), same 359 32 rcpt key (aData + 264) aKey,
    must 343 (le (lit begins) ixl), put xAt (ixd + lit begins), put xLeft (ixl - lit begins), newOwner 10, brought,
    marked (w8 shell (sf sMark)) (at_ xOwner) (at_ xBytes) (at_ xLen),
    if below then .all [
      copy 32 (lit xDigest) (lit lanes), putName 0 "SSQEBELG", hash (lit xNode) [(lit (nameAt 0), 8), (ixd + 1, 32), (key + lit aKey, 32), (lit xDigest, 32)], same 360 32 (lit xNode) rcpt 0 (aData + 200)]
    else same 360 32 (lit lanes) rcpt 0 (aData + 200),
    closeRecord 361, .call fFilled]

def escape : Stm := escapeOf false
def escapeBelow : Stm := escapeOf true

/-! ## The program -/

def handlers : List (Nat × Stm) := [
  (opTake, take), (opSeal, seal_), (opLand, land), (opBack, back), (opEscape, escape), (opReclaim, reclaim),
  (opMover, mover), (opOpen, open_), (opSend, send), (opFill, fill), (opEscapeBelow, escapeBelow)]

structure All where
  instructions : List (Nat × Stm)

def all : All := ⟨handlers⟩

def fHandlers : Nat := 6

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def statements : List Stm := [main, roundF, permuteF fRound, absorbF fPermute, createF, filledF] ++ handlers.map (·.2)

example : [main, roundF, permuteF fRound, absorbF fPermute, createF, filledF].length = fHandlers ∧ statements[fFilled]? = some filledF := by decide

theorem crossing_opcodes_eq : handlers.map (·.1) = [70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82] := by decide +kernel

theorem crossing_opcodes_nodup : (handlers.map (·.1)).Nodup := by decide +kernel

theorem crossing_calls_in_bounds : (statements.all fun s => (Clean.calls s).all (· < statements.length)) = true := by decide +kernel

def build : Except String Assembled :=
  if !(statements.all fun s => (Clean.calls s).all (· < statements.length)) then .error "a call of a function that is not there" else
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  buildOf statements

theorem crossing_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements := by
  unfold build at h
  simp only [crossing_calls_in_bounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true crossing_opcodes_nodup] at h
  exact buildOf_loaded h

/-- **Machine code of `crossing.so`**: every run of the file that ends with success evaluates `main` over `statements`. -/
theorem crossing_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (crossing_loaded b) hS rfl V e

theorem crossing_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem} (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g :=
  taken (crossing_loaded b) hS rfl V e k

#assert_std_axioms
  crossing_opcodes_eq
  crossing_opcodes_nodup
  crossing_calls_in_bounds
  crossing_loaded
  crossing_accepted
  crossing_taken

/-! ## Whom it calls

What follows is read off the text of the handlers, which `crossing_accepted` says the file runs. -/

/-- The programs that a statement has invoked: what it writes where an instruction's program goes. -/
def targets : Stm → List E
  | .st .b8 (.lit a) 0 p => if a = .ofNat ixAt then [p] else []
  | .seq a b | .ite _ a b => targets a ++ targets b
  | .unless _ s | .loop s _ => targets s
  | _ => []

def allowed (p : E) : Bool := p == lit tokenAt || p == lit systemId || p == vaultProgram

/-- **Three programs and no other.** Every instruction that the program sends goes to the System program, to the address at `tokenAt`, or to the program that `zVp` names. -/
theorem calls_system_token_or_the_vaults_program : (statements.all fun s => (targets s).all allowed) = true := by decide +kernel

/-- The number of the check that a statement is, where it is one. -/
def refuses : Stm → Option Nat
  | .refuse n => some n
  | .unless _ s => refuses s
  | _ => none

def callsVault (s : Stm) : Bool := (targets s).contains vaultProgram

/-- A text with its sequences taken apart. -/
def parts : Stm -> List Stm
  | .seq a b => parts a ++ parts b
  | s => [s]

/-- How many checks of the number `r` a handler has passed when it first calls the vault's program; `none` of one that never does. -/
def before (r : Nat) (h : Stm) : Option Nat :=
  let l := parts h
  if l.any callsVault then some ((l.take (l.findIdx callsVault)).filter (refuses · == some r)).length else none

/-- **It never calls itself.** A handler that calls the vault's program has by then checked that the vault is not this program's (check 10, `cleanVault`) and that the
program it calls is the vault's owner (check 14, four words, `vaultOf`): so that program is another. The mover's record and the mint are made without it. -/
theorem the_vaults_program_is_another :
    handlers.map (fun h => (h.1, before 10 h.2, before 14 h.2)) =
      [(opTake, none, none), (opSeal, none, none), (opLand, some 1, some 4), (opBack, none, none), (opEscape, some 1, some 4), (opReclaim, some 1, some 4),
       (opMover, none, none), (opOpen, none, none), (opSend, some 1, some 4), (opFill, none, none), (opEscapeBelow, some 1, some 4)] := by decide +kernel

/-! ## What a shell goes through -/

def phaseOf (e : E) : Bool := e == w1 shell (sf sPhase) || e == at_ xTold

/-- The tests of a `need`. -/
def needOf : Stm → Option (List Test)
  | .refuse _ => some []
  | .unless t s => (needOf s).map (t :: ·)
  | _ => none

/-- The phases one of which a handler asks of the shell before it goes on, in its own sequence. -/
def asked : Stm → List Nat
  | .seq a b => asked a ++ asked b
  | .unless t b =>
    match needOf (.unless t b) with
    | some ts => ts.filterMap fun t => match t.op, t.b with
      | .eq, .lit n => if phaseOf t.a then some n.toNat else none
      | _, _ => none
    | none => []
  | _ => []

/-- The phases that a statement writes in the shell. -/
def sets : Stm → List Nat
  | .st .b1 a o (.lit n) => if a == shell && o == sf sPhase then [n.toNat] else []
  | .seq a b | .ite _ a b => sets a ++ sets b
  | .unless _ s | .loop s _ => sets s
  | _ => []

def setsOf (s : Stm) : List Nat := sets s ++ if (Clean.calls s).contains fFilled then sets filledF else []

/-- **The phases of a shell**, by instruction: what it asks for and what it leaves. `TAKE` asks for none, for it makes the shell, at an address that is nobody's. -/
theorem phases :
    handlers.map (fun h => (h.1, asked h.2, setsOf h.2)) =
      [(opTake, [], [pTaken, pSealed]), (opSeal, [pTaken], [pSealed]), (opLand, [pAway], [pLanded, pHome]), (opBack, [pHome, pSealed, pFetched], [pFetched]),
       (opEscape, [pAway], [pHome]), (opReclaim, [pAway], [pHome]), (opMover, [], []), (opOpen, [], []), (opSend, [pSealed], [pAway]), (opFill, [pLanded], [pHome]), (opEscapeBelow, [pAway], [pHome])] := by
  decide +kernel

/-- From which phase to which an instruction takes a shell that is there. -/
def edges : List (Nat × Nat) := handlers.flatMap fun h => (asked h.2).flatMap fun a => (setsOf h.2).map (a, ·)

/-- The phases that a shell in one of `l` comes to in at most `n` instructions. -/
def reach (l : List Nat) : Nat → List Nat
  | 0 => l
  | n + 1 => let r := reach l n; r ++ ((edges.filter fun e => r.contains e.1).map (·.2)).filter (!r.contains ·)

/-- **Only `SEND` sends an account away**, and it asks for one that its program sealed. -/
theorem away_only_by_send : (handlers.filter fun h => (setsOf h.2).contains pAway).map (·.1) = [opSend] := by decide +kernel

/-- **A shell is away once.** From what comes after `pAway` no instruction leads back to it: the account comes home by one of `LAND`, `RECLAIM` and `ESCAPE`, each of
which asks for `pAway` and leaves another phase, and it leaves again only with a new shell. -/
theorem never_away_again : (reach ((edges.filter (·.1 == pAway)).map (·.2)) 8).contains pAway = false := by decide +kernel

/-- And it is home by one of those three, or by the bytes of a digest that `LAND` took. -/
theorem home_from_away_or_landed : ((edges.filter (·.2 == pHome)).map (·.1)).all (fun p => p == pAway || p == pLanded) = true := by decide +kernel

#assert_std_axioms
  calls_system_token_or_the_vaults_program
  the_vaults_program_is_another
  phases
  away_only_by_send
  never_away_again
  home_from_away_or_landed

end SolanaLift.Vault.CleanCrossing
