-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Compress

/-!
# The core vault: a program for Solana with no system calls

A vault keeps the lamports of a step ledger (`PanZk.Zkvm.SolanaSquared.Book`). It takes deposits into a queue, settles a batch on a last proof that
the program of `SolanaLift.LastProof` checked, pays the batch's exits, and ends when no batch settles in time. The text is `Asm.Word`, so
`Asm.accepts_iff` says exactly which inputs it accepts.

It calls neither the runtime nor another program:
* the slot is read from the Clock sysvar's account;
* a deposit is lamports already in the vault that it does not count yet: whoever deposits transfers them in the instruction before;
* payments are taken from the vault's own balance, which its owner may do;
* the accounts it writes are made by whoever sends the instruction and given to this program with zero data. One that has a tag was
  written by this program, for nobody else can write it, so no derived addresses are needed;
* an account of the ledger leaves a frozen vault once: the places paid are a sorted list of nodes, one account each, and a place is paid by
  putting its node between two neighbours (`escape`).

What a run of it does is in `Whole`: each successful run is a step of the model's port (`PanZk.Zkvm.SolanaSquared.Book.Boundary`).

**What it lacks.** A batch settles on a last proof alone: no committee signs, and what that proof does not cover nobody checks. Today it covers the runs and the claim batch of a batch's
check and neither the transcript's hashing nor the opening (`docs/notes/last-proof.md`), so a vault that people pay into has to wait for the rest. Deposits and exits are of lamports: there are no
messages, calls or accounts with data. Of a frozen vault's ledger only Solana accounts leave; one under a verifier key stays (`Moves.leave` in the model).

## The input

Word `i` is the 8 bytes at `0x400000000 + 8 i`. Word 0 is the number of accounts; an account whose data is `d` words (8 bytes each) takes `d + 1292`: flags, address
(4), owner (4), lamports, length of the data, the data, 1,281 more. The instruction's data follows the last: its length, then words, the first
the operation, then the program's address. An account named twice is refused (`walk`), so all are different.

## The vault's words

| word | |
|---|---|
| 0, 1 | the tag; 1 when frozen |
| 2, 3 | lamports that are the account's rent; lamports it holds for the ledger |
| 4..7, 8..11 | the settled root; the ledger's name |
| 12..15, 16..19 | the program that checks last proofs; the name of the circuit |
| 20, 21, 22, 23 | slots an entry may wait; the lease; the slots past it; the slot of the last settlement |
| 24, 25, 26, 27 | entries made; entries taken; lamports of the first; of the second |
| 28, 29, 30, 31, 32 | batches settled; lamports of their exits; of those claimed; given back; paid to accounts of the ledger |
| 33 | the least deposit |
| 64.. | the queue, 128 places of 16 words: entry `i` at place `i mod 128` |

An entry: to whom (4), who has it back (4), the ledger's digest of that (4), lamports, slot, the lamports of all entries up to it, 1 until given back.

A batch's record, 528 words: tag, vault (4), number, exits, exits not claimed, who opened the check (4), 4 unused; then 64 places of 8 words: to whom (4), lamports,
1 until claimed, 2 unused. A node, 8 words: tag, vault (4), place + 1, the next node's, unused.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## Words -/

def inputBase : Nat := 0x400000000
def heapBase : Nat := 0x300000000

/-- Word `i` of the input. -/
def w (i : Nat) : Ex := .ld (.lit (.ofNat (inputBase + 8 * i)))
/-- Word `j` of the instruction's data, its length being word 0. -/
def x (j : Nat) : Ex := .at_ 6 (.ofNat (8 * j))
/-- Word `j` of the heap. -/
def h (j : Nat) : Ex := .at_ 9 (.ofNat (8 * j))
/-- Word `j` past `r7`. -/
def e7 (j : Nat) : Ex := .at_ 7 (.ofNat (8 * j))
def n (v : Nat) : Ex := .lit (.ofNat v)
def plus (a b : Ex) : Ex := .bin .add a b
def minus (a b : Ex) : Ex := .bin .sub a b

def putW (i : Nat) (e : Ex) : Act := .put (.lit (.ofNat (inputBase + 8 * i))) e
def putH (j : Nat) (e : Ex) : Act := .putAt 9 (.ofNat (8 * j)) e

def put7 (j : Nat) (e : Ex) : Act := .putAt 7 (.ofNat (8 * j)) e

def same (a b : Ex) : Act := .need .eq a b
def four (f : Nat → Act) : Act := .all ((List.range 4).map f)
/-- Four words from `i` are the four from `j`. -/
def sameW (i j : Nat) : Act := four fun k => same (w (i + k)) (w (j + k))
def sameX (i j : Nat) : Act := four fun k => same (w (i + k)) (x (j + k))

/-! ## The accounts -/

/-- The words of an account whose data is `d` words. -/
def room (d : Nat) : Nat := d + 1292

def queue : Nat := 128
def vaultWords : Nat := 64 + 16 * queue
def exitsMost : Nat := 64
def recordWords : Nat := 16 + 8 * exitsMost
def nodeWords : Nat := 8

/-- Parts of the account at word `a`. -/
def key (a : Nat) : Nat := a + 1
def owner (a : Nat) : Nat := a + 5
def lamports (a : Nat) : Nat := a + 9
def dataLen (a : Nat) : Nat := a + 10
def dat (a : Nat) : Nat := a + 11

/-- The vault is the first account. -/
def V : Nat := 1
def A1 : Nat := V + room vaultWords
/-- Word `i` of the vault. -/
def v (i : Nat) : Nat := dat V + i

/-- "SSQCOREV", "SSQCORER", "SSQCOREN". -/
def tagVault : Nat := 0x5645524f43515353
def tagRecord : Nat := 0x5245524f43515353
def tagNode : Nat := 0x4e45524f43515353

/-- `SysvarC1ock11111111111111111111111111111111`. -/
def clockKey : List Nat := [0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x215b5573]
/-- "SSQ exit to whoever settled this" (`bridge_vault::SETTLER`). -/
def settler : List Nat := [0x7469786520515353, 0x656f6877206f7420, 0x7474657320726576, 0x736968742064656c]

/-- The words of a text, eight bytes each, the first byte lowest. -/
def wordsOf (s : String) : List Nat :=
  let b := s.toUTF8.toList
  (List.range (b.length / 8)).map fun i => (List.range 8).foldr (fun j x => 256 * x + (b.getD (8 * i + j) 0).toNat) 0

#guard settler == wordsOf "SSQ exit to whoever settled this"
#guard [tagVault, tagRecord, tagNode] == wordsOf "SSQCOREVSSQCORERSSQCOREN"

/-- The instruction has `accounts` accounts and `args` words of data, the operation among them. -/
def shape (accounts args : Nat) : Act := .seq (same (w 0) (n accounts)) (same (x 0) (n (8 * args)))
/-- The account at `a` is this program's and has `d` words. The program's address follows the data. -/
def mine (args a d : Nat) : Act := .seq (same (w (dataLen a)) (n (8 * d))) (sameX (owner a) (1 + args))
/-- The account at `a` is the clock: its slot is its first word, and small enough that sums of slots do not wrap. -/
def isClock (a : Nat) : Act := .all [same (w (dataLen a)) (n 40), four fun k => same (w (key a + k)) (n (clockKey.getD k 0)), .need .lt (w (dat a)) (n (2 ^ 62))]
/-- The vault, open, and frozen or not. -/
def vaultIs (args : Nat) (frozen : Nat) : Act := .all [mine args V vaultWords, same (w (v 0)) (n tagVault), same (w (v 1)) (n frozen)]
def bump (i : Nat) (e : Ex) : Act := putW i (plus (w i) e)

/-! ## The functions -/

def fMain := 0
def fHandlers := 1
def fClaim := 10
def fRound := 11
def fCompress := 10

/-- One more block on the digest in the heap's first four words. -/
def absorb (f : Nat → Ex) : Act := .seq (four fun k => putH (4 + k) (f k)) (.call fCompress)
def fresh : Act := four fun k => putH k (n 0)

/-! ### Opening

Accounts: the vault, which signs; the clock. Data: 0; the root, the ledger's name, the checking program, the circuit's name; the window, the lease, the slots past
it, the least deposit. -/
def openChecks : List Act :=
  [shape 2 21, mine 21 V vaultWords, isClock A1, .need .eq (.imm .and (w V) 0xffff) (n 0x01ff), same (w (v 0)) (n 0),
    .need .ne (x 18) (n 0), .need .le (x 18) (n (2 ^ 26)), .need .ne (x 19) (n 0), .need .le (x 19) (n (2 ^ 26)), .need .ne (x 20) (n 0), .need .le (x 20) (n (2 ^ 26)),
    .need .ne (x 21) (n 0), .need .le (x 21) (n (2 ^ 60))]
def openNames : List Act :=
  [four fun k => putW (v (4 + k)) (x (2 + k)), four fun k => putW (v (8 + k)) (x (6 + k)), four fun k => putW (v (12 + k)) (x (10 + k)), four fun k => putW (v (16 + k)) (x (14 + k))]
def openNumbers : List Act :=
  [putW (v 0) (n tagVault), putW (v 1) (n 0), putW (v 2) (w (lamports V)), putW (v 3) (n 0), putW (v 20) (x 18), putW (v 21) (x 19), putW (v 22) (x 20), putW (v 23) (w (dat A1)),
    four fun k => putW (v (24 + k)) (n 0), four fun k => putW (v (28 + k)) (n 0), putW (v 32) (n 0), putW (v 33) (x 21)]
def openF : Act := .all (openChecks ++ (openNames ++ openNumbers))

/-- Entry `e` of the queue: its address. -/
def entryAt (e : Ex) : Ex := plus (n (inputBase + 8 * v 64)) (.imm .lsh (.imm .and e 127) 7)

/-! ### Depositing

Accounts: the vault, the clock. Data: 1; lamports; the ledger's address they are for; who has them back should no batch take them. -/
def depositChecks : List Act :=
  [shape 2 10, vaultIs 10 0, isClock A1,
    .need .ge (x 2) (w (v 33)), .need .lt (x 2) (n (2 ^ 60)),
    .need .lt (minus (w (v 24)) (w (v 25))) (n queue),
    -- lamports the vault has and does not count
    .need .ge (minus (minus (w (lamports V)) (w (v 2))) (w (v 3))) (x 2),
    .need .lt (plus (w (v 26)) (x 2)) (n (2 ^ 62)), .need .lt (w (v 24)) (n (2 ^ 62))]
def depositDigest : List Act := [fresh, four fun k => putH k (x (7 + k)), absorb fun _ => n 0, .set 7 (entryAt (w (v 24)))]
def depositWrites : List Act :=
  [four fun k => put7 k (x (3 + k)), four fun k => put7 (4 + k) (x (7 + k)), four fun k => put7 (8 + k) (h k),
    put7 12 (x 2), put7 13 (w (dat A1)), put7 14 (plus (w (v 26)) (x 2)), put7 15 (n 1),
    bump (v 3) (x 2), bump (v 24) (n 1), bump (v 26) (x 2)]
def depositF : Act := .all (depositChecks ++ (depositDigest ++ depositWrites))

/-! ### Settling

Accounts: the vault, the clock, a new record, the state account of the check. Data: 2; how many entries are taken in all; how many exits; each exit: to whom (4), lamports,
the kind, the data (4). -/

def R : Nat := A1 + room 5
def C : Nat := R + room recordWords
/-- Word `i` of the statement: after the check's word, name, account, digest and opener. -/
def st (i : Nat) : Ex := w (dat C + 17 + i)
def opener (k : Nat) : Ex := w (dat C + 13 + k)

/-- One entry, at `r7`, into the digest; then `r7` is at the next. -/
def takeOne : Act := .all
  [absorb fun k => e7 k, absorb fun k => e7 (8 + k), four fun k => putH (4 + k) (if k = 0 then n 1 else if k = 1 then e7 12 else n 0), .call fCompress,
    .set 7 (.imm .add (.reg 7) 128),
    .unless .ne (.reg 7) (n (inputBase + 8 * v (64 + 16 * queue))) (.set 7 (n (inputBase + 8 * v 64)))]

/-- Word `j` of the exit's place in the record, whose address is heap word 64. -/
def putR (j : Nat) (e : Ex) : Act := .put (plus (h 64) (n (8 * j))) e

/-- An exit to who settles is to who opened the check. -/
def toSettler : Act := .unless .ne (e7 0) (n (settler.getD 0 0)) <| .unless .ne (e7 1) (n (settler.getD 1 0)) <| .unless .ne (e7 2) (n (settler.getD 2 0)) <|
  .unless .ne (e7 3) (n (settler.getD 3 0)) (four fun k => putR k (opener k))

/-- One exit, at `r7`: into the digest, the record (its place at heap word 64) and the sum (word 65). -/
def payDigest : List Act :=
  [.unless .eq (e7 5) (n 0) (same (e7 5) (n 3)), .need .lt (e7 4) (n (2 ^ 60)),
    absorb fun k => e7 k, absorb fun k => e7 (6 + k),
    four fun k => putH (4 + k) (if k = 0 then n 2 else if k = 1 then e7 4 else if k = 2 then e7 5 else n 0), .call fCompress,
    putH 65 (plus (h 65) (e7 4)), .need .lt (h 65) (n (2 ^ 61))]
def payRecord : List Act :=
  [four fun k => putR k (e7 k), toSettler, putR 4 (e7 4), putR 5 (n 1), putH 64 (plus (h 64) (n 64)), .set 7 (.imm .add (.reg 7) 80)]
def payOne : Act := .all (payDigest ++ payRecord)

def settleShape : List Act :=
  [ same (w 0) (n 4), .need .le (x 3) (n exitsMost), same (x 0) (plus (n 24) (.bin .add (.imm .lsh (x 3) 6) (.imm .lsh (x 3) 4))),
    -- the program's address, after the exits
    .set 7 (plus (plus (.reg 6) (n 8)) (x 0)) ]
def settleOwners : List Act := [ four fun k => same (w (owner V + k)) (e7 k), four fun k => same (w (owner R + k)) (e7 k) ]
def settleChecks : List Act := settleShape ++ settleOwners
def settleAccounts : List Act :=
  [ same (w (dataLen V)) (n (8 * vaultWords)), same (w (v 0)) (n tagVault), same (w (v 1)) (n 0), isClock A1,
    same (w (dataLen R)) (n (8 * recordWords)), same (w (dat R)) (n 0),
    -- the check: by the program the vault names, whole, of its circuit
    sameW (owner C) (v 12), .need .ge (w (dataLen C)) (n (8 * 56)), same (w (dat C)) (n 2), sameW (dat C + 1) (v 16) ]
/-- The statement: a run from the start that ended well, from the vault's root, of its ledger, with nothing left to be claimed. -/
def settleStatement : List Act :=
  [ same (st 0) (n 0), same (st 1) (n 0), same (st 2) (n 0), same (st 3) (n (2 ^ 32)), same (st 10) (n 0), four fun k => same (st (20 + k)) (n 0),
    four fun k => same (st (4 + k)) (w (v (4 + k))), four fun k => same (st (15 + k)) (w (v (8 + k))),
    .need .ge (x 2) (w (v 25)), .need .le (x 2) (w (v 24)),
    -- nothing is left behind that has waited longer than the window
    .unless .eq (x 2) (w (v 24)) (.seq (.set 7 (entryAt (x 2))) (.need .le (w (dat A1)) (plus (e7 13) (w (v 20))))) ]
/-- The entries taken are the statement's. -/
def settleTakes : List Act := [ fresh, .set 7 (entryAt (w (v 25))), .set 8 (minus (x 2) (w (v 25))), .loop 8 takeOne, four fun k => same (h k) (st (24 + k)) ]
/-- And the exits. -/
def settlePays : List Act :=
  [ fresh, putH 64 (n (inputBase + 8 * (dat R + 16))), putH 65 (n 0), .set 7 (.imm .add (.reg 6) 32), .set 8 (x 3), .loop 8 payOne, four fun k => same (h k) (st (28 + k)) ]
def settleSums : List Act :=
  [ -- the lamports of the entries taken
    .unless .eq (x 2) (w (v 25)) (.seq (.set 7 (entryAt (minus (x 2) (n 1)))) (putW (v 27) (e7 14))),
    bump (v 29) (h 65), .need .le (plus (w (v 29)) (w (v 32))) (w (v 27)) ]
def settleWrites : List Act :=
  [ putW (dat R) (n tagRecord), four fun k => putW (dat R + 1 + k) (w (key V + k)), putW (dat R + 5) (w (v 28)), putW (dat R + 6) (x 3),
    putW (dat R + 7) (x 3), four fun k => putW (dat R + 8 + k) (opener k),
    four fun k => putW (v (4 + k)) (st (11 + k)), putW (v 25) (x 2), bump (v 28) (n 1), putW (v 23) (w (dat A1)) ]
def settleF : Act := .all (settleChecks ++ (settleAccounts ++ (settleStatement ++ (settleTakes ++ (settlePays ++ (settleSums ++ settleWrites))))))

/-! ### Paying

`pay a e i`: `e` lamports from the vault to the account at `a`, counted at word `i`. -/
def pay (a : Nat) (e : Ex) (i : Nat) : Act := .all
  [.need .le e (w (v 3)), bump (lamports a) e, putW (lamports V) (minus (w (lamports V)) e), putW (v 3) (minus (w (v 3)) e), bump (v i) e]

/-- An exit. Accounts: the vault, the record, whom it is for. Data: 3; its number. -/
def claimChecks : List Act :=
  [shape 3 2, mine 2 V vaultWords, same (w (v 0)) (n tagVault), mine 2 A1 recordWords, same (w (dat A1)) (n tagRecord), sameW (dat A1 + 1) (key V),
    .need .lt (x 2) (w (dat A1 + 6)), .need .le (w (dat A1 + 6)) (n exitsMost)]
def claimPays : List Act :=
  [.set 7 (plus (n (inputBase + 8 * (dat A1 + 16))) (.imm .lsh (x 2) 6)), same (e7 5) (n 1),
    four fun k => same (e7 k) (w (key (A1 + room recordWords) + k)),
    put7 5 (n 0), putW (dat A1 + 7) (minus (w (dat A1 + 7)) (n 1)), pay (A1 + room recordWords) (e7 4) 30]
def claimF : Act := .all (claimChecks ++ claimPays)

/-- The end. Accounts: the vault, the clock, a new node, which is before every place. Data: 4. -/
def freezeF : Act := .all <|
  let args := 1
  let N := A1 + room 5
  [shape 3 args, vaultIs args 0, isClock A1, .need .gt (w (dat A1)) (plus (plus (w (v 23)) (w (v 21))) (w (v 22))),
    mine args N nodeWords, same (w (dat N)) (n 0),
    putW (dat N) (n tagNode), four fun k => putW (dat N + 1 + k) (w (key V + k)), putW (dat N + 5) (n 0), putW (dat N + 6) (n (2 ^ 33)),
    putW (v 1) (n 1)]

/-- An entry no batch took, back. Accounts: the vault, who has it back. Data: 5; its number. -/
def reclaimF : Act := .all <|
  let args := 2
  [shape 2 args, vaultIs args 1, .need .ge (x 2) (w (v 25)), .need .lt (x 2) (w (v 24)), .set 7 (entryAt (x 2)), same (e7 15) (n 1),
    four fun k => same (e7 (4 + k)) (w (key A1 + k)), put7 15 (n 0), pay A1 (e7 12) 31]

/-- The lamports of a Solana account of the settled ledger, to its address. Accounts: the vault, the node before the account's place, a new node, whom it is. Data: 6; the
other digests of the root (done transactions, registry), the ledger's vault, fees, slot and bond pool; the account's record, 6 blocks; the 32 siblings. -/
def escapeArgs : Nat := 1 + 12 + 24 + 128
/-- The node before, the new node, and whom it is for. -/
def nodeP : Nat := A1
def nodeN : Nat := A1 + room nodeWords
def escTo : Nat := A1 + room nodeWords + room nodeWords
def escapeChecks : List Act :=
  [shape 4 escapeArgs, vaultIs escapeArgs 1, mine escapeArgs nodeP nodeWords, same (w (dat nodeP)) (n tagNode), sameW (dat nodeP + 1) (key V),
    mine escapeArgs nodeN nodeWords, same (w (dat nodeN)) (n 0),
    -- a Solana account, whose address is whom it is for
    .need .ne (x 22) (n 0), .need .le (x 22) (n 3), sameX (key escTo) 14, .need .ne (x 23) (n 0), .need .lt (x 23) (n (2 ^ 60))]
def escapeRecord : List Act :=
  [fresh, absorb fun k => x (14 + k), absorb fun k => x (18 + k), absorb fun k => x (22 + k), absorb fun k => x (26 + k), absorb fun k => x (30 + k), absorb fun k => x (34 + k)]
/-- The sibling at `r7`: the node is on its left, or on its right. -/
def climbOne : Act := .all
  [ .unless .ne (.imm .and (h 64) 1) (n 0) (four fun k => putH (4 + k) (e7 k)),
    .unless .eq (.imm .and (h 64) 1) (n 0) (.seq (four fun k => putH (4 + k) (h k)) (four fun k => putH k (e7 k))),
    .call fCompress, putH 64 (.imm .rsh (h 64) 1), .set 7 (.imm .add (.reg 7) 32) ]
/-- The account's place: the low half of its address's first word. -/
def escPlace : Ex := .imm .rsh (.imm .lsh (x 14) 32) 32
def escapeClimb : List Act := [putH 64 escPlace, .set 7 (.imm .add (.reg 6) 304), .set 8 (n 32), .loop 8 climbOne]
/-- The ledger's root over the accounts', which the heap has. -/
def escapeRoot : List Act :=
  [ four fun k => putH (66 + k) (h k), fresh, absorb fun k => h (66 + k), absorb fun k => x (2 + k),
    absorb fun k => if k = 0 then x 11 else if k = 1 then w (v 25) else n 0,
    four fun k => putH (66 + k) (h k), fresh, absorb fun k => h (66 + k), absorb fun k => x (6 + k),
    absorb fun k => if k = 0 then x 10 else if k = 1 then x 12 else if k = 2 then x 13 else n 0,
    four fun k => same (h k) (w (v (4 + k))) ]
/-- The node between its neighbours, and the lamports. -/
def escapeLeaves : List Act :=
  [ putH 65 (.imm .add escPlace 1), .need .lt (w (dat nodeP + 5)) (h 65), .need .lt (h 65) (w (dat nodeP + 6)),
    putW (dat nodeN) (n tagNode), four fun k => putW (dat nodeN + 1 + k) (w (key V + k)), putW (dat nodeN + 5) (h 65), putW (dat nodeN + 6) (w (dat nodeP + 6)),
    putW (dat nodeP + 6) (h 65),
    pay escTo (x 23) 32, .need .le (plus (w (v 29)) (w (v 32))) (w (v 27)) ]
def escapeF : Act := .all (escapeChecks ++ (escapeRecord ++ (escapeClimb ++ (escapeRoot ++ escapeLeaves))))

/-- A record with nothing left to claim, whose rent goes to who opened its batch's check. Accounts: the record, who that is. Data: 7. -/
def closeF : Act := .all <|
  let args := 1
  let to := V + room recordWords
  [shape 2 args, mine args V recordWords, same (w (dat V)) (n tagRecord), same (w (dat V + 7)) (n 0), sameW (dat V + 8) (key to),
    bump (lamports to) (w (lamports V)), putW (lamports V) (n 0), putW (dat V) (n 0)]

def handlers : List Act := [openF, depositF, settleF, claimF, freezeF, reclaimF, escapeF, closeF, .need .ne (n 0) (n 0)]

/-- The accounts are different, and `r6` is after them. -/
def walk : Act := .all
  [ .need .ne (w 0) (n 0), .need .le (w 0) (n 8), .set 6 (n (inputBase + 8)), .set 7 (w 0),
    .loop 7 (.seq (.need .eq (.imm .and (.at_ 6 0) 255) (n 255))
      (.set 6 (plus (plus (.reg 6) (n (8 * 1292))) (.imm .lsh (.imm .rsh (.imm .add (.at_ 6 80) 7) 3) 3)))) ]

def mainF : Act := .all <|
  [walk, .set 9 (n heapBase), .set 8 (x 1), .need .lt (.reg 8) (n 8)] ++
  (List.range 8).map fun k => .unless .ne (.reg 8) (n k) (.call (fHandlers + k))

/-- The program. -/
def program : List Act := mainF :: handlers ++ [compressF fRound, roundF]

theorem program_fine : fine program = true := by decide +kernel
theorem program_at : program[fCompress]? = some (compressF fRound) ∧ program[fRound]? = some roundF := ⟨rfl, rfl⟩
theorem program_fits : (program.map Act.fn).all Code.ok = true := by decide +kernel

def build : Except String Assembled := assemble (program.map Act.fn) ByteArray.empty

/-- **What is written is the program.** -/
theorem build_is {out : Assembled} (h : build = .ok out) : Is out.prog (program.map Act.fn) := (assemble_is h program_fits).1

#assert_std_axioms build_is

end SolanaLift.Vault.Core
