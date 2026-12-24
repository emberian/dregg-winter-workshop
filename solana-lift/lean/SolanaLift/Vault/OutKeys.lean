-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Settle
import SolanaLift.Vault.Consent

/-!
# Who may have an account of a key out of a frozen vault

`Takes` of `PanZk.Zkvm.SolanaSquaredBook.WindOut`, by what a call shows (`bridge.rs`'s `takes`, `dsig_solana_wire::wind_out::Escape::asks`). An account of a key has no address on this chain, so
its holder signs where its lamports go, for the vault or for the instance below it that the account is of:

* the Ed25519 key that the account is under (`kSigner`), or the owner of the program it is under when it has no floor (`kOwner`), signs for all that is left;
* the owner of a program with a floor (`kRuns`) shows the program, which runs on the account's state (`runF`);
* the owner of a treasury (`kTreasury`) shows one update of its circuit by the wires (`satF`), and is paid what the count gains.

The runtime has checked the signature in another instruction of the transaction (`signedF`). Which key the account is under is a hash of all that the call shows of it (`keyF`).
-/

namespace SolanaLift.Vault.Out
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def kSelf := 0
def kOneTime := 1
def kSigner := 2
def kOwner := 3
def kRuns := 4
def kTreasury := 5
def kProved := 6

/-! ## Words -/

def oKind := own + 2048
/-- The account: its address in the ledger, its key, its commitment, its lamports, and how many of them left before. -/
def oKey := own + 2056
def oVk := own + 2088
def oCm := own + 2120
def oLam := own + 2152
def oPaid := own + 2160
/-- What is signed, 50 bytes; and the name of the ledger that the account is of. -/
def oMsg := own + 2168
def oName := own + 2224
/-- The account that has the transaction's instructions, and which of them has the signatures: its data and its length. -/
def oSys := own + 2256
def oIdx := own + 2264
def oData := own + 2272
def oLen := own + 2280
def oI := own + 2288
def oCount := own + 2296
def oEntry := own + 2304
def oFound := own + 2312
/-- Who signed; and two digests of 50 bytes that the key is made of, with room for two made here. -/
def oPk := own + 2320
def oA := own + 2328
def oB := own + 2336
def oDigA := own + 2344
def oDigB := own + 2400
/-- The last block of a word to sign. -/
def oLast := own + 2456
/-- The state of a program, or the count of a treasury before and after. -/
def oFrom := own + 2488
def oTill := own + 2496
/-- A program or a circuit: where it is and its bytes. -/
def oCode := own + 2504
def oCodeLen := own + 2512
/-- A product's halves. -/
def oL := own + 2520
def oR := own + 2528
def oZ := own + 2536

def fSigned := 12
def fKey := 13
def fRun := 14
def fSat := 15
def fTakes := 16

/-! ## Signatures -/

/-- The digest of the account's key as the call shows it, with the signer at `oPk`: at `lanes`. -/
def keyF : Stm := .all [
  .unless (ne (at_ oKind) (lit kSigner)) <| begin fAbsorb "solana-squared.vk.signer/v1",
  .unless (eq (at_ oKind) (lit kSigner)) <| .all [
    .unless (ne (at_ oKind) (lit kTreasury)) <| begin fAbsorb "solana-squared.vk.vault/v1",
    .unless (eq (at_ oKind) (lit kTreasury)) <| begin fAbsorb "solana-squared.vk.program/v1",
    part fAbsorb (at_ oA) 50, part fAbsorb (at_ oB) 50],
  part fAbsorb (at_ oPk) 32, finish fPermute]

/-- What of the `n` bytes at `a` is not as at `b`: zero when nothing is. -/
def unlike (n : Nat) (a b : E) (oa ob : Nat := 0) : E := ((pieces n).map fun (w, i) => .bin .xor (.ld w a (oa + i)) (.ld w b (ob + i))).foldl (.bin .or) 0

/-- One signature: it is all in this instruction. When it is of the word at `oMsg` and by whom the account's key names, `oFound` says so. -/
def signatureS : Stm :=
  let o (k : Nat) : E := w2 (at_ oEntry) (2 * k)
  .all [
    must 700 (eq (o 1) 0xffff), must 700 (eq (o 3) 0xffff), must 700 (eq (o 6) 0xffff),
    must 701 (le (o 2 + 32) (at_ oLen)), must 701 (le (o 4 + o 5) (at_ oLen)),
    .unless (ne (o 5) 50) <| .unless (ne (unlike 50 (at_ oData + o 4) (lit oMsg)) 0) <| .all [
      put oPk (at_ oData + o 2), .call fKey, .unless (ne (unlike 32 (lit lanes) (lit oVk)) 0) <| put oFound 1],
    put oEntry (at_ oEntry + 14), put oI (at_ oI + 1)]

/-- Some signature of the instruction `oIdx` of the transaction is of the word at `oMsg`, by who holds the account's key. -/
def signedF : Stm :=
  let sysd := at_ oSys + lit aData
  .all [
    SealedQueue.isKey 702 (at_ oSys) aKey SealedQueue.instructionsKey,
    must 703 (lt (at_ oIdx) (w2 sysd)),
    put oData (sysd + w2 (sysd + .bin .lsh (at_ oIdx) 1) 2), put oData (at_ oData + 2 + w2 (at_ oData) * 33),
    SealedQueue.isKey 704 (at_ oData) 0 SealedQueue.ed25519Key,
    put oLen (w2 (at_ oData) 32), put oData (at_ oData + 34),
    must 705 (ne (at_ oLen) 0), put oCount (w1 (at_ oData)), must 706 (le (2 + at_ oCount * 14) (at_ oLen)),
    put oI 0, put oFound 0, put oEntry (at_ oData + 2),
    .unless (eq (at_ oCount) 0) <| .loop signatureS (lt (at_ oI) (at_ oCount)),
    must 707 (eq (at_ oFound) 1)]

/-! ## A key's program

`ExecCanon`, `claim_run::canon`: a command and then an expression, in prefix form, on three registers of which the first is the state. What is to be done is on a stack, each thing in eight words:
which, how deep it may still nest, whether it is done or only passed over, and three words of its own. Values are on another. -/

def pAt := own + 2544
def pSp := own + 2552
def pVp := own + 2560
def pOp := own + 2568
def pNest := own + 2576
def pOn := own + 2584
def pX := own + 2592
def pY := own + 2600
def pU := own + 2608
def pW := own + 2616
def pC := own + 2624
def pD := own + 2632
def pRegs := own + 2640
/-- The two stacks, each of at most a hundred. -/
def pStack := heap + 12288
def pVals := heap + 20480

def tCmd := 0
def tExp := 1
def tSet := 2
def tIf := 3
def tAssert := 4
def tTimes := 5
def tBody := 6
def tRound := 7
def tBin := 8

def push (op : Nat) (nest on : E) (u v w : E := 0) : Stm :=
  let s := lit pStack + .bin .lsh (at_ pSp) 6
  .all [must 710 (lt (at_ pSp) 100), .st .b8 s 0 (lit op), .st .b8 s 8 nest, .st .b8 s 16 on, .st .b8 s 24 u, .st .b8 s 32 v, .st .b8 s 40 w, put pSp (at_ pSp + 1)]
def pushV (v : E) : Stm := .all [must 711 (lt (at_ pVp) 100), .st .b8 (lit pVals + .bin .lsh (at_ pVp) 3) 0 v, put pVp (at_ pVp + 1)]
def popV (x : Nat) : Stm := .all [must 712 (ne (at_ pVp) 0), must 711 (le (at_ pVp) 100), put pVp (at_ pVp - 1), put x (w8 (lit pVals + .bin .lsh (at_ pVp) 3))]
/-- The next byte of the program. -/
def nextByte (x : Nat) : Stm := .all [must 713 (lt (at_ pAt) (at_ oCodeLen)), put x (w1 (at_ oCode + at_ pAt)), put pAt (at_ pAt + 1)]
def isOp (n : Nat) (s : Stm) : Stm := .unless (ne (at_ pOp) (lit n)) s
def on (s : Stm) : Stm := .unless (ne (at_ pOn) 1) s

/-- `oZ := oL * oR`, where that is a word. -/
def times (r : Nat) : Stm :=
  let hi (e : E) : E := .bin .rsh e 32
  let lo (e : E) : E := .bin .and e (.lit 0xffffffff)
  .all [
    need r [eq (hi (at_ oL)) 0, eq (hi (at_ oR)) 0],
    put oZ (hi (at_ oL) * lo (at_ oR) + lo (at_ oL) * hi (at_ oR)), must r (le (at_ oZ) (.lit 0xffffffff)), put oZ (.bin .lsh (at_ oZ) 32),
    must r (le (lo (at_ oL) * lo (at_ oR)) (.lit 0xffffffffffffffff - at_ oZ)), put oZ (at_ oZ + lo (at_ oL) * lo (at_ oR))]

/-- A command: nothing, a register set, two of them, one of two by a comparison, a comparison that holds, or one again and again. -/
def cmdS : Stm := .all [
  must 714 (ne (at_ pNest) 0), put pNest (at_ pNest - 1), nextByte pC, must 715 (le (at_ pC) 5),
  .unless (ne (at_ pC) 1) <| .all [nextByte pU, must 716 (lt (at_ pU) 3), push tSet 0 (at_ pOn) (at_ pU), push tExp (at_ pNest) (at_ pOn)],
  .unless (ne (at_ pC) 2) <| .all [push tCmd (at_ pNest) (at_ pOn), push tCmd (at_ pNest) (at_ pOn)],
  .unless (ne (at_ pC) 3) <| .all [push tIf (at_ pNest) (at_ pOn), push tExp (at_ pNest) (at_ pOn), push tExp (at_ pNest) (at_ pOn)],
  .unless (ne (at_ pC) 4) <| .all [push tAssert 0 (at_ pOn), push tExp (at_ pNest) (at_ pOn), push tExp (at_ pNest) (at_ pOn)],
  .unless (ne (at_ pC) 5) <| .all [push tTimes (at_ pNest) 0, push tExp (at_ pNest) (at_ pOn)]]

/-- An expression: a register, a word, or two of them joined. One that is passed over is zero. -/
def expS : Stm := .all [
  must 714 (ne (at_ pNest) 0), put pNest (at_ pNest - 1), nextByte pC, must 715 (le (at_ pC) 4), put pX 0,
  .unless (ne (at_ pC) 0) <| .all [nextByte pU, on (.all [must 716 (lt (at_ pU) 3), put pX (w8 (lit pRegs + .bin .lsh (at_ pU) 3))])],
  .unless (ne (at_ pC) 1) <| .all [must 713 (le (at_ pAt + 8) (at_ oCodeLen)), on (put pX (w8 (at_ oCode + at_ pAt))), put pAt (at_ pAt + 8)],
  .unless (lt 1 (at_ pC)) <| pushV (at_ pX),
  .unless (le (at_ pC) 1) <| .all [push tBin 0 (at_ pOn) (at_ pC), push tExp (at_ pNest) (at_ pOn), push tExp (at_ pNest) (at_ pOn)]]

/-- Two values joined: their sum, their product, or what the first has more. -/
def binS : Stm := .all [
  popV pY, popV pX, put pD 0,
  on <| .all [
    .unless (ne (at_ pU) 2) <| .all [must 717 (le (at_ pX) (.lit 0xffffffffffffffff - at_ pY)), put pD (at_ pX + at_ pY)],
    .unless (ne (at_ pU) 3) <| .all [put oL (at_ pX), put oR (at_ pY), times 717, put pD (at_ oZ)],
    .unless (ne (at_ pU) 4) <| .unless (le (at_ pX) (at_ pY)) <| put pD (at_ pX - at_ pY)],
  pushV (at_ pD)]

/-- The thing on top is done. -/
def stepS : Stm :=
  let s := lit pStack + .bin .lsh (at_ pSp) 6
  .all [
    must 710 (le (at_ pSp) 100), put pSp (at_ pSp - 1), put pOp (w8 s), put pNest (w8 s 8), put pOn (w8 s 16), put pU (w8 s 24), put pW (w8 s 32), put pC (w8 s 40),
    isOp tCmd cmdS, isOp tExp expS, isOp tBin binS,
    isOp tSet <| .all [popV pX, on <| .st .b8 (lit pRegs + .bin .lsh (at_ pU) 3) 0 (at_ pX)],
    isOp tIf <| .all [
      popV pY, popV pX, put pU 0, put pW 0, on <| .all [.unless (lt (at_ pY) (at_ pX)) (put pU 1), .unless (le (at_ pX) (at_ pY)) (put pW 1)],
      push tCmd (at_ pNest) (at_ pW), push tCmd (at_ pNest) (at_ pU)],
    isOp tAssert <| .all [popV pY, popV pX, on <| must 718 (le (at_ pX) (at_ pY))],
    -- As often as the value says. The command is passed over first, to know where it ends.
    isOp tTimes <| .all [popV pX, push tBody (at_ pNest) 0 (at_ pX) (at_ pAt), push tCmd (at_ pNest) 0],
    isOp tBody <| push tRound (at_ pNest) 0 (at_ pU) (at_ pW) (at_ pAt),
    isOp tRound <| .all [
      .unless (ne (at_ pU) 0) <| put pAt (at_ pC),
      .unless (eq (at_ pU) 0) <| .all [push tRound (at_ pNest) 0 (at_ pU - 1) (at_ pW) (at_ pC), put pAt (at_ pW), push tCmd (at_ pNest) 1]]]

/-- The program of `oCodeLen` bytes at `oCode` runs on `oFrom`. What it comes to is not asked for: that it does is what the floor says. -/
def runF : Stm := .all [
  put pAt 0, put pSp 0, put pVp 0, put pRegs (at_ oFrom), put (pRegs + 8) 0, put (pRegs + 16) 0,
  push tExp 24 1, push tCmd 24 1,
  .loop stepS (ne (at_ pSp) 0),
  must 719 (eq (at_ pAt) (at_ oCodeLen))]

/-! ## A treasury's circuit

`CircuitSat`, `vault_floor::satisfied`: rows of the same gates, each a sum or a product of three wires. -/

def sGate := own + 2664
def sEnd := own + 2672
def sRow := own + 2680
def sWits := own + 2688
def sM := own + 2696
def sIn := own + 2704
def sOut := own + 2712
def sW := own + 2720

def gateLen := 28

/-- The wire at `sGate + o`: what comes into the row, what goes out of it, one of its own, or a constant. Its value goes to `x`. -/
def wire (x o : Nat) : Stm :=
  let g := at_ sGate
  let is (n : Nat) (s : Stm) : Stm := .unless (ne (w1 g o) (lit n)) s
  .all [is 0 (put x (at_ sIn)), is 1 (put x (at_ sOut)), is 2 (.all [must 730 (lt (w8 g (o + 1)) (at_ sM)), put x (w8 (at_ sWits + .bin .lsh (w8 g (o + 1)) 3))]), is 3 (put x (w8 g (o + 1)))]

def gateS : Stm := .all [
  wire oL 1, wire oR 10, wire sW 19,
  .unless (ne (w1 (at_ sGate)) 0) <| .all [must 731 (le (at_ oL) (.lit 0xffffffffffffffff - at_ oR)), put oZ (at_ oL + at_ oR)],
  .unless (eq (w1 (at_ sGate)) 0) <| times 731,
  must 732 (eq (at_ oZ) (at_ sW)), put sGate (at_ sGate + lit gateLen)]

/-- A gate is a sum or a product of wires of the four kinds, and one without a number has zeros there. -/
def gateGood : Stm :=
  let g := at_ sGate
  .all [
    must 733 (le (at_ sGate + lit gateLen) (at_ sEnd)), must 734 (le (w1 g) 1),
    .all <| [1, 10, 19].map fun o => .all [must 734 (le (w1 g o) 3), .unless (lt 1 (w1 g o)) <| must 734 (eq (w8 g (o + 1)) 0)],
    put sGate (at_ sGate + lit gateLen)]

def rowS : Stm := .all [
  next 735 sWits 0, must 735 (le (.bin .lsh (at_ sM) 3 + 8) (at_ xLeft)), put xAt (at_ xAt + .bin .lsh (at_ sM) 3), put sOut (w8 (at_ xAt)), put xAt (at_ xAt + 8),
  put xLeft (at_ xLeft - .bin .lsh (at_ sM) 3 - 8),
  put sGate (at_ oCode + 8), .unless (eq (at_ sGate) (at_ sEnd)) <| .loop gateS (ne (at_ sGate) (at_ sEnd)),
  put sIn (at_ sOut), put sRow (at_ sRow - 1)]

/-- The circuit of `oCodeLen` bytes at `oCode` goes from `oFrom` to `oTill` on the wires that are left of the data. -/
def satF : Stm := .all [
  must 736 (le 8 (at_ oCodeLen)), put sEnd (at_ oCode + at_ oCodeLen), put sGate (at_ oCode + 8),
  .unless (eq (at_ sGate) (at_ sEnd)) <| .loop gateGood (ne (at_ sGate) (at_ sEnd)),
  must 737 (ne (at_ xLeft) 0), put sM (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1),
  put sIn (at_ oFrom), put sRow (w8 (at_ oCode)), .unless (eq (at_ sRow) 0) <| .loop rowS (ne (at_ sRow) 0),
  must 738 (eq (at_ sIn) (at_ oTill)), must 739 (eq (at_ xLeft) 0)]

/-! ## What the holder shows -/

/-- `out := digest50(label, bytes)`, all fifty bytes. -/
def digest (label : String) (out a n : E) : Stm := .all [begin fAbsorb label, part fAbsorb a n, finish fPermute, copy 50 out (lit lanes)]

/-- The commitment of the account is to the word at `x`. -/
def opensTo (r x : Nat) : Stm := .all [begin fAbsorb "solana-squared.cell/v1", part fAbsorb (lit x) 8, finish fPermute, same r 32 (lit lanes) (lit oCm)]

/-- The word to sign: of the ledger, the account, who is paid (`key`), and the block at `oLast`. -/
def word_ : Stm := .all [
  zero 50 (lit oMsg), compress fPermute (lit oMsg) (lit oMsg) (lit oName), compress fPermute (lit oMsg) (lit oMsg) (lit oKey), compress fPermute (lit oMsg) (lit oMsg) key 0 0 aKey,
  compress fPermute (lit oMsg) (lit oMsg) (lit oLast)]

/-- All that is left of the account, by a consent (`consentFor`). -/
def whole : Stm := .all [
  must 740 (lt (at_ oPaid) (at_ oLam)), put xAmount (at_ oLam - at_ oPaid), zero 32 (lit oLast), put oLast 10, word_]

def runsS : Stm := .all [
  next 741 oB 50, next 741 oFrom 8, put oFrom (w8 (at_ oFrom)), put oCode (at_ xAt), put oCodeLen (at_ xLeft), put xLeft 0,
  opensTo 742 oFrom, .call fRun, digest "panzk.vk-refine.program" (lit oDigA) (at_ oCode) (at_ oCodeLen), put oA (lit oDigA), whole]

def treasuryS : Stm := .all [
  next 743 oA 50, next 743 oFrom 8, put oFrom (w8 (at_ oFrom)), next 743 xAmount 8, put xAmount (w8 (at_ xAmount)), next 743 oCodeLen 2, put oCodeLen (w2 (at_ oCodeLen)),
  must 743 (le (at_ oCodeLen) (at_ xLeft)), put oCode (at_ xAt), put xAt (at_ xAt + at_ oCodeLen), put xLeft (at_ xLeft - at_ oCodeLen),
  opensTo 744 oFrom,
  -- The count goes on from what the treasury was paid since.
  must 745 (le (at_ oFrom) (.lit 0xffffffffffffffff - at_ oPaid)), put oFrom (at_ oFrom + at_ oPaid),
  must 745 (le (at_ oFrom) (.lit 0xffffffffffffffff - at_ xAmount)), put oTill (at_ oFrom + at_ xAmount),
  .call fSat, must 746 (ne (at_ xAmount) 0), must 746 (le (at_ oPaid) (at_ oLam)), must 746 (le (at_ xAmount) (at_ oLam - at_ oPaid)),
  digest "panzk.vk-refine.circuit" (lit oDigB) (at_ oCode) (at_ oCodeLen), put oB (lit oDigB),
  put oLast 11, put (oLast + 8) (at_ oFrom), put (oLast + 16) (at_ oTill), put (oLast + 24) 0, word_]

/-- What is asked where the holder signs in the transaction: which instruction has the signature, and what its kind reads. -/
def signedFor : Stm := .all [
  must 748 (ne (at_ xLeft) 0), put oIdx (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1),
  .unless (ne (at_ oKind) (lit kSigner)) <| .all [must 749 (eq (at_ xLeft) 0), whole],
  .unless (ne (at_ oKind) (lit kOwner)) <| .all [must 749 (eq (at_ xLeft) 100), put oA (at_ xAt), put oB (at_ xAt + 50), whole],
  .unless (ne (at_ oKind) (lit kRuns)) runsS,
  .unless (ne (at_ oKind) (lit kTreasury)) treasuryS,
  .call fSigned]

/-- How many lamports the account `key` may have of the account of the ledger, at `xAmount`, by what is left of the data. -/
def takesF : Stm := .all [
  must 747 (le (lit kOneTime) (at_ oKind)), must 747 (le (at_ oKind) (lit kTreasury)),
  .unless (eq (at_ oKind) (lit kOneTime)) signedFor,
  -- In place of the sysvar, the run that read the signature.
  .unless (ne (at_ oKind) (lit kOneTime)) <| .all [must 749 (eq (at_ xLeft) 0), whole, Consent.agreed (at_ oSys) vault (lit oMsg) (lit oVk)]]

def parts : List Stm := [signedF, keyF, runF, satF, takesF]

example : sW + 8 ≤ pStack ∧ pStack + 6400 ≤ pVals ∧ pVals + 800 ≤ heap + 32768 ∧ Settle.zRecord + 8 ≤ oKind := by decide

end SolanaLift.Vault.Out
