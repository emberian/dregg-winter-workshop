-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Layout
import SolanaLift.Vault.Settle

/-!
# Claims about keys

`dsig_solana_wire::claim_run`'s `open`, `leg`, `proven_leg`, `consent`, `floor`, `number` and `admitted`, and writing and closing the account. What each finds is `L1Claims.Call.finds`: the
statement is made here from the evidence, and its digest is chained (`holds`).
-/

namespace SolanaLift.Shown
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit SealedQueue

set_option autoImplicit false

/-! ## The functions of the program, after the vault's -/

/-- How many the vault has before them (`Program` checks it). -/
def fBase := 12

def fSigned := fBase + 0
def fExp := fBase + 1
def fCmd := fBase + 2
def fSatisfied := fBase + 3
def fApp := fBase + 4
def fBits := fBase + 5
def fNumber := fBase + 6
def fGoal := fBase + 7

/-! ## Digests -/

def comp (out a b : E) (oo oa ob : Nat := 0) : Stm := compress fPermute out a b oo oa ob

/-- A chain begins, and takes a block. -/
def chain0 : Stm := zero 32 (lit gChain)
def link_ (b : E) (o : Nat := 0) : Stm := comp (lit gChain) (lit gChain) b 0 0 o
/-- A block of four words. -/
def words4 (a b c d : E) : Stm := .all [put gBlock a, put (gBlock + 8) b, put (gBlock + 16) c, put (gBlock + 24) d]
def linkW (a b c d : E) : Stm := words4 a b c d ++ link_ (lit gBlock)

/-- The digest of some parts, framed, at `lanes`. -/
def framed (label : String) (ps : List (E × E)) : Stm := .all <| [begin fAbsorb label] ++ ps.map (fun p => part fAbsorb p.1 p.2) ++ [finish fPermute]
def framedTo (out : E) (label : String) (ps : List (E × E)) (n : Nat := 32) : Stm := framed label ps ++ copy n out (lit lanes)

/-- The statement whose blocks are chained at `gChain` holds. -/
def holds : Stm := .all [comp claims claims (lit gChain) (hw hClaims) (hw hClaims) 0, setHd hCount (hd hCount + 1)]
def foreign : Stm := setHd hForeign (hd hForeign + 1)

/-! ## The account -/

/-- It is one of claims, of the one who signs. -/
def isClaims : Stm := .all [
  owned 700 claims, signer 701 (at_ gPayer), must 702 (.mk .ge (w8 claims aLen) (lit (headLen + messageLen))), must 703 (eq (hd 0) (.lit tag)), same 704 32 claims (at_ gPayer) (hw hPayer) aKey]
/-- Words that have a place in the head, or none, all the while that a message is carried out (`Kept.pointer`): so far from `g`. They have none yet. -/
def pointers : List Nat := [4808, 4896, 4496, 5472, 5768, 5376, 5392, 6960, 4688]
/-- What an instruction on the account begins with: account 0 signs, account 1 is of claims and is that one's. -/
def opened : Stm := .all [
  must 706 (le 2 (at_ countAt)), zero 32 (lit gZero), put gPayer (acct 0), put gClaims (acct 1), put sPos 0, .all (pointers.map fun o => put (g + o) 0), isClaims]
def idle : Stm := must 705 (eq (hd hPhase) (lit pIdle))

/-- Where the data goes on. What is read is inside it. -/
def from_ (n : Nat) : Stm := put gFrom (dat n) ++ put gEnd (ixd + ixl)
def left_ : E := at_ gEnd - at_ gFrom
def has (r : Nat) (n : E) : Stm := must r (le n left_)
def pass (n : E) : Stm := put gFrom (at_ gFrom + n)

/-! ### Opening -/

def kStack := g + 256
def kHeap := g + 264
def kBook := g + 272
/-- The digest under way, 50 bytes, and the parts of the profile. -/
def kId := g + 280
def kAssets := g + 336
def kAssetsN := g + 344
def kBridged := g + 352
def kBridgedN := g + 360
def kProfile := g + 368
def kPrograms := g + 384
def kRecs := g + 592

/-- A record of a hashed program (`claim_run::Record`), in words: tag, sealed digest, key, streaming Merkle state (`rcPhase..rcDone`), whether it is done, and the `solana-squared.program/v2` digest. -/
def rcSealed := 1
def rcKey := 5
def rcPhase := 9
def rcDone := 134
def rcDigest := 135
def rcStateBytes := 8 * (rcDone - rcPhase)
def recordLen := 8 * 142

/-- Program `i` of the ledger is the one of record `i`. -/
def takeProgram (i : Nat) : Stm := .unless (le (at_ kRecs) (lit i)) <|
  let r := acct (3 + i)
  .all [
    owned 710 r, must 711 (eq (w8 r aLen) (lit recordLen)), must 712 (eq (w8 r (hw 0)) (.lit recordTag)), must 713 (eq (w8 r (hw rcDone)) 1),
    copy 32 claims r (hw (hProgram + 4 * i)) (hw rcKey), copy 32 claims r (hw (hSealed + 4 * i)) (hw rcSealed), copy 50 (lit kPrograms) r (50 * i) (hw rcDigest)]

/-- A length of four bytes and as many bytes: where they are and how many. -/
def long (at__ n : Nat) : Stm := .all [has 714 4, put n (w4 (at_ gFrom)), pass 4, has 714 (at_ n), put at__ (at_ gFrom), pass (at_ n)]

/-- The programs, the assets and the rent of a ledger that runs Solana's transactions. -/
def openSolana : Stm := .all [
  long kAssets kAssetsN, long kBridged kBridgedN, has 714 50, put kProfile (at_ gFrom), pass 50,
  must 715 (le (at_ kRecs) (lit maxPrograms)), .all ((List.range maxPrograms).map takeProgram),
  let p := at_ kProfile
  .all [
    framed "solana-squared.chain/v1" [(lit kId, 50), (at_ kAssets, at_ kAssetsN), (at_ kBridged, at_ kBridgedN), (lit kPrograms, at_ kRecs * 50), (p, 32), (p + 32, 1), (p + 33, 17)],
    copy 50 claims (lit lanes) (hw hChain), setHd hSolana 1, setHd hPrograms (at_ kRecs),
    setHd hRent (w8 p 33), setHd (hRent + 1) (w8 p 41), setHd (hRent + 2) (w1 p 49)],
  framedTo (lit kId) "solana-squared.step-solana/v1" [(lit kId, 50), (hp hChain, 50)] 50]

/-- `x` with the label of a level's end, the constants of the checker's ids, and the index zero. -/
def levelTag : UInt64 := 0x5A4C4C564C4E4431
def exprTag : UInt64 := 0x5A4C4558504E4431
def preTag : UInt64 := 0x5A4F4C4E50524531
def goalTag : UInt64 := 0x5A4F4C4E474F414C

def beginTerms : Stm := .all <| [
    words4 (.lit levelTag) 5 0 0, comp (lit gDig) (lit gBlock) (lit gZero)] ++
  ((List.range ids).map fun i => words4 (.lit exprTag) 3 (hd (hIds + i)) 0 ++ comp claims (lit gBlock) (lit gDig) (hw (hConsts + 4 * i))) ++ [
    copy 32 claims claims (hw hIndex) (hw (hConsts + 4 * 3)), setHd hIndices 1]

def checkerLen := 8 * (4 + 6 + ids)

/-- What an account of claims is opened with, but its name. -/
def openBody : Stm := .all [
  fillZero (hp 0) (lit headLen), put kRecs (at_ countAt - 3),
  from_ 1, has 714 (4 + 4 + 48 + 1), put kStack (w4 (at_ gFrom)), put kHeap (w4 (at_ gFrom) 4), put kBook (at_ gFrom + 8), pass 56,
  must 725 (eq (.bin .and (.bin .or (at_ kStack) (at_ kHeap)) 7) 0), must 725 (le (at_ kStack) (lit maxStack)), must 725 (le (at_ kHeap) (lit maxHeap)),
  must 725 (le (lit messageLen + at_ kStack + at_ kHeap) memLen),
  copy 32 (lit kId) (acct 1) 0 aKey, zero 18 (lit kId) 32,
  put kProfile (w1 (at_ gFrom)), pass 1,
  .unless (eq (at_ kProfile) 1) <| must 726 (eq (at_ kRecs) 0),
  .unless (ne (at_ kProfile) 1) openSolana,
  has 714 1, put kProfile (w1 (at_ gFrom)), pass 1,
  .unless (ne (at_ kProfile) 1) <| .all [
    has 714 (lit checkerLen), copy checkerLen claims (at_ gFrom) (hw hChecker), pass (lit checkerLen), setHd hFloors 1, beginTerms,
    framed "solana-squared.floor-checker/v1" [(hp hChecker, lit checkerLen)], copy 50 (lit gDig) (lit lanes),
    framedTo (lit kId) "solana-squared.step-floors/v1" [(lit kId, 50), (lit gDig, 50)] 50],
  must 714 (eq left_ 0),
  copy 32 claims (at_ gPayer) (hw hPayer) aKey, copy 32 claims (acct 1) (hw hVault) aKey, setHd hStack (at_ kStack), setHd hHeap (at_ kHeap),
  framedTo (hp hInst) "solana-squared.step-instance/v1" [(lit kId, 50), (at_ kBook, 48)]]
/-- What is asked of the accounts first. -/
def openStart : Stm := .all [
  must 720 (le 3 (at_ countAt)), zero 32 (lit gZero), put gPayer (acct 0), put gClaims (acct 2), put sPos 0, .all (pointers.map fun o => put (g + o) 0),
  signer 721 (at_ gPayer), owned 722 claims, must 723 (.mk .ge (w8 claims aLen) (lit (headLen + messageLen))), must 724 (eq (hd 0) 0)]
/-- Accounts: payer (signer), the vault, the account of claims, new and of any bytes, and the records of the ledger's programs. Data: stack, heap, the step book's digest, then what the ledger is
(`claim_run::open`). -/
def open_ : Stm := .seq (.seq openStart openBody) (setHd 0 (.lit tag))

/-- Data: where in the memory, then bytes. -/
def write : Stm := .all [
  opened, must 730 (eq (at_ countAt) 2), must 731 (lt 5 ixl), idle,
  intoBy Vault.sysMemcpy (w4 ixd 1) (dat 5) (ixl - 5)]

def close_ : Stm := .all [opened, must 733 (eq (at_ countAt) 2), must 734 (eq ixl 1), close claims (at_ gPayer)]

/-! ## Signatures -/

/-- Whose signature is looked for, of which bytes; whether it is there. -/
def sKey := g + 608
def sMsg := g + 616
def sLen := g + 624
def sIs := g + 632
def sData := g + 640
def sSize := g + 648
def sEntry := g + 656
def sI := g + 664
def sN := g + 672
def sA := g + 680
def sB := g + 688
def sRest := g + 696
def sSame := g + 704

/-- Whether the `sRest` bytes at `sA` and `sB` are the same, in `sSame`: by words, then bytes. -/
def sameBytes : Stm := .all [
  put sSame 1,
  .unless (lt (at_ sRest) 8) <| .loop (.all [
    .unless (eq (w8 (at_ sA)) (w8 (at_ sB))) <| put sSame 0, put sA (at_ sA + 8), put sB (at_ sB + 8), put sRest (at_ sRest - 8)]) (le 8 (at_ sRest)),
  .unless (eq (at_ sRest) 0) <| .loop (.all [
    .unless (eq (w1 (at_ sA)) (w1 (at_ sB))) <| put sSame 0, put sA (at_ sA + 1), put sB (at_ sB + 1), put sRest (at_ sRest - 1)]) (ne (at_ sRest) 0)]

/-- Whether the transaction's Ed25519 instruction with the number in the second byte of the data has the key's signature of the bytes. Every entry there is of bytes in that instruction. -/
def signedF : Stm :=
  let d := acct 2 + lit aData
  let o (k : Nat) : E := w2 (at_ sEntry) (2 * k)
  let x (j : Nat) : E := .bin .xor (w8 (at_ sData + o 2) (8 * j)) (w8 (at_ sKey) (8 * j))
  .all [
    isKey 740 (acct 2) aKey instructionsKey, put sIs 0,
    must 741 (lt (w1 ixd 1) (w2 d)), put sData (d + w2 (d + .bin .lsh (w1 ixd 1) 1) 2), put sData (at_ sData + 2 + w2 (at_ sData) * 33),
    isKey 742 (at_ sData) 0 ed25519Key, put sSize (w2 (at_ sData) 32), put sData (at_ sData + 34), must 743 (ne (at_ sSize) 0), put sN (w1 (at_ sData)),
    must 743 (le (2 + at_ sN * 14) (at_ sSize)), put sI 0, put sEntry (at_ sData + 2),
    .unless (eq (at_ sN) 0) <| .loop (.all [
      must 744 (eq (o 1) 0xffff), must 744 (eq (o 3) 0xffff), must 744 (eq (o 6) 0xffff), must 745 (le (o 2 + 32) (at_ sSize)), must 745 (le (o 4 + o 5) (at_ sSize)),
      .unless (ne (.bin .or (.bin .or (x 0) (x 1)) (.bin .or (x 2) (x 3))) 0) <| .unless (ne (o 5) (at_ sLen)) <| .all [
        put sA (at_ sData + o 4), put sB (at_ sMsg), put sRest (at_ sLen), sameBytes, .unless (eq (at_ sSame) 0) <| put sIs 1],
      put sEntry (at_ sEntry + 14), put sI (at_ sI + 1)]) (lt (at_ sI) (at_ sN))]

def signedBy (k m n : E) : Stm := .all [put sKey k, put sMsg m, put sLen n, .call fSigned, must 746 (eq (at_ sIs) 1)]

/-! ## Keys -/

def signerVk (pk : E) : Stm := framedTo (lit gVk) "solana-squared.vk.signer/v1" [(pk, 32)]
def ownedVk (label : String) (a c owner : E) : Stm := framedTo (lit gVk) label [(a, 50), (c, 50), (owner, 32)]
def programVk (p c owner : E) : Stm := ownedVk "solana-squared.vk.program/v1" p c owner
def vaultVk (f c owner : E) : Stm := ownedVk "solana-squared.vk.vault/v1" f c owner

/-- The commitment of a program's account in the state at `a`. -/
def cell (out : E) (a : E) : Stm := framedTo out "solana-squared.cell/v1" [(a, 8)]

/-! ### A key's program

`panzk.vk-refine.program`, a prefix code (Lean `ExecCanon`). A function that calls itself keeps its words on a stack of the heap, `cSp` levels high. -/

def cAt := g + 712
def cRegs := g + 720
def cOut := g + 744
def cOn := g + 752
def cSp := g + 760
def cEnd := g + 768
def cX := g + 776
def cOp := g + 784
def cT := g + 792
/-- Room for the nesting there may be, of six words a level. -/
def cStack := g + 1024
def nest := 24
def cLevel := 48

/-- Word `i` of this level. -/
def level : E := lit cStack + .bin .and (at_ cSp) 31 * lit cLevel
def lv (i : Nat) : E := w8 level (8 * i)
def setLv (i : Nat) (v : E) : Stm := .st .b8 level (8 * i) v
/-- A level more: it is one of those that there may be. -/
def deeper : Stm := put cSp (at_ cSp + 1) ++ must 750 (le (at_ cSp) (lit nest))
def back_ : Stm := put cSp (at_ cSp - 1)
def byte_ : Stm := .all [must 751 (lt (at_ cAt) (at_ cEnd)), put cOp (w1 (at_ cAt)), put cAt (at_ cAt + 1)]

/-- `out := x * y` where that is less than 2^64: one of the upper halves is zero then, and the sum fits. `t` and the word after it are its own. -/
def mulTo (r : Nat) (x y : E) (out t : Nat) : Stm :=
  let hi (e : E) : E := .bin .rsh e 32
  let lo (e : E) : E := .bin .and e (.lit 0xffffffff)
  .all [
    need r [eq (hi x) 0, eq (hi y) 0],
    put t (hi x * lo y + lo x * hi y), must r (le (at_ t) (.lit 0xffffffff)), put (t + 8) (lo x * lo y), must r (le (.bin .lsh (at_ t) 32) (.lit 0xffffffffffffffff - at_ (t + 8))),
    put out (.bin .lsh (at_ t) 32 + at_ (t + 8))]

/-- The value of the expression at `cAt`, at `cOut`; or with `cOn` zero, that is passed over. -/
def expF : Stm := .all [
  deeper, byte_, setLv 0 (at_ cOp), must 752 (le (lv 0) 4),
  .unless (ne (lv 0) 0) <| .all [byte_, must 753 (le (.bin .and (.bin .sub 0 (at_ cOn)) (at_ cOp)) 2), .unless (eq (at_ cOn) 0) <| put cOut (w8 (lit cRegs + .bin .lsh (at_ cOp) 3))],
  .unless (ne (lv 0) 1) <| .all [must 751 (le (at_ cAt + 8) (at_ cEnd)), put cOut (w8 (at_ cAt)), put cAt (at_ cAt + 8)],
  .unless (le (lv 0) 1) <| .all [
    .call fExp, setLv 1 (at_ cOut), .call fExp,
    .unless (eq (at_ cOn) 0) <| .all [
      put cX (lv 1),
      .unless (ne (lv 0) 2) <| must 754 (le (at_ cX) (.lit 0xffffffffffffffff - at_ cOut)) ++ put cOut (at_ cX + at_ cOut),
      -- A product of 64 bits: by halves.
      .unless (ne (lv 0) 3) <| mulTo 754 (at_ cX) (at_ cOut) cOut cT,
      .unless (ne (lv 0) 4) <| .all [.unless (lt (at_ cX) (at_ cOut)) <| put cX (at_ cX - at_ cOut), .unless (.mk .ge (lv 1) (at_ cOut)) <| put cX 0, put cOut (at_ cX)]]],
  back_]

/-- The command at `cAt`, on the registers; or with `cOn` zero, that is passed over. The words of a level: which, whether it is done, a number, rounds, where a body begins and ends. -/
def cmdF : Stm :=
  let value : Stm := put cOut 0 ++ .call fExp ++ when (eq (at_ cOn) 0) (put cOut 0)
  let both (t : Test) : Stm := .all [put cOn 0, when (eq (lv 1) 1) <| when t <| put cOn 1, .call fCmd]
  .all [
    deeper, byte_, setLv 0 (at_ cOp), setLv 1 (at_ cOn), must 752 (le (lv 0) 5),
    when (eq (lv 0) 1) <| .all [
      byte_, setLv 2 (at_ cOp), value, must 753 (le (lv 2) 2), when (eq (at_ cOn) 1) <| .st .b8 (lit cRegs + .bin .lsh (.bin .and (lv 2) 3) 3) 0 (at_ cOut)],
    when (eq (lv 0) 2) <| .call fCmd ++ .call fCmd,
    when (eq (lv 0) 3) <| .all [
      value, setLv 2 (at_ cOut), value, setLv 3 (at_ cOut), both (le (lv 2) (lv 3)), both (lt (lv 3) (lv 2)), put cOn (lv 1)],
    when (eq (lv 0) 4) <| .all [value, setLv 2 (at_ cOut), value, when (eq (at_ cOn) 1) <| must 755 (le (lv 2) (at_ cOut))],
    when (eq (lv 0) 5) <| .all [
      value, setLv 3 (at_ cOut), setLv 4 (at_ cAt), put cOn 0, .call fCmd, setLv 5 (at_ cAt), put cOn 1,
      .unless (eq (lv 3) 0) <| .loop (.all [put cAt (lv 4), .call fCmd, setLv 3 (lv 3 - 1)]) (ne (lv 3) 0),
      put cAt (lv 5), put cOn (lv 1)],
    back_]

/-- The program of the `n` bytes at `a` takes the state at `cRegs` to `cOut`. -/
def canon (a n : E) : Stm := .all [
  put cAt a, put cEnd (a + n), put (cRegs + 8) 0, put (cRegs + 16) 0, put cSp 0, put cOn 1, .call fCmd, .call fExp, must 756 (eq (at_ cAt) (at_ cEnd))]

/-! ### A treasury's circuit

Its code: the rows, then each gate, a product or a sum of two wires that is the third. A wire is its kind and eight bytes. -/

def qCode := g + 816
def qEnd := g + 824
def qG := g + 832
def qBefore := g + 840
def qAfter := g + 848
def qRows := g + 856
def qWits := g + 864
def qM := g + 872
def qOut := g + 880
def qV := g + 888
def qZ := g + 912
def qT := g + 920
def gateLen := 28

/-- Every byte of the code is one of a form. -/
def isCircuit : Stm := .all [
  must 760 (le (at_ qCode + 8) (at_ qEnd)), put qG (at_ qCode + 8),
  .unless (eq (at_ qG) (at_ qEnd)) <| .loop (.all [
    must 761 (le (at_ qG + lit gateLen) (at_ qEnd)), must 762 (le (w1 (at_ qG)) 1),
    .all ((List.range 3).map fun i => .all [
      must 763 (le (w1 (at_ qG) (1 + 9 * i)) 3), when (le (w1 (at_ qG) (1 + 9 * i)) 1) <| must 764 (eq (w8 (at_ qG) (2 + 9 * i)) 0)]),
    put qG (at_ qG + lit gateLen)]) (ne (at_ qG) (at_ qEnd))]

/-- The gates hold from `qBefore` to `qAfter`, by the wires that the data has next: how many a row has of its own, then row by row those and what the row gives. -/
def satisfiedF : Stm :=
  let kind (i : Nat) : E := w1 (at_ qG) (1 + 9 * i)
  let val (i : Nat) : E := w8 (at_ qG) (2 + 9 * i)
  let v (i : Nat) : Nat := qV + 8 * i
  .all [
    has 765 1, put qM (w1 (at_ gFrom)), pass 1, put qRows (w8 (at_ qCode)),
    .unless (eq (at_ qRows) 0) <| .loop (.all [
      has 765 (.bin .lsh (at_ qM) 3 + 8), put qWits (at_ gFrom), pass (.bin .lsh (at_ qM) 3), put qOut (w8 (at_ gFrom)), pass 8,
      put qG (at_ qCode + 8),
      .unless (eq (at_ qG) (at_ qEnd)) <| .loop (.all [
        .all ((List.range 3).map fun i => .all [
          when (eq (kind i) 0) <| put (v i) (at_ qBefore), when (eq (kind i) 1) <| put (v i) (at_ qOut),
          when (eq (kind i) 2) <| must 766 (lt (val i) (at_ qM)) ++ put (v i) (w8 (at_ qWits + .bin .lsh (val i) 3)), when (eq (kind i) 3) <| put (v i) (val i)]),
        when (eq (w1 (at_ qG)) 1) <| mulTo 767 (at_ (v 0)) (at_ (v 1)) qZ qT,
        when (eq (w1 (at_ qG)) 0) <| must 767 (le (at_ (v 0)) (.lit 0xffffffffffffffff - at_ (v 1))) ++ put qZ (at_ (v 0) + at_ (v 1)),
        must 768 (eq (at_ qZ) (at_ (v 2))), put qG (at_ qG + lit gateLen)]) (ne (at_ qG) (at_ qEnd)),
      put qBefore (at_ qOut), put qRows (at_ qRows - 1)]) (ne (at_ qRows) 0),
    must 769 (eq (at_ qBefore) (at_ qAfter))]

/-! ## Legs and changes of key -/

/-- The bytes that a statement is signed as: its digest and 18 zeros. And a word of the statement's own. -/
def lMsg := g + 936
def lVk := g + 992
def lBefore := g + 2240
def lCom := g + 2272
def lFrom := g + 2304
def lTo := g + 2312
def lDig := g + 2320
def lDig2 := g + 2376

/-- The blocks of a leg (Lean `legOf`): the transaction, the account, its commitment after and what it moves are at `a`; the commitment after may be another's word. -/
def legBlocks (a com before vk nonce slot : E) : Stm := .all [
  chain0, link_ a 0, link_ a 32, link_ com, linkW (w8 a 96) (w8 a 104) (w8 a 112) 0, link_ before, link_ vk, link_ (hp hInst), linkW 1 nonce slot 0]

def signedChain (owner : E) : Stm := .all [copy 32 (lit lMsg) (lit gChain), zero 18 (lit lMsg) 32, signedBy owner (lit lMsg) 50]

/-- A leg, by its holder's signature and, under a key with a program, what the program does with the state before. Accounts: payer (signer), claims, instructions sysvar. -/
def leg : Stm :=
  let a := dat 35
  .all [
    opened, must 770 (eq (at_ countAt) 3), must 771 (le 171 ixl), idle, from_ 171, must 772 (le (w1 ixd 2) 2),
    when (eq (w1 ixd 2) 0) <| .all [must 773 (eq left_ 32), copy 32 (lit lBefore) (at_ gFrom), copy 32 (lit lCom) a 0 64, signerVk (dat 3)],
    .unless (eq (w1 ixd 2) 0) <| .all [
      has 773 66, put lFrom (w8 (at_ gFrom) 50), put lTo (w8 (at_ gFrom) 58), pass 66, cell (lit lBefore) (lit lFrom), cell (lit lCom) (lit lTo), same 774 32 (lit lCom) a 0 64,
      when (eq (w1 ixd 2) 1) <| .all [
        put cRegs (at_ lFrom), canon (at_ gFrom) left_, must 775 (eq (at_ cOut) (at_ lTo)),
        framedTo (lit lDig) "panzk.vk-refine.program" [(at_ gFrom, left_)] 50, programVk (lit lDig) (dat 171) (dat 3)],
      when (eq (w1 ixd 2) 2) <| .all [
        has 773 2, put lDig (w2 (at_ gFrom)), pass 2, has 773 (at_ lDig), put qCode (at_ gFrom), put qEnd (at_ gFrom + at_ lDig), pass (at_ lDig), isCircuit,
        put qBefore (at_ lFrom), put qAfter (at_ lTo), .call fSatisfied, must 773 (eq left_ 0),
        -- Lamports alone, and as many out as the count gained.
        must 776 (eq (w8 a 104) 0), must 776 (eq (w8 a 112) 0), must 777 (eq (w8 a 96) (at_ lFrom - at_ lTo)),
        need 777 [le (at_ lFrom) (at_ lTo), le (at_ lFrom - at_ lTo) (.lit 0x7fffffffffffffff)], need 777 [lt (at_ lTo) (at_ lFrom), le (at_ lTo - at_ lFrom) (.lit 0x8000000000000000)],
        framedTo (lit lDig2) "panzk.vk-refine.circuit" [(at_ qCode, at_ qEnd - at_ qCode)] 50, vaultVk (dat 171) (lit lDig2) (dat 3)]],
    legBlocks a (lit lCom) (lit lBefore) (lit gVk) (w8 a 120) (w8 a 128), signedChain (dat 3), foreign, holds]

/-! ### A finished check beside a claim

The words of a check (`Settle`): its tag, the key, the phase, the statement. -/

def check : E := acct 2
def ck (i : Nat) : E := w8 check (Settle.cw i)
def ckLen := 8 * (Settle.headWords + Settle.statementLen)

/-- The account is a check that came to its end. -/
def finished : Stm := .all [
  owned 780 check, must 781 (.mk .ge (w8 check aLen) (lit ckLen)), must 782 (eq (ck 0) (.lit Settle.checkTag)), must 783 (eq (ck Settle.kPhase) (lit Settle.kDone))]

/-- A leg by a proof of it. Accounts: payer (signer), claims, the check. -/
def proved : Stm :=
  let a := dat 1
  .all [
    opened, must 784 (eq (at_ countAt) 3), must 785 (eq ixl 201), idle, finished,
    legBlocks a (a + 64) (a + 120) (a + 152) (w8 a 184) (w8 a 192),
    same 786 32 check (lit gChain) (Settle.bw Settle.bPre),
    framedTo (lit gVk) "solana-squared.vk.book/v1" [(check + lit (Settle.cw Settle.kKey), 32)], same 787 32 (lit gVk) a 0 152, foreign, holds]

/-- Accounts: payer (signer), claims, instructions sysvar. Data: the signatures' instruction, the kind of the present key and who signs for it, the account, the next key, the nonce, and what the
key is of besides. -/
def consent : Stm :=
  let a := dat 35
  .all [
    opened, must 770 (eq (at_ countAt) 3), must 771 (le 107 ixl), idle, from_ 107, must 772 (le (w1 ixd 2) 2),
    when (eq (w1 ixd 2) 0) <| must 773 (eq left_ 0) ++ signerVk (dat 3),
    .unless (eq (w1 ixd 2) 0) <| must 773 (eq left_ 100),
    when (eq (w1 ixd 2) 1) <| programVk (dat 107) (dat 157) (dat 3),
    when (eq (w1 ixd 2) 2) <| vaultVk (dat 107) (dat 157) (dat 3),
    chain0, link_ a 0, link_ a 32, linkW 3 (w8 a 64) 0 0, copy 32 (lit lVk) (lit gChain),
    copy 32 (lit lDig) (hp hInst), zero 18 (lit lDig) 32, copy 32 (lit lDig2) (lit lVk), zero 18 (lit lDig2) 32,
    framedTo (lit lMsg) "solana-squared.step-consent/v1" [(lit lDig, 50), (lit lDig2, 50)] 50, signedBy (dat 3) (lit lMsg) 50,
    foreign, chain0, link_ (lit gVk), link_ (lit lVk), linkW 4 0 0 0, holds]

/-- Data: the digests of the program and the circuit, the owner. -/
def floor : Stm := .all [
  opened, must 790 (eq (at_ countAt) 2), must 791 (eq ixl 133), idle, programVk (dat 1) (dat 51) (dat 101), foreign, chain0, link_ (dat 1), link_ (lit gVk), linkW 5 0 0 0, holds]

/-! ### A treasury's floor

The claim about a floor and a circuit as the kernel's term, by its digests (`dsig_solana_wire::vault_floor`). -/

def aF := g + 2432
def aA := g + 2440
/-- What an application comes to. -/
def aOut := g + 3064
def aP := g + 2456
def aQ := g + 2488

/-- `aOut` is the application of the term at `aF` to that at `aA`. -/
def appF : Stm := .all [
  comp (lit aP) (at_ aF) (at_ aA), words4 (.lit exprTag) 4 (at_ aP) (at_ (aP + 8)), put aQ (at_ (aP + 16)), put (aQ + 8) (at_ (aP + 24)), put (aQ + 16) 0, put (aQ + 24) 0,
  comp (lit aOut) (lit gBlock) (lit aQ)]
def app (out f a : E) : Stm := .all [put aF f, put aA a, .call fApp, copy 32 out (lit aOut)]
def constAt (i : Nat) : E := hp (hConsts + 4 * i)

def cHead := 0
def cClaim := 1
def cFloor := 2
def cSucc := 4
def cInp := 5
def cOutW := 6
def cWit := 7
def cLit := 8
def cMul := 9
def cAdd := 10
def cNil := 11
def cCons := 12
def cCircuit := 13
def cNum := 14
def cBits := 15
def cB0 := 16

/-- A number, by its bits from the highest: `nN` is it, and its digest comes to `nOut`. -/
def nN := g + 2520
def nI := g + 2528
def nK := g + 2536
def nIs := g + 2544
def nOut := g + 2552
/-- The numbers one statement wrote last, and how many it wrote. -/
def nSeen := g + 2584
def nSeenN := g + 2744

def bitsF : Stm := .all [
  copy 32 (lit nOut) (constAt cBits), put nI 0,
  .unless (eq (at_ nN) 0) <| .all [
    put nI 64, .loop (put nI (at_ nI - 1)) (eq (.bin .rsh (at_ nN) (at_ nI)) 0), put nI (at_ nI + 1),
    .loop (put nI (at_ nI - 1) ++ app (lit nOut) (constAt cB0 + .bin .lsh (.bin .and (.bin .rsh (at_ nN) (at_ nI)) 1) 5) (lit nOut)) (ne (at_ nI) 0)],
  app (lit nOut) (constAt cNum) (lit nOut)]

/-- Find `nN` among the first of four entries of five words at `a`, as many as `n` says: `nIs` tells whether it is there. -/
def among (a n : E) : Stm := .all [
  put nK 0, .loop (.all [
    let e : E := a + at_ nK * 40
    .unless (le n (at_ nK)) <| .unless (ne (w8 e) (at_ nN)) <| put nIs 1 ++ copy 32 (lit nOut) e 0 8,
    put nK (at_ nK + 1)]) (lt (at_ nK) 4)]

/-- The digest of the number `n`, at `nOut`. -/
def numberF : Stm := .all [
  put nIs 0, among (hp hKept) (hd hKeptN), .unless (eq (at_ nIs) 1) <| among (lit nSeen) (at_ nSeenN),
  .unless (eq (at_ nIs) 1) <|
    let e : E := lit nSeen + .bin .and (at_ nSeenN) 3 * 40
    .all [.call fBits, .st .b8 e 0 (at_ nN), copy 32 e (lit nOut) 8, put nSeenN (at_ nSeenN + 1)]]
def number_ (n : E) : Stm := put nN n ++ .call fNumber

/-- Keep the digest of a number. -/
def number : Stm := .all [
  opened, must 792 (eq (at_ countAt) 2), must 793 (eq ixl 9), idle, must 794 (eq (hd hFloors) 1), put nN (w8 ixd 1), put nIs 0, among (hp hKept) (hd hKeptN),
  .unless (eq (at_ nIs) 1) <|
    let e : E := hp hKept + .bin .and (hd hKeptN) 3 * 40
    .all [.call fBits, .st .b8 e 0 (at_ nN), copy 32 e (lit nOut) 8, setHd hKeptN (hd hKeptN + 1)]]

def tX := g + 2752
def tGates := g + 2784
def tIs := g + 2816
def tFloor := g + 2848
def tPre := g + 2912
def tMore := g + 2944
def tUnit := g + 2976
def tCount := g + 2984
def tI := g + 2992
def tFace := g + 3000
def tKept := g + 3056

/-- The digest of the index `n` of a wire, made with all before it if it was not yet: at `tIs`. -/
def index (n : E) : Stm := .all [
  must 795 (le n (lit maxIndex)),
  .unless (lt n (hd hIndices)) <| .loop (
    let at__ (i : E) : E := hp hIndex + .bin .lsh (.bin .and i 127) 5
    .all [app (at__ (hd hIndices)) (constAt cSucc) (at__ (hd hIndices - 1)), setHd hIndices (hd hIndices + 1)]) (le (hd hIndices) n),
  copy 32 (lit tIs) (hp hIndex + .bin .lsh n 5)]

/-- The digest of the claim about the floor of `tUnit` and `tCount` and the circuit at `qCode`: at `tX`. -/
def goalF : Stm :=
  let kind (i : Nat) : E := w1 (at_ qG) (1 + 9 * i)
  let val (i : Nat) : E := w8 (at_ qG) (2 + 9 * i)
  .all [
    put nSeenN 0, copy 32 (lit tGates) (constAt cNil), put qG (at_ qEnd),
    .unless (eq (at_ qG) (at_ qCode + 8)) <| .loop (.all [
      put qG (at_ qG - lit gateLen),
      copy 32 (lit tX) (constAt cAdd), when (eq (w1 (at_ qG)) 1) <| copy 32 (lit tX) (constAt cMul),
      .all ((List.range 3).map fun i => .all [
        when (eq (kind i) 0) <| copy 32 (lit tIs) (constAt cInp), when (eq (kind i) 1) <| copy 32 (lit tIs) (constAt cOutW),
        when (eq (kind i) 2) <| index (val i) ++ app (lit tIs) (constAt cWit) (lit tIs),
        when (eq (kind i) 3) <| number_ (val i) ++ app (lit tIs) (constAt cLit) (lit nOut),
        app (lit tX) (lit tX) (lit tIs)]),
      app (lit tX) (constAt cCons) (lit tX), app (lit tGates) (lit tX) (lit tGates)]) (ne (at_ qG) (at_ qCode + 8)),
    number_ (at_ tUnit), app (lit tFloor) (constAt cFloor) (lit nOut), number_ (at_ tCount), app (lit tFloor) (lit tFloor) (lit nOut),
    number_ (w8 (at_ qCode)), app (lit tX) (constAt cCircuit) (lit nOut), app (lit tX) (lit tX) (lit tGates),
    app (lit tFloor) (constAt cClaim) (lit tFloor), app (lit tX) (lit tFloor) (lit tX), app (lit tX) (constAt cHead) (lit tX)]

/-- That a treasury's key refines its floor, by a finished check of a certificate under the key that the ledger names, of the statement about this floor and this circuit. Accounts: payer
(signer), claims, the check. Data: the owner, the floor's unit and count, the circuit. -/
def admitted : Stm :=
  let q (i : Nat) : E := at_ (tX + 8 * i)
  let b2 (a b c d : E) : Stm := .all [put aQ a, put (aQ + 8) b, put (aQ + 16) c, put (aQ + 24) d]
  let e (i : Nat) : E := hd (hEnv + i)
  let depth : E := .bin .and (e 5) 0xff
  .all [
    opened, must 784 (eq (at_ countAt) 3), must 796 (le 57 ixl), idle, finished, must 794 (eq (hd hFloors) 1), same 797 32 check claims (Settle.cw Settle.kKey) (hw hChecker),
    put tUnit (w8 ixd 33), put tCount (w8 ixd 41), put qCode (dat 49), put qEnd (ixd + ixl), isCircuit, .call fGoal,
    words4 (.lit (goalTag ^^^ 1)) (q 0) (q 1) (q 2), b2 (q 3) 0 0 0, comp (lit tMore) (lit gBlock) (lit aQ),
    words4 (.lit preTag) (e 0) (e 1) (e 2), b2 (e 3) (e 4) (e 5) depth, comp (lit tPre) (lit gBlock) (lit aQ), comp (lit tPre) (lit tPre) (lit gZero),
    b2 0 0 depth 0, comp (lit tPre) (lit tPre) (lit aQ), same 798 32 check (lit tPre) (Settle.bw Settle.bPre),
    words4 (.lit goalTag) (q 0) (q 1) (q 2), b2 (q 3) (at_ tMore) (at_ (tMore + 8)) 0, comp (lit tMore) (lit gBlock) (lit aQ), comp (lit tPre) (lit tPre) (lit tMore),
    same 799 32 check (lit tPre) (Settle.bw Settle.bPost),
    framedTo (lit tFace) "solana-squared.vault-floor.interface/v3" [(hp hEnv, lit (checkerLen - 32))] 50,
    framedTo (lit tFloor) "solana-squared.vault-floor/v1" [(lit tFace, 50), (lit tUnit, 8), (lit tCount, 8)] 50,
    framedTo (lit lDig2) "panzk.vk-refine.circuit" [(at_ qCode, at_ qEnd - at_ qCode)] 50, vaultVk (lit tFloor) (lit lDig2) (dat 1),
    foreign, chain0, link_ (lit tFloor), link_ (lit gVk), linkW 5 0 0 0, holds]

end SolanaLift.Shown
