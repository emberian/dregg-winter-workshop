-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.OpenAccepted
import SolanaLift.Vault.SettledKept
import Dsig.Tooth

/-!
# A batch settles for whoever holds a finished check

`settle_accepted`: in a vault that takes batches of entries alone nobody's word is asked, so whoever has a finished check of the vault's next batch settles it (`Settle.settle`). The premises are of the chain as it
is when the instruction runs, and of the transaction that carries it. It is said of a batch that comes alone, which is enough: nobody has to wait for another batch, or to have the check of more than one, to settle what is
due. `settle_run` supplies the exact step and the resulting records. `settle_kept` projects the common handler invariant.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

namespace Settle
/-! ## The way -/

/-- The accounts that the settlement of a proof reads or writes: all but the instructions sysvar. -/
def KA : List Nat := [0, 1, 2, 3, 4, 6, 7]
/-- The last entry taken and the first left behind are one. -/
def lastToo (i : Nat) : Nat := if i = 4 then 3 else i
def setU (who : Nat → Nat) : List Nat := regionsOf KA who
def setCap : Nat → Nat := capOf 443

/-- What a statement does where its test fails. -/
def innerOf : Stm → Stm
  | .unless _ s => s
  | _ => .skip
/-- With a proof and nobody's word. -/
def aloneT : List Stm := (innerOf (text.getD 15 .skip)).list
/-- What a batch with exits leaves. -/
def leavesT : List Stm := (innerOf (text.getD 26 .skip)).list
def madeS : Stm := leavesT.getD 1 .skip

/-- What the sums of slots and of lamports write. -/
def sumO : List Span := [heapAt xRecord 8, heapAt (nameAt 0) 8, heapAt slices 192, heapAt pdaAt 32, heapAt bumpAt 8, heapAt zUntil 8, heapAt zSum 8, heapAt zSum2 8]
/-- Where the vault has the digests of its last batches. -/
def ringO : List Span := [⟨2, ringAt, some 8192⟩]
/-- How many exits are left after `i` levels, and what is known then. -/
def leftV : Nat → V
  | 0 => ck (bw bCount)
  | i + 1 => .bin .rsh (leftV i) (.lit 1)
def riseWs (i : Nat) : List (Nat × V) := [(yI - heap, .lit (.ofNat i)), (yLeft - heap, leftV i), (nameAt 1 - heap, .lit (word "SSQENOD1"))]

def setWalk (who : Nat → Nat) (d : Nat) (ss : List Stm) (a : Way) : Way × List Need := (walks (setU who) setCap 400 d ss a).getD default
def setA (who : Nat → Nat) : Way × List Need := setWalk who 1 (text.take 15) ⟨begins KA who, [], [], [false, false, true]⟩
def setB (who : Nat → Nat) : Way × List Need := setWalk who 1 (aloneT.take 4 ++ proved.list.take 13) ((setA who).1.bare [])
def setC (who : Nat → Nat) : Way × List Need := setWalk who 1 (proved.list.drop 15 ++ aloneT.drop 5) (((setB who).1.bare []).loose rootO [])
def setD (who : Nat → Nat) : Way × List Need := setWalk who 1 ((text.drop 16).take 4) ((setC who).1.bare [true, false, true])
def setE (who : Nat → Nat) : Way := (setD who).1.bare []
def setF (who : Nat → Nat) : Way × List Need := setWalk who 1 (leavesT.take 1 ++ madeS.list.take 5) ((setE who).loose sumO [])
def setG (who : Nat → Nat) (c3 c4 : Bool) : Way × List Need := setWalk who 1 [.call 4] ((setF who).1.bare [c3, c4, c4])
def setH (who : Nat → Nat) (c3 c4 : Bool) : Way × List Need := setWalk who 1 (leavesT.drop 2) ((setG who c3 c4).1.bare [])
/-- What the history begins with, for a batch that comes alone. -/
def startT : List Stm := (history.heads 2).take 2
/-- To the digest's place, and after it is written, from the state `a`. -/
def setI (who : Nat → Nat) (a : Way) : Way × List Need := setWalk who 1 ((text.drop 27).take 10 ++ startT) { a with picks := [true] }
def setJ (who : Nat → Nat) (a : Way) : Way := (setI who a).1.loose ringO []

/-! ### What it needs -/

/-- `n` bytes at `o` of region `r` are those at `p` of region `q`; or zero. -/
def eqsN (n r o q p : Nat) : List (List Fact) := (pieces n).map fun x => [⟨.eq, .old x.1 r (o + x.2), .old x.1 q (p + x.2), true⟩]
def zerosN (n r o : Nat) : List (List Fact) := (pieces n).map fun x => [⟨.eq, .old x.1 r (o + x.2), .lit 0, true⟩]
def lenV : V := .old .b8 0 (lenAt - heap)
def countV : V := .old .b8 0 (countAt - heap)

/-- Of the vault and the header; the first entry left behind is account `f`. -/
def headAsks (f : Nat) : List (List Fact) :=
  [[⟨.le, .lit 7, countV, true⟩]] ++ [[⟨.lt, .lit 442, lenV, true⟩]] ++ [[⟨.ne, .old .b1 1 aSigner, .lit 0, true⟩]] ++ zeros 7 aKey ++ vaultAsks 2 0 ++
  eqsN 32 rData hInstance 2 aKey ++ eqsN 8 rData hEpoch 2 (aData + vCommittee) ++ eqsN 50 rData hPre 2 (aData + vState) ++
  [[⟨.le, was 2 vInbox, hd hInbox, true⟩]] ++ [[⟨.le, hd hInbox, was 2 vResolved, true⟩]] ++
  ptrsDiffer [(1, 2), (1, 3), (1, 4), (1, f + 1), (2, 3), (2, 4), (2, f + 1), (3, 4), (3, f + 1), (1, 8), (2, 8), (3, 8), (4, 8), (f + 1, 8)] ++ [[⟨.lt, countV, .lit 8, false⟩]]
/-- That the batch comes alone: it is the vault's next, no digest is brought, and the header names all that settled. -/
def oneAsks : List (List Fact) := [[⟨.eq, manyV, .lit 0, true⟩]]
def aloneAsks : List (List Fact) :=
  [[⟨.le, was 2 vSeq, hd hSeq, true⟩]] ++ [[⟨.lt, manyV, .lit (.ofNat mostAtOnce), true⟩]] ++ [[⟨.lt, .bin .add (.lit (.ofNat headerLen)) (.bin .lsh manyV (.lit 5)), lenV, true⟩]] ++ [[⟨.ne, manyV, .lit 0, false⟩]] ++ oneAsks ++
    eqsN 32 2 (aData + vLastBatch) rData hTrail
/-- Of the check. -/
def checkAsks : List (List Fact) :=
  shapeAsks 8 443 ++ zerosN 144 rData hZoda ++ eqs 8 aOwner rProg 0 ++ [[⟨.ge, .old .b8 8 aLen, .lit (.ofNat (8 * checkWords)), true⟩]] ++ [[⟨.eq, ck (cw 0), .lit checkTag, true⟩]] ++ [[⟨.eq, ck (cw kPhase), .lit (.ofNat kSettled), true⟩]] ++
  eqsN 32 8 (bw bVault) rData hInstance ++ eqsN 8 8 (bw bSeq) 2 (aData + vSeq) ++ eqsN 32 8 (bw bPre) 2 (aData + vState) ++ zerosN 18 2 (aData + (vState + 32)) ++ eqsN 32 8 (bw bPost) rData hPost ++ zerosN 18 rData (hPost + 32) ++
  eqsN 8 8 (bw bInbox) rData hInbox ++ eqsN 32 8 (bw bChain) rData hChain ++ [[⟨.eq, ck (bw bEntries), .lit 1, true⟩]]
/-- Of the tip, which is the vault's own. -/
def tipAsks : List (List Fact) :=
  [[⟨.eq, .old .b1 2 (aData + vEntries), .lit 1, true⟩]] ++ [[⟨.ne, .old .b1 2 (aData + vEntries), .lit 1, false⟩]] ++ eqsN 38 rData hTip 2 (aData + vTip)
/-- The sides of a level; and whether the check has as many exits as there can be. -/
def riseAsks (i : Nat) (c : Bool) : List (List Fact) := [[⟨.ne, .bin .and (leftV i) (.lit 1), .lit 1, c⟩]] ++ [[⟨.ne, .bin .and (leftV i) (.lit 1), .lit 0, !c⟩]]
def fullAsks (c : Bool) : List (List Fact) := [[⟨.ne, ck (bw bCount), .lit 256, c⟩]] ++ [[⟨.eq, ck (bw bCount), .lit 256, !c⟩]]
/-- The last slot that the entry of account `f` may wait to; `c5`, `c6`: whether the sums are words. -/
def firstV (f : Nat) (c5 : Bool) : V := .bin .add (if c5 then was (f + 1) dSlot else .bin .sub Life.most (was 2 vWindow)) (was 2 vWindow)
def untilV (f : Nat) (c5 c6 : Bool) : V := .bin .add (if c6 then firstV f c5 else .bin .sub Life.most (was 2 vKeys)) (was 2 vKeys)
def noneLeft (c : Bool) : List (List Fact) := [[⟨.ge, hd hInbox, was 2 vDeposits, c⟩]]
def waitAsks (f : Nat) (c5 c6 : Bool) : List (List Fact) :=
  noneLeft false ++ eqs (f + 1) aOwner rProg 0 ++ [[⟨.ge, .old .b8 (f + 1) aLen, .lit (.ofNat depositLen), true⟩]] ++ [[⟨.eq, .old .b8 (f + 1) aData, .lit (word "SSQDEPST"), true⟩]] ++ [[⟨.eq, was (f + 1) dIndex, hd hInbox, true⟩]] ++
  [[⟨.le, was 2 vWindow, .bin .sub Life.most (was (f + 1) dSlot), c5⟩]] ++ [[⟨.le, was 2 vKeys, .bin .sub Life.most (firstV f c5), c6⟩]]
/-- What was taken in, in all: by the vault's own word where the batch takes nothing in (`c`), else by the last entry's record. -/
def takenV (c : Bool) : V := if c then was 2 vTaken else was 4 dSum
def coverAsks (c : Bool) : List (List Fact) :=
  [[⟨.ne, hd hInbox, was 2 vInbox, !c⟩]] ++ [[⟨.eq, hd hInbox, was 2 vInbox, c⟩]] ++ [[⟨.le, ck (bw bTotal), .bin .sub Life.most (was 2 vExited), true⟩]] ++ [[⟨.le, .bin .add (was 2 vExited) (ck (bw bTotal)), takenV c, true⟩]] ++ [[⟨.ne, hd hSeq, Life.most, true⟩]]
def sameAsks : List (List Fact) := eqsN 32 rData hChain 2 (aData + vInboxChain)
def lastAsks : List (List Fact) := [[⟨.ge, .old .b8 4 aLen, .lit (.ofNat depositLen), true⟩]] ++ eqs 4 aOwner rProg 0 ++ eqsN 32 4 (aData + dChain) rData hChain

def isHash_ (who : Nat → Nat) (x : Need) : Bool := x.isHash (setU who) setCap
def isWait (who : Nat → Nat) (c5 c6 : Bool) (x : Need) : Bool :=
  x.plain (waitAsks (who 4) c5 c6) || (x.isFind "SSQDEPST" 2 (who 4 + 1) (aData + dIndex) 8 || x.isKey (who 4 + 1) "SSQDEPST" 2 (who 4 + 1) (aData + dIndex) 8) ||
    x.toldBy sysClock [.lit (.ofNat clockAt)] 8 [(0, clockAt - heap), (0, clockAt + 32 - heap)] [[⟨.le, .new 8, untilV (who 4) c5 c6, true⟩]]
def isLast (x : Need) : Bool := x.plain (coverAsks false ++ lastAsks) || x.isWordFind 4 "SSQDEPST" 2 (.word zUntil 8 lastV)
def isMade (who : Nat → Nat) (c3 c4 : Bool) (x : Need) : Bool :=
  x.plain makeAsks || (x.isFind "SSQBATCH" 2 2 (aData + vSeq) 8 || x.isKey 3 "SSQBATCH" 2 2 (aData + vSeq) 8) || x.isRent || x.toldBy sysRent [.lit (.ofNat rentAt)] 15 rentNotes (rentAsks 304 15 c3 c4) ||
    x.isMakeFor (setU who) 1 3 "SSQBATCH" 2 2 (aData + vSeq) 8 (fun log pay two => rentIn 15 log && pay = payV 304 15 c3 c4 && two = c4)

/-! ### Each piece is gone through, and needs no more -/

def setIs (who : Nat → Nat) (d : Nat) (ss : List Stm) (a : Way) (r : Way × List Need) (ok : Need → Bool) : Bool := decide (walks (setU who) setCap 400 d ss a = some r) && r.2.all ok
/-- A piece that writes no more than `outs`, from what `a` has beside them. -/
def setOver (who : Nat → Nat) (ss : List Stm) (a s0 : Way) (outs : List Span) (ws : List (Nat × V)) (ok : Need → Bool) : Bool := match walks (setU who) setCap 400 1 ss s0 with
  | some x => within outs a.sym.cells x.1.sym.cells && x.2.all ok && ws.all fun y => decide (y.1 + 8 ≤ 32768) && y.2.before a.sym.given && decide (Sym.look .b8 0 y.1 x.1.sym.cells = some y.2)
  | none => false
def picked (who : Nat → Nat) (a : Way) (t : Test) (x y : V) : Bool := decide (t.a.can (setU who) setCap a.sym.cells = some x) && decide (t.b.can (setU who) setCap a.sym.cells = some y)

def entriesT : Test := Kit.ne (w1 vault (aData + vEntries)) 1
def totalT : Test := Kit.eq (at_ zTotal) 0
def fullT : Test := Kit.eq (at_ yLeft) 256

def headFits (who : Nat → Nat) : Bool :=
  setIs who 1 (text.take 15) ⟨begins KA who, [], [], [false, false, true]⟩ (setA who) (fun x => x.plain (headAsks (who 4) ++ aloneAsks) || isHash_ who x) && picked who ((setA who).1.bare []) entriesT (.old .b1 2 (aData + vEntries)) (.lit 1) &&
  setIs who 1 (aloneT.take 4 ++ proved.list.take 13) ((setA who).1.bare []) (setB who) (·.plain checkAsks) &&
  points (((setB who).1.bare []).loose rootO []).sym [(dataAt, rData, 0)] && (((setB who).1.bare []).loose rootO []).sym.cells.all Cell.inHeap &&
  decide (Sym.look .b8 0 (zMany - heap) (((setB who).1.bare []).loose rootO []).sym.cells = some manyV) && decide (Sym.look .b8 0 (zTotal - heap) (((setB who).1.bare []).loose rootO []).sym.cells = some (ck (bw bTotal))) &&
  setIs who 1 (proved.list.drop 15 ++ aloneT.drop 5) (((setB who).1.bare []).loose rootO []) (setC who) (·.plain checkAsks) &&
  setIs who 1 ((text.drop 16).take 4) ((setC who).1.bare [true, false, true]) (setD who) (fun x => x.plain tipAsks || x.isClock)
/-- Of the root over the exits, from the state `b`. -/
def riseFits (who : Nat → Nat) (b : Way) : Bool :=
  b.sym.cells.all Cell.inHeap && points b.sym [(yCheck, 8, 0)] &&
  setOver who exitsRoot.list b { b with picks := [false, true] } rootO [] (·.plain (fullAsks false)) &&
  setOver who (exitsRoot.list.take 6) b { b with picks := [true] } rootO (riseWs 0) (·.plain (fullAsks true)) && picked who (b.knows rootO (riseWs 0) []) fullT (ck (bw bCount)) (.lit 256) && setOver who [] b (b.knows rootO (riseWs 8) []) rootO [] (fun _ => false) &&
  (List.range 8).all fun i => (decide ((Kit.lt (at_ yI) 8).told (setU who) setCap (b.knows rootO (riseWs (i + 1)) []).sym.cells = some (decide (i + 1 < 8)))) &&
    [true, false].all fun c => setOver who [riseStm] b (b.knows rootO (riseWs i) [c, !c]) rootO (riseWs (i + 1)) (fun x => x.plain (riseAsks i c) || isHash_ who x)
def sumFits (who : Nat → Nat) : Bool :=
  let a := setE who
  let w := [text.getD 20 .skip]
  let s := (text.drop 21).take 5
  setOver who w a (a.loose sumO [true]) sumO [] (·.plain (noneLeft true)) &&
  ([true, false].all fun c5 => [true, false].all fun c6 => setOver who w a (a.loose sumO [false, c5, c6]) sumO [] (isWait who c5 c6)) &&
  setOver who s a (a.loose sumO [false, true]) sumO [] (·.plain (coverAsks true ++ sameAsks)) && setOver who s a (a.loose sumO [true, false]) sumO [] isLast
/-- To the end, from where the batch's record is or is not. -/
def endFits (who : Nat → Nat) (a : Way) : Bool :=
  setIs who 1 ((text.drop 27).take 10 ++ startT) { a with picks := [true] } (setI who a) (·.plain oneAsks) && decide (Sym.look .b8 0 (zBatch - heap) (setI who a).1.sym.cells = some ownPlace) && tagHeld (setJ who a)
def madeFits (who : Nat → Nat) (c3 c4 : Bool) : Bool :=
  setIs who 1 [.call 4] ((setF who).1.bare [c3, c4, c4]) (setG who c3 c4) (isMade who c3 c4) && setIs who 1 (leavesT.drop 2) ((setG who c3 c4).1.bare []) (setH who c3 c4) (fun _ => false) && endFits who ((setH who c3 c4).1.bare []) &&
  decide (Sym.look .b8 3 aData (setJ who ((setH who c3 c4).1.bare [])).sym.cells = some (.lit (word "SSQBATCH"))) && decide (Sym.look .b8 3 aLen (setJ who ((setH who c3 c4).1.bare [])).sym.cells = some (.lit (.ofNat batchLen)))
def lastFits (who : Nat → Nat) : Bool :=
  let a := (setE who).loose sumO []
  picked who a totalT (ck (bw bTotal)) (.lit 0) && endFits who a && setIs who 1 (leavesT.take 1 ++ madeS.list.take 5) a (setF who) (fun _ => false)

theorem head_fits {who : Nat → Nat} (hw : who = id ∨ who = lastToo) : headFits who = true := by rcases hw with rfl | rfl <;> decide +kernel
theorem rise_fits {who : Nat → Nat} (hw : who = id ∨ who = lastToo) : riseFits who ((setB who).1.bare []) = true := by rcases hw with rfl | rfl <;> decide +kernel
theorem sum_fits {who : Nat → Nat} (hw : who = id ∨ who = lastToo) : sumFits who = true := by rcases hw with rfl | rfl <;> decide +kernel
theorem last_fits {who : Nat → Nat} (hw : who = id ∨ who = lastToo) : lastFits who = true := by rcases hw with rfl | rfl <;> decide +kernel
theorem made_fits {who : Nat → Nat} (hw : who = id ∨ who = lastToo) (c3 c4 : Bool) : madeFits who c3 c4 = true := by rcases hw with rfl | rfl <;> cases c3 <;> cases c4 <;> decide +kernel

/-! ## What the settler has -/

/-- The `n` bytes at `a` are those at `b`; or zero. As the program compares them, by words and what is left of one. -/
def SameBytes (g : GuestMem) (n a b : Nat) : Prop := ∀ x ∈ pieces n, g.load x.1 (.ofNat (a + x.2)) = g.load x.1 (.ofNat (b + x.2))
def ZeroBytes (g : GuestMem) (n a : Nat) : Prop := ∀ x ∈ pieces n, g.load x.1 (.ofNat (a + x.2)) = some 0

/-- The header, whose data begin at `D`, goes on from where the vault at `v` is: the vault's own key, epoch, number, state and tip; and it names all the batches that settled. It publishes nothing, and its state is 32 bytes as the vault's is. -/
structure GoesOn (g : GuestMem) (v D : Nat) : Prop where
  ledger : SameBytes g 32 (D + hInstance) (v + aKey)
  epoch : SameBytes g 8 (D + hEpoch) (v + (aData + vCommittee))
  seq : SameBytes g 8 (D + hSeq) (v + (aData + vSeq))
  pre : SameBytes g 50 (D + hPre) (v + (aData + vState))
  tip : SameBytes g 38 (D + hTip) (v + (aData + vTip))
  trail : SameBytes g 32 (v + (aData + vLastBatch)) (D + hTrail)
  zoda : ZeroBytes g 144 (D + hZoda)
  narrow : ZeroBytes g 18 (D + (hPost + 32))
  before : ZeroBytes g 18 (v + (aData + (vState + 32)))

/-- **The account at `a` is a finished check** of the batch of the header at `D`, for the vault at `v`: the program made it, all is told, the vault settles by its key, and it is of entries alone. -/
structure Finished (K : List UInt8 → Nat → UInt64) (I : Dg) (g : GuestMem) (a v D : Nat) (es : List Exit) : Prop where
  own : (Acc.mk g a).own I
  size : 8 * checkWords ≤ (Acc.mk g a).len
  tag : wd g (a + cw 0) = some checkTag
  phase : wd g (a + cw kPhase) = some (.ofNat kSettled)
  ledger : SameBytes g 32 (a + bw bVault) (D + hInstance)
  seq : SameBytes g 8 (a + bw bSeq) (D + hSeq)
  pre : SameBytes g 32 (a + bw bPre) (v + (aData + vState))
  post : SameBytes g 32 (a + bw bPost) (D + hPost)
  inbox : SameBytes g 8 (a + bw bInbox) (D + hInbox)
  chain : SameBytes g 32 (a + bw bChain) (D + hChain)
  alone : wd g (a + bw bEntries) = some 1
  told : Told K g a es

/-- What the record of a batch with exits costs who makes it: 176 bytes and the 128 that each account counts for, `per` a byte. -/
def batchCost (per : UInt64) : UInt64 := 304 * per

/-- Who makes the record of the batch number `s`: the record is at its address, where nobody is, whatever lamports somebody sent there; and the settler is an account without data that has the lamports. -/
structure MakesBatch (S : Runtime) (Q : Asked) (I V : Dg) (s : Nat) (g : GuestMem) (A : Nat → Nat) (per : UInt64) : Prop where
  at_ : At S Q I V .batch s (keyOf_ g A 2)
  free : Plain g (A 2)
  payer : Plain g (A 0)
  has : ∃ x, wd g (A 0 + aLamports) = some x ∧ (batchCost per).toNat ≤ x.toNat

section
variable {ε : Env} {g : GuestMem}

theorem same_facts (e0 : ε.g0 = g) {n r o q p a b : Nat} (h : SameBytes g n a b) (ha : ε.base r + o = a) (hb : ε.base q + p = b) : ∀ f ∈ eqsN n r o q p, ∃ x ∈ f, x.holds ε := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
  refine ⟨_, List.mem_singleton_self _, eq_fact ?_⟩
  show (ε.g0.load x.1 (.ofNat (ε.base r + (o + x.2)))).getD 0 = (ε.g0.load x.1 (.ofNat (ε.base q + (p + x.2)))).getD 0
  rw [e0, ← Nat.add_assoc, ← Nat.add_assoc, ha, hb, h x hx]
theorem zero_facts (e0 : ε.g0 = g) {n r o a : Nat} (h : ZeroBytes g n a) (ha : ε.base r + o = a) : ∀ f ∈ zerosN n r o, ∃ x ∈ f, x.holds ε := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
  refine ⟨_, List.mem_singleton_self _, eq_fact ?_⟩
  show (ε.g0.load x.1 (.ofNat (ε.base r + (o + x.2)))).getD 0 = 0
  rw [e0, ← Nat.add_assoc, ha, h x hx]; rfl

/-- A sum of slots, or the largest word. -/
theorem sat_add (x n : UInt64) : ((if decide (n ≤ 0xffffffffffffffff - x) = true then x else 0xffffffffffffffff - n) + n).toNat = min (x.toNat + n.toNat) (2 ^ 64 - 1) := by
  have hx := x.toNat_lt; have hn := n.toNat_lt
  by_cases h : n ≤ 0xffffffffffffffff - x
  · rw [decide_eq_true h, ite_eq_left rfl]
    rw [UInt64.le_iff_toNat_le, most_sub] at h
    rw [UInt64.toNat_add]; omega
  · rw [decide_eq_false h, ite_eq_right (by decide)]
    rw [UInt64.le_iff_toNat_le, most_sub] at h
    rw [UInt64.toNat_add, most_sub]; omega

theorem same_word {a b : Nat} {x : UInt64} (h : SameBytes g 8 a b) (hx : wd g b = some x) : wd g a = some x :=
  (h (.b8, 0) (List.mem_of_getElem? (i := 0) rfl)).trans hx
theorem same_four {a b j : Nat} (h : SameBytes g 32 a b) (hj : j < 4) : wd g (a + 8 * j) = wd g (b + 8 * j) :=
  h (.b8, 8 * j) (by exact List.mem_of_getElem? (i := j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl))
theorem same_dg (F : Flat g) {a b : Nat} (h : SameBytes g 32 a b) (there : ∀ j, j < 4 → ∃ x, wd g (b + 8 * j) = some x) : dgOf g (.ofNat a) = dgOf g (.ofNat b) := dg_same F F fun j hj => by
  obtain ⟨x, hx⟩ := there j hj
  exact ⟨x, (same_four h hj).trans hx, hx⟩
end
section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {who : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat} {ε : Env} {m : GuestMem} {d : Nat}

/-! ## One piece after another -/

theorem bare_stands {U : List Nat} {C : Nat → Nat} {a : Way} (st : Stood S ε U C a m) (ps : List Bool) : Stood S ε U C (a.bare ps) m := by
  have t := st.tight; simp only [Trail.tight, Sym.scoped, Bool.and_eq_true] at t
  exact ⟨⟨st.holds.flat, st.holds.flat0, st.holds.lay, st.holds.reads, st.holds.frame, fun _ h => by cases h⟩, st.ground, st.reach, st.log, st.evs, by
    simp only [Trail.tight, Sym.scoped, Way.bare, List.all_nil, Bool.and_true, Bool.and_eq_true]; exact ⟨⟨t.1.1.1, t.1.2⟩, t.2⟩⟩

theorem piece_goes (T : Tidy' S) (Y : SystemDoes S) {ss : List Stm} {a : Way} {r : Way × List Need} {ok : Need → Bool} (h : setIs who d ss a r ok = true) (st : Stood S ε (setU who) setCap a m)
    (met : ∀ ε', ε.Grows ε' a.sym.given → ∀ x : Need, ok x = true → x.met S ε' (setU who)) : ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thrus S d ss m m' ∧ Stood S ε' (setU who) setCap r.1 m' := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨ε', m', G, -, r', st'⟩ := walks_goes T Y ss (b := r.1) (l := r.2) (of_decide_eq_true h1) st fun ε' G x hx => met ε' G x (List.all_eq_true.mp h2 x hx)
  exact ⟨ε', m', G, r', st'⟩

theorem over_goes (T : Tidy' S) (Y : SystemDoes S) {ss : List Stm} {a s0 : Way} {outs : List Span} {ps : List Bool} {ws : List (Nat × V)} {ok : Need → Bool} (fit : outs.all (·.fits (setU who)) = true)
    (same : s0.log = a.log ∧ s0.evs = a.evs ∧ s0.sym.facts = a.sym.facts ∧ s0.sym.given = a.sym.given) (ta : Trail.tight ⟨⟨a.sym, a.log, []⟩, a.evs⟩ = true) (e : setOver who ss a { s0 with picks := ps } outs ws ok = true)
    (st : Stood S ε (setU who) setCap s0 m) (met : ∀ ε', ε.Grows ε' a.sym.given → ∀ x : Need, ok x = true → x.met S ε' (setU who)) :
    ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thrus S 1 ss m m' ∧ Stood S ε' (setU who) setCap (a.knows outs ws []) m' := by
  unfold setOver at e
  split at e
  · rename_i x hx
    obtain ⟨e1, e3⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e1
    exact knows_goes T Y (a := a) (s0 := s0) (b := x.1) (ns := x.2) fit same ta hx e1 (.inr (mem_regionsOf.2 (.inl rfl))) e3 st fun ε' G y hy => met ε' G y (List.all_eq_true.mp e2 y hy)
  · cases e

theorem picked_val {a : Way} {t : Test} {x y : V} (h : picked who a t x y = true) (st : Stood S ε (setU who) setCap a m) : t.val m = some (evalJcc64 t.op (x.val ε) (y.val ε)) := by
  simp only [picked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Test.can_val st.holds st.reach h.1 h.2

/-- **The digest goes to its place in the vault**, which is one that the program computes. -/
theorem ring_goes {z : Nat} (F : Flat m) (hz : wd m zBatch = some (.ofNat z)) (low : input ≤ z ∧ z + 200 < 2 ^ 41) (R : Roomy 32768 m) (rd : Readable m (.ofNat (z + aData)) 32) :
    ∃ m', Thru S d (copy 32 (at_ zBatch) (lit zDigest) aData) m m' ∧ Keeps [(z + aData, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have a5 : aData = 88 := rfl
  have cz : zDigest = 12884906016 := rfl
  have cb : zBatch = 12884906008 := rfl
  have one : ∀ (i : Nat), i < 4 → ∀ {u : GuestMem}, Keeps [(z + aData, 32)] m u → ∃ u', Thru S d (.st .b8 (at_ zBatch) (aData + 8 * i) (.ld .b8 (lit zDigest) (0 + 8 * i))) u u' ∧ Keeps [(z + aData, 32)] m u' := fun i hi {u} k => by
    obtain ⟨v, hv⟩ := (R.keeps k).word k.flat (p := zDigest + 8 * i) (by omega) (by omega)
    have rdu : Readable u (.ofNat (z + (aData + 8 * i))) (size .b8) := fun j hj => by
      have hj : j < 8 := hj
      have := rd (8 * i + j) (by omega)
      rw [k.rd]
      rwa [ofNat_add, show z + aData + (8 * i + j) = z + (aData + 8 * i) + j by omega, ← ofNat_add] at this
    obtain ⟨u', hu⟩ := store_some k.flat (w := .b8) v rdu (by rw [lit_toNat (by omega)]; omega)
    refine ⟨u', .now fun n => ?_, k.trans ((store_keeps k.flat hu).widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩)⟩
    · show Res.of (((at_ zBatch).val u).bind fun a => (u.load .b8 (.ofNat zDigest + off (.ofNat (0 + 8 * i)))).bind fun v => u.store .b8 (a + off (.ofNat (aData + 8 * i))) v) = _
      rw [at_val, k.wd F (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega), hz, Nat.zero_add, off_nat (by omega), ofNat_add, show u.load .b8 (.ofNat (zDigest + 8 * i)) = some v from hv, Option.bind_some, Option.bind_some,
        off_nat (by omega), ofNat_add, hu]; rfl
    · cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; simp only [size]; omega
  obtain ⟨m1, r1, k1⟩ := one 0 (by decide) (.refl F)
  obtain ⟨m2, r2, k2⟩ := one 1 (by decide) k1
  obtain ⟨m3, r3, k3⟩ := one 2 (by decide) k2
  obtain ⟨m4, r4, k4⟩ := one 3 (by decide) k3
  exact ⟨m4, Thru.of_all (ss := [_, _, _, _]) ⟨m1, r1, m2, r2, m3, r3, m4, r4, rfl⟩, k4⟩

/-! ## The root over the exits -/

/-- The word of how many are left after `i` levels. -/
def leftW (c : UInt64) : Nat → UInt64
  | 0 => c
  | i + 1 => leftW c i >>> ((1 : UInt64) &&& 63)
theorem left_val {c : UInt64} (h : (ck (bw bCount)).val ε = c) : ∀ i, (leftV i).val ε = leftW c i
  | 0 => h
  | i + 1 => by show (leftV i).val ε >>> ((1 : UInt64) &&& 63) = _; rw [left_val h i]; rfl

theorem rise_facts {c : UInt64} (h : (ck (bw bCount)).val ε = c) (i : Nat) : ∀ f ∈ riseAsks i ((leftW c i &&& 1) != 1), ∃ x ∈ f, x.holds ε := by
  refine and_facts (side_fact ?_) (side_fact ?_)
  · show (((leftV i).val ε &&& 1) != 1) = _; rw [left_val h]
  · show (((leftV i).val ε &&& 1) != 0) = _
    rw [left_val h]
    have e : (leftW c i &&& 1).toNat = (leftW c i).toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
    rcases Nat.mod_two_eq_zero_or_one (leftW c i).toNat with z | z
    · rw [show leftW c i &&& 1 = 0 from UInt64.toNat_inj.mp (by rw [e, z]; rfl)]; rfl
    · rw [show leftW c i &&& 1 = 1 from UInt64.toNat_inj.mp (by rw [e, z]; rfl)]; rfl

set_option maxHeartbeats 1600000 in
/-- **The root over the exits that a check was told is computed**, for whatever number of them there is. -/
theorem root_runs (Sv : Serves S) (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) (hw : who = id ∨ who = lastToo) {a : Way} (hr : riseFits who a = true) (F : Flat g) (b7 : ε.base 8 = A 7) (e0 : ε.g0 = g) (a7 : input ≤ A 7 ∧ A 7 + 10328 < 2 ^ 41)
    (st : Stood S ε (setU who) setCap a m) {es : List Exit} (told : Told K g (A 7) es) :
    ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thru S 1 exitsRoot m m' ∧ Stood S ε' (setU who) setCap (a.loose rootO []) m' ∧
      dgOf m' (.ofNat zRoot) = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (A 7 + bw bVault))) (wAt g (.ofNat (A 7 + bw bSeq))) es) := by
  have i0 : input = 17179869184 := rfl
  have u0 : 0 ∈ setU who := mem_regionsOf.2 (.inl rfl)
  have fit : rootO.all (·.fits (setU who)) = true := by rcases hw with rfl | rfl <;> decide
  simp only [riseFits, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨inH, pts⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hr
  have few := told.few
  have cnt : ∀ {ε'}, ε.Grows ε' a.sym.given → (ck (bw bCount)).val ε' = .ofNat es.length := fun {ε'} G => by
    show (ε'.g0.load .b8 (.ofNat (ε'.base 8 + bw bCount))).getD 0 = _
    rw [G.g0, G.base, e0, b7, show g.load .b8 (.ofNat (A 7 + bw bCount)) = _ from told.count]; rfl
  have num : UInt64.ofNat es.length = 256 ↔ es.length = 256 := ⟨fun h => by have := congrArg UInt64.toNat h; rw [lit_toNat (by omega)] at this; exact this, fun h => by rw [h]; rfl⟩
  have run : ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thru S 1 exitsRoot m m' ∧ Stood S ε' (setU who) setCap (a.loose rootO []) m' := by
    by_cases full : es.length = 256
    · obtain ⟨ε', m', G, r, st'⟩ := over_goes T Y (a := a) (s0 := a) (ps := [false, true]) fit ⟨rfl, rfl, rfl, rfl⟩ st.tight h1 st fun ε' G x hx => plain_met (and_facts (side_fact (by
          show ((ck (bw bCount)).val ε' != 256) = false; rw [cnt G, num.2 full]; rfl)) (side_fact (by show ((ck (bw bCount)).val ε' == 256) = true; rw [cnt G, num.2 full]; rfl))) hx
      exact ⟨ε', m', G, Thru.of_list r, st'⟩
    · have no : UInt64.ofNat es.length ≠ 256 := fun h => full (num.1 h)
      obtain ⟨ε1, m1, G1, r1, st1⟩ := over_goes T Y (a := a) (s0 := a) (ps := [true]) fit ⟨rfl, rfl, rfl, rfl⟩ st.tight h2 st fun ε' G x hx => plain_met (and_facts (side_fact (by
          show ((ck (bw bCount)).val ε' != 256) = true; rw [cnt G]; exact bne_iff_ne.2 no)) (side_fact (by show ((ck (bw bCount)).val ε' == 256) = false; rw [cnt G]; exact beq_eq_false_iff_ne.2 no))) hx
      have tv : fullT.val m1 = some false := by
        rw [picked_val h3 st1]; show some ((ck (bw bCount)).val ε1 == 256) = _; rw [cnt G1]; exact congrArg some (beq_eq_false_iff_ne.2 no)
      have levels : ∀ (k i : Nat) {ε1 : Env} {m1 : GuestMem}, i + (k + 1) = 8 → ε.Grows ε1 a.sym.given → Stood S ε1 (setU who) setCap (a.knows rootO (riseWs i) []) m1 →
          ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thru S 1 (.loop riseStm (Kit.lt (at_ yI) 8)) m1 m' ∧ Stood S ε' (setU who) setCap (a.knows rootO (riseWs 8) []) m' := by
        intro k
        have step : ∀ i, i < 8 → ∀ {ε1 : Env} {m1 : GuestMem}, ε.Grows ε1 a.sym.given → Stood S ε1 (setU who) setCap (a.knows rootO (riseWs i) []) m1 →
            ∃ ε' m', ε.Grows ε' a.sym.given ∧ Thru S 1 riseStm m1 m' ∧ Stood S ε' (setU who) setCap (a.knows rootO (riseWs (i + 1)) []) m' ∧ (Kit.lt (at_ yI) 8).val m' = some (decide (i + 1 < 8)) := by
          intro i hi ε1 m1 G1 st1
          obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.mp h5 i (List.mem_range.2 hi))
          have q := List.all_eq_true.mp q2 ((leftW (.ofNat es.length) i &&& 1) != 1) (by cases ((leftW (.ofNat es.length) i &&& 1) != 1) <;> simp)
          obtain ⟨ε2, m2, G2, ⟨_, r2, z⟩, st2⟩ := over_goes T Y (a := a) (s0 := a.knows rootO (riseWs i) []) (ps := [_, _]) fit ⟨rfl, rfl, rfl, rfl⟩ st.tight q st1 fun ε' G x hx =>
            (Bool.or_eq_true_iff.1 hx).elim (plain_met (rise_facts (cnt (G1.trans G (Nat.le_refl _))) i)) (hash_met Sv (st1.reach.grows G) u0 rfl)
          cases z
          exact ⟨ε2, _, G1.trans G2 (Nat.le_refl _), r2, st2, Test.told_val st2.holds st2.reach (of_decide_eq_true q1)⟩
        induction k with
        | zero =>
          intro i ε1 m1 hi G1 st1
          obtain rfl : i = 7 := by omega
          obtain ⟨ε2, m2, G2, r2, st2, t⟩ := step 7 (by decide) G1 st1
          exact ⟨ε2, m2, G2, r2.last t, st2⟩
        | succ k ih =>
          intro i ε1 m1 hi G1 st1
          obtain ⟨ε2, m2, G2, r2, st2, t⟩ := step i (by omega) G1 st1
          obtain ⟨ε3, m3, G3, r3, st3⟩ := ih (i + 1) (by omega) G2 st2
          exact ⟨ε3, m3, G3, r2.round (t.trans (congrArg some (decide_eq_true (by omega)))) r3, st3⟩
      obtain ⟨ε2, m2, G2, r2, st2⟩ := levels 7 0 rfl G1 st1
      obtain ⟨ε3, m3, G3, z, st3⟩ := over_goes T Y (a := a) (s0 := a.knows rootO (riseWs 8) []) (ps := []) fit ⟨rfl, rfl, rfl, rfl⟩ st.tight h4 st2 fun _ _ _ h => Bool.noConfusion h
      cases z
      exact ⟨ε3, _, G2.trans G3 (Nat.le_refl _), Thru.of_list (by rw [show exitsRoot.list = exitsRoot.list.take 6 ++ [.unless fullT (.loop riseStm (Kit.lt (at_ yI) 8))] from rfl]; exact r1.append ⟨_, Thru.other tv r2, rfl⟩), st3⟩
  obtain ⟨ε', m', G, r, st'⟩ := run
  refine ⟨ε', m', G, r, st', ?_⟩
  obtain ⟨N, hN⟩ := r
  have Km : Keeps [(heap, 32768)] g m := by have := st.holds.only_heap inH; rwa [e0] at this
  have cb : bw bFrontier = 824 := rfl
  have cc : bw bCount = 808 := rfl
  have wy := points_ok st.holds st.reach u0 rfl pts (p := yCheck) (r := 8) (o := 0) (List.mem_singleton_self _)
  rw [b7, Nat.add_zero] at wy
  exact (exitsRoot_ok (a := A 7) (c := es.length) (f := leaves K (dgOf g (.ofNat (A 7 + bw bVault))) (wAt g (.ofNat (A 7 + bw bSeq))) es) T.tidy hK Km.flat (by omega) few
    (fun j hj => by unfold leaves; rw [List.getElem?_eq_none hj]) (fun i hi od => by
      rw [Km.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]; exact told.front i hi od) wy
    (by rw [Km.wd F (by omega) (off_heap (by omega))]; exact told.count) (hN (N + 1) (Nat.le_succ N))).2
end

/-! ## What is asked is so -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g : GuestMem} {D : Nat} {A L : Nat → Nat} {who : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat} {ε : Env} {es : List Exit} {ib : UInt64}

/-- A word of an account, and one of the instruction's data. -/
theorem acct_word (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) {w : MemWidth} {i o : Nat} {x : UInt64} (hi : i < 8) (h : g.load w (.ofNat (A i + o)) = some x) : (V.old w (i + 1) o).val ε = x := old_word eb e0 (by omega) h
theorem head_word (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) {o : Nat} {x : UInt64} (h : wd g (D + o) = some x) : (hd o).val ε = x := by
  show (ε.g0.load .b8 (.ofNat (ε.base rData + o))).getD 0 = x
  rw [eb, e0, show g.load .b8 (.ofNat (baseOf A D 443 rData + o)) = some x from h]; rfl

/-- The accounts that are written or compared are different ones, but that the last entry taken and the first left behind may be one. -/
def Others (A : Nat → Nat) : Prop := ∀ i ∈ KA, ∀ j ∈ KA, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) → A i ≠ A j

theorem head_facts (B : Began g0 g 8 A L D 443) (W : Whole g D 443) (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (here : OurVault (progOf g D 443) ⟨g, A 1⟩) (hV : Held P rent g (A 1)) (live : P.v.frozen = false) (h : GoesOn g (A 1) D)
    (hib : wd g (D + hInbox) = some ib) (on : P.v.inbox ≤ ib.toNat) (res : ∃ x, dw g (A 1) vResolved = some x ∧ ib.toNat ≤ x.toNat) (signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1)
    (sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0) (others : Others A) {f : Nat} (hf : f = 3 ∨ f = 4) : ∀ x ∈ headAsks f, ∃ y ∈ x, y.holds ε := by
  have ow : ∀ {i o : Nat} {x : UInt64}, i < 8 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => acct_word eb e0 hi e
  have dt : ∀ o, ε.base rData + o = D + o := fun o => by rw [eb]; rfl
  have b1 : ∀ o, ε.base 2 + o = A 1 + o := fun o => by rw [eb]; exact congrArg (· + o) (base_acct (i := 1) (by decide))
  have vc : countV.val ε = .ofNat 8 := old_heap eb e0 (by decide) B.walked.count
  have vl : lenV.val ε = .ofNat 443 := old_heap eb e0 (by decide) B.walked.long
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  obtain ⟨xr, r1, r2⟩ := res
  have ptr : ∀ {i j : Nat}, i < 8 → j < 8 → A i ≠ A j → (V.ptr (i + 1) 0).val ε ≠ (V.ptr (j + 1) 0).val ε := fun {i j} hi hj ne e => by
    have e : UInt64.ofNat (ε.base (i + 1) + 0) = .ofNat (ε.base (j + 1) + 0) := e
    have e := congrArg UInt64.toNat e
    have := B.small hi; have := B.small hj
    rw [eb, base_acct (by omega), base_acct (by omega), lit_toNat (by omega), lit_toNat (by omega)] at e
    exact ne (by simpa using e)
  refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (one_holds (le_fact ?_)) (one_holds (lt_fact ?_))) (one_holds (ne_fact ?_))) (zeros_hold fun j hj => ow (i := 6) (by decide) (sys j hj))) (vault_facts W B eb e0 (i := 1) (by decide) here hV (by rw [live]; rfl))) (same_facts e0 h.ledger (dt _) (b1 _))) (same_facts e0 h.epoch (dt _) (b1 _))) (same_facts e0 h.pre (dt _) (b1 _))) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) ?_) (side_fact ?_)
  · rw [vc]; exact (by decide : (7 : UInt64).toNat ≤ (UInt64.ofNat 8).toNat)
  · rw [vl]; exact (by decide : (442 : UInt64).toNat < (UInt64.ofNat 443).toNat)
  · rw [acct_word eb e0 (i := 0) (by decide) signs]; exact (by decide : (1 : UInt64) ≠ 0)
  · rw [show (was 2 vInbox).val ε = xi from ow (i := 1) (by decide) i1, head_word eb e0 hib]; omega
  · rw [show (was 2 vResolved).val ε = xr from ow (i := 1) (by decide) r1, head_word eb e0 hib]; exact r2
  · have mk : ∀ {i j : Nat}, i < 8 → j < 8 → A i ≠ A j → ∃ y ∈ ([⟨.ne, .ptr (i + 1) 0, .ptr (j + 1) 0, true⟩] : List Fact), y.holds ε := fun hi hj ne => ⟨_, List.mem_singleton_self _, ne_fact (ptr hi hj ne)⟩
    have ne : ∀ i ∈ KA, ∀ j ∈ KA, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) → A i ≠ A j := others
    intro x hx
    simp only [ptrsDiffer, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hf with rfl | rfl
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk (i := 0) (j := 1) (by decide) (by decide) (ne 0 (by decide) 1 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 2) (by decide) (by decide) (ne 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 3) (by decide) (by decide) (ne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 3) (by decide) (by decide) (ne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 2) (by decide) (by decide) (ne 1 (by decide) 2 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 3) (by decide) (by decide) (ne 1 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 3) (by decide) (by decide) (ne 1 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 3) (by decide) (by decide) (ne 2 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 3) (by decide) (by decide) (ne 2 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 7) (by decide) (by decide) (ne 0 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 7) (by decide) (by decide) (ne 1 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 7) (by decide) (by decide) (ne 2 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 3) (j := 7) (by decide) (by decide) (ne 3 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 3) (j := 7) (by decide) (by decide) (ne 3 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk (i := 0) (j := 1) (by decide) (by decide) (ne 0 (by decide) 1 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 2) (by decide) (by decide) (ne 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 3) (by decide) (by decide) (ne 0 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 4) (by decide) (by decide) (ne 0 (by decide) 4 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 2) (by decide) (by decide) (ne 1 (by decide) 2 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 3) (by decide) (by decide) (ne 1 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 4) (by decide) (by decide) (ne 1 (by decide) 4 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 3) (by decide) (by decide) (ne 2 (by decide) 3 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 4) (by decide) (by decide) (ne 2 (by decide) 4 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 0) (j := 7) (by decide) (by decide) (ne 0 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 1) (j := 7) (by decide) (by decide) (ne 1 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 2) (j := 7) (by decide) (by decide) (ne 2 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 3) (j := 7) (by decide) (by decide) (ne 3 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
      · exact mk (i := 4) (j := 7) (by decide) (by decide) (ne 4 (by decide) 7 (by decide) (by decide) (by decide) (by decide))
  · show decide (countV.val ε < 8) = false; rw [vc]; decide

/-- The number of the header's batch is the vault's next. -/
theorem alone_many (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (h : GoesOn g (A 1) D) {sq : UInt64} (seq : dw g (A 1) vSeq = some sq) : (hd hSeq).val ε = sq ∧ (was 2 vSeq).val ε = sq ∧ manyV.val ε = 0 := by
  have a := head_word eb e0 (same_word h.seq seq)
  have b : (was 2 vSeq).val ε = sq := acct_word eb e0 (i := 1) (by decide) seq
  refine ⟨a, b, ?_⟩
  show (hd hSeq).val ε - (was 2 vSeq).val ε = 0
  rw [a, b, UInt64.sub_self]

theorem alone_facts (B : Began g0 g 8 A L D 443) (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (h : GoesOn g (A 1) D) {sq : UInt64} (seq : dw g (A 1) vSeq = some sq) : ∀ x ∈ aloneAsks, ∃ y ∈ x, y.holds ε := by
  obtain ⟨a, b, m⟩ := alone_many eb e0 h seq
  have vl : lenV.val ε = .ofNat 443 := old_heap eb e0 (by decide) B.walked.long
  refine and_facts (and_facts (and_facts (and_facts (and_facts (one_holds (le_fact ?_)) (one_holds (lt_fact ?_))) (one_holds (lt_fact ?_))) (side_fact ?_)) (one_holds (eq_fact m))) (same_facts e0 h.trail (by rw [eb]; exact congrArg (· + _) (base_acct (i := 1) (by decide))) (by rw [eb]; rfl))
  · rw [a, b]; exact Nat.le_refl _
  · rw [m]; exact (by decide : (0 : UInt64).toNat < (UInt64.ofNat mostAtOnce).toNat)
  · show (UInt64.ofNat headerLen + (manyV.val ε <<< ((5 : UInt64) &&& 63))).toNat < _
    rw [m, vl]; decide
  · show (manyV.val ε != 0) = false; rw [m]; rfl

theorem check_facts (B : Began g0 g 8 A L D 443) (W : Whole g D 443) (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (h : GoesOn g (A 1) D) (c : Finished K (progOf g D 443) g (A 7) (A 1) D es) :
    ∀ x ∈ checkAsks, ∃ y ∈ x, y.holds ε := by
  have ow : ∀ {i o : Nat} {x : UInt64}, i < 8 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun hi e => acct_word eb e0 hi e
  have dt : ∀ o, ε.base rData + o = D + o := fun o => by rw [eb]; rfl
  have b1 : ∀ o, ε.base 2 + o = A 1 + o := fun o => by rw [eb]; exact congrArg (· + o) (base_acct (i := 1) (by decide))
  have b7 : ∀ o, ε.base 8 + o = A 7 + o := fun o => by rw [eb]; exact congrArg (· + o) (base_acct (i := 7) (by decide))
  refine and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (shape_facts B eb e0) (zero_facts e0 h.zoda (dt _))) (owner_facts W B eb e0 (i := 7) (by decide) c.own)) (one_holds (ge_fact ?_))) (one_holds (eq_fact ?_))) (one_holds (eq_fact ?_))) (same_facts e0 c.ledger (b7 _) (dt _))) (same_facts e0 (fun x hx => (c.seq x hx).trans (h.seq x hx)) (b7 _) (b1 _))) (same_facts e0 c.pre (b7 _) (b1 _))) (zero_facts e0 h.before (b1 _))) (same_facts e0 c.post (b7 _) (dt _))) (zero_facts e0 h.narrow (dt _))) (same_facts e0 c.inbox (b7 _) (dt _))) (same_facts e0 c.chain (b7 _) (dt _))) (one_holds (eq_fact ?_))
  · obtain ⟨x, hx⟩ := W.there B (i := 7) (by decide) (o := aLen) (by decide)
    have z := c.size
    rw [show (Acc.mk g (A 7)).len = x.toNat by show ((wd g (A 7 + aLen)).getD 0).toNat = _; rw [hx]; rfl] at z
    rw [ow (i := 7) (by decide) hx]; exact z
  · exact ow (i := 7) (by decide) c.tag
  · exact ow (i := 7) (by decide) c.phase
  · exact ow (i := 7) (by decide) c.alone

theorem tip_facts (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (h : GoesOn g (A 1) D) (alone : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1) : ∀ x ∈ tipAsks, ∃ y ∈ x, y.holds ε := by
  have v : (V.old .b1 2 (aData + vEntries)).val ε = 1 := acct_word eb e0 (i := 1) (by decide) alone
  refine and_facts (and_facts (one_holds (eq_fact v)) (side_fact ?_)) (same_facts e0 h.tip (by rw [eb]; rfl) (by rw [eb]; exact congrArg (· + _) (base_acct (i := 1) (by decide))))
  show ((V.old .b1 2 (aData + vEntries)).val ε != 1) = false; rw [v]; rfl

/-- An account with the record of the vault's entry `n`, as the chain has it. -/
structure EntryHere (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I V : Dg) (P : Port) (Bs : List (List Exit)) (x : Acc) (n : Nat) : Prop where
  at_ : At S Q I V .entry n (dgOf x.g (.ofNat (x.a + aKey)))
  own : x.own I
  rec_ : Rec S K Q I V P Bs (dgOf x.g (.ofNat (x.a + aKey))) x

/-- The entry's record in place `f` is one, and its number is the header's. -/
theorem entry_facts (B : Began g0 g 8 A L D 443) (W : Whole g D 443) (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) {I vk : Dg} {n f : Nat} (hf : f < 8) (r : EntryHere S K Q I vk P Bs ⟨g, A f⟩ n) :
    (UInt64.ofNat depositLen).toNat ≤ ((V.old .b8 (f + 1) aLen).val ε).toNat ∧ (V.old .b8 (f + 1) aData).val ε = word "SSQDEPST" ∧ (was (f + 1) dIndex).val ε = .ofNat n ∧ wd g (A f + (aData + dIndex)) = some (.ofNat n) ∧
      (∃ z, (was (f + 1) dSum).val ε = z ∧ z.toNat = amt (P.v.deposits.take (n + 1))) ∧ ∃ z, (was (f + 1) dSlot).val ε = z ∧ P.sent[n]? = some z.toNat := by
  obtain ⟨tag, E⟩ := r.rec_.says r.at_ r.own
  have E : EntryRec P ⟨g, A f⟩ n := E
  obtain ⟨x, hx⟩ := W.there B hf (o := aLen) (by decide)
  obtain ⟨s, s1, s2⟩ := E.sum
  obtain ⟨t, t1, t2⟩ := E.slot
  refine ⟨?_, acct_word (o := aData) eb e0 hf tag, acct_word eb e0 hf E.index, E.index, ⟨s, acct_word eb e0 hf s1, s2⟩, t, acct_word eb e0 hf t1, t2⟩
  have z := E.size
  rwa [show (Acc.mk g (A f)).len = x.toNat by show ((wd g (A f + aLen)).getD 0).toNat = _; rw [hx]; rfl, ← acct_word (w := .b8) eb e0 hf hx] at z

/-- The batch covers what it pays. -/
theorem cover_facts (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (hV : Held P rent g (A 1)) (h : GoesOn g (A 1) D) {xt : UInt64} (vt : (ck (bw bTotal)).val ε = xt) (t2 : xt.toNat = amt (Life.flows es)) (hib : wd g (D + hInbox) = some ib) {c : Bool} (hc : c = decide (ib.toNat = P.v.inbox)) {s : UInt64} (vs : (takenV c).val ε = s)
    (covers : amt P.v.exits + amt (Life.flows es) ≤ s.toNat) {sq : UInt64} (seq : dw g (A 1) vSeq = some sq) (more_ : sq.toNat + 1 < 2 ^ 64) : ∀ x ∈ coverAsks c, ∃ y ∈ x, y.holds ε := by
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  obtain ⟨xe, e1, e2⟩ := hV.exited
  have vi : (was 2 vInbox).val ε = xi := acct_word eb e0 (i := 1) (by decide) i1
  have ve : (was 2 vExited).val ε = xe := acct_word eb e0 (i := 1) (by decide) e1
  have vh : (hd hInbox).val ε = ib := head_word eb e0 hib
  have := s.toNat_lt
  have same : (ib == xi) = c := by
    rw [hc, ← i2]
    by_cases e : ib = xi
    · subst e; simp
    · rw [beq_eq_false_iff_ne.2 e, decide_eq_false fun h => e (UInt64.toNat_inj.mp h)]
  refine and_facts (and_facts (and_facts (and_facts (side_fact ?_) (side_fact ?_)) (one_holds (le_fact ?_))) (one_holds (le_fact ?_))) (one_holds (ne_fact ?_))
  · show ((hd hInbox).val ε != (was 2 vInbox).val ε) = !c; rw [vh, vi, ← same]; rfl
  · show ((hd hInbox).val ε == (was 2 vInbox).val ε) = c; rw [vh, vi]; exact same
  · show ((ck (bw bTotal)).val ε).toNat ≤ (0xffffffffffffffff - (was 2 vExited).val ε).toNat
    rw [vt, ve, most_sub]; omega
  · show ((was 2 vExited).val ε + (ck (bw bTotal)).val ε).toNat ≤ _
    rw [vt, ve, vs, UInt64.toNat_add]; omega
  · rw [(alone_many eb e0 h seq).1]
    intro e
    have e : sq = 0xffffffffffffffff := e
    rw [e] at more_; exact absurd more_ (by decide)
end

/-- The two ways in which the accounts can be. -/
theorem settle_who {A : Nat → Nat} (d : Others A) : ∃ who, (who = id ∨ who = lastToo) ∧ SameOf KA A who ∧ A 4 = A (who 4) := by
  by_cases e : A 4 = A 3
  · refine ⟨lastToo, .inr rfl, ⟨fun i hi => ?_, fun i hi j hj ei ej ne => ?_⟩, e⟩
    · by_cases c : i = 4
      · subst c; exact ⟨by decide, rfl, e⟩
      · have : lastToo i = i := ite_eq_right c
        rw [this]; exact ⟨hi, this, rfl⟩
    · refine d i hi j hj ne ?_ ?_
      · rintro ⟨-, rfl⟩; exact absurd ej (by decide)
      · rintro ⟨rfl, -⟩; exact absurd ei (by decide)
  · refine ⟨id, .inl rfl, ⟨fun i hi => ⟨hi, rfl, rfl⟩, fun i hi j hj ei ej ne => ?_⟩, rfl⟩
    by_cases c : i = 3 ∧ j = 4
    · obtain ⟨rfl, rfl⟩ := c; exact Ne.symm e
    by_cases c' : i = 4 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := c'; exact e
    exact d i hi j hj ne c c'

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {g0 g m : GuestMem} {D : Nat} {A L : Nat → Nat} {who : Nat → Nat} {P : Port} {Bs : List (List Exit)} {rent : Nat} {ε : Env} {es : List Exit} {ib : UInt64}

/-- **To the end**, from where the batch's record is or is not. -/
theorem end_goes (T : Tidy' S) (Y : SystemDoes S) (hw : who = id ∨ who = lastToo) {a : Way} (h : endFits who a = true) (st : Stood S ε (setU who) setCap a m) (eb : ε.base = baseOf A D 443) (e0 : ε.g0 = g) (low : input ≤ A 1 ∧ A 1 + 10328 < 2 ^ 41)
    (on : GoesOn g (A 1) D) {sq : UInt64} (seq : dw g (A 1) vSeq = some sq) : ∃ ε' g', ε'.base = ε.base ∧ ε'.g0 = g ∧ Thrus S 1 (text.drop 27) m g' ∧ Stood S ε' (setU who) setCap (setJ who a) g' ∧ Ends g g' := by
  have i0 : input = 17179869184 := rfl
  have a5 : aData = 88 := rfl
  have ve : vEntries = 668 := rfl
  have ra : ringAt = 757 := rfl
  have b1 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have u0 : 0 ∈ setU who := mem_regionsOf.2 (.inl rfl)
  have u2 : 2 ∈ setU who := by rcases hw with rfl | rfl <;> decide
  have fit : ringO.all (·.fits (setU who)) = true := by rcases hw with rfl | rfl <;> decide
  simp only [endFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  obtain ⟨ε1, m1, G1, r1, st1⟩ := piece_goes T Y h1 (st.pick [true]) fun ε' G _ h => plain_met (one_holds (eq_fact (alone_many (G.base.trans eb) (G.g0.trans e0) on seq).2.2)) h
  have F := st1.holds.flat
  obtain ⟨n, hn, z⟩ : ∃ n, n < 256 ∧ (sq &&& 255) <<< ((5 : UInt64) &&& 63) = .ofNat (32 * n) := by
    have e : (sq &&& 255).toNat = sq.toNat % 256 := by rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨sq.toNat % 256, Nat.mod_lt _ (by decide), UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_shiftLeft, e, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), Nat.shiftLeft_eq]; omega
  have hz : wd m1 zBatch = some (.ofNat (A 1 + (vEntries + 1) + 32 * n)) := by
    refine (st1.holds.hword st1.reach u0 rfl (by decide) (by decide) h2).trans (congrArg some ?_)
    show UInt64.ofNat (ε1.base 2 + (vEntries + 1)) + (((hd hSeq).val ε1 &&& 255) <<< ((5 : UInt64) &&& 63)) = _
    rw [(alone_many (G1.base.trans eb) (G1.g0.trans e0) on seq).1, z, G1.base, b1, ofNat_add]
  have rd : Readable m1 (.ofNat (A 1 + (vEntries + 1) + 32 * n + aData)) 32 := by
    unfold Readable; rw [st1.holds.frame.rd]
    have := st1.reach.bytes (r := 2) (o := vEntries + 1 + 32 * n + aData) (n := 32) u2 (by show _ ≤ 10328; omega)
    rwa [show ε1.at_ 2 (vEntries + 1 + 32 * n + aData) = .ofNat (A 1 + (vEntries + 1) + 32 * n + aData) by unfold Env.at_; rw [G1.base, b1]; exact congrArg _ (by omega)] at this
  obtain ⟨m2, r2, k2⟩ := ring_goes (S := S) (d := 1) F hz (by omega) (st1.reach.roomy st1.holds.lay.heap u0 rfl st1.holds.frame.rd) rd
  have H2 : Holds ε1 (setU who) ((setI who a).1.sym.lose ringO) m2 := st1.holds.lose fit (k2.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    cases List.mem_singleton.1 hw
    show ε1.base 2 + ringAt ≤ _ ∧ _ ≤ ε1.base 2 + ringAt + 8192
    rw [G1.base, b1]; dsimp only; omega⟩)
  have st2 : Stood S ε1 (setU who) setCap (setJ who a) m2 := st1.wrote H2 []
  have e1 : ε1.g0 = g := G1.g0.trans e0
  refine ⟨ε1, m2, G1.base, e1, ?_, st2, ends_of st2 e1 u0 rfl h4⟩
  obtain ⟨u, x1, x2⟩ := Thrus.cut (a := (text.drop 27).take 10) (b := startT) r1
  have hh : Thru S 1 history u m2 := Thru.of_all (ss := startT ++ [copy 32 (at_ zBatch) (lit zDigest) aData]) (x2.append ⟨_, r2, rfl⟩)
  rw [show text.drop 27 = (text.drop 27).take 10 ++ [history] from rfl]
  exact x1.append ⟨_, hh, rfl⟩

/-- They go through one after another, and so does what is made of them. -/
theorem Thru.of_heads {d : Nat} {g' : GuestMem} : ∀ (n : Nat) {s : Stm} {g : GuestMem}, Thrus S d (s.heads n) g g' → Thru S d s g g'
  | 0, s, _, h => by obtain ⟨_, h, e⟩ : Thrus S d [s] _ _ := by cases s <;> exact h
                     cases e; exact h
  | n + 1, .seq _ _, _, ⟨_, h1, h2⟩ => h1.seq (Thru.of_heads n h2)
  | _ + 1, .skip, _, ⟨_, h, e⟩ | _ + 1, .st .., _, ⟨_, h, e⟩ | _ + 1, .sys .., _, ⟨_, h, e⟩ | _ + 1, .refuse _, _, ⟨_, h, e⟩ | _ + 1, .unless .., _, ⟨_, h, e⟩ | _ + 1, .loop .., _, ⟨_, h, e⟩ | _ + 1, .call _, _, ⟨_, h, e⟩ | _ + 1, .raw _, _, ⟨_, h, e⟩
  | _ + 1, .ask .., _, ⟨_, h, e⟩ | _ + 1, .ite .., _, ⟨_, h, e⟩ => by cases e; exact h

/-- A batch with at least one paying exit needs a record even if the other
exits are zero. The amount test in the instruction is exactly this condition. -/
theorem exits_pay_iff (xs : List Exit) :
    amt (Life.flows xs) ≠ 0 ↔ ∃ e ∈ xs, e.n ≠ 0 := by
  induction xs with
  | nil => simp [Life.flows, amt]
  | cons x xs ih =>
    have step : amt (Life.flows (x :: xs)) = x.n.toNat + amt (Life.flows xs) := by
      simp [Life.flows, amt]
    rw [step]
    constructor
    · intro nz
      by_cases hx : x.n = 0
      · have z : x.n.toNat = 0 := congrArg UInt64.toNat hx
        rw [z, Nat.zero_add] at nz
        obtain ⟨e, he, pay⟩ := ih.mp nz
        exact ⟨e, List.mem_cons.mpr (.inr he), pay⟩
      · exact ⟨x, List.mem_cons.mpr (.inl rfl), hx⟩
    · rintro ⟨e, he, pay⟩
      rcases List.mem_cons.mp he with same | he
      · rw [← same]
        have nz : e.n.toNat ≠ 0 := fun h => pay (UInt64.toNat_inj.mp h)
        omega
      · have nz := ih.mpr ⟨e, he, pay⟩
        omega

/-- A positive exit forces the batch tag and length in the returned memory. -/
def BatchWritten (xs : List Exit) (g' : GuestMem) (a : Nat) : Prop :=
  (∀ e ∈ xs, e.n = 0) ∨ ((∃ e ∈ xs, e.n ≠ 0) ∧ wd g' (a + aData) = some (Kit.word "SSQBATCH") ∧
    wd g' (a + aLen) = some (.ofNat batchLen))

/-- Decode the two outcomes of the machine's total test. In the positive
branch both fields must come from the same returned account. -/
theorem BatchWritten.of_test {xs : List Exit} {m : GuestMem} {a : Nat} {total : UInt64}
    (decoded : total.toNat = amt (Life.flows xs))
    (result : total = 0 ∨ (total ≠ 0 ∧ wd m (a + aData) = some (Kit.word "SSQBATCH") ∧
      wd m (a + aLen) = some (.ofNat batchLen))) : BatchWritten xs m a := by
  rcases result with zero | ⟨pos, tag, len⟩
  · have none0 : amt (Life.flows xs) = 0 := decoded.symm.trans (congrArg UInt64.toNat zero)
    exact .inl fun e he => Classical.byContradiction fun hn => (exits_pay_iff xs).2 ⟨e, he, hn⟩ none0
  · have some_ : amt (Life.flows xs) ≠ 0 := fun h => pos (UInt64.toNat_inj.mp (decoded.trans h))
    exact .inr ⟨(exits_pay_iff xs).1 some_, tag, len⟩

theorem BatchWritten.of_paying {xs : List Exit} {m : GuestMem} {a : Nat}
    (w : BatchWritten xs m a) (h : ∃ e ∈ xs, e.n ≠ 0) :
    wd m (a + aData) = some (Kit.word "SSQBATCH") ∧ wd m (a + aLen) = some (.ofNat batchLen) := by
  rcases w with none_ | ⟨_, written⟩
  · obtain ⟨e, he, pos⟩ := h
    exact absurd (none_ e he) pos
  · exact written

#tooth tooth_paying_batch_wrong_tag :
    ∀ {xs : List Exit} {m : GuestMem} {a : Nat}, (∃ e ∈ xs, e.n ≠ 0) →
      wd m (a + aData) ≠ some (Kit.word "SSQBATCH") → ¬ BatchWritten xs m a :=
  fun pos wrong w => wrong (w.of_paying pos).1

#tooth tooth_paying_batch_wrong_length :
    ∀ {xs : List Exit} {m : GuestMem} {a : Nat}, (∃ e ∈ xs, e.n ≠ 0) →
      wd m (a + aLen) ≠ some (.ofNat batchLen) → ¬ BatchWritten xs m a :=
  fun pos wrong w => wrong (w.of_paying pos).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **A batch settles for whoever holds a finished check of it**, in a vault that takes batches of entries alone: nobody's word is asked. The accounts are the settler, the vault, the batch's record, the record of the last
entry that the batch takes, that of the first it leaves behind, the instructions sysvar, the System program and the check; the data are the header, of one batch and no more: it is enough that each batch settles by itself. `es` are the batch's exits and `ib` how many entries are taken in with it.

What is due is taken: the first entry that is left behind, if there is one, still may wait (`left`). A deposit may land before the settlement does, so the settler names the address of the entry number `ib` whether or not
one is there. A positive total makes a record at an address that may hold lamports already. A nonempty all-zero list takes the zero-total branch. -/
theorem settle_accepted (Sv : Serves S) (Py : Pays S (progOf g D 443)) {rate years : UInt64} (Rn : Rents S rate years) (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) {now : Nat} (tells : Tells S now) (B : Began g0 g 8 A L D 443) (W : Whole g D 443)
    (here : OurVault (progOf g D 443) ⟨g, A 1⟩) (hV : Held P rent g (A 1)) {more : Nat} (seat : Seat more P Bs g (A 1)) (live : P.v.frozen = false) (alone : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1) (numbers : Bs.length + 1 < 2 ^ 64)
    (header : GoesOn g (A 1) D) (of : HeaderOf K g (A 1) D es) (check : Finished K (progOf g D 443) g (A 7) (A 1) D es) (hib : wd g (D + hInbox) = some ib) (on : P.v.inbox ≤ ib.toNat) (resolved : ∃ x, dw g (A 1) vResolved = some x ∧ ib.toNat ≤ x.toNat)
    (last : P.v.inbox < ib.toNat → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 3⟩ (ib.toNat - 1) ∧ SameBytes g 32 (A 3 + (aData + dChain)) (D + hChain)) (none_ : ib.toNat = P.v.inbox → SameBytes g 32 (D + hChain) (A 1 + (aData + vInboxChain)))
    (left : ib.toNat < P.v.deposits.length → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 4⟩ ib.toNat ∧ ∀ u, P.sent[ib.toNat]? = some u → now ≤ u + P.window + more)
    (covers : amt P.v.exits + amt (Life.flows es) ≤ amt (P.v.deposits.take ib.toNat)) (signs : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1) (sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0) (others : Others A)
    (make : amt (Life.flows es) ≠ 0 → MakesBatch S Q (progOf g D 443) (keyOf_ g A 1) Bs.length g A (perByte rate years)) :
    ∃ g', Thru S 1 settle g g' ∧ Ends g g' ∧ BatchWritten es g' (A 2) := by
  have F := B.flat
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have ak : aKey = 8 := rfl
  have ai : ∀ i, i < 8 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by have := B.small hi; have : aData + growth = 10328 := rfl; omega
  have hD := B.walked.high; have lD := B.walked.low
  have a1 := ai 1 (by decide); have a7 := ai 7 (by decide); have a2 := ai 2 (by decide)
  obtain ⟨who, hw, q, e4⟩ := settle_who others
  have w4 : who 4 = 3 ∨ who 4 = 4 := by rcases hw with rfl | rfl <;> decide
  have w1 : who 1 = 1 := by rcases hw with rfl | rfl <;> rfl
  have ww : who (who 4) = who 4 ∧ who 4 ∈ KA := by rcases hw with rfl | rfl <;> decide
  have u0 : 0 ∈ setU who := mem_regionsOf.2 (.inl rfl)
  have up : rProg ∈ setU who := mem_regionsOf.2 (.inr (.inr (.inl rfl)))
  have um : ∀ r ∈ [1, 2, 3, 7, 8], r ∈ setU who := by rcases hw with rfl | rfl <;> decide
  let Good : Env → Prop := fun ε => ε.base = baseOf A D 443 ∧ ε.g0 = g ∧ Reach ε (setU who) setCap ∧ Ground ε (setU who)
  have grows : ∀ {ε ε' : Env} {n : Nat}, Good ε → ε.Grows ε' n → Good ε' := fun a G => ⟨G.base.trans a.1, G.g0.trans a.2.1, a.2.2.1.grows G, a.2.2.2.grows G⟩
  have base : ∀ {ε : Env} {i : Nat}, Good ε → i < 8 → ε.base (i + 1) = A i := fun a hi => by rw [a.1]; exact base_acct (by omega)
  have ow : ∀ {ε : Env} {i o : Nat} {x : UInt64}, Good ε → i < 8 → wd g (A i + o) = some x → (V.old .b8 (i + 1) o).val ε = x := fun a hi e => acct_word a.1 a.2.1 hi e
  obtain ⟨sq, sq1, sq2⟩ := seat.seq
  -- The slot is a word.
  obtain ⟨nw, nw1⟩ : ∃ nw : UInt64, nw.toNat = now := by
    obtain ⟨u, hu⟩ := Sv.clock B.flat W.heap
    have Km := T.tidy sysClock _ [(0, 40)] g 0 u B.flat rfl hu
    obtain ⟨y, hy⟩ := W.heap
    obtain ⟨x, hx⟩ := Km.there B.flat (w := .b8) (a := .ofNat clockAt) (load_below B.flat hy (by decide) (by decide) (.inr (by decide)))
    exact ⟨x, tells _ ⟨g, u, x, hu, hx, rfl⟩⟩
  have hf := head_fits hw
  simp only [headFits, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f4'⟩, fm⟩, ft⟩, f5⟩, f6⟩ := hf
  -- The vault and the header, and the check against them.
  have st0 := begins_stands (S := S) (K := KA) (who := who) B W (by decide) q [false, false, true]
  have good0 : Good ⟨baseOf A D 443, extOf L, fun _ => 0, g⟩ := ⟨rfl, rfl, st0.reach, st0.ground⟩
  obtain ⟨ε1, m1, G1, r1, st1⟩ := piece_goes T Y f1 st0 fun ε G x h => by
    have a := grows good0 G
    exact (Bool.or_eq_true_iff.1 h).elim (plain_met (and_facts (head_facts B W a.1 a.2.1 here hV live header hib on resolved signs sys others w4) (alone_facts B a.1 a.2.1 header sq1))) (hash_met Sv a.2.2.1 u0 rfl)
  have good1 := grows good0 G1
  have en : ∀ {ε : Env}, Good ε → (V.old .b1 2 (aData + vEntries)).val ε = 1 := fun a => acct_word (i := 1) a.1 a.2.1 (by decide) alone
  have t12 : entriesT.val m1 = some false := by
    rw [picked_val f2 (bare_stands st1 [])]; show some ((V.old .b1 2 (aData + vEntries)).val ε1 != 1) = _; rw [en good1]; rfl
  obtain ⟨ε2, m2, G2, r2, st2⟩ := piece_goes T Y f3 (bare_stands st1 []) fun ε G x h => by
    have a := grows good1 G; exact plain_met (check_facts B W a.1 a.2.1 header check) h
  have good2 := grows good1 G2
  -- The root over the exits is the header's.
  obtain ⟨ε3, m3, G3, r3, st3, root⟩ := root_runs (A := A) Sv T Y hK hw (rise_fits hw) F (base (i := 7) good2 (by decide)) good2.2.1 (by omega) (bare_stands st2 []) check.told
  have good3 := grows good2 G3
  have there : ∀ {i o j : Nat}, i < 8 → j < 4 → o + 32 ≤ 10328 → ∃ x, wd g (A i + o + 8 * j) = some x := fun hi hj ho => by
    rw [Nat.add_assoc]; exact W.there B hi (by have : aData + growth = 10328 := rfl; omega)
  have inD : ∀ {o j : Nat}, j < 4 → o + 32 ≤ 443 → ∃ x, wd g (D + o + 8 * j) = some x := fun hj ho => by
    obtain ⟨y, hy⟩ := W.input
    exact load_below F (q := D + 443 + 24) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl (by omega))
  have key : dgOf g (.ofNat (A 7 + bw bVault)) = dgOf g (.ofNat (A 1 + aKey)) :=
    (same_dg F check.ledger fun j hj => inD hj (by decide)).trans (same_dg F header.ledger fun j hj => there (by decide) hj (by decide))
  have sqh : wd g (D + hSeq) = some sq := same_word header.seq sq1
  have num : wAt g (.ofNat (A 7 + bw bSeq)) = wAt g (.ofNat (A 1 + (aData + vSeq))) := by
    rw [wAt_load F (show g.load .b8 (.ofNat (A 7 + bw bSeq)) = some sq from same_word check.seq sqh), wAt_load F (show g.load .b8 (.ofNat (A 1 + (aData + vSeq))) = some sq from sq1)]
  have shown : dgOf m3 (.ofNat zRoot) = dgOf g (.ofNat (D + hExits)) := by rw [root, key, num]; exact of.root.symm
  have pd : wd m3 dataAt = some (.ofNat D) := by
    have := points_ok st3.holds st3.reach u0 rfl f4 (p := dataAt) (r := rData) (o := 0) (List.mem_singleton_self _)
    rwa [show ε3.base rData = D by rw [good3.1]; rfl] at this
  have F3 := st3.holds.flat
  have inD3 : ∀ {o : Nat} {y : UInt64}, wd g (D + o) = some y → D + o < 2 ^ 63 → wd m3 (D + o) = some y := fun hy ho => by
    have Km : Keeps [(heap, 32768)] g m3 := by have := st3.holds.only_heap f4'; rwa [good3.2.1] at this
    exact (Km.wd F (by omega) (off_heap (by omega))).trans hy
  obtain ⟨xt, xt1, xt2⟩ := of.total
  have vt : ∀ {ε : Env}, Good ε → (ck (bw bTotal)).val ε = xt := fun a => by
    obtain ⟨x, x1, x2⟩ := check.told.total
    exact (ow (i := 7) a (by decide) x1).trans (UInt64.toNat_inj.mp (x2.trans xt2.symm))
  have lone : (Kit.ne (at_ zMany) 0).val m3 = some false := by
    have w : wd m3 zMany = some 0 := (st3.holds.hword st3.reach u0 rfl (by decide) (by decide) (of_decide_eq_true fm)).trans (congrArg some (alone_many good3.1 good3.2.1 header sq1).2.2)
    show ((at_ zMany).val m3).bind (fun a => (some 0).map (evalJcc64 .ne a)) = _
    rw [at_val, w]; rfl
  have total : Thru S 1 (must 478 (Kit.eq (at_ zTotal) (w8 ixd hTotal))) m3 m3 := .held (by
    have w : wd m3 zTotal = some xt := (st3.holds.hword st3.reach u0 rfl (by decide) (by decide) (of_decide_eq_true ft)).trans (congrArg some (vt good3))
    show ((at_ zTotal).val m3).bind (fun a => ((E.ld .b8 (SolanaLift.Vault.at_ dataAt) hTotal).val m3).map (evalJcc64 .eq a)) = _
    rw [at_val, w, ld_at pd, off_nat (by decide), ofNat_add, show m3.load .b8 (.ofNat (D + hTotal)) = some xt from inD3 xt1 (by have : hTotal = 365 := rfl; omega)]
    show some (xt == xt) = _; simp)
  have edge : Thrus S 1 ((proved.list.drop 14).take 1) m3 m3 := by
    have one : ∀ j, j < 4 → Thru S 1 (must 479 (Kit.eq (.ld .b8 (lit zRoot) (0 + 8 * j)) (.ld .b8 ixd (hExits + 8 * j)))) m3 m3 := fun j hj => .held (by
      have cz : zRoot = 12884906080 := rfl
      have ch : hExits = 333 := rfl
      obtain ⟨x, hx⟩ := (st3.reach.roomy st3.holds.lay.heap u0 rfl st3.holds.frame.rd).word F3 (p := zRoot + 8 * j) (by omega) (by omega)
      obtain ⟨y, hy⟩ := inD (o := hExits) hj (by decide)
      have hy3 : wd m3 (D + hExits + 8 * j) = some y := by rw [Nat.add_assoc] at hy ⊢; exact inD3 hy (by omega)
      have xy : x = y := by
        have e : wAt m3 (.ofNat zRoot + .ofNat (8 * j)) = wAt g (.ofNat (D + hExits) + .ofNat (8 * j)) := by
          simp only [dgOf, dg4, Dg.mk.injEq] at shown
          obtain ⟨q0, q1, q2, q3⟩ := shown
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> assumption
        rwa [wAt_load F3 (by rw [ofNat_add]; exact hx), wAt_load F (by rw [ofNat_add]; exact hy)] at e
      show (m3.load .b8 (.ofNat zRoot + off (.ofNat (0 + 8 * j)))).bind (fun a => ((E.ld .b8 (SolanaLift.Vault.at_ dataAt) (hExits + 8 * j)).val m3).map (evalJcc64 .eq a)) = _
      rw [ld_at pd, Nat.zero_add, off_nat (by omega), off_nat (by omega), ofNat_add, ofNat_add, show m3.load .b8 (.ofNat (zRoot + 8 * j)) = some x from hx, ← Nat.add_assoc, show m3.load .b8 (.ofNat (D + hExits + 8 * j)) = some y from hy3, xy]
      show some (y == y) = _; simp)
    have root_ : Thru S 1 (same 479 32 (lit zRoot) ixd 0 hExits) m3 m3 := Thru.of_all (ss := [_, _, _, _]) ⟨m3, one 0 (by decide), m3, one 1 (by decide), m3, one 2 (by decide), m3, one 3 (by decide), rfl⟩
    exact ⟨m3, Thru.other lone (Thru.of_all (ss := [_, _]) ⟨m3, total, m3, root_, rfl⟩), rfl⟩
  obtain ⟨ε4, m4, G4, r4, st4⟩ := piece_goes T Y f5 st3 fun ε G x h => by
    have a := grows good3 G; exact plain_met (check_facts B W a.1 a.2.1 header check) h
  have good4 := grows good3 G4
  -- The tip is the vault's.
  obtain ⟨ε5, m5, G5, r5, st5⟩ := piece_goes T Y f6 (bare_stands st4 _) fun ε G x h => by
    have a := grows good4 G
    exact (Bool.or_eq_true_iff.1 h).elim (plain_met (tip_facts a.1 a.2.1 header alone)) (clock_met Sv a.2.2.1 u0 rfl)
  have good5 := grows good4 G5
  -- What is left behind may wait.
  have hs := sum_fits hw
  simp only [sumFits, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  have fitS : sumO.all (·.fits (setU who)) = true := by rcases hw with rfl | rfl <;> decide
  have stE : Stood S ε5 (setU who) setCap (setE who) m5 := bare_stands st5 []
  have taE := stE.tight
  have stL := stE.wrote (stE.holds.forget fitS) []
  generalize hE : setE who = aE at s1 s2 s3 s4 stE taE stL
  have vib : ∀ {ε : Env}, Good ε → (hd hInbox).val ε = ib := fun a => head_word a.1 a.2.1 hib
  obtain ⟨ε6, m6, good6, r6, st6⟩ : ∃ ε' m', Good ε' ∧ Thrus S 1 [text.getD 20 .skip] m5 m' ∧ Stood S ε' (setU who) setCap (aE.loose sumO []) m' := by
    obtain ⟨dn, d1, d2⟩ := hV.made
    by_cases lf : ib.toNat < P.v.deposits.length
    · obtain ⟨rec_, waits⟩ := left lf
      rw [e4] at rec_
      obtain ⟨-, -, -, -, -, sl, -, hsl⟩ := entry_facts B W good5.1 good5.2.1 (by omega) rec_
      have wt := waits _ hsl
      have sl1 : dw g (A (who 4)) dSlot = some sl := by
        obtain ⟨tag, E⟩ := rec_.rec_.says rec_.at_ rec_.own
        obtain ⟨z, z1, z2⟩ := (show EntryRec P ⟨g, A (who 4)⟩ ib.toNat from E).slot
        rw [z2] at hsl; rw [← UInt64.toNat_inj.mp (Option.some.inj hsl)]; exact z1
      obtain ⟨wn, n1, n2⟩ := hV.window
      obtain ⟨ks, k1, k2⟩ := seat.keys
      generalize c5e : decide (wn ≤ 0xffffffffffffffff - sl) = c5
      have u1e := sat_add sl wn
      rw [c5e] at u1e
      generalize u1d : (if c5 = true then sl else 0xffffffffffffffff - wn) + wn = u1 at u1e
      generalize c6e : decide (ks ≤ 0xffffffffffffffff - u1) = c6
      have u2e := sat_add u1 ks
      rw [c6e] at u2e
      have fits := List.all_eq_true.mp (List.all_eq_true.mp s2 c5 (by cases c5 <;> simp)) c6 (by cases c6 <;> simp)
      obtain ⟨ε', m', G, r, st'⟩ := over_goes T Y (a := aE) (s0 := aE.loose sumO []) (ps := [false, c5, c6]) fitS ⟨rfl, rfl, rfl, rfl⟩ taE fits stL fun ε G x h => by
        have a := grows good5 G
        have vs : (was (who 4 + 1) dSlot).val ε = sl := ow a (by omega) sl1
        have vw : (was 2 vWindow).val ε = wn := ow (i := 1) a (by decide) n1
        have vk : (was 2 vKeys).val ε = ks := ow (i := 1) a (by decide) k1
        have vf : (firstV (who 4) c5).val ε = u1 := by
          rw [← u1d]; unfold firstV; cases c5
          · show (0xffffffffffffffff - (was 2 vWindow).val ε) + (was 2 vWindow).val ε = _; rw [vw]; rfl
          · show (was (who 4 + 1) dSlot).val ε + (was 2 vWindow).val ε = _; rw [vw, vs]; rfl
        rcases (Bool.or_eq_true_iff.1 h).imp_left Bool.or_eq_true_iff.1 with (h | h) | h
        · obtain ⟨p1, p2, p3, -, -, -⟩ := entry_facts B W a.1 a.2.1 (by omega) rec_
          refine plain_met (and_facts (and_facts (and_facts (and_facts (and_facts (and_facts (side_fact ?_) (owner_facts W B a.1 a.2.1 (by omega) rec_.own)) (one_holds (ge_fact (b := .lit (.ofNat depositLen)) p1))) (one_holds (eq_fact p2))) (one_holds (eq_fact ?_))) (side_fact ?_)) (side_fact ?_)) h
          · show decide ((hd hInbox).val ε ≥ (was 2 vDeposits).val ε) = false
            rw [vib a, show (was 2 vDeposits).val ε = dn from ow (i := 1) a (by decide) d1]
            exact decide_eq_false fun h => by have := UInt64.le_iff_toNat_le.1 h; omega
          · rw [vib a, p3, UInt64.ofNat_toNat]
          · show decide ((was 2 vWindow).val ε ≤ 0xffffffffffffffff - (was (who 4 + 1) dSlot).val ε) = c5; rw [vw, vs]; exact c5e
          · show decide ((was 2 vKeys).val ε ≤ 0xffffffffffffffff - (firstV (who 4) c5).val ε) = c6; rw [vk, vf]; exact c6e
        · have b4 := base (i := who 4) a (by omega)
          have := ai (who 4) (by omega)
          have cap4 : capOf 443 (who 4 + 1) = 10328 := by rcases w4 with e | e <;> rw [e] <;> rfl
          refine at_met Sv T W B a.1 a.2.1 a.2.2.1 (v := 1) (r := who 4) (q := who 4 + 1) (num := leB 8 (.ofNat ib.toNat)) ⟨by decide, w1, by decide⟩ (by omega) (mem_regionsOf.2 (.inr (.inr (.inr ⟨_, ww.2, ww.1, rfl⟩)))) (by rw [b4]; omega)
            (by rw [cap4]; decide) (by decide) ?_ rec_.at_.2 h
          rw [show ε.at_ (who 4 + 1) (aData + dIndex) = .ofNat (A (who 4) + (aData + dIndex)) by unfold Env.at_; rw [b4], bytes_word, wAt_load F (entry_facts B W a.1 a.2.1 (by omega) rec_).2.2.2.1]
        · refine told_met (fun u m' Fu rd e gv => ?_) h
          have at0 : ε.at_ 0 (clockAt - heap) = .ofNat clockAt := by unfold Env.at_; rw [a.1]; rfl
          have Km := T.tidy sysClock _ [(0, 40)] u 0 m' Fu rfl e
          have rdm : Readable m' (.ofNat clockAt) (size .b8) := by unfold Readable; rw [Km.rd, rd, ← at0]; exact a.2.2.1 0 u0 _ .b8 (by decide)
          have z := load_word Km.flat rdm
          have z' : wordOf (memOf m').byte (.ofNat clockAt) .b8 = nw := UInt64.toNat_inj.mp (by rw [nw1]; exact tells _ ⟨u, m', _, e, z, rfl⟩)
          have t0 := gv 0 0 (clockAt - heap) rfl
          rw [at0, z, Option.getD_some, z', Nat.add_zero] at t0
          refine one_holds (le_fact ?_)
          have vu : (untilV (who 4) c5 c6).val ε = (if c6 = true then u1 else 0xffffffffffffffff - ks) + ks := by
            unfold untilV; cases c6
            · show (0xffffffffffffffff - (was 2 vKeys).val ε) + (was 2 vKeys).val ε = _; rw [vk]; rfl
            · show (firstV (who 4) c5).val ε + (was 2 vKeys).val ε = _; rw [vk, vf]; rfl
          show (ε.gave 8).toNat ≤ _
          have := nw.toNat_lt
          rw [t0, vu, u2e, u1e]; omega
      exact ⟨ε', m', grows good5 G, r, st'⟩
    · obtain ⟨ε', m', G, r, st'⟩ := over_goes T Y (a := aE) (s0 := aE.loose sumO []) (ps := [true]) fitS ⟨rfl, rfl, rfl, rfl⟩ taE s1 stL fun ε G x h => by
        have a := grows good5 G
        refine plain_met (one_holds (ge_fact ?_)) h
        rw [vib a, show (was 2 vDeposits).val ε = dn from ow (i := 1) a (by decide) d1]; omega
      exact ⟨ε', m', grows good5 G, r, st'⟩
  -- What was taken in covers what is paid.
  obtain ⟨ε7, m7, good7, r7, st7⟩ : ∃ ε' m', Good ε' ∧ Thrus S 1 ((text.drop 21).take 5) m6 m' ∧ Stood S ε' (setU who) setCap (aE.loose sumO []) m' := by
    by_cases nn : ib.toNat = P.v.inbox
    · obtain ⟨tk, t1, t2⟩ := hV.taken
      obtain ⟨ε', m', G, r, st'⟩ := over_goes T Y (a := aE) (s0 := aE.loose sumO []) (ps := [false, true]) fitS ⟨rfl, rfl, rfl, rfl⟩ taE s3 st6 fun ε G x h => by
        have a := grows good6 G
        exact plain_met (and_facts (cover_facts a.1 a.2.1 hV header (vt a) xt2 hib (decide_eq_true nn).symm (ow (i := 1) a (by decide) t1) (by rw [t2]; rw [nn] at covers; exact covers) sq1 (by omega))
          (same_facts a.2.1 (none_ nn) (by rw [a.1]; rfl) (by rw [base (i := 1) a (by decide)]))) h
      exact ⟨ε', m', grows good6 G, r, st'⟩
    · have lt : P.v.inbox < ib.toNat := by omega
      obtain ⟨rec_, chain_⟩ := last lt
      obtain ⟨ε', m', G, r, st'⟩ := over_goes T Y (a := aE) (s0 := aE.loose sumO []) (ps := [true, false]) fitS ⟨rfl, rfl, rfl, rfl⟩ taE s4 st6 fun ε G x h => by
        have a := grows good6 G
        obtain ⟨p1, -, -, -, ⟨s, v1, v2⟩, -⟩ := entry_facts B W a.1 a.2.1 (f := 3) (by decide) rec_
        rcases Bool.or_eq_true_iff.1 h with h | h
        · exact plain_met (and_facts (cover_facts a.1 a.2.1 hV header (vt a) xt2 hib (decide_eq_false nn).symm v1 (by rw [v2, show ib.toNat - 1 + 1 = ib.toNat by omega]; exact covers) sq1 (by omega))
            (and_facts (and_facts (one_holds (ge_fact (b := .lit (.ofNat depositLen)) p1)) (owner_facts W B a.1 a.2.1 (i := 3) (by decide) rec_.own)) (same_facts a.2.1 chain_ (by rw [base (i := 3) a (by decide)]) (by rw [a.1]; rfl)))) h
        · refine word_at Sv T W B a.1 a.2.1 a.2.2.1 (w := .word zUntil 8 lastV) trivial (v := 1) (r := 3) ⟨by decide, w1, by decide⟩ (by decide) ?_ h
          have e : lastV.val ε = .ofNat (ib.toNat - 1) := by
            show (hd hInbox).val ε - 1 = _
            rw [vib a]; apply UInt64.toNat_inj.mp
            have := ib.toNat_lt
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), lit_toNat (by omega)]; rfl
          simp only [Third.bytes]; rw [e]; exact rec_.at_.2
      exact ⟨ε', m', grows good6 G, r, st'⟩
  subst hE
  have hl := last_fits hw
  simp only [lastFits, Bool.and_eq_true] at hl
  obtain ⟨⟨l1, l2⟩, l3⟩ := hl
  have tt : totalT.val m7 = some (xt == 0) := by
    rw [picked_val l1 st7]; show some ((ck (bw bTotal)).val ε7 == 0) = _; rw [vt good7]
  -- All of it.
  have all : ∀ {m8 g' : GuestMem}, Thru S 1 (text.getD 26 .skip) m7 m8 → Thrus S 1 (text.drop 27) m8 g' → Thru S 1 settle g g' := fun h8 h9 => by
    obtain ⟨u, x1, x2⟩ := Thrus.cut (a := aloneT.take 4) (b := proved.list.take 13) r2
    obtain ⟨v, y1, y2⟩ := Thrus.cut (a := proved.list.drop 15) (b := aloneT.drop 5) r4
    have pr : Thru S 1 proved u v := Thru.of_list (by
      rw [show proved.list = proved.list.take 13 ++ ([exitsRoot] ++ ((proved.list.drop 14).take 1 ++ proved.list.drop 15)) from rfl]; exact x2.append (Thrus.append ⟨_, r3, rfl⟩ (edge.append y1)))
    have al : Thru S 1 (text.getD 15 .skip) m1 m4 := Thru.other (t := entriesT) t12 (Thru.of_list (s := innerOf (text.getD 15 .skip)) (by
      rw [show (innerOf (text.getD 15 .skip)).list = aloneT.take 4 ++ ([proved] ++ aloneT.drop 5) from rfl]; exact x1.append (Thrus.append ⟨_, pr, rfl⟩ y2)))
    exact Thru.of_heads 37 (by
      rw [show settle.heads 37 = text.take 15 ++ ([text.getD 15 .skip] ++ ((text.drop 16).take 4 ++ ([text.getD 20 .skip] ++ ((text.drop 21).take 5 ++ ([text.getD 26 .skip] ++ text.drop 27))))) from rfl]
      exact r1.append (Thrus.append ⟨_, al, rfl⟩ (r5.append (r6.append (r7.append (Thrus.append ⟨_, h8, rfl⟩ h9))))))
  by_cases none0 : amt (Life.flows es) = 0
  · have z : xt = 0 := UInt64.toNat_inj.mp (by rw [xt2, none0]; rfl)
    obtain ⟨-, g', -, -, r9, -, ends⟩ := end_goes (A := A) T Y hw l2 st7 good7.1 good7.2.1 (by omega) header sq1
    exact ⟨g', all (Thru.held (t := totalT) (by rw [tt, z]; rfl)) r9, ends,
      BatchWritten.of_test xt2 (.inl z)⟩
  · -- The record is made.
    obtain ⟨at_, free, payer, x, hx, has⟩ := make none0
    have z : xt ≠ 0 := fun h => none0 (by rw [← xt2, h]; rfl)
    obtain ⟨lr, lr1⟩ := W.there B (i := 2) (by decide) (o := aLamports) (by decide)
    obtain ⟨cost, hc⟩ : ∃ cost, 304 * perByte rate years = cost := ⟨_, rfl⟩
    rw [show batchCost (perByte rate years) = cost from hc] at has
    generalize h3 : (years != 0x4000000000000000) = c3
    generalize h4 : decide (lr < cost) = c4
    have hm := made_fits hw c3 c4
    simp only [madeFits, Bool.and_eq_true] at hm
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hm
    obtain ⟨ε8, m8, G8, r8, st8⟩ := piece_goes T Y l3 st7 fun _ _ _ h => Bool.noConfusion h
    have good8 := grows good7 G8
    obtain ⟨ε9, m9, G9, ⟨_, r9, e9⟩, st9⟩ := piece_goes T Y k1 (bare_stands st8 _) fun ε G x' hw' => by
      have a := grows good8 G
      have R := a.2.2.1
      have b0 : ε.base 0 = heap := by rw [a.1]; rfl
      have vr : (lam 3).val ε = lr := ow (i := 2) a (by decide) lr1
      have b1 := base (i := 0) a (by decide); have b2 := base (i := 1) a (by decide); have b3 := base (i := 2) a (by decide); have b7 := base (i := 6) a (by decide)
      have a0 := ai 0 (by decide); have a6 := ai 6 (by decide)
      have num_ : bytesAt g (ε.at_ 2 (aData + vSeq)) 8 = leB 8 (.ofNat Bs.length) := by
        rw [show ε.at_ 2 (aData + vSeq) = .ofNat (A 1 + (aData + vSeq)) by unfold Env.at_; rw [b2], bytes_word, wAt_load F (show g.load .b8 (.ofNat (A 1 + (aData + vSeq))) = some sq from sq1), ← sq2, UInt64.ofNat_toNat]
      rcases (Bool.or_eq_true_iff.1 hw').imp_left fun h => (Bool.or_eq_true_iff.1 h).imp_left fun h => (Bool.or_eq_true_iff.1 h).imp_left Bool.or_eq_true_iff.1 with (((h | h) | h) | h) | h
      · refine plain_met (make_facts (fun e => ?_) (ow (i := 0) a (by decide) payer.empty) (acct_word (i := 0) a.1 a.2.1 (by decide) signs) (fun j hj => ow (i := 2) a (by decide) (free.owner j hj)) (ow (i := 2) a (by decide) free.empty)) h
        have e : UInt64.ofNat (ε.base 1 + 0) = .ofNat (ε.base 3 + 0) := e
        have e := congrArg UInt64.toNat e
        rw [b1, b3, lit_toNat (by omega), lit_toNat (by omega)] at e
        exact others 0 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by simpa using e)
      · exact at_met Sv T W B a.1 a.2.1 R (v := 1) (r := 2) (q := 2) (num := leB 8 (.ofNat Bs.length)) ⟨by decide, w1, by decide⟩ (by decide) (um 2 (by decide)) (by rw [b2]; omega) (by decide) (by decide) num_ at_.2 h
      · exact rent_met Rn R u0 rfl h
      · exact rent_facts Rn R u0 rfl b0 h3 h4 vr hc h
      · have kr : dgOf ε.g0 (.ofNat (ε.base 3 + aKey)) = keyOf_ g A 2 := by unfold keyOf_; rw [b3, a.2.1]
        have kv : dgOf ε.g0 (ε.at_ 2 aKey) = keyOf_ g A 1 := by unfold Env.at_ keyOf_; rw [b2, a.2.1]
        have pI : dgOf ε.g0 (ε.at_ rProg 0) = progOf g D 443 := by unfold Env.at_ progOf; rw [a.1, a.2.1]; rfl
        refine make_for_met Py Sv T R a.2.2.2 u0 rfl (z := 7) (um 2 (by decide)) (um 2 (by decide)) up ⟨um 3 (by decide), by decide, by decide⟩ (by decide) (by decide) (by decide) rfl (by decide) (by rw [b2]; omega) (by rw [b2]; omega)
          (by rw [a.1]; show input ≤ D + 443 ∧ D + 443 < 2 ^ 41; omega) (by rw [b3]; omega) (by rw [b1]; omega) pI (by rw [kv, kr, a.2.1, num_]; exact at_.2) (by rw [b7, a.2.1]; exact ⟨by omega, by omega, sys⟩) (by rw [b3, a.2.1]; exact free)
          (by rw [b1, a.2.1]; exact payer) (by rw [b1, a.2.1]; exact signs) (x := x) (y := lr) (by rw [b1, a.2.1]; exact hx) (by rw [b3, a.2.1]; exact lr1) (fun log pay two ok lg => ?_) h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨ri, rfl⟩, rfl⟩ := ok
        have py := pay_told (k := 304) (r := 15) (c3 := c3) h4 vr (cost_told (k := 304) Rn h3 (rent_in Rn R u0 rfl b0 ri lg).1 hc)
        have := cost.toNat_lt
        split at py
        · rename_i z; rw [ite_eq_left z]; have := py.1; have := py.2; omega
        · rename_i z; rw [ite_eq_right z]; exact py
    cases e9
    have good9 := grows good8 G9
    obtain ⟨ε10, m10, G10, r10, st10⟩ := piece_goes T Y k2 (bare_stands st9 []) fun _ _ _ h => Bool.noConfusion h
    have good10 := grows good9 G10
    obtain ⟨ε11, g', e11, -, r11, st11, ends⟩ := end_goes (A := A) T Y hw k3 (bare_stands st10 []) good10.1 good10.2.1 (by omega) header sq1
    have b3 : ε11.base 3 = A 2 := by rw [e11]; exact base (i := 2) good10 (by decide)
    have at3 : ∀ o, ε11.at_ 3 o = .ofNat (A 2 + o) := fun o => by unfold Env.at_; rw [b3]
    have name := st11.holds.word st11.reach (w := .b8) (r := 3) (o := aData) (um 3 (by decide)) (by decide) (by decide) (of_decide_eq_true k4)
    have long := st11.holds.word st11.reach (w := .b8) (r := 3) (o := aLen) (um 3 (by decide)) (by decide) (by decide) (of_decide_eq_true k5)
    rw [at3] at name long
    obtain ⟨u, y1, y2⟩ := Thrus.cut (a := leavesT.take 1) (b := madeS.list.take 5) r8
    have md : Thru S 1 madeS u m9 := Thru.of_list (by rw [show madeS.list = madeS.list.take 5 ++ [.call 4] from rfl]; exact y2.append ⟨_, r9, rfl⟩)
    refine ⟨g', all (Thru.other (t := totalT) (by rw [tt, beq_eq_false_iff_ne.2 z]) (Thru.of_list (s := innerOf (text.getD 26 .skip)) (by
      rw [show (innerOf (text.getD 26 .skip)).list = leavesT.take 1 ++ ([madeS] ++ leavesT.drop 2) from rfl]; exact y1.append (Thrus.append ⟨_, md, rfl⟩ r10)))) r11, ends, BatchWritten.of_test xt2 (.inr ⟨z, name, long⟩)⟩
end
#assert_std_axioms exits_pay_iff BatchWritten.of_test BatchWritten.of_paying tooth_paying_batch_wrong_tag tooth_paying_batch_wrong_length settle_accepted
end Settle
end SolanaLift.Vault
