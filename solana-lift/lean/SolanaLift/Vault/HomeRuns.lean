-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Homes
import SolanaLift.Vault.Lands

/-!
# The way home of an account, on symbols

`Crossing.escape` in eight parts, each run (`sweep`) from the words that the one before it leaves: the head, up to how far down the account is; the account's record in the vault's own state; an instance
down, and another; whose the account is and its bytes, of which nothing is needed; the record that it was paid; the count of what left each instance; and the lamports. What each part says is decided here (`*_runs`), and
read in `Home`.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

/-! ## The text -/

def headN : Nat := 27
def headS : List Stm := escape.list.take 27
def prepS : List Stm := (escape.list.drop 27).take 8
/-- Whose it is, its bytes, and that its digest is the one that was seen. -/
def ownerS : List Stm := (escape.list.drop 37).take 14
def drawS : List Stm := escape.list.drop 54
theorem escape_text : escape.list = headS ++ (prepS ++ ([.unless (Kit.lt (at_ zDepth) 1) (down 0), .unless (Kit.lt (at_ zDepth) 2) (down 1)] ++ (ownerS ++
    ([leavePlace (key + lit aKey), .unless (Kit.lt (at_ zDepth) 1) (port 0), .unless (Kit.lt (at_ zDepth) 2) (port 1)] ++ drawS)))) := by decide +kernel

/-! ## Pieces that are run by themselves -/

def sp (p n : Nat) : Span := ⟨0, p - heap, some n⟩
def openedS : List Span := openedW.map fun x => sp x.1 x.2
def nm (l : List Nat) : List (Nat × Nat) := l.map fun p => (0, p - heap)
def broughtJ (told : Bool) : Join := { stm := brought, outs := [sp xBytes 8, sp xLen 8, sp xNeed 8, sp xAt 8, sp xLeft 8], names := nm [xBytes, xLen], told }
def accountJ : List Join := { stm := accountF, outs := openedS } :: accountF.loops.map fun s => { stm := s, outs := openedS }
def seesJ : Join := { stm := sees, outs := openedS ++ [sp zX 32, sp zLamports 8], names := nm [xAt, xLeft, zLamports], told := true }
/-- Where the data go on; the first word of the instance's address or name, and what is held for it; the state; and the rest of the address. -/
def instNames (i : Nat) : List Nat := [xAt, xLeft, zBelow + 48 * i, zBelow + 48 * i + 32, zState, zState + 8, zState + 16, zState + 24, zBelow + 48 * i + 8, zBelow + 48 * i + 16, zBelow + 48 * i + 24]
def instJ (i : Nat) : Join :=
  { stm := inst i, outs := openedS ++ [sp (zBelow + 48 * i) 40, sp zState 32, sp zPort 8], names := nm (instNames i), told := true }
def tookJ : Join := { stm := took, outs := [sp xAt 8, sp xLeft 8, sp zInbox 8], names := nm [xAt, xLeft, zInbox], told := true }
def markJ (mark owner bytes len : E) : Join := { stm := marked mark owner bytes len, outs := [sp lanes 520] }
def rentsJ : List Join := rent.branches.map fun s => { stm := s, outs := [sp perByteAt 8] }
def homeJ : List Join := accountJ ++ [seesJ, instJ 0, instJ 1, tookJ, broughtJ false, markJ (at_ zMark) (lit belowAt) (at_ zGone) 96, markJ (at_ zMark) (at_ xOwner) (at_ xBytes) (at_ xLen)]
/-! ## What is asked of the last states -/

/-- Who carries it may be the account that comes home. -/
def keyToo (i : Nat) : Nat := if i = 3 then 0 else i

/-- The word at `p` of the heap. -/
def lookH (p : Nat) (cs : List Cell) : Option V := Sym.look .b8 0 (p - heap) cs
def heapV (p : Nat) : V := .old .b8 0 (p - heap)
def inRoom (p : Nat) : Bool := decide (heap ≤ p ∧ p + 8 ≤ heap + 32768)
def says (ws : List (Nat × V)) (cs : List Cell) : Bool := ws.all fun x => inRoom x.1 && lookH x.1 cs = some x.2
def still_ (ps : List Nat) (cs : List Cell) : Bool := says (ps.map fun p => (p, heapV p)) cs

/-- Where the accounts are. -/
def noteWs (who : Nat → Nat) : List (Nat × V) :=
  [(xLander, .ptr 1 0), (xVault, .ptr 2 0), (xRecord, .ptr 3 0), (xKey, .ptr (who 3 + 1) 0), (xShell, .ptr 5 0), (dataAt, .ptr rData 0), (idAt, .ptr rProg 0)]
/-- Words that every part leaves: the table's places for the instances' records, and the text of the instruction's tag. -/
def tableAt : List Nat := [table + 56, table + 64]
def zWords : List Nat := [zState, zState + 8, zState + 16, zState + 24]

def partRuns (U : List Nat) (J : List Join) (ws : List (Nat × V)) (ss : List Stm) (ok : Trail → Bool) : Bool := match sweep U J 4000 ⟨⟨words ws, [], ss⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || ok o
  | none => false

def Ks5 : List Nat := [0, 1, 2, 3, 4]

/-- The head: the vault is frozen, where the opening begins is one past the first of the bytes that were told of, and the account is two instances down at most. -/
def headSays (who : Nat → Nat) (o : Trail) : Bool :=
  let cs := o.at_.sym.cells
  cs.all Cell.inHeap && says (noteWs who) cs && still_ tableAt cs && tagFree o.at_ && [⟨.eq, .old .b1 2 (aData + vFrozen), .lit 1, true⟩] ∈ o.at_.sym.facts &&
  match o.evs with
  | [e] => e.act = .piece brought && e.notes = nm [xBytes, xLen] && lookH xAt e.cells = some (.ptr rData 1) && lookH xFrom e.cells = some (heapV (table + 48)) && inRoom xFrom && inRoom xAt &&
      lookH xAt cs = some (.bin .add (.new e.given) (.lit 1)) &&
      (match lookH zDepth cs with | some v => [⟨.le, v, .lit 2, true⟩] ∈ o.at_.sym.facts && [⟨.le, .bin .add v (.lit 7), heapV countAt, true⟩] ∈ o.at_.sym.facts | none => false)
  | _ => false
def headRuns (who : Nat → Nat) : Bool := match sweep (regionsOf Ks5 who) [broughtJ true] 4000 ⟨⟨begins Ks5 who, [], headS⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || headSays who o
  | none => false

/-- The vault's own state is open, and the account's record in it was seen. -/
def prepSays (who : Nat → Nat) (o : Trail) : Bool :=
  let cs := o.at_.sym.cells
  cs.all Cell.inHeap && says (noteWs who) cs && still_ (zDepth :: tableAt) cs && tagFree o.at_ &&
  match o.evs with
  | [e] => e.cells.all Cell.inHeap && e.act = .piece sees && e.notes = nm [xAt, xLeft, zLamports] && still_ [xAt] e.cells && says ((zInbox, was 2 vInbox) :: (zLamports, .lit 0) :: (xKey, .ptr (who 3 + 1) 0) ::
        (List.range 4).map fun j => (zState + 8 * j, was 2 (vState + 8 * j))) e.cells &&
      says ([(xAt, .new e.given), (zLamports, .new (e.given + 2)), (zBelow + 40, .lit 0), (zBelow + 88, .lit 0)] ++ zWords.map (fun p => (p, was 2 (vState + (p - zState)))) ++ [(zInbox, was 2 vInbox)]) cs
  | _ => false

/-- Of the first instance on the way its address, and what is held for it. -/
def belowAt_ : List Nat := [zBelow, zBelow + 8, zBelow + 16, zBelow + 24, zBelow + 32]

/-- Instance `i` was gone into, and the account was seen there. -/
def downSays (who : Nat → Nat) (i : Nat) (o : Trail) : Bool :=
  let cs := o.at_.sym.cells
  cs.all Cell.inHeap && says (noteWs who) cs && still_ (zDepth :: tableAt) cs && tagFree o.at_ &&
  match o.evs with
  | [e, t, c, _, _] =>
    c.cells.all Cell.inHeap && t.cells.all Cell.inHeap && e.cells.all Cell.inHeap && c.act = .piece (inst i) && c.notes = nm (instNames i) && says [(xAt, .bin .add (heapV xAt) (.lit 96)), (idAt, .ptr rProg 0)] c.cells &&
      still_ (zInbox :: (table + 56) :: zWords) c.cells &&
    t.act = .piece took && t.notes = nm [xAt, xLeft, zInbox] && says [(xAt, .new c.given)] t.cells &&
    e.act = .piece sees && e.notes = nm [xAt, xLeft, zLamports] && says ([(xAt, .new t.given), (zInbox, .new (t.given + 2)), (xKey, .ptr (who 3 + 1) 0), (zLamports, heapV zLamports)] ++
        (List.range 4).map fun j => (zState + 8 * j, .new (c.given + (4 + j)))) e.cells &&
    says ([(xAt, .new e.given), (zLamports, .new (e.given + 2)), (zInbox, .new (t.given + 2)), (zBelow + 48 * i, .new (c.given + 2)), (zBelow + 48 * i + 32, .new (c.given + 3)), (zBelow + 48 * i + 8, .new (c.given + 8)), (zBelow + 48 * i + 16, .new (c.given + 9)), (zBelow + 48 * i + 24, .new (c.given + 10))] ++
      ((List.range (i + 1)).map fun j => (zBelow + 48 * j + 40, .bin .add (heapV (zBelow + 48 * j + 40)) (.bin .sub (.new (e.given + 2)) (heapV zLamports)))) ++
      (List.range 4).map fun j => (zState + 8 * j, .new (c.given + (4 + j)))) cs &&
    (if i = 0 then still_ [zBelow + 88] cs else still_ belowAt_ cs)
  | _ => false

/-- What is known when the bytes were found to be the account's. -/
def counted_ : List Nat := [zDepth, zLamports] ++ belowAt_ ++ [zBelow + 40, zBelow + 80, zBelow + 88]
def ownerSays (who : Nat → Nat) (o : Trail) : Bool := let cs := o.at_.sym.cells; cs.all Cell.inHeap && says (noteWs who) cs && still_ (counted_ ++ tableAt) cs && tagFree o.at_

theorem head_runs : headRuns id = true ∧ headRuns keyToo = true := by decide +kernel
theorem prep_runs : partRuns (regionsOf Ks5 id) homeJ (noteWs id) prepS (prepSays id) = true ∧ partRuns (regionsOf Ks5 keyToo) homeJ (noteWs keyToo) prepS (prepSays keyToo) = true := by decide +kernel
theorem down_runs_0 : partRuns (regionsOf Ks5 id) homeJ (noteWs id) [down 0] (downSays id 0) = true ∧ partRuns (regionsOf Ks5 keyToo) homeJ (noteWs keyToo) [down 0] (downSays keyToo 0) = true := by decide +kernel
theorem down_runs_1 : partRuns (regionsOf Ks5 id) homeJ (noteWs id) [down 1] (downSays id 1) = true ∧ partRuns (regionsOf Ks5 keyToo) homeJ (noteWs keyToo) [down 1] (downSays keyToo 1) = true := by decide +kernel
theorem owner_runs : partRuns (regionsOf Ks5 id) homeJ (noteWs id) ownerS (ownerSays id) = true ∧ partRuns (regionsOf Ks5 keyToo) homeJ (noteWs keyToo) ownerS (ownerSays keyToo) = true := by decide +kernel

/-! ## The records -/

/-- Only the heap was written, the account in place `r` from its owner on, and the lamports of who pays for it. -/
def onlyAt (r : Nat) (cs : List Cell) : Bool := cs.all fun c => c.inHeap || match c with
  | .word w q o _ => (q == r && decide (40 ≤ o ∧ o + size w ≤ 10328)) || (q == 1 && decide (o = aLamports ∧ size w = 8))
  | .gone q o n => (q == r && decide (40 ≤ o ∧ o + n ≤ 10328)) || (q == 1 && decide (o = aLamports ∧ n = 8))
  | .tail _ _ => false

/-- The runtime was asked for the address of `name`, the vault and the 32 bytes at `p`. -/
def seeded (cs : List Cell) (name : String) (p : V) : Bool :=
  says [(nameAt 0, .lit (word name)), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, p), (slices + 40, .lit 32), (idAt, .ptr rProg 0)] cs

/-- Where those bytes are in the heap they are as they were: at `zBelow`, the address of the first instance. -/
def keyHeld (p : V) (cs : List Cell) : Bool := p != .lit (.ofNat zBelow) || still_ [zBelow, zBelow + 8, zBelow + 16, zBelow + 24] cs

/-- The account in place `r` is this program's, at the address of those seeds, and its header is as it was; or it was made there, of `len` bytes, where nobody's was. -/
def thereSays_ (r : Nat) (name : String) (p : V) (o : Trail) : Bool :=
  let xr (j : Nat) : V := .bin .xor (.old .b8 r (aOwner + 8 * j)) (.old .b8 rProg (8 * j))
  [⟨.ne, .bin .or (.bin .or (xr 0) (xr 1)) (.bin .or (xr 2) (xr 3)), .lit 0, false⟩] ∈ o.at_.sym.facts &&
  o.at_.log.any fun c => c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
    c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) && seeded c.cells name p && keyHeld p c.cells &&
    (List.range 4).all fun j => [⟨.eq, .old .b8 r (aKey + 8 * j), .new (c.given + j), true⟩] ∈ o.at_.sym.facts
def madeSays (r : Nat) (name : String) (p : V) (len : Nat) (o : Trail) : Bool :=
  o.evs.any fun e => e.act = .create 1 r 3 len && e.cells.all Cell.inHeap && seeded e.cells name p && keyHeld p e.cells

/-- The record that the account in place `who 3` was paid: it was made here. -/
def placeSays (who : Nat → Nat) (o : Trail) : Bool :=
  let cs := o.at_.sym.cells
  onlyAt 3 cs && says (noteWs who) cs && still_ (counted_ ++ tableAt) cs && tagFree o.at_ && madeSays 3 "SSQESCAP" (.ptr (who 3 + 1) aKey) 8 o

def Ks0 : List Nat := [0, 1, 2, 3]
theorem place_runs : partRuns (regionsOf Ks0 id) [] (noteWs id) [leavePlace (key + lit aKey)] (placeSays id) = true ∧ partRuns (regionsOf Ks0 keyToo) [] (noteWs keyToo) [leavePlace (key + lit aKey)] (placeSays keyToo) = true := by decide +kernel

/-- What leaves the first instance is within what is held for it, with all that left it before. -/
def portWs (who : Nat → Nat) (i : Nat) : List (Nat × V) := (table + 56 + 8 * i, .ptr (8 + i) 0) :: noteWs who
def paidSays (r : Nat) (o : Trail) : Bool := [⟨.le, .bin .add (.old .b8 r wPaid) (heapV (zBelow + 40)), heapV (zBelow + 32), true⟩] ∈ o.at_.sym.facts && [⟨.le, .old .b8 r wPaid, .bin .sub most (heapV (zBelow + 40)), true⟩] ∈ o.at_.sym.facts
def portSays (who : Nat → Nat) (i : Nat) (o : Trail) : Bool :=
  let cs := o.at_.sym.cells
  onlyAt (8 + i) cs && says (noteWs who) cs && still_ (counted_ ++ (if i = 0 then [table + 64] else [])) cs && tagFree o.at_ &&
  (i != 0 || [⟨.le, heapV (zBelow + 40), heapV (zBelow + 32), true⟩] ∈ o.at_.sym.facts && (madeSays 8 "SSQWENT1" (.lit (.ofNat zBelow)) 64 o || thereSays_ 8 "SSQWENT1" (.lit (.ofNat zBelow)) o && paidSays 8 o))
theorem port_runs_0 : partRuns (regionsOf [0, 1, 7] id) [] (portWs id 0) [port 0] (portSays id 0) = true ∧ partRuns (regionsOf [0, 1, 7] id) [] (portWs keyToo 0) [port 0] (portSays keyToo 0) = true := by decide +kernel
theorem port_runs_1 : partRuns (regionsOf [0, 1, 8] id) [] (portWs id 1) [port 1] (portSays id 1) = true ∧ partRuns (regionsOf [0, 1, 8] id) [] (portWs keyToo 1) [port 1] (portSays keyToo 1) = true := by decide +kernel

/-! ## The lamports -/

def Ks4 : List Nat := [0, 1, 3, 4]
def drawnSays (o : Trail) : Bool :=
  let l (p : Nat) (v : V) : Bool := Sym.look .b8 2 p o.at_.sym.cells = some v
  let n := heapV zLamports
  keeps o.at_.sym 2 (fields.erase vEscaped) && Sym.look .b1 2 (aData + vFrozen) o.at_.sym.cells = some (.old .b1 2 (aData + vFrozen)) && l (aData + vEscaped) (.bin .add (was 2 vEscaped) n) && l aLamports (.bin .sub (lam 2) n) &&
  tagFree o.at_ && [⟨.le, was 2 vExited, was 2 vTaken, true⟩, ⟨.le, n, .bin .sub most (was 2 vEscaped), true⟩, ⟨.le, .bin .add (was 2 vEscaped) n, .bin .sub (was 2 vTaken) (was 2 vExited), true⟩, ⟨.le, n, lam 2, true⟩].all
    fun f : Fact => [f] ∈ o.at_.sym.facts
theorem draw_runs : partRuns (regionsOf Ks4 id) rentsJ (noteWs id) drawS drawnSays = true ∧ partRuns (regionsOf Ks4 keyToo) rentsJ (noteWs keyToo) drawS drawnSays = true := by decide +kernel

end SolanaLift.Vault.Crossing
