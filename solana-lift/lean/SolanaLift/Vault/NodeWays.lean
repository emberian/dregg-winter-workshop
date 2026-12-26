-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeProgram
import SolanaLift.Vault.Inline
import SolanaLift.Vault.Legs
import SolanaLift.Vault.Once
import SolanaLift.Vault.VaultFields

/-!
# The node's vault program, run on symbols

For each of its instructions a `Way`: the accounts that it may write, how its loops and branches are run once (`Join`), and what is asked of the states that it comes to (`Way.ok`): of every vault among those
accounts the fields as `fieldsOk` says, and of the instruction whose vault it is and who signs. `NodeKept` has the runs, which the kernel checks, and what they say of the memory.

The program's functions that `SolanaLift.Vault.statements` does not have at the same number are written out first (`written`, `Stm.inl`).
-/

namespace SolanaLift.Vault.Node
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Crossing (sf shell xMark sOwner sData accountF key marked exitRootF xTo xNode xNeed)

set_option autoImplicit false

/-! ## The text -/

/-- The functions that both programs have at the same number: the hash, the making of an account, the queue's clock, and those that open a record of the ledger. -/
def sharedFns : List Nat := [1, 2, 3, 4, 7, 8, 9, 11]
theorem shares : Shares sharedFns.contains Node.statements Vault.statements := shares_of (by decide +kernel)

/-- A handler with the others written out. -/
def written (h : Stm) : Stm := (h.inl sharedFns.contains Node.statements 6).getD .skip

theorem written_ok {S : Runtime} {h : Stm} (some_ : (h.inl sharedFns.contains Node.statements 6).isSome = true) {n d : Nat} {g g' : GuestMem} (r : h.eval S Node.statements n d g = .ok g') :
    (written h).eval S Vault.statements n d g = .ok g' := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 some_
  unfold written
  rw [e]; exact inl_ok shares n 6 h e (Nat.le_refl _) r

/-! ## The fields -/

def four (o : Nat) : List Nat := [o, o + 8, o + 16, o + 24]
/-- What a vault is opened with and nothing changes: whose it is, its mint and bonds, the trampoline, the times, the name of what its proofs are of. -/
def terms : List Nat := four Life.vAuthority ++ four Life.vNamespace ++ four Life.vMint ++ four Life.vBond ++ four vTrampoline ++
  [Life.vLease, Life.vGenesis, Life.vSlotLen, Life.vMinBond, Life.vUnbond, vWindow, vWindSlots] ++ four vExecution ++ [vKeys, vGap]
/-- What a settlement alone writes: the ledger's state, the batches' number and name, the entries that they took in, and the lamports taken and owed. -/
def ledger : List Nat := four vState ++ four vLastBatch ++ [vSeq, vInbox] ++ four vInboxChain ++ [vTaken, vExited]

/-- The instructions that make an entry of the crossing queue, and those that write the input log. -/
def entering : List Nat := [Life.opDeposit, Tokens.opSend, Life.opPost]
def logging : List Nat := [Stakers.opAnchor, SealedQueue.opSeal]

def was (r o : Nat) : V := .old .b8 r (aData + o)
def now_ (r o : Nat) (t : Trail) : Option V := Sym.look .b8 r (aData + o) t.at_.sym.cells
def same_ (r o : Nat) (t : Trail) : Bool := now_ r o t = some (was r o)
/-- The state has found this. -/
def found_ (op : JmpCond) (a b : V) (t : Trail) : Bool := follows t.at_.sym.facts ⟨op, a, b, true⟩

/-- The check in region `k` is the program's, finished and compared with what it was told, of the next batch of the vault in region `r`, from its state; and the vault has what it says. -/
def provedBy (k r : Nat) (t : Trail) : Bool :=
  let c (o : Nat) : V := .old .b8 k o
  let d (o : Nat) : V := .old .b8 rData o
  (List.range 4).all (fun j => found_ .eq (c (aOwner + 8 * j)) (.old .b8 rProg (8 * j)) t && found_ .eq (c (Settle.bw Settle.bVault + 8 * j)) (d (Settle.hInstance + 8 * j)) t && found_ .eq (d (Settle.hInstance + 8 * j)) (.old .b8 r (aKey + 8 * j)) t &&
    found_ .eq (c (Settle.bw Settle.bPre + 8 * j)) (was r (vState + 8 * j)) t && found_ .eq (c (Settle.bw Settle.bPost + 8 * j)) (d (Settle.hPost + 8 * j)) t && now_ r (vState + 8 * j) t = some (d (Settle.hPost + 8 * j))) &&
  found_ .eq (c (Settle.cw 0)) (.lit Settle.checkTag) t && found_ .eq (c (Settle.cw Settle.kPhase)) (.lit (.ofNat Settle.kSettled)) t && found_ .eq (c (Settle.bw Settle.bSeq)) (was r vSeq) t &&
  found_ .le (was r vSeq) (d Settle.hSeq) t && found_ .ne (d Settle.hSeq) (.lit 0xffffffffffffffff) t && now_ r vSeq t = some (.bin .add (d Settle.hSeq) (.lit 1)) &&
  now_ r vExited t = some (.bin .add (was r vExited) (c (Settle.bw Settle.bTotal))) && found_ .le (c (Settle.bw Settle.bTotal)) (.bin .sub (.lit 0xffffffffffffffff) (was r vExited)) t &&
  match now_ r vTaken t with
  | some x => found_ .le (.bin .add (was r vExited) (c (Settle.bw Settle.bTotal))) x t
  | none => false

/-- What became of the vault in region `r`, in a run of the instruction `op`, whose check is in region `k` if it has one. -/
def fieldsOk (op k r : Nat) (t : Trail) : Bool :=
  terms.all (same_ r · t) &&
  (same_ r vDeposits t || (entering.contains op && now_ r vDeposits t = some (.bin .add (was r vDeposits) (.lit 1)))) &&
  (same_ r vLogSeq t || (logging.contains op && now_ r vLogSeq t = some (.bin .add (was r vLogSeq) (.lit 1)) && found_ .ne (was r vLogSeq) (.lit 0xffffffffffffffff) t)) &&
  (same_ r vConsumedLogSeq t || (op == Settle.opSettle && match now_ r vConsumedLogSeq t with
    | some x => found_ .le (was r vConsumedLogSeq) x t && found_ .le x (was r vLogSeq) t
    | none => false)) &&
  (same_ r vSettled t || (op == Settle.opSettle && match now_ r vSettled t with
    | some x => found_ .le (was r vSettled) x t
    | none => false)) &&
  (ledger.all (same_ r · t) || (op == Settle.opSettle && provedBy k r t))

/-- The account in region `r` was made a vault, on terms that say when it ends and what its proofs are of. -/
def bornOk (op r : Nat) (t : Trail) : Bool :=
  let d (o : Nat) : V := .old .b8 rData o
  op == Life.opOpen && now_ r vWindSlots t = some (d Life.iWind) && found_ .ne (d Life.iWind) (.lit 0) t &&
  (List.range 4).all (fun j => now_ r (vExecution + 8 * j) t = some (d (Life.iExecution + 8 * j))) &&
  decide (((List.range 4).map fun j => (⟨.ne, d (Life.iExecution + 8 * j), .lit 0, true⟩ : Fact)) ∈ t.at_.sym.facts)

/-! ## A way through an instruction -/

/-- An instruction, the accounts that it is run with, how, and pairs of them that it asks first to be two; where its vault is; and whose signatures it asks for itself. -/
structure Way where
  op : Nat
  handler : Stm
  accounts : List Nat
  joins : (Nat → Nat) → List Join
  apart : List (Nat × Nat) := []
  vault : Option Nat
  signers : List Nat := []
  /-- Accounts that the handler knows by an address that it derives, and asks no name of. Of these nothing is said. -/
  derived : List Nat := []

def Way.ok (w : Way) (who : Nat → Nat) (t : Trail) : Bool :=
  Ending.good w.accounts who (fun r t => w.derived.any (who · + 1 == r) || fieldsOk w.op (who 7 + 1) r t) (bornOk w.op) t &&
  (match w.vault with
    | some v => (wasVault (who v + 1)).all (· ∈ t.at_.sym.facts)
    | none => true) &&
  w.signers.all fun i => ([⟨.ne, .old .b1 (who i + 1) aSigner, .lit 0, true⟩] : List Fact) ∈ t.at_.sym.facts

/-- The ways in which its accounts can be the same, but for those that it refuses first. -/
def Way.shapes_ (w : Way) : List (List Nat) :=
  if w.apart.isEmpty then shapes w.accounts.length else shapesBut (w.apart.map fun p => (w.accounts.idxOf p.1, w.accounts.idxOf p.2)) w.accounts.length
/-- It is run in some of them. A state that cannot be is not asked. -/
def Way.runsIn (w : Way) (ls : List (List Nat)) : Bool := sweepsIn ls w.accounts w.joins (written w.handler) 9000 fun who t => w.ok who t || never t.at_.sym.facts
/-- And in every one. -/
def Way.runs (w : Way) : Bool := w.runsIn w.shapes_

/-- The statements that the run of it goes through. -/
def Way.row (w : Way) : List Stm := (written w.handler).flat
/-- What a run in the way `l` comes to after `k` of them. -/
def Way.Comes (w : Way) (l : List Nat) (k : Nat) (mid : List Trail) : Prop :=
  ∀ {S : Runtime} {ε₀ : Env} {g : GuestMem}, Tidy' S → SystemDoes S → Ground ε₀ (regionsOf w.accounts (whoAt w.accounts l)) →
    Comes_ S (regionsOf w.accounts (whoAt w.accounts l)) ε₀ g [] [⟨⟨begins w.accounts (whoAt w.accounts l), [], []⟩, []⟩] → Comes_ S (regionsOf w.accounts (whoAt w.accounts l)) ε₀ g (w.row.take k) mid
def Way.start (w : Way) (l : List Nat) : List Trail := [⟨⟨begins w.accounts (whoAt w.accounts l), [], []⟩, []⟩]

theorem Way.starts (w : Way) (l : List Nat) : w.Comes l 0 (w.start l) := fun _ _ _ h => h
/-- **The next `n` of them.** The regions `U`, the joins `J` and the statements `p` are written out, for the kernel would work them out again at every step. -/
theorem Way.Comes.more {w : Way} {l : List Nat} {k : Nat} {mid mid' : List Trail} {U : List Nat} {J : List Join} {p : List Stm} (h : w.Comes l k mid) (n : Nat) (eU : regionsOf w.accounts (whoAt w.accounts l) = U)
    (eJ : w.joins (whoAt w.accounts l) = J) (ep : (w.row.drop k).take n = p) (e : goOn U J p mid = some mid') : w.Comes l (k + n) mid' := fun T Y gd z => by
  subst eU eJ ep
  rw [List.take_add]; exact Comes_.more T Y gd (h T Y gd z) e

/-- **In this way it ends as it is asked**: run at once, or in legs. -/
def Way.Ends (w : Way) (l : List Nat) : Prop := w.runsIn [l] = true ∨ ∃ k mid, w.row.length ≤ k ∧ w.Comes l k mid ∧ mid.all (w.ok (whoAt w.accounts l)) = true

theorem Way.ends {w : Way} (h : w.runs = true) : ∀ l ∈ w.shapes_, w.Ends l := fun l hl => .inl (by
  have := List.all_eq_true.mp h l hl
  unfold Way.runsIn sweepsIn
  rw [List.all_cons, List.all_nil, Bool.and_true]; exact this)
theorem Way.ends_leg {w : Way} {l : List Nat} {k : Nat} {mid : List Trail} (h : w.Comes l k mid) (n : (decide (w.row.length ≤ k) && mid.all (w.ok (whoAt w.accounts l))) = true) : w.Ends l := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at n; exact .inr ⟨k, mid, n.1, h, n.2⟩

/-! ## How each is run -/

/-- Of an entry's data and its link in the chain no more than that they are written. -/
def linkJ : List Join := [
  { stm := compress fPermute (lit eData) (lit eBack) (lit eWhat), outs := heapSpan (.ofNat lanes) 448 ++ heapSpan (.ofNat eData) 32 },
  { stm := link (lit eChain) (at_ eVault + lit (aData + vChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData), outs := heapSpan (.ofNat slices) 192 ++ heapSpan (.ofNat names) 32 ++ heapSpan (.ofNat eChain) 32 },
  { stm := link (lit eChain) (at_ eVault + lit (aData + vInputsChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData), outs := heapSpan (.ofNat slices) 192 ++ heapSpan (.ofNat names) 32 ++ heapSpan (.ofNat eChain) 32 }]

/-- The branches of a statement and of its loops, but for checks and for those within another. -/
def tops : Stm → List Stm
  | .seq a b => tops a ++ tops b
  | .unless t s => if (Stm.unless t s).asks.isSome then [] else [.unless t s]
  | .loop s _ => tops s
  | _ => []
def once (h : Stm) : List Join := heapJ [written h]
/-- Loops whose counter has a name, by which places are found. -/
def counted_ (kept : Bool) (x : Nat) (h : Stm) : List Join := (written h).loops.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups, names := [(0, x - heap)], kept }

section
open Stakers

def staker_ (r : Nat) : Span := ⟨r, sf 8, some (stakerLen - 8)⟩
def tables_ (r : Nat) : List Span := [⟨r, sf vEpochs, some 168⟩, ⟨r, sf vConvicted, some 32⟩]
/-- A division leaves a word that a place may be counted by, so it has a name. -/
def epochsJ : List Join := counted_ false kQuot quotF ++ (heapJ [quotF]).filter fun j => !quotF.loops.contains j.stm
/-- Whether the ledger has begun is not forgotten. -/
def ofEpochs : List Stm := (written nEpochsF).turns.filter fun s => !quotF.turns.contains s
/-- What a stake is moved by, of the vault in region `v` and the stake in region `k`. -/
def movesJ (v k : Nat) (h : Stm) (also : List Join := []) : List Join :=
  epochsJ ++ also ++ onceJ [staker_ k] [standing] ++ onceJ (tables_ v) [rawEnter 0 0] ++ (once h).filter fun j => !ofEpochs.contains j.stm
/-- Those branches of a handler that write some words of an account. -/
def joining (accounts : List Span) (p : Test → Bool) (h : Stm) : List Join := ((written h).turns.eraseDups.filter fun
  | .unless t _ => p t
  | _ => false).map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ accounts }
/-- What was signed is noted at one of two places. -/
def heardJ : List Join := [{ stm := .loop heard (Kit.lt (at_ SealedQueue.wI) (at_ SealedQueue.wCount)), outs := heapSpan (.ofNat kSaid) 32 ++ (heard.heapOuts 3).eraseDups, names := [(0, SealedQueue.wI - heap)] }]

def bondWay : Way := { op := opBond, handler := bond, accounts := [0, 1, 2, 3, 4, 5, 7, 9], apart := nodeBondApart, vault := some 1, signers := [0], joins := fun who =>
  (movesJ (who 1 + 1) (who 2 + 1) bond).filter fun j => match j.stm with
    -- Whether the staker is new is not forgotten.
    | .unless t _ => t.a != at_ kNew && t.a != other32 rec_ pid aOwner 0
    | _ => true }
def unbondWay : Way := { op := opUnbond, handler := unbond, accounts := [0, 1, 2, 3], apart := nodeUnbondApart, vault := some 1, signers := [0], joins := fun who => movesJ (who 1 + 1) (who 2 + 1) unbond }
def releaseWay : Way := { op := opRelease, handler := release, accounts := [0, 1, 2, 3, 4], apart := nodeReleaseApart, vault := some 1, joins := fun who => movesJ (who 1 + 1) (who 2 + 1) release }
def slashWay : Way := { op := opSlash, handler := slash, accounts := [0, 1, 2, 3, 4, 5], apart := nodeSlashApart, vault := some 0, joins := fun who =>
  (movesJ (who 0 + 1) (who 1 + 1) slash <| (heardJ ++ joining (tables_ (who 0 + 1)) (fun t => t.op = .lt && t.a = at_ kN) slash ++ joining [staker_ (who 1 + 1)] (fun t => t = Kit.eq (at_ kNext) 0) slash)) }
def shareWay : Way := { op := opShare, handler := share, accounts := [0, 1, 3, 4, 5, 6], apart := nodeShareApart, vault := some 0, joins := fun who =>
  (movesJ (who 0 + 1) (who 1 + 1) share <| (joining [staker_ (who 1 + 1)] (fun t => t = Kit.le (at_ kUntil) (w8 rec_ (sf sRelease))) share)) }
def anchorWay : Way := { op := opAnchor, handler := anchor, accounts := [0, 1, 2], vault := some 1, joins := fun _ => linkJ ++ epochsJ ++ once anchor }
end

section
open Life

def openWay : Way := { op := opOpen, handler := open_, accounts := [0, 1], vault := none, joins := fun _ => [] }
def depositWay : Way := { op := opDeposit, handler := deposit, accounts := [0, 1, 2], vault := some 1, joins := fun _ => linkJ }
def postWay : Way := { op := opPost, handler := post, accounts := [0, 1, 2], vault := some 1, joins := fun _ => linkJ ++ once post }
def sealWay : Way := { op := SealedQueue.opSeal, handler := seal_, accounts := [0, 1, 2], vault := some 1, joins := fun _ => linkJ ++
  ((written seal_).loops.map fun s => { stm := s, outs := heapSpan (.ofNat SealedQueue.qI) 8 ++ heapSpan (.ofNat SealedQueue.qKeys) 512, names := [(0, SealedQueue.qI - heap)], kept := true }) }
def freezeWay : Way := { op := opFreeze, handler := freeze, accounts := [0], vault := some 0, joins := fun _ => [] }
def reclaimWay : Way := { op := opReclaim, handler := reclaim, accounts := [0, 1, 2, 3], vault := some 0, joins := fun _ => [] }
def closeWay : Way := { op := opDepositClose, handler := depositClose, accounts := [0, 1, 2], vault := some 0, joins := fun _ => [] }
def claimWay : Way := { op := opClaim, handler := claim, accounts := [0, 1, 2, 3], vault := some 0, joins := fun _ =>
  -- On which side the other node is, and whether the exit is for who settled, is not followed.
  ((tops exitRootF).map fun s => ({ stm := s, outs := heapSpan (.ofNat slices) 192 } : Join)) ++
    ((exitPaid.flatMap tops).filter (·.heapOnly 3)).map fun s => { stm := s, outs := heapSpan (.ofNat cKeyAt) 32 ++ heapSpan (.ofNat xTo) 8 ++ heapSpan (.ofNat names) 32 ++ heapSpan (.ofNat slices) 192 ++ heapSpan (.ofNat xNode) 32 } }
def readWay : Way := { op := Calls.opRead, handler := Calls.read, accounts := [0], vault := some 0, joins := fun _ => once Calls.read ++ heapJ [accountF] }
def fetchWay : Way := { op := Tokens.opFetch, handler := Tokens.fetch, accounts := [0, 1, 2, 3, 4], apart := Tokens.fetchApart, vault := some 3, joins := fun _ => [] }
def sendWay : Way := { op := Tokens.opSend, handler := Tokens.send, accounts := [0, 1, 2, 3, 4, 5, 7, 8], apart := Tokens.sendApart, vault := some 4, signers := [1], joins := fun _ => linkJ ++ (
  { stm := marked (at_ xMark) (shell + lit (sf sOwner)) (shell + lit (sf sData)) (w8 shell aLen - lit sData), outs := heapSpan (.ofNat lanes) 520, names := (List.range 4).map fun j => (0, lanes - heap + 8 * j) } :: (once Tokens.send).filter fun j => match j.stm with
    -- Whether the mint's reserve is there is not forgotten, nor whose it is, nor which of the token programs it is.
    | .unless _ (.st _ (.lit p) _ _) => p != .ofNat xNeed && p != .ofNat Tokens.yWhich
    | .unless t _ => t.a != at_ xNeed
    | _ => true) }
/-- Out of a frozen vault, for an account of the ledger that is one of Solana's. -/
def leaveWay : Way := { op := opEscape, handler := Life.escape, accounts := [0, 1, 2, 3], vault := some 1, derived := [2], joins := fun _ => heapJ [accountF] }
end

section
open Settle

def closeCheckWay : Way := { op := opCheckClose, handler := checkClose, accounts := [0, 1], vault := none, signers := [0], joins := fun _ => [] }
def flowsWay : Way := { op := opFlows, handler := flows, accounts := [0, 1, 2], vault := some 1, signers := [0], joins := fun who =>
  let fresh := heapSpan (.ofNat slices) 192 ++ heapSpan (.ofNat names) 32
  (flows.loops.take 1 ++ tops flow).map (fun s => ({ stm := s, outs := fresh ++ heapSpan (.ofNat lanes) 448 ++ heapSpan (.ofNat yI) 24 ++ heapSpan (.ofNat yFound) 168 ++ [⟨who 2 + 1, cw 1, some (8 * (checkWords - 1))⟩] } : Join)) ++
  (flows.loops.drop 1).map fun s => { stm := s, outs := fresh ++ heapSpan (.ofNat yI) 8 ++ heapSpan (.ofNat yFound) 40, names := [(0, yI - heap)] } }
def checkSettleWay : Way := { op := opCheckSettle, handler := Node.checkSettle, accounts := [0, 1, 2], vault := some 1, signers := [0], joins := fun _ => once Node.checkSettle }
def takeWay : Way := { op := opTakeCheck, handler := takeCheckOrDecider, accounts := [0, 2], vault := none, signers := [0], joins := fun _ => heapJ [Settle.take] }
def settleWay : Way := { op := opSettle, handler := Node.settle, accounts := [0, 1, 2, 7], vault := some 1, signers := [0], joins := fun who =>
  (history.loops.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ [⟨who 1 + 1, aData + vEntries + 1, some 8192⟩], names := [(0, yI - heap)] }) ++ heapJ [rolled, exitsRoot, waitTests] }
end

end SolanaLift.Vault.Node
