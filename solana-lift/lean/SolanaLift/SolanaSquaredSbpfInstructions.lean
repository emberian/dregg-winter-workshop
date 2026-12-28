-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReceipt
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import Svm.Spec.Txn.Wire
import Svm.Spec.Txn.Execute

/-!
# One signed message, several sparse calls

This is the direct signer path. An authenticated vault post needs a different
authorization and claim domain. The transaction loop below follows the ledger's
per-instruction meter. `Svm.runInstructions` shares one meter across the transaction. It returns
raw account images before the ledger's end-of-message rent and closing checks.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Instructions

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChipletSound (Clash zeroD)
open PanZk.Zkvm.SbpfSparseSound (sparseBlocks)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Dg D50 headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (compToH programNameSpec)

set_option autoImplicit false

variable {env : ExecEnv} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

/-- A directory pinned by the caller, and the actual sparse call in its heap. -/
structure Opened (env : ExecEnv) (H : Comp) (mem : Heap) (sponge : SpongeRel)
    (directory : Dg → Option D50) where
  program : DeployedSparse env
  call : Call
  receipt : Receipt H mem sponge call
  known : directory program.key = some (program.name H)
  named : headD50 (programNameSpec receipt.img) = program.name H
  empty : call.tape = []

variable {directory : Dg → Option D50}

def Opened.broken (r : Opened env H mem sponge directory) : Prop :=
  r.program.NameClash H r.receipt.img ∨
  Clash (compToH H) sponge (sparseBlocks (r.program.statement r.call) (compToH H) zeroD)

/-- Every occurrence uses its message index and the privileges at that index.
Repeated positions remain repeated in the serialized input. -/
def info (tx : Txn) (ix : CompiledInstr) : InstrInfo :=
  tx.instrInfo (tx.staticKeys.mapIdx fun i _ => tx.isWritableInMessage i) ix

/-- A fresh invocation on the preceding raw images, including the trace up to
this instruction. The fragment excludes the instructions sysvar. -/
def enter (tx : Txn) (i : Nat) (a : Array Account) (ix : CompiledInstr) :=
  let prior := tx.instrs.extract 0 i
  let ctx : TxnCtx := {
    keys := tx.staticKeys, accounts := a
    trace := prior.map fun x => { instr := info tx x, stackHeight := 1 }
    txnInstrData := tx.instrs.map (·.data) }
  (ctx.beginTopLevel (info tx ix) i).push (info tx ix)

/-- Only successful, balanced calls yield a successor. -/
def finish (o : InstrOutcome) : Option (Array Account × Nat) :=
  match o.result, o.txn.pop with
  | .ok (), (t, .ok ()) => some (t.accounts, 200000 - o.cu)
  | _, _ => none

def one (tx : Txn) (i : Nat) (a : Array Account) (ix : CompiledInstr)
    (d : DeployedSparse env) : Option (Array Account × Nat) :=
  match enter tx i a ix with
  | .error _ => none
  | .ok t => finish (bpfExecute (executeInstrN 1 env) env t (info tx ix) 200000
      ⟨d.rc.loaded, d.rc.loaded.toProgram env.features⟩ false)

/-- Neither missing nor surplus programs can terminate a successful walk. -/
def run (tx : Txn) : Nat → Array Account → List CompiledInstr → List (DeployedSparse env) →
    Option (Array Account × Nat)
  | _, a, [], [] => some (a, 0)
  | i, a, x :: xs, d :: ds =>
    match one tx i a x d with
    | none => none
    | some (b, u) => (run tx (i + 1) b xs ds).map fun (z, v) => (z, u + v)
  | _, _, _, _ => none

variable {tx : Txn} {msg : ByteArray} {i pos : Nat} {a b z : Array Account}
  {ix : CompiledInstr} {r : Opened env H mem sponge directory}

/-- The receiver supplies entry bytes and a successful readback of the
dictionary. There is no execution premise about the interpreter. -/
structure Step (tx : Txn) (i : Nat) (a : Array Account) (ix : CompiledInstr)
    (r : Opened env H mem sponge directory) (b : Array Account) : Prop where
  checked : ∃ t sr, enter tx i a ix = .ok t ∧
    Entry r.program r.call t (info tx ix) ∧
    SerializedEntry r.program t (info tx ix) sr ∧
    finish (outcome r.program r.call t (info tx ix) sr.preLens) = some (b, r.call.cu.toNat)

set_option maxHeartbeats 800000 in
theorem Step.sound (hs : IsComp H Q sponge) (s : Step tx i a ix r b) :
    r.call.cu.toNat ≤ 200000 ∧
    (one tx i a ix r.program = some (b, r.call.cu.toNat) ∨ r.broken) := by
  obtain ⟨t, sr, push, e, ser, read⟩ := s.checked
  refine ⟨e.units, ?_⟩
  rcases r.receipt.proves r.program hs r.named with pf | bad
  · obtain ⟨sr', ser', exe⟩ := e.executes r.empty pf
    have same := Except.ok.inj (ser'.ok.symm.trans ser.ok)
    subst sr'
    left
    unfold one
    rw [push]
    exact (congrArg finish exe).trans read
  · exact .inr bad

/-- Two simultaneous checks of order: consume the transaction's instruction
list and decode each instruction at the previous byte cursor. End at EOF. -/
inductive Checks (tx : Txn) (msg : ByteArray) : Nat → Nat → Array Account →
    List CompiledInstr → List (Opened env H mem sponge directory) → Array Account → Nat → Prop
  | done {i : Nat} {a : Array Account} : Checks tx msg i msg.size a [] [] a 0
  | next {i pos stop : Nat} {a b z : Array Account}
      {x : CompiledInstr} {xs : List CompiledInstr}
      {r : Opened env H mem sponge directory} {rs : List (Opened env H mem sponge directory)}
      {u : Nat} :
      Svm.Wire.instr.dec ⟨msg, pos⟩ = some (x, ⟨msg, stop⟩) →
      pos < stop → x.accounts.size < 128 → x.data.size < 16384 →
      Step tx i a x r b → Checks tx msg (i + 1) stop b xs rs z u →
      Checks tx msg i pos a (x :: xs) (r :: rs) z (r.call.cu.toNat + u)

variable {xs : List CompiledInstr} {rs : List (Opened env H mem sponge directory)} {u : Nat}

theorem Checks.sound (hs : IsComp H Q sponge) (h : Checks tx msg i pos a xs rs z u) :
    rs.length = xs.length ∧ u ≤ 200000 * xs.length ∧
    (run tx i a xs (rs.map (·.program)) = some (z, u) ∨ ∃ q ∈ rs, q.broken) := by
  induction h with
  | done => exact ⟨rfl, Nat.zero_le _, .inl (by rw [List.map_nil, run])⟩
  | @next i pos stop a b z x xs r rs u _ _ _ _ s _ ih =>
    obtain ⟨len, bound, tail⟩ := ih
    obtain ⟨limit, head⟩ := s.sound hs
    refine ⟨by simp only [List.length_cons, len], by rw [List.length_cons]; omega, ?_⟩
    rcases head with good | bad
    · rcases tail with ok | ⟨q, memq, bad⟩
      · left
        rw [List.map_cons, run, good]
        simp only [ok, Option.map_some]
      · exact .inr ⟨q, List.mem_cons_of_mem _ memq, bad⟩
    · exact .inr ⟨r, List.mem_cons_self, bad⟩

def table (tx : Txn) (a : Array Account) : TxnCtx := { keys := tx.staticKeys, accounts := a }

def paid (tx : Txn) (a : Array Account) (payer : Account) : TxnCtx :=
  (table tx a).setAccount 0 { payer with lamports := payer.lamports - lamportsPerSignature }

variable {raw : ByteArray} {v : Svm.Wire.VerifiedTxn raw} {payer : Account}

/-- A verified packet fixes the canonical bytes, including lifetime and
instruction count. The first program index follows the one-byte count.
The caller supplies the instance's 24-byte lifetime prefix. -/
structure Signed (v : Svm.Wire.VerifiedTxn raw) (life : ByteArray) (a : Array Account)
    (payer : Account) (rs : List (Opened env H mem sponge directory))
    (z : Array Account) (u : Nat) : Prop where
  legacy : v.txn.format = .legacy
  signer : v.txn.numSignatures = 1
  writable : v.txn.numReadonlySigned = 0
  lifetime : v.txn.recentBlockhash.extract 0 24 = life
  distinct : v.txn.staticKeys.toList.Nodup
  noSysvar : Pubkey.sysvarInstructions ∉ v.txn.staticKeys.toList
  ordinary : ∀ x ∈ v.txn.instrs.toList, ∀ k, v.txn.staticKeys[x.programIdx]? = some k →
    k ≠ Pubkey.computeBudgetProgram ∧ k ∉ precompiles
  size : a.size = v.txn.staticKeys.size
  wallet : a[0]? = some payer
  owner : payer.owner = Pubkey.systemProgram
  empty : payer.data.size = 0
  plain : payer.executable = false
  funds : lamportsPerSignature ≤ payer.lamports
  fee : v.txn.signatureFee = lamportsPerSignature
  count : 1 ≤ v.txn.instrs.size ∧ v.txn.instrs.size ≤ 8
  calls : Checks v.txn v.message 0 (37 + 32 * v.txn.staticKeys.size)
    (paid v.txn a payer).accounts v.txn.instrs.toList rs z u

/-- One signature over the entire message, one debit, and the exact final
images and total CU of the runtime walk, or a clash in a supplied receipt. -/
theorem Signed.sound {life : ByteArray} (hs : IsComp H Q sponge) (h : Signed v life a payer rs z u) :
    (∃ sig k, v.signatures[0]? = some sig ∧ v.txn.staticKeys[0]? = some k ∧
      Svm.Wire.verifySignature v.message sig k.bytes = true) ∧
    FeeCharged (table v.txn a) (paid v.txn a payer) 0 5000 ∧
    (1 ≤ v.txn.instrs.size ∧ v.txn.instrs.size ≤ 8) ∧
    rs.length = v.txn.instrs.size ∧ u ≤ 200000 * v.txn.instrs.size ∧
    (run v.txn 0 (paid v.txn a payer).accounts v.txn.instrs.toList (rs.map (·.program)) =
      some (z, u) ∨ ∃ q ∈ rs, q.broken) := by
  have auth := v.signer_verified (i := 0) (by simp [Txn.isSigner, h.signer])
  have orig : (table v.txn a).accounts[0]? = some payer := h.wallet
  have changeAt := SolanaLift.Refine.setAccount_get { payer with lamports := payer.lamports - 5000 } orig
  obtain ⟨len, bound, result⟩ := h.calls.sound hs
  rw [Array.length_toList] at len bound
  refine ⟨auth, ⟨⟨payer, orig, h.funds, ?_⟩, ?_⟩, h.count, len, bound, result⟩
  · exact (changeAt 0).trans (if_pos rfl)
  · intro j ne
    exact (changeAt j).trans (if_neg (Ne.symm ne))

/-- Even a successful first instruction gives no successful prefix of the
pair on a failed second call. This makes no claim about a refund. -/
theorem failed_second {x y : CompiledInstr} {d e : DeployedSparse env}
    (first : one tx 0 a x d = some (b, u)) (second : one tx 1 b y e = none) :
    run tx 0 a [x, y] [d, e] = none := by
  simp only [run, first, Nat.zero_add, second, Option.map_none]

/-- A failed walk with these programs rules out an accepted success witness
for this message, unless one of its receipt checks has a clash. -/
theorem Signed.failure {life : ByteArray} (hs : IsComp H Q sponge) (h : Signed v life a payer rs z u)
    (failed : run v.txn 0 (paid v.txn a payer).accounts v.txn.instrs.toList
      (rs.map (·.program)) = none) : ∃ q ∈ rs, q.broken := by
  obtain ⟨_, _, _, _, _, ok | bad⟩ := h.sound hs
  · rw [failed] at ok
    cases ok
  · exact bad

#assert_std_axioms Step.sound Checks.sound Signed.sound failed_second Signed.failure

end SolanaLift.SolanaSquared.SbpfGeneral.Instructions
