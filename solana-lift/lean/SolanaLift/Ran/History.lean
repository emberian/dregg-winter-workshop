-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.ReturnData
import SolanaLift.Ran.Run
import SolanaLift.Ran.Told
import SolanaLift.Ran.World
import SolanaLift.Ran.SystemRequests

/-!
# What happened on Solana, and what of it is taken for granted

`History` is a list of transactions of the specification, `Svm.runInstructions` each, with whatever became of the accounts between them, from the day that the program was deployed; and the runs of the program that there were in them, the
last first. `Event.past` is such a run as the vault's proofs have it.

A run is a run on the older account layout, of the emitted file (`Fair`). What `Fair` and `History` ask is what no program's text says: what is in the program's account, what the runtime keeps of every table, what the token programs do, who
signs, and what was certified.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.Kit SolanaLift.Vault.Crossing SolanaLift.Vault.Life
open SolanaLift.Refine (idxOf)

set_option autoImplicit false

/-! ## A run, as the vault's proofs have it -/

/-- A run of the program, and the accounts that the chain had where its transaction does not name them. -/
structure Event where
  bank : Svm.Pubkey → Svm.Account
  course : Course

namespace Course
variable (c : Course)
def clock : Svm.ClockSysvar := c.env.sysvars.clock.getD ⟨0, 0, 0, 0, 0⟩
def rent : Svm.RentSysvar := c.env.sysvars.rent.getD {}
/-- The runtime that the run had, as a function of what the program showed it. -/
noncomputable def runtime : Vault.Runtime := fun k =>
  if k = returnDataKey then c.returned else runtimeOf c.clock c.rent c.recorded k

theorem runtime_other {k : UInt32} (ne : k ≠ returnDataKey) :
    c.runtime k = runtimeOf c.clock c.rent c.recorded k := by simp [runtime, ne]

/-- The additional call has its own return buffer. On every call covered by
`Tidy'` the runtime is unchanged. -/
theorem tidy : Tidy' c.runtime := by
  have t := runtime_tidy (clock := c.clock) (rent := c.rent) (inv := c.recorded)
  refine ⟨?_, ?_, t.slides, t.compares, t.points⟩
  · intro k vs l g r g' F out h
    rw [runtime_other c (k := k) (by rintro rfl; cases out)] at h
    exact t.tidy _ _ _ _ _ _ F out h
  · intro k a b n g r g' key F h
    have ne : k ≠ returnDataKey := by rcases key with rfl | rfl <;> decide
    rw [runtime_other c ne] at h
    exact t.moves _ _ _ _ _ _ _ key F h

/-- Where the header of the instruction's account `i` is. -/
def placeOf (i : Nat) : Nat := (c.sr.metas.getD i default).vmKeyAddr - 8
/-- The program left the memory `g`: the accounts that it was given are there, and the others where they were. -/
noncomputable def leaves (W : World) (g : Sbpf.GuestMem) : World := fun d =>
  open Classical in if h : ∃ i, i < c.instr.accounts.size ∧ c.table.keys[idxOf c.instr i]? = some (keyOfDg d) then ⟨g, c.placeOf h.choose⟩ else W d
end Course

/-- The accounts before and after, the slot, the runtime and the input. -/
noncomputable def Event.past (x : Event) : Past_ where
  before := worldOf (look x.course.table x.bank)
  after := x.course.leaves (worldOf (look x.course.table x.bank)) (guest x.course.out.vm.mem)
  slot := x.course.clock.slot
  runtime := x.course.runtime
  input := guest x.course.start.mem

/-- The runtime on any day, of which the addresses are asked. It derives the same ones always. -/
noncomputable def anyDay : Vault.Runtime := runtimeOf ⟨0, 0, 0, 0, 0⟩ {} fun _ _ => none

/-! ## What is taken for granted of a run -/

/-- **The specification's loader reads the emitted file as the vault's proofs do**: the same instructions, slot by slot, no more read-only data than fits, and no call but of the functions that `runtimeOf` has. This is a computation on the file, which the emitter does. -/
def Alike (f : Svm.FeatureSet) (out : Assembled) : Bool :=
  match Svm.Elf.load (Svm.Elf.configFor f false) out.elf with
  | .ok l => Refine.progRelB out.prog (l.toProgram f) && wholeB out.prog (l.toProgram f) && decide (out.prog.entryPc = 0) && decide ((l.image.extract 0 l.rodataSz).size + 8 ≤ 2 ^ 32) &&
      out.prog.insns.all fun | some (.callSyscall k) => k == sysInvoke || k == returnDataKey || plainKeys.contains k | _ => true
  | .error _ => false

section
variable (out : Assembled) (Q : Asked) (I : Svm.Pubkey) (Vs : Dg → Prop)

/-- An address of one of the vaults, or of one of their records. -/
def Ours (k : Svm.Pubkey) : Prop := ¬ Nowhere anyDay Q (dgK I) Vs (dgK k)

/-- **What is said of a run by others than the runtime**, in the words of the vault's proofs: `made`, that an account which it made at the address of a record has that record's name, for an address is the hash of a name; `asked`, that `Q`
has what its input opens; and `certified`, that a header which was certified for a vault without a step ledger is of some exits. -/
structure Words (r : Past_) : Prop where
  made : ∀ {m u : Sbpf.GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks r.runtime r.input m → Began r.input m c A L D l → Leaves_ r.runtime m u → ∀ i, i < c → (Acc.mk m (A i)).nobodys → (Acc.mk u (A i)).own (dgK I) → ∀ V, Vs V →
    ∀ {t : Kind} {n : Nat}, At anyDay Q (dgK I) V t n (keyOf_ m A i) → (Acc.mk u (A i)).w 0 = some (Kit.word t.tag)
  asked : ∀ {m : Sbpf.GuestMem}, Walks r.runtime r.input m → ∀ o p y, input ≤ o → o < 2 ^ 41 → input ≤ p → wd m p = some y → ∀ b ∈ openBlocks m o y.toNat, Q b.1 b.2
  certified : ∀ {m : Sbpf.GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks r.runtime r.input m → Began r.input m c A L D l → (at_ tagAt).val m = some (.ofNat Settle.opSettle) → Settle.HeaderSays keccak m c A D
  /-- `Vs` has every vault that there is. -/
  begun : ∀ d, IsVault (r.after d) (dgK I) → Vs d

/-- **What is taken for granted of a run of the program.** -/
structure Fair (x : Event) : Prop where
  /-- The accounts are one copied buffer. -/
  vas : x.course.env.features.active .virtual_address_space_adjustments = false
  /-- **The program's account holds the emitted file**, for what the loader made of it is what it makes of that. -/
  file : Svm.Elf.load (Svm.Elf.configFor x.course.env.features false) out.elf = .ok x.course.rp.loaded
  alike : Alike x.course.env.features out = true
  /-- What the runtime keeps of every table. -/
  clean : x.course.Clean
  heap : 32768 ≤ x.course.env.heapSize
  short : x.course.sr.buffer.size + 8 ≤ 2 ^ 32
  /-- The chain has its clock and its rent, and a byte costs something. -/
  clock : x.course.env.sysvars.clock = some x.course.clock ∧ x.course.clock.slot < 2 ^ 64
  rent : x.course.env.sysvars.rent = some x.course.rent ∧ UInt64.ofNat x.course.rent.lamportsPerByteYear ≠ 0 ∧ (UInt64.ofNat x.course.rent.lamportsPerByteYear).toNat ≤ 2 ^ 32
  /-- The external token programs keep account headers and return the same memory for a repeated request. -/
  tokens : x.course.Tokens
  tokenSteady : x.course.TokenSteady
  /-- Check CPI destinations and the inputs that the System program will see. -/
  preflight : x.course.preflight = true
  /-- When a course reads the transaction's return data twice with identical
  arguments and guest memory, it sees the same length and bytes. -/
  returns : x.course.ReturnsStable
  /-- How it invokes them: no address in its input was written over, no instruction is empty, and what it gives to be written is no program. -/
  careful : x.course.Careful
  /-- **Nobody signs for the address of a vault or a record.** -/
  signs : ∀ (j : Nat) (a : Svm.InstrAccount) (k : Svm.Pubkey), x.course.instr.accounts[j]? = some a → a.isSigner = true → x.course.table.keys[a.indexInTxn]? = some k → ¬ Ours Q I Vs k
  /-- The account of the instructions is the runtime's afterwards too. -/
  told : ∀ (i : Nat) (a : Svm.Account), x.course.table.keys[i]? = some Svm.Pubkey.sysvarInstructions → x.course.done.txn.accounts[i]? = some a → a.owner ≠ I
  words : Words Q I Vs x.past

/-- **What happened on Solana since the program `I` was deployed**: the runs of the program, the last first, the slot, and what account is at each address. -/
inductive History : List Event → Nat → (Svm.Pubkey → Svm.Account) → Prop where
  /-- The day it was deployed: it owned no account, and nobody had one at an address of its vaults' records. -/
  | deployed {B : Svm.Pubkey → Svm.Account} (now : Nat) (fit : Fit B) (none_ : ∀ k, (B k).owner ≠ I)
      (free : ∀ V, Vs V → ∀ (t : Kind) (n : Nat) k, At anyDay Q (dgK I) V t n (dgK k) → (B k).owner = Svm.Pubkey.systemProgram) : History [] now B
  /-- The entire transaction went through. The instruction budget covers the
  whole message, including instructions that do not run the vault. -/
  | transaction {xs : List Event} {clock : Nat} {B : Svm.Pubkey → Svm.Account} (was : History xs clock B) {env : Svm.ExecEnv} {tx : Svm.Txn} {writable : Array Bool} {t : Svm.TxnCtx}
      {cu : Nat} {fuel : {n : Nat // tx.instrs.size ≤ n}} {now : Nat} {l : List Course}
      (on : clock ≤ now) (slot : ∀ c ∈ l, c.clock.slot = now)
      (listed : ∀ (i : Nat) (k : Svm.Pubkey), t.keys[i]? = some k → t.accounts[i]? = some (B k)) (native : Svm.SystemNative t) (loader : Svm.Pubkey.nativeLoader ∉ t.keys)
      (went : (Svm.runInstructions env tx writable t cu 0 fuel).status = .ok ()) (log : LogAll I (Ours Q I Vs) env tx writable t cu 0 fuel l) (fair : ∀ c ∈ l, Fair out Q I Vs ⟨B, c⟩)
      (fit : Fit (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B)) (told : (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B Svm.Pubkey.sysvarInstructions).owner ≠ I) :
      History (l.reverse.map (⟨B, ·⟩) ++ xs) now (look (Svm.runInstructions env tx writable t cu 0 fuel).txn B)
  /-- Between transactions: fees are taken and paid, sysvars are written, accounts without lamports are gone. -/
  | between {xs : List Event} {clock now : Nat} {B B' : Svm.Pubkey → Svm.Account} (was : History xs clock B) (on : clock ≤ now) (fit : Fit B') (aside : ∀ k, Aside I (Ours Q I Vs) k (B k) (B' k))
      (told : (B' Svm.Pubkey.sysvarInstructions).owner ≠ I) : History xs now B'
end

#assert_std_axioms History.transaction
end SolanaLift.Ran
