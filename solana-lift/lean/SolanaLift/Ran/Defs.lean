-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Transaction
import SolanaLift.Ran.Memory
import SolanaLift.Vault.OneRuntime

/-!
# What is shown of a run: the words that its parts share

An account of the specification beside one of the vault's proofs (`ShowsA`), a run of the emitted program on the specification's machine (`Course`), and what its invocations answered (`Answered`).

`Life` asks for a runtime that is a function of what a program shows it: its registers and its memory. The specification's is more: an invocation sees the whole transaction. `recorded` is that function for one run, of what
the invocations of this run left; that it is one is `Steady`, that the same question had the same answer.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-! ## Accounts -/

/-- The word number `j` of 32 bytes. -/
def wordAt (b : ByteArray) (j : Nat) : UInt64 := Svm.loadLE64 b (8 * j) 8
/-- An address as four words. -/
def dgK (k : Svm.Pubkey) : Dg := dg4 (wordAt k.bytes)

/-- **The account `x` of a memory is the account `a` of the specification**: its owner, its lamports, its length and its bytes. -/
structure ShowsA (x : Acc) (a : Svm.Account) : Prop where
  owner : ∀ j, j < 4 → x.hw (aOwner + 8 * j) = some (wordAt a.owner.bytes j)
  lamports : ∃ z, x.hw aLamports = some z ∧ z.toNat = a.lamports
  len : ∃ z, x.hw aLen = some z ∧ z.toNat = a.data.size
  data : ∀ o, o < a.data.size → (memOf x.g).byte (.ofNat (x.a + (aData + o))) = a.data.get! o ∧ (memOf x.g).rd (.ofNat (x.a + (aData + o)))

/-- What the transaction's table has at an address, or what there is on the chain when it does not name it. -/
def look (T : Svm.TxnCtx) (B : Svm.Pubkey → Svm.Account) (k : Svm.Pubkey) : Svm.Account :=
  match T.keys.findIdx? (· = k) with
  | some i => (T.accounts[i]?).getD (B k)
  | none => B k

/-! ## A run -/

/-- What the program put in the first registers for a function of the runtime. -/
def argsOf (s : Svm.VmState) (n : Nat) : List UInt64 := (List.range n).map fun i => s.reg[i + 1]?.getD 0

/-- **A run of a program for an instruction**: the program as it was loaded, the runtime that there was, with `n` more instructions that may be on the stack, the table when the instruction was pushed, the units left, and the
input that was laid out. -/
structure Course where
  env : Svm.ExecEnv
  n : Nat
  table : Svm.TxnCtx
  instr : Svm.InstrInfo
  cu : Nat
  rp : Svm.ReadyProgram
  sr : Svm.Serialized

namespace Course
variable (c : Course)

/-- The runtime behind the program's calls. -/
def handler : Svm.SyscallHandler Svm.InvokeCtx := Svm.syscallHandler c.env.features c.rp.program.memCfg (Svm.executeInstrN c.n c.env)
/-- The machine at the program's entry, and what the calls see at first. -/
def start : Svm.VmState := startVm c.env c.table c.instr (c.cu - Svm.heapCost c.env.heapSize) c.rp c.sr
def ctx : Svm.InvokeCtx := startCtx c.env c.table c.instr c.sr
/-- How the machine ends. -/
def out : Svm.Outcome Svm.InvokeCtx := Svm.run c.rp.program c.handler c.start c.ctx
/-- The run comes to this call, in this state. -/
def Comes (key : UInt32) (s : Svm.VmState) (e : Svm.InvokeCtx) : Prop :=
  Meets c.rp.program c.handler (fun k t x => k = key ∧ t = s ∧ x = e) (c.start.cu + 1) c.start c.ctx

/-- **In this run an invocation asked with the registers `vs` in the memory `g` came back, and left `g'`.** -/
def Answered (vs : List UInt64) (g g' : Sbpf.GuestMem) : Prop :=
  ∃ s e s' e', c.Comes sysInvoke s e ∧ vs = argsOf s 5 ∧ g = guest s.mem ∧ c.handler sysInvoke s e = ⟨.ok (), s', e'⟩ ∧ g' = guest s'.mem

/-- What the invocations of this run answered. -/
noncomputable def recorded : List UInt64 → Sbpf.GuestMem → Option (UInt64 × Sbpf.GuestMem) := fun vs g =>
  open Classical in if h : ∃ g', c.Answered vs g g' then some (0, h.choose) else none

/-- **The same question had the same answer** in this run: two invocations with the same registers in the same memory left the same memory. A program that is invoked is given nothing but accounts whose lamports, owner and
bytes the runtime takes from the caller's memory, and what does not change while the caller runs. -/
def Steady : Prop := ∀ vs g g₁ g₂, c.Answered vs g g₁ → c.Answered vs g g₂ → g₁ = g₂

theorem recorded_is (h : c.Steady) {vs : List UInt64} {g g' : Sbpf.GuestMem} (a : c.Answered vs g g') : c.recorded vs g = some (0, g') := by
  unfold recorded
  rw [dif_pos ⟨g', a⟩]
  exact congrArg (fun x => some (0, x)) (h _ _ _ _ (Exists.choose_spec (⟨g', a⟩ : ∃ g', c.Answered vs g g')) a)

theorem recorded_some {vs : List UInt64} {g g' : Sbpf.GuestMem} {r : UInt64} (h : c.recorded vs g = some (r, g')) : r = 0 ∧ c.Answered vs g g' := by
  unfold recorded at h
  split at h
  · rename_i a; cases h; exact ⟨rfl, Exists.choose_spec a⟩
  · cases h

/-- **What a course is of**: the older layout, in which the accounts are one copied buffer; a program of the present loader, of a version without gaps in its stack, whose instruction was laid out; and a heap that a transaction
may ask for. -/
structure Older : Prop where
  vas : c.env.features.active .virtual_address_space_adjustments = false
  lower : Lower c.rp.program.memCfg
  program : c.rp.program = c.rp.loaded.toProgram c.env.features
  ro : (c.rp.loaded.image.extract 0 c.rp.loaded.rodataSz).size + 8 ≤ 2 ^ 32
  laid : Svm.serializeParameters (.ofFeatures c.env.features) c.table c.instr false = .ok c.sr
  short : c.sr.buffer.size + 8 ≤ 2 ^ 32
  heap : 32768 ≤ c.env.heapSize ∧ c.env.heapSize ≤ Svm.heapMax
/-- **What is so of the table and of the instruction** when a run begins: each address is there once and has its account, a byte can name each, no account is larger than an account may be, the System program is the runtime's
own, and the instruction, whose program is another, is on top of the stack. And it may not write the sysvar of the instructions: a transaction has no reserved address to be written (`Svm.isWritable_reserved`), and an
instruction that is invoked has no right that its caller has not. -/
structure Clean : Prop where
  once : ∀ (i j : Nat) (k : Svm.Pubkey), c.table.keys[i]? = some k → c.table.keys[j]? = some k → i = j
  full : c.table.keys.size = c.table.accounts.size
  few : c.table.keys.size ≤ 256
  fits : ∀ (i : Nat) (a : Svm.Account), c.table.accounts[i]? = some a → a.lamports < 2 ^ 64 ∧ a.data.size ≤ Svm.maxPermittedDataLength
  native : Svm.SystemNative c.table
  loader : Svm.Pubkey.nativeLoader ∉ c.table.keys
  top : ∃ f rest, c.table.stack = f :: rest ∧ f.instr = c.instr
  program : ∃ k, c.table.programKey? c.instr = some k ∧ k ≠ Svm.Pubkey.systemProgram ∧ ¬ Keeper k
  named : Layout.Named c.table c.instr
  sane : Sane c.table
  reserved : ∀ j, Svm.TxnCtx.isWritableIdx c.instr j = true → c.table.keys[SolanaLift.Refine.idxOf c.instr j]? ≠ some Svm.Pubkey.sysvarInstructions
  units : c.cu < 2 ^ 63

/-- The instruction that is invoked by the call with the state `s` and what it sees, `e`: `callee`, on the accounts `U`, with `u` units. -/
def Asks (s : Svm.VmState) (e : Svm.InvokeCtx) (callee : Svm.InstrInfo) (U : Svm.TxnCtx) (u : Nat) : Prop :=
  Invokes (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat { vm := s, ctx := e, memCfg := c.rp.program.memCfg } callee U u

/-- The instructions of a token program that the programs give: those of `Vault.SystemDoes.token`, `TransferChecked` and `GetAccountDataSize`. -/
def invokedTags : List UInt64 := tokenTags ++ [12, 21]

/-- **What a token program is taken to do** when this run invokes it: it leaves what is executable so, with its owner, and makes nothing else so; and by a transfer, a change of authority, a burn, the opening of an account or the question how long one is, it changes no account's
owner and no account's length. Its code is a file on the chain, of which nothing is proved here. -/
def Tokens : Prop := ∀ s e callee U u key, c.Comes sysInvoke s e → c.Asks s e callee U u → U.programKey? callee = some key → (List.range 4).map (wordAt key.bytes) ∈ Crossing.tokenKeys →
  (Svm.executeInstrN c.n c.env U callee u).result = .ok () → ∀ (i : Nat) (a a' : Svm.Account), U.accounts[i]? = some a → (Svm.executeInstrN c.n c.env U callee u).txn.accounts[i]? = some a' →
    a'.executable = a.executable ∧ (a.executable = true → a'.owner = a.owner) ∧ ((callee.data.get! 0).toUInt64 ∈ invokedTags → a'.owner = a.owner ∧ a'.data.size = a.data.size)
end Course

#assert_std_axioms Course.recorded_is Course.recorded_some
end SolanaLift.Ran
