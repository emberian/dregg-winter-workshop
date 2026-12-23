-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.PartialConservationSvm
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-!
# A closed batch's orders are the runtime's executions

A proof of the closed step book leaves no claims, and says that every transaction that wrote Solana accounts is an order that ran (`RanAt`). Here an order of
lamports is the runtime's own execution of the message's instruction: `Svm.executeInstrN` of a System transfer, from the accounts the ledger held once the
fee was charged, succeeds, and leaves the two accounts that were written, and every other as it was. That the instruction is the one the message has is
`SystemAsk`, of the message and the accounts it loads.

An order of tokens is the execution of deployed bytecode: `paid_is_execution` runs the SPL Token program's ELF (`SplToken.Certificate`, a check of its bytes) from
the two accounts whose data the ledger's digests are of, and the runtime succeeds and leaves the two that were written.
-/

namespace SolanaLift.SolanaSquared
open Svm SolanaLift.Refine SolanaLift.Cpi SolanaLift.Transfer Trjitt.Decompile
open PanZk.Zkvm.SolanaSquared (L2State Exec Config)
open PanZk.Zkvm.SolanaSquared.Book (Comp Dg Sent Paid TokenData tokenKey twelve Seal RanAt Permutation wide emptyData feeW)

set_option autoImplicit false

/-- **A transfer that runs is the runtime's execution.** -/
theorem sent_is_execution {s : Sent} (runs : s.Runs) {env : ExecEnv} {t t₁ : TxnCtx} {instr : InstrInfo} {a₀ a₁ : Account}
    (ask : SystemAsk t instr s.n.toNat a₀ a₁) (charged : a₀.lamports = s.l.toNat - 5000) (other : a₁.lamports = s.m.toNat) (free : Nat) {cu : Nat}
    (hcu : System.computeUnits ≤ cu) (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    let o := executeInstrN (free + 1) env t instr cu
    o.result = .ok () ∧ o.txn.accounts[idxOf instr 0]? = some { a₀ with lamports := s.l.toNat - 5000 - s.n.toNat } ∧
      o.txn.accounts[idxOf instr 1]? = some { a₁ with lamports := s.m.toNat + s.n.toNat } ∧
      ∀ j, j ≠ idxOf instr 0 → j ≠ idxOf instr 1 → o.txn.accounts[j]? = t.accounts[j]? := by
  have covers : s.n.toNat + 5000 ≤ s.l.toNat := runs.covers
  have h : SystemTransfer t instr s.n.toNat a₀ a₁ := { ask with funds := by omega }
  intro o
  have e : o = _ := systemTransfer_runs h env free hcu push noSysvar
  rw [e]
  have acc₀ : ({ t with returnData := {} } : TxnCtx).accounts[idxOf instr 0]? = some a₀ := ask.acc₀
  have acc₁ : (({ t with returnData := {} } : TxnCtx).setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - s.n.toNat }).accounts[idxOf instr 1]? = some a₁ := by
    rw [setAccount_get _ acc₀, ite_eq_right ask.ne]; exact ask.acc₁
  have at_ : ∀ j : Nat, (Cpi.moved t instr a₀ a₁ (a₀.lamports - s.n.toNat) (a₁.lamports + s.n.toNat)).accounts[j]? =
      if idxOf instr 1 = j then some { a₁ with lamports := a₁.lamports + s.n.toNat }
      else if idxOf instr 0 = j then some { a₀ with lamports := a₀.lamports - s.n.toNat } else t.accounts[j]? := by
    intro j
    unfold Cpi.moved
    rw [setAccount_get _ acc₁, setAccount_get _ acc₀]
  refine ⟨rfl, ?_, ?_, fun j n₀ n₁ => ?_⟩
  · show (Cpi.moved _ _ _ _ _ _).accounts[_]? = _
    rw [at_, ite_eq_right (Ne.symm ask.ne), ite_eq_left rfl, charged]
  · show (Cpi.moved _ _ _ _ _ _).accounts[_]? = _
    rw [at_, ite_eq_left rfl, other]
  · show (Cpi.moved _ _ _ _ _ _).accounts[_]? = _
    rw [at_, ite_eq_right (Ne.symm n₁), ite_eq_right (Ne.symm n₀)]

/-- **What a closed batch wrote is what the runtime left.** `e` is a transaction of the batch at the state `m` (`closed_settles_on_l1` gives `RanAt` of each that
wrote). Run its instruction from the ledger's own accounts, the payer's once the fee was charged: the two accounts written are the ones the runtime leaves. -/
theorem closed_write_is_execution {H : Comp} {P : Permutation} {cfg : Config} {m : L2State}
    {e : Exec Seal} {s : Sent} {inst : Dg} (ran : RanAt H P cfg inst m e (.lamports s)) {env : ExecEnv} {t t₁ : TxnCtx} {instr : InstrInfo} {a₀ a₁ : Account}
    (ask : SystemAsk t instr s.n.toNat a₀ a₁) (charged : a₀.lamports = s.l.toNat - e.fee) (other : a₁.lamports = s.m.toNat) (free : Nat) {cu : Nat}
    (hcu : System.computeUnits ≤ cu) (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    let o := executeInstrN (free + 1) env t instr cu
    ∃ b₀ b₁, o.result = .ok () ∧ o.txn.accounts[idxOf instr 0]? = some b₀ ∧ o.txn.accounts[idxOf instr 1]? = some b₁ ∧
      e.writes = [(wide s.src, .svm b₀.lamports none (wide emptyData)), (wide s.dst, .svm b₁.lamports none (wide emptyData))] ∧
      ∀ j, j ≠ idxOf instr 0 → j ≠ idxOf instr 1 → o.txn.accounts[j]? = t.accounts[j]? := by
  rw [ran.fee] at charged
  obtain ⟨ok, h₀, h₁, rest⟩ := sent_is_execution ran.runs (env := env) ask charged other free hcu push noSysvar
  exact ⟨_, _, ok, h₀, h₁, ran.did.2.2, rest⟩

/-! ## Tokens -/

/-- The words of a Token account at the address `k`, as the bytecode's certificate reads it: its lamports, its data with `n` tokens in it, that it is no program, its owner and
its address. -/
def image (lam n : BitVec 64) (d : TokenData) (k : Dg) : List (BitVec 64) :=
  lam :: (d.mint.words ++ d.owner.words ++ [n] ++ d.rest ++ [0#64] ++ tokenKey.words ++ k.words)

/-- The two accounts of a transfer before it, and after. -/
def Paid.before (t : Paid) : List (BitVec 64) := image t.ls t.a t.own t.src ++ image t.ld t.b t.other t.dst
def Paid.after (t : Paid) : List (BitVec 64) := image t.ls (t.a - t.n) t.own t.src ++ image t.ld (t.b + t.n) t.other t.dst
/-- The instruction's words: the amount, and the authority, which has no data. -/
def Paid.ask (t : Paid) : List (BitVec 64) := t.n :: (t.payer.words ++ [0#64])

set_option maxHeartbeats 2000000 in
theorem paid_accepts {H : Comp} {t : Paid} (r : t.Runs H) : Accepts (view (Paid.before t) (Paid.ask t)) ∧ (Paid.before t).length = 62 ∧
    (List.range 62).map (stepOut (Paid.before t) (Paid.ask t)) = Paid.after t := by
  obtain ⟨payer, src, dst, life, n, l, a, ls, b, ld, slot, ⟨mint, owner, rest⟩, ⟨mint', owner', rest'⟩⟩ := t
  obtain ⟨-, -, some_, covers, -, -, -, -, there, live, own, free, same, -, -, -⟩ := r
  dsimp only at some_ covers there live own free same
  subst own same
  obtain ⟨⟨h₁, st, pl, en⟩, ⟨h₂, st', pl', en'⟩⟩ := live
  dsimp only at h₁ h₂ st pl en st' pl' en'
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ := twelve h₁
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, rfl⟩ := twelve h₂
  have pos : ∀ {x : BitVec 64}, x ≠ 0#64 → 1 ≤ x.toNat := fun {x} h => Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have st : a4 >>> 32 = 1#64 := st
  have st' : b4 >>> 32 = 1#64 := st'
  have mask : ∀ {x : BitVec 64}, x.toNat < 2 ^ 40 → x &&& 0xffffff0000000000#64 = 0#64 := fun {x} h => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show x.toNat &&& (0xffffff <<< 40) = 0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases k : 40 ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) k))]; rfl
    · simp [k]
  have four : ∀ {p : Nat → Prop}, p 0 → p 1 → p 2 → p 3 → ∀ i, i < 4 → p i := fun h0 h1 h2 h3 i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨⟨pos some_, by show (0#64 : BitVec 64) ≠ 355#64; decide, four rfl rfl rfl rfl, four rfl rfl rfl rfl, ?_, ?_, free, ?_, ?_, covers⟩, rfl, rfl⟩
  · show (a4 >>> 32) &&& 0xffff#64 = 1#64
    rw [st]; decide
  · show (b4 >>> 32) &&& 0xff#64 = 1#64
    rw [st']; decide
  · exact ⟨pos there.1, rfl, mask en, four rfl rfl rfl rfl⟩
  · exact ⟨pos there.2, rfl, mask en', four rfl rfl rfl rfl⟩

set_option maxHeartbeats 1000000 in
/-- **A transfer of tokens that runs is the deployed bytecode's execution.** `elf` is the Token program's (`SplToken.Certificate`, a check of its bytes), and the
accounts the instruction loads are the ones of the ledger: `src` and `dst` say so word by word, and the ledger's digests are of those words. Then
`Svm.executeInstrN` of the instruction succeeds, and leaves the two accounts with the words of `Paid.after`: `n` tokens fewer and `n` more, and nothing else changed; the authority
and every other account are as they were. -/
theorem paid_is_execution {H : Comp} {t : Paid} (runs : t.Runs H) {env : ExecEnv} {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (tc : SplToken.Certificate elf) {c c₁ : TxnCtx} {instr : InstrInfo} {pk k₀ k₁ k₂ : Pubkey} {a₀ a₁ a₂ : Account} {m : UInt64}
    (prog : c.programKey? instr = some pk) (dep : Deployed env c instr elf)
    (call : TransferCall c instr k₀ k₁ k₂ a₀ a₁ a₂ (view (Paid.before t) (Paid.ask t)) m)
    (src : AccountWords k₀ a₀ (view (Paid.before t) (Paid.ask t)) srcW) (dst : AccountWords k₁ a₁ (view (Paid.before t) (Paid.ask t)) dstW)
    (rules : TransferRules c instr pk a₂) (free cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : heapCost env.heapSize + 76 ≤ cu) (hvas : (SerializeCfg.ofFeatures env.features).vasAdjust = false) (push : c.push instr = .ok c₁)
    (noSysvar : c.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    let o := executeInstrN (free + 1) env c instr cu
    ∃ d₀ d₁ : ByteArray, o.result = .ok () ∧ o.txn.accounts[idxOf instr 0]? = some { a₀ with data := d₀ } ∧
      o.txn.accounts[idxOf instr 1]? = some { a₁ with data := d₁ } ∧ o.txn.accounts[idxOf instr 2]? = some a₂ ∧
      AccountWords k₀ { a₀ with data := d₀ } (view (Paid.after t) (Paid.ask t)) srcW ∧ AccountWords k₁ { a₁ with data := d₁ } (view (Paid.after t) (Paid.ask t)) dstW := by
  obtain ⟨acc, len, out⟩ := paid_accepts runs
  obtain ⟨B', d, r₀, r₁, r₂⟩ := tokenTransfer_discharged (relation_of_accepts len rfl acc) env rc tc prog dep call src dst rules free cu hcu heap heapMax budget hvas
    push noSysvar
  rw [out] at r₀ r₁
  intro o
  have e := push_spec push noSysvar
  have run : o = _ := d.runs
  rw [run]
  have hacc : ∀ i, i < instr.accounts.size → ({ c₁ with returnData := {} } : TxnCtx).accounts[idxOf instr i]? = some (transferAcc a₀ a₁ a₂ i) := by
    intro i hi
    rw [e]
    have := call.count
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  have distinct := fresh_distinct (instr := instr) fun i hi => call.fresh i (by have := call.count; omega)
  have count := call.count
  have at_ := fun m hm => writeBack_written (buf := B') hacc distinct _ (Nat.le_refl _) m hm
  have x0 := at_ 0 (by omega)
  have x1 := at_ 1 (by omega)
  have x2 := at_ 2 (by omega)
  have o0 : recOff (transferAcc a₀ a₁ a₂) 0 = 8 := rfl
  have o1 : recOff (transferAcc a₀ a₁ a₂) 1 = 10512 := by
    show 8 + (Layout.aligned a₀.data.size + 10336) = 10512
    rw [src.size]; rfl
  rw [o0, show (transferAcc a₀ a₁ a₂ 0) = a₀ from rfl, src.size] at x0
  rw [o1, show (transferAcc a₀ a₁ a₂ 1) = a₁ from rfl, dst.size] at x1
  rw [show (transferAcc a₀ a₁ a₂ 2) = a₂ from rfl, PartialConservation.kept_account r₂] at x2
  exact ⟨_, _, rfl, x0, x1, x2, r₀, r₁⟩

end SolanaLift.SolanaSquared

#assert_std_axioms SolanaLift.SolanaSquared.sent_is_execution SolanaLift.SolanaSquared.closed_write_is_execution
  SolanaLift.SolanaSquared.paid_accepts SolanaLift.SolanaSquared.paid_is_execution
