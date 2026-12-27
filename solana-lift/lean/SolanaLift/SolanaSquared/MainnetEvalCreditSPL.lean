-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.TokenCheckedRows
import SolanaLift.Ran.Invoke

/-!
# The recipient of a classic TransferChecked invocation

The input certificate here is for the callee selected by the runtime. Its
words describe the input accounts and instruction only. The destination
balance and the eight words identifying mint and recipient are read back
from the executed image, first in the transaction table and then in the
memory returned to the calling program.
-/

namespace SolanaLift.Ran.Credit
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Checked
open SolanaLift.Vault SolanaLift.Asm Trjitt Trjitt.Sbpf Trjitt.Decompile
open SolanaLift.Transfer (at!)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- The deployed, ordinary owner path. The caller supplies only a pre-state
and evidence about its layout, loader, code and budget. -/
def OwnerInput (c : Course) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : Prop :=
  ∃ (elf : ByteArray) (s x : List Word) (acc : Nat → Account) (key : Nat → Pubkey)
      (n : UInt64) (t₁ : TxnCtx) (fuel : Nat),
    Nonempty (RuntimeCertificate c.env.features elf) ∧ Nonempty (SplToken.CheckedCertificate elf) ∧
    Deployed c.env t ix elf ∧ s.length = 83 ∧ x.length = 7 ∧ Accepts (given s x) ∧
    CheckedCall t ix acc key (checkedView s x) n ∧
    AccountWords (key 0) (acc 0) (checkedView s x) srcW ∧
    MintWords (key 1) (acc 1) (checkedView s x) mintW ∧
    AccountWords (key 2) (acc 2) (checkedView s x) dstW ∧
    CheckedRules t ix Pubkey.tokenProgram acc ∧
    t.push ix = .ok t₁ ∧ t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none ∧
    c.n = fuel + 1 ∧ cu < 2 ^ 63 ∧ heapCost c.env.heapSize + 105 ≤ cu

/-- Scope the input obligation to reached, decoded calls of this opcode at
the classic program. In particular, no claim of success or payment is an input. -/
def OwnerCalls (c : Course) : Prop :=
  ∀ {s e ix t cu}, c.Comes sysInvoke s e → c.Asks s e ix t cu →
    t.programKey? ix = some Pubkey.tokenProgram → ix.data.size = 10 →
    ix.data.get! 0 = 12 → OwnerInput c t ix cu

variable {c : Course} {ix : InstrInfo} {t : TxnCtx} {cu : Nat}

private theorem after_word (s x : List Word) (i : Nat) (hi : i ≤ 8) :
    checkedView (Cpi.checkedAfter s x) x (dstW + 1 + i) =
      if i = 8 then checkedView s x (dstW + 1 + i) + checkedView s x amountW
      else checkedView s x (dstW + 1 + i) := by
  change checkedView _ _ (53 + i) = if i = 8 then checkedView s x (53 + i) +
    at! x 0 else checkedView s x (53 + i)
  unfold checkedView Cpi.checkedAfter
  rw [ite_eq_left (by omega), at!, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some, stepOut,
    ite_eq_right (show 53+i ≠ 9 by omega), ite_eq_left (show 53+i < 83 by omega)]
  by_cases e : i = 8
  · subst i; rfl
  · rw [ite_eq_right (show 53+i ≠ 61 by omega), ite_eq_right e]

/-- The same transaction indices in the input and in the actual executor
output. The bytecode adds modulo 2^64. -/
theorem executed (old : c.Older) (p : t.programKey? ix = some Pubkey.tokenProgram)
    (h : OwnerInput c t ix cu) :
    let out := executeInstrN c.n c.env t ix cu
    out.result = .ok () ∧
    ∃ a b : Account, t.accounts[idxOf ix 2]? = some a ∧
      out.txn.accounts[idxOf ix 2]? = some b ∧ a.data.size = 165 ∧ b.data.size = 165 ∧
      (∀ i, i < 8 → loadLE b.data (8 * i) 8 = loadLE a.data (8 * i) 8) ∧
      loadLE b.data 64 8 = (loadLE a.data 64 8 + loadLE ix.data 1 8) % 2^64 := by
  obtain ⟨elf, s, x, acc, key, n, t₁, fuel, ⟨rc⟩, ⟨tc⟩, dep, hs, hx, ok,
    call, src, mint, dst, rules, push, noSys, depth, low, budget⟩ := h
  obtain ⟨buf, run, post, -, -⟩ := Cpi.checkedTransfer_discharged
    (relation_of_accepts hs hx ok) c.env rc tc p dep call src mint dst rules fuel cu low
    old.heap.1 old.heap.2 budget (.inl old.vas) push noSys
  have out := run.runs
  dsimp only at out
  have count := call.count
  have ha : ({ t₁ with returnData := {} } : TxnCtx).accounts = t.accounts :=
    by rw [Cpi.push_spec push noSys]
  have wr := writeBack_written (buf := buf) (t := { t₁ with returnData := {} })
    (a := acc) (instr := ix) (n := ix.accounts.size)
    (fun i hi => by rw [ha]; exact call.hacc i hi) (fresh_distinct call.fresh)
    _ (Nat.le_refl _) 2 (by omega)
  have off : recOff acc 2 = 20936 := by
    simp only [recOff, src.size, mint.size]; rfl
  rw [off, dst.size] at wr
  have fits : 20936 + 88 + 165 ≤ buf.size := by
    have := post.size
    unfold checkedIx at this
    omega
  have size : (recordData buf 20936 165).size = 165 := by
    unfold recordData
    rw [show Svm.AlignedRecord.dataOff = 88 from rfl]
    rw [ByteArray.size_extract]; omega
  have seg : Seg buf (20936 + 88) (recordData buf 20936 165) := seg_extract _ _ _ fits
  have word (i : Nat) (hi : i ≤ 8) :
      Sbpf.readU64LE (recordData buf 20936 165) (8 * i) =
        if i = 8 then Sbpf.readU64LE (acc 2).data (8 * i) + Sbpf.readU64LE ix.data 1
        else Sbpf.readU64LE (acc 2).data (8 * i) := by
    rw [← seg.read64 (8*i) (by rw [size]; omega), post.dst.data i (by omega),
      dst.data i (by omega), call.amount, after_word s x i hi]
    split <;> rfl
  dsimp only
  rw [depth, out]
  refine ⟨rfl, acc 2, _, call.hacc 2 (by omega), wr, dst.size, size, ?_, ?_⟩
  · intro i hi
    rw [loadLE8, loadLE8, word i (by omega), ite_eq_right (by omega)]
  · have bal := word 8 (by decide)
    rw [ite_eq_left rfl] at bal
    rw [loadLE8, loadLE8, loadLE8, bal, UInt64.toNat_add]

#assert_std_axioms executed
end SolanaLift.Ran.Credit
