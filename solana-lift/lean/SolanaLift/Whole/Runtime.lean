-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Records
import Svm.Proof.Foreign
import Svm.Proof.Rollback

/-!
# What a transaction that does not name the program does to its accounts

`Vault.Life.other` takes it that whatever else happens on Solana leaves an account of the program that has data and lamports as it is, with no fewer lamports. Of a transaction in which the program is not among the
keys that is a theorem of the runtime's specification (`Svm.SlotBank.commit_foreign`, `commit_account`): `left_alone`, of the bank's accounts, and `left_alone_laid`, of them as the vault's theorems read them.

What this does not reach: a transaction that names the program and in which it runs among others, and what the runtime does itself at the end of a slot or an epoch.
-/

namespace SolanaLift.SolanaSquared.Whole
open Svm SolanaLift.Vault SolanaLift.Asm

set_option autoImplicit false

/-- **An account of a program that a transaction does not name is as it was**, with no fewer lamports, whoever sent the transaction and whatever its programs do: it is listed or not, and it can neither pay the fee nor
hold the nonce, for those two are the System program's. -/
theorem left_alone {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} (ran : executeTxn b.toBank tx = .ok o) (ha : admitTxn b.toBank tx = .ok a) (run : b.commit tx o = .ok next)
    {k : Pubkey} (absent : (b.get k).owner ∉ a.keys) (program : (b.get k).owner ≠ Pubkey.systemProgram) (funded : (b.get k).lamports ≠ 0) (plain : k ≠ Pubkey.sysvarInstructions) :
    (next.get k).data = (b.get k).data ∧ (next.get k).owner = (b.get k).owner ∧ (b.get k).lamports ≤ (next.get k).lamports := by
  have inc := executeTxn_included ha ran (SlotBank.commit_ok_not_rejected run)
  have same : next.account k = b.account k → (next.get k).data = (b.get k).data ∧ (next.get k).owner = (b.get k).owner ∧ (b.get k).lamports ≤ (next.get k).lamports := fun e => by
    unfold SlotBank.get; rw [e]; exact ⟨rfl, rfl, Nat.le_refl _⟩
  by_cases h : k ∈ a.keys
  · obtain ⟨i, hi⟩ := Array.getElem?_of_mem h
    by_cases noop : o.stage = .noop
    · exact same (by rw [SlotBank.commit_ok_accounts run, SlotBank.commitAccounts_noop_account b _ o noop])
    have charged := executeTxn_charged_accounts ran (by
      have r := SlotBank.commit_ok_not_rejected run
      cases h : o.stage with
      | rejected => exact absurd h r
      | noop => exact absurd h noop
      | feesOnly => exact .inl rfl
      | executed => exact .inr rfl)
    have before : o.before[i]? = some (b.get k) := by
      rw [charged.before, inc.keys, Array.getElem?_map, hi]; rfl
    have h0 : i ≠ 0 := fun e => by subst e; exact program (charged.payerOwner _ before)
    have hn : ∀ n, a.nonce = some n → n.index ≠ i := fun n e q => by subst q; exact program (charged.nonceOwner n _ (inc.nonce.trans e) before)
    obtain ⟨x, y, z, -⟩ := SlotBank.commit_foreign b tx a ran ha i k hi h0 hn plain funded absent run
    exact ⟨x, y, z⟩
  · exact same (SlotBank.commit_account b tx o k (by rw [inc.keys]; exact h) run)

/-! ## The same, as the vault's theorems read accounts -/

/-- Eight bytes as a word, the lowest first. -/
def wordAt (x : ByteArray) (o : Nat) : UInt64 := .ofNat ((List.range 8).foldr (fun i n => 256 * n + (x.get! (o + i)).toNat) 0)

/-- **The account `a` is laid out as `x`**: owner, lamports, length and data. -/
structure Lays (a : Account) (x : Acc) : Prop where
  owner : ∀ j, j < 4 → x.hw (aOwner + 8 * j) = some (wordAt a.owner.bytes (8 * j))
  lamports : ∃ n, x.hw aLamports = some n ∧ n.toNat = a.lamports
  len : ∃ n, x.hw aLen = some n ∧ n.toNat = a.data.size
  word : ∀ o, o + 8 ≤ a.data.size → x.w o = some (wordAt a.data o)
  byte : ∀ o, o < a.data.size → (memOf x.g).byte (.ofNat (x.a + (aData + o))) = a.data.get! o

/-- Two layouts of the same data and owner are alike, and one has no less than the other when the account has not. -/
theorem Lays.like {a a' : Account} {x y : Acc} (h : Lays a x) (h' : Lays a' y) (data : a'.data = a.data) (owner : a'.owner = a.owner) (more : a.lamports ≤ a'.lamports) :
    x.Like y ∧ ∃ m n, x.hw aLamports = some m ∧ y.hw aLamports = some n ∧ m.toNat ≤ n.toNat := by
  obtain ⟨l, l1, l2⟩ := h.len
  obtain ⟨l', l3, l4⟩ := h'.len
  have len : x.len = a.data.size := by unfold Acc.len; rw [l1]; exact l2
  obtain ⟨m, m1, m2⟩ := h.lamports
  obtain ⟨n, n1, n2⟩ := h'.lamports
  refine ⟨⟨fun j hj => ?_, ?_, fun o ho => ?_, fun o ho => ?_⟩, m, n, m1, n1, by omega⟩
  · rw [h.owner j hj, h'.owner j hj, owner]
  · rw [l1, l3]; exact congrArg some (UInt64.toNat_inj.mp (by rw [l2, l4, data]))
  · rw [len] at ho; rw [h.word o ho, h'.word o (by rw [data]; exact ho), data]
  · rw [len] at ho; rw [h.byte o ho, h'.byte o (by rw [data]; exact ho), data]

/-- **What `Vault.Life.other` asks of an account of the program**, for a transaction that does not name the program. -/
theorem left_alone_laid {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} (ran : executeTxn b.toBank tx = .ok o) (ha : admitTxn b.toBank tx = .ok a) (run : b.commit tx o = .ok next)
    {k : Pubkey} (absent : (b.get k).owner ∉ a.keys) (program : (b.get k).owner ≠ Pubkey.systemProgram) (funded : (b.get k).lamports ≠ 0) (plain : k ≠ Pubkey.sysvarInstructions) {x y : Acc} (h : Lays (b.get k) x)
    (h' : Lays (next.get k) y) : x.Like y ∧ ∃ m n, x.hw aLamports = some m ∧ y.hw aLamports = some n ∧ m.toNat ≤ n.toNat :=
  let ⟨data, owner, more⟩ := left_alone ran ha run absent program funded plain
  h.like h' data owner more

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.left_alone SolanaLift.SolanaSquared.Whole.left_alone_laid
