-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAccounts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountModes

/-! # The account region's permissions in the bank's units

The digest binding is local to two columns. In particular, both the
normalized digest AND the separately recorded token amount must agree.
Only the bank's running allocation counter is additional to the per-account
limits. This also works for an account which changes owner.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Word w64)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg pubkeyOfDg_zero byteOfWord byteArray_ext_get!)

set_option autoImplicit false

variable {v : AccountView} {x : Patch} {t : TxnCtx} {instr : InstrInfo} {i : Nat}
  {H : Comp} {Q : Asked} {mem : Heap} {images : AccountImages} {curve : RegionPost}

/-- Byte layout of a particular first record. The input program key is
the actual key used by the bank at the time of deserialization. -/
structure Matches (x : Patch) (t : TxnCtx) (instr : InstrInfo) (i : Nat)
    (v : AccountView) : Prop where
  position : instr.accounts[i]? = some x.ia
  account : t.accounts[x.ia.indexInTxn]? = some x.old
  index : x.ia.indexInTxn = v.i.toNat
  key : t.programKey? instr = some (pubkeyOfDg v.invoked)
  writable : x.ia.isWritable = v.writable
  owner : x.old.owner = pubkeyOfDg v.owner
  owner' : x.owner = pubkeyOfDg v.owner'
  lam : x.old.lamports = v.lam.toNat
  lam' : x.lamports = v.lam'.toNat
  len : x.old.data.size = v.len.toNat
  len' : x.data.size = v.len'.toNat

/-- Local binding obligation for raw data, including the fields omitted
from a normalized digest. No runtime result occurs in this condition. -/
def DataBinding (x : Patch) (v : AccountView) (images : AccountImages) : Prop :=
  v.len = v.len' → v.owner = v.owner' → images.digest = images.digest' →
    images.h.amount = images.h'.amount → x.data = x.old.data

/-- A direct producer for the unchanged data of a first record. Count
only the payload cells, so a change to the balance or to the flags does
not invalidate the check. The count compares raw words, including SPL
amount fields, and covers the final partial word. The two byte readings
are independent of the digest and of the bank's result. -/
theorem dataBinding_of_cells (m : Matches x t instr i v)
    (before : ∀ k < x.old.data.size,
      byteOfWord (mem (v.cells + 11#64 + w64 (k / 8))).1 (k % 8) = x.old.data.get! k)
    (after : ∀ k < x.data.size,
      byteOfWord (mem (v.cells + 11#64 + w64 (k / 8))).2 (k % 8) = x.data.get! k)
    (count : differentCells mem (v.cells + 11#64) ((v.len.toNat + 7) / 8) = 0) :
    DataBinding x v images := by
  intro len _ _ _
  have size : x.data.size = x.old.data.size := by rw [m.len', m.len, len]
  apply byteArray_ext_get! size
  intro k hk
  have old := hk
  rw [size] at old
  rw [← after k hk, ← before k old]
  have bound : k / 8 < (v.len.toNat + 7) / 8 := by rw [m.len] at old; omega
  have equal : (mem (v.cells + 11#64 + w64 (k / 8))).2 =
      (mem (v.cells + 11#64 + w64 (k / 8))).1 := by
    apply Classical.byContradiction
    intro ne
    have diff : cellDiff mem (v.cells + 11#64) (k / 8) = true := decide_eq_true ne
    unfold differentCells at count
    have hit : k / 8 ∈ (List.range ((v.len.toNat + 7) / 8)).filter
        (cellDiff mem (v.cells + 11#64)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr bound, diff⟩
    rw [List.eq_nil_of_length_eq_zero count] at hit
    exact List.not_mem_nil hit
  rw [equal]

theorem Matches.own (m : Matches x t instr i v) (own : v.own = true) :
    x.ia.isWritable = true ∧ t.programKey? instr = some x.old.owner := by
  simp only [AccountView.own, Bool.and_eq_true, decide_eq_true_eq] at own
  exact ⟨m.writable.trans own.2, by rw [m.key, m.owner, own.1]⟩

theorem Matches.permissions (m : Matches x t instr i v) (a : AccountAccess curve v)
    (data : AccountDataOk H Q mem v images) (bound : DataBinding x v images)
    (space : x.data ≠ x.old.data → x.resize t ≤ maxAccountDataAllocsPerTxn) :
    x.Permitted t instr i := by
  have foreign (no : v.own = false) : x.data = x.old.data := by
    obtain ⟨⟨len, same⟩, digest⟩ := data.unchanged no
    exact bound len (of_decide_eq_true same) digest (data.sameAmount no)
  have growth := a.growth
  have limit := a.length
  refine ⟨m.position, m.account, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ne
    rw [m.writable]
    cases h : v.writable
    · exact False.elim (ne (by rw [m.lam, m.lam', a.readOnly h]))
    · rfl
  · intro lt
    cases h : v.own
    · rw [m.lam', m.lam] at lt
      exact False.elim (Nat.not_lt.mpr (a.nonOwner h).2 lt)
    · exact (m.own h).2
  · rw [m.len', m.len]
    unfold maxPermittedDataIncrease
    omega
  · rw [m.len']
    unfold maxPermittedDataLength
    omega
  · intro ne
    cases h : v.own
    · exact False.elim (ne (foreign h))
    · exact ⟨(m.own h).1, (m.own h).2, space ne⟩
  · intro ne
    have diff : v.same = false := by
      simp only [AccountView.same, decide_eq_false_iff_not]
      intro eq
      exact ne (by rw [m.owner, m.owner', eq])
    have own : v.own = true := by
      cases h : v.own
      · rw [(a.nonOwner h).1] at diff
        contradiction
      · rfl
    have gone := a.owner
    simp only [diff, Bool.false_or, AccountView.empty', Bool.and_eq_true, decide_eq_true_eq] at gone
    refine ⟨(m.own own).1, (m.own own).2, ?_⟩
    have len : x.data.size = 0 := by rw [m.len', gone.2]; rfl
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j, lt, _⟩ := Array.any_eq_true.mp h
    rw [ByteArray.size_data, len] at lt
    exact Nat.not_lt_zero _ lt

theorem Matches.rent (m : Matches x t instr i v) (a : AccountAccess curve v)
    (came : v.came = true) :
    (x.owner = Pubkey.zero ∧ x.data.size = 0) ∨ v.gone = true ∨
      2575 * (x.data.size + 128) ≤ x.lamports ∨
      (x.old.data.size = x.data.size ∧ x.old.lamports ≤ x.lamports) := by
  rw [m.owner', m.len', m.lam', m.len, m.lam]
  rcases a.rent came with empty | enough | ⟨len, le⟩
  · rcases Bool.or_eq_true_iff.mp empty with empty | gone
    · simp only [AccountView.empty', Bool.and_eq_true, decide_eq_true_eq] at empty
      exact Or.inl ⟨by rw [empty.1, pubkeyOfDg_zero], by rw [empty.2]; rfl⟩
    · exact Or.inr (Or.inl gone)
  · rw [a.lamports.2, Nat.mul_comm _ 2575] at enough
    exact Or.inr (Or.inr (Or.inl enough))
  · exact Or.inr (Or.inr (Or.inr ⟨congrArg BitVec.toNat len, le⟩))

#assert_std_axioms dataBinding_of_cells Matches.own Matches.permissions Matches.rent

end SolanaLift.SolanaSquared.SbpfGeneral
