-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountSpec
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputEffects

/-! The account encodings that the emitted region actually hashes. Token
amounts and mint supplies appear in the third block of each leaf. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def Holding.account (h : Holding) (balance : Word) (digest : Dg) : Account :=
  if h.mint then .mint balance.toNat h.asset h.amount.toNat (wide digest)
  else if h.token then .svm balance.toNat (some (h.asset, h.amount.toNat)) (wide digest)
  else .svm balance.toNat none (wide digest)

variable {mem : Heap} {H : Comp} {Q : Asked}

theorem HoldingOk.encoding {k digest : Dg} {ours : Bool} {len balance : Word}
    {d : Nat → Word} {h : Holding} (ok : HoldingOk H Q k ours len d h)
    (bound : balance.toNat < lim) :
    enc (wide k) (h.account balance digest) = accountLeaf k digest h balance ∧
    goodSol (h.account balance digest) = true := by
  have nz : (h.token || h.mint) = true → h.asset ≠ native := by
    intro some_
    have ban := ok.allowed
    simp only [some_, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ban
    rw [ok.asset, some_, maskOf_true, BitVec.and_allOnes]
    exact ban.1
  have amount : h.amount.toNat < lim := ok.bound
  by_cases mint : h.mint = true
  · have a := nz (by simp [mint])
    simp [Holding.account, mint, enc, nar_wide, w64_of, accountLeaf, goodSol, bound, a, amount]
  by_cases token : h.token = true
  · have a := nz (by simp [token])
    simp [Holding.account, mint, token, enc, nar_wide, w64_of, accountLeaf, goodSol, bound, a, amount]
  have asset : h.asset = 0#64 := by simp [ok.asset, token, mint, maskOf]
  have zero : h.amount = 0#64 := by simp [ok.amount, holdingAmount, token, mint, maskOf]
  simp [Holding.account, mint, token, enc, nar_wide, w64_of, accountLeaf, goodSol, bound, asset, zero]

structure AccountRow where
  view : AccountView
  images : AccountImages

namespace AccountRow

def before (r : AccountRow) := r.images.h.account r.view.before r.images.digest
def after (r : AccountRow) := r.images.h'.account r.view.lam' r.images.digest'
def item (r : AccountRow) := EvItem.write r.view.key (some r.before) r.after
def items (r : AccountRow) : List EvItem := if r.view.program then [] else [r.item]

/-- The actual inputs to the two leaf hashes and to their pair hash, with
the payer's fee restored on the pre-execution ledger side. -/
theorem checked {v : AccountView} {x : AccountImages} {cs : List Word} {r : AccountAccum}
    {Curve : RegionPost} (access : AccountAccess Curve v) (data : AccountDataOk H Q mem v x)
    (hashes : AccountHashes H Q mem cs v x r) (tx : Dg) :
    let item := (AccountRow.mk v x).item
    item.blocks H tx = pairClaim H v x ∧ item.Hashed H Q tx ∧ item.good = true := by
  have balance : v.before.toNat < lim := by
    have b := access.balance
    unfold AccountView.before lim feeW
    split <;> rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have balance' : v.lam'.toNat < lim := by
    have b := access.balance'
    unfold lim
    omega
  obtain ⟨l, gl⟩ := data.amounts.encoding (digest := x.digest) balance
  obtain ⟨u, gu⟩ := data.amounts'.encoding (digest := x.digest') balance'
  simp only [item, before, after, EvItem.blocks, EvItem.Hashed, EvItem.good, Book.leafOf, l, u,
    gl, gu, Option.map, Option.getD, Bool.and_self]
  refine ⟨rfl, ⟨hashes.pair, hashes.after, ?_⟩, trivial⟩
  intro a eq
  cases eq
  rw [l]
  exact hashes.before

end AccountRow

#assert_std_axioms HoldingOk.encoding AccountRow.checked

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
