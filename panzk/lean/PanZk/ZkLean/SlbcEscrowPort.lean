-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SlbcEscrow
import PanZk.Zkvm.SolanaSquaredMosaicLegSound

/-!
The public inbox of the two-asset escrow. Specialize the result of
`mosaicPaymentBook_sound` to the six checked rows used in the runtime
deposit. No preimage of a private wallet root appears on the public tape.
-/

namespace PanZk.ZkLean.SlbcEscrow.Inbox

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.MosaicLeg

set_option autoImplicit false
set_option maxHeartbeats 1500000

def credit (i : Nat) : SlabAndRow :=
  ⟨.word i, .const 0x8000000000000000#64, .zero⟩

/-- The first fourteen public positions are the transaction, nonce, slot,
account and ledger. Both gains precede the two old and two new totals. -/
def inbox : SlabCircuit :=
  { numWords := 20
    pubIoWords := [6,7,8,9,10,11,12,13,14,15,16,17,18,19,2,3,0,1,4,5]
    andRows := ports.circuit.base.andRows ++ [credit 2, credit 3] }

theorem fits : bounded inbox = true ∧ inbox.allShoutReads = [] ∧
    2 * 2 + boundContextWords ≤ inbox.pubIoWords.length := by decide +kernel

private theorem credit_sat (w : Nat → Word) (i : Nat) (h : (credit i).Sat w) :
    (w i &&& 0x8000000000000000#64) = 0#64 := by
  simpa [credit, SlabAndRow.Sat, SlabLin.eval, SlabLin.word, SlabLin.const,
    SlabLin.zero, SlabShiftOp.eval] using h

private theorem two (l : List Word) (h : l.length = 2) : ∃ a b, l = [a,b] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      have : l = [] := by simpa using h
      exact ⟨a,b,by rw [this]⟩

/-- Apply this to `mosaicPaymentBook_sound`. Both signed gains are credits,
the two additions are exact over the naturals, and the same transaction
opening binds the old root, new root, account, nonce, gains and asset. -/
theorem payment {H : Comp} {Q : Asked} {asset : UInt64}
    {pre terms post : Dg} {outs : List Word}
    (h : PaymentAccepted H Q inbox 2 asset pre terms post outs) :
    terms = mosaicTerms inbox ∧
    ∃ (tx key inst : Dg) (nonce slot cash amount a b u v : Word),
      Small cash ∧ Small amount ∧ (asset = 0 → amount = 0#64) ∧
      cash &&& 0x8000000000000000#64 = 0#64 ∧ amount &&& 0x8000000000000000#64 = 0#64 ∧
      a.toNat + cash.toNat = u.toNat ∧ b.toNat + amount.toNat = v.toNat ∧
      pre = mosaicStateRoot H [a,b] ∧ post = mosaicStateRoot H [u,v] ∧
      outs = [0#64, cash, amount] ++ tx.words ++ [nonce,slot] ++ key.words ++ inst.words ∧
      ∃ names peer, BoundPaymentOpening H Q tx key names terms pre post nonce cash asset.toBitVec amount peer := by
  obtain ⟨ht, args, old, new, tx, key, inst, n, slot, cash, amount, w,
    ha, hp, hq, hc, hd, hz, hs, before, after, ho, opening⟩ := h
  change args.length + 16 = 16 at ha
  have nil : args = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨a,b,rfl⟩ := two old hp
  obtain ⟨u,v,rfl⟩ := two new hq
  subst args
  have sat := (MosaicVkRegistry.checkBaseSat_eq_true_iff _ _ _).mp hs
  obtain ⟨_, atWire, rows, _, _⟩ := sat
  have h0 : w 0 = a := atWire 16 (by simp [Dg.words]) (by decide)
  have h1 : w 1 = b := atWire 17 (by simp [Dg.words]) (by decide)
  have h2 : w 2 = cash := atWire 14 (by simp [Dg.words]) (by decide)
  have h3 : w 3 = amount := atWire 15 (by simp [Dg.words]) (by decide)
  have h4 : w 4 = u := atWire 18 (by simp [Dg.words]) (by decide)
  have h5 : w 5 = v := atWire 19 (by simp [Dg.words]) (by decide)
  change ∀ r ∈ (addNoOverflowRows 0 2 4 ++ addNoOverflowRows 1 3 5) ++
    [credit 2, credit 3], r.Sat w at rows
  rw [forall_mem_append', forall_mem_append', addNoOverflowRows_sat_iff,
    addNoOverflowRows_sat_iff] at rows
  have cashSign := credit_sat w 2 (rows.2 _ (by simp))
  have amountSign := credit_sat w 3 (rows.2 _ (by simp))
  have sums := rows.1
  rw [h0, h1, h2, h3, h4, h5] at sums
  rw [h2] at cashSign
  rw [h3] at amountSign
  exact ⟨ht, tx, key, inst, n, slot, cash, amount, a, b, u, v, hc, hd, hz,
    cashSign, amountSign, sums.1, sums.2, before, after, ho, opening⟩

#assert_std_axioms fits payment
end PanZk.ZkLean.SlbcEscrow.Inbox
