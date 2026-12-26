-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Rules

/-! # Reading and closing a step of the wallet -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Approval)
open PanZk.Bushel.GuardedWallet (Policy State Move makes)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

/-- Each step starts with two arguments, 34 carried words and the guard.
All three programs use this same layout. -/
theorem step_bounds :
    sw.d.Lt 37 ∧ sw.funds.id < 37 ∧ sw.slot.id < 37 ∧ sw.policy.Lt 37 ∧
    sw.keys.Lt 37 ∧ sw.slots.Lt 37 ∧ sw.rest.Lt 37 ∧ sw.keys'.Lt 37 ∧
    sw.slots'.Lt 37 ∧ sw.rest'.Lt 37 := by
  repeat first | decide | constructor

/-- Recover the ten fields exactly as the three programs read them. -/
theorem step_fields {V : Nat → Word} {cs : List Word}
    (hvc : ∀ i < 34, V (2 + i) = cs.getD i 0#64)
    {d : Dg} {funds : Bool} {slot : Word} {policy keys slots rest keys' slots' rest' : Dg}
    (hc : cs = stepWords d funds slot policy keys slots rest keys' slots' rest') :
    sw.d.v V = d ∧ V sw.funds.id = maskOf funds ∧ V sw.slot.id = slot ∧
    sw.policy.v V = policy ∧ sw.keys.v V = keys ∧ sw.slots.v V = slots ∧
    sw.rest.v V = rest ∧ sw.keys'.v V = keys' ∧ sw.slots'.v V = slots' ∧ sw.rest'.v V = rest' := by
  subst cs
  exact ⟨Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)),
    (hvc 4 (by decide)),
    (hvc 5 (by decide)),
    Dg.ext (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide)) (hvc 9 (by decide)),
    Dg.ext (hvc 10 (by decide)) (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)),
    Dg.ext (hvc 14 (by decide)) (hvc 15 (by decide)) (hvc 16 (by decide)) (hvc 17 (by decide)),
    Dg.ext (hvc 18 (by decide)) (hvc 19 (by decide)) (hvc 20 (by decide)) (hvc 21 (by decide)),
    Dg.ext (hvc 22 (by decide)) (hvc 23 (by decide)) (hvc 24 (by decide)) (hvc 25 (by decide)),
    Dg.ext (hvc 26 (by decide)) (hvc 27 (by decide)) (hvc 28 (by decide)) (hvc 29 (by decide)),
    Dg.ext (hvc 30 (by decide)) (hvc 31 (by decide)) (hvc 32 (by decide)) (hvc 33 (by decide))⟩

/-- Only the changed parts have to be opened again. The initial standing
wallet supplies the policy and its hash queries, the entry the outer chain. -/
theorem stands_after {H : Comp} {Q : Asked} {P : Policy} {s t : State}
    {keys' slots' rest' : Dg} {before : Dg} (st : Stands H Q P s before)
    (asked : ChainIn H Q Dg.zero [chain H (policyBlocks H P), keys', slots', rest', walletTag])
    (fits : t.Fits 32) (len : t.slots.length = s.slots.length)
    (key : KeysetIn H Q t.keyset) (req : ∀ x ∈ t.slots, SlotIn H Q x)
    (sl : ChainIn H Q Dg.zero (t.slots.flatMap (slotBlocks H)))
    (ek : keys' = chain H (keysetBlocks t.keyset))
    (es : slots' = chain H (t.slots.flatMap (slotBlocks H)))
    (er : rest' = restOf t) :
    Stands H Q P t (chain H [chain H (policyBlocks H P), keys', slots', rest', walletTag]) := by
  subst keys' slots' rest'
  exact ⟨st.policy, fits, len.trans st.slots,
    ⟨st.asked.guardians, st.asked.posters, st.asked.recovery, st.asked.policy, key, req, sl, asked⟩, rfl⟩

#assert_std_axioms step_bounds step_fields stands_after

end PanZk.Zkvm.WalletBook
