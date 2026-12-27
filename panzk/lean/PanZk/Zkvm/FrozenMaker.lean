-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookSound
import PanZk.Bushel.GuardedWallet

/-! A maker leaves by the number of its slot. The ring is in the key, the slot in the state.
The maker is an account, whose current signer the receipt program reads at the same root.
`Lob.orderbook_backed` preserves the bound used here across a trade. -/

namespace PanZk.Zkvm.FrozenMaker
open SolanaSquared.Book ProofFission.Lob
open PanZk.Bushel.PqSmartWallet (le)
open PanZk.Bushel.GuardedWallet (digest50 num)

set_option autoImplicit false

structure Ring where
  program : BitVec 384
  terms : Dg
  asset : Word
  accounts : List Dg

/-- The step ledger takes the first 32 bytes of `LobKey::digest`. -/
def Ring.vk (r : Ring) : Dg :=
  dgOf (num (digest50 "solana-squared.vk.fissioned-orderbook/v1"
    [le 48 r.program.toNat, le 32 r.terms.nat ++ le 8 r.asset.toNat, r.accounts.flatMap fun k => le 50 k.nat]))

/-- The slot is zero based. Maker zero is reserved for a vacant slot. -/
structure Due (b : Orderbook) (ring : Ring) (i : Nat) (owner : Dg) (n : Nat) : Prop where
  size : b.slots.length = 8
  slot : ∃ s, b.slots[i]? = some s ∧ 0 < s.maker ∧ ring.accounts[s.maker - 1]? = some owner ∧ n = s.quoteIn
  positive : 0 < n

/-- The recipient can change between attempts. The slot still has just one maker and one amount. -/
theorem unique {b : Orderbook} {r : Ring} {i n n' : Nat} {k k' : Dg}
    (a : Due b r i k n) (a' : Due b r i k' n') : k = k' ∧ n = n' := by
  obtain ⟨s, h, _, m, e⟩ := a.slot
  obtain ⟨t, h', _, m', e'⟩ := a'.slot
  obtain rfl := Option.some.inj (h.symm.trans h')
  exact ⟨Option.some.inj (m.symm.trans m'), e.trans e'.symm⟩

/-- Every maker can be paid in full. Neither trading fees nor token reserves fund the quotes. -/
theorem covered {b : Orderbook} {r : Ring} {i n port : Nat} {k : Dg} (claim : Due b r i k n)
    (h : Backed b) (funded : b.reserves.lamports ≤ port) : n ≤ quoteAll b.slots ∧ quoteAll b.slots ≤ port := by
  obtain ⟨s, at_, _, _, rfl⟩ := claim.slot
  exact ⟨le_sum Slot.quoteIn at_, Nat.le_trans h.quote funded⟩

/-- A bid for three at a half lamport, and four lamports due on the ask. -/
theorem two_slots :
    let b : Orderbook := ⟨⟨6, 1, 0, 0⟩, 2, [⟨1, 500000, 3, 0, 0, false⟩, ⟨2, 1000000, 1, 1, 4, true⟩] ++ List.replicate 6 .free⟩
    let r : Ring := ⟨0, Dg.zero, 1, [dgOf 10, dgOf 11]⟩
    Due b r 0 (dgOf 10) 2 ∧ Due b r 1 (dgOf 11) 4 ∧ Backed b ∧ b.reserves.lamports ≤ 6 ∧ quoteAll b.slots = 6 := by
  refine ⟨⟨rfl, ⟨_, rfl, by decide, rfl, by decide⟩, by decide⟩, ⟨rfl, ⟨_, rfl, by decide, rfl, by decide⟩, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

#assert_std_axioms unique covered two_slots

end PanZk.Zkvm.FrozenMaker
