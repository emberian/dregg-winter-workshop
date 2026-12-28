-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# The fixed native port at a frozen root

The existing account names one wallet-authority descriptor, seven policy blocks
and asset zero. Its state has four blocks. A frozen withdrawal is for what is
left of the native balance, even if the live wallet is frozen. All three device
trees sign on the last leaf, outside the range of any live approval. What they
sign names the recorded balance and says nothing of what is left of it.
-/

namespace PanZk.Zkvm.FrozenPort
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def shape : Dg := ⟨0xa7aa73df61c3efb0#64, 0x936085c7186f5330#64, 0x248468157e8081a4#64, 0x77c77debb3386a50#64⟩

structure Policy where
  charter : Dg
  a : Dg
  b : Dg
  c : Dg
  payee : Dg
  caps : Dg
  limits : Dg

def Policy.blocks (t : Policy) : List Dg := [t.charter, t.a, t.b, t.c, t.payee, t.caps, t.limits]

def Policy.Valid (t : Policy) : Prop :=
  t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c ∧ t.a ≠ Dg.zero ∧ t.b ≠ Dg.zero ∧ t.c ≠ Dg.zero ∧
  t.payee ≠ Dg.zero ∧ t.caps.a ≠ 0#64 ∧ t.limits.a ≠ 0#64 ∧
  t.caps.a.toNat < lim ∧ t.caps.b.toNat < lim ∧ t.caps.c.toNat < lim ∧ t.caps.d.toNat < lim ∧
  t.limits.a.toNat < lim ∧ t.limits.b.toNat < lim

def Policy.key (H : Comp) (t : Policy) : Dg :=
  Closing.boundKey H (chain H [shape]) (chain H t.blocks) 0#64

structure State where
  wallet : Dg
  counters : Dg
  times : Dg
  amounts : Dg

def State.blocks (s : State) : List Dg := [s.wallet, s.counters, s.times, s.amounts]

/-- The words checked by the port handler, before wrapping in `consentFor`. -/
def scope (root account vk cm : Dg) (nonce amount slot : Word) : List Dg :=
  [⟨0x5741504558495431#64, 0#64, 0#64, 0#64⟩, root, account, vk, cm, ⟨nonce, amount, slot, 0#64⟩]

def message (H : Comp) (vault root account vk cm payee : Dg) (nonce amount slot : Word) : Dg :=
  consentFor H vault (chain H (scope root account vk cm nonce amount slot)) payee

def Approved (H : Comp) (Q : Asked) (device msg : Dg) : Prop :=
  ∃ sig path, SigOk H Q device lastKey msg sig path

def record (account vk cm : Dg) (nonce : Word) (pt : Dg) : List Dg :=
  [account, vk, ⟨tagPlain, nonce, 0#64, 0#64⟩, Dg.zero, cm, pt]

/-- Facts read from the ledger and the three completed consent runs.
The signature index is independent of the account's live nonce. -/
structure Checked (H : Comp) (Q : Asked) (vault root account : Dg) (t : Policy) (s : State)
    (nonce slot : Word) (pt : Dg) : Prop where
  opens : Opens H Q root (slotOf account) (record account (t.key H) (chain H s.blocks) nonce pt)
  clock : Clock H Q root slot
  tag : pt.a = 1#64 ∨ pt.a = 2#64
  positive : 0 < pt.b.toNat
  small : pt.b.toNat < lim
  valid : t.Valid
  names : ChainIn H Q Dg.zero [shape]
  terms : ChainIn H Q Dg.zero t.blocks
  key : ChainIn H Q (Closing.boundHead 0#64) (Closing.provenBlocks (chain H [shape]) (chain H t.blocks))
  state : ChainIn H Q Dg.zero s.blocks
  scopeIn : ChainIn H Q Dg.zero (scope root account (t.key H) (chain H s.blocks) nonce pt.b slot)
  consent : ChainIn H Q Dg.zero [vault, chain H (scope root account (t.key H) (chain H s.blocks) nonce pt.b slot),
    t.payee, ⟨10#64, 0#64, 0#64, 0#64⟩]
  approvals : ∀ k ∈ [t.a, t.b, t.c],
    Approved H Q k (message H vault root account (t.key H) (chain H s.blocks) t.payee nonce pt.b slot)

variable {H : Comp} {Q : Asked} {vault root account : Dg} {t : Policy} {s : State} {nonce slot : Word} {pt : Dg}

theorem reserved {n : Nat} (live : n % 2 ^ keyDepth < legKeys) : n % 2 ^ keyDepth ≠ lastKey :=
  Nat.ne_of_lt (Nat.lt_trans live (by decide))

theorem Checked.whole (c : Checked H Q vault root account t s nonce slot pt) :
    lamportsOf (record account (t.key H) (chain H s.blocks) nonce pt) = pt.b.toNat := by
  rcases c.tag with h | h <;> simp [record, lamportsOf, tagPlain, h]

/-- A second opening of the same record cannot change the devices, the payee,
the live counters, the amount, or the private wallet commitment. -/
theorem Checked.unique (nb : ¬ Broken H Q) (c : Checked H Q vault root account t s nonce slot pt)
    {t' : Policy} {s' : State} {n' l' : Word} {p' : Dg} (c' : Checked H Q vault root account t' s' n' l' p') :
    t = t' ∧ s = s' ∧ nonce = n' ∧ pt = p' := by
  have e := opened_unique nb c.opens c'.opens
  simp only [record, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
  obtain ⟨_, ht, _⟩ := Closing.boundKey_inj nb c.names c'.names c.key c'.key e.1
  have et := chain_eq nb c.terms c'.terms ht
  have es := chain_eq nb c.state c'.state e.2.2.1
  refine ⟨?_, ?_, e.2.1, e.2.2.2⟩
  · cases t; cases t'; simpa [Policy.blocks] using et
  · cases s; cases s'; simpa [State.blocks] using es

/-- The same signed word cannot authorize another vault, root, address,
live nonce or payout. A changed account commitment also changes the word. -/
theorem Checked.signed_once (nb : ¬ Broken H Q) (c : Checked H Q vault root account t s nonce slot pt)
    {v' r' a' : Dg} {t' : Policy} {s' : State} {n' l' : Word} {p' : Dg}
    (c' : Checked H Q v' r' a' t' s' n' l' p')
    (e : message H vault root account (t.key H) (chain H s.blocks) t.payee nonce pt.b slot =
      message H v' r' a' (t'.key H) (chain H s'.blocks) t'.payee n' p'.b l') :
    vault = v' ∧ root = r' ∧ account = a' ∧ t = t' ∧ s = s' ∧ nonce = n' ∧ pt = p' ∧ slot = l' := by
  have outer := chain_eq nb c.consent c'.consent e
  simp only [List.cons.injEq, and_true] at outer
  have inner := chain_eq nb c.scopeIn c'.scopeIn outer.2.1
  simp only [scope, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at inner
  obtain ⟨rfl, rfl, _, _, _, _, he⟩ := inner
  obtain rfl := outer.1
  obtain ⟨ht, hs, hn, hp⟩ := c.unique nb c'
  exact ⟨rfl, rfl, rfl, ht, hs, hn, hp, he⟩

#assert_std_axioms reserved Checked.whole Checked.unique Checked.signed_once

end PanZk.Zkvm.FrozenPort
