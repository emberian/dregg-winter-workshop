-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabTop
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.MosaicVkRegistry
import Dsig.Tactics.StdAxioms

/-! # Reading a registered program leg as a Surface call

The descriptor relation below is the interface required of a child proof.
It names the rows and their public words, without assuming that the
source program runs. Extracting that relation from a transparent proof
of the emitted state book is a separate obligation.
-/

namespace SolanaLift.Surface.MosaicLeg

open Dsig.Compiler PanZk.Zkvm.MosaicVkRegistry
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Closing
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt settledAt instAt outsAt)
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

def terms (c : SlabCall.Circuit) : Dg :=
  let vk := MosaicVk.circuitMosaicVk c
  let w := fun i => packWord64LE ((vk.drop i).take 8)
  ⟨w 0, w 8, w 16, w 24⟩

def stateRoot (H : Comp) (xs : List Word) : Dg :=
  let w := fun i => xs.getD i 0#64
  chainFrom H ⟨w64 xs.length, 0#64, 0#64, 0#64⟩
    ((List.range ((xs.length + 3) / 4)).map fun i =>
      ⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3)⟩)

/-- The public record of an accepted state-only call under this layout. -/
def Rows (H : Comp) (c : SlabCall.Circuit) (L : Layout) (S : Nat → Word) : Prop :=
  ∃ (args pre post : List Word) (w : Nat → Word),
    args.length = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
    checkBaseSat c.base (args ++ pre ++ post) w = true ∧
    Gains S (stateRoot H pre) (stateRoot H post) (terms c) 0#64 0#64

/-- In the closing book the account pins both the names and the complete
Mosaic terms. A leg under this key is an actual transition of the source
program and cannot debit either custody port. -/
theorem program_leg {H : Comp} {Q : Asked} (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {p : Program} {n : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (compiled : p.compileSlab n L = .ok (c, ds))
    {G : GuestMem} (flat : Flat G) (size : G.input.data.size = 8 * L.length)
    {names : List Dg} (hn : ChainIn H Q Dg.zero names)
    (hk : ChainIn H Q (provenHead 0#64) (provenBlocks (chain H names) (terms c)))
    {Says : Dg → (Nat → Word) → Prop}
    (rows : ∀ name ∈ names, ∀ S, Says name S → Rows H c L S)
    {S : Nat → Word} {before after : Dg} {cash asset amount : Word}
    (leg : ProvenBy H Q Says S (provenKey H (chain H names) (terms c) 0#64) before after cash asset amount) :
    asset = 0#64 ∧ cash = 0#64 ∧ amount = 0#64 ∧
    ∃ args pre post : List Word, args.length = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
      before = stateRoot H pre ∧ after = stateRoot H post ∧
      p.meaning ToSlab.noCalls n (L.guest G args pre) = .ok (L.guest G args post) := by
  obtain ⟨names', terms', name, key, hk', hn', mem, says, gains⟩ := leg
  obtain ⟨rfl, _, zero⟩ := provenKey_inj nb hn hn' hk hk' key
  obtain ⟨args, pre, post, w, ha, hp, hq, sat, bound⟩ := rows name mem S says
  refine ⟨zero.symm, gains.lamports.symm.trans bound.lamports, gains.amount.symm.trans bound.amount,
    args, pre, post, ha, hp, hq, gains.before.symm.trans bound.before, gains.after.symm.trans bound.after, ?_⟩
  apply (Program.compileSlab_iff_meaning compiled flat size ha hp hq).mp
  exact ⟨w, (Program.compileSlab_base compiled _ _).mpr ((checkBaseSat_eq_true_iff _ _ _).mp sat)⟩

/-- The last sixteen arguments of a custody call in the emitted order. -/
def boundContext (tx key inst : Dg) (nonce slot cash amount : Word) : List Word :=
  tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount]

theorem boundContext_length (tx key inst : Dg) (nonce slot cash amount : Word) :
    (boundContext tx key inst nonce slot cash amount).length = 16 := by
  simp [boundContext, Dg.words]

/-- The descriptor relation for port calls, including the exact location
reported in outputs 3 through 16. -/
def PortRows (H : Comp) (c : SlabCall.Circuit) (L : Layout) (asset : Word)
    (S : Nat → Word) : Prop :=
  ∃ (args pre post : List Word) (tx key inst : Dg) (nonce slot cash amount : Word) (w : Nat → Word),
    args.length + 16 = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
    Small cash ∧ Small amount ∧ (asset = 0#64 → amount = 0#64) ∧
    checkBaseSat c.base ((args ++ boundContext tx key inst nonce slot cash amount) ++ pre ++ post) w = true ∧
    Gains S (stateRoot H pre) (stateRoot H post) (terms c) cash amount ∧
    Where S tx key inst nonce slot

/-- At the row interpretation of the registered descriptor, the Surface
program reads the very transaction, account, nonce, slot and instance of
the ledger leg. Both signed gains are among its checked input words. -/
theorem program_port_leg {H : Comp} {Q : Asked} (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {p : Program} {n : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (compiled : p.compileSlab n L = .ok (c, ds))
    {G : GuestMem} (flat : Flat G) (size : G.input.data.size = 8 * L.length)
    {names : List Dg} {token : Word} (hn : ChainIn H Q Dg.zero names)
    (hk : ChainIn H Q (boundHead token) (provenBlocks (chain H names) (terms c)))
    {S : Nat → Word} {inst tx account before after : Dg} {cash asset amount nonce slot : Word}
    (leg : BoundBy H Q (fun _ => PortRows H c L token) S inst tx (boundKey H (chain H names) (terms c) token) account before after cash asset amount nonce slot) :
    asset = token ∧ Small cash ∧ Small amount ∧ (asset = 0#64 → amount = 0#64) ∧
    ∃ args pre post : List Word, args.length + 16 = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
      before = stateRoot H pre ∧ after = stateRoot H post ∧
      p.meaning ToSlab.noCalls n (L.guest G (args ++ boundContext tx account inst nonce slot cash amount) pre) =
        .ok (L.guest G (args ++ boundContext tx account inst nonce slot cash amount) post) := by
  obtain ⟨names', terms', name, key, hk', hn', mem, says, gains, loc⟩ := leg
  obtain ⟨rfl, _, rfl⟩ := boundKey_inj nb hn hn' hk hk' key
  obtain ⟨args, pre, post, tx', acct', inst', nonce', slot', d0, d1, w, ha, hp, hq, s₀, s₁, native, sat, bound, loc'⟩ :=
    says
  have e₀ : cash = d0 := gains.lamports.symm.trans bound.lamports
  have e₁ : amount = d1 := gains.amount.symm.trans bound.amount
  have etx : tx = tx' := loc.tx.symm.trans loc'.tx
  have eacct : account = acct' := loc.key.symm.trans loc'.key
  have einst : inst = inst' := loc.inst.symm.trans loc'.inst
  have enonce : nonce = nonce' := loc.nonce.symm.trans loc'.nonce
  have eslot : slot = slot' := loc.slot.symm.trans loc'.slot
  rw [e₀, e₁, etx, eacct, einst, enonce, eslot]
  refine ⟨rfl, s₀, s₁, native, args, pre, post, ha, hp, hq,
    gains.before.symm.trans bound.before, gains.after.symm.trans bound.after, ?_⟩
  have len : (args ++ boundContext tx' acct' inst' nonce' slot' d0 d1).length = L.args := by
    rw [List.length_append, boundContext_length]; exact ha
  apply (Program.compileSlab_iff_meaning compiled flat size len hp hq).mp
  exact ⟨w, (Program.compileSlab_base compiled _ _).mpr ((checkBaseSat_eq_true_iff _ _ _).mp sat)⟩

/-- The salt opened by the payment variant, in the same order as
`step::span::recursive::mosaic::program_salt`. -/
def paymentBlocks (account vk before after : Dg) (nonce cash asset amount : Word) : List Dg :=
  [⟨0x3154524f50515353#64, 0#64, 0#64, 0#64⟩, account, vk, before, after, ⟨nonce, cash, asset, amount⟩]

/-- A one- or two-leg payment without exits. The hash queries are those
needed to read the transaction and the program's state change from it. -/
def OpensPayment (H : Comp) (Q : Asked) (tx account vk before after : Dg) (nonce cash asset amount : Word)
    (peer : Option Dg) : Prop :=
  let blocks := paymentBlocks account vk before after nonce cash asset amount
  let salt := chain H blocks
  let keys := H salt Dg.zero :: account :: peer.toList
  ChainIn H Q Dg.zero blocks ∧ Q salt Dg.zero ∧ ChainIn H Q Dg.zero keys ∧ chain H keys = tx

/-- A counterparty who signed this transaction cannot be given a different
program transition, even if both transitions would satisfy the circuit.
As in `program_port_leg`, extraction of the relation is separate. -/
theorem payment_opening_unique {H : Comp} {Q : Asked}
    (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {tx k v b a k' v' b' a' : Dg} {n l t m n' l' t' m' : Word} {p p' : Option Dg}
    (signed : OpensPayment H Q tx k v b a n l t m p)
    (opened : OpensPayment H Q tx k' v' b' a' n' l' t' m' p') :
    k = k' ∧ v = v' ∧ b = b' ∧ a = a' ∧ n = n' ∧ l = l' ∧ t = t' ∧ m = m' ∧ p = p' := by
  obtain ⟨hs, hq, hk, ht⟩ := signed
  obtain ⟨hs', hq', hk', ht'⟩ := opened
  have txeq := chain_eq nb hk hk' (ht.trans ht'.symm)
  have heq := List.cons.inj txeq
  have salt := (block_inj nb hq hq' heq.1).1
  have fields := chain_eq nb hs hs' salt
  simp only [paymentBlocks, List.cons.injEq, Dg.mk.injEq, true_and, and_true] at fields
  obtain ⟨ek, ev, eb, ea, en, el, et, em⟩ := fields
  refine ⟨ek, ev, eb, ea, en, el, et, em, ?_⟩
  have peers := (List.cons.inj heq.2).2
  have e := congrArg List.head? peers
  cases p <;> cases p' <;> exact e

#assert_std_axioms program_leg program_port_leg boundContext_length payment_opening_unique

end SolanaLift.Surface.MosaicLeg
