-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabTop
import PanZk.Zkvm.SolanaSquaredClosingVenue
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

#assert_std_axioms program_leg

end SolanaLift.Surface.MosaicLeg
