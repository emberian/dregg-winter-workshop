-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Meaning
import PanZk.Zkvm.DirectoryWebAttestedChild.Signed
import PanZk.Zkvm.DirectoryWebAttestedChild.Challenge

/-! # Recovering the policy chosen by the directory account

The four possible slots are pinned, even when fewer are active. Decode
only the active prefix, in the same order as the quorum verifier.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (dgBytes)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (wd wd_shift)
open PanZk.WitnessedCall (ofU8)
set_option autoImplicit false

/-- Decode the four policy words and the active prefix of the four pinned key digests. -/
def pinnedPolicy (policy p0 p1 p2 p3 : Dg) : WebPolicy :=
  ⟨([p0,p1,p2,p3].take policy.b.toNat).map (fun d => ofU8 (dgBytes d)),
   policy.a.toNat, policy.c.toNat, policy.d.toNat⟩

variable {sp : SpongeRel} {H : Comp} {Q : Asked} {mem : Heap} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

theorem WebEntryFacts.pinnedPolicy_eq (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {policy p0 p1 p2 p3 : Dg}
    (hp : v.blk 12 = policy) (h0 : v.blk 13 = p0) (h1 : v.blk 14 = p1)
    (h2 : v.blk 15 = p2) (h3 : v.blk 16 = p3)
    (bound : (v.x 49).toNat ≤ 4) :
    arenaPolicy (shifted mem (v.x 68)) (v.x 49) (v.x 48) (v.x 50) (v.x 51) =
      pinnedPolicy policy p0 p1 p2 p3 := by
  have words := f.seatWords h0 h1 h2 h3
  subst policy
  unfold arenaPolicy pinnedPolicy
  have len : ([p0,p1,p2,p3].take (v.blk 12).b.toNat).length = (v.x 49).toNat := by
    rw [List.length_take]
    exact Nat.min_eq_left bound
  have pins : (List.range (v.x 49).toNat).map (fun i => ofU8 (seat (shifted mem (v.x 68)) i)) =
      ([p0,p1,p2,p3].take (v.blk 12).b.toNat).map (fun d => ofU8 (dgBytes d)) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, len])
    intro i hi _
    have il : i < (v.x 49).toNat := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, seat]
    rw [array32, wd_shift, wd_shift, wd_shift, wd_shift]
    rw [words _ (by omega), words _ (by omega), words _ (by omega), words _ (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  rw [pins] <;> rfl

/-- Open all nested commitments. The last block is the web descriptor
pin itself. This is separate from identifying the verifier in the parent. -/
theorem WebEntryFacts.pins_eq (f : WebEntryFacts sp H Q mem pre cfg ret v)
    (nb : ¬ Book.Broken H Q)
    (policy p0 p1 p2 p3 webPin top home treasury lease roster credShape editPin gatePin studioPin : Dg)
    (hPin : cfg = chain H [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin])
    (hAskWeb : ChainIn H Q Dg.zero [policy, p0, p1, p2, p3, webPin])
    (hAskDir : ChainIn H Q Dg.zero [top, home, treasury, lease, roster, chain H [policy, p0, p1, p2, p3, webPin]])
    (hAskAuth : ChainIn H Q Dg.zero [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape])
    (hAskCfg : ChainIn H Q Dg.zero [chain H [chain H [top, home, treasury, lease, roster,
        chain H [policy, p0, p1, p2, p3, webPin]], credShape], editPin, gatePin, studioPin]) :
    v.blk 12 = policy ∧ v.blk 13 = p0 ∧ v.blk 14 = p1 ∧ v.blk 15 = p2 ∧ v.blk 16 = p3 ∧ v.blk 4 = webPin := by
  have c1 := chain_eq nb f.cfgChain hAskCfg (f.cfgVal.symm.trans hPin)
  have c2 := chain_eq nb f.authChain hAskAuth (f.authVal.symm.trans (List.cons.inj c1).1)
  have c3 := chain_eq nb f.dirChain hAskDir (f.dirVal.symm.trans (List.cons.inj c2).1)
  simp only [List.cons.injEq, eq_self, and_true] at c3
  have c4 := chain_eq nb f.webChain hAskWeb c3.2.2.2.2.2
  simpa only [List.cons.injEq, eq_self, and_true] using c4

#assert_std_axioms WebEntryFacts.pinnedPolicy_eq WebEntryFacts.pins_eq
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
