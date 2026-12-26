-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Entry
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Bushel.PqQuorumWalletBook

/-!
# The finite set of compression inputs for a wallet leg

A receiver opens the old wallet and hashes the leg it sees. Those blocks and
the trace's own compression records suffice for the wallet theorem, even
when the step opened only one part of the old commitment.
-/

namespace PanZk.Zkvm.WalletBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmLinks SolanaSquared.Book
open HiddenSponge (turbo)
open PanZk.Bushel.GuardedWallet (Policy State makes moving)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

/-- The blocks in the sponge table and the companions of aligned compressions.
Permutation ports have fifty words and cannot answer a compression query. -/
def traceInputs (T : Trace) : Queries :=
  HiddenSponge.blocks T ++ T.tabs.flatMap fun t =>
    (compile t.1).alignedPorts.flatMap fun p =>
      if isPerm p then [] else (List.range t.2.length).map fun i =>
        let r := compRec T t.1 p i
        (dgAt r 0, dgAt r 4)

theorem mem_traceInputs {T : Trace} {a b r : Dg} (hr : T.spongeRel (a.words ++ b.words ++ r.words)) :
    (a,b) ∈ traceInputs T := by
  rcases hr with ⟨j,hj,e⟩ | ⟨t,ht,p,hp,np,i,hi,e⟩ | ⟨t,ht,p,hp,perm,w,hw,e⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by rw [← e]; rfl⟩)
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨p, hp, ?_⟩⟩
    rw [if_neg np]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [← e]; rfl⟩
  · have len := congrArg List.length e
    simp only [List.length_map, show p.vals.length = 50 from perm, Dg.words,
      List.length_append, List.length_cons, List.length_nil] at len
    omega

/-- Every digest needed to recompute the commitment, including the keysets
named by outstanding recovery requests. -/
def openingInputs (P : Policy) (s : State) : Queries :=
  let inputs := chainInputs turbo Dg.zero
  inputs (P.guardians.flatMap guardianBlocks) ++
  (inputs (P.posters.flatMap fun d => [dgB d]) ++
  (inputs (formulaBlocks P.recovery) ++
  (inputs (policyBlocks turbo P) ++
  (inputs (keysetBlocks s.keyset) ++
  ((s.slots.flatMap fun x => x.request.toList.flatMap fun r => inputs (keysetBlocks r.newKeyset)) ++
  (inputs (s.slots.flatMap (slotBlocks turbo)) ++ inputs (walletBlocks turbo P s)))))))

theorem opening_coverage {Q : Asked} {P : Policy} {s : State} (h : Covers Q (openingInputs P s)) :
    CommitIn turbo Q P s := by
  unfold openingInputs at h
  obtain ⟨g, h⟩ := h.split
  obtain ⟨p, h⟩ := h.split
  obtain ⟨r, h⟩ := h.split
  obtain ⟨pol, h⟩ := h.split
  obtain ⟨k, h⟩ := h.split
  obtain ⟨req, h⟩ := h.split
  obtain ⟨sl, all⟩ := h.split
  refine ⟨g.chain, p.chain, r.chain, pol.chain, k.chain, ?_, sl.chain, all.chain⟩
  intro x hx y hy
  exact Covers.chain fun a b h => req _ _ (List.mem_flatMap.mpr
    ⟨x, hx, List.mem_flatMap.mpr ⟨y, Option.mem_toList.mpr hy, h⟩⟩)

def walletAsked (T : Trace) (P : Policy) (s : State) (leg : List Dg) : Asked :=
  fun a b => (a,b) ∈ traceInputs T ++ (openingInputs P s ++ chainInputs turbo Dg.zero leg)

theorem Wired.for_wallet {T : Trace} {P : Policy} {s : State} {leg : List Dg}
    (h : Wired T (chain turbo leg)) (hp : P.Fits 32) (hs : s.Fits 32)
    (slots : s.slots.length = P.posters.length) :
    let Q := walletAsked T P s leg
    Accepted Q T (chain turbo leg) ∧ Stands turbo Q P s (commit turbo P s) ∧
      ChainIn turbo Q Dg.zero leg := by
  intro Q
  have cov : Covers Q (traceInputs T ++ (openingInputs P s ++ chainInputs turbo Dg.zero leg)) :=
    fun _ _ h => h
  obtain ⟨trace, rest⟩ := cov.split
  obtain ⟨wallet, leg⟩ := rest.split
  exact ⟨⟨h, fun _ _ _ hr => trace _ _ (mem_traceInputs hr)⟩,
    ⟨hp, hs, slots, opening_coverage wallet, rfl⟩, leg.chain⟩

/-- A trace for this particular leg authorizes a step of the receiver's wallet
to the advertised commitment, or two queried inputs clash or one hashes to zero. -/
def Authorizes : Prop :=
  ∀ (T : Trace) (P : Policy) (s : State) (tx key com : Dg) (d0 a d1 : Word) (vk inst : Dg) (nonce slot : Word),
    let leg := legOf tx key com d0 a d1 (commit turbo P s) vk inst nonce slot
    let Q := walletAsked T P s leg
    P.Fits 32 → s.Fits 32 → s.slots.length = P.posters.length → Wired T (chain turbo leg) →
      (∃ t m ap, makes pq P slot.toNat (signedBytes (chain turbo leg)) (moving (deltasOf d0 a d1)) s m ap = some t ∧
        Stands turbo Q P t com) ∨ Broken turbo Q

theorem accepted_authorizes (sound : ∀ {Q : Asked} {T : Trace} {d : Dg},
    Accepted Q T d → ¬ Broken turbo Q → Says turbo Q pq d) : Authorizes := by
  intro T P s tx key com d0 a d1 vk inst nonce slot leg Q hp hs slots wired
  by_cases nb : Broken turbo Q
  · exact .inr nb
  obtain ⟨acc, st, asked⟩ := wired.for_wallet hp hs slots
  exact .inl (says_step nb asked st (sound acc nb))

#assert_std_axioms mem_traceInputs opening_coverage Wired.for_wallet accepted_authorizes

end PanZk.Zkvm.WalletBook
