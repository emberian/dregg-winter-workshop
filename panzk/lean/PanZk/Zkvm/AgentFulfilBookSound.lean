-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBookFacts
import PanZk.Zkvm.AgentFulfilBookBound
import PanZk.Zkvm.PublicHttpsSound
import PanZk.Zkvm.SovereignBook.Lists
import PanZk.Zkvm.SolanaSquaredClosingBound

/-! # The agent-specific regions and the two-descriptor bound key

Region 29 shares the ordinary agent's deletion proof. Entry composition
takes the inner quorum proof, entry VC and five reader VCs as hypotheses.
The bound leg may select either descriptor. Only the second case supplies
a run of this book.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (IsPerm)

set_option autoImplicit false
set_option maxRecDepth 4096
variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- Induction over the execution, with no restriction on recursion depth. -/
theorem entry_sound (hb : PublicHttps.HasPublicHttps book cWordsDg)
    {inner : RegionContract} (pq : PublicHttps.QuorumProofs sponge inner) (hs : IsComp H Q sponge)
    {E : RegionContract} {R : Nat → RegionContract}
    (pr : PublicHttps.ReaderProofs book cWordsDg sponge (PublicHttps.contracts book H Q inner R))
    (pe : RegionSatisfiesContract book sponge (contracts H Q E (PublicHttps.contracts book H Q inner R)) entrySrc)
    {mem : Heap} {r : SRec} (hd : BookSem book mem sponge r)
    (he : r.region = 0#64) (ok : r.status = 0#64) :
    E mem r.arg0 r.arg1 r.carry r.ret := by
  have hu := agentFulfil_unique
  suffices hall : ContractCallOk (book := book) (contracts H Q E (PublicHttps.contracts book H Q inner R)) mem r by
    have h := hall ok
    rw [he] at h
    exact h
  clear he ok
  induction hd with
  | mk r calls runs children ih =>
    intro hok
    by_cases localId : r.region.toNat = 0 ∨ r.region.toNat = 29
    · obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
      have hId : r.region.toNat = src.regionId := by
        rw [← hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (uniqueRegionIds_lt hu src hm)]
      rw [hId] at localId
      have reg : RegionSatisfiesContract book sponge (contracts H Q E (PublicHttps.contracts book H Q inner R)) src := by
        rcases localId with h | h
        · have hmem : entrySrc ∈ book.srcs :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
          have eq := uniqueRegionIds_eq_of_bv hu src hm entrySrc hmem (by rw [h, entrySrc, PublicHttps.regionC_id]; rfl)
          rw [eq]
          exact pe
        · have hmem : withoutSrc ∈ book.srcs := List.mem_append_right _ (List.mem_cons_self ..)
          have eq := uniqueRegionIds_eq_of_bv hu src hm withoutSrc hmem (by rw [h, withoutSrc, PublicHttps.regionC_id]; rfl)
          rw [eq]
          exact without_region hs E (PublicHttps.contracts book H Q inner R)
      rw [hId, ← ret]
      apply reg mem r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans hok)
      intro qr hqr
      refine ⟨env _ hqr, fun c hcr => ih c ?_⟩
      rw [← hf]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    · rw [contracts, if_neg (fun h => localId (.inl h)), if_neg (fun h => localId (.inr h))]
      exact PublicHttps.publicHttps_sound hb pq hs pr (.mk r calls runs children) hok

/-- Specialize the entry proof to the same execution selected by the closing descriptor.
The caller supplies the region proofs for the entry and the five readers. -/
theorem entry_of_fulfil
    (hq : PanZk.Zkvm.FpPcsLink.relocatable ridQuorum PanZk.WitnessedCall.Quorum.book = true)
    (hr : PanZk.Zkvm.FpPcsLink.relocatable ridRecord PanZk.WitnessedCall.RecordBook.recordBook = true)
    {inner : RegionContract} (pq : ∀ sp, IsPerm sp → IsComp H Q sp → PublicHttps.QuorumProofs sp inner)
    {E : RegionContract} {R : Nat → RegionContract}
    (pr : ∀ sp, IsPerm sp → IsComp H Q sp →
      PublicHttps.ReaderProofs book cWordsDg sp (PublicHttps.contracts book H Q inner R))
    (pe : ∀ sp, IsPerm sp → IsComp H Q sp →
      RegionSatisfiesContract book sp (contracts H Q E (PublicHttps.contracts book H Q inner R)) entrySrc)
    {S : Nat → Word} (run : SaysFulfil H Q S) :
    ∃ mem sp r, IsPerm sp ∧ IsComp H Q sp ∧ BookSem book mem sp r ∧
      r.region = 0#64 ∧ r.status = 0#64 ∧ S = statement mem r ∧ E mem r.arg0 r.arg1 r.carry r.ret := by
  obtain ⟨mem, sp, r, hp, hs, hd, he, hok, hS⟩ := run
  exact ⟨mem, sp, r, hp, hs, hd, he, hok, hS,
    entry_sound (E := E) (R := R) (inner := inner) (agentFulfil_hasPublicHttps hq hr)
      (pq sp hp hs) hs (pr sp hp hs) (pe sp hp hs) hd he hok⟩

#assert_std_axioms entry_sound entry_of_fulfil

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
