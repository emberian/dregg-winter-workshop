-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.PublicHttpsRecords

/-! # Public HTTPS regions 1 through 28

The caller supplies the inner quorum proof and the five response reader proofs. Relocated internal calls need
no per-region proofs in the enclosing book. The induction below never
assumes anything about an entry or other siblings of the public regions.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp)
open PanZk.Zkvm.MlDsaBook (IsPerm)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- The three externally called locations of the two relocated books and the
five response readers. Auxiliary locations are private to the two base books. -/
def contracts (big : SemBook) (H : Comp) (Q : Asked) (entry : RegionContract) (readers : Nat → RegionContract) :
    BookContracts big := fun i =>
  if i = 1 then quorumAtC entry
  else if i = 2 then spongeAtC
  else if i = 19 then recordAtC H
  else if 24 ≤ i ∧ i ≤ 28 then readers i
  else fun _ _ _ _ _ => True

structure ReaderProofs (big : SemBook) (cell : Nat) (sponge : SpongeRel)
    (K : BookContracts big) : Prop where
  tree : RegionSatisfiesContract big sponge K (SemM.regionC ridTree "pqtlsn_tree" 1 5 treeProg)
  record : RegionSatisfiesContract big sponge K (SemM.regionC ridRecLeaf "pqtlsn_record" 1 3 recordProg)
  leaf : RegionSatisfiesContract big sponge K (SemM.regionC ridDataLeaf "pqtlsn_leaf" 1 3 leafProg)
  http : RegionSatisfiesContract big sponge K (SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg)
  json : RegionSatisfiesContract big sponge K
    (SemM.regionC ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg cell))

private theorem readers_sound (hb : HasPublicHttps big cell) {K : BookContracts big}
    (pr : ReaderProofs big cell sponge K) {src : SemSrc} (hm : src ∈ big.srcs)
    (hr : 24 ≤ src.regionId % 2 ^ 64 ∧ src.regionId % 2 ^ 64 ≤ 28) :
    src.regionId % 2 ^ 64 = src.regionId ∧ RegionSatisfiesContract big sponge K src := by
  have h : src.regionId % 2 ^ 64 = 24 ∨ src.regionId % 2 ^ 64 = 25 ∨
      src.regionId % 2 ^ 64 = 26 ∨ src.regionId % 2 ^ 64 = 27 ∨ src.regionId % 2 ^ 64 = 28 := by omega
  rcases h with h | h | h | h | h
  · rw [hb.onlyTree src hm h]; exact ⟨by rw [regionC_id]; rfl, pr.tree⟩
  · rw [hb.onlyRecLeaf src hm h]; exact ⟨by rw [regionC_id]; rfl, pr.record⟩
  · rw [hb.onlyDataLeaf src hm h]; exact ⟨by rw [regionC_id]; rfl, pr.leaf⟩
  · rw [hb.onlyHttpHead src hm h]; exact ⟨by rw [regionC_id]; rfl, pr.http⟩
  · rw [hb.onlyJsonExtract src hm h]; exact ⟨by rw [regionC_id]; rfl, pr.json⟩

theorem publicHttps_sound (hb : HasPublicHttps big cell)
    {entry : RegionContract} (pq : QuorumProofs sponge entry) (hs : IsComp H Q sponge) {readers : Nat → RegionContract}
    (pr : ReaderProofs big cell sponge (contracts big H Q entry readers))
    {mem : Heap} {r : SRec} (hd : BookSem big mem sponge r) :
    ContractCallOk (book := big) (contracts big H Q entry readers) mem r := by
  induction hd with
  | mk r calls runs children ih =>
    intro hok
    have der : BookSem big mem sponge r := .mk r calls runs children
    by_cases h1 : r.region.toNat = 1
    · rw [h1]
      exact quorumAt_sound hb pq der (BitVec.eq_of_toNat_eq h1) hok
    by_cases h2 : r.region.toNat = 2
    · rw [h2]
      exact spongeAt_sound hb pq der (BitVec.eq_of_toNat_eq h2) hok
    by_cases h19 : r.region.toNat = 19
    · rw [h19]
      exact recordAt_sound hb hs der (BitVec.eq_of_toNat_eq h19) hok
    by_cases hr : 24 ≤ r.region.toNat ∧ r.region.toNat ≤ 28
    · obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
      have he : r.region.toNat = src.regionId % 2 ^ 64 := by rw [← hi, BitVec.toNat_ofNat]
      rw [he] at hr
      obtain ⟨fit, reg⟩ := readers_sound hb pr hm hr
      rw [he, fit, ← ret]
      apply reg mem r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans hok)
      intro qr hqr
      refine ⟨env _ hqr, fun c hcr => ih c ?_⟩
      rw [← hf]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    · rw [contracts, if_neg h1, if_neg h2, if_neg h19, if_neg hr]
      exact True.intro

#assert_std_axioms publicHttps_sound

end PanZk.Zkvm.SolanaSquared.PublicHttps
