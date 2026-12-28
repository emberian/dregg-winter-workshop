-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeLeaf
import PanZk.Zkvm.PublicHttpsSound
import PanZk.Zkvm.DirectoryWebAttestedChild.Sponge

/-! # The public HTTPS record tree in either enclosing book

A run of region 24 gives a layout before the record opener is invoked.
After the sentinel and close test identify that list, the opener's
five-byte header equalities give the pqtlsn roots for the very same list.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.MlDsaBook (IsPerm)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked)

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Tree

-- Use the proved region IDs. Reducing the emitted programs to project
-- those numbers would unfold the entire guarded execution.
attribute [local irreducible] SemM.regionC treeProg recordProg leafProg httpHeadProg jsonExtractProg

/-- The three entries for the reader table of `PublicHttps.contracts`. -/
def readers (other : Nat → RegionContract) (i : Nat) : RegionContract :=
  if i = 24 then treeC else if i = 25 then recordC else if i = 26 then dataC else other i

/-- Contract proofs usable with any enclosing table that agrees at 2 and 24–26. -/
theorem regions {big : SemBook} {sp : SpongeRel} (K : BookContracts big)
    (hs : K 2 = spongeAtC) (ht : K 24 = treeC) (hr : K 25 = recordC) (hd : K 26 = dataC) :
    RegionSatisfiesContract big sp K (SemM.regionC ridTree "pqtlsn_tree" 1 5 treeProg) ∧
    RegionSatisfiesContract big sp K (SemM.regionC ridRecLeaf "pqtlsn_record" 1 3 recordProg) ∧
    RegionSatisfiesContract big sp K (SemM.regionC ridDataLeaf "pqtlsn_leaf" 1 3 leafProg) :=
  ⟨tree_region (big := big) (sp := sp) K ht hr hd (nodeRule (big := big) (K := K) (sp := sp) hs),
    record_region (big := big) (sp := sp) K ht hr, data_region (big := big) (sp := sp) K hs hd⟩

/-- Complete the reader proof table with the HTTP and JSON lanes. -/
theorem readerProofs {big : SemBook} {cell : Nat} {sp : SpongeRel}
    {H : Comp} {Q : Asked} {entry : RegionContract} {other : Nat → RegionContract}
    (http : RegionSatisfiesContract big sp (contracts big H Q entry (readers other))
      (SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg))
    (json : RegionSatisfiesContract big sp (contracts big H Q entry (readers other))
      (SemM.regionC ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg cell))) :
    ReaderProofs big cell sp (contracts big H Q entry (readers other)) := by
  have h := regions (big := big) (sp := sp) (contracts big H Q entry (readers other)) rfl rfl rfl rfl
  exact ⟨h.1, h.2.1, h.2.2, http, json⟩

private def K (big : SemBook) : BookContracts big :=
  readers (fun i => if i = 2 then spongeAtC else fun _ _ _ _ _ => True)

private theorem installed {big : SemBook} {cell : Nat} {sp : SpongeRel}
    (hb : HasPublicHttps big cell) {src : SemSrc} (hm : src ∈ big.srcs)
    (hr : 24 ≤ src.regionId % 2^64 ∧ src.regionId % 2^64 ≤ 26) :
    src.regionId % 2^64 = src.regionId ∧ RegionSatisfiesContract big sp (K big) src := by
  have h : src.regionId % 2^64 = 24 ∨ src.regionId % 2^64 = 25 ∨ src.regionId % 2^64 = 26 := by omega
  have pr := regions (big := big) (sp := sp) (K big) rfl rfl rfl rfl
  rcases h with h|h|h
  · exact ⟨h.trans ((congrArg SemSrc.regionId (hb.onlyTree src hm h)).trans (regionC_id ..)).symm,
      (hb.onlyTree src hm h).symm ▸ pr.1⟩
  · exact ⟨h.trans ((congrArg SemSrc.regionId (hb.onlyRecLeaf src hm h)).trans (regionC_id ..)).symm,
      (hb.onlyRecLeaf src hm h).symm ▸ pr.2.1⟩
  · exact ⟨h.trans ((congrArg SemSrc.regionId (hb.onlyDataLeaf src hm h)).trans (regionC_id ..)).symm,
      (hb.onlyDataLeaf src hm h).symm ▸ pr.2.2⟩

private theorem sound {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {sp : SpongeRel} (hp : IsPerm sp) {m : Heap} {r : SRec} (hd : BookSem big m sp r) :
    ContractCallOk (book := big) (K big) m r := by
  induction hd with
  | mk r calls runs children ih =>
    intro ok
    by_cases hs : r.region.toNat = 2
    · have der : BookSem big m sp r := .mk r calls runs children
      rw [hs]
      exact DirectoryWebChild.spongeAt_sound hb hp der (BitVec.eq_of_toNat_eq hs) ok
    by_cases he : 24 ≤ r.region.toNat ∧ r.region.toNat ≤ 26
    · obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
      have reg : r.region.toNat = src.regionId % 2^64 := by rw [← hi, BitVec.toNat_ofNat]
      rw [reg] at he
      obtain ⟨fit, good⟩ := installed (sp := sp) hb hm he
      rw [reg, fit, ← ret]
      apply good m r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans ok)
      intro qr hqr
      refine ⟨env _ hqr, fun c hcr => ih c ?_⟩
      rw [← hf]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    · have h24 : r.region.toNat ≠ 24 := by omega
      have h25 : r.region.toNat ≠ 25 := by omega
      have h26 : r.region.toNat ≠ 26 := by omega
      simp only [K, readers, ite_eq_right h24, ite_eq_right h25, ite_eq_right h26, ite_eq_right hs]
end Tree

/-- The same installed reader at any digest cell, including the directory
and agent books. Only the existing permutation interpretation is needed. -/
theorem treeLayout_sound {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {sp : SpongeRel} (hp : IsPerm sp) {mem : Heap} {r : SRec} (hd : BookSem big mem sp r)
    (hr : r.region = 24#64) (ok : r.status = 0#64) :
    treeLayoutC mem r.arg0 r.arg1 r.carry r.ret := by
  have h := Tree.sound hb hp hd ok
  rw [hr] at h
  exact Tree.layout (m := mem) (p := r.arg0) (n := r.arg1) (cs := r.carry) (t := r.ret) h

#assert_std_axioms Tree.regions Tree.readerProofs treeLayout_sound
#print axioms Tree.regions
#print axioms Tree.readerProofs
#print axioms treeLayout_sound
end PanZk.Zkvm.SolanaSquared.PublicHttps
