-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore

/-! # The public HTTPS sponge as an independent entry point

The sponge only recurses to itself. Its callers need no contract for
the signature verifier or the rest of the quorum book. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.FpPcsLink (shifted unmoved checks checksD relocate_sound)
open PanZk.Zkvm.MlDsaBook (spongeSrc spongeC sponge_region IsPerm)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps spongeAtC)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (ridQuorum)
open PanZk.WitnessedCall.Quorum (book quorumBook_anchors_ok)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem inner_sponge {mem : Heap} {sp : SpongeRel} {r : SRec} (hp : IsPerm sp)
    (hd : BookSem book mem sp r) (hr : r.region = 1#64) (ok : r.status = 0#64) :
    spongeC mem r.arg0 r.arg1 r.carry r.ret := by
  have hu : checkUniqueRegionIds book = true := by
    have hwf := quorumBook_anchors_ok
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.2
  let K : BookContracts book := fun i =>
    if i = 1 then spongeC else fun _ _ _ _ _ => True
  induction hd with
  | mk r calls runs children ih =>
    obtain ⟨src, hm, hi, hc, rs, ret, _, st, hf, env⟩ := runs
    have hmem : spongeSrc ∈ book.srcs := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have he := uniqueRegionIds_eq_of_bv hu src hm spongeSrc hmem
      (by rw [hi, hr, show spongeSrc.regionId = 1 from rfl])
    subst src
    rw [← ret]
    refine sponge_region hp K rfl mem r.arg0 r.arg1 r.fuelIn r.carry rs hc (st.trans ok) ?_
    intro qr hqr
    refine ⟨env _ hqr, fun c hcr success => ?_⟩
    have cm : c ∈ calls := by
      rw [← hf]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    by_cases hc1 : c.region.toNat = 1
    · rw [hc1]
      exact ih c cm (BitVec.eq_of_toNat_eq hc1) success
    · simp only [K, ite_eq_right hc1]

private theorem sponge_arity {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {mem : Heap} {sp : SpongeRel} {r : SRec} (hd : BookSem big mem sp r)
    (hr : r.region = 2#64) : r.carry.length = 29 := by
  have shape : (book.srcs.all fun s =>
      decide ((ridQuorum + s.regionId) % 2^64 = 2 → s.ncarry + 1 = 29)) = true := by decide +kernel
  cases hd with
  | mk _ _ runs _ =>
    obtain ⟨t, ht, hi, hc, _⟩ := runs
    have he : t.regionId % 2^64 = 2 := by
      rw [← BitVec.toNat_ofNat, hi, hr]; rfl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hb.onlyQuorum t ht (by rw [he]; decide) (by rw [he]; decide))
    have ok := List.all_eq_true.mp hb.quorumMoves s hs
    simp only [checks, checksD, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨hrid, _⟩, hnc⟩, _⟩, _⟩, _⟩ := ok
    rw [hrid] at he
    exact (hc.trans hnc).trans (of_decide_eq_true (List.all_eq_true.mp shape s hs) he)

theorem spongeAt_sound {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {sp : SpongeRel} (hp : IsPerm sp) {mem : Heap} {r : SRec} (hd : BookSem big mem sp r)
    (hr : r.region = 2#64) (ok : r.status = 0#64) :
    spongeAtC mem r.arg0 r.arg1 r.carry r.ret := by
  intro even
  have len := sponge_arity hb hd hr
  have last : r.carry.getLastD 0#64 = r.carry.getD 28 0#64 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, len]
  have moved := relocate_sound book big ridQuorum hb.quorumMoves hb.onlyQuorum (by decide)
    mem sp r hd (by rw [hr]; decide) (by rw [last]; exact even)
  have hsc := inner_sponge hp moved (by change r.region - 1#64 = 1#64; rw [hr]; rfl) ok
  change spongeC (shifted mem (r.carry.getLastD 0#64)) r.arg0 r.arg1 r.carry.dropLast r.ret at hsc
  rw [last] at hsc
  intro nz
  have get : ∀ i, i < 28 → r.carry.dropLast.getD i 0#64 = r.carry.getD i 0#64 := fun i hi => by
    rw [List.dropLast_eq_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  obtain ⟨st, init, steps⟩ := hsc nz
  refine ⟨st, fun i hi => (init i hi).trans (get i (by omega)), ?_⟩
  simpa only [get 25 (by decide), get 26 (by decide), get 27 (by decide)] using steps

#assert_std_axioms spongeAt_sound
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
