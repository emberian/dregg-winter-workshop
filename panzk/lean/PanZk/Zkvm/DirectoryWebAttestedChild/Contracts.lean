-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Owed
import PanZk.Zkvm.DirectoryWebAttestedChild.Bytes
import Dsig.Tactics.StdAxioms

/-! # Contracts for the entry, byte checks and shared HTTPS calls

Use induction for the local regions and retain successful executions of
the shared regions. Apply the relocated record theorem to the actual call
in the same heap. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked IsComp w64)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps recordAt_sound)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def webContracts (sp : SpongeRel) (H : Comp) (E : RegionContract) :
    BookContracts directoryWebChildBook := fun r =>
  if r = 0 then E
  else if r = 19 then recordRun H sp
  else if r = 29 then webBytesC
  else if r = 30 then webHexC
  else ranAt sp (BitVec.ofNat 64 r)

/-! ## Composition -/

/-- **Records of a book whose regions are proved in two ways.** If the regions with a number in `mine`
satisfy their contracts, and every derivable record of another region satisfies its contract, every
derivable record does. -/
theorem records_of_split (book : SemBook) (hIds : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64)
    (sponge : SpongeRel) (K : BookContracts book) (mine : Nat → Prop)
    (hMine : ∀ src ∈ book.srcs, mine src.regionId → RegionSatisfiesContract book sponge K src)
    (mem : Heap)
    (hRest : ∀ r : SRec, BookSem book mem sponge r → ¬ mine r.region.toNat → ContractCallOk K mem r)
    (rec : SRec) (hsem : BookSem book mem sponge rec) : ContractCallOk K mem rec := by
  induction hsem with
  | mk r calls hruns hcalls ih =>
    by_cases hm : mine r.region.toNat
    · intro hok
      obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      have hIdLt : src.regionId < 2 ^ 64 := hIds src hsrc
      have hToNat : r.region.toNat = src.regionId := by
        rw [← hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIdLt]
      rw [hToNat] at hm
      rw [hToNat, ← hret]
      apply hMine src hsrc hm mem r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hst.trans hok)
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hcr => ?_⟩
      apply ih c
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    · exact hRest r (PanZk.Zkvm.ExecLookup.Derives.mk r calls hruns hcalls) hm

private theorem regionC_regionId {α : SemTy} (id : Nat) (name : String) (cost nc : Nat) (prog : SemM (W α)) :
    (SemM.regionC id name cost nc prog).regionId = id := by
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots id name cost nc prog
  rw [e]

private theorem entry_mem : webEntrySrc ∈ directoryWebChildBook.srcs :=
  List.mem_append_left _ List.mem_cons_self

private theorem bytes_mem : webBytesSrc ∈ directoryWebChildBook.srcs :=
  List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

private theorem hex_mem : webHexSrc ∈ directoryWebChildBook.srcs :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem move_contract {b : SemBook} {sp : SpongeRel} {K : BookContracts b}
    {s t : SemSrc} (e : s = t) (h : RegionSatisfiesContract b sp K t) :
    RegionSatisfiesContract b sp K s :=
  @Eq.ndrec SemSrc t (fun u => RegionSatisfiesContract b sp K u) h s e.symm

/-- A successful entry satisfies its contract when the entry's region proof
uses the table above. The only book-specific side conditions are the region
IDs and the presence of the shared HTTPS program. -/
theorem directoryWebChild_run {H : Comp} {Q : Asked} {sponge : SpongeRel} (E : RegionContract)
    (hs : IsComp H Q sponge)
    (hUniq : checkUniqueRegionIds directoryWebChildBook = true)
    (hHas : HasPublicHttps directoryWebChildBook cWebWords)
    (hEntry : RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H E) webEntrySrc)
    (mem : Heap)
    (r : SRec) (hder : BookSem directoryWebChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    E mem r.arg0 r.arg1 r.carry r.ret := by
  have hIds := uniqueRegionIds_lt hUniq
  have hSame : ∀ (s t : SemSrc), s ∈ directoryWebChildBook.srcs → t ∈ directoryWebChildBook.srcs →
      s.regionId = t.regionId → s = t := fun s t hs ht e =>
    uniqueRegionIds_eq_of_bv hUniq s hs t ht (by rw [e])
  have hBytes : RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H E) webBytesSrc :=
    webBytes_region (webContracts sponge H E) rfl
  have hHex : RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H E) webHexSrc :=
    webHex_region (webContracts sponge H E) rfl
  have hMine : ∀ src ∈ directoryWebChildBook.srcs, (src.regionId = 0 ∨ src.regionId = 29 ∨ src.regionId = 30) →
      RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H E) src := by
    intro src hsrc hid
    rcases hid with h0 | h29 | h30
    · have e : src = webEntrySrc :=
        hSame src webEntrySrc hsrc entry_mem (h0.trans (regionC_regionId ridEntry _ _ _ _).symm)
      exact move_contract e hEntry
    · have e : src = webBytesSrc :=
        hSame src webBytesSrc hsrc bytes_mem (h29.trans (regionC_regionId ridBytes _ _ _ _).symm)
      exact move_contract e hBytes
    · have e : src = webHexSrc :=
        hSame src webHexSrc hsrc hex_mem (h30.trans (regionC_regionId ridHex _ _ _ _).symm)
      exact move_contract e hHex
  have hRest : ∀ c : SRec, BookSem directoryWebChildBook mem sponge c →
      ¬ (c.region.toNat = 0 ∨ c.region.toNat = 29 ∨ c.region.toNat = 30) →
      ContractCallOk (webContracts sponge H E) mem c := by
    intro c hc hn hok
    have h0 : ¬ c.region.toNat = 0 := fun h => hn (.inl h)
    have h29 : ¬ c.region.toNat = 29 := fun h => hn (.inr (.inl h))
    have h30 : ¬ c.region.toNat = 30 := fun h => hn (.inr (.inr h))
    simp only [webContracts, ite_eq_right h0, ite_eq_right h29, ite_eq_right h30, show BitVec.ofNat 64 c.region.toNat = c.region by simp]
    have run : ranAt sponge c.region mem c.arg0 c.arg1 c.carry c.ret := by
      obtain ⟨reg, a, b, fi, ret, fo, st, cs⟩ := c
      change st = 0#64 at hok
      subst st
      exact ⟨fi, fo, hc⟩
    by_cases h19 : c.region.toNat = 19
    · rw [ite_eq_left h19]
      have eq : c.region = 19#64 := BitVec.eq_of_toNat_eq h19
      rw [eq] at run
      exact ⟨recordAt_sound hHas hs hc eq hok, run⟩
    · rw [ite_eq_right h19]
      exact run
  have hall := records_of_split directoryWebChildBook hIds sponge (webContracts sponge H E)
    (fun id => id = 0 ∨ id = 29 ∨ id = 30) hMine mem hRest r hder hst
  have hr0 : r.region.toNat = 0 := by rw [hreg] <;> rfl
  rw [hr0] at hall
  exact hall

#assert_std_axioms records_of_split directoryWebChild_run

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
