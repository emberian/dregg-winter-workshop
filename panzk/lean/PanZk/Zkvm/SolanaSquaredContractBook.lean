-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractTook

/-!
# An accepted run of a contract's book checked a move

`contract_took`: every accepted run that begins at the region `25` has `Took`, by hashes that it asked itself. By induction on the run's calls, each of which meets its region's contract (`book_meets`).
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 zkLeanSemBook)
open PanZk.ZkLean.SemVmBookSound (ScopedSemSponge SemSponge TraceQueriedSponge bookSem_extract_spongeQueries)
open PanZk.Zkvm.SolanaSquared.Closing (records_meet meets_of_bwp)

set_option autoImplicit false

section Book
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {blocks : List Block64}

/-! ## The regions' numbers -/

private theorem entrySrc_def : entrySrc = SemM.regionC entryId "ssq_contract" 1 8 entryProg := rfl
private theorem bitsSrc_def : bitsSrc = SemM.regionC bitsId "ssq_contract_bits" 1 0 bitsProg := rfl
private theorem indexSrc_def : indexSrc = SemM.regionC indexId "ssq_contract_index" 1 0 indexProg := rfl
private theorem measureSrc_def : measureSrc = SemM.regionC measureId "ssq_contract_measure" 1 5 measureProg := rfl
private theorem evalSrc__def : evalSrc_ = SemM.regionC evalId "ssq_contract_eval" 1 14 evalProg := rfl
private theorem finderSrc_def : finderSrc = SemM.regionC finderId "ssq_contract_finder" 1 4 finderProg := rfl

theorem entrySrc_id : entrySrc.regionId = entryId := by rw [entrySrc_def]; exact region_id _ _ _ _ _
theorem bitsSrc_id : bitsSrc.regionId = bitsId := by rw [bitsSrc_def]; exact region_id _ _ _ _ _
theorem indexSrc_id : indexSrc.regionId = indexId := by rw [indexSrc_def]; exact region_id _ _ _ _ _
theorem measureSrc_id : measureSrc.regionId = measureId := by rw [measureSrc_def]; exact region_id _ _ _ _ _
theorem evalSrc__id : evalSrc_.regionId = evalId := by rw [evalSrc__def]; exact region_id _ _ _ _ _
theorem finderSrc_id : finderSrc.regionId = finderId := by rw [finderSrc_def]; exact region_id _ _ _ _ _

private theorem meets_of_bwp_eq {α : SemTy} {sponge : SpongeRel} {K : SRec → Prop} {mem : Heap}
    {P : Word → Word → List Word → Word → Prop} {src : SemSrc}
    (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (hsrc : src = SemM.regionC id name cost ncarry prog)
    (h : ∀ (a0 a1 : Word) (cs : List Word), cs.length = ncarry → ∀ (V : Nat → Word) (es₁ : ESt), V 0 = a0 → V 1 = a1 → (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge K V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun r _ _ => P a0 a1 cs (V r.id)))
    (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply) (hcs : cs.length = src.ncarry)
    (hst : (evalSrc src a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge K qr) :
    P a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret := by
  subst hsrc
  exact meets_of_bwp id name cost ncarry prog h a0 a1 fuelIn cs rs hcs hst hlog

/-- A region of the book is one of the kernel's, whose number is below 25, or one of the six. -/
theorem book_cases {src : SemSrc} (h : src ∈ contractBook.srcs) :
    src.regionId < 25 ∨ src = entrySrc ∨ src = bitsSrc ∨ src = indexSrc ∨ src = measureSrc ∨ src = evalSrc_ ∨ src = finderSrc := by
  rcases List.mem_append.1 (show src ∈ zkLeanSemBook.srcs ++ [entrySrc, bitsSrc, indexSrc, measureSrc, evalSrc_, finderSrc] from h) with h | h
  · have m := List.mem_map_of_mem (f := fun s : SemSrc => s.regionId) h
    rw [PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_ids] at m
    exact .inl (List.mem_range.1 m)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact .inr h

theorem contracts_low {i : Nat} (h : i < 26) : contracts H Q i = fun _ _ _ _ _ => True := by
  unfold contracts
  rw [ite_eq_right (show i ≠ bitsId by unfold bitsId; omega), ite_eq_right (show i ≠ indexId by unfold indexId; omega), ite_eq_right (show i ≠ measureId by unfold measureId; omega),
    ite_eq_right (show i ≠ evalId by unfold evalId; omega), ite_eq_right (show i ≠ finderId by unfold finderId; omega)]

theorem book_ids : ∀ src ∈ contractBook.srcs, src.regionId < 2 ^ 64 := by
  intro src h
  rcases book_cases h with h | h | h | h | h | h | h
  · omega
  · rw [h, entrySrc_id]; decide
  · rw [h, bitsSrc_id]; decide
  · rw [h, indexSrc_id]; decide
  · rw [h, measureSrc_id]; decide
  · rw [h, evalSrc__id]; decide
  · rw [h, finderSrc_id]; decide

/-- **Every region meets its contract.** -/
theorem book_meets (hQ : ∀ x ∈ blocks, Q x) (rec : SRec) (h : BookSem contractBook mem (ScopedSemSponge H (· ∈ blocks)) rec) : ContractCallOk (contracts H Q) mem rec := by
  have hs := scoped_mono (H := H) hQ
  refine records_meet contractBook book_ids (contracts H Q) mem ?_ rec h
  intro src hsrc a0 a1 fuel cs rs hcs hst hlog
  rcases book_cases hsrc with h | h | h | h | h | h | h
  · rw [contracts_low (by omega)]; trivial
  · have hid : src.regionId = entryId := h ▸ entrySrc_id
    rw [hid, contracts_low (by decide)]; trivial
  · have hid : src.regionId = bitsId := h ▸ bitsSrc_id
    rw [hid, show contracts H Q bitsId = BitsC H Q from rfl]
    exact meets_of_bwp_eq bitsId "ssq_contract_bits" 1 0 bitsProg (h.trans bitsSrc_def) (P := fun a0 a1 _ r => BitsC H Q mem a0 a1 [] r)
      (fun a0 a1 cs _ V es₁ h0 h1 _ => by rw [← h0, ← h1]; exact bits_bwp hs) a0 a1 fuel cs rs hcs hst hlog
  · have hid : src.regionId = indexId := h ▸ indexSrc_id
    rw [hid, show contracts H Q indexId = IndexC H Q from rfl]
    exact meets_of_bwp_eq indexId "ssq_contract_index" 1 0 indexProg (h.trans indexSrc_def) (P := fun a0 a1 _ r => IndexC H Q mem a0 a1 [] r)
      (fun a0 a1 cs _ V es₁ h0 h1 _ => by rw [← h0, ← h1]; exact index_bwp hs) a0 a1 fuel cs rs hcs hst hlog
  · have hid : src.regionId = measureId := h ▸ measureSrc_id
    rw [hid, show contracts H Q measureId = MeasureC H Q from rfl]
    exact meets_of_bwp_eq measureId "ssq_contract_measure" 1 5 measureProg (h.trans measureSrc_def) (P := MeasureC H Q mem)
      (fun a0 a1 cs _ V es₁ h0 h1 hv => by rw [← h0, ← h1]; exact measure_bwp hs hv) a0 a1 fuel cs rs hcs hst hlog
  · have hid : src.regionId = evalId := h ▸ evalSrc__id
    rw [hid, show contracts H Q evalId = EvalC H Q from rfl]
    exact meets_of_bwp_eq evalId "ssq_contract_eval" 1 14 evalProg (h.trans evalSrc__def) (P := EvalC H Q mem)
      (fun a0 a1 cs _ V es₁ h0 h1 hv => by rw [← h0, ← h1]; exact eval_bwp hs hv) a0 a1 fuel cs rs hcs hst hlog
  · have hid : src.regionId = finderId := h ▸ finderSrc_id
    rw [hid, show contracts H Q finderId = FinderC H Q from rfl]
    exact meets_of_bwp_eq finderId "ssq_contract_finder" 1 4 finderProg (h.trans finderSrc_def) (P := FinderC H Q mem)
      (fun a0 a1 cs _ V es₁ h0 h1 hv => by rw [← h0, ← h1]; exact finder_bwp hs hv) a0 a1 fuel cs rs hcs hst hlog

/-- **An accepted run that begins at the region `25` checked a move** (`Took`), by hashes that it asked itself. -/
theorem contract_took {rec : SRec} (hsem : BookSem contractBook mem (SemSponge H) rec) (hentry : rec.region = BitVec.ofNat 64 entryId) (hok : rec.status = 0#64) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge contractBook mem H x rec) ∧ ∀ Q : Block64 → Prop, (∀ x ∈ blocks, Q x) → Took H Q mem rec.carry rec.ret := by
  obtain ⟨blocks, hq, hscoped⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨blocks, hq, fun Q hQ => ?_⟩
  cases hscoped with
  | mk r calls hruns hcalls =>
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have lt := book_ids src hsrc
    have hid : src.regionId = entryId := by
      have := congrArg BitVec.toNat (hreg.trans hentry)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at this
    have he : src = entrySrc := by
      rcases book_cases hsrc with h | h | h | h | h | h | h
      · rw [hid] at h; exact absurd h (by decide)
      · exact h
      · rw [h, bitsSrc_id] at hid; exact absurd hid (by decide)
      · rw [h, indexSrc_id] at hid; exact absurd hid (by decide)
      · rw [h, measureSrc_id] at hid; exact absurd hid (by decide)
      · rw [h, evalSrc__id] at hid; exact absurd hid (by decide)
      · rw [h, finderSrc_id] at hid; exact absurd hid (by decide)
    rw [← hret]
    exact meets_of_bwp_eq entryId "ssq_contract" 1 8 entryProg (he.trans entrySrc_def) (P := fun _ _ cs r => Took H Q mem cs r) (K := Known H Q (ScopedSemSponge H (· ∈ blocks)) mem)
      (fun a0 a1 cs _ V es₁ _ _ hv => entry_bwp hQ hv) _ _ _ _ rs hclen (hst.trans hok) fun qr hqr => ⟨hlogOk qr hqr, fun c hcr => by
        have m : c ∈ calls := by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
        exact ⟨hcalls c m, book_meets hQ c (hcalls c m)⟩⟩

/-- Every accepted scoped run satisfies `Known`. -/
theorem known_of_bookSem (hQ : ∀ x ∈ blocks, Q x) (rec : SRec)
    (h : BookSem contractBook mem (ScopedSemSponge H (· ∈ blocks)) rec) :
    Known H Q (ScopedSemSponge H (· ∈ blocks)) mem rec :=
  ⟨h, book_meets hQ rec h⟩

end Book

#assert_std_axioms book_meets known_of_bookSem contract_took

end PanZk.Zkvm.SolanaSquared.Contract
