-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCloseEnd
import PanZk.Zkvm.PublicHttpsResponse

/-! # The opened list and its close in public HTTPS region 19

The directory and agent entries pass the same relocated record root a
single base. Recover the close and header facts for the list supplied by
`rootC` before moving it to the outer heap. The tree's advice argument is
the base plus word 17, independently of the record pointer at word 14.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.FpPcsLink (shifted unmoved checks checksD relocate_sound)
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (ridRecord)
open PanZk.WitnessedCall (Bytes leWords appStream realPrimitives)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Close

/-- Keep the original contracts as well. In particular both proofs can
use the existing KDF proof unchanged. -/
private def both (H : Hash8) : BookContracts recordBook := fun i mem a0 a1 cs ret =>
  recordContracts H i mem a0 a1 cs ret ∧ contracts H i mem a0 a1 cs ret

private theorem pair {H : Hash8} {src : SemSrc}
    (old : RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) src)
    (extra : RegionSatisfiesContract recordBook (spongeOf H) (contracts H) src ∨ src.regionId = ridKdf) :
    RegionSatisfiesContract recordBook (spongeOf H) (both H) src := by
  intro mem a0 a1 fuel cs rs len ok log
  have h := old mem a0 a1 fuel cs rs len ok fun qr hqr =>
    ⟨(log qr hqr).1, fun c e st => ((log qr hqr).2 c e st).1⟩
  refine ⟨h, ?_⟩
  rcases extra with he | he
  · exact he mem a0 a1 fuel cs rs len ok fun qr hqr =>
      ⟨(log qr hqr).1, fun c e st => ((log qr hqr).2 c e st).2⟩
  · rw [he] at h ⊢
    exact h

attribute [local irreducible] RegionSatisfiesContract in
private theorem regions (H : Hash8) :
    ∀ src ∈ recordBook.srcs, RegionSatisfiesContract recordBook (spongeOf H) (both H) src := by
  rw [recordBook_srcs]
  exact forall_mem5 (P := RegionSatisfiesContract recordBook (spongeOf H) (both H))
    (pair (root_satisfies H) (.inl (root_region H)))
    (pair (PanZk.WitnessedCall.RecordKdf.kdf_satisfies H) (.inr PanZk.WitnessedCall.RecordKdf.kdf_regionId))
    (pair (start_satisfies H) (.inl (start_region H)))
    (pair (chunk_satisfies H) (.inl (chunk_region H)))
    (pair (end_satisfies H) (.inl (finish_region H)))

theorem book_sound (H : Hash8) {mem : Heap} {r : SRec}
    (hd : BookSem recordBook mem (spongeOf H) r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    rootC H mem r.arg0 r.arg1 r.carry r.ret ∧ root mem r.arg0 r.arg1 r.carry r.ret :=
  prove_sembook_sound recordBook 0 recordBook_anchors.1 (spongeOf H) (both H) (regions H) mem r hd hr ok

end Close

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {r : SRec}

/-- The installed root has no inner carry. The last word selected by
relocation is therefore the first word read by the contract. -/
private theorem record_base (hb : HasPublicHttps big cell) (hd : BookSem big mem sponge r)
    (hr : r.region = BitVec.ofNat 64 ridRecord) :
    r.carry.getLastD 0#64 = r.carry.getD 0 0#64 := by
  have shape : (recordBook.srcs.all fun s =>
      decide ((ridRecord + s.regionId) % 2 ^ 64 = 19 → s.ncarry + 1 = 1)) = true := by decide +kernel
  have len : r.carry.length = 1 := by
    cases hd with
    | mk _ _ runs _ =>
      obtain ⟨t, ht, hi, hc, _⟩ := runs
      have he : t.regionId % 2 ^ 64 = 19 := by rw [← BitVec.toNat_ofNat, hi, hr]; rfl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hb.onlyRecord t ht (by omega) (by omega))
      have ok := List.all_eq_true.mp hb.recordMoves s hs
      simp only [checks, checksD, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨hrid, _⟩, hnc⟩, _⟩, _⟩, _⟩ := ok
      rw [hrid] at he
      exact (hc.trans hnc).trans (of_decide_eq_true (List.all_eq_true.mp shape s hs) he)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, len]

/-- The extra property applies to every closed opening at the advice
pointer, including the one witnessed by the ordinary root contract. -/
theorem record_close_at (hb : HasPublicHttps big cell) (hs : IsComp H Q sponge)
    (hd : BookSem big mem sponge r) (hr : r.region = BitVec.ofNat 64 ridRecord) (ok : r.status = 0#64)
    (even : (r.carry.getD 0 0#64).getLsbD 0 = false) :
    let m := shifted mem (r.carry.getD 0 0#64)
    rootC (H8Of H) m r.arg0 r.arg1 [] r.ret ∧ Close.root m r.arg0 r.arg1 [] r.ret := by
  have base := record_base hb hd hr
  have sub := relocate_sound recordBook big ridRecord hb.recordMoves hb.onlyRecord (by decide)
    mem sponge r hd (by rw [hr]; decide) (by rw [base]; exact even)
  rw [base] at sub
  have zero : (unmoved ridRecord r).region = 0#64 := by
    change r.region - BitVec.ofNat 64 ridRecord = 0#64
    rw [hr]; rfl
  exact Close.book_sound (H8Of H) (r := unmoved ridRecord r)
    (bookSem_mono_sponge (isComp_le_spongeOf hs) sub) zero ok

/-- In the record book's own heap, the records that yield the response
stream also give the chain digest at words 18–21. Instantiate the close
contract on that same opening, before translating any pointers. -/
theorem Close.checked_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sponge)
    (hd : BookSem big mem sponge r) (hr : r.region = BitVec.ofNat 64 ridRecord) (ok : r.status = 0#64)
    (dir : r.arg1.getLsbD 0 = false) (even : (r.carry.getD 0 0#64).getLsbD 0 = false) :
    let m := shifted mem (r.carry.getD 0 0#64)
    let w := adviceWord m r.arg0
    ∃ s opened, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      RecordsAt m (w 14) opened ∧
      chainDigest (H8Of H) (List.replicate 4 0#64) opened = (List.range 4).map (fun i => w (18 + i)) ∧
      appStream realPrimitives true s 0 opened = some (streamBytes m (w 15) 0 (w 16).toNat) ∧
      Close.Checked m (w 17) opened := by
  obtain ⟨⟨s, hs32, hw, ⟨_, opened, ho, digest, ha⟩, _⟩, check⟩ :=
    record_close_at hb hs hd hr ok even
  rw [dir, Bool.not_false, Nat.sub_zero] at ha
  exact ⟨s, opened, hs32, hw, ho, digest, ha, check s opened _ hs32 hw ho ha⟩

/-- The two response callers use this list with `same_records`. No tree
or sentinel hypothesis is needed to identify its last advice cell. -/
theorem response_run_close (hb : HasPublicHttps big cell) (hs : IsComp H Q sponge)
    (hd : BookSem big mem sponge r) (hr : r.region = BitVec.ofNat 64 ridRecord) (ok : r.status = 0#64)
    (dir : r.arg1 = 0#64) {base : Word} (hc : r.carry = [base]) (even : base.getLsbD 0 = false) :
    let w := adviceWord (shifted mem base) r.arg0
    ∃ s opened, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      RecordsAt mem (base + w 14) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes mem (base + w 15) 0 (w 16).toNat) ∧
      (∃ i, opened.length = i + 1 ∧ (mem (base + w 17 + BitVec.ofNat 64 (6 * i))).2 = 21#64) ∧
      (∀ t ∈ opened, t.take 5 = [23, 3, 3, (t.length - 5) / 256, (t.length - 5) % 256]) := by
  have h := Close.checked_of_run hb hs hd hr ok (by rw [dir, BitVec.getLsbD_zero])
  rw [hc] at h
  obtain ⟨s, opened, hs32, hw, ho, _, ha, ⟨i, len, last⟩, headers⟩ := h even
  rw [shifted_streamBytes] at ha
  refine ⟨s, opened, hs32, hw, shifted_recordsAt ho, ha, ⟨i, len, ?_⟩, headers⟩
  rw [BitVec.add_assoc]
  exact last

#assert_std_axioms Close.book_sound record_close_at Close.checked_of_run response_run_close
end PanZk.Zkvm.SolanaSquared.PublicHttps
