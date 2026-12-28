-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsProgram
import PanZk.Zkvm.FpPcsLinkSound
import PanZk.WitnessedCall.QuorumFacts
import PanZk.Zkvm.MlDsaBook.Sponge
import PanZk.WitnessedCall.RecordChunk
import PanZk.Zkvm.SemBookFactsCache

/-! # Relocating the public HTTPS quorum and record verifier

The caller supplies the relocation checks and excludes shadowing sources.
The trailing word of each relocated carry selects an even heap base.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.FpPcsLink (shifted unmoved relocate relocatable checks checksD region relocate_sound relocate_entry)
open PanZk.Zkvm.MlDsaBook (IsPerm spongeC)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked IsComp dgAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Quorum (quorumBook_anchors_ok)
open PanZk.WitnessedCall.RecordBook (Hash8 spongeOf rootC recordBook recordBook_sound)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Sponge bridge (`IsComp H Q sponge → RecordBook.spongeOf (H8Of H)`) -/

/-- The response reader works at both parities. In particular an odd p
does not cause the second half to come from the preceding cell. -/
theorem readLinearD_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {p : U}
    (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readLinearD p) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        o.v V = ⟨(mem (V p.id)).1, (mem (V p.id)).2,
          (mem (V p.id + 1#64)).1, (mem (V p.id + 1#64)).2⟩)) := by
  unfold readLinearD
  refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
  intro a n₁ _ _ ⟨l₁, ha, hb, hv, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q n₂ _ _ ⟨l₂, hq, _, he⟩
  refine (bwp_consReadW (p := q.toConsPtr) hq).step ?_
  intro b n₃ _ _ ⟨l₃, hc, hd, hw, _⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨Nat.lt_trans ha (Nat.lt_trans l₂ l₃), Nat.lt_trans hb (Nat.lt_trans l₂ l₃), hc, hd⟩, fun t => ?_⟩
  obtain ⟨a₁, a₂⟩ := hv t
  obtain ⟨b₁, b₂⟩ := hw t
  change V b.1.id = (mem (V q.id)).1 at b₁
  change V b.2.id = (mem (V q.id)).2 at b₂
  rw [he] at b₁ b₂
  exact Dg.ext a₁ a₂ b₁ b₂

/-- Pack `H : Comp` as a `RecordBook.Hash8` over 8-word lists. -/
def H8Of (H : Comp) : Hash8 := fun ws => (H (dgAt ws 0) (dgAt ws 4)).words

/-- Any sponge satisfying `IsComp H Q sponge` implies `RecordBook.spongeOf (H8Of H)`. -/
theorem isComp_le_spongeOf {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ l, sponge l → spongeOf (H8Of H) l := by
  intro l hsp hlen
  rcases l with _ | ⟨a0, l⟩
  · simp at hlen
  rcases l with _ | ⟨a1, l⟩
  · simp at hlen
  rcases l with _ | ⟨a2, l⟩
  · simp at hlen
  rcases l with _ | ⟨a3, l⟩
  · simp at hlen
  rcases l with _ | ⟨b0, l⟩
  · simp at hlen
  rcases l with _ | ⟨b1, l⟩
  · simp at hlen
  rcases l with _ | ⟨b2, l⟩
  · simp at hlen
  rcases l with _ | ⟨b3, l⟩
  · simp at hlen
  rcases l with _ | ⟨r0, l⟩
  · simp at hlen
  rcases l with _ | ⟨r1, l⟩
  · simp at hlen
  rcases l with _ | ⟨r2, l⟩
  · simp at hlen
  rcases l with _ | ⟨r3, l⟩
  · simp at hlen
  have ht : l = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at hlen
    omega
  subst l
  have h := hs ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨r0, r1, r2, r3⟩ hsp
  have heq : (⟨r0, r1, r2, r3⟩ : Dg).words = (H ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩).words :=
    congrArg Dg.words h.1
  exact heq

/-- `BookSem` is monotone in the sponge relation. -/
theorem bookSem_mono_sponge {b : SemBook} {mem : Heap} {s₁ s₂ : SpongeRel}
    (h : ∀ l, s₁ l → s₂ l) {r : SRec} (hd : BookSem b mem s₁ r) : BookSem b mem s₂ r := by
  induction hd with
  | mk rec calls hrun hcalls ih =>
    obtain ⟨src, hsm, hreg, hnc, rs, h1, h2, h3, h4, h5⟩ := hrun
    refine .mk rec calls ⟨src, hsm, hreg, hnc, rs, h1, h2, h3, h4, ?_⟩ ih
    rintro ⟨op, reply⟩ hop
    have ho := h5 _ hop
    cases op with
    | hash ins n => exact ⟨ho.1, h _ ho.2⟩
    | _ => exact ho

theorem regionC_id {α : SemTy} (rid : Nat) (name : String) (cost nc : Nat) (m : SemM (W α)) :
    (SemM.regionC rid name cost nc m).regionId = rid := by
  rw [(semRegionC_no_slots rid name cost nc m).1]

structure HasPublicHttps (big : SemBook) (wordsDgCell : Nat) : Prop where
  onlyQuorum : ∀ s ∈ big.srcs, 1 ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < 19 →
    s ∈ relocate ridQuorum PanZk.WitnessedCall.Quorum.book
  onlyRecord : ∀ s ∈ big.srcs, 19 ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < 24 →
    s ∈ relocate ridRecord recordBook
  onlyTree : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 = ridTree →
    s = SemM.regionC ridTree "pqtlsn_tree" 1 5 treeProg
  onlyRecLeaf : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 = ridRecLeaf →
    s = SemM.regionC ridRecLeaf "pqtlsn_record" 1 3 recordProg
  onlyDataLeaf : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 = ridDataLeaf →
    s = SemM.regionC ridDataLeaf "pqtlsn_leaf" 1 3 leafProg
  onlyHttpHead : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 = ridHttpHead →
    s = SemM.regionC ridHttpHead "agent_fulfil_http_head" 1 7 httpHeadProg
  onlyJsonExtract : ∀ s ∈ big.srcs, s.regionId % 2 ^ 64 = ridJsonExtract →
    s = SemM.regionC ridJsonExtract "agent_fulfil_json_extract" 1 22 (jsonExtractProg wordsDgCell)

  quorumMoves : relocatable ridQuorum PanZk.WitnessedCall.Quorum.book = true
  recordMoves : relocatable ridRecord recordBook = true

/-- Recover a relocated call's carry size from the checked header of its source. -/
private theorem moved_carry {big b : SemBook} {offset target len : Nat}
    (hm : relocatable offset b = true)
    (only : ∀ s ∈ big.srcs, offset ≤ s.regionId % 2 ^ 64 →
      s.regionId % 2 ^ 64 < offset + b.srcs.length → s ∈ relocate offset b)
    (inside : offset ≤ target ∧ target < offset + b.srcs.length)
    (shape : (b.srcs.all fun s =>
      decide ((offset + s.regionId) % 2 ^ 64 = target → s.ncarry + 1 = len)) = true)
    {mem : Heap} {sponge : SpongeRel} {r : SRec} (hd : BookSem big mem sponge r)
    (hr : r.region.toNat = target) : r.carry.length = len := by
  cases hd with
  | mk _ _ runs _ =>
    obtain ⟨t, ht, hi, hc, _⟩ := runs
    have he : t.regionId % 2 ^ 64 = target := by
      rw [← hi, BitVec.toNat_ofNat] at hr
      exact hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (only t ht (by rw [he]; exact inside.1)
      (by rw [he]; exact inside.2))
    have ok := List.all_eq_true.mp hm s hs
    simp only [checks, checksD, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨hrid, _⟩, hnc⟩, _⟩, _⟩, _⟩ := ok
    rw [hrid] at he
    exact (hc.trans hnc).trans (of_decide_eq_true (List.all_eq_true.mp shape s hs) he)

/-- Region `1` (relocated `Quorum.entry`), carried `[base]`: the entry contract
over `shifted mem base`. Matches `DirectoryWebChild.quorumAtC`. -/
def quorumAtC (entry : RegionContract) : RegionContract := fun mem n t cs ret =>
  (cs.getD 0 0#64).getLsbD 0 = false →
    entry (shifted mem (cs.getD 0 0#64)) n t [] ret

/-- Region `2` (relocated `MlDsaBook.spongeSrc`), carried `28 words ++ [base]`: `MlDsaBook.spongeC`
over `shifted mem base`. Matches `DirectoryWebChild.spongeAtC`. -/
def spongeAtC : RegionContract := fun mem p n cs ret =>
  (cs.getD 28 0#64).getLsbD 0 = false →
    spongeC (shifted mem (cs.getD 28 0#64)) p n cs ret

/-- Region `19` (relocated `RecordBook.rootSrc`), carried `[base]`: `RecordBook.rootC (H8Of H)`
over `shifted mem base`. Matches `DirectoryWebChild.recordAtC`. -/
def recordAtC (H : Comp) : RegionContract := fun mem a0 a1 cs ret =>
  (cs.getD 0 0#64).getLsbD 0 = false →
    rootC (H8Of H) (shifted mem (cs.getD 0 0#64)) a0 a1 [] ret

/-- Prove the inner quorum book once. Its entry and its Keccak sponge
are the two exported calls. -/
structure QuorumProofs (sponge : SpongeRel) (entry : RegionContract) where
  K : BookContracts PanZk.WitnessedCall.Quorum.book
  root : K 0 = entry
  hash : K 1 = spongeC
  regions : ∀ src ∈ PanZk.WitnessedCall.Quorum.book.srcs,
    RegionSatisfiesContract PanZk.WitnessedCall.Quorum.book sponge K src

theorem quorumAt_sound {big : SemBook} {wordsDgCell : Nat} (hb : HasPublicHttps big wordsDgCell)
    {sponge : SpongeRel} {entry : RegionContract} (pr : QuorumProofs sponge entry)
    {mem : Heap} {r : SRec} (hder : BookSem big mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 ridQuorum) (hok : r.status = 0#64) :
    quorumAtC entry mem r.arg0 r.arg1 r.carry r.ret := by
  intro heven
  have hlen : r.carry.length = 1 :=
    moved_carry (target := 1) hb.quorumMoves hb.onlyQuorum (by decide) (by decide +kernel)
      hder (by rw [hreg]; rfl)
  rcases r with ⟨reg, a0, a1, fIn, ret, fOut, st, cs⟩
  cases cs with
  | nil => simp at hlen
  | cons base tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      dsimp only at hreg hok heven ⊢
      subst hreg; subst hok
      have hsub := relocate_entry PanZk.WitnessedCall.Quorum.book big ridQuorum hb.quorumMoves
        hb.onlyQuorum (by decide) (by decide) mem sponge a0 a1 fIn ret fOut 0#64 base hder heven
      rw [← pr.root]
      exact prove_sembook_sound PanZk.WitnessedCall.Quorum.book 0 quorumBook_anchors_ok
        sponge pr.K pr.regions _ _ hsub rfl rfl

theorem spongeAt_sound {big : SemBook} {wordsDgCell : Nat} (hb : HasPublicHttps big wordsDgCell)
    {sponge : SpongeRel} {entry : RegionContract} (pr : QuorumProofs sponge entry)
    {mem : Heap} {r : SRec} (hder : BookSem big mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 ridSponge) (hok : r.status = 0#64) :
    spongeAtC mem r.arg0 r.arg1 r.carry r.ret := by
  intro heven
  have hlen : r.carry.length = 29 :=
    moved_carry (target := 2) hb.quorumMoves hb.onlyQuorum (by decide) (by decide +kernel)
      hder (by rw [hreg]; rfl)
  have hlast : r.carry.getLastD 0#64 = r.carry.getD 28 0#64 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hlen]
  have hsub := relocate_sound PanZk.WitnessedCall.Quorum.book big ridQuorum hb.quorumMoves
    hb.onlyQuorum (by decide) mem sponge r hder (by rw [hreg]; decide) (by rw [hlast]; exact heven)
  have hu : checkUniqueRegionIds PanZk.WitnessedCall.Quorum.book = true := by
    have hwf := PanZk.WitnessedCall.Quorum.quorumBook_anchors_ok
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.2
  have hsc := prove_sembook_all_records PanZk.WitnessedCall.Quorum.book (uniqueRegionIds_lt hu)
    sponge pr.K pr.regions
    (shifted mem (r.carry.getLastD 0#64)) (unmoved ridQuorum r) hsub hok
  have hreg1 : (unmoved ridQuorum r).region.toNat = 1 := by
    change (r.region - BitVec.ofNat 64 ridQuorum).toNat = 1
    rw [hreg]; rfl
  rw [hreg1, pr.hash] at hsc
  change spongeC (shifted mem (r.carry.getLastD 0#64)) r.arg0 r.arg1 r.carry.dropLast r.ret at hsc
  rw [hlast] at hsc
  -- `spongeC` reads only indices `0..27`, which match between `r.carry.dropLast` and `r.carry`
  intro hne
  have hrun := hsc hne
  have hget : ∀ i, i < 28 → r.carry.dropLast.getD i 0#64 = r.carry.getD i 0#64 := fun i hi => by
    rw [List.dropLast_eq_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  obtain ⟨st, hst0, hstk⟩ := hrun
  refine ⟨st, fun i hi => (hst0 i hi).trans (hget i (by omega)), ?_⟩
  simpa only [hget 25 (by decide), hget 26 (by decide), hget 27 (by decide)] using hstk

theorem recordAt_sound {big : SemBook} {wordsDgCell : Nat} (hb : HasPublicHttps big wordsDgCell)
    {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {mem : Heap} {r : SRec} (hder : BookSem big mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 ridRecord) (hok : r.status = 0#64) :
    recordAtC H mem r.arg0 r.arg1 r.carry r.ret := by
  intro heven
  have hlen : r.carry.length = 1 :=
    moved_carry (target := 19) hb.recordMoves hb.onlyRecord (by decide) (by decide +kernel)
      hder (by rw [hreg]; rfl)
  rcases r with ⟨reg, a0, a1, fIn, ret, fOut, st, cs⟩
  cases cs with
  | nil => simp at hlen
  | cons base tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      dsimp only at hreg hok heven ⊢
      subst hreg; subst hok
      have hsub := relocate_entry recordBook big ridRecord hb.recordMoves
        hb.onlyRecord (by decide) (by decide) mem sponge a0 a1 fIn ret fOut 0#64 base hder heven
      exact recordBook_sound (H8Of H) (shifted mem base) _ (bookSem_mono_sponge (isComp_le_spongeOf hs) hsub) rfl rfl

#assert_std_axioms readLinearD_bwp quorumAt_sound spongeAt_sound recordAt_sound

end PanZk.Zkvm.SolanaSquared.PublicHttps
