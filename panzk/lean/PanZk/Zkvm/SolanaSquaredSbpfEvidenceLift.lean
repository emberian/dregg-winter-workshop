-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocB
import Dsig.Tactics.StdAxioms

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (rOpTab rDecode opTable ctlOf opTabProg)
open PanZk.Zkvm.SbpfSparse (rOpen sparseEntrySrc sparseCallBook)
open PanZk.Zkvm.SbpfChipletSound (B64 wp_treadW4 opTable_norm opTable_row opTable_length)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false

theorem sbpfEvidenceBook_honly :
    ∀ s ∈ sbpfEvidenceBook.srcs, s.regionId % 2 ^ 64 < repeatedSparse.srcs.length →
      s ∈ FpPcsLink.relocate 0 repeatedSparse := by
  intro s hs hlt
  rw [repeatedSparse_len] at hlt
  simp only [sbpfEvidenceBook, List.mem_append] at hs
  rcases hs with h | h
  · exact h
  · obtain ⟨hlo, hhi, _, _⟩ := outerSrcs_meta s h
    omega

theorem sbpfEvidenceBook_hdyn :
    ∀ s ∈ sbpfEvidenceBook.srcs, s.ncarry ∈ ([4, 8, 10, 16] : List Nat).map (· + 1) →
      s.regionId % 2 ^ 64 < repeatedSparse.srcs.length := by
  intro s hs hnc
  rw [repeatedSparse_len]
  simp only [sbpfEvidenceBook, List.mem_append] at hs
  rcases hs with h | h
  · have hlt := relocate_mem_regionId_lt s h
    omega
  · obtain ⟨_, _, _, hmem⟩ := outerSrcs_meta s h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hnc hmem
    omega

private theorem mem_outerSrcs_of_rid {x : SemSrc} (hx : x ∈ outerSrcs) :
    (x.regionId = 24 → x = entrySrc) ∧ (x.regionId = 25 → x = runOneSrc) ∧
    (x.regionId = 26 → x = touchesSrc) ∧ (x.regionId = 27 → x = counterSrc) ∧
    (x.regionId = 28 → x = transferCheckedSrc) ∧ (x.regionId = 29 → x = opTabBothSrc) := by
  simp only [outerSrcs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h
  · refine ⟨fun _ => h, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hr; rw [h, entrySrc_meta.1] at hr; omega)
  · refine ⟨?_, fun _ => h, ?_, ?_, ?_, ?_⟩ <;> (intro hr; rw [h, runOneSrc_meta.1] at hr; omega)
  · refine ⟨?_, ?_, fun _ => h, ?_, ?_, ?_⟩ <;> (intro hr; rw [h, touchesSrc_meta.1] at hr; omega)
  · refine ⟨?_, ?_, ?_, fun _ => h, ?_, ?_⟩ <;> (intro hr; rw [h, counterSrc_meta.1] at hr; omega)
  · refine ⟨?_, ?_, ?_, ?_, fun _ => h, ?_⟩ <;> (intro hr; rw [h, transferCheckedSrc_meta.1] at hr; omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => h⟩ <;> (intro hr; rw [h, opTabBothSrc_meta.1] at hr; omega)

theorem outer_unique {s : SemSrc} (h : s ∈ outerSrcs) :
    ∀ t ∈ sbpfEvidenceBook.srcs, BitVec.ofNat 64 t.regionId = BitVec.ofNat 64 s.regionId → t = s := by
  intro t ht heq
  obtain ⟨hsLo, hsHi, _, _⟩ := outerSrcs_meta s h
  simp only [sbpfEvidenceBook, List.mem_append] at ht
  rcases ht with ht | ht
  · have htLt := relocate_mem_regionId_lt t ht
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
    omega
  · obtain ⟨htLo, htHi, _, _⟩ := outerSrcs_meta t ht
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
    have hid : t.regionId = s.regionId := by omega
    have hs' := mem_outerSrcs_of_rid h
    have ht' := mem_outerSrcs_of_rid ht
    have hcases : s.regionId = 24 ∨ s.regionId = 25 ∨ s.regionId = 26 ∨
        s.regionId = 27 ∨ s.regionId = 28 ∨ s.regionId = 29 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr
    · exact (ht'.1 (hid.trans hr)).trans (hs'.1 hr).symm
    · exact (ht'.2.1 (hid.trans hr)).trans (hs'.2.1 hr).symm
    · exact (ht'.2.2.1 (hid.trans hr)).trans (hs'.2.2.1 hr).symm
    · exact (ht'.2.2.2.1 (hid.trans hr)).trans (hs'.2.2.2.1 hr).symm
    · exact (ht'.2.2.2.2.1 (hid.trans hr)).trans (hs'.2.2.2.2.1 hr).symm
    · exact (ht'.2.2.2.2.2 (hid.trans hr)).trans (hs'.2.2.2.2.2 hr).symm

/-! ## Region 29 (`op_table_pair`): shared v0 and v3 opcode tables -/

/-- What one lane of `opTabBoth` checks and calls. -/
def OpTabBothSpec (i tabV0 tabV3 : B64) (log : List (Query × Reply)) : Prop :=
  ∃ (row c0 c3 : Reply) (rest : List (Query × Reply)),
    log = [(.table opTable i, row), (.read (tabV0 + i), c0), (.read (tabV3 + i), c3)] ++ rest ∧
    c0.getD 0 0#64 = row.getD 0 0#64 ∧
    c3.getD 0 0#64 = row.getD 3 0#64 ∧
    (i.toNat < 255 → ∃ (fuel : B64) (r : Reply),
      rest = [(.call 29#64 (i + 1#64) tabV0 fuel [tabV3], r)] ∧ r.getD 2 0#64 = 0#64)

theorem opTabBoth_wp {V : Nat → B64} {es : ESt} {i tabV0 tabV3 : B64}
    (h0 : V 0 = i) (h1 : V 1 = tabV0) (ht : V 2 = tabV3) (hl : es.log = []) :
    SemWP V ⟨3⟩ true 4 es opTabBoth (fun _ _ es' => OpTabBothSpec i tabV0 tabV3 es'.log) := by
  unfold opTabBoth arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  refine (wp_treadW4 (key := ⟨0⟩) (by decide)).step ?_
  intro row n1 e1 _ ⟨a1, hrow, b1, r, l1, v1⟩
  subst hrow
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine (wp_constW _).step ?_; intro z n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_addW (a := ⟨1⟩) (b := ⟨0⟩) (by show 1 < n2; omega) (by show 0 < n2; omega)).step ?_
  intro p0 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_consReadW (p := p0.toConsPtr) b3).step ?_
  intro ⟨hv0, j0⟩ n4 e4 _ ⟨a4, b4, _, h4, _⟩
  obtain ⟨l4, x4, _⟩ := h4 rfl
  dsimp only at b4 x4 ⊢
  refine (wp_addW (a := ⟨2⟩) (b := ⟨0⟩) (by show 2 < n4; omega) (by show 0 < n4; omega)).step ?_
  intro p3 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_consReadW (p := p3.toConsPtr) b5).step ?_
  intro ⟨hv3, j3⟩ n6 e6 _ ⟨a6, b6, _, h6, _⟩
  obtain ⟨l6, x6, _⟩ := h6 rfl
  dsimp only at b6 x6 ⊢
  refine (wp_requireEqW (a := hv0) (b := ⟨4⟩) (by omega) (by show 4 < n6; omega)).step ?_
  intro _ n7 e7 _ ⟨a7, l7, v7⟩
  refine (wp_requireEqW (a := hv3) (b := ⟨7⟩) (by omega) (by show 7 < n7; omega)).step ?_
  intro _ n8 e8 _ ⟨a8, l8, v8⟩
  refine (wp_constW _).step ?_; intro k255 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_ltW (a := ⟨0⟩) (b := k255) (by show 0 < n9; omega) (by omega)).step ?_
  intro more n10 e10 _ ⟨a10, b10, l10, v10⟩
  have hbit : (V more.id).getLsbD 0 = decide (i.toNat < 255) := by
    rw [v10, maskOf_getLsbD_zero, v9, h0]; rfl
  have hp0 : V p0.toConsPtr.id = tabV0 + i := v3.trans (by rw [h1, h0])
  have hp3 : V p3.toConsPtr.id = tabV3 + i := v5.trans (by rw [ht, h0])
  have hlog : e10.log = [(.table opTable i, r), (.read (tabV0 + i), e3.reply), (.read (tabV3 + i), e5.reply)] := by
    rw [l10, l9, l8, l7, l6, l5, l4, l3, l2, l1, hl, hp0, hp3, opTable_norm, h0]
    simp only [List.nil_append, List.cons_append]
  have hc0 : e3.reply.getD 0 0#64 = r.getD 0 0#64 := by
    rw [← x4, v7 rfl]; exact v1 0 (by decide)
  have hc3 : e5.reply.getD 0 0#64 = r.getD 3 0#64 := by
    rw [← x6, v8 rfl]; exact v1 3 (by decide)
  -- `sem_if more then callNextW (← k 29) (← atCell i 1) tabV0 [tabV3] else pure z`
  -- Lean's `do`-desugaring lifts `← k 29` and `← atCell i 1` before `ifW`.
  refine (wp_constW 29#64).step ?_; intro self m1 s1 hm01 ⟨_, hself, lself, vself⟩
  refine (wp_addKW (a := ⟨0⟩) (by show 0 < m1; omega)).step ?_; intro i1 m2 s2 hm12 ⟨_, hi1, li1, vi1⟩
  unfold ifW
  refine (wp_notW (a := more) (by omega)).step ?_; intro nc n11 e11 hm23 ⟨a11, b11, l11, _⟩
  refine wp_withGuard_bind (cond := more) (by omega) (fun g1 m3 s3 hm3 _ lg1 => ?_)
  refine (wp_callNextW (callee := self) (a0 := i1) (a1 := ⟨1⟩) (by omega) (by omega) (by show 1 < m3; omega)
    (fun w hw => by rcases List.mem_singleton.1 hw with rfl; show 2 < m3; omega)).weaken ?_
  intro r' m4 s4 hm34 ⟨_, hr', hcT, hcF⟩
  refine wp_withGuard_bind (cond := nc) (by omega) (fun g2 m5 s5 hm45 _ lg5 => ?_)
  have hpure : SemWP V g2 (true && (V nc.id).getLsbD 0) m5 s5 (pure z) (fun a _ s => a = z ∧ s.log = s5.log) :=
    .pure fun _ _ _ => ⟨rfl, rfl⟩
  refine hpure.weaken ?_
  intro a m6 s6 hm56 ⟨ha, ls6⟩
  rw [ha]
  dsimp only [SemBranchJoin.join]
  refine (wp_muxW (n := m6) (c := more) (t := r') (f := z) (by omega) (by omega) (by omega)).weaken ?_
  intro w _ e' _ ⟨_, _, lm, _⟩
  by_cases hlt : i.toNat < 255
  · obtain ⟨q, lq, _, _, hst0⟩ := hcT (by rw [hbit, decide_eq_true hlt]; rfl)
    refine ⟨r, e3.reply, e5.reply, [(.call 29#64 (i + 1#64) tabV0 s3.fuel [tabV3], q)], ?_, hc0, hc3,
      fun _ => ⟨s3.fuel, q, rfl, hst0⟩⟩
    rw [lm, ls6, lg5, lq, lg1, l11, li1, lself, hlog, vself, vi1, h0, h1]
    simp only [List.map_cons, List.map_nil, ht]
  · obtain ⟨lq, _⟩ := hcF (by rw [hbit, decide_eq_false hlt]; rfl)
    exact ⟨r, e3.reply, e5.reply, [], by rw [lm, ls6, lg5, lq, lg1, l11, li1, lself, hlog, List.append_nil],
      hc0, hc3, fun h => absurd h hlt⟩

theorem opTabBoth_step {mem : Heap} {sponge : SpongeRel} {i tabV0 tabV3 fi ret fo : B64}
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨29#64, i, tabV0, fi, ret, fo, 0#64, [tabV3]⟩) :
    i.toNat < 256 ∧
      (mem (tabV0 + i)).1 = BitVec.ofNat 64 (ctlOf 0 i.toNat) ∧
      (mem (tabV3 + i)).1 = BitVec.ofNat 64 (ctlOf 3 i.toNat) ∧
      (i.toNat < 255 → ∃ fi' ret' fo',
        BookSem sbpfEvidenceBook mem sponge ⟨29#64, i + 1#64, tabV0, fi', ret', fo', 0#64, [tabV3]⟩) := by
  cases hder with
  | mk _ calls hrun hcalls =>
    obtain ⟨s, hs, hrid, hnc, rs, _, _, hst, hclog, hrep⟩ := hrun
    have hsEq : s = opTabBothSrc :=
      outer_unique (by simp [outerSrcs]) s hs (hrid.trans (by rw [opTabBothSrc_meta.1]))
    subst hsEq
    have key := (SemM.evalSrcC_wp 29 "op_table_pair" 1 1 opTabBoth i tabV0 fi [tabV3] rfl rs
      (fun _ log => OpTabBothSpec i tabV0 tabV3 log)
      (fun _ _ h0 h1 hc hl => opTabBoth_wp h0 h1 (hc 0 (by decide)) hl) hst).2
    obtain ⟨row, c0, c3, rest, hlog, hv0, hv3, hcall⟩ := key
    have hr : ∀ q ∈ [(.table opTable i, row), (.read (tabV0 + i), c0), (.read (tabV3 + i), c3)] ++ rest,
        ReplyOk mem sponge q := fun q m => hrep q (hlog ▸ m)
    obtain ⟨j, hj, hij, hrow⟩ := hr (.table opTable i, row) (by simp)
    have hc0' : c0 = [(mem (tabV0 + i)).1, (mem (tabV0 + i)).2] := hr (.read (tabV0 + i), c0) (by simp)
    have hc3' : c3 = [(mem (tabV3 + i)).1, (mem (tabV3 + i)).2] := hr (.read (tabV3 + i), c3) (by simp)
    rw [opTable_length] at hj
    have hi : i.toNat = j := by rw [hij, BitVec.toNat_ofNat]; omega
    refine ⟨by omega, ?_, ?_, fun hlt => ?_⟩
    · have e0 : (mem (tabV0 + i)).1 = c0.getD 0 0#64 := by rw [hc0']; rfl
      rw [e0, hv0, hrow, opTable_row j hj 0 (by decide), hi]
    · have e3' : (mem (tabV3 + i)).1 = c3.getD 0 0#64 := by rw [hc3']; rfl
      rw [e3', hv3, hrow, opTable_row j hj 3 (by decide), hi]
    · obtain ⟨fuel, q, hrest, hst0⟩ := hcall hlt
      have hmem : ⟨29#64, i + 1#64, tabV0, fuel, q.getD 0 0#64, q.getD 1 0#64, q.getD 2 0#64, [tabV3]⟩ ∈ calls := by
        dsimp only at hclog
        unfold opTabBothSrc at hclog
        rw [← hclog, hlog, hrest]; simp [callRec]
      have hd := hcalls _ hmem
      rw [hst0] at hd
      exact ⟨fuel, q.getD 0 0#64, q.getD 1 0#64, hd⟩

theorem opTabBoth_from {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : B64} :
    ∀ (rem : Nat) {i fi ret fo : B64}, i.toNat + rem = 256 →
      BookSem sbpfEvidenceBook mem sponge ⟨29#64, i, tabV0, fi, ret, fo, 0#64, [tabV3]⟩ →
      ∀ j, i.toNat ≤ j → j < 256 →
        (mem (tabV0 + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf 0 j) ∧
        (mem (tabV3 + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf 3 j)
  | 0, _, _, _, _, h, _ => fun _ hle hlt => by omega
  | rem + 1, i, fi, ret, fo, hsum, hr => by
    obtain ⟨hi, hv0, hv3, hnext⟩ := opTabBoth_step hr
    intro j hle hlt
    by_cases heq : j = i.toNat
    · subst heq
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨hv0, hv3⟩
    · have hi255 : i.toNat < 255 := by omega
      obtain ⟨fi', ret', fo', hr'⟩ := hnext hi255
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      exact opTabBoth_from rem (by omega) hr' j (by omega) hlt

/-- **Shared opcode table soundness**: a single pass of `opTabBoth` from `i = 0` checks all
256 entries of both the v0 (SPL) and v3 (counter) tables. -/
theorem opTabBoth_sound {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 fi ret fo : B64}
    (hr : BookSem sbpfEvidenceBook mem sponge ⟨29#64, 0#64, tabV0, fi, ret, fo, 0#64, [tabV3]⟩) :
    ∀ j < 256,
      (mem (tabV0 + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf 0 j) ∧
      (mem (tabV3 + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf 3 j) :=
  fun j hj => opTabBoth_from 256 (by decide) hr j (Nat.zero_le _) hj

/-! ## Constructing `BookSem sparseCallBook` for `rOpTab` from verified table cells -/

private def opTabSrc : SemSrc := SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg

private theorem opTabSrc_mem : opTabSrc ∈ sparseCallBook.srcs := by
  simp [opTabSrc, sparseCallBook]

/-- Parameterized forward step of `opTabProg` over an abstract table `tbl` (avoids expanding `opTable`). -/
private theorem eval_opTabSrc_ok_gen {mem : Heap} {sponge : SpongeRel} (tbl : List (List B64))
    (hnorm : normTbl 4 tbl = tbl) {i : Nat} (hi : i < 256) (hlen : i < tbl.length)
    (hrow0 : (tbl.getD i []).getD 0 0#64 = BitVec.ofNat 64 (ctlOf 0 i))
    (hrow3 : (tbl.getD i []).getD 3 0#64 = BitVec.ofNat 64 (ctlOf 3 i))
    {ver tab fo : B64} (hver : ver = 0#64 ∨ ver = 3#64)
    (hcell : (mem (tab + BitVec.ofNat 64 i)).1 = BitVec.ofNat 64 (ctlOf ver.toNat i))
    (hfo : fo.toNat + (256 - i) < 2 ^ 64) :
    let fuelIn := fo + BitVec.ofNat 64 (256 - i)
    let rs := if i < 255 then [tbl.getD i [], [(mem (tab + BitVec.ofNat 64 i)).1, (mem (tab + BitVec.ofNat 64 i)).2], [0#64, fo, 0#64]]
              else [tbl.getD i [], [(mem (tab + BitVec.ofNat 64 i)).1, (mem (tab + BitVec.ofNat 64 i)).2]]
    let src : SemSrc := { regionId := rOpTab, name := "sbpf_op_table", cost := 1, ops := opTabOps tbl, ret := 33, slotBase := 0, ncarry := 1 }
    let out := evalSrc src (BitVec.ofNat 64 i) ver fuelIn [tab] rs
    out.ret = 0#64 ∧ out.fuelOut = fo ∧ out.status = 0#64 ∧
      out.log.filterMap callRec =
        (if i < 255 then [⟨BitVec.ofNat 64 rOpTab, BitVec.ofNat 64 (i + 1), ver, fo + BitVec.ofNat 64 (255 - i), 0#64, fo, 0#64, [tab]⟩] else []) ∧
      ∀ q ∈ out.log, ReplyOk mem sponge q := by
  intro fuelIn rs src out
  have hfge : 1 ≤ fuelIn.toNat := by
    have : fuelIn.toNat = fo.toNat + (256 - i) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hfsub : fuelIn - 1#64 = fo + BitVec.ofNat 64 (255 - i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [← BitVec.ofNat_add]
  have hlt255 : decide ((BitVec.ofNat 64 i).toNat < (255#64 : B64).toNat) = decide (i < 255) := by
    rw [BitVec.toNat_ofNat]; simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  have hs00 : WordCompile.ShiftOp.eval (.sll 63) 0#64 = 0#64 := by decide
  have hs01 : WordCompile.ShiftOp.eval (.sar 63) 0#64 = 0#64 := by decide
  have hs02 : WordCompile.ShiftOp.eval (.sll 62) 0#64 = 0#64 := by decide
  have hs30 : WordCompile.ShiftOp.eval (.sll 63) 3#64 = 0x8000000000000000#64 := by decide
  have hs31 : WordCompile.ShiftOp.eval (.sar 63) 0x8000000000000000#64 = BitVec.allOnes 64 := by decide
  have hs32 : WordCompile.ShiftOp.eval (.sll 62) 3#64 = 0xc000000000000000#64 := by decide
  have hs33 : WordCompile.ShiftOp.eval (.sar 63) 0xc000000000000000#64 = BitVec.allOnes 64 := by decide
  have hnot0 : ~~~(BitVec.allOnes 64) = 0#64 := by decide
  have hnot1 : ~~~(0#64 : B64) = BitVec.allOnes 64 := by decide
  have hand0 : (BitVec.allOnes 64) &&& 0#64 = 0#64 := by decide
  have hand1 : (BitVec.allOnes 64) &&& (BitVec.allOnes 64) = BitVec.allOnes 64 := by decide
  have hlsb1 : (BitVec.allOnes 64).getLsbD 0 = true := by decide
  have hlsb0 : (0#64 : B64).getLsbD 0 = false := by decide
  have hallNe : (BitVec.allOnes 64 == 0#64) = false := by decide
  have h0eq : ((0#64 : B64) == 0#64) = true := by decide
  have hrange4 : List.range 4 = [0, 1, 2, 3] := rfl
  have h0n : (0#64 : B64).toNat = 0 := rfl
  have h3n : (3#64 : B64).toNat = 3 := rfl
  rcases hver with rfl | rfl
  all_goals
    (try rw [h0n] at hcell)
    (try rw [h3n] at hcell)
    by_cases hlt : i < 255
    · simp only [out, src, rs, hlt, ↓reduceIte, evalSrc, einit, opTabOps, opTabTail,
        ESt.runs, ESt.ask, ESt.push, ESt.pushAll, ESt.v, ESt.reply, estepX, estep,
        treadOp, readOp, trapOp, callOp, maskOf, hrange4,
        Bool.and_true, Bool.and_false, Bool.false_eq_true,
        List.headD_cons, List.tail_cons,
        hs00, hs01, hs02, hs30, hs31, hs32, hs33, hnot0, hand0, hand1, hlsb1, hlsb0,
        Nat.not_lt.2 hfge, hnorm, hrow0, hrow3, hcell, hlt255, hi1, hfsub,
        BitVec.xor_self, decide_true,
        List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append,
        List.filterMap_cons, List.filterMap_nil, callRec, ReplyOk, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      rintro q (rfl | rfl | rfl)
      · exact ⟨i, hlen, rfl, rfl⟩
      · exact congrArg (fun x => [x, (mem (tab + BitVec.ofNat 64 i)).2]) hcell.symm
      · trivial
    · have h255 : i = 255 := by omega
      subst h255
      simp only [out, src, rs, show ¬ (255 < 255) by decide, ↓reduceIte, evalSrc, einit, opTabOps, opTabTail,
        ESt.runs, ESt.ask, ESt.push, ESt.pushAll, ESt.v, ESt.reply, estepX, estep,
        treadOp, readOp, trapOp, callOp, maskOf, hrange4,
        Bool.and_true, Bool.and_false, Bool.false_eq_true,
        List.headD_cons, List.tail_cons,
        hs00, hs01, hs02, hs30, hs31, hs32, hs33, hnot0, hnot1, hand0, hand1, hlsb1, hlsb0,
        Nat.not_lt.2 hfge, hnorm, hrow0, hrow3, hcell, hlt255, hfsub,
        BitVec.xor_self, decide_true, decide_false,
        List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append,
        List.filterMap_cons, List.filterMap_nil, callRec, ReplyOk, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨trivial, by simp, trivial, trivial, ?_⟩
      rintro q (rfl | rfl)
      · exact ⟨255, hlen, rfl, rfl⟩
      · exact congrArg (fun x => [x, (mem (tab + BitVec.ofNat 64 255)).2]) hcell.symm

/-- One step of `opTabProg` succeeds with `ret = 0`, `status = 0`, `fuelOut = fo` for `ver ∈ {0, 3}`
whenever cell `tab + i` holds `ctlOf ver i`. -/
private theorem eval_opTabSrc_ok {mem : Heap} {sponge : SpongeRel} {i : Nat} (hi : i < 256)
    {ver tab fo : B64} (hver : ver = 0#64 ∨ ver = 3#64)
    (hcell : (mem (tab + BitVec.ofNat 64 i)).1 = BitVec.ofNat 64 (ctlOf ver.toNat i))
    (hfo : fo.toNat + (256 - i) < 2 ^ 64) :
    let fuelIn := fo + BitVec.ofNat 64 (256 - i)
    let rs := if i < 255 then [opTable.getD i [], [(mem (tab + BitVec.ofNat 64 i)).1, (mem (tab + BitVec.ofNat 64 i)).2], [0#64, fo, 0#64]]
              else [opTable.getD i [], [(mem (tab + BitVec.ofNat 64 i)).1, (mem (tab + BitVec.ofNat 64 i)).2]]
    let out := evalSrc opTabSrc (BitVec.ofNat 64 i) ver fuelIn [tab] rs
    out.ret = 0#64 ∧ out.fuelOut = fo ∧ out.status = 0#64 ∧
      out.log.filterMap callRec =
        (if i < 255 then [⟨BitVec.ofNat 64 rOpTab, BitVec.ofNat 64 (i + 1), ver, fo + BitVec.ofNat 64 (255 - i), 0#64, fo, 0#64, [tab]⟩] else []) ∧
      ∀ q ∈ out.log, ReplyOk mem sponge q := by
  have heq : opTabSrc = { regionId := rOpTab, name := "sbpf_op_table", cost := 1, ops := opTabOps opTable, ret := 33, slotBase := 0, ncarry := 1 } := by
    unfold opTabSrc; rw [opTabProg_eq]; exact opTabSrcOf_eq opTable
  intro fuelIn rs out
  dsimp only [out]
  rw [heq]
  exact eval_opTabSrc_ok_gen opTable opTable_norm hi (by rw [opTable_length]; exact hi)
    (opTable_row i hi 0 (by decide)) (opTable_row i hi 3 (by decide)) hver hcell hfo

theorem opTab_bookSem_from {mem : Heap} {sponge : SpongeRel} {ver tab fo : B64}
    (hver : ver = 0#64 ∨ ver = 3#64)
    (htab : ∀ j < 256, (mem (tab + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf ver.toNat j))
    (hfo : fo.toNat + 256 < 2 ^ 64) :
    ∀ (rem : Nat) {i : Nat}, i + rem = 256 → rem > 0 →
      BookSem sparseCallBook mem sponge
        ⟨BitVec.ofNat 64 rOpTab, BitVec.ofNat 64 i, ver, fo + BitVec.ofNat 64 rem, 0#64, fo, 0#64, [tab]⟩
  | 0, _, _, hpos => absurd hpos (Nat.not_lt_zero _)
  | rem + 1, i, hsum, _ => by
    have hi : i < 256 := by omega
    have hrem : 256 - i = rem + 1 := by omega
    have hstep := eval_opTabSrc_ok (mem := mem) (sponge := sponge) (fo := fo) hi hver (htab i hi) (by omega)
    dsimp only at hstep
    rw [hrem] at hstep
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep
    refine .mk _ _ ⟨opTabSrc, opTabSrc_mem, rfl, rfl, _, h1, h2, h3, h4, h5⟩ ?_
    intro c hc
    by_cases hlt : i < 255
    · rw [ite_eq_left hlt] at hc
      rcases List.mem_singleton.1 hc with rfl
      have hrem' : 255 - i = rem := by omega
      rw [hrem']
      exact opTab_bookSem_from hver htab hfo rem (by omega) (by omega)
    · rw [ite_eq_right hlt] at hc
      cases hc

/-- **Synthetic `rOpTab` derivation**: when cells `tab .. tab + 255` hold `ctlOf ver`, `sparseCallBook`
derives `rOpTab` cleanly from `i = 0` in 256 fuel. -/
theorem opTab_bookSem_of_mem {mem : Heap} {sponge : SpongeRel} {ver tab fo : B64}
    (hver : ver = 0#64 ∨ ver = 3#64)
    (htab : ∀ j < 256, (mem (tab + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf ver.toNat j))
    (hfo : fo.toNat + 256 < 2 ^ 64) :
    BookSem sparseCallBook mem sponge
      ⟨BitVec.ofNat 64 rOpTab, 0#64, ver, fo + 256#64, 0#64, fo, 0#64, [tab]⟩ :=
  opTab_bookSem_from hver htab hfo 256 (by decide) (by decide)

/-! ## Lifting `BookSem repeatedSparse` to `BookSem sparseCallBook` -/

private theorem estepX_calls_nonempty {es : ESt} {xs : List Dsig.BinField.BinExt320} {op : SOp}
    (h : callsHaveCarry op = true)
    (hnl : SemBookLookFree.sopNoLook op = true)
    (hlog : ∀ r ∈ es.log.filterMap callRec, r.carry.length ≠ 0) :
    ∀ r ∈ (estepX (es, xs) op).1.log.filterMap callRec, r.carry.length ≠ 0 := by
  have hpush : ∀ q, callRec q = none →
      ∀ r ∈ (es.log ++ [q]).filterMap callRec, r.carry.length ≠ 0 := by
    intro q hq r hr
    rw [List.filterMap_append, List.filterMap_cons_none hq, List.filterMap_nil, List.append_nil] at hr
    exact hlog r hr
  have hpush2 : ∀ q1 q2, callRec q1 = none → callRec q2 = none →
      ∀ r ∈ ((es.log ++ [q1]) ++ [q2]).filterMap callRec, r.carry.length ≠ 0 := by
    intro q1 q2 hq1 hq2 r hr
    rw [List.filterMap_append, List.filterMap_cons_none hq2, List.filterMap_nil, List.append_nil,
        List.filterMap_append, List.filterMap_cons_none hq1, List.filterMap_nil, List.append_nil] at hr
    exact hlog r hr
  cases op
  case call c dst a b cs adj =>
    simp only [estepX, estep, callOp, ESt.push, ESt.pushAll, ESt.ask]
    split
    · intro r hr
      rw [List.filterMap_append, List.filterMap_cons_some (rfl : callRec _ = some _), List.filterMap_nil,
          List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hlog r hr
      · simpa [callsHaveCarry] using h
    · exact hlog
  case callRow0 c src a b cs =>
    simp only [estepX, estep, callOp, ESt.push, ESt.pushAll, ESt.ask]
    split
    · intro r hr
      rw [List.filterMap_append, List.filterMap_cons_some (rfl : callRec _ = some _), List.filterMap_nil,
          List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hlog r hr
      · simpa [callsHaveCarry] using h
    · exact hlog
  case look => simp [SemBookLookFree.sopNoLook] at hnl
  case peek => simp [SemBookLookFree.sopNoLook] at hnl
  all_goals
    simp only [estepX, estep, treadOp, readOp, hashReadOp,
      allocOp, hashOp, hashAlOp, trapOp, blockOp, twistRdOp, twistWrOp, ESt.ask, ESt.push, ESt.pushAll] at *
    first
      | exact hlog
      | exact hpush _ rfl
      | (split <;> first | exact hlog | exact hpush _ rfl | exact hpush2 _ _ rfl rfl)

private theorem foldl_calls_nonempty : ∀ (os : List SOp) (p : ESt × List Dsig.BinField.BinExt320),
    os.all callsHaveCarry = true →
    os.all SemBookLookFree.sopNoLook = true →
    (∀ r ∈ p.1.log.filterMap callRec, r.carry.length ≠ 0) →
    ∀ r ∈ (os.foldl estepX p).1.log.filterMap callRec, r.carry.length ≠ 0
  | [], _, _, _, hlog => hlog
  | o :: os, p, hall, hnl, hlog => by
    rw [List.all_cons, Bool.and_eq_true] at hall hnl
    exact foldl_calls_nonempty os _ hall.2 hnl.2 (estepX_calls_nonempty hall.1 hnl.1 hlog)

private theorem repeatedEntry_noLook_aux (l : List SOp) (acc : Array SOp)
    (hacc : ∀ op ∈ acc.toList, SemBookLookFree.sopNoLook op = true)
    (hl : ∀ op ∈ l, SemBookLookFree.sopNoLook op = true) :
    ∀ op ∈ (Id.run (do
      let mut ops := acc
      for op in l do
        let mut out := op
        match op with
        | .callRow0 en target a b cs =>
          if target == SbpfChiplets.rOpTab then
            out := .const 0#64
          else if target == SbpfSparse.rOpen then
            out := .call en 0 a b cs false
          else if target == SbpfChiplets.rDecode then
            out := .call en 1 a b cs false
        | _ => pure ()
        ops := ops.push out
      return ops.toList)), SemBookLookFree.sopNoLook op = true := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons o os ih =>
    have ho : SemBookLookFree.sopNoLook o = true := hl o List.mem_cons_self
    have hos : ∀ x ∈ os, SemBookLookFree.sopNoLook x = true := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hstep : ∀ x, SemBookLookFree.sopNoLook x = true →
        ∀ y ∈ (acc.push x).toList, SemBookLookFree.sopNoLook y = true := by
      intro x hx y hy
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hacc y hy
      · exact hx
    cases o with
    | callRow0 en target a b cs =>
      by_cases h1 : (target == SbpfChiplets.rOpTab) = true
      · simp only [Id.run, Bind.bind, Pure.pure, List.forIn_cons, h1, ↓reduceIte]
        exact ih _ (hstep _ rfl) hos
      · by_cases h2 : (target == SbpfSparse.rOpen) = true
        · simp only [Id.run, Bind.bind, Pure.pure, List.forIn_cons, h1, h2, ↓reduceIte]
          exact ih _ (hstep _ rfl) hos
        · by_cases h3 : (target == SbpfChiplets.rDecode) = true
          · simp only [Id.run, Bind.bind, Pure.pure, List.forIn_cons, h1, h2, h3, ↓reduceIte]
            exact ih _ (hstep _ rfl) hos
          · simp only [Id.run, Bind.bind, Pure.pure, List.forIn_cons, h1, h2, h3]
            exact ih _ (hstep _ rfl) hos
    | _ =>
      simp only [Id.run, Bind.bind, Pure.pure, List.forIn_cons]
      exact ih _ (hstep _ ho) hos

private theorem repeatedEntry_regionId (x : SemSrc) : (repeatedEntry x).regionId = x.regionId := rfl
private theorem repeatedEntry_ncarry (x : SemSrc) : (repeatedEntry x).ncarry = x.ncarry := rfl
private theorem repeatedEntry_ret (x : SemSrc) : (repeatedEntry x).ret = x.ret := rfl
private theorem einit_of_cost {src : SemSrc} (hc : src.cost = 3) (a0 a1 fi : B64) (rs : List Reply) :
    einit src a0 a1 fi [] rs =
      ⟨[a0, a1], if fi.toNat < 3 then 1#64 else 0#64, fi - 3#64, rs, []⟩ := by
  unfold einit; rw [hc]; rfl
private theorem repeatedEntry_ops_of_src (y : SemSrc) :
    (repeatedEntry { regionId := 0, name := "", cost := 0, ops := y.ops, ret := 0, slotBase := 0, ncarry := 0 }).ops =
    (repeatedEntry y).ops := by
  cases y; rfl

private theorem repeatedSparse_noLook : ∀ s ∈ repeatedSparse.srcs, s.ops.all SemBookLookFree.sopNoLook = true := by
  intro s hs
  simp only [repeatedSparse, List.mem_cons] at hs
  rcases hs with rfl | htail
  · rw [List.all_eq_true]
    have h0 := List.all_eq_true.1 (List.all_eq_true.1 SbpfSparse.sparseCallBook_noLook sparseEntrySrc (by
      show sparseEntrySrc ∈ sparseCallBook.srcs
      simp only [sparseCallBook, List.cons_append]
      exact List.mem_cons_self))
    exact repeatedEntry_noLook_aux sparseEntrySrc.ops #[] (fun _ h => by cases h) h0
  · exact List.all_eq_true.1 SbpfSparse.sparseCallBook_noLook s (List.mem_of_mem_drop htail)

/-- Every region of `repeatedSparse` other than region `0` is identical in `sparseCallBook`, and
cannot call region `0` (which is the unique region with `ncarry = 0`). -/
theorem repeatedSparse_sub_to_sparse {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (hder : BookSem repeatedSparse mem sponge r) (hne : r.region ≠ 0#64) :
    BookSem sparseCallBook mem sponge r := by
  induction hder with
  | mk r calls hrun hcalls ih =>
    obtain ⟨s, hs, hrid, hnc, rs, h1, h2, h3, h4, h5⟩ := hrun
    have hs' : s ∈ sparseCallBook.srcs := by
      simp only [repeatedSparse, List.mem_cons] at hs
      rcases hs with heq | htail
      · exfalso
        have h0 : s.regionId = 0 := heq ▸ (repeatedEntry_regionId sparseEntrySrc).trans sparseEntrySrc_regionId
        rw [h0] at hrid
        exact hne hrid.symm
      · exact List.mem_of_mem_drop htail
    have hcalls_ne : ∀ c ∈ calls, c.carry.length ≠ 0 := by
      unfold evalSrc at h4
      rw [← h4]
      exact foldl_calls_nonempty s.ops _ (List.all_eq_true.1 repeatedSparse_noCallZero s hs)
        (repeatedSparse_noLook s hs) (by simp [einit])
    refine .mk _ calls ⟨s, hs', hrid, hnc, rs, h1, h2, h3, h4, h5⟩ ?_
    intro c hc
    refine ih c hc ?_
    intro h0
    have hcn := hcalls_ne c hc
    cases hcalls c hc with
    | mk _ _ hrc _ =>
      obtain ⟨t, ht, htid, htnc, _⟩ := hrc
      exact hcn (htnc.trans (repeatedSparse_zero_ncarry t ht (htid.trans h0)))

/-! ## Lockstep replay of `repeatedEntry sparseEntrySrc` into `sparseEntrySrc` -/

private def isOpTabCall : SOp → Bool
  | .callRow0 _ t _ _ _ => t == rOpTab
  | _ => false

private def isNoCallNoField : SOp → Bool
  | .call .. | .callRow0 .. | .look .. | .peek .. | .extLin .. | .extMul .. | .extFromWords .. | .extToWords .. => false
  | _ => true

private def isNoField : SOp → Bool
  | .extLin .. | .extMul .. | .extFromWords .. | .extToWords .. => false
  | _ => true

private def mapSuffixOp : SOp → SOp
  | .callRow0 en t a b cs =>
    if t == rOpen then .call en 0 a b cs false
    else if t == rDecode then .call en 1 a b cs false
    else .callRow0 en t a b cs
  | o => o

private def splitAtOpTab : List SOp → List SOp × Option SOp × List SOp
  | [] => ([], none, [])
  | o :: os =>
    if isOpTabCall o then ([], some o, os)
    else
      let (pre, mid, post) := splitAtOpTab os
      (o :: pre, mid, post)

private theorem estep_status_ne_zero {es : ESt} {op : SOp} (h : es.status ≠ 0#64) :
    (estep es op).status ≠ 0#64 := by
  have hr : ∀ x, es.runs x = false := fun x => by simp [ESt.runs, h]
  cases op <;> simp [estep, hr, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask, h]

private theorem foldl_estep_status_ne_zero : ∀ (os : List SOp) (es : ESt),
    es.status ≠ 0#64 → (os.foldl estep es).status ≠ 0#64
  | [], _, h => h
  | _o :: os, _es, h => foldl_estep_status_ne_zero os _ (estep_status_ne_zero h)

private theorem foldl_estepX_noField : ∀ (os : List SOp) (es : ESt) (xs : List Dsig.BinField.BinExt320),
    os.all isNoField = true → (os.foldl estepX (es, xs)).1 = os.foldl estep es
  | [], _, _, _ => rfl
  | o :: os, es, xs, hall => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    have hstep : estepX (es, xs) o = (estep es o, xs) := by
      cases o <;> first | rfl | exact Bool.noConfusion hall.1
    rw [List.foldl_cons, hstep, List.foldl_cons]
    exact foldl_estepX_noField os _ xs hall.2

private theorem estep_replay_one {es : ESt} {op : SOp} (hnc : isNoCallNoField op = true ∨ True)
    (δ : B64) (hδ : δ = 0#64 ∨ isNoCallNoField op = true)
    (logPre : List (Query × Reply)) (tail : List Reply)
    (hop : SOp) (hmatch : hop = op ∨ (∃ en a b cs, op = .call en 0 a b cs false ∧ hop = .callRow0 en rOpen a b cs ∧ es.v 0 = BitVec.ofNat 64 rOpen) ∨
      (∃ en a b cs, op = .call en 1 a b cs false ∧ hop = .callRow0 en rDecode a b cs ∧ es.v 1 = BitVec.ofNat 64 rDecode)) :
    let e1 := estep es op
    let added := e1.log.drop es.log.length
    let es' : ESt := { vals := es.vals, status := es.status, fuel := es.fuel + δ, rs := added.map Prod.snd ++ tail, log := logPre }
    let e1' := estep es' hop
    e1'.vals = e1.vals ∧ e1'.status = e1.status ∧ e1'.fuel = e1.fuel + δ ∧
      e1'.rs = tail ∧ e1'.log = logPre ++ added ∧ e1.log = es.log ++ added := by
  have heq_runs : ∀ (f : B64) (rs : List Reply) (x : B64),
      ({ vals := es.vals, status := es.status, fuel := f, rs := rs, log := logPre } : ESt).runs x = es.runs x :=
    fun _ _ _ => rfl
  have heq_v : ∀ (f : B64) (rs : List Reply),
      ({ vals := es.vals, status := es.status, fuel := f, rs := rs, log := logPre } : ESt).v = es.v :=
    fun _ _ => rfl
  have hhop : ∀ (e : ESt), e.vals = es.vals → estep e hop = estep e op := by
    intro e hv
    rcases hmatch with rfl | ⟨en, a, b, cs, rfl, rfl, h0⟩ | ⟨en, a, b, cs, rfl, rfl, h1⟩
    · rfl
    · simp only [estep, ESt.v, hv]; rw [show es.vals.getD 0 0#64 = BitVec.ofNat 64 rOpen from h0]
    · simp only [estep, ESt.v, hv]; rw [show es.vals.getD 1 0#64 = BitVec.ofNat 64 rDecode from h1]
  dsimp only
  rw [hhop ⟨es.vals, es.status, es.fuel + δ, ((estep es op).log.drop es.log.length).map Prod.snd ++ tail, logPre⟩ rfl]
  cases op
  case trap c =>
    cases hr : es.runs (es.v c) <;> simp [estep, trapOp, heq_runs, heq_v, hr]
  case consRead c p =>
    cases hr : es.runs (es.v c) <;> simp [estep, readOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply]
  case consAlloc c f g =>
    cases hr : es.runs (es.v c) <;> simp [estep, allocOp, heq_runs, heq_v, hr, ESt.ask, ESt.push, ESt.pushAll, ESt.reply]
  case hashAlloc c v0 v1 v2 v3 =>
    cases hr : es.runs (es.v c) <;> simp [estep, allocOp, heq_runs, heq_v, hr, ESt.ask, ESt.push, ESt.pushAll, ESt.reply]
  case hashRead c p =>
    cases hr : es.runs (es.v c) <;> simp [estep, hashReadOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply, List.append_assoc]
  case hash c ins =>
    cases hr : es.runs (es.v c) <;> simp [estep, hashOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply]
  case hashAl ins nout =>
    simp [estep, hashAlOp, heq_v, ESt.ask, ESt.pushAll, ESt.reply]
  case look c src pos a0 a1 cs =>
    cases hr : es.runs (es.v c) <;> simp [estep, lookOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply]
  case peek c src pos n =>
    cases hr : es.runs (es.v c) <;> simp [estep, peekOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply]
  case tread c key tbl pos n =>
    cases hr : es.runs (es.v c) <;> simp [estep, treadOp, heq_runs, heq_v, hr, ESt.ask, ESt.pushAll, ESt.reply]
  case block c ins =>
    simp [estep, blockOp, heq_v, ESt.ask, ESt.pushAll, ESt.reply]
  case twistRd p cell c a =>
    cases hr : es.runs (es.v c) <;> simp [estep, twistRdOp, heq_runs, heq_v, hr, ESt.ask, ESt.push, ESt.pushAll, ESt.reply]
  case twistWr cell v =>
    simp [estep, twistWrOp, heq_v, ESt.ask, ESt.reply]
  case call c k a0 a1 cs adj =>
    rcases hδ with rfl | hbad
    · cases hr : es.runs (es.v c) <;> simp [estep, callOp, heq_runs, heq_v, hr, ESt.ask, ESt.push, ESt.pushAll, ESt.reply]
    · exact Bool.noConfusion hbad
  case callRow0 c src a0 a1 cs =>
    rcases hδ with rfl | hbad
    · cases hr : es.runs (es.v c) <;> simp [estep, callOp, heq_runs, heq_v, hr, ESt.ask, ESt.push, ESt.pushAll, ESt.reply]
    · exact Bool.noConfusion hbad
  all_goals simp [estep, heq_v, ESt.push, ESt.pushAll]

private theorem estep_vals_prefix (es : ESt) (op : SOp) :
    ∃ ext, (estep es op).vals = es.vals ++ ext := by
  cases op <;> simp only [estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask]
  all_goals first
    | exact ⟨[], (List.append_nil _).symm⟩
    | exact ⟨_, rfl⟩
    | (split <;> first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩)

private theorem estep_v_preserved {es : ESt} {op : SOp} {i : Nat} (hi : i < es.vals.length) :
    (estep es op).v i = es.v i := by
  obtain ⟨ext, hv⟩ := estep_vals_prefix es op
  simp only [ESt.v, hv, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem est_ext {a b : ESt} (h1 : a.vals = b.vals) (h2 : a.status = b.status)
    (h3 : a.fuel = b.fuel) (h4 : a.rs = b.rs) (h5 : a.log = b.log) : a = b := by
  cases a; cases b; dsimp only at h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5; rfl

private theorem foldl_replay_pre : ∀ (os : List SOp) (es : ESt) (δ : B64) (logPre : List (Query × Reply)) (tail : List Reply),
    os.all isNoCallNoField = true →
    let eEnd := os.foldl estep es
    let added := eEnd.log.drop es.log.length
    let es' : ESt := { vals := es.vals, status := es.status, fuel := es.fuel + δ, rs := added.map Prod.snd ++ tail, log := logPre }
    let eEnd' := os.foldl estep es'
    eEnd'.vals = eEnd.vals ∧ eEnd'.status = eEnd.status ∧ eEnd'.fuel = eEnd.fuel + δ ∧
      eEnd'.rs = tail ∧ eEnd'.log = logPre ++ added ∧ eEnd.log = es.log ++ added
  | [], es, δ, logPre, tail, _ => by simp
  | o :: os, es, δ, logPre, tail, hall => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    have h1 := estep_replay_one (es := es) (.inl hall.1) δ (.inr hall.1) logPre
      (((os.foldl estep (estep es o)).log.drop (estep es o).log.length).map Prod.snd ++ tail) o (.inl rfl)
    dsimp only at h1
    obtain ⟨v1, s1, f1, r1, l1, g1⟩ := h1
    have ih := foldl_replay_pre os (estep es o) δ (logPre ++ (estep es o).log.drop es.log.length) tail hall.2
    dsimp only at ih
    obtain ⟨v2, s2, f2, r2, l2, g2⟩ := ih
    have hlog : (os.foldl estep (estep es o)).log = es.log ++ ((estep es o).log.drop es.log.length ++
        (os.foldl estep (estep es o)).log.drop (estep es o).log.length) :=
      g2.trans ((congrArg (· ++ _) g1).trans (List.append_assoc _ _ _))
    have hdrop : (os.foldl estep (estep es o)).log.drop es.log.length =
        (estep es o).log.drop es.log.length ++ (os.foldl estep (estep es o)).log.drop (estep es o).log.length :=
      (congrArg (List.drop es.log.length) hlog).trans List.drop_left
    dsimp only
    rw [List.foldl_cons, List.foldl_cons, hdrop, List.map_append, List.append_assoc]
    have heq : estep ⟨es.vals, es.status, es.fuel + δ,
        ((estep es o).log.drop es.log.length).map Prod.snd ++
          (((os.foldl estep (estep es o)).log.drop (estep es o).log.length).map Prod.snd ++ tail),
        logPre⟩ o =
      ⟨(estep es o).vals, (estep es o).status, (estep es o).fuel + δ,
        ((os.foldl estep (estep es o)).log.drop (estep es o).log.length).map Prod.snd ++ tail,
        logPre ++ (estep es o).log.drop es.log.length⟩ :=
      est_ext v1 s1 f1 r1 l1
    rw [heq]
    exact ⟨v2, s2, f2, r2, by rw [l2, List.append_assoc], hlog⟩

private theorem foldl_replay_post : ∀ (os : List SOp) (es : ESt) (logPre : List (Query × Reply)) (tail : List Reply),
    2 ≤ es.vals.length → es.v 0 = BitVec.ofNat 64 rOpen → es.v 1 = BitVec.ofNat 64 rDecode →
    let eEnd := (os.map mapSuffixOp).foldl estep es
    let added := eEnd.log.drop es.log.length
    let es' : ESt := { vals := es.vals, status := es.status, fuel := es.fuel, rs := added.map Prod.snd ++ tail, log := logPre }
    let eEnd' := os.foldl estep es'
    eEnd'.vals = eEnd.vals ∧ eEnd'.status = eEnd.status ∧ eEnd'.fuel = eEnd.fuel ∧
      eEnd'.rs = tail ∧ eEnd'.log = logPre ++ added ∧ eEnd.log = es.log ++ added
  | [], es, logPre, tail, _, _, _ => by simp
  | o :: os, es, logPre, tail, hlen, hv0, hv1 => by
    have hmatch : o = mapSuffixOp o ∨
        (∃ en a b cs, mapSuffixOp o = .call en 0 a b cs false ∧ o = .callRow0 en rOpen a b cs ∧ es.v 0 = BitVec.ofNat 64 rOpen) ∨
        (∃ en a b cs, mapSuffixOp o = .call en 1 a b cs false ∧ o = .callRow0 en rDecode a b cs ∧ es.v 1 = BitVec.ofNat 64 rDecode) := by
      cases o with
      | callRow0 en t a b cs =>
        unfold mapSuffixOp
        by_cases h1 : t = rOpen
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; exact .inr (.inl ⟨en, a, b, cs, rfl, rfl, hv0⟩)
        · by_cases h2 : t = rDecode
          · subst h2; simp only [show (rDecode == rOpen) = false by decide, beq_self_eq_true, ↓reduceIte]
            exact .inr (.inr ⟨en, a, b, cs, rfl, rfl, hv1⟩)
          · simp [h1, h2]
      | _ => exact .inl rfl
    have h1 := estep_replay_one (es := es) (.inr trivial) 0#64 (.inl rfl) logPre
      ((((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop (estep es (mapSuffixOp o)).log.length).map Prod.snd ++ tail)
      o hmatch
    dsimp only at h1
    simp only [BitVec.add_zero] at h1
    obtain ⟨v1, s1, f1, r1, l1, g1⟩ := h1
    obtain ⟨ext, hvext⟩ := estep_vals_prefix es (mapSuffixOp o)
    have hlen1 : 2 ≤ (estep es (mapSuffixOp o)).vals.length := by rw [hvext, List.length_append]; omega
    have hv0' : (estep es (mapSuffixOp o)).v 0 = BitVec.ofNat 64 rOpen := (estep_v_preserved (by omega)).trans hv0
    have hv1' : (estep es (mapSuffixOp o)).v 1 = BitVec.ofNat 64 rDecode := (estep_v_preserved (by omega)).trans hv1
    have ih := foldl_replay_post os (estep es (mapSuffixOp o)) (logPre ++ (estep es (mapSuffixOp o)).log.drop es.log.length) tail hlen1 hv0' hv1'
    dsimp only at ih
    obtain ⟨v2, s2, f2, r2, l2, g2⟩ := ih
    have hlog : ((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log =
        es.log ++ ((estep es (mapSuffixOp o)).log.drop es.log.length ++
          ((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop (estep es (mapSuffixOp o)).log.length) :=
      g2.trans ((congrArg (· ++ _) g1).trans (List.append_assoc _ _ _))
    have hdrop : ((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop es.log.length =
        (estep es (mapSuffixOp o)).log.drop es.log.length ++
          ((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop (estep es (mapSuffixOp o)).log.length :=
      (congrArg (List.drop es.log.length) hlog).trans List.drop_left
    dsimp only
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hdrop, List.map_append, List.append_assoc]
    have heq : estep ⟨es.vals, es.status, es.fuel,
        ((estep es (mapSuffixOp o)).log.drop es.log.length).map Prod.snd ++
          ((((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop (estep es (mapSuffixOp o)).log.length).map Prod.snd ++ tail),
        logPre⟩ o =
      ⟨(estep es (mapSuffixOp o)).vals, (estep es (mapSuffixOp o)).status, (estep es (mapSuffixOp o)).fuel,
        (((os.map mapSuffixOp).foldl estep (estep es (mapSuffixOp o))).log.drop (estep es (mapSuffixOp o)).log.length).map Prod.snd ++ tail,
        logPre ++ (estep es (mapSuffixOp o)).log.drop es.log.length⟩ :=
      est_ext v1 s1 f1 r1 l1
    rw [heq]
    exact ⟨v2, s2, f2, r2, by rw [l2, List.append_assoc], hlog⟩

/-- Association-list lookup (lightweight for `decide +kernel`, zero `HashMap` overhead). -/
private def alistGet {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, i => if i == k then some v else alistGet rest i

/-- Symbolic tracker for constants and cell reads in a straight-line no-call prefix. -/
private structure PreTrack where
  n : Nat
  ks : List (Nat × B64)
  reads : List (Nat × (B64 × Bool))

private def stepTrack (t : PreTrack) : SOp → PreTrack
  | .const c => { t with n := t.n + 1, ks := (t.n, c) :: t.ks }
  | .add a b =>
    let ks := match alistGet t.ks a, alistGet t.ks b with
      | some x, some y => (t.n, x + y) :: t.ks
      | _, _ => t.ks
    { t with n := t.n + 1, ks }
  | .consRead en p =>
    let reads := match alistGet t.ks en, alistGet t.ks p with
      | some e, some addr =>
        if e.getLsbD 0 then (t.n + 1, (addr, true)) :: (t.n, (addr, false)) :: t.reads
        else t.reads
      | _, _ => t.reads
    { t with n := t.n + 2, reads }
  | o => { t with n := t.n + o.outs }

private def trackOps (os : List SOp) : PreTrack :=
  os.foldl stepTrack ⟨2, [], []⟩

private def TrackInv (mem : Heap) (t : PreTrack) (es : ESt) : Prop :=
  es.vals.length = t.n ∧
  (∀ i c, alistGet t.ks i = some c → i < t.n ∧ es.v i = c) ∧
  (∀ i addr snd, alistGet t.reads i = some (addr, snd) → i < t.n ∧ es.v i = if snd then (mem addr).2 else (mem addr).1)

private theorem estep_vals_len (es : ESt) (o : SOp) (hnf : isNoField o = true) :
    (estep es o).vals.length = es.vals.length + o.outs := by
  cases o <;> simp only [isNoField, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll,
    ESt.ask, SOp.outs, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range] at hnf ⊢
  all_goals first
    | exact Bool.noConfusion hnf
    | omega
    | (split <;> simp [List.length_append, List.length_map, List.length_range] <;> omega)

private theorem stepTrack_sound {mem : Heap} {sponge : SpongeRel} {t : PreTrack} {es : ESt} {o : SOp}
    (hnf : isNoField o = true)
    (hinv : TrackInv mem t es) (hok : (estep es o).status = 0#64)
    (hrep : ∀ q ∈ (estep es o).log, ReplyOk mem sponge q) :
    TrackInv mem (stepTrack t o) (estep es o) := by
  have hst0 : es.status = 0#64 :=
    Classical.byContradiction fun hne => estep_status_ne_zero hne hok
  have hlen : (estep es o).vals.length = (stepTrack t o).n := by
    rw [estep_vals_len es o hnf, hinv.1]
    cases o <;> simp [stepTrack, SOp.outs]
  have hkeepK : ∀ i c, alistGet t.ks i = some c → i < (stepTrack t o).n ∧ (estep es o).v i = c := by
    intro i c hi
    obtain ⟨ilt, iv⟩ := hinv.2.1 i c hi
    refine ⟨by rw [← hlen, estep_vals_len es o hnf, hinv.1]; omega, (estep_v_preserved (by rw [hinv.1]; exact ilt)).trans iv⟩
  have hkeepR : ∀ i addr snd, alistGet t.reads i = some (addr, snd) →
      i < (stepTrack t o).n ∧ (estep es o).v i = if snd then (mem addr).2 else (mem addr).1 := by
    intro i addr snd hi
    obtain ⟨ilt, iv⟩ := hinv.2.2 i addr snd hi
    refine ⟨by rw [← hlen, estep_vals_len es o hnf, hinv.1]; omega, (estep_v_preserved (by rw [hinv.1]; exact ilt)).trans iv⟩
  cases o with
  | const c =>
    refine ⟨hlen, ?_, hkeepR⟩
    intro i x hx
    simp only [stepTrack, alistGet] at hx
    split at hx
    · rename_i heq
      have hi : i = t.n := beq_iff_eq.mp heq
      cases Option.some.inj hx; subst hi
      refine ⟨Nat.lt_succ_self _, ?_⟩
      simp [estep, ESt.push, ESt.pushAll, ESt.v, hinv.1]
    · exact hkeepK i x hx
  | add a b =>
    refine ⟨hlen, ?_, hkeepR⟩
    intro i x hx
    simp only [stepTrack] at hx
    cases ha : alistGet t.ks a with
    | none => simp only [ha] at hx; exact hkeepK i x hx
    | some va =>
      cases hb : alistGet t.ks b with
      | none => simp only [ha, hb] at hx; exact hkeepK i x hx
      | some vb =>
        simp only [ha, hb, alistGet] at hx
        split at hx
        · rename_i heq
          have hi : i = t.n := beq_iff_eq.mp heq
          cases Option.some.inj hx; subst hi
          refine ⟨Nat.lt_succ_self _, ?_⟩
          have hva := (hinv.2.1 a va ha).2
          have hvb := (hinv.2.1 b vb hb).2
          simp [ESt.v] at hva hvb
          simp [estep, ESt.push, ESt.pushAll, ESt.v, hinv.1, hva, hvb]
        · exact hkeepK i x hx
  | consRead en p =>
    refine ⟨hlen, hkeepK, ?_⟩
    intro i addr snd hi
    simp only [stepTrack] at hi
    cases hen : alistGet t.ks en with
    | none => simp only [hen] at hi; exact hkeepR i addr snd hi
    | some ve =>
      cases hp : alistGet t.ks p with
      | none => simp only [hen, hp] at hi; exact hkeepR i addr snd hi
      | some vp =>
        simp only [hen, hp] at hi
        split at hi
        · rename_i hbit
          have hruns : es.runs (es.v en) = true := by
            simp [ESt.runs, hst0, (hinv.2.1 en ve hen).2, hbit]
          have hread : estep es (.consRead en p) = (es.ask (.read vp)).pushAll [es.reply.getD 0 0#64, es.reply.getD 1 0#64] := by
            simp [estep, readOp, hruns, (hinv.2.1 p vp hp).2]
          have hmem : es.reply = [(mem vp).1, (mem vp).2] := by
            have hm : (.read vp, es.reply) ∈ (estep es (.consRead en p)).log := by
              rw [hread]; simp [ESt.pushAll, ESt.ask]
            exact hrep _ hm
          simp only [alistGet] at hi
          split at hi
          · rename_i heq1
            have hi1 : i = t.n + 1 := beq_iff_eq.mp heq1
            cases Option.some.inj hi; subst hi1
            refine ⟨by dsimp only [stepTrack]; omega, ?_⟩
            rw [hread]; simp [ESt.pushAll, ESt.ask, ESt.v, hinv.1, hmem]
          · split at hi
            · rename_i heq0
              have hi0 : i = t.n := beq_iff_eq.mp heq0
              cases Option.some.inj hi; subst hi0
              refine ⟨by dsimp only [stepTrack]; omega, ?_⟩
              rw [hread]; simp [ESt.pushAll, ESt.ask, ESt.v, hinv.1, hmem]
            · exact hkeepR i addr snd hi
        · exact hkeepR i addr snd hi
  | _ => exact ⟨hlen, hkeepK, hkeepR⟩

private theorem trackOps_sound {mem : Heap} {sponge : SpongeRel} :
    ∀ (os : List SOp) (t : PreTrack) (es : ESt),
      os.all isNoField = true →
      TrackInv mem t es → (os.foldl estep es).status = 0#64 →
      (∀ q ∈ (os.foldl estep es).log, ReplyOk mem sponge q) →
      TrackInv mem (os.foldl stepTrack t) (os.foldl estep es)
  | [], _, _, _, hinv, _, _ => hinv
  | o :: os, t, es, hnf, hinv, hok, hrep => by
    rw [List.all_cons, Bool.and_eq_true] at hnf
    have hlogSub : ∀ (l : List SOp) (e : ESt) (q : Query × Reply), q ∈ e.log → q ∈ (l.foldl estep e).log := by
      intro l; induction l with
      | nil => intro _ _ h; exact h
      | cons x xs ih =>
        intro e q hq
        refine ih _ q ?_
        have h1 := (estep_replay_one (es := e) (.inr trivial) 0#64 (.inl rfl) [] [] x (.inl rfl)).2.2.2.2.2
        rw [h1]; exact List.mem_append_left _ hq
    have hok1 : (estep es o).status = 0#64 :=
      Classical.byContradiction fun hne => foldl_estep_status_ne_zero os _ hne hok
    have hrep1 : ∀ q ∈ (estep es o).log, ReplyOk mem sponge q := fun q hq => hrep q (hlogSub os _ q hq)
    exact trackOps_sound os (stepTrack t o) (estep es o) hnf.2 (stepTrack_sound hnf.1 hinv hok1 hrep1) hok hrep

private def checkOpTabSplitOf (ops : List SOp) : Bool :=
  match splitAtOpTab ops with
  | (pre, some (.callRow0 en t z ver [tab]), post) =>
    let tr := trackOps pre
    let repOps := (repeatedEntry { regionId := 0, name := "", cost := 0, ops, ret := 0, slotBase := 0, ncarry := 0 }).ops
    t == rOpTab &&
    ops == pre ++ [.callRow0 en rOpTab z ver [tab]] ++ post &&
    repOps == pre ++ [.const 0#64] ++ post.map mapSuffixOp &&
    pre.all isNoCallNoField &&
    post.all isNoField &&
    ops.all isNoField &&
    repOps.all isNoField &&
    alistGet tr.ks en == some 1#64 &&
    alistGet tr.ks z == some 0#64 &&
    alistGet tr.reads ver == some (0#64, true) &&
    alistGet tr.reads tab == some (12#64, true)
  | _ => false

private theorem checkOpTabSplitOf_spec (ops : List SOp) (h : checkOpTabSplitOf ops = true) :
    ∃ pre en z ver tab post,
      ops = pre ++ [.callRow0 en rOpTab z ver [tab]] ++ post ∧
      (repeatedEntry { regionId := 0, name := "", cost := 0, ops, ret := 0, slotBase := 0, ncarry := 0 }).ops =
        pre ++ [.const 0#64] ++ post.map mapSuffixOp ∧
      pre.all isNoCallNoField = true ∧
      post.all isNoField = true ∧
      ops.all isNoField = true ∧
      (repeatedEntry { regionId := 0, name := "", cost := 0, ops, ret := 0, slotBase := 0, ncarry := 0 }).ops.all isNoField = true ∧
      alistGet (trackOps pre).ks en = some 1#64 ∧
      alistGet (trackOps pre).ks z = some 0#64 ∧
      alistGet (trackOps pre).reads ver = some (0#64, true) ∧
      alistGet (trackOps pre).reads tab = some (12#64, true) := by
  unfold checkOpTabSplitOf at h
  cases hspl : splitAtOpTab ops with
  | mk pre mp =>
    cases mp with
    | mk mid post =>
      rw [hspl] at h
      cases mid with
      | none => cases h
      | some op =>
        cases op with
        | callRow0 en t z ver cs =>
          cases cs with
          | nil => cases h
          | cons tab rest =>
            cases rest with
            | cons _ _ => cases h
            | nil =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htr, hsp⟩, hrep_ops⟩, hpre_nc⟩, hpost_nf⟩, hsp_nf⟩, hrep_nf⟩, hken⟩, hkz⟩, hrver⟩, hrtab⟩ := h
              exact ⟨pre, en, z, ver, tab, post, hsp, hrep_ops, hpre_nc, hpost_nf, hsp_nf, hrep_nf, hken, hkz, hrver, hrtab⟩
        | _ => cases h

private theorem checkOpTabSplit_ok : checkOpTabSplitOf sparseEntrySrc.ops = true := by
  unfold sparseEntrySrc SP.region
  rw [sp_regionC_ops]
  kernel_decide

private theorem foldl_log_prefix : ∀ (os : List SOp) (es : ESt),
    ∃ ext, (os.foldl estep es).log = es.log ++ ext
  | [], _ => ⟨[], (List.append_nil _).symm⟩
  | o :: os, es => by
    have h1 := (estep_replay_one (es := es) (.inr trivial) 0#64 (.inl rfl) [] [] o (.inl rfl)).2.2.2.2.2
    obtain ⟨ext2, h2⟩ := foldl_log_prefix os (estep es o)
    exact ⟨_, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

private theorem foldl_vals_prefix : ∀ (os : List SOp) (es : ESt),
    ∃ ext, (os.foldl estep es).vals = es.vals ++ ext
  | [], _ => ⟨[], (List.append_nil _).symm⟩
  | o :: os, es => by
    obtain ⟨ext1, h1⟩ := estep_vals_prefix es o
    obtain ⟨ext2, h2⟩ := foldl_vals_prefix os (estep es o)
    exact ⟨ext1 ++ ext2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

private theorem evalSrc_cost_le {src : SemSrc} {a0 a1 fi : B64} {cs : List B64} {rs : List Reply}
    (hnf : src.ops.all isNoField = true)
    (hok : (evalSrc src a0 a1 fi cs rs).status = 0#64) :
    src.cost ≤ fi.toNat := by
  refine Classical.byContradiction fun hlt => ?_
  have hlt' : fi.toNat < src.cost := Nat.lt_of_not_le hlt
  have hst0 : (einit src a0 a1 fi cs rs).status ≠ 0#64 := by
    simp only [einit, hlt', ↓reduceIte]; decide
  have hstEnd : (evalSrc src a0 a1 fi cs rs).status ≠ 0#64 := by
    unfold evalSrc
    dsimp only
    rw [foldl_estepX_noField src.ops (einit src a0 a1 fi cs rs) [] hnf]
    exact foldl_estep_status_ne_zero src.ops (einit src a0 a1 fi cs rs) hst0
  exact hstEnd hok

private theorem evalSrc_calls_nonempty {s : SemSrc} {a0 a1 fi : B64} {rs : List Reply}
    (hncz : s.ops.all callsHaveCarry = true) (hnl : s.ops.all SemBookLookFree.sopNoLook = true)
    {c : SRec} (hc : c ∈ (evalSrc s a0 a1 fi [] rs).log.filterMap callRec) :
    c.carry.length ≠ 0 := by
  unfold evalSrc at hc; dsimp only at hc
  exact foldl_calls_nonempty s.ops (einit s a0 a1 fi [] rs, []) hncz hnl
    (fun _ h => nomatch h) c hc

private theorem estep_callRow0_opTab (e : ESt) (en z ver tab : Nat) (verVal tabVal fNext : B64)
    (rest : List Reply)
    (hst : e.status = 0#64) (hen : e.v en = 1#64) (hz : e.v z = 0#64)
    (hver : e.v ver = verVal) (htab : e.v tab = tabVal)
    (hrs : e.rs = [0#64, fNext, 0#64] :: rest) :
    estep e (.callRow0 en rOpTab z ver [tab]) =
      ⟨e.vals ++ [0#64], 0#64, fNext, rest,
        e.log ++ [(.call (BitVec.ofNat 64 rOpTab) 0#64 verVal e.fuel [tabVal], [0#64, fNext, 0#64])]⟩ := by
  simp [estep, callOp, ESt.runs, hst, hen, hz, hver, htab, ESt.ask, ESt.reply, hrs, ESt.push, ESt.pushAll]

/-- **Lifting `repeatedSparse` entry to `sparseCallBook` entry**: splicing in the synthetic
`rOpTab` derivation (256 fuel) produces an actual `BookSem SbpfSparse.sparseCallBook` derivation. -/
theorem repeatedEntry_to_sparseEntry {mem : Heap} {sponge : SpongeRel}
    {fi ret fo : B64} (hfi : fi.toNat + 256 < 2 ^ 31)
    (hver : (mem 0#64).2 = 0#64 ∨ (mem 0#64).2 = 3#64)
    (htab : ∀ j < 256, (mem ((mem 12#64).2 + BitVec.ofNat 64 j)).1 = BitVec.ofNat 64 (ctlOf (mem 0#64).2.toNat j))
    (hder : BookSem repeatedSparse mem sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, []⟩) :
    BookSem sparseCallBook mem sponge ⟨0#64, 23#64, 9#64, fi + 256#64, ret, fo, 0#64, []⟩ := by
  cases hder with
  | mk _ calls hrun hcalls =>
    obtain ⟨s, hs, hrid, hnc, rs, h1, h2, h3, h4, h5⟩ := hrun
    have hs0 : s = repeatedEntry sparseEntrySrc := by
      simp only [repeatedSparse, List.mem_cons] at hs
      rcases hs with heq | htl
      · exact heq
      · have hne := repeatedSparse_tail_ok s htl
        unfold oneRegionCheck at hne
        simp [hrid] at hne
    subst hs0
    obtain ⟨pre, en, z, ver, tab, post, hsp, hrep_ops, hpre_nc, hpost_nf, hsp_nf, hrep_nf, hken, hkz, hrver, hrtab⟩ :=
      checkOpTabSplitOf_spec sparseEntrySrc.ops checkOpTabSplit_ok
    have hrepEq : (repeatedEntry { regionId := 0, name := "", cost := 0, ops := sparseEntrySrc.ops, ret := 0, slotBase := 0, ncarry := 0 }).ops =
        (repeatedEntry sparseEntrySrc).ops := repeatedEntry_ops_of_src sparseEntrySrc
    rw [hrepEq] at hrep_ops hrep_nf
    have hcost_sp : sparseEntrySrc.cost = 3 := sparseEntrySrc_cost
    have hcost_r : (repeatedEntry sparseEntrySrc).cost = 3 := (repeatedEntry_cost _).trans sparseEntrySrc_cost
    have hret_r : (repeatedEntry sparseEntrySrc).ret = sparseEntrySrc.ret := repeatedEntry_ret sparseEntrySrc
    have hcost : 3 ≤ fi.toNat := hcost_r ▸ evalSrc_cost_le hrep_nf h3
    have hlt3_neg : ¬ fi.toNat < 3 := by omega
    have hlt256_neg : ¬ (fi + 256#64).toNat < 3 := by
      have : (fi + 256#64).toNat = fi.toNat + 256 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    have hcost256 : ¬ (fi + 256#64).toNat < sparseEntrySrc.cost := by rw [hcost_sp]; exact hlt256_neg
    have hcost_rep : ¬ fi.toNat < (repeatedEntry sparseEntrySrc).cost := by rw [hcost_r]; exact hlt3_neg
    let e0 : ESt := ⟨[23#64, 9#64], 0#64, fi - 3#64, rs, []⟩
    have he0_eq : einit (repeatedEntry sparseEntrySrc) 23#64 9#64 fi [] rs = e0 := by
      rw [einit_of_cost hcost_r]; simp only [hlt3_neg, ↓reduceIte, e0]
    let eMid := pre.foldl estep e0
    let eMid1 := estep eMid (.const 0#64)
    let eEnd := (post.map mapSuffixOp).foldl estep eMid1
    have heEnd : ((repeatedEntry sparseEntrySrc).ops.foldl estepX
        (einit (repeatedEntry sparseEntrySrc) 23#64 9#64 fi [] rs, [])).1 = eEnd := by
      rw [he0_eq, foldl_estepX_noField _ _ _ hrep_nf, hrep_ops, List.foldl_append, List.foldl_append]
      rfl
    have hstEnd : eEnd.status = 0#64 := by
      unfold evalSrc at h3; rw [heEnd] at h3; exact h3
    have hstMid : eMid.status = 0#64 :=
      Classical.byContradiction fun hne =>
        foldl_estep_status_ne_zero _ _ (estep_status_ne_zero hne) hstEnd
    have hlogRep : ∀ q ∈ eEnd.log, ReplyOk mem sponge q := by
      unfold evalSrc at h5; rw [heEnd] at h5; exact h5
    have hlogMid_sub : ∀ q ∈ eMid.log, q ∈ eEnd.log := by
      obtain ⟨ext, hext⟩ := foldl_log_prefix (post.map mapSuffixOp) eMid1
      intro q hq
      rw [hext]; exact List.mem_append_left _ hq
    have hrepMid : ∀ q ∈ eMid.log, ReplyOk mem sponge q := fun q hq => hlogRep q (hlogMid_sub q hq)
    have hpre_nf : pre.all isNoField = true := by
      rw [List.all_eq_true] at hpre_nc ⊢
      intro x hx; have := hpre_nc x hx; cases x <;> first | rfl | exact Bool.noConfusion this
    have htr0 : TrackInv mem ⟨2, [], []⟩ e0 := ⟨by simp [e0], by simp [alistGet], by simp [alistGet]⟩
    have htrMid : TrackInv mem (trackOps pre) eMid := trackOps_sound pre ⟨2, [], []⟩ e0 hpre_nf htr0 hstMid hrepMid
    have hven : eMid.v en = 1#64 := (htrMid.2.1 en 1#64 hken).2
    have hvz : eMid.v z = 0#64 := (htrMid.2.1 z 0#64 hkz).2
    have hvver : eMid.v ver = (mem 0#64).2 := (htrMid.2.2 ver 0#64 true hrver).2
    have hvtab : eMid.v tab = (mem 12#64).2 := (htrMid.2.2 tab 12#64 true hrtab).2
    have hlenMid1 : 2 ≤ eMid1.vals.length := by
      obtain ⟨ext, hext⟩ := foldl_vals_prefix pre e0
      change 2 ≤ (eMid.vals ++ [0#64]).length
      rw [show eMid.vals = [23#64, 9#64] ++ ext from hext]
      simp
    have hv0Mid1 : eMid1.v 0 = BitVec.ofNat 64 rOpen := by
      obtain ⟨ext, hext⟩ := foldl_vals_prefix pre e0
      change (eMid.vals ++ [0#64]).getD 0 0#64 = 23#64
      rw [show eMid.vals = [23#64, 9#64] ++ ext from hext]; rfl
    have hv1Mid1 : eMid1.v 1 = BitVec.ofNat 64 rDecode := by
      obtain ⟨ext, hext⟩ := foldl_vals_prefix pre e0
      change (eMid.vals ++ [0#64]).getD 1 0#64 = 9#64
      rw [show eMid.vals = [23#64, 9#64] ++ ext from hext]; rfl
    let logPre := eMid.log.drop e0.log.length
    let logPost := eEnd.log.drop eMid1.log.length
    let rs' : List Reply := logPre.map Prod.snd ++ [[0#64, eMid.fuel, 0#64]] ++ logPost.map Prod.snd
    have he0' : einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs' =
        ⟨e0.vals, e0.status, e0.fuel + 256#64,
          logPre.map Prod.snd ++ ([0#64, eMid.fuel, 0#64] :: logPost.map Prod.snd), []⟩ := by
      have hsub : (fi + 256#64) - 3#64 = (fi - 3#64) + 256#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [einit_of_cost hcost_sp]
      simp only [e0, hlt256_neg, ↓reduceIte, hsub, rs', List.append_assoc, List.cons_append, List.nil_append]
    have hpreR := foldl_replay_pre pre e0 256#64 [] ([0#64, eMid.fuel, 0#64] :: logPost.map Prod.snd) hpre_nc
    dsimp only at hpreR
    obtain ⟨pv, ps, pf, pr, pl, pg⟩ := hpreR
    have hpostR := foldl_replay_post post eMid1
      (logPre ++ [(.call (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 (eMid.fuel + 256#64) [(mem 12#64).2], [0#64, eMid.fuel, 0#64])])
      [] hlenMid1 hv0Mid1 hv1Mid1
    dsimp only at hpostR
    obtain ⟨qv, qs, qf, qr, ql, qg⟩ := hpostR
    have hMid' : pre.foldl estep (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs') =
        ⟨eMid.vals, eMid.status, eMid.fuel + 256#64,
          [0#64, eMid.fuel, 0#64] :: logPost.map Prod.snd, logPre⟩ := by
      rw [he0']
      exact est_ext pv ps pf pr (by simpa only [List.nil_append] using pl)
    have hMid1' : estep (pre.foldl estep (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs'))
        (.callRow0 en rOpTab z ver [tab]) =
        ⟨eMid1.vals, eMid1.status, eMid1.fuel,
          logPost.map Prod.snd ++ [],
          logPre ++ [(.call (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 (eMid.fuel + 256#64) [(mem 12#64).2], [0#64, eMid.fuel, 0#64])]⟩ := by
      rw [hMid', estep_callRow0_opTab
        ⟨eMid.vals, eMid.status, eMid.fuel + 256#64, [0#64, eMid.fuel, 0#64] :: logPost.map Prod.snd, logPre⟩
        en z ver tab (mem 0#64).2 (mem 12#64).2 eMid.fuel (logPost.map Prod.snd) hstMid hven hvz hvver hvtab rfl]
      simp [eMid1, estep, ESt.push, ESt.pushAll, hstMid]
    have hEnd' : (sparseEntrySrc.ops.foldl estepX (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs', [])).1 =
        post.foldl estep (estep (pre.foldl estep (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs'))
          (.callRow0 en rOpTab z ver [tab])) := by
      rw [foldl_estepX_noField _ _ _ hsp_nf, hsp, List.foldl_append, List.foldl_append]
      rfl
    have hEndVals : (sparseEntrySrc.ops.foldl estepX (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs', [])).1.vals = eEnd.vals := by
      rw [hEnd', hMid1']; exact qv
    have hEndStatus : (sparseEntrySrc.ops.foldl estepX (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs', [])).1.status = eEnd.status := by
      rw [hEnd', hMid1']; exact qs
    have hEndFuel : (sparseEntrySrc.ops.foldl estepX (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs', [])).1.fuel = eEnd.fuel := by
      rw [hEnd', hMid1']; exact qf
    have hEndLog : (sparseEntrySrc.ops.foldl estepX (einit sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs', [])).1.log =
        logPre ++ [(.call (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 (eMid.fuel + 256#64) [(mem 12#64).2], [0#64, eMid.fuel, 0#64])] ++ logPost := by
      rw [hEnd', hMid1', List.append_assoc]; simpa only [List.append_assoc] using ql
    have heEndLog : eEnd.log = logPre ++ logPost := by
      have h1' : eMid.log = logPre := rfl
      have h2' : eEnd.log = eMid1.log ++ logPost := qg
      rw [h2', show eMid1.log = eMid.log from rfl, h1']
    have hpre_noCall : logPre.filterMap callRec = [] := by
      have hnc_step : ∀ (l : List SOp) (e : ESt), l.all isNoCallNoField = true →
          e.log.filterMap callRec = [] → (l.foldl estep e).log.filterMap callRec = [] := by
        intro l; induction l with
        | nil => intro _ _ h; exact h
        | cons x xs ih =>
          intro e hall hl
          rw [List.all_cons, Bool.and_eq_true] at hall
          refine ih _ hall.2 ?_
          cases x <;> simp only [isNoCallNoField, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
            lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask] at hall ⊢
          all_goals first
            | exact hl
            | exact Bool.noConfusion hall.1
            | (split <;> simp [List.filterMap_append, callRec, hl])
            | simp [List.filterMap_append, callRec, hl]
      exact hnc_step pre e0 hpre_nc rfl
    let opTabRec : SRec := ⟨BitVec.ofNat 64 rOpTab, 0#64, (mem 0#64).2, eMid.fuel + 256#64, 0#64, eMid.fuel, 0#64, [(mem 12#64).2]⟩
    have hcalls' : (evalSrc sparseEntrySrc 23#64 9#64 (fi + 256#64) [] rs').log.filterMap callRec = opTabRec :: calls := by
      unfold evalSrc; dsimp only
      rw [hEndLog, List.filterMap_append, List.filterMap_append, hpre_noCall, List.nil_append]
      have hcPost : logPost.filterMap callRec = calls := by
        have h4' : eEnd.log.filterMap callRec = calls := by
          unfold evalSrc at h4; dsimp only at h4; rw [heEnd] at h4; exact h4
        rw [heEndLog, List.filterMap_append, hpre_noCall, List.nil_append] at h4'
        exact h4'
      rw [hcPost]; rfl
    have hmidFuel : eMid.fuel.toNat + 256 < 2 ^ 64 := by
      have hfuel_const : ∀ (l : List SOp) (e : ESt), l.all isNoCallNoField = true → (l.foldl estep e).fuel = e.fuel := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro e hall
          rw [List.all_cons, Bool.and_eq_true] at hall
          refine (ih _ hall.2).trans ?_
          cases x <;> simp only [isNoCallNoField, estep, trapOp, readOp, hashReadOp, allocOp, hashOp, hashAlOp,
            lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask] at hall ⊢
          all_goals first | rfl | exact Bool.noConfusion hall.1 | (split <;> rfl)
      rw [hfuel_const pre e0 hpre_nc]
      have : e0.fuel.toNat = fi.toNat - 3 := by
        simp only [e0, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      omega
    refine .mk _ (opTabRec :: calls) ⟨sparseEntrySrc,
        by show sparseEntrySrc ∈ sparseCallBook.srcs; simp only [sparseCallBook, List.cons_append]; exact List.mem_cons_self,
        by rw [sparseEntrySrc_regionId], by rw [sparseEntrySrc_ncarry]; rfl, rs', ?_, ?_, ?_, hcalls', ?_⟩ ?_
    · unfold evalSrc; dsimp only [ESt.v]
      rw [hEndStatus, hEndVals]
      unfold evalSrc at h1; dsimp only [ESt.v] at h1
      rw [heEnd, hret_r] at h1
      exact h1
    · unfold evalSrc; dsimp only
      rw [ite_eq_right hcost256, hEndFuel]
      unfold evalSrc at h2; dsimp only at h2
      rw [ite_eq_right hcost_rep, heEnd] at h2
      exact h2
    · unfold evalSrc; dsimp only; rw [hEndStatus]; exact hstEnd
    · unfold evalSrc; dsimp only
      rw [hEndLog]
      intro q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (hq | rfl) | hq
      · exact hlogRep q (by rw [heEndLog]; exact List.mem_append_left _ hq)
      · trivial
      · exact hlogRep q (by rw [heEndLog]; exact List.mem_append_right _ hq)
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact opTab_bookSem_of_mem hver htab hmidFuel
      · refine repeatedSparse_sub_to_sparse (hcalls c hc) ?_
        have hne0 : c.carry.length ≠ 0 :=
          evalSrc_calls_nonempty (List.all_eq_true.1 repeatedSparse_noCallZero _ hs)
            (repeatedSparse_noLook _ hs) (h4.symm ▸ hc)
        intro h0
        cases hcalls c hc with
        | mk _ _ hrc _ =>
          obtain ⟨u, hu, huid, hunc, _⟩ := hrc
          exact hne0 (hunc.trans (repeatedSparse_zero_ncarry u hu (huid.trans h0)))

/-- **End-to-end lifting from `sbpfEvidenceBook` to `SbpfSparse.sparseCallBook`**:
any relocated call to region `0` inside `sbpfEvidenceBook` with an even base, `< 2^31 - 256` fuel,
and verified shared opcode table (`opTabBoth_sound`) lifts to an actual `BookSem SbpfSparse.sparseCallBook`
over `shifted mem base`. -/
theorem repeatedSparse_to_sparseCallBook {mem : Heap} {sponge : SpongeRel}
    {base fi ret fo : B64} (heven : base.getLsbD 0 = false)
    (hfi : fi.toNat + 256 < 2 ^ 31)
    (hver : (shifted mem base 0#64).2 = 0#64 ∨ (shifted mem base 0#64).2 = 3#64)
    (htab : ∀ j < 256, (shifted mem base ((shifted mem base 12#64).2 + BitVec.ofNat 64 j)).1 =
      BitVec.ofNat 64 (ctlOf (shifted mem base 0#64).2.toNat j))
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, [base]⟩) :
    BookSem sparseCallBook (shifted mem base) sponge ⟨0#64, 23#64, 9#64, fi + 256#64, ret, fo, 0#64, []⟩ :=
  repeatedEntry_to_sparseEntry hfi hver htab <|
    FpPcsLink.relocate_zero_entry [4, 8, 10, 16] repeatedSparse sbpfEvidenceBook
      repeatedSparse_relocatableZero sbpfEvidenceBook_honly sbpfEvidenceBook_hdyn
      repeatedSparse_len_lt repeatedSparse_ne_nil mem sponge 23#64 9#64 fi ret fo 0#64 base hder heven

#assert_std_axioms
  sbpfEvidenceBook_costs repeatedSparse_relocatableZero sbpfEvidenceBook_honly sbpfEvidenceBook_hdyn
  outer_unique opTabBoth_sound opTab_bookSem_of_mem repeatedSparse_sub_to_sparse
  repeatedEntry_to_sparseEntry repeatedSparse_to_sparseCallBook

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
