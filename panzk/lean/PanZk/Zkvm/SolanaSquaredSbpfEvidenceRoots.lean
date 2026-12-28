-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.FpPcsLinkSound

/-! The image and the hash inputs checked by the general evidence book.
The call tape digest is an argument, including for a run that asked for rent. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfWordSem (Dig)
open PanZk.Zkvm.SbpfChipletSound (Touched)
open PanZk.Zkvm.SbpfSparseSound (rowChain)

set_option autoImplicit false


open PanZk.Zkvm.SbpfSparse (sparseCallBook)
open PanZk.Zkvm.FpPcsLink (shifted even_xor)

/-- Relocated sparse execution inside `sbpfEvidenceBook`, carrying the `< 2 ^ 31 - 256` fuel bound. -/
def SparseRan (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat + 256 < 2 ^ 31 ∧
    BookSem sbpfEvidenceBook mem sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, [base]⟩

/-- Lifted execution of `SbpfSparse.sparseCallBook` over `shifted mem base` with `< 2 ^ 31` fuel. -/
def SparseLifted (mem : Heap) (sponge : SpongeRel) (base ret : Word) : Prop :=
  ∃ fi fo : Word, fi.toNat < 2 ^ 31 ∧
    BookSem sparseCallBook (shifted mem base) sponge ⟨0#64, 23#64, 9#64, fi, ret, fo, 0#64, []⟩

theorem even_of_and1 {x : Word} (h : x &&& 1#64 = 0#64) : x.getLsbD 0 = false := by
  have hb := congrArg (fun v : Word => v.getLsbD 0) h
  simpa using hb

/-- `rec4` on the shifted heap equals `dgToDig (recAt mem (base + p))` for any even `base`. -/
theorem rec4_shifted_eq {mem : Heap} {base p : Word} (heven : base.getLsbD 0 = false) :
    SbpfChipletSound.rec4 (shifted mem base) p = dgToDig (recAt mem (base + p)) := by
  unfold SbpfChipletSound.rec4 shifted recAt dgToDig
  rw [even_xor base p heven]

/-- What region 29 (`opTabBoth`) establishes for both v0 and v3 opcode tables. -/
def OpTabBothOk (mem : Heap) (tabV0 tabV3 : Word) : Prop :=
  ∀ j < 256,
    (mem (tabV0 + BitVec.ofNat 64 j)).1 = (SbpfChiplets.opTable.getD j []).getD 0 0#64 ∧
    (mem (tabV3 + BitVec.ofNat 64 j)).1 = (SbpfChiplets.opTable.getD j []).getD 3 0#64

/-- Pure spec for `programRoot` given header words and roots. -/
def programRootSpec (H : Comp) (codeTag ver slots entryPc roLen textVaddr roVaddr roTag gaps : Word)
    (codeRoot roRoot : Dg) : Dg :=
  let top := H codeRoot roRoot
  let seed := H ⟨codeTag, ver, slots, entryPc⟩ ⟨roLen, textVaddr, roVaddr, (roTag <<< 1) + gaps⟩
  H seed top


def executionRootWithExitSpec (H : Comp) (program words calls : Dg) (stk len cu n exit : Word) : Dg :=
  let h0 := H ⟨SbpfZkExec.domSbpfRegs, 0x400000000#64, 0#64, 0#64⟩ Dg.zero
  let h1 := H h0 ⟨0#64, 0#64, 0x200001000#64, 0#64⟩
  let regs := H h1 ⟨stk, 32768#64, len, 1#64⟩
  let both := H (H program regs) (H words calls)
  H (H both ⟨SbpfSparse.domSparse, exit, cu, n⟩) Dg.zero

def executionRootSpec (H : Comp) (program words calls : Dg) (stk len cu n : Word) : Dg :=
  executionRootWithExitSpec H program words calls stk len cu n 0#64

section Helpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

set_option maxHeartbeats 800000 in
theorem bwp_programRoot (hs : IsComp H Q sponge) (gT : gVal = true)
    {base : Wire} {hdr image : Words} {roBase gaps : Wire}
    (hbase : base.id < n) (hhdr : Below hdr n) (bimg : Below image n)
    (hroBase : roBase.id < n) (hgaps : gaps.id < n) (hlen : 54 ≤ hdr.length) (limg : 18 ≤ image.length) :
    SemBWP mem sponge CallOk V g gVal n es (programRoot base hdr image roBase gaps)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        let ver := (vs V hdr).getD 1 0#64
        let entryPc := (vs V hdr).getD 2 0#64
        let slots := (vs V hdr).getD 3 0#64
        let roLen := (vs V hdr).getD 6 0#64
        let roots := heapWords mem (V base.id + (vs V hdr).getD 4 0#64) 4
        let codeTag := leavesSpec slots 3 <<< 1
        let roTag := leavesSpec roLen 6 + (leavesSpec roLen 6 <<< 1)
        ((vs V image).drop 4).take 4 = [ver, slots, entryPc, roLen] ∧
        ((vs V image).drop 8).take 8 = roots ∧
        (vs V image).getD 16 0#64 = (vs V hdr).getD 39 0#64 ∧
        (vs V image).getD 17 0#64 = (vs V hdr).getD 36 0#64 ∧
        ((vs V hdr).drop 52).take 2 = [codeTag, roTag] ∧
        o.v V = programRootSpec H codeTag ver slots entryPc roLen
          ((vs V hdr).getD 36 0#64) (V roBase.id) roTag (V gaps.id) (headDgOf roots) (headDgOf (roots.drop 4))) := by
  unfold programRoot programRootSpec
  have h0 : 0 < n := by omega
  refine (bwp_sameL_eq gT (take_lt (drop_lt bimg 4) 4) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (idx_lt hhdr h0 _) (by omega))
    (by simp; omega)).step
    fun _ n5 _ _ ⟨_, hsame1⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) (Nat.lt_of_lt_of_le (idx_lt hhdr h0 4) (by omega)))).step
    fun rptr n6 _ _ ⟨_, hrptr, _, vrptr⟩ => ?_
  refine (bwp_cellsM_val gT 4 hrptr).step fun roots n7 _ _ ⟨_, broots, lroots, vroots⟩ => ?_
  refine (bwp_sameL_eq gT (take_lt (drop_lt (below_mono bimg (by omega)) 8) 8) broots (by simp [lroots]; omega)).step
    fun _ n8 _ _ ⟨_, hsame2⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bimg (by omega) 16) (by omega)) (Nat.lt_of_lt_of_le (idx_lt hhdr h0 39) (by omega)))).step
    fun _ n8b _ _ ⟨_, _, hreqStk⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bimg (by omega) 17) (by omega)) (Nat.lt_of_lt_of_le (idx_lt hhdr h0 36) (by omega)))).step
    fun _ n8c _ _ ⟨_, _, hreqText⟩ => ?_
  refine (bwp_leaves (Nat.lt_of_lt_of_le (idx_lt hhdr h0 3) (by omega)) 3).step fun lc n9 _ _ ⟨_, hlc, vlc⟩ => ?_
  refine (SemBWP.of_semWP (wp_shlW hlc)).step fun ctag n10 _ _ ⟨_, hctag, _, vctag⟩ => ?_
  refine (bwp_leaves (Nat.lt_of_lt_of_le (idx_lt hhdr h0 6) (by omega)) 6).step fun ro n11 _ _ ⟨_, hro, vro⟩ => ?_
  refine (SemBWP.of_semWP (wp_shlW hro)).step fun ro2 n12 _ _ ⟨_, hro2, _, vro2⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) hro2)).step fun rtag n13 _ _ ⟨_, hrtag, _, vrtag⟩ => ?_
  refine (bwp_sameL_eq gT (take_lt (drop_lt (below_mono hhdr (by omega)) 52) 2) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega) (by simp; omega)).step fun _ n14 _ _ ⟨_, hsame3⟩ => ?_
  refine (hashD_bwp hs (headD_lt' (below_mono broots (by omega)) (by omega))
    (headD_lt' (drop_lt (below_mono broots (by omega)) 4) (by simp [lroots]))).step fun top n15 _ _ ⟨_, htop, vtop⟩ => ?_
  obtain ⟨vtop, _⟩ := vtop gT
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step fun rtagSh n16 _ _ ⟨_, hrtagSh, _, vrtagSh⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW hrtagSh (by omega))).step fun rtag2 n16b _ _ ⟨_, hrtag2, _, vrtag2⟩ => ?_
  refine (hashD_bwp hs
    ⟨by dsimp only; omega, Nat.lt_of_lt_of_le (idx_lt hhdr h0 1) (by omega),
     Nat.lt_of_lt_of_le (idx_lt hhdr h0 3) (by omega), Nat.lt_of_lt_of_le (idx_lt hhdr h0 2) (by omega)⟩
    ⟨Nat.lt_of_lt_of_le (idx_lt hhdr h0 6) (by omega), Nat.lt_of_lt_of_le (idx_lt hhdr h0 36) (by omega),
     by dsimp only; omega, hrtag2⟩).step fun seed n17 _ _ ⟨_, hseed, vseed⟩ => ?_
  obtain ⟨vseed, _⟩ := vseed gT
  refine (hashD_bwp hs hseed (htop.mono (by omega))).weaken fun o n18 _ _ ⟨_, ho, vo⟩ => ?_
  obtain ⟨vo, _⟩ := vo gT
  rw [vrptr, idx_v (V := V) hdr (i := 4) (by omega)] at vroots
  have h1 := hsame1
  simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil] at h1
  rw [idx_v (V := V) hdr (i := 1) (by omega), idx_v (V := V) hdr (i := 3) (by omega),
      idx_v (V := V) hdr (i := 2) (by omega), idx_v (V := V) hdr (i := 6) (by omega)] at h1
  have h2 := hsame2.trans vroots
  simp only [vs, List.map_take, List.map_drop] at h2
  have hstkEq := hreqStk gT
  have htextEq := hreqText gT
  rw [idx_v (V := V) image (i := 16) (by omega), idx_v (V := V) hdr (i := 39) (by omega)] at hstkEq
  rw [idx_v (V := V) image (i := 17) (by omega), idx_v (V := V) hdr (i := 36) (by omega)] at htextEq
  have hct : V ctag.id = leavesSpec ((vs V hdr).getD 3 0#64) 3 <<< 1 := by
    rw [vctag, vlc, idx_v (V := V) hdr (i := 3) (by omega)]; rfl
  have hrt : V rtag.id = leavesSpec ((vs V hdr).getD 6 0#64) 6 + (leavesSpec ((vs V hdr).getD 6 0#64) 6 <<< 1) := by
    rw [vrtag, vro2, vro, idx_v (V := V) hdr (i := 6) (by omega)]; rfl
  have h3 : ((vs V hdr).drop 52).take 2 = [V ctag.id, V rtag.id] := by
    have := hsame3
    simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil] at this
    exact this
  refine ⟨by omega, ho, h1, h2, hstkEq, htextEq, by rwa [hct, hrt] at h3, ?_⟩
  have hdrop : vs V (roots.drop 4) = (vs V roots).drop 4 := by simp [vs, List.map_drop]
  rw [vo, vseed, vtop, headD_v' (by omega), headD_v' (by simp [lroots]), hdrop, vroots]
  simp only [DW.v, hct, hrt, vrtag2, vrtagSh, idx_v (V := V) hdr (i := 1) (by omega), idx_v (V := V) hdr (i := 2) (by omega),
    idx_v (V := V) hdr (i := 3) (by omega), idx_v (V := V) hdr (i := 6) (by omega),
    idx_v (V := V) hdr (i := 36) (by omega)]
  rfl

theorem bwp_executionRootWithExit (hs : IsComp H Q sponge) (gT : gVal = true)
    {program words calls : DW} {stk len cu nW exit z : Wire}
    (hpr : program.Lt n) (hw : words.Lt n) (hcalls : calls.Lt n) (hstk : stk.id < n) (hlen : len.id < n) (hcu : cu.id < n)
    (hnW : nW.id < n) (he : exit.id < n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (executionRootWithExit program words calls stk len cu nW exit z)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        o.v V = executionRootWithExitSpec H (program.v V) (words.v V) (calls.v V) (V stk.id) (V len.id) (V cu.id) (V nW.id) (V exit.id)) := by
  unfold executionRootWithExit executionRootWithExitSpec k
  have hzD : (zeroD z).Lt n := ⟨hz, hz, hz, hz⟩
  have vzD : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  refine (SemBWP.of_semWP (wp_constW 1#64)).step fun one _ _ _ ⟨_, hone, _, vone⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW SbpfZkExec.domSbpfRegs)).step fun dRegs _ _ _ ⟨_, hdRegs, _, vdRegs⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x400000000#64)).step fun r1 _ _ _ ⟨_, hr1, _, vr1⟩ => ?_
  refine (hashD_bwp hs (dwLt (by omega) hr1 (by omega) (by omega)) (hzD.mono (by omega))).step fun h0 _ _ _ ⟨_, hh0, vh0⟩ => ?_
  obtain ⟨vh0, _⟩ := vh0 gT
  refine (SemBWP.of_semWP (wp_constW 0x200001000#64)).step fun r10 _ _ _ ⟨_, hr10, _, vr10⟩ => ?_
  refine (hashD_bwp hs (hh0.mono (by omega)) (dwLt (by omega) (by omega) hr10 (by omega))).step fun h1 _ _ _ ⟨_, hh1, vh1⟩ => ?_
  obtain ⟨vh1, _⟩ := vh1 gT
  refine (SemBWP.of_semWP (wp_constW 32768#64)).step fun cHp _ _ _ ⟨_, hcHp, _, vcHp⟩ => ?_
  refine (hashD_bwp hs (hh1.mono (by omega)) (dwLt (by omega) hcHp (by omega) (by omega))).step fun regs _ _ _ ⟨_, hregs, vregs⟩ => ?_
  obtain ⟨vregs, _⟩ := vregs gT
  refine (hashD_bwp hs (hpr.mono (by omega)) (hregs.mono (by omega))).step fun pr _ _ _ ⟨_, hprR, vprR⟩ => ?_
  obtain ⟨vprR, _⟩ := vprR gT
  refine (hashD_bwp hs (hw.mono (by omega)) (hcalls.mono (by omega))).step fun wt _ _ _ ⟨_, hwt, vwt⟩ => ?_
  obtain ⟨vwt, _⟩ := vwt gT
  refine (hashD_bwp hs (hprR.mono (by omega)) hwt).step fun both _ _ _ ⟨_, hboth, vboth⟩ => ?_
  obtain ⟨vboth, _⟩ := vboth gT
  refine (SemBWP.of_semWP (wp_constW SbpfSparse.domSparse)).step fun dSp _ _ _ ⟨_, hdSp, _, vdSp⟩ => ?_
  refine (hashD_bwp hs (hboth.mono (by omega)) (dwLt hdSp (by omega) (by omega) (by omega))).step fun op _ _ _ ⟨_, hop, vop⟩ => ?_
  obtain ⟨vop, _⟩ := vop gT
  refine (hashD_bwp hs hop (hzD.mono (by omega))).weaken fun o _ _ _ ⟨_, ho, vo⟩ => ?_
  obtain ⟨vo, _⟩ := vo gT
  refine ⟨by omega, ho, ?_⟩
  rw [vo, vop, vboth, vprR, vwt, vregs, vh1, vh0, vzD]
  simp only [DW.v, vdRegs, vr1, vr10, vcHp, vone, vdSp, vz]

theorem bwp_executionRoot (hs : IsComp H Q sponge) (gT : gVal = true)
    {program words calls : DW} {stk len cu nW z : Wire}
    (hpr : program.Lt n) (hw : words.Lt n) (hcalls : calls.Lt n) (hstk : stk.id < n) (hlen : len.id < n) (hcu : cu.id < n)
    (hnW : nW.id < n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (executionRoot program words calls stk len cu nW z)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        o.v V = executionRootSpec H (program.v V) (words.v V) (calls.v V) (V stk.id) (V len.id) (V cu.id) (V nW.id)) := by
  refine (bwp_executionRootWithExit (exit := z) hs gT hpr hw hcalls hstk hlen hcu hnW hz hz vz).weaken ?_
  intro o _ _ _ ⟨le, lt, eq⟩
  rw [vz] at eq
  exact ⟨le, lt, eq⟩

end Helpers

#assert_std_axioms SparseRan SparseLifted rec4_shifted_eq bwp_programRoot bwp_executionRootWithExit bwp_executionRoot

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
