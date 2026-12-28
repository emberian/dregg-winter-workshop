-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRoots
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls

/-! The sparse machine in region 25. Retain proofs of the concrete calls
at the same heap. In particular an empty dictionary has no touches call,
and a nonempty one has a digest and a count from the very same reply. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (opTable_row)
open PanZk.Zkvm.SbpfChiplets (ctlOf)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- The root fields taken from the selected program's image. -/
def headerProgram (H : Comp) (hdr roots : List Word) (ro gaps : Word) : Dg :=
  let slots := hdr.getD 3 0#64
  let len := hdr.getD 6 0#64
  programRootSpec H (leavesSpec slots 3 <<< 1) (hdr.getD 1 0#64) slots
    (hdr.getD 2 0#64) len (hdr.getD 36 0#64) ro
    (leavesSpec len 6 + (leavesSpec len 6 <<< 1)) gaps (headDgOf roots) (headDgOf (roots.drop 4))

structure HeaderOk (H : Comp) (mem : Heap) (base len : Word) (image hdr : List Word)
    (dict : Word) (program : Dg) : Prop where
  even : base &&& 1#64 = 0#64
  small : base.toNat < 2^31
  header : hdr = heapWords mem base 31
  ver : hdr.getD 1 0#64 = 0#64 ∨ hdr.getD 1 0#64 = 3#64
  tab : base + hdr.getD 25 0#64 =
    if hdr.getD 1 0#64 = 0#64 then (mem 14#64).1 else (mem 14#64).2
  dictAt : dict = base + hdr.getD 19 0#64
  stack : 0 < (hdr.getD 39 0#64).toNat ∧ (hdr.getD 39 0#64).toNat < 262145 ∧
    hdr.getD 39 0#64 &&& 4095#64 = 0#64
  config : (hdr.drop 37).take 6 =
    [if hdr.getD 1 0#64 = 0#64 then 0x100000000#64 else 0#64,
     if hdr.getD 1 0#64 = 0#64 then 1#64 else 0#64,
     hdr.getD 39 0#64, 32768#64, len, 1#64]
  budget : hdr.getD 24 0#64 = 200000#64
  salt : hdr.drop 58 = Dg.zero.words
  regs : (hdr.drop 8).take 10 = [0x400000000#64] ++ List.replicate 8 0#64 ++ [0x200001000#64]
  shape : (image.drop 4).take 4 = [hdr.getD 1 0#64, hdr.getD 3 0#64, hdr.getD 2 0#64, hdr.getD 6 0#64]
  roots : (image.drop 8).take 8 = heapWords mem (base + hdr.getD 4 0#64) 4
  imageStk : image.getD 16 0#64 = hdr.getD 39 0#64
  text : image.getD 17 0#64 = hdr.getD 36 0#64
  tags : (hdr.drop 52).take 2 = [leavesSpec (hdr.getD 3 0#64) 3 <<< 1,
    leavesSpec (hdr.getD 6 0#64) 6 + (leavesSpec (hdr.getD 6 0#64) 6 <<< 1)]
  digest : program = headerProgram H hdr (heapWords mem (base + hdr.getD 4 0#64) 4)
    (if hdr.getD 1 0#64 = 0#64 then 0x100000000#64 else 0#64)
    (if hdr.getD 1 0#64 = 0#64 then 1#64 else 0#64)

/-- Restore the shared opcode pass and shift the run to its local heap. -/
theorem HeaderOk.lift {base len dict ret : Word} {image hdr : List Word} {prog : Dg}
    (h : HeaderOk H mem base len image hdr dict prog)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2)
    (run : SparseRan mem sponge base ret) : SparseLifted mem sponge base ret := by
  obtain ⟨fi, fo, bound, der⟩ := run
  have v : (shifted mem base 0#64).2 = hdr.getD 1 0#64 := by
    rw [h.header]
    simpa [shifted] using (heapWords_getD mem base 31 0 (by decide)).2.symm
  have t : (shifted mem base 12#64).2 = hdr.getD 25 0#64 := by
    rw [h.header]
    exact (heapWords_getD mem base 31 12 (by decide)).2.symm
  refine ⟨fi + 256#64, fo, ?_, repeatedSparse_to_sparseCallBook (even_of_and1 h.even)
    bound (by rw [v]; exact h.ver) ?_ der⟩
  · rw [BitVec.toNat_add, show (256#64 : Word).toNat = 256 by decide]
    omega
  intro j hj
  rw [t, v]
  unfold shifted
  rw [← BitVec.add_assoc, h.tab]
  obtain ⟨left, right⟩ := tabs j hj
  rcases h.ver with a | a
  · rw [a, if_pos rfl, left, opTable_row j hj 0 (by decide)]
    try rfl
  · rw [a, if_neg (by decide), right, opTable_row j hj 3 (by decide)]
    try rfl

namespace Run

/-- Factor the header checks at the program root. Reassembled by definitional
equality with the source of region 25. -/
def headerM (base one z inputLen : Wire) (image : Words) : SemM (Words × Wire × DW) := do
  let zero := zeroD z
  requireEqW (← andW base one) z
  requireLtW base (← k (2^31))
  let hdr ← cellsM base 31
  let ver := idx hdr 1
  -- Versions 1 and 2 begin with another frame pointer, of which nothing here is proved.
  let v0 ← isZeroW ver
  requireEqW ver (← muxW v0 z (← k 3))
  let tabs ← cellsM (← k 14) 1
  requireEqW (← base +w (idx hdr 25)) (← muxW v0 (idx tabs 0) (idx tabs 1))
  let words := idx hdr 18
  let dict ← base +w (idx hdr 19)
  let roBase ← muxW v0 (← k 0x100000000) z
  let gaps ← muxW v0 one z
  let stk := idx hdr 39
  requireLtW z stk
  requireLtW stk (← k 262145)
  requireEqW (← andW stk (← k 4095)) z
  sameL ((hdr.drop 37).take 6) [roBase,gaps,stk,← k 32768,inputLen,one]
  requireEqW (idx hdr 24) (← k 200000)
  sameL (hdr.drop 58) zero.wires
  sameL ((hdr.drop 8).take 10) ([← k 0x400000000] ++ List.replicate 8 z ++ [← k 0x200001000])
  let ran ← programRoot base hdr image roBase gaps
  return (hdr, dict, ran)

set_option maxHeartbeats 1200000 in
theorem header_bwp (hs : IsComp H Q sponge) {base one z inputLen : Wire} {image : Words}
    (hb : base.id < n) (ho : one.id < n) (hz : z.id < n) (hl : inputLen.id < n)
    (bi : Below image n) (li : image.length = 18) (vo : V one.id = 1#64) (vz : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (headerM base one z inputLen image)
      (fun out n' _ => n ≤ n' ∧ Below out.1 n' ∧ out.1.length = 62 ∧ out.2.1.id < n' ∧
        out.2.2.Lt n' ∧ HeaderOk H mem (V base.id) (V inputLen.id) (vs V image)
          (vs V out.1) (V out.2.1.id) (out.2.2.v V)) := by
  unfold headerM k
  dsimp only
  bstep low vl
  bstep evenTest even
  bstep limit vlimit
  bstep sizeTest small
  rw [vl, vo, vz] at even
  rw [vlimit] at small
  refine (bwp_cellsM_val rfl 31 (by wlt)).step ?_
  intro hdr n1 _ _ ⟨_, bh, lh, vh⟩
  have h := idx_lt bh (by omega)
  have i1 := h 1
  have i19 := h 19
  have i24 := h 24
  have i25 := h 25
  have i39 := h 39
  have hv (i : Nat) (hi : i < 62) : V (idx hdr i).id = (vs V hdr).getD i 0#64 :=
    idx_v hdr (by omega)
  refine (SemBWP.of_semWP (wp_isZeroW i1)).step ?_
  intro v0 _ _ _ ⟨_, hv0, _, vv0⟩
  have is0 : (V v0.id).getLsbD 0 = decide ((vs V hdr).getD 1 0#64 = 0#64) := by
    rw [vv0, maskOf_getLsbD_zero, hv 1 (by decide)]
  bstep three v3
  bstep version vver
  bstep verTest ver
  simp only [vver, is0, v3, vz, hv 1 (by decide), decide_eq_true_eq] at ver
  have ver' : (vs V hdr).getD 1 0#64 = 0#64 ∨ (vs V hdr).getD 1 0#64 = 3#64 := by
    split at ver
    · exact .inl ver
    · exact .inr ver
  bstep ptr vptr
  refine (bwp_cellsM_val rfl 1 (by wlt)).step ?_
  intro tabs _ _ _ ⟨_, bt, lt, vt⟩
  have t0 := idx_lt bt (by omega) 0
  have t1 := idx_lt bt (by omega) 1
  rw [vptr] at vt
  bstep localTab vlocal
  bstep tab vtab
  bstep tabTest table
  simp only [vlocal, vtab, is0, hv 25 (by decide), idx_v (V := V) (i := 0) tabs (by omega),
    idx_v (V := V) (i := 1) tabs (by omega), vt, decide_eq_true_eq] at table
  bstep dict vdict
  rw [hv 19 (by decide)] at vdict
  bstep addr va
  bstep ro vro
  bstep gaps vg
  simp only [is0, va, vz, decide_eq_true_eq] at vro
  simp only [is0, vo, vz, decide_eq_true_eq] at vg
  bstep stackTest stack
  bstep maxStk vm
  bstep upperTest upper
  bstep mask vmask
  bstep bits vbits
  bstep alignTest align
  rw [vz, hv 39 (by decide)] at stack
  rw [vm, hv 39 (by decide)] at upper
  rw [vbits, vmask, vz, hv 39 (by decide)] at align
  bstep heap vheap
  refine (bwp_sameL_eq rfl (take_lt (drop_lt (below_mono bh (by omega)) 37) 6) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega) (by simp [lh])).step ?_
  intro _ _ _ _ ⟨_, cfg⟩
  simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil, vro, vg,
    vheap, vo, hv 39 (by decide)] at cfg
  bstep units vunits
  bstep cuTest budget
  rw [hv 24 (by decide), vunits] at budget
  refine (bwp_sameL_eq rfl (drop_lt (below_mono bh (by omega)) 58)
    (wires_lt (dwLt (by omega) (by omega) (by omega) (by omega))) (by simp [lh, DW.wires])).step ?_
  intro _ _ _ _ ⟨_, salt⟩
  simp only [vs, List.map_drop, zeroD, DW.wires, List.map_cons, List.map_nil, vz] at salt
  bstep input vin
  bstep fp vfp
  refine (bwp_sameL_eq rfl (take_lt (drop_lt (below_mono bh (by omega)) 8) 10) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | hw) | rfl
    · omega
    · rw [(List.mem_replicate.mp hw).2]; omega
    · omega) (by simp [lh])).step ?_
  intro _ _ _ _ ⟨_, regs⟩
  simp only [vs, List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil,
    List.map_replicate, vin, vfp, vz] at regs
  refine (bwp_programRoot hs rfl (by wlt) (below_mono bh (by omega))
    (below_mono bi (by omega)) (by wlt) (by wlt) (by omega) (by omega)).step ?_
  intro ran _ _ _ ⟨_, hr, shape, roots, stk, text, tags, prog⟩
  rw [vro, vg] at prog
  refine .pure fun _ _ _ => ⟨by omega, below_mono bh (by omega), lh, by dsimp only; omega,
    hr, even, small, vh, ver', table, vdict, ⟨stack, upper, align⟩, cfg, budget, salt, regs,
    shape, roots, stk, text, tags, prog⟩

end Run

#assert_std_axioms HeaderOk.lift Run.header_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
