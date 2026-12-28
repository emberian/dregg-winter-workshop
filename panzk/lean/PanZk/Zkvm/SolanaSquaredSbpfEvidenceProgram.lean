-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDirectory
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord

/-! Region 34 checks the chosen row and its immediate successor. A miss
has to lie strictly in the gap, so it cannot hide an address in the table. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}

theorem entryAtSpec_succ (mem : Heap) (r : Word) :
    entryAtSpec mem (r + 1#64) = entryAtSpec mem r + 1#64 + 1#64 + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [entryAtSpec, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

def InGap (mem : Heap) (r : Word) (key : Dg) : Prop :=
  KeyLt (dirKey mem r) key ∧ KeyLt key (dirKey mem (r + 1#64))

/-- The deployed index is one-based. A deployment is used only in a
strict directory gap, with the exact key of the selected image. -/
def ProgramOk (mem : Heap) : RegionPost := fun r d cs ret =>
  r.toNat ≤ (mem 12#64).1.toNat ∧
  if d = 0#64 then
    ((dirKey mem r = dgAt cs 0 ∧ ret = dirPtr mem r) ∨
     (InGap mem r (dgAt cs 0) ∧ ret = 0#64))
  else
    InGap mem r (dgAt cs 0) ∧ (d - 1#64).toNat < (mem 15#64).1.toNat ∧
      ret = laterImage mem (d - 1#64) ∧ laterKey mem ret = dgAt cs 0

theorem ProgramOk.deployed {r d : Word} {cs : List Word} {ret : Word}
    (ok : ProgramOk mem r d cs ret) : Asked34 mem r d cs ret := by
  intro hd
  have h := ok.2
  rw [if_neg hd] at h
  obtain ⟨_, small, retEq, key⟩ := h
  exact ⟨_, small, retEq, key⟩

set_option maxHeartbeats 750000 in
theorem program_lookup_bwp :
    RegionBWP mem sponge C 4 program (ProgramOk mem) := by
  intro V es a0 a1 cs _ h0 h1 hv
  have key : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold program k arg0W arg1W
  simp only [sem_pure_bind]
  bstep c12 hc12
  refine (bwp_consReadW (p := c12.toConsPtr) (by wlt)).step ?_
  intro ⟨count, _⟩ _ _ _ ⟨_, hn, _, read, _⟩
  obtain ⟨vn, _⟩ := read rfl
  dsimp only [W.toConsPtr] at hn vn ⊢
  rw [hc12] at vn
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) hn)).step ?_
  intro _ _ _ _ ⟨_, _, bound⟩
  have bound := bound rfl
  dsimp only at bound
  rw [h0, vn] at bound
  refine (bwp_entryAt (by wlt)).step ?_
  intro addr _ _ _ ⟨_, ha, va⟩
  refine (bwp_cellsM_val rfl 5 ha).step ?_
  intro e n _ _ ⟨_, be, le, ve⟩
  dsimp only at va
  rw [va, h0] at ve
  have h4 := idx_lt be (by omega) 4
  have ptr : V (idx e 4).id = dirPtr mem a0 := by rw [idx_v (V := V) (i := 4) e (by omega), ve]; rfl
  have hk := headD_lt' be (by omega)
  have hk' := headD_lt' (drop_lt be 6) (by simp [le])
  have here : (headD e).v V = dirKey mem a0 := by rw [headD_v' (by omega), ve]; rfl
  have next : (headD (e.drop 6)).v V = dirKey mem (a0 + 1#64) := by
    rw [headD_v' (by simp [le]), show vs V (e.drop 6) = (vs V e).drop 6 by simp [vs], ve,
      dirKey, entryAtSpec_succ]
    rfl
  bfrag bwp_sameDW hk (dwAt_lt (by omega)) with hit vhit
  bfrag bwp_ltD (hk.mono (by omega)) (dwAt_lt (by omega)) with below vbelow
  bfrag bwp_ltD (dwAt_lt (by omega)) (hk'.mono (by omega)) with above vabove
  bstep between vb
  bstep either veither
  bstep check accepted
  have hitBit : (V hit.id).getLsbD 0 = decide (dirKey mem a0 = dgAt cs 0) := by
    rw [vhit, here, key, maskOf_getLsbD_zero]
  have gapBit : (V between.id).getLsbD 0 = true ↔ InGap mem a0 (dgAt cs 0) := by
    simp only [vb, BitVec.getLsbD_and, vbelow, vabove, here, key, next,
      maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq, InGap]
  rw [veither, BitVec.getLsbD_or, Bool.or_eq_true, hitBit, decide_eq_true_eq, gapBit] at accepted
  bstep later vl
  dsimp only at vl
  rw [h1] at vl
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, hg⟩
  refine bwp_withGuard_bind (by wlt) fun guard _ _ _ _ => ?_
  bstep one vone
  bstep i vi
  dsimp only at vi
  rw [h1, vone] at vi
  refine (laterAt_bwp (by wlt)).step ?_
  intro ⟨_, image⟩ _ _ _ ⟨_, _, himg, laterRead⟩
  dsimp only at himg laterRead ⊢
  refine (cellsM_words 2 himg).step ?_
  intro l _ _ _ ⟨_, bl, ll, v⟩
  refine (sameD_bwp (dwAt_lt (by omega)) (headD_lt' bl (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine .pure fun _ _ _ => ?_
  bstep z vz
  bstep first vfirst
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, vo⟩
  refine ⟨bound, ?_⟩
  split
  · rename_i zero
    have off : (V later.id).getLsbD 0 = false := by simp [vl, maskOf_getLsbD_zero, zero]
    rw [vo, off, if_neg (by decide), vfirst, hitBit, vz, ptr]
    rcases accepted with hit | gap
    · exact .inl ⟨hit, by simp [hit]⟩
    · exact .inr ⟨gap, by simp [gap.1.ne]⟩
  · rename_i ne
    have on : (V later.id).getLsbD 0 = true := by rw [vl, maskOf_getLsbD_zero]; simpa using ne
    have act : (true && (V later.id).getLsbD 0) = true := by rw [on]; rfl
    obtain ⟨small, im, _⟩ := laterRead act
    rw [vi] at small im
    have eq := same act
    rw [key, headD_v' (by omega), v act] at eq
    rw [vo, on, if_pos rfl]
    exact ⟨gapBit.mp (hg on), small, im, eq.symm⟩

theorem program_provides :
    Provides (BookSem sbpfEvidenceBook mem sponge) 34 4 (ProgramOk mem) :=
  provides_of_bwp (prog := program) (name := "program")
    (by change programSrc ∈ outerSrcs; simp [outerSrcs]) fun _ _ => program_lookup_bwp

#assert_std_axioms entryAtSpec_succ program_lookup_bwp program_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
