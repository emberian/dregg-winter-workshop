-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceImage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

/-! Interpret the comparisons with the packed chain name. The last word
contains two relevant bytes, both for the 50-byte program names and for
the 74-byte suffix. Each comparison reads from its exact byte offset. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

def textSliceWord (mem : Heap) (p start : Word) (last i : Nat) : Word :=
  let w := eightAtSpec mem p (start + BitVec.ofNat 64 (8*i))
  if i == last then w &&& 0xffff#64 else w

def nameOffset (j : Word) : Word :=
  (j <<< 5) + ((j <<< 4) + (j <<< 1)) + BitVec.ofNat 64 namesAt

theorem nameOffset_eq (j : Word) :
    nameOffset j = BitVec.ofNat 64 (113 + 50 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nameOffset, namesAt, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

def NamedAt (mem : Heap) (sponge : SpongeRel) (p j : Word) : Prop :=
  let image := heapWords mem (imageAtSpec (mem 12#64).2 j) 9
  ProgramLogged sponge image ∧
    ∀ i < 7, (programNameSpec image).getD i 0#64 = textSliceWord mem p (nameOffset j) 6 i

def NamesOk (mem : Heap) (sponge : SpongeRel) : RegionPost := fun j p _ ret =>
  ret = 0#64 ∧ ∀ i : Word, j.toNat ≤ i.toNat → i.toNat < (mem 12#64).1.toNat →
    NamedAt mem sponge p i

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask}

theorem bwp_textSlice {p start : Wire} {ws : Words} (last : Nat) :
    ∀ (is : List Nat) {n : Nat} {es : ESt},
      p.id < n → start.id < n → Below ws n → (∀ i ∈ is, i < ws.length) →
      SemBWP mem sponge C V g true n es
        (forIn is PUnit.unit fun i _ => do
          let w ← eightAt p (← atCell start (8*i))
          requireEqW (idx ws i) (← if i == last then andW w (← k 0xffff) else pure w)
          pure (ForInStep.yield PUnit.unit))
        (fun _ n' _ => n ≤ n' ∧ ∀ i ∈ is, (vs V ws).getD i 0#64 =
          textSliceWord mem (V p.id) (V start.id) last i)
  | [], _, _, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, by simp⟩
  | i :: is, n, es, hp, hs, hw, bound => by
    simp only [List.forIn_cons, sem_bind_assoc, sem_pure_bind]
    refine (SemBWP.of_semWP (wp_addKW hs)).step ?_
    intro off _ _ _ ⟨_, ho, _, vo⟩
    refine (bwp_eightAt rfl (by wlt) ho).step ?_
    intro w _ _ _ ⟨_, hw', vw⟩
    have hidx := idx_lt hw (by omega) i
    split
    · rename_i lastEq
      simp only [sem_bind_assoc, sem_pure_bind]
      refine (SemBWP.of_semWP (wp_constW 0xffff#64)).step ?_
      intro mask _ _ _ ⟨_, hm, _, vm⟩
      refine (SemBWP.of_semWP (wp_andW (by wlt) hm)).step ?_
      intro v _ _ _ ⟨_, hv, _, vv⟩
      refine (SemBWP.of_semWP (wp_requireEqW (by wlt) hv)).step ?_
      intro _ _ _ _ ⟨_, _, eq⟩
      refine (bwp_textSlice last is (by wlt) (by wlt) (below_mono hw (by omega))
        (fun j hj => bound j (List.mem_cons_of_mem _ hj))).weaken ?_
      intro _ _ _ _ ⟨_, rest⟩
      refine ⟨by omega, List.forall_mem_cons.mpr ⟨?_, rest⟩⟩
      have h := eq rfl
      rw [idx_v (V := V) (i := i) ws (bound i List.mem_cons_self), vv, vm, vw, vo] at h
      simpa only [textSliceWord, ite_eq_left lastEq] using h
    · rename_i earlier
      simp only [sem_bind_assoc, sem_pure_bind]
      refine (SemBWP.of_semWP (wp_requireEqW (by wlt) hw')).step ?_
      intro _ _ _ _ ⟨_, _, eq⟩
      refine (bwp_textSlice last is (by wlt) (by wlt) (below_mono hw (by omega))
        (fun j hj => bound j (List.mem_cons_of_mem _ hj))).weaken ?_
      intro _ _ _ _ ⟨_, rest⟩
      refine ⟨by omega, List.forall_mem_cons.mpr ⟨?_, rest⟩⟩
      have h := eq rfl
      rw [idx_v (V := V) (i := i) ws (bound i List.mem_cons_self), vw, vo] at h
      simpa only [textSliceWord, ite_eq_right earlier] using h

private theorem namesTail {n : Nat} {es : ESt} {a0 a1 : Word} {cs : List Word}
    {j at_ count start : Wire} {name : Words} (ih : Provides C 36 0 (NamesOk mem sponge))
    (hj : j.id < n) (ha : at_.id < n) (hn : count.id < n) (hs : start.id < n)
    (bn : Below name n) (ln : name.length = 7)
    (h0 : V j.id = a0) (h1 : V at_.id = a1) (vn : V count.id = (mem 12#64).1)
    (offset : V start.id = nameOffset a0)
    (val : vs V name = programNameSpec (heapWords mem (imageAtSpec (mem 12#64).2 a0) 9))
    (logged : ProgramLogged sponge (heapWords mem (imageAtSpec (mem 12#64).2 a0) 9)) :
    SemBWP mem sponge C V g true n es (do
      for i in List.range 7 do
        let w ← eightAt at_ (← atCell start (8*i))
        requireEqW (idx name i) (← if i == 6 then andW w (← k 0xffff) else pure w)
      let j' ← atCell j 1
      sem_if (← j' <w count) then
        callNextW (← k 36) j' at_
      else
        k 0)
      (fun o _ _ => NamesOk mem sponge a0 a1 cs (V o.id)) := by
  refine (bwp_textSlice (p := at_) 6 (List.range 7) (by wlt) hs
    (below_mono bn (by omega)) (by simp [ln])).step ?_
  intro _ _ _ _ ⟨_, checks⟩
  rw [val, h1, offset] at checks
  have here : NamedAt mem sponge a1 a0 :=
    ⟨logged, fun i hi => checks i (List.mem_range.mpr hi)⟩
  refine (SemBWP.of_semWP (wp_addKW (by wlt))).step ?_
  intro next _ _ _ ⟨_, hnxt, _, vnext⟩
  rw [h0] at vnext
  bstep more vm
  rw [vn, vnext] at vm
  refine (SemBWP.of_semWP (wp_constW 36#64)).step ?_
  intro tag _ _ _ ⟨_, ht, _, vt⟩
  refine (bwp_inputNext (stop := fun ret => ret = 0#64) ih (by wlt) ht
    (by wlt) (by wlt) (by simp [Below]) vt rfl ?_).weaken ?_
  · intro _ _ _ _
    exact (SemBWP.of_semWP (wp_constW _)).weaken fun _ _ _ le ⟨_, h, _, v⟩ => ⟨le, h, fun _ => v⟩
  · intro ret _ _ _ result
    simp only [vm, maskOf_getLsbD_zero, decide_eq_true_eq, vnext, h1] at result
    constructor
    · split at result
      · exact result.1
      · exact result
    intro i lo hi
    by_cases eq : i = a0
    · exact eq.symm ▸ here
    have ne : i.toNat ≠ a0.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    have succ : (a0 + 1#64).toNat = a0.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := i.isLt
      omega
    have go : (a0 + 1#64).toNat < (mem 12#64).1.toNat := by omega
    rw [ite_eq_left go] at result
    exact result.2 i (by omega) hi

set_option maxHeartbeats 200000 in
theorem names_bwp (hp : MlDsaBook.IsPerm sponge) (ih : Provides C 36 0 (NamesOk mem sponge)) :
    RegionBWP mem sponge C 0 names (NamesOk mem sponge) := by
  intro V es a0 a1 cs _ h0 h1 _
  unfold names
  refine (SemBWP.of_semWP (wp_arg0W _ (by wlt))).step ?_
  intro j _ _ _ ⟨_, _, _, hj, vj⟩
  have vj := vj.trans h0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro at_ _ _ _ ⟨_, _, _, ha, vat⟩
  have vat := vat.trans h1
  refine (SemBWP.of_semWP (wp_constW 12#64)).step ?_
  intro c12 _ _ _ ⟨_, hc, _, vc⟩
  refine (bwp_consReadW (p := c12.toConsPtr) hc).step ?_
  intro ⟨count, images⟩ _ _ _ ⟨_, hn, hi, read, _⟩
  obtain ⟨vn, vi⟩ := read rfl
  dsimp only [W.toConsPtr] at hn hi vn vi ⊢
  rw [vc] at vn vi
  bfrag bwp_imageAt hi (by wlt) with addr vaddr
  refine (bwp_cellsM_val rfl 9 (by wlt)).step ?_
  intro image _ _ _ ⟨_, bi, li, vim⟩
  refine (bwp_programName hp bi (by omega)).step ?_
  intro name _ _ _ ⟨_, bn, ln, val, logged⟩
  bstep a va
  bstep b vb
  bstep c vc'
  bstep bc vbc
  bstep size vsz
  refine (SemBWP.of_semWP (wp_addKW (by wlt))).step ?_
  intro start _ _ _ ⟨_, hs, _, vst⟩
  have offset : V start.id = nameOffset a0 := by
    rw [vst, vsz, vbc, va, vb, vc', vj]
    rfl
  rw [vaddr, vi, vj] at vim
  rw [vim] at val logged
  exact namesTail ih (by wlt) (by wlt) (by wlt) hs (below_mono bn (by omega))
    ln vj vat vn offset val logged

theorem names_provides (hp : MlDsaBook.IsPerm sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 36 0 (NamesOk mem sponge) :=
  provides_of_bwp (prog := names) (name := "names")
    (by change namesSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => names_bwp hp ih

#assert_std_axioms nameOffset_eq bwp_textSlice names_bwp names_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
