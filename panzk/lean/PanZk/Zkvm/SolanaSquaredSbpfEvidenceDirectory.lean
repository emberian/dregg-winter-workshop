-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceImage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

/-! The directory walk checks all positions up to and including the program
count. Its rows need not be in the order in which the names are hashed. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

def entryAtSpec (mem : Heap) (r : Word) : Word :=
  (mem 13#64).1 + (r <<< 1) + r

def dirKey (mem : Heap) (r : Word) : Dg := headDgAt mem (entryAtSpec mem r)
def dirPtr (mem : Heap) (r : Word) : Word := (mem (entryAtSpec mem r + 1#64 + 1#64)).1
def dirIndex (mem : Heap) (r : Word) : Word := (mem (entryAtSpec mem r + 1#64 + 1#64)).2

structure DirectoryRow (mem : Heap) (r : Word) : Prop where
  bound : (dirIndex mem r).toNat < (mem 12#64).1.toNat
  ptr : dirPtr mem r = imageAtSpec (mem 12#64).2 (dirIndex mem r)
  key : dirKey mem r = headDgAt mem (dirPtr mem r)

def DirectoryOk (mem : Heap) : RegionPost := fun r _ cs ret =>
  ret = 0#64 ∧ ∀ i : Word, r.toNat ≤ i.toNat → i.toNat ≤ (mem 12#64).1.toNat →
    DirectoryRow mem i ∧ KeyLt (dgAt cs 0) (dirKey mem i) ∧
    ∀ j : Word, i.toNat < j.toNat → j.toNat ≤ (mem 12#64).1.toNat →
      KeyLt (dirKey mem i) (dirKey mem j)

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}

private theorem directory_step {r a1 ret : Word} {cs : List Word}
    (row : DirectoryRow mem r) (rise : KeyLt (dgAt cs 0) (dirKey mem r))
    (more : r.toNat < (mem 12#64).1.toNat →
      DirectoryOk mem (r + 1#64) 0#64 (dirKey mem r).words ret)
    (last : ¬r.toNat < (mem 12#64).1.toNat → ret = 0#64) :
    DirectoryOk mem r a1 cs ret := by
  by_cases h : r.toNat < (mem 12#64).1.toNat
  · obtain ⟨zero, tail⟩ := more h
    have succ : (r + 1#64).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := (mem 12#64).1.isLt
      omega
    refine ⟨zero, fun i lo hi => ?_⟩
    by_cases e : i = r
    · subst i
      exact ⟨row, rise, fun j hj b => (tail j (by omega) b).2.1⟩
    · have : i.toNat ≠ r.toNat := fun eq => e (BitVec.eq_of_toNat_eq eq)
      obtain ⟨valid, bigger, sorted⟩ := tail i (by omega) hi
      exact ⟨valid, rise.trans bigger, sorted⟩
  · refine ⟨last h, fun i lo hi => ?_⟩
    have e : i = r := BitVec.eq_of_toNat_eq (by omega)
    subst i
    exact ⟨row, rise, fun j hj b => by omega⟩

theorem bwp_entryAt {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {r : Wire}
    (hr : r.id < n) :
    SemBWP mem sponge C V g true n es (entryAt r)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = entryAtSpec mem (V r.id)) := by
  unfold entryAt k
  bstep c13 hc
  refine (bwp_consReadW (p := c13.toConsPtr) (by wlt)).step ?_
  intro ⟨entries, _⟩ _ _ _ ⟨_, he, _, hread, _⟩
  obtain ⟨ve, _⟩ := hread rfl
  dsimp only [W.toConsPtr] at ve he ⊢
  bstep twice ht
  bstep e he'
  refine (SemBWP.of_semWP (wp_addW (by wlt) (by wlt))).weaken ?_
  intro o _ _ le ⟨_, ho, _, vo⟩
  exact ⟨by omega, ho, by rw [vo, he', ht, ve, hc]; rfl⟩

set_option maxHeartbeats 800000 in
theorem directory_bwp (ih : Provides C 37 4 (DirectoryOk mem)) :
    RegionBWP mem sponge C 4 directory (DirectoryOk mem) := by
  intro V es a0 a1 cs _ h0 _ hv
  have prev : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold directory k atCell arg0W
  simp only [sem_pure_bind]
  bstep c12 hc12
  refine (bwp_consReadW (p := c12.toConsPtr) (by wlt)).step ?_
  intro ⟨count, images⟩ _ _ _ ⟨_, hcount, himages, read, _⟩
  obtain ⟨vc, vi⟩ := read rfl
  dsimp only [W.toConsPtr] at hcount himages vc vi ⊢
  rw [hc12] at vc vi
  refine (bwp_entryAt (by wlt)).step ?_
  intro addr _ _ _ ⟨_, ha, va⟩
  refine (bwp_cellsM_val rfl 3 ha).step ?_
  intro e n _ _ ⟨_, be, le, ve⟩
  dsimp only at va
  rw [va, h0] at ve
  have h4 := idx_lt be (by omega) 4
  have h5 := idx_lt be (by omega) 5
  have v4 : V (idx e 4).id = dirPtr mem a0 := by rw [idx_v (V := V) (i := 4) e (by omega), ve]; rfl
  have v5 : V (idx e 5).id = dirIndex mem a0 := by rw [idx_v (V := V) (i := 5) e (by omega), ve]; rfl
  have hk := headD_lt' be (by omega)
  have vk : (headD e).v V = dirKey mem a0 := by rw [headD_v' (by omega), ve]; rfl
  bstep checkBound bound
  bfrag bwp_imageAt (by wlt) (by wlt) with expected ve'
  bstep checkPtr ptr
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro img _ _ _ ⟨_, bi, li, vim⟩
  refine (sameD_bwp (hk.mono (by omega)) (headD_lt' bi (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  rw [v5, vc] at bound
  rw [v4, ve', vi, v5] at ptr
  rw [vk, headD_v' (by omega), vim, v4] at same
  have row : DirectoryRow mem a0 := ⟨bound, ptr, same⟩
  bfrag bwp_ltD (dwAt_lt (by omega)) (hk.mono (by omega)) with ordered ord
  bstep checkOrder rise
  rw [ord, maskOf_getLsbD_zero, decide_eq_true_eq, prev, vk] at rise
  bstep more vm
  dsimp only at vm
  rw [h0, vc] at vm
  bstep tag vt
  bstep next vn
  bstep z vz
  refine (bwp_inputNext (stop := fun ret => ret = 0#64) ih (by wlt) (by wlt)
    (by wlt) (by wlt) (wires_lt (hk.mono (by omega))) vt rfl ?_).weaken ?_
  · intro _ _ _ _
    exact (SemBWP.of_semWP (wp_constW _)).weaken fun _ _ _ le ⟨_, h, _, v⟩ => ⟨le, h, fun _ => v⟩
  · intro ret _ _ _ result
    have val : vs V (headD e).wires = (dirKey mem a0).words := congrArg Dg.words vk
    dsimp only at vn
    simp only [vm, maskOf_getLsbD_zero, decide_eq_true_eq, val, vn, h0, vz] at result
    exact directory_step row rise (fun h => by rwa [if_pos h] at result)
      (fun h => by rwa [if_neg h] at result)

theorem directory_provides :
    Provides (BookSem sbpfEvidenceBook mem sponge) 37 4 (DirectoryOk mem) :=
  provides_of_bwp (prog := directory) (name := "directory")
    (by change directorySrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => directory_bwp ih

#assert_std_axioms bwp_entryAt directory_bwp directory_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
