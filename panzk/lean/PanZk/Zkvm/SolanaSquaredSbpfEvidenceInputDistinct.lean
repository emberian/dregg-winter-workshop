-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

def orderIx (mem : Heap) (order : Word) (j : Nat) := (mem (order + BitVec.ofNat 64 j)).1
def orderKey (mem : Heap) (order msg : Word) (j : Nat) := keyAtSpec mem msg (orderIx mem order j)

def DistinctOk (mem : Heap) (j order : Word) (cs : List Word) (ret : Word) : Prop :=
  let msg := cs.getD 0 0#64
  let n := (cs.getD 1 0#64).toNat
  let key := orderKey mem order msg
  j.toNat < n → ret = 0#64 ∧
    (∀ k, j.toNat ≤ k → k < n → (orderIx mem order k).toNat < n ∧
      (j ≠ 0#64 → KeyLt (dgAt cs 2) (key k))) ∧
    (∀ k l, j.toNat ≤ k → k < l → l < n → KeyLt (key k) (key l))

private theorem distinct_step {j order : Word} {cs : List Word} {ret : Word}
    (bound : (orderIx mem order j.toNat).toNat < (cs.getD 1 0#64).toNat)
    (gt : j ≠ 0#64 → KeyLt (dgAt cs 2) (orderKey mem order (cs.getD 0 0#64) j.toNat))
    (next : if (j + 1#64).toNat < (cs.getD 1 0#64).toNat then
      DistinctOk mem (j + 1#64) order ([cs.getD 0 0#64, cs.getD 1 0#64] ++
        (orderKey mem order (cs.getD 0 0#64) j.toNat).words) ret else ret = 0#64) :
    DistinctOk mem j order cs ret := by
  intro hj
  have n := (cs.getD 1 0#64).isLt
  have add : (j + 1#64).toNat = j.toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have nz : j + 1#64 ≠ 0#64 := by
    intro e
    rw [e, BitVec.toNat_ofNat] at add
    omega
  split at next
  · rename_i lt
    obtain ⟨hr, ha, hb⟩ := next lt
    change ∀ k, (j + 1#64).toNat ≤ k → k < (cs.getD 1 0#64).toNat →
      (orderIx mem order k).toNat < (cs.getD 1 0#64).toNat ∧ (j + 1#64 ≠ 0#64 →
        KeyLt (orderKey mem order (cs.getD 0 0#64) j.toNat) (orderKey mem order (cs.getD 0 0#64) k)) at ha
    refine ⟨hr, ?_, ?_⟩
    · intro k hk kl
      rcases Nat.eq_or_lt_of_le hk with rfl | lt'
      · exact ⟨bound, gt⟩
      have step := ha k (by omega) kl
      exact ⟨step.1, fun h => (gt h).trans (step.2 nz)⟩
    · intro k l hk hkl hl
      rcases Nat.eq_or_lt_of_le hk with rfl | lt'
      · exact (ha l (by omega) hl).2 nz
      · exact hb k l (by omega) hkl hl
  · refine ⟨next, ?_, ?_⟩
    · intro k hk hl
      rw [show k = j.toNat by omega]
      exact ⟨bound, gt⟩
    · intro k l hk hkl hl
      omega

theorem distinct_bwp (ih : Provides CallOk 33 6 (DistinctOk mem)) :
    RegionBWP mem sponge CallOk 6 distinct (DistinctOk mem) := by
  intro V es j order cs _ hj ho hv
  unfold distinct arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  bstep p hp
  bstep c hc
  bstep checkIx hi
  refine (bwp_keyAt rfl (by wlt) (by wlt)).step ?_
  intro key _ _ _ ⟨_, dk, hk⟩
  bstep nz hnz
  refine (bwp_ltD (dwAt_lt (by omega)) (by dlt)).step ?_
  intro gt _ _ _ ⟨_, _, hgt⟩
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, check⟩
  bstep next hnext
  bstep more hmore
  bstep rid hrid
  have hmsg : V 2 = cs.getD 0 0#64 := hv 0 (by decide)
  have hn : V 3 = cs.getD 1 0#64 := hv 1 (by decide)
  have hprev : (dwAt 4).v V = dgAt cs 2 :=
    Dg.ext (hv 2 (by decide)) (hv 3 (by decide)) (hv 4 (by decide)) (hv 5 (by decide))
  have ix : V c.1.id = orderIx mem order j.toNat := by
    dsimp only [W.toConsPtr] at hc
    simp only [hc.1, hp, ho, hj, orderIx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ke : key.v V = orderKey mem order (cs.getD 0 0#64) j.toNat := by rw [hk, ix, hmsg]; rfl
  simp only [hnz, hgt, hprev, ke, maskOf_getLsbD_zero, decide_eq_true_eq, hj] at check
  refine (bwp_inputNext (stop := fun v => v = 0#64) ih (by wlt) (by wlt) (by wlt) (by wlt)
    ?_ hrid (by simp [DW.wires]) ?_).weaken ?_
  · obtain ⟨_, _, _, _⟩ := dk
    intro w hw
    simp [DW.wires] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  · intro g' n' es' hn'
    refine (SemBWP.of_semWP (wp_constW _)).weaken ?_
    intro _ _ _ _ ⟨_, hb, _, eq⟩
    exact ⟨by omega, hb, fun _ => eq⟩
  · intro ret _ _ _ h
    have vk : vs V key.wires = (key.v V).words := rfl
    change (if (V more.id).getLsbD 0 then
      DistinctOk mem (V next.id) (V 1) ([V 2, V 3] ++ vs V key.wires) (V ret.id)
      else V ret.id = 0#64) at h
    simp only [vk, ke, hmore, maskOf_getLsbD_zero, decide_eq_true_eq, hnext, hj, hn, ho, hmsg] at h
    exact distinct_step (by rw [← ix, ← hn]; exact hi) check h

/-- No address can occur twice, even if the order table is adversarial. -/
theorem DistinctOk.injective {order msg n ret : Word} {prev : Dg}
    (ok : DistinctOk mem 0#64 order ([msg, n] ++ prev.words) ret)
    {i j : Word} (hi : i.toNat < n.toNat) (hj : j.toNat < n.toNat)
    (he : keyAtSpec mem msg i = keyAtSpec mem msg j) : i = j := by
  obtain ⟨_, hbound, hlt⟩ := ok (show 0 < n.toNat by omega)
  let f := fun k => (orderIx mem order k).toNat
  have inc : ∀ k l, k < l → l < n.toNat →
      keyAtSpec mem msg (orderIx mem order k) ≠ keyAtSpec mem msg (orderIx mem order l) :=
    fun k l h hl => (hlt k l (Nat.zero_le _) h hl).ne
  have nd : ((List.range n.toNat).map f).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro k l hk hl kl
    simp only [List.length_map, List.length_range] at hk hl
    simp only [List.getElem_map, List.getElem_range, f]
    intro eq
    exact inc k l kl hl (congrArg (keyAtSpec mem msg) (BitVec.eq_of_toNat_eq eq))
  have sub : (List.range n.toNat).map f ⊆ List.range n.toNat := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hbound k (Nat.zero_le _) (List.mem_range.mp hk)).1
  have full := full_coverage nd sub (by simp)
  obtain ⟨k, hk, ek⟩ := List.mem_map.mp (full (List.mem_range.mpr hi))
  obtain ⟨l, hl, el⟩ := List.mem_map.mp (full (List.mem_range.mpr hj))
  have ei : orderIx mem order k = i := BitVec.eq_of_toNat_eq ek
  have ej : orderIx mem order l = j := BitVec.eq_of_toNat_eq el
  rw [← ei, ← ej] at he ⊢
  rcases Nat.lt_trichotomy k l with lt | rfl | gt
  · exact False.elim (inc k l lt (List.mem_range.mp hl) he)
  · rfl
  · exact False.elim (inc l k gt (List.mem_range.mp hk) he.symm)

#assert_std_axioms distinct_bwp DistinctOk.injective

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
