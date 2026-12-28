-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem key_part {l : Words} {j : Nat} (hl : Below l n) (hj : j + 1 < l.length) :
    SemBWP mem sponge CallOk V g gVal n es
      (do (← shrW (idx l j) 32) ^w (← shlW (idx l (j+1)) 32))
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        V o.id = (vs V l).getD j 0#64 >>> 32 ^^^ (vs V l).getD (j+1) 0#64 <<< 32) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hl l[j] (List.getElem_mem (by omega)))
  refine (SemBWP.of_semWP (wp_shrW (idx_lt hl hn j))).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_shlW (idx_lt (below_mono hl (by omega)) (by omega) (j+1)))).step ?_
  intro b _ _ _ ⟨_, _, _, hb⟩
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, ha, hb, idx_v (V := V) l (i := j) (by omega), idx_v (V := V) l hj]; rfl

theorem bwp_keyAt (gT : gVal = true) {p i : Wire} (hp : p.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (keyAt p i)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = keyAtSpec mem (V p.id) (V i.id)) := by
  unfold keyAt
  bstep j hj
  bstep q hq
  refine (bwp_cellsM_val gT 3 (by wlt)).step ?_
  intro l _ _ _ ⟨_, bl, len, vl⟩
  bfrag key_part (j := 1) bl (by omega) with a ha
  bfrag key_part (j := 2) (below_mono bl (by omega)) (by omega) with b hb
  bfrag key_part (j := 3) (below_mono bl (by omega)) (by omega) with c hc
  bfrag key_part (j := 4) (below_mono bl (by omega)) (by omega) with d hd
  refine .pure fun _ _ _ => ⟨by omega, by dlt, ?_⟩
  simp only [DW.v, ha, hb, hc, hd, vl, hq, hj]
  rfl

theorem bwp_impliesM (gT : gVal = true) {p q : W .mask} (hp : p.id < n) (hq : q.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (impliesM p q)
      (fun _ n' _ => n ≤ n' ∧ ((V p.id).getLsbD 0 = true → (V q.id).getLsbD 0 = true)) := by
  unfold impliesM
  bstep t ht
  bstep b hb
  refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine ⟨by omega, fun he => ?_⟩
  have hh := h gT
  simpa [hb, ht, BitVec.getLsbD_and, BitVec.getLsbD_not, he] using hh

theorem bwp_sameDW {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (sameDW x y)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (x.v V = y.v V))) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold sameDW
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro b _ _ _ ⟨_, _, _, hb⟩
  bstep ab hab
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro c _ _ _ ⟨_, _, _, hc⟩
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro d _ _ _ ⟨_, _, _, hd⟩
  bstep cd hcd
  bstep t ht
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, ht, hab, hcd, ha, hb, hc, hd]
  apply congrArg maskOf
  rw [decide_eq_decide]
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, DW.v, Dg.mk.injEq, and_assoc]

theorem bwp_ltD {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (ltD x y)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (KeyLt (x.v V) (y.v V)))) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold ltD
  bstep lc hlc
  bstep ec hec
  bstep ld hld
  bstep tc htc
  bstep c hc
  bstep lb hlb
  bstep eb heb
  bstep tb htb
  bstep b hb
  bstep la hla
  bstep ea hea
  bstep ta hta
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  simp only [vo, hta, hea, hla, hb, htb, heb, hlb, hc, htc, hec, hlc, hld,
    SemVmRefine.maskOf_and, maskOf_or_maskOf, KeyLt, DW.v]
  apply congrArg maskOf
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem KeyLt.trans {x y z : Dg} (h : KeyLt x y) (h' : KeyLt y z) : KeyLt x z := by
  simp only [KeyLt, ← BitVec.toNat_inj] at h h' ⊢
  rcases h with h | ⟨a,h⟩
  · left; rcases h' with h' | ⟨a',_⟩ <;> omega
  rcases h' with h' | ⟨a',h'⟩
  · left; omega
  refine .inr ⟨a.trans a', ?_⟩
  rcases h with h | ⟨b,h⟩
  · left; rcases h' with h' | ⟨b',_⟩ <;> omega
  rcases h' with h' | ⟨b',h'⟩
  · left; omega
  refine .inr ⟨b.trans b', ?_⟩
  rcases h with h | ⟨c,h⟩
  · left; rcases h' with h' | ⟨c',_⟩ <;> omega
  rcases h' with h' | ⟨c',h'⟩
  · left; omega
  exact .inr ⟨c.trans c', Nat.lt_trans h h'⟩

theorem KeyLt.ne {x y : Dg} (h : KeyLt x y) : x ≠ y := by
  rintro rfl
  simp [KeyLt] at h

/-- An injection into a list with no more slots leaves no unused slot. -/
theorem full_coverage {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (le : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  have nd' := List.nodup_cons.mpr ⟨missing, nd⟩
  have bound := nd'.length_le_of_subset (l₂ := ys) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact sub hy)
  simp only [List.length_cons] at bound
  omega

#assert_std_axioms KeyLt.trans KeyLt.ne full_coverage bwp_keyAt
  bwp_impliesM bwp_sameDW bwp_ltD

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
