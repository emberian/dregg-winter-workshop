-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord

/-! # The lane of a deployed program meets its contract (region 41) -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (bwp_branch)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {CallOk : SRec → Prop}

set_option maxHeartbeats 2000000 in
theorem deployed_bwp (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) {a0 a1 : Word} {cs : List Word} (h0 : V 0 = a0) (hv : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Meets H Q mem) V ⟨6⟩ true 7 es deployed (fun o _ _ => Recorded H Q mem a0 a1 cs (V o.id)) := by
  have ca : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  clear hv
  unfold deployed k atCell zeroD
  dsimp only
  refine (SemBWP.of_semWP (wp_arg0W _ (by wlt))).step ?_
  intro i _ _ _ ⟨_, _, _, _, hi⟩
  have hi : V i.id = a0 := hi.trans h0
  bstep z hz
  bstep c15 h1
  bstep m h2
  have at15 : V m.1.id = (mem 15#64).1 := by rw [h2.1]; show (mem (V c15.id)).1 = _; rw [h1]
  refine SemBWP.step (laterAt_bwp (by wlt)) ?_
  intro ⟨e, image⟩ _ _ _ ⟨_, le, lim, ats⟩
  obtain ⟨small, vim, _⟩ := ats rfl
  dsimp only at le lim vim ⊢
  rw [hi] at small vim
  refine SemBWP.step (cellsM_words 4 (by wlt)) ?_
  intro l n₁ _ _ ⟨_, bl, ll, _⟩
  refine SemBWP.step (cellsM_words 9 (by wlt)) ?_
  intro image' n₂ _ _ ⟨_, bi, li, vi⟩
  have vi := vi rfl
  rw [vim] at vi
  have zeros : Below (DW.wires ⟨z, z, z, z⟩ ++ image'.drop 4) n₂ := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
      subst hw; omega
    · exact bi w (List.mem_of_mem_drop hw)
  refine SemBWP.step (programName_bwp hp zeros (by simp [DW.wires, li])) ?_
  intro name n₃ _ _ ⟨_, bn, ln, vn⟩
  have zv : DW.v V ⟨z, z, z, z⟩ = Dg.zero := dw0 hz
  have zz : V z.id = 0#64 := hz
  have bi' := below_mono bi (show n₂ ≤ n₃ by omega)
  have key := headD_lt bi' (show 0 < n₃ by omega)
  refine SemBWP.step (hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ key) ?_
  intro place n₄ _ _ ⟨_, lp, vp⟩
  obtain ⟨vp, qp⟩ := vp rfl
  refine SemBWP.step (constD_bwp deployedKey) ?_
  intro dk n₅ _ _ ⟨_, ldk, vdk⟩
  bstep five h5
  have bl' := below_mono bl (show n₁ ≤ n₅ by omega)
  have port := headD_lt (below_drop bl' 4) (show 0 < n₅ by omega)
  have nm := headD_lt bn (show 0 < n₃ by omega)
  have i2 := idx_lt bl' (show 0 < n₅ by omega) 2
  have i1 := idx_lt bl' (show 0 < n₅ by omega) 1
  have i3 := idx_lt bl' (show 0 < n₅ by omega) 3
  refine SemBWP.step (chainM_bwp hs _ (lp.mono (by omega)) ?_) ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ldk.mono (by omega)
    · exact ⟨by wlt, by dsimp only; omega, by wlt, by wlt⟩
    · exact ⟨by wlt, by wlt, by wlt, by wlt⟩
    · exact nm.mono (by omega)
    · exact port.mono (by omega)
  intro x _ _ _ ⟨_, lx, vx⟩
  obtain ⟨vx, qx⟩ := vx rfl
  bstep k42 h6
  bstep one h7
  bstep q h8
  refine SemBWP.step (bwp_callW (by wlt) (by omega) (by wlt) ?_) ?_
  · obtain ⟨_, _, _, _⟩ := lp
    obtain ⟨_, _, _, _⟩ := lx
    intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro ptr _ _ _ ⟨_, _, ok, _⟩
  have c := (ok rfl).rooted h6 rfl
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro root _ _ _ ⟨_, lr, vr⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  bstep i' h9
  bstep more h10
  have here : InAccounts H Q (dgAt cs 0) (laterKey mem (laterImage mem a0)) (laterName mem (laterImage mem a0)) := by
    have hkey : (headD image').v V = laterKey mem (laterImage mem a0) := by
      rw [headD_v (by omega), vi]; rfl
    have hname : (headD name).v V = laterName mem (laterImage mem a0) := by
      rw [headD_v (by omega), vn]
      unfold laterName
      rw [show vs V (DW.wires ⟨z, z, z, z⟩ ++ image'.drop 4) = List.replicate 4 0#64 ++ (cellWords mem (laterImage mem a0) 9).drop 4 by
        rw [show ∀ a b : List Wire, vs V (a ++ b) = vs V a ++ vs V b from fun a b => List.map_append, vs_drop, vi]
        simp [vs, DW.wires, zz, List.replicate]]
    rw [zv, hkey] at vp qp
    have rec_ : chainFrom H (place.v V) [dk.v V, DW.v V ⟨five, idx l 2, z, z⟩, DW.v V ⟨z, z, z, z⟩, (headD name).v V, (headD (l.drop 4)).v V] =
        chain H (programRecord (laterKey mem (laterImage mem a0)) (V (idx l 2).id) (laterName mem (laterImage mem a0)) ((headD (l.drop 4)).v V)) := by
      rw [vdk, zv, hname, vp, show DW.v V ⟨five, idx l 2, z, z⟩ = ⟨5#64, V (idx l 2).id, 0#64, 0#64⟩ from Dg.ext h5 rfl zz zz]
      rfl
    refine ⟨V (idx l 2).id, (headD (l.drop 4)).v V, ?_, ?_⟩
    · have qx : ChainIn H Q (place.v V) [dk.v V, DW.v V ⟨five, idx l 2, z, z⟩, DW.v V ⟨z, z, z, z⟩, (headD name).v V, (headD (l.drop 4)).v V] := qx
      rw [vdk, zv, hname, vp, show DW.v V ⟨five, idx l 2, z, z⟩ = ⟨5#64, V (idx l 2).id, 0#64, 0#64⟩ from Dg.ext h5 rfl zz zz] at qx
      exact ⟨qp, qx⟩
    · have c := c (slotOf (laterKey mem (laterImage mem a0))) (x.v V) (by
        change (place.v V).nat = _
        rw [vp]; unfold placeOf; rw [dgOf_slotOf])
        (by change Found H Q _ (x.v V) _ (x.v V); exact .here _)
      rw [← vr rfl, same, ca] at c
      rw [← rec_]
      rw [show x.v V = _ from vx] at c
      exact c
  rw [h9, hi, at15] at h10
  have e1 : (a0 + BitVec.ofNat 64 1).toNat = a0.toNat + 1 := by
    rw [BitVec.toNat_add]; have := (mem 15#64).1.isLt; simp only [BitVec.toNat_ofNat]; omega
  refine (bwp_branch (b := decide ((a0 + BitVec.ofNat 64 1).toNat < (mem 15#64).1.toNat)) (T := fun _ => Recorded H Q mem a0 a1 cs 0#64) (F := fun _ => Recorded H Q mem a0 a1 cs 0#64) (by wlt) h10 ?_ ?_).weaken ?_
  · intro g' m' es' _
    bstep k41 h11
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
    · intro w hw
      simp only [DW.wires, dwAt, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    intro next _ _ _ ⟨_, lt, ok, _⟩
    refine ⟨lt, fun b j lo hi' => ?_⟩
    have c := (ok b).recorded h11 rfl
    by_cases q : j = a0
    · rw [q]; exact here
    · have : j.toNat ≠ a0.toNat := fun e => q (BitVec.eq_of_toNat_eq e)
      have c := c j (by rw [h9, hi, e1]; omega) hi'
      change InAccounts H Q (DW.v V (dwAt 2)) _ _ at c
      rwa [ca] at c
  · intro g' m' es' _
    refine .pure fun _ _ _ => ⟨by wlt, fun b j lo hi' => ?_⟩
    have b : ¬ (a0 + BitVec.ofNat 64 1).toNat < (mem 15#64).1.toNat := by simpa using b
    have : j = a0 := BitVec.eq_of_toNat_eq (by omega)
    rw [this]; exact here
  · intro o _ _ _ ⟨t, f⟩
    cases b : decide ((a0 + BitVec.ofNat 64 1).toNat < (mem 15#64).1.toNat)
    · exact f b
    · exact t b

end

#assert_std_axioms deployed_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
