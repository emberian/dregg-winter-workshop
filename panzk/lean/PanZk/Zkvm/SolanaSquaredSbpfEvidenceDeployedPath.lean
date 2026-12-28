-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord

/-! # The lanes of the path of a deployed program's record meet their contracts (regions 42 and 43) -/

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

/-- A path of more levels, by one of fewer. -/
theorem levelsM_bwp (hs : IsComp H Q sponge) : ∀ (k : Nat) {p at_ : W .u64} {v : DW} {n : Nat} {es : ESt}, p.id < n → at_.id < n → v.Lt n →
    SemBWP mem sponge CallOk V g gVal n es (levelsM k p at_ v) (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.Lt n' ∧
      (gVal = true → ∀ (l : List Dg) (r : Dg), Path H Q l (V o.1.id).toNat (o.2.v V) r → ∃ sibs, sibs.length = k + l.length ∧ Path H Q sibs (V at_.id).toNat (v.v V) r))
  | 0, _, _, _, _, _, _, ha, hv => by
    unfold levelsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, ha, hv, fun _ l r h => ⟨l, by omega, h⟩⟩
  | k + 1, p, at_, v, n, es, hp, ha, hv => by
    unfold levelsM atCell
    refine SemBWP.step (readD_bwp hp) ?_
    intro s n₁ _ _ ⟨_, hs₁, vs₁⟩
    bstep odd h1
    refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
    intro l n₂ _ _ ⟨_, hl, vl⟩
    refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
    intro r n₃ _ _ ⟨_, hr, vr⟩
    refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
    intro v' n₄ _ _ ⟨_, hv', vv⟩
    bstep q h2
    bstep a h3
    refine (levelsM_bwp hs k (by wlt) (by wlt) (by dlt)).weaken ?_
    intro o n₅ _ _ ⟨_, o₁, o₂, rest⟩
    refine ⟨by omega, o₁, o₂, fun t L R path => ?_⟩
    obtain ⟨sibs, len, path⟩ := rest t L R path
    rw [h3, show (V at_.id >>> (1 : UInt8).toNat).toNat = (V at_.id).toNat / 2 from half _] at path
    obtain ⟨e, q⟩ := vv t
    rw [vl, vr, h1, maskOf_getLsbD_zero, odd_bit] at e q
    refine ⟨s.v V :: sibs, by simp only [List.length_cons]; omega, ?_⟩
    unfold Path
    by_cases m : (V at_.id).toNat % 2 = 1
    · simp only [m, decide_true, ite_true] at e q ⊢
      exact ⟨q, by rw [← e]; exact path⟩
    · simp only [m, decide_false, Bool.false_eq_true, ite_false] at e q ⊢
      exact ⟨q, by rw [← e]; exact path⟩

set_option maxHeartbeats 1000000 in
theorem climb_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word} (h1 : V 1 = a1) (hv : ∀ i < 6, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Meets H Q mem) V ⟨8⟩ true 9 es climb (fun o _ _ => Climbed H Q mem a0 a1 cs (V o.id)) := by
  have c0 : V 2 = cs.getD 0 0#64 := hv 0 (by decide)
  have cv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)) (hv 4 (by decide))
  clear hv
  unfold climb k atCell
  bstep p h_p
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n₀ _ _ _ ⟨_, _, _, _, hn⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro at_ _ _ _ ⟨_, _, _, _, ha⟩
  bstep z hz
  refine SemBWP.step (levelsM_bwp hs 4 (by wlt) (by wlt) (by dlt)) ?_
  intro ⟨at', v⟩ _ _ _ ⟨_, l₁, l₂, rest⟩
  have rest := rest rfl
  dsimp only at l₁ l₂ rest ⊢
  obtain ⟨_, _, _, _⟩ := l₂
  bstep one h2
  bstep n' h3
  bstep c h4
  have ha : V at_.id = V 2 := by assumption
  have hn : V n₀.id = a1 := (by assumption : V n₀.id = V 1).trans h1
  rw [ha, c0, cv] at rest
  rw [hn, h2] at h3
  have fin : ∀ (l : List Dg) (r : Dg), a1.toNat = 1 + l.length / 4 → l.length % 4 = 0 → Path H Q l (V at'.id).toNat (v.v V) r →
      ∃ sibs : List Dg, sibs.length = 4 * a1.toNat ∧ Path H Q sibs (cs.getD 0 0#64).toNat (dgAt cs 1) r := fun l r e d path => by
    obtain ⟨sibs, len, q⟩ := rest l r path
    exact ⟨sibs, by omega, q⟩
  refine (bwp_branch (b := decide (V n'.id ≠ 0#64)) (T := fun r => Climbed H Q mem a0 a1 cs r) (F := fun r => Climbed H Q mem a0 a1 cs r) (by wlt) (by rw [h4]) ?_ ?_).weaken ?_
  · intro g' m es' _
    bstep k43 h5
    bstep p' h6
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
    · intro x hx
      simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    intro next _ _ _ ⟨_, lt, ok, _⟩
    refine ⟨lt, fun b ne => ?_⟩
    have nz : V n'.id ≠ 0#64 := by simpa using b
    have c := (ok b).climbed h5 rfl
    obtain ⟨sibs, len, path⟩ := c nz
    obtain ⟨j, e₁, e₂⟩ := step_down ne
    rw [h3, e₂] at len
    exact fin sibs _ (by omega) (by omega) path
  · intro g' m es' _
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
    intro _ _ _ _ ⟨_, _, e⟩
    refine SemBWP.step (allocD_bwp (by dlt)) ?_
    intro a _ _ _ ⟨_, la, va⟩
    refine .pure fun _ _ _ => ⟨la, fun b ne => ?_⟩
    have b' : (!decide (V n'.id ≠ 0#64)) = true := by rw [b]; rfl
    have z' : V n'.id = 0#64 := by simpa using b
    obtain ⟨j, e₁, e₂⟩ := step_down ne
    rw [z'] at h3
    rw [← h3] at e₂
    have : j = 0 := by simpa using e₂.symm
    refine fin [] _ (by simp; omega) rfl ⟨by rw [e b', hz]; rfl, (va b').symm⟩
  · intro o _ _ _ ⟨t, f⟩
    cases b : decide (V n'.id ≠ 0#64)
    · exact f b
    · exact t b

set_option maxHeartbeats 1000000 in
theorem under_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word} (h1 : V 1 = a1) (hv : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Meets H Q mem) V ⟨10⟩ true 11 es under (fun o _ _ => Rooted H Q mem a0 a1 cs (V o.id)) := by
  have cp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have cu : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  clear hv
  unfold under k atCell zeroD
  dsimp only
  bstep p h_p
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro q _ _ _ ⟨_, _, _, _, hq⟩
  bstep z hz
  bstep eight h2
  bstep u1 h3
  bstep k43 h4
  bstep k8 h5
  refine SemBWP.step (digitM_bwp (by dlt) (by wlt)) ?_
  intro d _ _ _ ⟨_, ld, hd⟩
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)
  intro ptr _ _ _ ⟨_, _, ok, _⟩
  have c := (ok rfl).climbed h4 rfl
  dsimp only at c
  rw [h5] at c
  obtain ⟨sibs, len, path⟩ := c (by decide)
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro T _ _ _ ⟨_, lT, vT⟩
  have vT := vT rfl
  obtain ⟨_, _, _, _⟩ := lT
  bstep c h6
  have hq : V q.id = a1 := (by assumption : V q.id = V 1).trans h1
  rw [hq] at h3 h6
  rw [h2] at h3
  have small : a1.toNat < 8 := h3
  change Path H Q sibs (V d.id).toNat (DW.v V (dwAt 6)) _ at path
  rw [hd, cp, hq, Dg.dig_nat _ _ small, cu, ← vT] at path
  have len : sibs.length = 32 := len
  refine (bwp_branch (b := decide (a1 ≠ 0#64)) (T := fun r => Rooted H Q mem a0 a1 cs r) (F := fun r => Rooted H Q mem a0 a1 cs r) (by wlt) h6 ?_ ?_).weaken ?_
  · intro g' m es' _
    bstep k42 h7
    bstep p' h8
    bstep one h9
    bstep q' h10
    refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
    intro u' _ _ _ ⟨_, lu, hu⟩
    obtain ⟨_, _, _, _⟩ := lu
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
    · intro x hx
      simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)
    intro next _ _ _ ⟨_, lt, ok, _⟩
    refine ⟨lt, fun b i x place found => ?_⟩
    have ne : a1 ≠ 0#64 := by simpa using b
    have c := (ok b).rooted h7 rfl
    obtain ⟨j, e₁, e₂⟩ := step_down ne
    have e : (V q'.id).toNat + 1 = a1.toNat := by rw [h10, hq, h9, e₂]; omega
    have c := c i x (by change (DW.v V (dwAt 2)).nat = _; rw [cp]; exact place)
    rw [e] at c
    obtain ⟨hu, qu⟩ := hu b
    have zv : DW.v V ⟨z, z, z, z⟩ = Dg.zero := dw0 hz
    rw [zv] at hu qu
    refine c ?_
    change Found H Q i x a1.toNat (u'.v V)
    rw [hu]
    exact .down _ (T.v V) _ sibs len (by rw [← place]; exact path) qu found
  · intro g' m es' _
    refine SemBWP.step (allocD_bwp (by dlt)) ?_
    intro a _ _ _ ⟨_, la, va⟩
    refine .pure fun _ _ _ => ⟨la, fun b i x place found => ?_⟩
    have z' : a1 = 0#64 := by simpa using b
    have vt : recAt mem (V a.id) = T.v V := va (by simpa using z')
    subst z'
    exact ⟨dgAt cs 4, sibs, len, by rw [← place]; exact (congrArg (Path H Q sibs (digit 0 (dgAt cs 0).nat) (dgAt cs 4)) vt).mpr path, found⟩
  · intro o _ _ _ ⟨t, f⟩
    cases b : decide (a1 ≠ 0#64)
    · exact f b
    · exact t b

end

#assert_std_axioms levelsM_bwp climb_bwp under_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
