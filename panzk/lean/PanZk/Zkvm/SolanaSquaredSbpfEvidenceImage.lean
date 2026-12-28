-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! The same 18-word image is named in the chain and in a deployed record.
For the latter the caller substitutes zero for its first four words. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

def imageAtSpec (images j : Word) : Word := images + (j <<< 3) + j

def ProgramLogged (sponge : SpongeRel) (image : List Word) : Prop :=
  ∀ s ∈ framedStates "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (image.drop (4 * i)).take 4)) ++
      [(8, [image.getD 16 0#64]), (8, [image.getD 17 0#64])]),
    s.length = 25 ∧ sponge (s ++ p12List s)

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem bwp_imageAt {images j : Wire} (hi : images.id < n) (hj : j.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (imageAt images j)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = imageAtSpec (V images.id) (V j.id)) := by
  unfold imageAt imageAtSpec
  refine (SemBWP.of_semWP (wp_shlW hj)).step fun off _ _ _ ⟨_, ho, _, vo⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) ho)).step fun p _ _ _ ⟨_, hp, _, vp⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW hp (by omega))).weaken fun o _ _ _ ⟨_, h, _, v⟩ => ?_
  exact ⟨by omega, h, by rw [v, vp, vo]; rfl⟩

theorem bwp_programName (hp : MlDsaBook.IsPerm sponge) {image : Words}
    (hi : Below image n) (hlen : 18 ≤ image.length) :
    SemBWP mem sponge CallOk V g gVal n es (programName image)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧
        vs V o = programNameSpec (vs V image) ∧ ProgramLogged sponge (vs V image)) := by
  unfold programName
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hi _ (List.getElem_mem (l := image) (n := 0) (by omega)))
  refine (bwp_framed_logged hp "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (image.drop (4 * i)).take 4)) ++
      [(8, [idx image 16]), (8, [idx image 17])]) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq
        exact take_lt (drop_lt hi _) 4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> intro w hw <;>
          rcases List.mem_singleton.1 hw with rfl <;> exact idx_lt hi hn _)).weaken ?_
  intro o n' _ le ⟨_, bo, lo, vo, log⟩
  have parts :
      ((((List.range 4).map fun i => (32, (image.drop (4 * i)).take 4)) ++
        [(8, [idx image 16]), (8, [idx image 17])]).map fun (p : Part) => (p.1, vs V p.2)) =
      (((List.range 4).map fun i => (32, ((vs V image).drop (4 * i)).take 4)) ++
        [(8, [(vs V image).getD 16 0#64]), (8, [(vs V image).getD 17 0#64])]) := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, vs, List.map_take, List.map_drop]
    · show [(8, [V (idx image 16).id]), (8, [V (idx image 17).id])] = _
      rw [idx_v (V := V) image (i := 16) (by omega), idx_v (V := V) image (i := 17) (by omega)]
  rw [parts] at vo log
  exact ⟨le, bo, lo, vo, log⟩

#assert_std_axioms bwp_imageAt bwp_programName

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
