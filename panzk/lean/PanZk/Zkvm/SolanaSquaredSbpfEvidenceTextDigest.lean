-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextSpec
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes

/-! Calling region 30 in the general sBPF evidence book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- The caller initializes all 25 state words and the half-cell flag to
zero, places the suffix according to the byte length, and opens both records. -/
theorem bwp_digestOf (_hp : MlDsaBook.IsPerm sponge)
    (ht : Provides CallOk 30 28 (TextOk mem sponge)) (gT : gVal = true)
    {inbox : W .mask} {p len : Wire} (hi : inbox.id < n) (hp : p.id < n) (hl : len.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (digestOf inbox p len)
      (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ o.2.Lt n' ∧
        DigestOk mem sponge (V inbox.id) (V p.id) (V len.id) (o.1.v V) (o.2.v V)) := by
  unfold digestOf k
  bstep z vz
  bstep u vu
  refine (bwp_byteShl (by omega) (by omega)).step ?_
  intro one _ _ _ ⟨_, bo, vo⟩
  bstep rid vrid
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain rfl := (List.mem_replicate.mp hw).2
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)
  intro ptr _ _ _ ⟨_, bp, call, _⟩
  have hc := ht _ (call gT) rfl vrid (by simp)
  dsimp only at hc
  have eone : V one.id = textOne (V len.id).toNat := by rw [vo, vu]; rfl
  have hr := hc (List.replicate 25 0#64) 0#64 (V inbox.id) (by simp) (by
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, vz, eone]
    rfl)
  refine (bwp_consReadW (p := ptr.toConsPtr) bp).step ?_
  intro ⟨a,b⟩ _ _ _ ⟨_, ba, bb, hrp, _⟩
  obtain ⟨va, vb⟩ := hrp gT
  dsimp only [W.toConsPtr] at ba bb va vb ⊢
  refine (readD_bwp ba).step ?_
  intro da _ _ _ ⟨_, bda, vda⟩
  refine (readD_bwp (by omega)).step ?_
  intro db _ _ _ ⟨_, bdb, vdb⟩
  refine .pure fun _ _ _ => ⟨by omega, bda.mono (by omega), bdb, ?_⟩
  dsimp only
  rw [vda gT, vdb gT, va, vb]
  exact hr

#assert_std_axioms bwp_digestOf

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
