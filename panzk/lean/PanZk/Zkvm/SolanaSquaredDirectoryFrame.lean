-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! The account shared by names, collections and credentials. Each program
opens the same four blocks, in the same order. Configuration is immutable.
The ledger's program key also binds it as the four terms. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryFrame

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

structure Frame where
  directory : Dg
  studio : Dg
  doors : Dg
  config : Dg

def Frame.blocks (f : Frame) := [f.directory, f.studio, f.doors, f.config]
def Frame.commit (f : Frame) (H : Comp) := chain H f.blocks
def Frame.AskedIn (f : Frame) (H : Comp) (Q : Asked) := ChainIn H Q Dg.zero f.blocks

def commitM (directory studio doors config : DW) : SemM DW := do
  let z ← constW 0#64
  chainM ⟨z,z,z,z⟩ [directory, studio, doors, config]

variable {H : Comp} {Q : Asked}

/-- The opening used by a second program is the one left by the first. -/
theorem unique (nb : ¬ Book.Broken H Q) {f g : Frame} (hf : f.AskedIn H Q)
    (hg : g.AskedIn H Q) (same : f.commit H = g.commit H) : f = g := by
  have e := chain_eq nb hf hg same
  cases f
  cases g
  simpa [Frame.blocks] using e

theorem commitM_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) {d s a c : DW}
    (hd : d.Lt n) (hs' : s.Lt n) (ha : a.Lt n) (hc : c.Lt n) :
    let f : Frame := ⟨d.v V, s.v V, a.v V, c.v V⟩
    SemBWP mem sponge CallOk V g true n es (commitM d s a c) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = f.commit H ∧ f.AskedIn H Q) := by
  unfold commitM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n₁ _ l₁ ⟨_, bz, _, hz⟩
  refine (chainM_bwp hs [d,s,a,c] (x := ⟨z,z,z,z⟩) ⟨bz,bz,bz,bz⟩ ?_).weaken ?_
  · intro y h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hd.mono l₁
    · exact hs'.mono l₁
    · exact ha.mono l₁
    · exact hc.mono l₁
  intro o m _ _ ⟨l, ho, h⟩
  have zero : DW.v V ⟨z,z,z,z⟩ = Dg.zero := Dg.ext hz hz hz hz
  have p := h rfl
  rw [zero] at p
  exact ⟨Nat.le_trans l₁ l, ho, p⟩

#assert_std_axioms unique commitM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryFrame
