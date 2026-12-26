-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.MlDsaBook.Rules

/-! # Reading a guardian hash from consecutive cells of the permutation output -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word DW w64)

set_option autoImplicit false

/-- The first four words at a sponge's output address, including when that address is odd. -/
theorem readSpongeD_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readSpongeD p) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V =
        ⟨wd mem (V p.id) 0, wd mem (V p.id) 1, wd mem (V p.id) 2, wd mem (V p.id) 3⟩)) := by
  unfold readSpongeD
  mstep a ha
  mstep q hq
  mstep b hb
  refine .pure fun _ _ _ => ⟨by omega, ⟨by widx, by widx, by widx, by widx⟩, fun ht => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := ha ht
  obtain ⟨hb₁, hb₂⟩ := hb ht
  simp only [DW.v, ha₁, ha₂, hb₁, hb₂, W.toConsPtr, hq]
  simp [wd, w64]

#assert_std_axioms readSpongeD_bwp

end PanZk.Zkvm.WalletBook
