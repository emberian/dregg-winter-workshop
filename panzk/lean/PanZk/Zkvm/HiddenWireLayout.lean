-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenTiled
import Dsig.Verifier.WiringCover

/-! The logical pack as a WiringCover.Layout. The pack enumerates the
segments in offset order. Offsets and logarithms here count bits. -/

namespace PanZk.Zkvm.HiddenWireLayout
open HiddenPack HiddenTiled HiddenBookSound SolanaSquared.Book
open Dsig.Piop.PointerLink
open Dsig.Verifier.WiringCover (Layout)
set_option autoImplicit false

def inBits (ws : List Nat) (e : Nat × Nat) := (64 * e.2, 6 + ws.getD e.1 0)

def fromWidths (ws : List Nat) : Dsig.Verifier.WiringCover.Layout := ⟨nv ws, (pack ws).map (inBits ws)⟩

theorem ordered_pack (ws : List Nat) : ∀ (ks : List Nat) (n : Nat),
    ((placeAlong ws ks n).map (inBits ws)).Pairwise (fun a b => a.1 + 2^a.2 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | k::ks,n => by
    rw [placeAlong,List.map_cons,List.pairwise_cons]
    refine ⟨?_,ordered_pack ws ks _⟩
    intro b hb
    obtain ⟨⟨j,x⟩,hm,rfl⟩ := List.mem_map.mp hb
    have le := (placeAlong_bounds ws _ _ _ _ hm).1
    simp only [inBits,Nat.pow_add]
    omega

theorem layout_ok (ws : List Nat) : (fromWidths ws).ok := by
  have pair := ordered_pack ws (rustOrder ws) 0
  constructor
  · intro b hb
    obtain ⟨⟨i,x⟩,h,rfl⟩ := List.mem_map.mp hb
    obtain ⟨ha,_,fit⟩ := rust_placement_sound ws
    have hfit := Nat.le_trans (fit i x h) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right 7 _))
    simp only [inBits, fromWidths, nv, Nat.pow_add]
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left _ (ha i x h)),by omega⟩
  · have hs : (fromWidths ws).sorted = (fromWidths ws).segs := by
      apply List.mergeSort_of_pairwise
      exact pair.imp fun h => decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) h)
    rw [hs]
    exact pair

def wireLayout (sh : Shape) (logK : Nat) : Dsig.Verifier.WiringCover.Layout :=
  fromWidths (widths (ordered (plan solanaSquaredStepBook sh) logK (stride 12) sh.spongePresent) [])

theorem wireLayout_ok (sh : Shape) (logK : Nat) :
    (wireLayout sh logK).ok ∧ (wireLayout sh logK).bitVars = (tiledGeom solanaSquaredStepBook sh logK).nv :=
  ⟨layout_ok _,rfl⟩

#assert_std_axioms ordered_pack layout_ok wireLayout_ok
end PanZk.Zkvm.HiddenWireLayout
