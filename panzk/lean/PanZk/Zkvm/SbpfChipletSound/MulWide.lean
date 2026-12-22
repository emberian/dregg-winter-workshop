-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common

/-!
# `PanZk.Zkvm.SbpfChipletSound.MulWide`: the rule of the 64 by 64 to 128 bit product

`wp_mulLoHiW`: the two words `mulLoHiW` returns are the halves of the product of the operands as
natural numbers. The multiply and divide families use it.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

theorem wp_mulLoHiW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (mulLoHiW a b) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧ es'.log = es.log ∧
      V out.1.id = V a.id * V b.id ∧
      V out.2.id = BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat / 2 ^ 64)) := ⟨by
  intro hlen _ _ hAg _
  let es' := estep es (.mul a.id b.id)
  change Agree V es' at hAg
  have hlen' : es'.vals.length = n + 2 := by simp [es', estep, ESt.pushAll, hlen]
  have old : ∀ i < n, V i = es.v i := fun i hi => by
    rw [hAg i (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  have hlo : V n = BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat) := by
    rw [hAg n (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  have hhi : V (n + 1) = BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat / 2 ^ 64) := by
    rw [hAg (n + 1) (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + 1 - es.vals.length = 1 by omega]; rfl
  have hmul : BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat) = V a.id * V b.id := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
  rw [← old _ ha, ← old _ hb] at hlo hhi
  exact ⟨by show n < n + 2; omega, by show n < n + 2; omega, by show n + 1 < n + 2; omega, rfl,
    hlo.trans hmul, hhi⟩⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.wp_mulLoHiW
