/-!
# Shared Non-Deprecated Conditional Rewrite Helpers for Lean `v4.36.0`
-/

namespace Spec.Prelude

set_option autoImplicit false

theorem dite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = a h := by
  split
  · rfl
  · next hnp => exact absurd h hnp

theorem dite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = b h := by
  split
  · next hp => exact absurd hp h
  · rfl

theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  split
  · rfl
  · next hnp => exact absurd h hnp

theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

end Spec.Prelude
