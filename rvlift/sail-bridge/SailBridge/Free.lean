import Sail

/-!
# Laws of lean-sail's free monad of effects

lean-sail (v10) gives `Sail.ArchSem.FreeM` a `Monad` instance and no laws. A model's action is a
tree of effect nodes; its early-return layer `PreSailME` is the same tree over effects that may
also be an early result (`.error e`), entered through a lift and left through
`PreSailME.run`. These are the laws that let a normaliser push the run and the lift through
binds and conditionals until an interpreter meets each effect node: associativity of
`FreeM.bind`, binds of conditionals, the lift as a monad morphism, and `PreSailME.run` of a
lifted action followed by a continuation. They depend on no model.
-/

namespace RvLift.SailBridge.Free

open Sail.ArchSem

section
variable {Eff : Type} [Effect.{0, 0} Eff] {α β γ : Type}

theorem bind_assoc (x : FreeM Eff α) (f : α → FreeM Eff β) (g : β → FreeM Eff γ) :
    FreeM.bind (FreeM.bind x f) g = FreeM.bind x fun a => FreeM.bind (f a) g := by
  induction x with
  | pure a => rfl
  | impure c k ih => simp only [FreeM.bind, ih]

theorem bind_pure (x : FreeM Eff α) : FreeM.bind x FreeM.pure = x := by
  induction x with
  | pure a => rfl
  | impure c k ih => simp only [FreeM.bind, ih]

theorem bind_ite (P : Prop) [Decidable P] (a b : FreeM Eff α) (k : α → FreeM Eff β) :
    FreeM.bind (if P then a else b) k = if P then FreeM.bind a k else FreeM.bind b k := by
  split <;> rfl

end

section
variable [Arch] {ue ε α β : Type}

/-- The lift of a model action into the early-return layer. -/
abbrev lift (m : PreSailM ue α) : PreSailME ue ε α :=
  PreSail.instMonadLiftPreSailMPreSailME.lift m

theorem lift_pure (a : α) : (lift (FreeM.pure a : PreSailM ue α) : PreSailME ue ε α) = FreeM.pure a := rfl

theorem lift_bind (m : PreSailM ue α) (f : α → PreSailM ue β) :
    (lift (FreeM.bind m f) : PreSailME ue ε β) = FreeM.bind (lift m) fun a => lift (f a) := by
  induction m with
  | pure a => rfl
  | impure c k ih =>
    simp only [FreeM.bind, lift, PreSail.instMonadLiftPreSailMPreSailME.lift] at ih ⊢
    simp only [ih]

theorem lift_ite (P : Prop) [Decidable P] (a b : PreSailM ue α) :
    (lift (if P then a else b) : PreSailME ue ε α) = if P then lift a else lift b := by
  split <;> rfl

/-- **Leaving the early-return layer after a lifted action** runs the action, then the
continuation's early-return run. -/
theorem run_bind_lift (m : PreSailM ue α) (k : α → PreSailME ue β β) :
    PreSail.PreSailME.run (FreeM.bind (lift m) k) = FreeM.bind m fun a => PreSail.PreSailME.run (k a) := by
  induction m with
  | pure a => rfl
  | impure c cont ih =>
    simp only [FreeM.bind, lift, PreSail.instMonadLiftPreSailMPreSailME.lift,
      PreSail.PreSailME.run] at ih ⊢
    simp only [ih]

theorem run_ite (P : Prop) [Decidable P] (a b : PreSailME ue α α) :
    PreSail.PreSailME.run (if P then a else b) =
      if P then PreSail.PreSailME.run a else PreSail.PreSailME.run b := by
  split <;> rfl

theorem run_pure (a : α) : PreSail.PreSailME.run (FreeM.pure a : PreSailME ue α α) = FreeM.pure a := rfl

/-- An early result ends the run with it. -/
theorem run_throw_bind (e : α) (k : β → PreSailME ue α α) :
    PreSail.PreSailME.run (FreeM.bind (PreSail.PreSailME.throw e) k) = FreeM.pure e := rfl

end

end RvLift.SailBridge.Free
