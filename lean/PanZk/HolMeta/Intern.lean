import PanZk.OpenTheory.Check

/-!
Identity of interned terms.

The checker treats equal ids as alpha-equality. That reading is sound only
when a store never holds two different terms with one id. `internTm` and
`internTy` are the only constructors, and each fresh id is `tmCount`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

def tmImage (s : Store) (t : Term) : Prop :=
  ∃ key, s.tms.get? key = some t

def tyImage (s : Store) (t : HolType) : Prop :=
  ∃ key, s.tys.get? key = some t

structure InternInv (s : Store) : Prop where
  tmLt : ∀ t, tmImage s t → t.id < s.tmCount
  tmKeyOk : ∀ key t, s.tms.get? key = some t → tmKey t.kind = key
  tmUniq : ∀ t₁ t₂, tmImage s t₁ → tmImage s t₂ → t₁.id = t₂.id → t₁ = t₂
  tyLt : ∀ t, tyImage s t → t.id < s.tyCount
  tyKeyOk : ∀ key t, s.tys.get? key = some t → tyKey t.kind = key
  tyUniq : ∀ t₁ t₂, tyImage s t₁ → tyImage s t₂ → t₁.id = t₂.id → t₁ = t₂

theorem internTm_step (kind : TKind) (s : Store) :
    internTm kind s =
      let key := tmKey kind
      match s.tms.get? key with
      | some found => .ok found s
      | none =>
        let tm := Term.mk s.tmCount kind
        .ok tm { s with tmCount := s.tmCount + 1, tms := s.tms.insert key tm } :=
  rfl

theorem internTy_step (kind : TyKind) (s : Store) :
    internTy kind s =
      let key := tyKey kind
      match s.tys.get? key with
      | some found => .ok found s
      | none =>
        let ty := HolType.mk s.tyCount kind
        .ok ty { s with tyCount := s.tyCount + 1, tys := s.tys.insert key ty } :=
  rfl

end PanZk.HolMeta
