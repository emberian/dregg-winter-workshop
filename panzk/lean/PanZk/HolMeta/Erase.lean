import PanZk.HolMeta.Deriv

/-!
Erasing interned identifiers.

The checker's terms carry the identifier the store gave each node. The proof
system and the semantics are about the term without them. `eraseTm` and
`eraseTy` set every identifier to zero, inside provenances too.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

mutual
def eraseTy : HolType → HolType
  | .mk _ k => .mk 0 (eraseTyKind k)

def eraseTyKind : TyKind → TyKind
  | .var n => .var n
  | .op name prov args => .op name (eraseTyProv prov) (eraseTyList args)

def eraseTyProv : TyProv → TyProv
  | .undef => .undef
  | .def pred vars => .def (eraseTm pred) vars

def eraseTyList : List HolType → List HolType
  | [] => []
  | t :: ts => eraseTy t :: eraseTyList ts

def eraseCProv : CProv → CProv
  | .undef => .undef
  | .def rhs => .def (eraseTm rhs)
  | .abs name prov => .abs name (eraseTyProv prov)
  | .rep name prov => .rep name (eraseTyProv prov)

def eraseTm : Term → Term
  | .mk _ k => .mk 0 (eraseTKind k)

def eraseTKind : TKind → TKind
  | .const name prov ty => .const name (eraseCProv prov) (eraseTy ty)
  | .fvar name ty => .fvar name (eraseTy ty)
  | .bvar i ty => .bvar i (eraseTy ty)
  | .app f a ty => .app (eraseTm f) (eraseTm a) (eraseTy ty)
  | .abs bty body ty => .abs (eraseTy bty) (eraseTm body) (eraseTy ty)
end

theorem eraseTy_arrow (i : Nat) (a b : HolType) :
    eraseTy (.mk i (.op arrowName .undef [a, b])) = arrowAt 0 (eraseTy a) (eraseTy b) := by
  simp [eraseTy, eraseTyKind, eraseTyProv, eraseTyList, arrowAt]

theorem eraseTy_bool (i : Nat) :
    eraseTy (.mk i (.op boolName .undef [])) = boolAt 0 := by
  simp [eraseTy, eraseTyKind, eraseTyProv, eraseTyList, boolAt]

/-- A well-typed erased term has the erasure of the type its node records. -/
theorem wt_erase_typeOf {Γ : List HolType} {t : Term} {τ : HolType}
    (w : Wt Γ (eraseTm t) τ) : τ = eraseTy t.typeOf := by
  match t, w with
  | .mk _ (.const _ _ _), w => simp only [eraseTm, eraseTKind] at w; cases w; rfl
  | .mk _ (.fvar _ _), w => simp only [eraseTm, eraseTKind] at w; cases w; rfl
  | .mk _ (.bvar _ _), w => simp only [eraseTm, eraseTKind] at w; cases w; rfl
  | .mk _ (.app _ _ _), w => simp only [eraseTm, eraseTKind] at w; cases w; rfl
  | .mk _ (.abs _ _ ty), w =>
    simp only [eraseTm, eraseTKind] at w
    generalize hty : eraseTy ty = ety at w
    cases w
    exact hty.symm

end PanZk.HolMeta
