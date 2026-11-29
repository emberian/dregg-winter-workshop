import PanZk.HolMeta.TypeDef

/-!
An injective serialization of terms into names.

A name is a list of strings, so a term is written as a list of tokens:
a tag for each constructor, a number in unary, a list of strings behind its
length. The code is prefix-free, which is how it is shown injective. A free
variable's name is shorter than the serialization of any term it occurs in,
so a name made from a term's serialization does not occur in that term.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

def serNat : Nat → List String
  | 0 => ["z"]
  | n + 1 => "s" :: serNat n

def serStrs (l : List String) : List String := serNat l.length ++ l

mutual
def serTy : HolType → List String
  | .mk i k => serNat i ++ serTyKind k

def serTyKind : TyKind → List String
  | .var n => ["v", n]
  | .op name prov args => "o" :: (serStrs name.comps ++ (serTyProv prov ++ serTyList args))

def serTyProv : TyProv → List String
  | .undef => ["u"]
  | .def pred vars => "d" :: (serTm pred ++ serStrs vars)

def serTyList : List HolType → List String
  | [] => ["n"]
  | t :: ts => "c" :: (serTy t ++ serTyList ts)

def serCProv : CProv → List String
  | .undef => ["u"]
  | .def rhs => "d" :: serTm rhs
  | .abs name prov => "a" :: (serStrs name.comps ++ serTyProv prov)
  | .rep name prov => "r" :: (serStrs name.comps ++ serTyProv prov)

def serTm : Term → List String
  | .mk i k => serNat i ++ serTKind k

def serTKind : TKind → List String
  | .const name prov ty => "k" :: (serStrs name.comps ++ (serCProv prov ++ serTy ty))
  | .fvar name ty => "f" :: (serStrs name.comps ++ serTy ty)
  | .bvar i ty => "b" :: (serNat i ++ serTy ty)
  | .app f a ty => "a" :: (serTm f ++ (serTm a ++ serTy ty))
  | .abs bty body ty => "l" :: (serTy bty ++ (serTm body ++ serTy ty))
end

theorem serNat_pre : (n m : Nat) → (r r' : List String) →
    serNat n ++ r = serNat m ++ r' → n = m ∧ r = r'
  | 0, 0, _, _, h => by simpa [serNat] using h
  | 0, _ + 1, _, _, h => by simp [serNat] at h
  | _ + 1, 0, _, _, h => by simp [serNat] at h
  | n + 1, m + 1, r, r', h => by
    simp only [serNat, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h₁, h₂⟩ := serNat_pre n m r r' h
    exact ⟨by rw [h₁], h₂⟩

theorem serStrs_pre (l l' r r' : List String) (h : serStrs l ++ r = serStrs l' ++ r') :
    l = l' ∧ r = r' := by
  simp only [serStrs, List.append_assoc] at h
  obtain ⟨hlen, h⟩ := serNat_pre _ _ _ _ h
  exact List.append_inj h hlen

theorem ser_pre : ∀ N : Nat,
    (∀ x y : Term, sizeOf x ≤ N → ∀ r r', serTm x ++ r = serTm y ++ r' → x = y ∧ r = r') ∧
    (∀ x y : HolType, sizeOf x ≤ N → ∀ r r', serTy x ++ r = serTy y ++ r' → x = y ∧ r = r') ∧
    (∀ x y : TyProv, sizeOf x ≤ N → ∀ r r',
      serTyProv x ++ r = serTyProv y ++ r' → x = y ∧ r = r') ∧
    (∀ x y : CProv, sizeOf x ≤ N → ∀ r r',
      serCProv x ++ r = serCProv y ++ r' → x = y ∧ r = r') ∧
    (∀ x y : List HolType, sizeOf x ≤ N → ∀ r r',
      serTyList x ++ r = serTyList y ++ r' → x = y ∧ r = r') := by
  intro N
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x _ h
      cases x
      simp at h
    · intro x _ h
      cases x
      simp at h
    · intro x _ h
      cases x <;> simp at h
    · intro x _ h
      cases x <;> simp at h
    · intro x _ h
      cases x <;> simp at h
  | succ N ih =>
    obtain ⟨ihTm, ihTy, ihTP, ihCP, ihL⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hsz r r' h
      obtain ⟨i, k⟩ := x
      obtain ⟨j, k'⟩ := y
      simp only [serTm, List.append_assoc] at h
      replace h := serNat_pre _ _ _ _ h
      obtain ⟨hij, h⟩ := h
      subst hij
      cases k <;> cases k' <;>
        simp only [serTKind, List.cons_append, List.append_assoc, List.cons.injEq,
          String.reduceEq, false_and, true_and] at h
      · rename_i n p ty n' p' ty'
        simp only [Term.mk.sizeOf_spec, TKind.const.sizeOf_spec] at hsz
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihCP p p' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        replace h := ihTy ty ty' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        obtain ⟨c⟩ := n
        obtain ⟨c'⟩ := n'
        simp only at h₁
        subst h₁ h₂ h₃
        exact ⟨rfl, h⟩
      · rename_i n ty n' ty'
        simp only [Term.mk.sizeOf_spec, TKind.fvar.sizeOf_spec] at hsz
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTy ty ty' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        obtain ⟨c⟩ := n
        obtain ⟨c'⟩ := n'
        simp only at h₁
        subst h₁ h₃
        exact ⟨rfl, h⟩
      · rename_i n ty n' ty'
        simp only [Term.mk.sizeOf_spec, TKind.bvar.sizeOf_spec] at hsz
        replace h := serNat_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTy ty ty' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        subst h₁ h₃
        exact ⟨rfl, h⟩
      · rename_i f a ty f' a' ty'
        simp only [Term.mk.sizeOf_spec, TKind.app.sizeOf_spec] at hsz
        replace h := ihTm f f' (by omega) _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTm a a' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        replace h := ihTy ty ty' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        subst h₁ h₂ h₃
        exact ⟨rfl, h⟩
      · rename_i bty body ty bty' body' ty'
        simp only [Term.mk.sizeOf_spec, TKind.abs.sizeOf_spec] at hsz
        replace h := ihTy bty bty' (by omega) _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTm body body' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        replace h := ihTy ty ty' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        subst h₁ h₂ h₃
        exact ⟨rfl, h⟩
    · intro x y hsz r r' h
      obtain ⟨i, k⟩ := x
      obtain ⟨j, k'⟩ := y
      simp only [serTy, List.append_assoc] at h
      replace h := serNat_pre _ _ _ _ h
      obtain ⟨hij, h⟩ := h
      subst hij
      cases k <;> cases k' <;>
        simp only [serTyKind, List.cons_append, List.append_assoc, List.cons.injEq,
          String.reduceEq, false_and, true_and, List.nil_append] at h
      · obtain ⟨h₁, h⟩ := h
        subst h₁
        exact ⟨rfl, h⟩
      · rename_i n p as n' p' as'
        simp only [HolType.mk.sizeOf_spec, TyKind.op.sizeOf_spec] at hsz
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTP p p' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        replace h := ihL as as' (by omega) _ _ h
        obtain ⟨h₃, h⟩ := h
        obtain ⟨c⟩ := n
        obtain ⟨c'⟩ := n'
        simp only at h₁
        subst h₁ h₂ h₃
        exact ⟨rfl, h⟩
    · intro x y hsz r r' h
      cases x <;> cases y <;>
        simp only [serTyProv, List.cons_append, List.append_assoc, List.cons.injEq,
          String.reduceEq, false_and, true_and, List.nil_append] at h
      · exact ⟨rfl, h⟩
      · rename_i p vs p' vs'
        simp only [TyProv.def.sizeOf_spec] at hsz
        replace h := ihTm p p' (by omega) _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₂, h⟩ := h
        subst h₁ h₂
        exact ⟨rfl, h⟩
    · intro x y hsz r r' h
      cases x <;> cases y <;>
        simp only [serCProv, List.cons_append, List.append_assoc, List.cons.injEq,
          String.reduceEq, false_and, true_and, List.nil_append] at h
      · exact ⟨rfl, h⟩
      · rename_i p p'
        simp only [CProv.def.sizeOf_spec] at hsz
        replace h := ihTm p p' (by omega) _ _ h
        obtain ⟨h₁, h⟩ := h
        subst h₁
        exact ⟨rfl, h⟩
      · rename_i n p n' p'
        simp only [CProv.abs.sizeOf_spec] at hsz
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTP p p' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        obtain ⟨c⟩ := n
        obtain ⟨c'⟩ := n'
        simp only at h₁
        subst h₁ h₂
        exact ⟨rfl, h⟩
      · rename_i n p n' p'
        simp only [CProv.rep.sizeOf_spec] at hsz
        replace h := serStrs_pre _ _ _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihTP p p' (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        obtain ⟨c⟩ := n
        obtain ⟨c'⟩ := n'
        simp only at h₁
        subst h₁ h₂
        exact ⟨rfl, h⟩
    · intro x y hsz r r' h
      cases x <;> cases y <;>
        simp only [serTyList, List.cons_append, List.append_assoc, List.cons.injEq,
          String.reduceEq, false_and, true_and, List.nil_append] at h
      · exact ⟨rfl, h⟩
      · rename_i a as b bs
        simp only [List.cons.sizeOf_spec] at hsz
        replace h := ihTy a b (by omega) _ _ h
        obtain ⟨h₁, h⟩ := h
        replace h := ihL as bs (by omega) _ _ h
        obtain ⟨h₂, h⟩ := h
        subst h₁ h₂
        exact ⟨rfl, h⟩

/-- The serialization of terms is injective. -/
theorem serTm_inj {x y : Term} (h : serTm x = serTm y) : x = y :=
  ((ser_pre (sizeOf x)).1 x y (Nat.le_refl _) [] [] (by simpa using h)).1

theorem serStrs_length (l : List String) : l.length < (serStrs l).length := by
  simp only [serStrs, List.length_append]
  cases l.length <;> simp [serNat] <;> omega

/-- A free variable's name is shorter than the serialization of a term it
occurs in. -/
theorem fvName_lt : (t : Term) → (L : Nat) → (serTm t).length ≤ L →
    leafAll (fun _ _ _ => True) (fun n _ => n.comps.length < L) (fun _ => True) t
  | .mk _ (.const _ _ _), _, _ => trivial
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk i (.fvar n ty), L, h => by
    have := serStrs_length n.comps
    simp only [serTm, serTKind, List.length_append, List.length_cons] at h
    simp only [leafAll]
    omega
  | .mk i (.app f a ty), L, h => by
    simp only [serTm, serTKind, List.length_append, List.length_cons] at h
    exact ⟨fvName_lt f L (by omega), fvName_lt a L (by omega)⟩
  | .mk i (.abs bty body ty), L, h => by
    simp only [serTm, serTKind, List.length_append, List.length_cons] at h
    exact ⟨trivial, fvName_lt body L (by omega)⟩

end PanZk.HolMeta
