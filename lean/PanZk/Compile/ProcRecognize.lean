import PanZk.Compile.Proc
import PanZk.Compile.Recognize

/-! # Recognising procedure bodies in crepLang

`Proc.Stmt.ofCrep` reads a crepLang program as a procedure body when it uses only the
constructors of `Proc.Stmt`, giving every loop the bound `bound`. It is inverse to `toCrep`, so a
theorem about `(Proc.Stmt.ofCrep bound prog).toCrep` is a theorem about `prog`. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake

set_option autoImplicit false

def Stmt.ofCrep (bound : Nat) : Crep.Prog → Option Stmt
  | .Skip => some .skip
  | .Assign i e => (FExp.ofCrep e).map (.assign i)
  | .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v')
    | _, _ => none
  | .Seq a b =>
    match Stmt.ofCrep bound a, Stmt.ofCrep bound b with
    | some a', some b' => some (.seq a' b')
    | _, _ => none
  | .If c t e =>
    match FExp.ofCrep c, Stmt.ofCrep bound t, Stmt.ofCrep bound e with
    | some c', some t', some e' => some (.ite c' t' e')
    | _, _, _ => none
  | .While c b =>
    match FExp.ofCrep c, Stmt.ofCrep bound b with
    | some c', some b' => some (.while bound c' b')
    | _, _ => none
  | .Dec v e b =>
    match FExp.ofCrep e, Stmt.ofCrep bound b with
    | some e', some b' => some (.dec v e' b')
    | _, _ => none
  | .Return e => (FExp.ofCrep e).map .ret
  | .Break => some .brk
  | .Continue => some .cont
  | .Tick => some .tick
  | _ => none

theorem Stmt.toCrep_ofCrep (bound : Nat) :
    ∀ (p : Crep.Prog) (f : Stmt), Stmt.ofCrep bound p = some f → f.toCrep = p
  | .Skip, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Break, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Continue, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Tick, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Assign i e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Return e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Store a v, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep v _ hv]
  | .Seq a b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : Stmt.ofCrep bound a <;> cases hb : Stmt.ofCrep bound b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, Stmt.toCrep_ofCrep bound a _ ha, Stmt.toCrep_ofCrep bound b _ hb]
  | .If c t e, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : Stmt.ofCrep bound t <;>
      cases he : Stmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep c _ hc, Stmt.toCrep_ofCrep bound t _ ht,
      Stmt.toCrep_ofCrep bound e _ he]
  | .While c b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb : Stmt.ofCrep bound b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep c _ hc, Stmt.toCrep_ofCrep bound b _ hb]
  | .Dec v e b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases he : FExp.ofCrep e <;> cases hb : Stmt.ofCrep bound b <;> rw [he, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e _ he, Stmt.toCrep_ofCrep bound b _ hb]
  | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .ShMem _ _ _, _, h => by
    simp [Stmt.ofCrep] at h

/-- A recognised body with a word bound has word loop bounds. -/
def Stmt.BoundsWord : Stmt → Prop
  | .skip | .assign _ _ | .store _ _ | .ret _ | .brk | .cont | .tick => True
  | .seq a b => a.BoundsWord ∧ b.BoundsWord
  | .ite _ t e => t.BoundsWord ∧ e.BoundsWord
  | .while n _ b => n < 2 ^ 64 ∧ b.BoundsWord
  | .dec _ _ b => b.BoundsWord

theorem Stmt.boundsWord_ofCrep (bound : Nat) (hb : bound < 2 ^ 64) :
    ∀ (p : Crep.Prog) (f : Stmt), Stmt.ofCrep bound p = some f → f.BoundsWord
  | .Skip, f, h | .Break, f, h | .Continue, f, h | .Tick, f, h => by
    simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; trivial
  | .Assign i e, f, h | .Return e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', _, rfl⟩ := h
    trivial
  | .Store a v, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; trivial
  | .Seq a b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : Stmt.ofCrep bound a <;> cases hb' : Stmt.ofCrep bound b <;> rw [ha, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.boundsWord_ofCrep bound hb a _ ha, Stmt.boundsWord_ofCrep bound hb b _ hb'⟩
  | .If c t e, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : Stmt.ofCrep bound t <;>
      cases he : Stmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.boundsWord_ofCrep bound hb t _ ht, Stmt.boundsWord_ofCrep bound hb e _ he⟩
  | .While c b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb' : Stmt.ofCrep bound b <;> rw [hc, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨hb, Stmt.boundsWord_ofCrep bound hb b _ hb'⟩
  | .Dec v e b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases he : FExp.ofCrep e <;> cases hb' : Stmt.ofCrep bound b <;> rw [he, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    have hbody := Stmt.boundsWord_ofCrep bound hb b _ hb'
    exact hbody
  | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .ShMem _ _ _, _, h => by
    simp [Stmt.ofCrep] at h

end PanZk.Compile.Proc
