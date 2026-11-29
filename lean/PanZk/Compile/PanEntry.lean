import PanZk.Compile.ProcRecognize
import PanZk.Pancake.CompileProof

/-! # The entry function of a panLang program, as a procedure body

`panEntry code start bound` translates the panLang program `code` to crepLang with the verified
`compileToCrep`, takes the translated function `start`, and reads its body as a `Proc.Stmt`
with every loop bounded by `bound`. It succeeds when `start` has no parameters and its
translated body uses only the constructors of the compiled fragment.

`res_rel_return` says what `compile_prog_correct` tells about a panLang run whose translation
returns the word `w`: the panLang run returned a value whose first word is `w`, or one that is
not a single word and then `w` is `0`. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake
open PanZk.Pancake.Compile

set_option autoImplicit false

theorem Stmt.fits_ofCrep (bound k : Nat) (hk : k ≤ bound) :
    ∀ (p : Crep.Prog) (f : Stmt), Stmt.ofCrep bound p = some f → f.Fits k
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
    cases ha : Stmt.ofCrep bound a <;> cases hb : Stmt.ofCrep bound b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.fits_ofCrep bound k hk a _ ha, Stmt.fits_ofCrep bound k hk b _ hb⟩
  | .If c t e, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : Stmt.ofCrep bound t <;>
      cases he : Stmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.fits_ofCrep bound k hk t _ ht, Stmt.fits_ofCrep bound k hk e _ he⟩
  | .While c b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb : Stmt.ofCrep bound b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨hk, Stmt.fits_ofCrep bound k hk b _ hb⟩
  | .Dec v e b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases he : FExp.ofCrep e <;> cases hb : Stmt.ofCrep bound b <;> rw [he, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    have hbody := Stmt.fits_ofCrep bound k hk b _ hb
    exact hbody
  | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .ShMem _ _ _, _, h => by
    simp [Stmt.ofCrep] at h

/-- The translated entry function's body, when `start` has no parameters. -/
def panEntryProg (code : List (Name × Pan.Function)) (start : Name) : Option Crep.Prog :=
  match lookup start (compileToCrep code) with
  | some fn => if fn.params = [] then some fn.body else none
  | none => none

/-- The entry function's body as a procedure body. -/
def panEntry (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) : Option Stmt :=
  (panEntryProg code start).bind (Stmt.ofCrep bound)

theorem panEntry_code {code : List (Name × Pan.Function)} {start : Name} {bound : Nat}
    {body : Stmt} (h : panEntry code start bound = some body) :
    lookup start (compileToCrep code) = some ⟨[], body.toCrep⟩ := by
  unfold panEntry panEntryProg at h
  cases hl : lookup start (compileToCrep code) with
  | none => rw [hl] at h; cases h
  | some fn =>
    rw [hl] at h
    by_cases hp : fn.params = []
    · simp only [hp, ↓reduceIte, Option.bind_some] at h
      have e := Stmt.toCrep_ofCrep bound fn.body body h
      cases fn
      simp only at hp e
      rw [hp, e]
    · simp [hp] at h

theorem panEntry_fits {code : List (Name × Pan.Function)} {start : Name} {bound k : Nat}
    {body : Stmt} (h : panEntry code start bound = some body) (hk : k ≤ bound) : body.Fits k := by
  unfold panEntry at h
  cases hp : panEntryProg code start with
  | none => rw [hp] at h; cases h
  | some prog =>
    rw [hp, Option.bind_some] at h
    exact Stmt.fits_ofCrep bound k hk prog body h

theorem panEntry_boundsWord {code : List (Name × Pan.Function)} {start : Name} {bound : Nat}
    {body : Stmt} (h : panEntry code start bound = some body) (hb : bound < 2 ^ 64) :
    body.BoundsWord := by
  unfold panEntry at h
  cases hp : panEntryProg code start with
  | none => rw [hp] at h; cases h
  | some prog =>
    rw [hp, Option.bind_some] at h
    exact Stmt.boundsWord_ofCrep bound hb prog body h

/-- A panLang result related to a crepLang `Return` of the word `w`. -/
theorem res_rel_return {ctxt : Context} {t t1 : CrepState} {s1 : PanState}
    {res : Option PanResult} {w : Word}
    (h : res_rel ctxt t s1 t1 res (some (.Return (.Word w)))) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word w) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ w = 0)) := by
  match res, h with
  | none, h => exact absurd h.1 (by simp)
  | some .Error, h => exact h.elim
  | some .TimeOut, h => cases h
  | some .Break, h => exact absurd h.1 (by simp)
  | some .Continue, h => exact absurd h.1 (by simp)
  | some (.FinalFFI _), h => cases h
  | some (.Exception eid v), h =>
    simp only [res_rel] at h
    split at h
    · exact h.elim
    · exact absurd h.1 (by simp)
  | some (.Return v), h =>
    refine ⟨v, rfl, ?_⟩
    obtain ⟨h0, h1, h2⟩ := h
    by_cases hs1 : Pan.sizeOfShape (Pan.shapeOf v) = 1
    · left
      have e := h1 hs1
      cases hh : (Pan.flatten v).head? with
      | none => rw [hh] at e; cases e
      | some x =>
        rw [hh] at e
        simp only [Option.map_some, Option.some.injEq, CrepResult.Return.injEq] at e
        rw [e]
    · right
      refine ⟨hs1, ?_⟩
      rcases Nat.lt_or_ge (Pan.sizeOfShape (Pan.shapeOf v)) 1 with hlt | hge
      · have e := h0 (by omega)
        simp only [Option.some.injEq, CrepResult.Return.injEq, WordLab.Word.injEq] at e
        exact e
      · have e := (h2 (by omega)).1
        simp only [Option.some.injEq, CrepResult.Return.injEq, WordLab.Word.injEq] at e
        exact e

end PanZk.Compile.Proc
