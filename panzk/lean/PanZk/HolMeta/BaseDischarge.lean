import PanZk.HolMeta.PanSemArticleBridge
import PanZk.Tactics.HolMetaTac

/-!
# The base-helper fields of `PanSemArticleModel` from HOL4 theorems

Seven fields of `PanSemArticleModel M` are equations about `M.const` alone (they do not mention
the representation `rep`): `pairCase_ok`, `uncurry_ok`, `optCase_none`, `optCase_some`,
`let_ok`, `cond_true` and `cond_false`. Here each is derived from

* `StdBase M`: the HOL base constants (`T`, `F`, `/\`, `!`, `=`, …) read standardly, and
* the truth in `M` of the HOL4 theorem that states it:

| field                         | HOL4 theorem (theory)          | statement                                          |
|-------------------------------|--------------------------------|----------------------------------------------------|
| `pairCase_ok`                 | `pair_CASE_def` (`pair`)       | `∀x y f. pair_CASE (x,y) f = f x y`                |
| `uncurry_ok`                  | `UNCURRY_DEF` (`pair`)         | `∀f x y. UNCURRY f (x,y) = f x y`                  |
| `optCase_none`, `optCase_some`| `option_case_def` (`option`)   | `(∀v f. option_CASE NONE v f = v) ∧ ∀x v f. option_CASE (SOME x) v f = f x` |
| `let_ok`                      | `LET_DEF` (`bool`)             | `LET = (λf x. f x)`                                |
| `cond_true`, `cond_false`     | `COND_CLAUSES` (`bool`)        | `∀t1 t2. (COND T t1 t2 = t1) ∧ (COND F t1 t2 = t2)` |

`BaseExports M` collects the five statements at every type instance; `baseExports_of_poly`
obtains it from the polymorphic statements (type variables `A`, `B`, `C`) holding in every
reindexing `M.reindex σ`, which is the form in which article soundness delivers an exported
theorem over a class of models closed under reindexing (`deriv_sound`, `MClass`). So a model
built from checked articles discharges these seven fields from `StdBase` and the articles'
exports instead of assuming them. That the five terms below are, up to the erasure the article
checker performs, the conclusions exported by `articles/pancake/{pair,option,combin}.ot.art.xz` is
checked by running the article checker, not by this file.
-/

namespace PanZk.HolMeta.BaseDischarge

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.BaseTerms PanZk.HolMeta.PanSemArticleBridge
open PanZk.Tactics.HolMetaTac

/-- `∀x:α. body`. -/
def allT (α : HolType) (body : Term) : Term :=
  ap (cn allName (ar (ar α bo) bo)) (lm α body (ar α bo)) bo

/-- `P ∧ Q`. -/
def andT (P Q : Term) : Term :=
  ap (ap (cn andName (ar bo (ar bo bo))) P (ar bo bo)) Q bo

/-- `(x, y)` with `x`, `y` given. -/
def pairT (a b : HolType) (x y : Term) : Term :=
  ap (ap (cn nPair (ar a (ar b (tPair a b)))) x (ar b (tPair a b))) y (tPair a b)

/-- `∀x y f. pair_CASE (x,y) f = f x y`. -/
def pairCaseThm (a b c : HolType) : Term :=
  let f := bv 0 (ar a (ar b c))
  let y := bv 1 b
  let x := bv 2 a
  allT a (allT b (allT (ar a (ar b c)) (semEqTerm
    (ap (ap (cn nPairCase (ar (tPair a b) (ar (ar a (ar b c)) c))) (pairT a b x y)
      (ar (ar a (ar b c)) c)) f c)
    (ap (ap f x (ar b c)) y c) c)))

/-- `∀f x y. UNCURRY f (x,y) = f x y`. -/
def uncurryThm (a b c : HolType) : Term :=
  let f := bv 2 (ar a (ar b c))
  let x := bv 1 a
  let y := bv 0 b
  allT (ar a (ar b c)) (allT a (allT b (semEqTerm
    (ap (ap (cn nUncurry (ar (ar a (ar b c)) (ar (tPair a b) c))) f (ar (tPair a b) c))
      (pairT a b x y) c)
    (ap (ap f x (ar b c)) y c) c)))

/-- `option_CASE` at `a`, `b`. -/
def optCaseC (a b : HolType) : Term := cn nOptCase (ar (tOpt a) (ar b (ar (ar a b) b)))

/-- `option_CASE o v f`. -/
def optCaseT (a b : HolType) (o v f : Term) : Term :=
  ap (ap (ap (optCaseC a b) o (ar b (ar (ar a b) b))) v (ar (ar a b) b)) f b

/-- `(∀v f. option_CASE NONE v f = v) ∧ ∀x v f. option_CASE (SOME x) v f = f x`. -/
def optionCaseThm (a b : HolType) : Term :=
  andT
    (allT b (allT (ar a b) (semEqTerm
      (optCaseT a b (cn nNone (tOpt a)) (bv 1 b) (bv 0 (ar a b))) (bv 1 b) b)))
    (allT a (allT b (allT (ar a b) (semEqTerm
      (optCaseT a b (ap (cn nSome (ar a (tOpt a))) (bv 2 a) (tOpt a)) (bv 1 b) (bv 0 (ar a b)))
      (ap (bv 0 (ar a b)) (bv 2 a) b) b))))

/-- `LET = (λf x. f x)`. -/
def letThm (a b : HolType) : Term :=
  semEqTerm (cn nLet (ar (ar a b) (ar a b)))
    (lm (ar a b) (lm a (ap (bv 1 (ar a b)) (bv 0 a) b) (ar a b)) (ar (ar a b) (ar a b)))
    (ar (ar a b) (ar a b))

/-- `COND P t e`. -/
def condT (a : HolType) (P t e : Term) : Term :=
  ap (ap (ap (cn nCond (ar bo (ar a (ar a a)))) P (ar a (ar a a))) t (ar a a)) e a

/-- `∀t1 t2. (COND T t1 t2 = t1) ∧ (COND F t1 t2 = t2)`. -/
def condThm (a : HolType) : Term :=
  allT a (allT a (andT
    (semEqTerm (condT a (cn PanZk.HolMeta.tName bo) (bv 1 a) (bv 0 a)) (bv 1 a) a)
    (semEqTerm (condT a (cn PanZk.HolMeta.fName bo) (bv 1 a) (bv 0 a)) (bv 0 a) a)))

def wtPairCase (a b c : HolType) : Wt [] (pairCaseThm a b c) bo := by
  derive_hol_wt [pairCaseThm, allT, pairT]

def wtUncurry (a b c : HolType) : Wt [] (uncurryThm a b c) bo := by
  derive_hol_wt [uncurryThm, allT, pairT]

def wtOptionCase (a b : HolType) : Wt [] (optionCaseThm a b) bo := by
  derive_hol_wt [optionCaseThm, andT, allT, optCaseT, optCaseC]

def wtLet (a b : HolType) : Wt [] (letThm a b) bo := by
  derive_hol_wt [letThm]

def wtCond (a : HolType) : Wt [] (condThm a) bo := by
  derive_hol_wt [condThm, andT, allT, condT]

/-- The five HOL4 statements hold in `M` at every type instance. -/
structure BaseExports (M : Model) : Prop where
  pairCase : ∀ a b c, Holds M (pairCaseThm a b c)
  uncurry : ∀ a b c, Holds M (uncurryThm a b c)
  optionCase : ∀ a b, Holds M (optionCaseThm a b)
  letDef : ∀ a b, Holds M (letThm a b)
  condClauses : ∀ a, Holds M (condThm a)

section
variable {M : Model} (hS : StdBase M) (hX : BaseExports M)
include hS hX

theorem pairCase_ok_of : ∀ a b c (x : semTy M.var M.op a) (y : semTy M.var M.op b)
    (f : semTy M.var M.op a → semTy M.var M.op b → semTy M.var M.op c),
    (M.const nPairCase .undef (ar (tPair a b) (ar (ar a (ar b c)) c)))
      (M.const nPair .undef (ar a (ar b (tPair a b))) x y) f = f x y := by
  intro a b c
  have h := (holds_of_wt M (wtPairCase a b c)).mp (hX.pairCase a b c)
  revert h
  hol_std_denote hS [wtPairCase]
  intro h
  exact h

theorem uncurry_ok_of : ∀ a b c (x : semTy M.var M.op a) (y : semTy M.var M.op b)
    (f : semTy M.var M.op a → semTy M.var M.op b → semTy M.var M.op c),
    (M.const nUncurry .undef (ar (ar a (ar b c)) (ar (tPair a b) c))) f
      (M.const nPair .undef (ar a (ar b (tPair a b))) x y) = f x y := by
  intro a b c x y f
  have h := (holds_of_wt M (wtUncurry a b c)).mp (hX.uncurry a b c)
  revert h
  hol_std_denote hS [wtUncurry]
  intro h
  exact h f x y

theorem optCase_none_of : ∀ a b (n : semTy M.var M.op b)
    (s : semTy M.var M.op a → semTy M.var M.op b),
    (M.const nOptCase .undef (ar (tOpt a) (ar b (ar (ar a b) b))))
      (M.const nNone .undef (tOpt a)) n s = n := by
  intro a b
  have h := (holds_of_wt M (wtOptionCase a b)).mp (hX.optionCase a b)
  revert h
  hol_std_denote hS [wtOptionCase]
  intro h
  exact h.1

theorem optCase_some_of : ∀ a b (x : semTy M.var M.op a) (n : semTy M.var M.op b)
    (s : semTy M.var M.op a → semTy M.var M.op b),
    (M.const nOptCase .undef (ar (tOpt a) (ar b (ar (ar a b) b))))
      (M.const nSome .undef (ar a (tOpt a)) x) n s = s x := by
  intro a b
  have h := (holds_of_wt M (wtOptionCase a b)).mp (hX.optionCase a b)
  revert h
  hol_std_denote hS [wtOptionCase]
  intro h
  exact h.2

theorem let_ok_of : ∀ a b (f : semTy M.var M.op a → semTy M.var M.op b)
    (x : semTy M.var M.op a), (M.const nLet .undef (ar (ar a b) (ar a b))) f x = f x := by
  intro a b f x
  have h := (holds_of_wt M (wtLet a b)).mp (hX.letDef a b)
  revert h
  hol_std_denote hS [wtLet]
  intro h
  rw [h]

theorem cond_true_of : ∀ a (P : Prop) (t e : semTy M.var M.op a), P →
    (M.const nCond .undef (ar bo (ar a (ar a a)))) P t e = t := by
  intro a P t e hP
  have hPT : P = True := propext ⟨fun _ => trivial, fun _ => hP⟩
  subst hPT
  have h := (holds_of_wt M (wtCond a)).mp (hX.condClauses a)
  revert h
  hol_std_denote hS [wtCond]
  intro h
  exact (h t e).1

theorem cond_false_of : ∀ a (P : Prop) (t e : semTy M.var M.op a), ¬ P →
    (M.const nCond .undef (ar bo (ar a (ar a a)))) P t e = e := by
  intro a P t e hP
  have hPF : P = False := propext ⟨hP, False.elim⟩
  subst hPF
  have h := (holds_of_wt M (wtCond a)).mp (hX.condClauses a)
  revert h
  hol_std_denote hS [wtCond]
  intro h
  exact (h t e).2

/-- The seven base-helper fields of a `PanSemArticleModel`, filled from `StdBase` and the HOL4
statements: a model needs every other field, and these seven come for free. -/
def withBaseExports (A : PanSemArticleModel M) : PanSemArticleModel M :=
  { A with
    pairCase_ok := pairCase_ok_of hS hX
    uncurry_ok := uncurry_ok_of hS hX
    optCase_none := optCase_none_of hS hX
    optCase_some := optCase_some_of hS hX
    let_ok := let_ok_of hS hX
    cond_true := cond_true_of hS hX
    cond_false := cond_false_of hS hX }

end

/-!
## From the polymorphic statements
-/

def pA : HolType := tv "A"
def pB : HolType := tv "B"
def pC : HolType := tv "C"

/-- The type substitution sending `A`, `B`, `C` to `a`, `b`, `c`. -/
def abcSubst (a b c : HolType) : String → HolType := fun s =>
  if s = "A" then a else if s = "B" then b else if s = "C" then c else tv s

/-- If the five polymorphic statements hold in every reindexing of `M` (as article soundness
gives them over a class closed under reindexing), they hold at every type instance. -/
theorem baseExports_of_poly {M : Model}
    (hP : ∀ σ, Holds (M.reindex σ) (pairCaseThm pA pB pC) ∧
      Holds (M.reindex σ) (uncurryThm pA pB pC) ∧ Holds (M.reindex σ) (optionCaseThm pA pB) ∧
      Holds (M.reindex σ) (letThm pA pB) ∧ Holds (M.reindex σ) (condThm pA)) :
    BaseExports M where
  pairCase a b c := by
    have h := (holds_instTy M (abcSubst a b c) (wtPairCase pA pB pC)).mpr (hP _).1
    simpa [pairCaseThm, allT, pairT, tmTySubst, tySubst, tySubstList, abcSubst, pA, pB, pC,
      tv, ar, bo, cn, ap, lm, bv, semEqTerm, arrowAt, boolAt, tPair, tyOp0] using h
  uncurry a b c := by
    have h := (holds_instTy M (abcSubst a b c) (wtUncurry pA pB pC)).mpr (hP _).2.1
    simpa [uncurryThm, allT, pairT, tmTySubst, tySubst, tySubstList, abcSubst, pA, pB, pC,
      tv, ar, bo, cn, ap, lm, bv, semEqTerm, arrowAt, boolAt, tPair, tyOp0] using h
  optionCase a b := by
    have h := (holds_instTy M (abcSubst a b a) (wtOptionCase pA pB)).mpr (hP _).2.2.1
    simpa [optionCaseThm, andT, allT, optCaseT, optCaseC, tmTySubst, tySubst, tySubstList,
      abcSubst, pA, pB, tv, ar, bo, cn, ap, lm, bv, semEqTerm, arrowAt, boolAt, tOpt, tyOp0]
      using h
  letDef a b := by
    have h := (holds_instTy M (abcSubst a b a) (wtLet pA pB)).mpr (hP _).2.2.2.1
    simpa [letThm, tmTySubst, tySubst, tySubstList, abcSubst, pA, pB, tv, ar, bo, cn, ap, lm,
      bv, semEqTerm, arrowAt, boolAt] using h
  condClauses a := by
    have h := (holds_instTy M (abcSubst a a a) (wtCond pA)).mpr (hP _).2.2.2.2
    simpa [condThm, andT, allT, condT, tmTySubst, tySubst, tySubstList, abcSubst, pA, tv, ar,
      bo, cn, ap, lm, bv, semEqTerm, arrowAt, boolAt] using h

end PanZk.HolMeta.BaseDischarge
