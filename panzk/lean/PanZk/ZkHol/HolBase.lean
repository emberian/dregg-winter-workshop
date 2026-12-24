-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolTheoryToLean
import PanZk.ZkHol.HolBaseEnv
import PanZk.HolMeta.BaseModel

/-!
# HOL4's first theories in the Lean kernel

`base` reads the constants of HOL4's `bool` as Lean's connectives (`!` at a type is `fun P => ∀ x, P x`, `==>` is `fun p q => p → q`, and `@` is the
choice function of `HolBaseEnv.givenEnv` at the type and an element of it), and `num`, `ind`, `one`, `itself`, products, sums and options with their constants as the
types of `HolDataSrc`. `base_holds`: under these meanings each of the `axioms` has a proof term in every environment with the declarations of `baseEnv`.

The axioms are the thirteen of `bool` and what the articles `bool` to `option` of `articles/pancake/ORDER` state without proof about a type or constant that they do not
define. Everything else that those articles take is a definition `c = t`, and `over_holds` has these too, whatever they define. So
`hol4_to_lean`: a theorem that HOL4 derives from its base and from definitions is a theorem of that kernel, with the definitions unfolded.
-/

namespace PanZk.ZkHol.HolBase

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.HolMeta.BaseTerms
open PanZk.ZkLean
open PanZk.ZkHol.HolToLean
open PanZk.ZkHol.HolBaseEnv

set_option autoImplicit false

/-! ## The types and constants -/

def hol4 (thy c : String) : OTName := ⟨["HOL4", thy, c]⟩
def selName : OTName := hol4 "min" "@"

def op (n : OTName) (as : List HolType) : HolType := .mk 0 (.op n .undef as)
def ind : HolType := op (hol4 "min" "ind") []
def num : HolType := op (hol4 "num" "num") []
def one : HolType := op (hol4 "one" "one") []
def itself (a : HolType) : HolType := op (hol4 "bool" "itself") [a]
def prod (a b : HolType) : HolType := op (hol4 "pair" "prod") [a, b]
def sum (a b : HolType) : HolType := op (hol4 "sum" "sum") [a, b]
def option (a : HolType) : HolType := op (hol4 "option" "option") [a]

/-- The type operators, each with a constant that gives an element of it. -/
def baseOps : List (OpDef × Expr) :=
  [(⟨hol4 "min" "ind", 0, .const iN []⟩, .const iZero []), (⟨hol4 "num" "num", 0, .const iN []⟩, .const iZero []),
    (⟨hol4 "one" "one", 0, .const (iData 15) []⟩, .const (iData 16) []), (⟨hol4 "bool" "itself", 1, .const (iData 10) []⟩, .const (iData 13) []),
    (⟨hol4 "pair" "prod", 2, .const (iData 19) []⟩, .const (iData 20) []), (⟨hol4 "sum" "sum", 2, .const (iData 28) []⟩, .const (iData 29) []),
    (⟨hol4 "option" "option", 1, .const (iData 42) []⟩, .const (iData 45) [])]

/-- The constants of `bool` and their meanings. -/
def boolConsts : List ConstDef :=
  [{ name := tName, gty := bo, e := .const iT [] },
    { name := fName, gty := bo, e := .const iF [] },
    { name := notName, gty := ar bo bo, e := .const iNot [] },
    { name := impName, gty := ar bo (ar bo bo), e := .const iImp [] },
    { name := andName, gty := ar bo (ar bo bo), e := .const iAnd [] },
    { name := orName, gty := ar bo (ar bo bo), e := .const iOr [] },
    { name := allName, gty := ar (ar (tv "A") bo) bo, vs := ["A"], e := .const iAll [] },
    { name := exName, gty := ar (ar (tv "A") bo) bo, vs := ["A"], e := .const iEx [] },
    { name := selName, gty := ar (ar (tv "A") bo) (tv "A"), vs := ["A"], ws := ["A"], e := .const iCh [] }]

/-- The declaration `i` of `HolDataSrc` as a constant. -/
def dataConst (n : OTName) (i : Nat) (vs : List String) (gty : HolType) (ws : List String := []) : ConstDef :=
  { name := n, gty := gty, vs := vs, ws := ws, e := .const (iData i) [] }

/-- Those of the data types, and four with definitions that an axiom about a data type mentions. -/
def dataConsts : List ConstDef :=
  let a := tv "A"
  let b := tv "B"
  let c := tv "C"
  [dataConst (hol4 "bool" "?!") 0 ["A"] (ar (ar a bo) bo), dataConst (hol4 "combin" "o") 1 ["A", "B", "C"] (ar (ar c b) (ar (ar a c) (ar a b))),
    dataConst (hol4 "bool" "ONE_ONE") 2 ["A", "B"] (ar (ar a b) bo), dataConst (hol4 "bool" "ONTO") 3 ["A", "B"] (ar (ar a b) bo),
    dataConst (hol4 "bool" "abs_itself") 11 ["A"] (ar (ar a bo) (itself a)), dataConst (hol4 "bool" "rep_itself") 12 ["A"] (ar (itself a) (ar a bo)),
    { name := hol4 "num" "0", gty := num, e := .const iZero [] }, { name := hol4 "num" "SUC", gty := ar num num, e := .const iSuc [] },
    dataConst (hol4 "pair" ",") 22 ["A", "B"] (ar a (ar b (prod a b))),
    dataConst (hol4 "pair" "FST") 23 ["A", "B"] (ar (prod a b) a) ["A"], dataConst (hol4 "pair" "SND") 24 ["A", "B"] (ar (prod a b) b) ["B"],
    dataConst (hol4 "sum" "INL") 32 ["A", "B"] (ar a (sum a b)), dataConst (hol4 "sum" "INR") 33 ["A", "B"] (ar b (sum a b)),
    dataConst (hol4 "sum" "ISL") 34 ["A", "B"] (ar (sum a b) bo), dataConst (hol4 "sum" "ISR") 35 ["A", "B"] (ar (sum a b) bo),
    dataConst (hol4 "sum" "OUTL") 36 ["A", "B"] (ar (sum a b) a) ["A"], dataConst (hol4 "sum" "OUTR") 37 ["A", "B"] (ar (sum a b) b) ["B"],
    dataConst (hol4 "option" "NONE") 45 ["A"] (option a), dataConst (hol4 "option" "SOME") 46 ["A"] (ar a (option a)),
    dataConst (hol4 "option" "IS_SOME") 47 ["A"] (ar (option a) bo), dataConst (hol4 "option" "IS_NONE") 48 ["A"] (ar (option a) bo),
    dataConst (hol4 "option" "OPTION_MAP") 50 ["A", "B"] (ar (ar a b) (ar (option a) (option b)))]

/-- HOL4's base. -/
def base : Theory := { ops := baseOps.map (·.1), consts := boolConsts ++ dataConsts }

/-- The base with definitions. -/
def baseWith (ds : List HolDef) : Theory := { base with defs := ds }

/-- `T` declares what `baseEnv` does. -/
def Extends (T : TCtx) : Prop := ∀ c ci, baseEnv.find? c = some ci → T.env.find? c = some ci

variable {T : TCtx}

theorem baseKit_ok (hT : Extends T) : baseKit.Ok T := by
  refine constKit_ok (ke := .thm (.bvar 0)) (kr := .thm (.bvar 0)) (km := .thm (.bvar 0)) (kc := .thm (.bvar 0)) (kx := .thm (.bvar 0))
    (kp := .thm (.bvar 0)) (hT _ _ ?_) (hT _ _ ?_) (hT _ _ ?_) (hT _ _ ?_) (hT _ _ ?_) (hT _ _ ?_) <;> decide +kernel

/-! ## The axioms, as HOL terms -/

section Terms

def eqT (α : HolType) (x y : Term) : Term := ap (ap (cn ⟨["="]⟩ (ar α (ar α bo))) x (ar α bo)) y bo
def allT (α : HolType) (p : Term) : Term := ap (cn allName (ar (ar α bo) bo)) (lm α p (ar α bo)) bo
def exT (α : HolType) (p : Term) : Term := ap (cn exName (ar (ar α bo) bo)) (lm α p (ar α bo)) bo
def notT (p : Term) : Term := ap (cn notName (ar bo bo)) p bo
def bin (n : OTName) (p q : Term) : Term := ap (ap (cn n (ar bo (ar bo bo))) p (ar bo bo)) q bo
def andT : Term → Term → Term := bin andName
def orT : Term → Term → Term := bin orName
def impT : Term → Term → Term := bin impName
def tT : Term := cn tName bo
def fT : Term := cn fName bo

end Terms

/-- What the articles take about `num`, `ind`, `one`, `itself`, products, sums and options, in the order of the theorems of `HolDataSrc`. The four at `dx22` define constants
that others of these mention. -/
def dataAxioms : List Term :=
  let a := tv "A"
  let b := tv "B"
  let c := tv "C"
  let p := prod a b
  let s := sum a b
  let o := option a
  let suc := fun x => ap (cn (hol4 "num" "SUC") (ar num num)) x num
  let zero := cn (hol4 "num" "0") num
  let pair := fun x y => ap (ap (cn (hol4 "pair" ",") (ar a (ar b p))) x (ar b p)) y p
  let inl := fun x => ap (cn (hol4 "sum" "INL") (ar a s)) x s
  let inr := fun x => ap (cn (hol4 "sum" "INR") (ar b s)) x s
  let none := cn (hol4 "option" "NONE") o
  let some := fun x => ap (cn (hol4 "option" "SOME") (ar a o)) x o
  let test := fun (thy n : String) (t : HolType) x => ap (cn (hol4 thy n) (ar t bo)) x bo
  let app := fun f x (t : HolType) => ap f x t
  let comp := fun (h : Term) (x : HolType) (inj : String) =>
    ap (ap (cn (hol4 "combin" "o") (ar (ar s c) (ar (ar x s) (ar x c)))) h (ar (ar x s) (ar x c))) (cn (hol4 "sum" inj) (ar x s)) (ar x c)
  let inj := fun (x : HolType) (z : HolType) (f : Term) => allT x (allT x (impT (eqT z (app f (bv 1 x) z) (app f (bv 0 x) z)) (eqT x (bv 1 x) (bv 0 x))))
  let ab := ar a b
  let pr := ar a bo
  let var := fun (n : String) (t : HolType) => fv ⟨[n]⟩ t
  let absI := fun x => ap (cn (hol4 "bool" "abs_itself") (ar pr (itself a))) x (itself a)
  let repI := fun x => ap (cn (hol4 "bool" "rep_itself") (ar (itself a) pr)) x pr
  [exT (ar ind ind) (andT (test "bool" "ONE_ONE" (ar ind ind) (bv 0 (ar ind ind))) (notT (test "bool" "ONTO" (ar ind ind) (bv 0 (ar ind ind))))),
    allT num (notT (eqT num (suc (bv 0 num)) zero)),
    allT num (allT num (impT (eqT num (suc (bv 1 num)) (suc (bv 0 num))) (eqT num (bv 1 num) (bv 0 num)))),
    allT (ar num bo) (impT (andT (app (bv 0 (ar num bo)) zero bo) (allT num (impT (app (bv 1 (ar num bo)) (bv 0 num) bo)
      (app (bv 1 (ar num bo)) (suc (bv 0 num)) bo)))) (allT num (app (bv 1 (ar num bo)) (bv 0 num) bo))),
    allT a (allT b (eqT a (ap (lm b (bv 2 a) (ar b a)) (bv 0 b) a) (bv 1 a))),
    allT p (exT a (exT b (eqT p (bv 2 p) (pair (bv 1 a) (bv 0 b))))),
    eqT bo (eqT p (pair (var "x" a) (var "y" b)) (pair (var "a" a) (var "b" b))) (andT (eqT a (var "x" a) (var "a" a)) (eqT b (var "y" b) (var "b" b))),
    allT p (eqT p (pair (ap (cn (hol4 "pair" "FST") (ar p a)) (bv 0 p) a) (ap (cn (hol4 "pair" "SND") (ar p b)) (bv 0 p) b)) (bv 0 p)),
    allT (ar a c) (allT (ar b c) (ap (cn (hol4 "bool" "?!") (ar (ar (ar s c) bo) bo)) (lm (ar s c)
      (andT (eqT (ar a c) (comp (bv 0 (ar s c)) a "INL") (bv 2 (ar a c))) (eqT (ar b c) (comp (bv 0 (ar s c)) b "INR") (bv 1 (ar b c)))) (ar (ar s c) bo)) bo)),
    andT (allT a (eqT bo (test "sum" "ISL" s (inl (bv 0 a))) tT)) (allT b (eqT bo (test "sum" "ISL" s (inr (bv 0 b))) fT)),
    allT a (eqT a (ap (cn (hol4 "sum" "OUTL") (ar s a)) (inl (bv 0 a)) a) (bv 0 a)),
    andT (allT b (eqT bo (test "sum" "ISR" s (inr (bv 0 b))) tT)) (allT a (eqT bo (test "sum" "ISR" s (inl (bv 0 a))) fT)),
    allT b (eqT b (ap (cn (hol4 "sum" "OUTR") (ar s b)) (inr (bv 0 b)) b) (bv 0 b)),
    eqT bo (eqT s (inl (var "x" a)) (inl (var "y" a))) (eqT a (var "x" a) (var "y" a)),
    eqT bo (eqT s (inr (var "x" b)) (inr (var "y" b))) (eqT b (var "x" b) (var "y" b)),
    allT (ar a one) (allT (ar a one) (eqT (ar a one) (bv 1 (ar a one)) (bv 0 (ar a one)))),
    allT b (allT ab (exT (ar o b) (andT (eqT b (app (bv 0 (ar o b)) none b) (bv 2 b))
      (allT a (eqT b (app (bv 1 (ar o b)) (some (bv 0 a)) b) (app (bv 2 ab) (bv 0 a) b)))))),
    allT o (orT (eqT o (bv 0 o) none) (exT a (eqT o (bv 1 o) (some (bv 0 a))))),
    (let q := option b
     let map := fun f x => ap (ap (cn (hol4 "option" "OPTION_MAP") (ar ab (ar o q))) f (ar o q)) x q
     andT (allT ab (allT a (eqT q (map (bv 1 ab) (some (bv 0 a))) (ap (cn (hol4 "option" "SOME") (ar b q)) (app (bv 1 ab) (bv 0 a) b) q))))
      (allT ab (eqT q (map (bv 0 ab) none) (cn (hol4 "option" "NONE") q)))),
    andT (allT a (eqT bo (test "option" "IS_SOME" o (some (bv 0 a))) tT)) (eqT bo (test "option" "IS_SOME" o none) fT),
    andT (allT a (eqT bo (test "option" "IS_NONE" o (some (bv 0 a))) fT)) (eqT bo (test "option" "IS_NONE" o none) tT),
    allT (ar o bo) (impT (andT (app (bv 0 (ar o bo)) none bo) (allT a (app (bv 1 (ar o bo)) (some (bv 0 a)) bo)))
      (allT o (app (bv 1 (ar o bo)) (bv 0 o) bo))),
    eqT (ar pr bo) (cn (hol4 "bool" "?!") (ar pr bo)) (lm pr (andT (ap (cn exName (ar pr bo)) (bv 0 pr) bo)
      (allT a (allT a (impT (andT (app (bv 2 pr) (bv 1 a) bo) (app (bv 2 pr) (bv 0 a) bo)) (eqT a (bv 1 a) (bv 0 a)))))) (ar pr bo)),
    eqT (ar (ar c b) (ar (ar a c) ab)) (cn (hol4 "combin" "o") (ar (ar c b) (ar (ar a c) ab)))
      (lm (ar c b) (lm (ar a c) (lm a (app (bv 2 (ar c b)) (app (bv 1 (ar a c)) (bv 0 a) c) b) ab) (ar (ar a c) ab)) (ar (ar c b) (ar (ar a c) ab))),
    eqT (ar ab bo) (cn (hol4 "bool" "ONE_ONE") (ar ab bo)) (lm ab (inj a b (bv 2 ab)) (ar ab bo)),
    eqT (ar ab bo) (cn (hol4 "bool" "ONTO") (ar ab bo)) (lm ab (allT b (exT a (eqT b (bv 1 b) (app (bv 2 ab) (bv 0 a) b)))) (ar ab bo)),
    eqT (ar (itself a) (itself a)) (lm (itself a) (absI (repI (bv 0 (itself a)))) (ar (itself a) (itself a)))
      (lm (itself a) (bv 0 (itself a)) (ar (itself a) (itself a))),
    eqT (ar pr bo) (lm pr (eqT pr (repI (absI (bv 0 pr))) (bv 0 pr)) (ar pr bo))
      (lm pr (ap (lm pr (eqT pr (bv 0 pr) (lm a tT pr)) (ar pr bo)) (bv 0 pr) bo) (ar pr bo))]

/-- HOL4's base: what the articles from `bool` to `option` take without proof, beside definitions. -/
def axioms : List Term := BoolDefs.axioms ++ dataAxioms

/-! ## The translation of each name -/

theorem tr_bo (V : Val) : trTy V bo = propE := trTy_bool V 0
theorem tr_ar (V : Val) (α β : HolType) : trTy V (ar α β) = .forallE (trTy V α) (trTy V β) := trTy_arrow V 0 α β
theorem tr_tv (V : Val) (s : String) : trTy V (tv s) = V.tv s := rfl

theorem tc_eq (V : Val) (α : HolType) :
    trConst baseKit V ⟨["="]⟩ .undef (ar α (ar α bo)) = .app (.const 1 []) (trTy V α) := by
  simp [trConst, eqHead?, eqDom?, ar, arrowAt, bo, boolAt, eqName, baseKit, constKit]

theorem base_ok : base.Ok where
  noEq d hd := by
    have : (base.consts.all fun d => decide (d.name ≠ eqName)) = true := by decide +kernel
    exact .inl (by simpa using List.all_eq_true.mp this d hd)
  defEq := by simp [base]
  defOk := by simp [base]

/-- `α`, `β` and `γ` for the type variables of a constant. -/
def at3 (α β γ : HolType) : String → HolType := fun s => if s = "A" then α else if s = "B" then β else γ

/-- `V` reads the type operators of the base as its list says. -/
def OpsBase (V : Val) : Prop := ∀ o ∈ base.ops, V.op o.name .undef o.arity = o.e

/-- And the constants. -/
structure AgreesBase (V : Val) (wit : HolType → Expr) : Prop where
  ops : OpsBase V
  consts : ∀ d ∈ base.consts, ∀ σ, V.cn d.name d.prov (tySubst σ d.gty) = d.at V wit σ

theorem _root_.PanZk.ZkHol.HolToLean.Agrees.base {ds : List HolDef} {V : Val} {wit : HolType → Expr} (a : Agrees baseKit (baseWith ds) V wit) :
    AgreesBase V wit := ⟨a.ops, a.consts⟩

section
variable {V : Val} (a : OpsBase V)
include a

theorem op_def (i : Nat) (h : i < base.ops.length) : V.op base.ops[i].name .undef base.ops[i].arity = base.ops[i].e := a _ (List.getElem_mem h)

theorem tr_ind : trTy V ind = .const iN [] := op_def a 0 (by decide)
theorem tr_num : trTy V num = .const iN [] := op_def a 1 (by decide)
theorem tr_one : trTy V one = .const (iData 15) [] := op_def a 2 (by decide)
theorem tr_itself (α : HolType) : trTy V (itself α) = .app (.const (iData 10) []) (trTy V α) := congrArg (Expr.app · _) (op_def a 3 (by decide))
theorem tr_prod (α β : HolType) : trTy V (prod α β) = .app (.app (.const (iData 19) []) (trTy V α)) (trTy V β) :=
  congrArg (fun e => Expr.app (.app e _) _) (op_def a 4 (by decide))
theorem tr_sum (α β : HolType) : trTy V (sum α β) = .app (.app (.const (iData 28) []) (trTy V α)) (trTy V β) :=
  congrArg (fun e => Expr.app (.app e _) _) (op_def a 5 (by decide))
theorem tr_option (α : HolType) : trTy V (option α) = .app (.const (iData 42) []) (trTy V α) := congrArg (Expr.app · _) (op_def a 6 (by decide))

end

section
variable {V : Val} {wit : HolType → Expr} (a : AgreesBase V wit)
include a

/-- The constant `i` of the list, at the instance `σ`. -/
theorem tc_def (i : Nat) (h : i < base.consts.length) (σ : String → HolType) :
    trConst baseKit V base.consts[i].name base.consts[i].prov (tySubst σ base.consts[i].gty) = base.consts[i].at V wit σ :=
  (trConst_def base_ok (List.getElem_mem h) V _).trans (a.consts _ (List.getElem_mem h) σ)

theorem tc_T : trConst baseKit V ⟨["HOL4", "bool", "T"]⟩ .undef (bo) =
    .const iT [] := tc_def a 0 (by decide) (at3 bo bo bo)
theorem tc_F : trConst baseKit V ⟨["HOL4", "bool", "F"]⟩ .undef (bo) =
    .const iF [] := tc_def a 1 (by decide) (at3 bo bo bo)
theorem tc_not : trConst baseKit V ⟨["HOL4", "bool", "~"]⟩ .undef (ar bo bo) =
    .const iNot [] := tc_def a 2 (by decide) (at3 bo bo bo)
theorem tc_imp : trConst baseKit V ⟨["HOL4", "min", "==>"]⟩ .undef (ar bo (ar bo bo)) =
    .const iImp [] := tc_def a 3 (by decide) (at3 bo bo bo)
theorem tc_and : trConst baseKit V ⟨["HOL4", "bool", "/\\"]⟩ .undef (ar bo (ar bo bo)) =
    .const iAnd [] := tc_def a 4 (by decide) (at3 bo bo bo)
theorem tc_or : trConst baseKit V ⟨["HOL4", "bool", "\\/"]⟩ .undef (ar bo (ar bo bo)) =
    .const iOr [] := tc_def a 5 (by decide) (at3 bo bo bo)
theorem tc_all (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "!"]⟩ .undef (ar (ar α bo) bo) =
    .app (.const iAll []) (trTy V α) := tc_def a 6 (by decide) (at3 α bo bo)
theorem tc_ex (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "?"]⟩ .undef (ar (ar α bo) bo) =
    .app (.const iEx []) (trTy V α) := tc_def a 7 (by decide) (at3 α bo bo)
theorem tc_sel (α : HolType) : trConst baseKit V ⟨["HOL4", "min", "@"]⟩ .undef (ar (ar α bo) α) =
    .app (.app (.const iCh []) (trTy V α)) (wit α) := tc_def a 8 (by decide) (at3 α bo bo)
theorem tc_ex1 (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "?!"]⟩ .undef (ar (ar α bo) bo) =
    .app (.const (iData 0) []) (trTy V α) := tc_def a 9 (by decide) (at3 α bo bo)
theorem tc_o (α β γ : HolType) : trConst baseKit V ⟨["HOL4", "combin", "o"]⟩ .undef (ar (ar γ β) (ar (ar α γ) (ar α β))) =
    .app (.app (.app (.const (iData 1) []) (trTy V α)) (trTy V β)) (trTy V γ) := tc_def a 10 (by decide) (at3 α β γ)
theorem tc_oneOne (α β : HolType) : trConst baseKit V ⟨["HOL4", "bool", "ONE_ONE"]⟩ .undef (ar (ar α β) bo) =
    .app (.app (.const (iData 2) []) (trTy V α)) (trTy V β) := tc_def a 11 (by decide) (at3 α β bo)
theorem tc_onto (α β : HolType) : trConst baseKit V ⟨["HOL4", "bool", "ONTO"]⟩ .undef (ar (ar α β) bo) =
    .app (.app (.const (iData 3) []) (trTy V α)) (trTy V β) := tc_def a 12 (by decide) (at3 α β bo)
theorem tc_absIt (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "abs_itself"]⟩ .undef (ar (ar α bo) (itself α)) =
    .app (.const (iData 11) []) (trTy V α) := tc_def a 13 (by decide) (at3 α bo bo)
theorem tc_repIt (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "rep_itself"]⟩ .undef (ar (itself α) (ar α bo)) =
    .app (.const (iData 12) []) (trTy V α) := tc_def a 14 (by decide) (at3 α bo bo)
theorem tc_zero : trConst baseKit V ⟨["HOL4", "num", "0"]⟩ .undef (num) =
    .const iZero [] := tc_def a 15 (by decide) (at3 bo bo bo)
theorem tc_suc : trConst baseKit V ⟨["HOL4", "num", "SUC"]⟩ .undef (ar num num) =
    .const iSuc [] := tc_def a 16 (by decide) (at3 bo bo bo)
theorem tc_pair (α β : HolType) : trConst baseKit V ⟨["HOL4", "pair", ","]⟩ .undef (ar α (ar β (prod α β))) =
    .app (.app (.const (iData 22) []) (trTy V α)) (trTy V β) := tc_def a 17 (by decide) (at3 α β bo)
theorem tc_fst (α β : HolType) : trConst baseKit V ⟨["HOL4", "pair", "FST"]⟩ .undef (ar (prod α β) α) =
    .app (.app (.app (.const (iData 23) []) (trTy V α)) (trTy V β)) (wit α) := tc_def a 18 (by decide) (at3 α β bo)
theorem tc_snd (α β : HolType) : trConst baseKit V ⟨["HOL4", "pair", "SND"]⟩ .undef (ar (prod α β) β) =
    .app (.app (.app (.const (iData 24) []) (trTy V α)) (trTy V β)) (wit β) := tc_def a 19 (by decide) (at3 α β bo)
theorem tc_inl (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "INL"]⟩ .undef (ar α (sum α β)) =
    .app (.app (.const (iData 32) []) (trTy V α)) (trTy V β) := tc_def a 20 (by decide) (at3 α β bo)
theorem tc_inr (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "INR"]⟩ .undef (ar β (sum α β)) =
    .app (.app (.const (iData 33) []) (trTy V α)) (trTy V β) := tc_def a 21 (by decide) (at3 α β bo)
theorem tc_isl (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "ISL"]⟩ .undef (ar (sum α β) bo) =
    .app (.app (.const (iData 34) []) (trTy V α)) (trTy V β) := tc_def a 22 (by decide) (at3 α β bo)
theorem tc_isr (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "ISR"]⟩ .undef (ar (sum α β) bo) =
    .app (.app (.const (iData 35) []) (trTy V α)) (trTy V β) := tc_def a 23 (by decide) (at3 α β bo)
theorem tc_outl (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "OUTL"]⟩ .undef (ar (sum α β) α) =
    .app (.app (.app (.const (iData 36) []) (trTy V α)) (trTy V β)) (wit α) := tc_def a 24 (by decide) (at3 α β bo)
theorem tc_outr (α β : HolType) : trConst baseKit V ⟨["HOL4", "sum", "OUTR"]⟩ .undef (ar (sum α β) β) =
    .app (.app (.app (.const (iData 37) []) (trTy V α)) (trTy V β)) (wit β) := tc_def a 25 (by decide) (at3 α β bo)
theorem tc_none (α : HolType) : trConst baseKit V ⟨["HOL4", "option", "NONE"]⟩ .undef (option α) =
    .app (.const (iData 45) []) (trTy V α) := tc_def a 26 (by decide) (at3 α bo bo)
theorem tc_some (α : HolType) : trConst baseKit V ⟨["HOL4", "option", "SOME"]⟩ .undef (ar α (option α)) =
    .app (.const (iData 46) []) (trTy V α) := tc_def a 27 (by decide) (at3 α bo bo)
theorem tc_isSome (α : HolType) : trConst baseKit V ⟨["HOL4", "option", "IS_SOME"]⟩ .undef (ar (option α) bo) =
    .app (.const (iData 47) []) (trTy V α) := tc_def a 28 (by decide) (at3 α bo bo)
theorem tc_isNone (α : HolType) : trConst baseKit V ⟨["HOL4", "option", "IS_NONE"]⟩ .undef (ar (option α) bo) =
    .app (.const (iData 48) []) (trTy V α) := tc_def a 29 (by decide) (at3 α bo bo)
theorem tc_map (α β : HolType) : trConst baseKit V ⟨["HOL4", "option", "OPTION_MAP"]⟩ .undef (ar (ar α β) (ar (option α) (option β))) =
    .app (.app (.const (iData 50) []) (trTy V α)) (trTy V β) := tc_def a 30 (by decide) (at3 α β bo)

end

/-! ## The axioms hold -/

/-- Where `baseDecls` has the axiom `i`: after the connectives and four lemmas, and after the data types and their lemmas. -/
def axAt (i : Nat) : Nat := if i < nBool then 12 + i else 12 + dataNames.length + i

/-- The type of the axiom `i`: `Π (A B : Type) (_ : A), stmt` for one of `bool`, and for the others `Π (A B C : Type) (_ : A) (_ : B), stmt`. -/
def axTy (i : Nat) : Expr := (infoOf (baseDecls.getD (axAt i) default)).type

theorem ax_const (hT : Extends T) (i : Nat) (h : i < nBool + nData) (Γ : LCtx) : HasType T Γ (.const (iAx i) []) (axTy i) := by
  have := List.all_eq_true.mp (show ((List.range (nBool + nData)).all fun i => decide (baseEnv.find? (iAx i) = some (infoOf (baseDecls.getD (axAt i) default)) ∧
    (infoOf (baseDecls.getD (axAt i) default)).lparams = [] ∧ (axTy i).instLevels [] [] = axTy i)) = true by decide +kernel) i (List.mem_range.mpr h)
  have := of_decide_eq_true this
  exact const_hasType (hT _ _ this.1) this.2.1 this.2.2 Γ

private theorem cast {Γ : LCtx} {e A B : Expr} (h : HasType T Γ e A) (eq : A = B) : HasType T Γ e B := eq ▸ h

/-- Both sides of an axiom's statement computed: the declared type at its arguments, and the translation of the HOL term. -/
local macro "base_statement" "[" ax:ident,* "]" ag:ident og:ident h:ident* : tactic => do
  let hs ← h.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:ident)
  let xs ← ax.getElems.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:ident)
  `(tactic| simp [$xs,*, hol4, tName, fName, notName, andName, orName, impName, allName, exName, selName, ap, lm, bv, cn, fv, trTm, eqT, allT, exT, notT, bin, andT, orT, impT, tT, fT, tr_ar, tr_bo, tr_tv, tc_eq, tr_ind $og, tr_num $og,
    tr_one $og, tr_itself $og, tr_prod $og, tr_sum $og, tr_option $og, tc_T $ag, tc_F $ag, tc_not $ag, tc_imp $ag, tc_and $ag, tc_or $ag, tc_all $ag, tc_ex $ag, tc_sel $ag, tc_ex1 $ag, tc_o $ag, tc_oneOne $ag, tc_onto $ag, tc_absIt $ag, tc_repIt $ag, tc_zero $ag, tc_suc $ag, tc_pair $ag, tc_fst $ag, tc_snd $ag, tc_inl $ag, tc_inr $ag, tc_isl $ag, tc_isr $ag, tc_outl $ag, tc_outr $ag, tc_none $ag, tc_some $ag, tc_isSome $ag, tc_isNone $ag, tc_map $ag, Expr.instAt, Expr.liftLoose, propE, $hs,*])

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

section
variable (hT : Extends T) {V : Val} {b : Nat} {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ) (w : Witness T V b Γ wit) (ag : AgreesBase V wit)
include hT hV w ag

/-- What the axiom `i` says at `A`, `B` and an element is the translation of `axioms[i]`. -/
theorem bool_typed : ∀ c ∈ BoolDefs.axioms, ∃ p, HasType T Γ p (trTm baseKit V [] 0 c) := by
  have og := ag.ops
  have hA := hV.tvC "A"
  have hB := hV.tvC "B"
  have hw := w.clean (tv "A")
  have lA := fun d => hA.lift 0 d
  have lB := fun d => hB.lift 0 d
  have lw := fun d => hw.lift 0 d
  have iA := fun c v => hA.inst c v
  have iB := fun c v => hB.inst c v
  have tA := hV.tvT "A" Γ (Ext.rfl' Γ)
  have tB := hV.tvT "B" Γ (Ext.rfl' Γ)
  have tw := w.typed (tv "A") Γ (Ext.rfl' Γ)
  -- the constant applied, at the type its three applications compute
  have go : ∀ (i : Nat) (s : Expr), i < nBool + nData → axTy i = .forallE typeE (.forallE typeE (.forallE (.bvar 1) s)) →
      HasType T Γ (.app (.app (.app (.const (iAx i) []) (V.tv "A")) (V.tv "B")) (wit (tv "A")))
        (Expr.instAt 0 (wit (tv "A")) (Expr.instAt 1 (V.tv "B") (Expr.instAt 2 (V.tv "A") s))) := by
    intro i s hi hs
    have h0 := ax_const hT i hi Γ
    rw [hs] at h0
    have h1 := (h0.app tA).app tB
    simp only [Expr.inst1, Expr.instAt] at h1
    simp [lA, iA] at h1
    exact h1.app tw
  intro c hc
  simp only [BoolDefs.axioms, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, cast (go 0 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax0] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 1 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax1] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 2 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax2] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 3 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax3] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 4 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax4] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 5 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax5] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 6 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax6] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 7 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax7] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 8 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax8] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 9 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax9] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 10 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax10] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 11 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax11] ag og lA lB lw iA iB
  · refine ⟨_, cast (go 12 _ (by decide) rfl) ?_⟩
    base_statement [BoolDefs.ax12] ag og lA lB lw iA iB

/-- The same for the data types, at a third type and an element of the second; and at the free variables of three of them. -/
theorem data_typed : ∀ c ∈ dataAxioms, ∃ p, HasType T Γ p (trTm baseKit V [] 0 c) := by
  have og := ag.ops
  have hA := hV.tvC "A"
  have hB := hV.tvC "B"
  have hC := hV.tvC "C"
  have hw := w.clean (tv "A")
  have hw' := w.clean (tv "B")
  have lA := fun d => hA.lift 0 d
  have lB := fun d => hB.lift 0 d
  have lC := fun d => hC.lift 0 d
  have lw := fun d => hw.lift 0 d
  have lw' := fun d => hw'.lift 0 d
  have iA := fun c v => hA.inst c v
  have iB := fun c v => hB.inst c v
  have iC := fun c v => hC.inst c v
  have iw := fun c v => hw.inst c v
  have iw' := fun c v => hw'.inst c v
  have lf := fun n t d => (hV.fvC n t).lift 0 d
  have jf := fun n t c v => (hV.fvC n t).inst c v
  have tA := hV.tvT "A" Γ (Ext.rfl' Γ)
  have tB := hV.tvT "B" Γ (Ext.rfl' Γ)
  have tC := hV.tvT "C" Γ (Ext.rfl' Γ)
  have tw := w.typed (tv "A") Γ (Ext.rfl' Γ)
  have tw' := w.typed (tv "B") Γ (Ext.rfl' Γ)
  have tf := fun n t => hV.fvT n t Γ (Ext.rfl' Γ)
  have go : ∀ (i : Nat) (s : Expr), i < nBool + nData →
      axTy i = .forallE typeE (.forallE typeE (.forallE typeE (.forallE (.bvar 2) (.forallE (.bvar 2) s)))) →
      HasType T Γ (.app (.app (.app (.app (.app (.const (iAx i) []) (V.tv "A")) (V.tv "B")) (V.tv "C")) (wit (tv "A"))) (wit (tv "B")))
        (Expr.instAt 0 (wit (tv "B")) (Expr.instAt 1 (wit (tv "A")) (Expr.instAt 2 (V.tv "C") (Expr.instAt 3 (V.tv "B") (Expr.instAt 4 (V.tv "A") s))))) := by
    intro i s hi hs
    have h0 := ax_const hT i hi Γ
    rw [hs] at h0
    have h1 := ((h0.app tA).app tB).app tC
    simp only [Expr.inst1, Expr.instAt] at h1
    simp [lA, iA, lB, iB] at h1
    have h2 := h1.app tw
    simp only [Expr.inst1, Expr.instAt] at h2
    simp [lB, iB] at h2
    exact h2.app tw'
  intro c hc
  simp only [dataAxioms, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, cast (go 13 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 14 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 15 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 16 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 17 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 18 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · have h := go 19 _ (by decide) rfl
    simp [Expr.instAt, lA, lB, lC, iA, iB, iC, iw, iw', lw, lw'] at h
    have h := h.app (tf ⟨["x"]⟩ (tv "A"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    have h := h.app (tf ⟨["y"]⟩ (tv "B"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    have h := h.app (tf ⟨["a"]⟩ (tv "A"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    have h := h.app (tf ⟨["b"]⟩ (tv "B"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    exact ⟨_, cast h (by base_statement [bv] ag og lA lB lC lf iA iB iC jf)⟩
  · refine ⟨_, cast (go 20 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 21 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 22 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 23 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 24 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 25 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · have h := go 26 _ (by decide) rfl
    simp [Expr.instAt, lA, lB, lC, iA, iB, iC, iw, iw', lw, lw'] at h
    have h := h.app (tf ⟨["x"]⟩ (tv "A"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    have h := h.app (tf ⟨["y"]⟩ (tv "A"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    exact ⟨_, cast h (by base_statement [bv] ag og lA lB lC lf iA iB iC jf)⟩
  · have h := go 27 _ (by decide) rfl
    simp [Expr.instAt, lA, lB, lC, iA, iB, iC, iw, iw', lw, lw'] at h
    have h := h.app (tf ⟨["x"]⟩ (tv "B"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    have h := h.app (tf ⟨["y"]⟩ (tv "B"))
    simp [Expr.inst1, Expr.instAt, lA, lB, lC, iA, iB, iC, lf, jf] at h
    exact ⟨_, cast h (by base_statement [bv] ag og lA lB lC lf iA iB iC jf)⟩
  · refine ⟨_, cast (go 28 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 29 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 30 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 31 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 32 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 33 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 34 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 35 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 36 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 37 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 38 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 39 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'
  · refine ⟨_, cast (go 40 _ (by decide) rfl) ?_⟩
    base_statement [bv] ag og lA lB lC lw lw' iA iB iC iw iw'

end

/-- **The base's axioms hold in the Lean kernel**, over what `HolBaseEnv.givenEnv` declares, whatever the definitions. -/
theorem base_holds (hT : Extends T) {ds : List HolDef} {c : Term} (hc : c ∈ axioms) : AxHolds baseKit T (baseWith ds) [] c :=
  fun _ b _ _ hV w ag _ _ hΓ =>
    have hV := hV.mono (Nat.le_refl b) hΓ
    have w : Witness _ _ b _ _ := ⟨w.clean, fun t Γ₂ h₂ => w.typed t Γ₂ (hΓ.trans h₂)⟩
    (List.mem_append.mp hc).elim (bool_typed hT hV w ag.base c) (data_typed hT hV w ag.base c)

/-- The names that a definition may not take. -/
def baseNames : List OTName := base.consts.map (·.name)

theorem baseWith_ok {ds : List HolDef} (h : DefsOk baseNames [] ds) : (baseWith ds).Ok where
  noEq := base_ok.noEq
  defEq d hd := (h.ok d hd).2
  defOk d hd := (h.ok d hd).1

/-- Each axiom of a theory is one of the base's, or the equation of a definition in `ds`. -/
def Over (ds : List HolDef) (axs : List (List Term × Term)) : Prop :=
  ∀ hs c, (hs, c) ∈ axs → hs = [] ∧ (c ∈ axioms ∨ ∃ d ∈ ds, c = d.ax)

theorem over_holds (hT : Extends T) {ds : List HolDef} (hd : DefsOk baseNames [] ds) {axs : List (List Term × Term)} (h : Over ds axs) :
    ∀ hs c, (hs, c) ∈ axs → AxHolds baseKit T (baseWith ds) hs c := fun hs c m => by
  obtain ⟨rfl, hc | ⟨d, hm, rfl⟩⟩ := h hs c m
  · exact base_holds hT hc
  · exact d.holds (baseKit_ok hT) (baseWith_ok hd) hm

/-- **A theorem that HOL4 derives from its base and from definitions is a theorem of the Lean kernel**, with the definitions unfolded. -/
theorem hol4_to_lean (hT : Extends T) {ds : List HolDef} (hd : DefsOk baseNames [] ds) {axs : List (List Term × Term)} (hax : Over ds axs)
    {hs : List Term} {c : Term} (d : Deriv axs hs c) {V : Val} {b : Nat} {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ)
    (w : Witness T V b Γ wit) (ag : Agrees baseKit (baseWith ds) V wit) : ∃ p, HasType T Γ p (trSeq baseKit V hs c) :=
  theory_to_lean (baseKit_ok hT) (baseWith_ok hd) (over_holds hT hd hax) d hV w ag

/-! ## Valuations that agree with the base -/

/-- The base's constant `n : ty`, when it is one. -/
def baseCn (A : Carriers) (n : OTName) (p : CProv) (ty : HolType) : Option Expr :=
  if isUndef p = true then
    (base.consts.find? fun d => d.name = n ∧ tySubst (instOf d.gty ty) d.gty = ty).map fun d => d.at A.tys A.wit (instOf d.gty ty)
  else none

/-- Carriers with the base's constants read as `base` says and every other name as before. -/
def withBase (A : Carriers) : Carriers := { A with cn := fun n p ty => (baseCn A n p ty).or (A.cn n p ty) }

theorem withBase_tys (A : Carriers) : (withBase A).tys = A.tys := rfl

mutual
theorem withBase_wit (A : Carriers) : (t : HolType) → (withBase A).wit t = A.wit t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by
    unfold Carriers.wit
    split
    · rfl
    · rename_i a b
      simp only [withBase_wit A b, withBase_tys]; rfl
    · rfl
end

private theorem find_name {l : List ConstDef} (hn : (l.map (·.name)).Nodup) {d : ConstDef} (hd : d ∈ l) (q : ConstDef → Prop) [DecidablePred q] (h : q d) :
    l.find? (fun x => x.name = d.name ∧ q x) = some d := by
  induction l with
  | nil => cases hd
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [h]
    · have : a.name ≠ d.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hd)
      simp only [List.find?_cons, this, false_and, decide_false]
      exact ih hn.2 hd

theorem baseNames_nodup : baseNames.Nodup := by decide +kernel

theorem baseCn_def (A : Carriers) {d : ConstDef} (hd : d ∈ base.consts) (σ : String → HolType) :
    baseCn A d.name d.prov (tySubst σ d.gty) = some (d.at A.tys A.wit σ) := by
  have hp : isUndef d.prov = true := by
    have : (base.consts.all fun d => isUndef d.prov) = true := by decide +kernel
    exact List.all_eq_true.mp this d hd
  have hv : ∀ s ∈ d.vs ++ d.ws, occ s d.gty = true := by
    have : (base.consts.all fun d => (d.vs ++ d.ws).all (occ · d.gty)) = true := by decide +kernel
    exact List.all_eq_true.mp (List.all_eq_true.mp this d hd)
  have hf := find_name baseNames_nodup hd (fun x => tySubst (instOf x.gty (tySubst σ d.gty)) x.gty = tySubst σ d.gty) (tySubst_instOf d.gty σ)
  have h1 : d.vs.map (fun v => trTy A.tys (instOf d.gty (tySubst σ d.gty) v)) = d.vs.map fun v => trTy A.tys (σ v) :=
    List.map_congr_left fun v hv' => by rw [instOf_tySubst (hv v (List.mem_append_left _ hv'))]
  have h2 : d.ws.map (fun v => A.wit (instOf d.gty (tySubst σ d.gty) v)) = d.ws.map fun v => A.wit (σ v) :=
    List.map_congr_left fun v hv' => by rw [instOf_tySubst (hv v (List.mem_append_right _ hv'))]
  rw [baseCn, ite_eq_left hp, hf]
  simp only [Option.map_some, ConstDef.at, h1, h2]

theorem withBase_agrees {A : Carriers} (hO : OpsBase A.tys) : AgreesBase (withBase A).val A.wit where
  ops := hO
  consts d hd σ := by
    show ((baseCn A d.name d.prov (tySubst σ d.gty)).or _).getD _ = _
    rw [baseCn_def A hd σ]
    exact d.at_congr (V := A.tys) (V' := (withBase A).val) rfl rfl A.wit σ

section
variable (hT : Extends T) {A : Carriers} {b : Nat} {Γ : LCtx} (hA : A.Ok T b Γ) (hO : OpsBase A.tys)

theorem at_clean (hA : A.Ok T b Γ) {d : ConstDef} (hd : d ∈ base.consts) (σ : String → HolType) : Clean b (d.at A.tys A.wit σ) := by
  have he : Clean b d.e := by
    have : (base.consts.all fun d => match d.e with | .const _ _ => true | _ => false) = true := by decide +kernel
    have := List.all_eq_true.mp this d hd
    split at this
    · rename_i e; rw [e]; exact ⟨rfl, fun _ _ => rfl⟩
    · cases this
  refine clean_foldl _ _ (clean_foldl _ _ he fun x hx => ?_) fun x hx => ?_
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact clean_trTy hA.tvC hA.opC _
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact Carriers.clean_wit hA _

/-- The type of the declaration `k`, and of what is given at `k`. -/
def declTy (k : Nat) : Expr := (infoOf (baseDecls.getD k default)).type
def givenTy (k : Nat) : Expr := (givenTypes.getD k default).2

theorem decl_const (hT : Extends T) (k : Nat) (h : k < 12 + dataNames.length + nBool) (Γ : LCtx) :
    HasType T Γ (.const (infoOf (baseDecls.getD k default)).name []) (declTy k) := by
  have := List.all_eq_true.mp (show ((List.range (12 + dataNames.length + nBool)).all fun k => let c := infoOf (baseDecls.getD k default)
    decide (baseEnv.find? c.name = some c ∧ c.lparams = [] ∧ c.type.instLevels [] [] = c.type)) = true by decide +kernel) k (List.mem_range.mpr h)
  have := of_decide_eq_true this
  exact const_hasType (hT _ _ this.1) this.2.1 this.2.2 Γ

theorem given_const (hT : Extends T) (k : Nat) (h : k < 20) (Γ : LCtx) : HasType T Γ (.const (givenTypes.getD k default).1 []) (givenTy k) := by
  have := List.all_eq_true.mp (show ((List.range 20).all fun k => let c := givenTypes.getD k default
    decide (baseEnv.find? c.1 = some ⟨c.1, [], c.2, .thm (.bvar 0)⟩ ∧ c.2.instLevels [] [] = c.2)) = true by decide +kernel) k (List.mem_range.mpr h)
  have := of_decide_eq_true this
  exact const_hasType (hT _ _ this.1) rfl this.2 Γ

theorem sb_ar (σ : String → HolType) (α β : HolType) : tySubst σ (ar α β) = ar (tySubst σ α) (tySubst σ β) := rfl
theorem sb_bo (σ : String → HolType) : tySubst σ bo = bo := rfl
theorem sb_tv (σ : String → HolType) (s : String) : tySubst σ (tv s) = σ s := rfl
theorem sb_num (σ : String → HolType) : tySubst σ num = num := rfl
theorem sb_itself (σ : String → HolType) (α : HolType) : tySubst σ (itself α) = itself (tySubst σ α) := rfl
theorem sb_prod (σ : String → HolType) (α β : HolType) : tySubst σ (prod α β) = prod (tySubst σ α) (tySubst σ β) := rfl
theorem sb_sum (σ : String → HolType) (α β : HolType) : tySubst σ (sum α β) = sum (tySubst σ α) (tySubst σ β) := rfl
theorem sb_option (σ : String → HolType) (α : HolType) : tySubst σ (option α) = option (tySubst σ α) := rfl

/-- A type of `HolBaseEnv` at its arguments is the translation of a HOL type. -/
local macro "base_type" o:ident l:ident i:ident : tactic =>
  `(tactic| simp [declTy, givenTy, sb_ar, sb_bo, sb_tv, sb_num, sb_itself, sb_prod, sb_sum, sb_option, tr_ar, tr_bo, tr_num $o, tr_itself $o,
    tr_prod $o, tr_sum $o, tr_option $o, dataConst, Expr.inst1, Expr.instAt, propE, $l:ident, $i:ident])

include hT hA hO

set_option maxHeartbeats 1000000 in
/-- Every constant of the base has the type that HOL gives it, translated. -/
theorem at_typed : ∀ d ∈ base.consts, ∀ σ Γ', Ext Γ Γ' → HasType T Γ' (d.at A.tys A.wit σ) (trTy A.tys (tySubst σ d.gty)) := by
  intro d hd σ Γ' hΓ
  have C := fun t => clean_trTy (V := A.tys) hA.tvC hA.opC t
  have W := Carriers.clean_wit hA
  have t := fun s => trTy_hasType' (V := A.tys) (σ s) ((Carriers.tysOk hA).mono hΓ)
  have u := fun s => Carriers.wit_hasType hA (σ s) Γ' hΓ
  have l := fun s d => (C (σ s)).lift 0 d
  have i := fun s c v => (C (σ s)).inst c v
  have D := fun k h => decl_const hT k h Γ'
  have G := fun k h => given_const hT k h Γ'
  -- a constant at one, two or three types
  have s1 : ∀ {e s} (α : String), HasType T Γ' e (.forallE typeE s) → HasType T Γ' (.app e (trTy A.tys (σ α))) (Expr.instAt 0 (trTy A.tys (σ α)) s) :=
    fun α h => h.app (t α)
  -- and at an element of one of them
  have s2 : ∀ {e} (α : String) (ty : HolType), HasType T Γ' e (.forallE (trTy A.tys (σ α)) (trTy A.tys ty)) →
      HasType T Γ' (.app e (A.wit (σ α))) (trTy A.tys ty) := fun α ty h => by
    have := h.app (u α)
    rwa [Expr.inst1, (C ty).inst] at this
  simp only [base, boolConsts, dataConsts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cast (D 0 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (D 1 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (D 2 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (D 3 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (D 4 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (D 5 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (s1 "A" (D 6 (by decide))) (by base_type hO l i)
  · exact cast (s1 "A" (D 7 (by decide))) (by base_type hO l i)
  · exact s2 "A" _ (cast (s1 "A" (G 6 (by decide))) (by base_type hO l i))
  · exact cast (s1 "A" (D 25 (by decide))) (by base_type hO l i)
  · exact cast (s1 "C" (s1 "B" (s1 "A" (D 26 (by decide))))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 27 (by decide)))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 28 (by decide)))) (by base_type hO l i)
  · exact cast (s1 "A" (D 36 (by decide))) (by base_type hO l i)
  · exact cast (s1 "A" (D 37 (by decide))) (by base_type hO l i)
  · exact cast (G 15 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (G 16 (by decide)) (by simp only [sb_ar, sb_bo, sb_num, tr_ar, tr_bo, tr_num hO]; rfl)
  · exact cast (s1 "B" (s1 "A" (D 47 (by decide)))) (by base_type hO l i)
  · exact s2 "A" _ (cast (s1 "B" (s1 "A" (D 48 (by decide)))) (by base_type hO l i))
  · exact s2 "B" _ (cast (s1 "B" (s1 "A" (D 49 (by decide)))) (by base_type hO l i))
  · exact cast (s1 "B" (s1 "A" (D 57 (by decide)))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 58 (by decide)))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 59 (by decide)))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 60 (by decide)))) (by base_type hO l i)
  · exact s2 "A" _ (cast (s1 "B" (s1 "A" (D 61 (by decide)))) (by base_type hO l i))
  · exact s2 "B" _ (cast (s1 "B" (s1 "A" (D 62 (by decide)))) (by base_type hO l i))
  · exact cast (s1 "A" (D 70 (by decide))) (by base_type hO l i)
  · exact cast (s1 "A" (D 71 (by decide))) (by base_type hO l i)
  · exact cast (s1 "A" (D 72 (by decide))) (by base_type hO l i)
  · exact cast (s1 "A" (D 73 (by decide))) (by base_type hO l i)
  · exact cast (s1 "B" (s1 "A" (D 75 (by decide)))) (by base_type hO l i)

theorem withBase_ok : (withBase A).Ok T b Γ := by
  have base : ∀ n p ty e, baseCn A n p ty = some e → Clean b e ∧ ∀ Γ', Ext Γ Γ' → HasType T Γ' e (trTy A.tys ty) := by
    intro n p ty e h
    simp only [baseCn] at h
    split at h
    · obtain ⟨d, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      have hd := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [decide_eq_true_eq] at he
      have he := he.2
      refine ⟨at_clean hA hd _, fun Γ' hΓ => ?_⟩
      have := at_typed hT hA hO d hd (instOf d.gty ty) Γ' hΓ
      rwa [he] at this
    · cases h
  refine ⟨hA.tvC, hA.twC, hA.opC, hA.owC, ?_, hA.fvC, hA.tvT, hA.twT, hA.opT, hA.owT, ?_, hA.fvT⟩
  all_goals
    intro n p ty e h
    simp only [withBase] at h
    cases hb : baseCn A n p ty with
    | some e' =>
      rw [hb] at h
      cases h
      first | exact (base n p ty _ hb).1 | exact (base n p ty _ hb).2
    | none =>
      rw [hb] at h
      first | exact hA.cnC n p ty e h | exact hA.cnT n p ty e h

/-- A reading of types and names in which the base's operators have their places extends to one with the base's constants and any definitions, which is in the
class of the base with these definitions. -/
theorem withBase_mem {ds : List HolDef} (hd : DefsOk baseNames [] ds) :
    (theoryClass (baseKit_ok hT) (baseWith ds) (baseWith_ok hd)).mem (withDefs baseKit (withBase A) ds).val b Γ := by
  have ag := withBase_agrees hO
  have hB := withBase_ok hT hA hO
  have ag' : Agrees baseKit base (withBase A).val (withBase A).wit := by
    rw [show (withBase A).wit = A.wit from funext (withBase_wit A)]
    exact ⟨ag.ops, ag.consts, by simp [HolBase.base]⟩
  have := withDefs_agrees (baseKit_ok hT) ds (S := HolBase.base) (by simpa [HolBase.base, baseNames] using hd) hB ag'
  refine ⟨Carriers.val_ok this.1, _, ⟨Carriers.clean_wit this.1, fun t Γ' h => ?_⟩, this.2.ops, this.2.consts, fun d hd => this.2.defs d (List.mem_append_left _ (List.mem_reverse.mpr hd))⟩
  rw [trTy_congr (V := (withDefs baseKit (withBase A) ds).val) (V' := (withDefs baseKit (withBase A) ds).tys) rfl rfl]
  exact Carriers.wit_hasType this.1 t Γ' h

end

/-! ## A reading exists -/

/-- The base's operator `n` with `k` arguments. -/
def baseOp (n : OTName) (p : TyProv) (k : Nat) : Option (OpDef × Expr) :=
  match p with
  | .undef => baseOps.find? fun o => o.1.name = n ∧ o.1.arity = k
  | _ => none

/-- `Prop` for every type variable and every other type operator, and nothing chosen for the other names. -/
def standard : Carriers :=
  { Carriers.props with
    op := fun n p k => ((baseOp n p k).map (·.1.e)).getD (Carriers.props.op n p k)
    ow := fun n p k => ((baseOp n p k).map (·.2)).getD (Carriers.props.ow n p k) }

theorem standard_ops : OpsBase standard.tys := by
  have : (base.ops.all fun o => decide (standard.op o.name .undef o.arity = o.e)) = true := by decide +kernel
  exact fun o ho => of_decide_eq_true (List.all_eq_true.mp this o ho)

/-- What `baseOp` finds: a constant of the kind of its arity, and one of an element at any types. -/
private theorem baseOp_typed (hT : Extends T) {n : OTName} {p : TyProv} {k : Nat} {o : OpDef × Expr} (h : baseOp n p k = some o) :
    (Clean 0 o.1.e ∧ Clean 0 o.2) ∧ ∀ Γ, HasType T Γ o.1.e (tyOpKind k) ∧ ∀ as : List Expr, as.length = k → (∀ a ∈ as, Clean 0 a) →
      (∀ a ∈ as, HasType T Γ a typeE) → HasType T Γ (as.foldl Expr.app o.2) (as.foldl Expr.app o.1.e) := by
  unfold baseOp at h
  split at h
  · have hm := List.mem_of_find?_eq_some h
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
    obtain ⟨-, rfl⟩ := hk
    have D := fun k h Γ => decl_const hT k h Γ
    have G := fun k h Γ => given_const hT k h Γ
    have c0 : ∀ i, Clean 0 (.const i []) := fun i => ⟨rfl, fun _ _ => rfl⟩
    -- an element of an operator with no, one and two arguments
    have e0 : ∀ {Γ x y}, HasType T Γ x y → ∀ as : List Expr, as.length = 0 → HasType T Γ (as.foldl Expr.app x) (as.foldl Expr.app y) := by
      intro Γ x y h as hl; rw [List.length_eq_zero_iff.mp hl]; exact h
    have e1 : ∀ {Γ} {x y : Nat}, HasType T Γ (.const x []) (.forallE typeE (.app (.const y []) (.bvar 0))) → ∀ as : List Expr, as.length = 1 →
        (∀ a ∈ as, Clean 0 a) → (∀ a ∈ as, HasType T Γ a typeE) →
        HasType T Γ (as.foldl Expr.app (.const x [])) (as.foldl Expr.app (.const y [])) := by
      intro Γ x y h as hl hc ht
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      have := h.app (ht a (by simp))
      simpa [Expr.inst1, Expr.instAt, (hc a (by simp)).lift] using this
    have e2 : ∀ {Γ} {x y : Nat}, HasType T Γ (.const x []) (.forallE typeE (.forallE typeE (.app (.app (.const y []) (.bvar 1)) (.bvar 0)))) →
        ∀ as : List Expr, as.length = 2 → (∀ a ∈ as, Clean 0 a) → (∀ a ∈ as, HasType T Γ a typeE) →
        HasType T Γ (as.foldl Expr.app (.const x [])) (as.foldl Expr.app (.const y [])) := by
      intro Γ x y h as hl hc ht
      obtain ⟨a, b, rfl⟩ : ∃ a b, as = [a, b] := by
        match as, hl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have h1 := h.app (ht a (by simp))
      simp only [Expr.inst1, Expr.instAt] at h1
      have h2 := HasType.app h1 (ht b (by simp))
      simpa [Expr.inst1, Expr.instAt, (hc a (by simp)).lift, (hc a (by simp)).inst, (hc b (by simp)).lift] using h2
    simp only [baseOps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨G 14 (by decide) Γ, fun as hl _ _ => e0 (G 15 (by decide) Γ) as hl⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨G 14 (by decide) Γ, fun as hl _ _ => e0 (G 15 (by decide) Γ) as hl⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨D 40 (by decide) Γ, fun as hl _ _ => e0 (D 41 (by decide) Γ) as hl⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨D 35 (by decide) Γ, fun as hl hc ht => e1 (D 38 (by decide) Γ) as hl hc ht⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨D 44 (by decide) Γ, fun as hl hc ht => e2 (D 45 (by decide) Γ) as hl hc ht⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨D 53 (by decide) Γ, fun as hl hc ht => e2 (D 54 (by decide) Γ) as hl hc ht⟩⟩
    · exact ⟨⟨c0 _, c0 _⟩, fun Γ => ⟨D 67 (by decide) Γ, fun as hl hc ht => e1 (D 70 (by decide) Γ) as hl hc ht⟩⟩
  · cases h

theorem standard_ok (hT : Extends T) (Γ : LCtx) : standard.Ok T 0 Γ := by
  have P := Carriers.props_ok T Γ
  refine ⟨P.tvC, P.twC, fun n p k => ?_, fun n p k => ?_, P.cnC, P.fvC, P.tvT, P.twT, fun n p k Γ' hΓ => ?_, fun n p as Γ' hΓ hc ht => ?_, ?_, ?_⟩
  · simp only [standard]
    cases h : baseOp n p k with
    | none => exact P.opC n p k
    | some o => exact (baseOp_typed hT h).1.1
  · simp only [standard]
    cases h : baseOp n p k with
    | none => exact P.owC n p k
    | some o => exact (baseOp_typed hT h).1.2
  · simp only [standard]
    cases h : baseOp n p k with
    | none => exact P.opT n p k Γ' hΓ
    | some o => exact ((baseOp_typed hT h).2 Γ').1
  · simp only [standard]
    cases h : baseOp n p as.length with
    | none => exact P.owT n p as Γ' hΓ hc ht
    | some o => exact ((baseOp_typed hT h).2 Γ').2 as rfl hc ht
  · intro n p ty e h; simp [standard, Carriers.props] at h
  · intro n ty e h; simp [standard, Carriers.props] at h

/-- **A HOL4 theorem, closed**: with `Prop` for the type variables, in the environment of the base itself. -/
theorem hol4_in_baseEnv {ds : List HolDef} (hd : DefsOk baseNames [] ds) {axs : List (List Term × Term)} (hax : Over ds axs) {hs : List Term} {c : Term}
    (d : Deriv axs hs c) : ∃ p, HasType ⟨baseEnv, []⟩ [] p (trSeq baseKit (withDefs baseKit (withBase standard) ds).val hs c) := by
  have hT : Extends ⟨baseEnv, []⟩ := fun _ _ h => h
  obtain ⟨hV, _, w, ag⟩ := withBase_mem hT (standard_ok hT []) standard_ops hd
  exact hol4_to_lean hT hd hax d hV w ag

end PanZk.ZkHol.HolBase

#assert_std_axioms PanZk.ZkHol.HolBase.base_holds PanZk.ZkHol.HolBase.hol4_to_lean PanZk.ZkHol.HolBase.withBase_mem PanZk.ZkHol.HolBase.hol4_in_baseEnv
