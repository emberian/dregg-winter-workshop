import PanZk.ZkHol.HolToLean

/-!
# Two translated sequents, pinned for the Rust translation

`panzk_zkvm::zolean::hol_to_lean::translate` writes the rows of `HolToLean.trSeq`. Its test reads the two literals
below out of this file and compares them with what it produces; this file fails to build unless they are what
`trSeq` produces.
-/

namespace PanZk.ZkHol.HolToLeanPins

open PanZk.OpenTheory PanZk.HolMeta PanZk.ZkLean PanZk.ZkHol.HolToLean

def sexp : Expr → String
  | .bvar i => s!"b{i}"
  | .const n _ => s!"c{n}"
  | .sort .zero => "Prop"
  | .app f a => s!"({sexp f} {sexp a})"
  | .lam t b => s!"(fun {sexp t} {sexp b})"
  | .forallE t b => s!"(pi {sexp t} {sexp b})"
  | _ => "?"

private def names : Val where
  tv _ := .const 10 []
  op _ _ _ := .const 11 []
  cn n _ _ := if n = ⟨["q"]⟩ then .const 12 [] else .const 13 []
  fv _ _ := .const 14 []

private def kit : Kit := constKit 1 2 3 4 5 6

private def bo : HolType := boolAt 0

private def b0 : Term := .mk 0 (.bvar 0 bo)

/-- `(λp. (λy. y) p) = (λp. p)` over `bool`. -/
private def betaAbs : Term :=
  semEqTerm (mkAbsT bo (mkAppT (mkAbsT bo b0 bo) b0 bo) bo) (mkAbsT bo b0 bo) (arrowAt 0 bo bo)

private def funTy : HolType := arrowAt 0 (.mk 0 (.var "A")) (.mk 0 (.op ⟨["num"]⟩ .undef []))

private def c : Term := .mk 0 (.const ⟨["c"]⟩ .undef funTy)

def betaAbsSexp : String := "(((c1 (pi Prop Prop)) (fun Prop ((fun Prop b0) b0))) (fun Prop b0))"

/-- `q ⊢ (c : A → num) = c`. -/
def hypSexp : String := "(pi c12 (((c1 (pi c10 c11)) c13) c13))"

#guard sexp (trSeq kit names [] betaAbs) == betaAbsSexp
#guard sexp (trSeq kit names [.mk 0 (.const ⟨["q"]⟩ .undef bo)] (semEqTerm c c funTy)) == hypSexp

end PanZk.ZkHol.HolToLeanPins
