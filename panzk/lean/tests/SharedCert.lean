import PanZk.ZkLean.SharedCert
import PanZk.ZkLean.Teeth

open PanZk.ZkLean PanZk.ZkLean.ProofCompiler PanZk.ZkLean.SharedCert
namespace PanZk.SharedExamples

def theory : TCtx := ⟨Teeth.E, []⟩
def propTy := Expr.sort .zero
def implSelf (x : Expr) := Expr.forallE x x
def identityTy := Expr.forallE propTy (.forallE (.bvar 0) (.bvar 1))
def ctx := [LDecl.cdecl 0 propTy]

-- λ P : Prop => λ x : P => x, built once.
def common : List CompiledNode := [
  ⟨[], Teeth.typeS, .sort .zero⟩,
  ⟨ctx, propTy, .fvar 0⟩,
  ⟨.cdecl 1 (.fvar 0) :: ctx, .fvar 0, .fvar 1⟩,
  ⟨ctx, implSelf (.fvar 0), .lam 1 1 (.steps []) 2⟩,
  ⟨[], identityTy, .lam 0 0 (.steps []) 3⟩]

def specialize (n i : Nat) : List CompiledNode :=
  let g := implSelf (.const n [])
  [⟨[], propTy, .const n []⟩,
   ⟨[], g, .spine ⟨4, identityTy, .join [] [] identityTy,
     [.explicit i (.join [] [] propTy)], .join [] [] g⟩⟩]

def controls : Bool := Id.run do
  let p : Prefix theory (.empty theory) := empty
  let some a := advance p common | return false
  let some b := advance a (specialize 20 5) | return false
  let some c := advance b (specialize 40 7) | return false
  let g := implSelf (.const 20 [])
  let h := implSelf (.const 40 [])
  return accepts b [6] [g] && accepts c [6,8,6] [g,h,g] &&
    !(accepts c [8,6] [g,h]) && !(accepts c [6] [g,h]) &&
    !(accepts c [1] [propTy]) && !(accepts c [] []) &&
    (advance a (specialize 20 6)).isNone

#guard controls
end PanZk.SharedExamples
