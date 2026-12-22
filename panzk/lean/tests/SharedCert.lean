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
  ⟨ctx, implSelf (.fvar 0), .lam 1 1 2⟩,
  ⟨[], identityTy, .lam 0 0 3⟩]

def specialize (n i : Nat) : List CompiledNode :=
  let g := implSelf (.const n [])
  [⟨[], propTy, .const n []⟩,
   ⟨[], g, .spine ⟨4, [.explicit i]⟩⟩]

/-! In the context `x : (fun P : Prop => P) False` one equation moves two typings of `x`. -/

def falseE := Expr.const 20 []
def idFalse := Expr.app (.lam propTy (.bvar 0)) falseE
def local_ := [LDecl.cdecl 1 idFalse]

def converted : List CompiledNode := [
  ⟨local_, Teeth.typeS, .sort .zero⟩,
  ⟨.cdecl 0 propTy :: local_, propTy, .fvar 0⟩,
  ⟨local_, .forallE propTy propTy, .lam 0 0 1⟩,
  ⟨local_, propTy, .const 20 []⟩,
  ⟨local_, propTy, .beta 2 3⟩,
  ⟨local_, idFalse, .fvar 1⟩,
  ⟨local_, falseE, .convJoin 5 4⟩]

def conversions : Bool := Id.run do
  let p : Prefix theory (.empty theory) := empty
  let some a := advance p converted | return false
  let next (A : Expr) (r : CompiledRule) := (advance a [⟨local_, A, r⟩]).isSome
  return next falseE (.convJoin 5 4) &&
    -- the equation starts at another type, or runs the other way
    !(next falseE (.convJoin 3 4)) && !(next idFalse (.convJoin 6 4)) &&
    -- a typing is not an equation, and the stated type is compared
    !(next falseE (.convJoin 5 3)) && !(next idFalse (.convJoin 5 4)) &&
    -- congruence needs a function type whose domain is the argument's type
    !(next propTy (.congApp 4 4))

#guard conversions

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
