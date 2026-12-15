import PanZk.ZkLean.SpineCut

open PanZk.ZkLean
namespace PanZk.SpineTests

-- Apply the closed proof of ∀ P : Prop, P → P to False.
def theory : TCtx := ⟨Teeth.E, []⟩
def identityCert : TyCert :=
  .lam 0 (.sort .zero) (.refl Teeth.typeS)
    (.lam 1 (.fvar 0) (.refl Teeth.propS) (.fvar 1))
def block : SpineCert.Block := ⟨identityCert, [.const 20 []]⟩
def goal : Expr := .forallE (.const 20 []) (.const 20 [])
def table := SpineCert.cuts theory #[block] (fun _ => some 0)
def run (target : Expr) (slot : Nat) : Bool :=
  ProofCompiler.ChecksCompiledCertWith theory table []
    ⟨[⟨[], target, .certCut slot⟩], 0⟩ target

#guard run goal 0
#guard !run goal 1
#guard !run (.const 20 []) 0

end PanZk.SpineTests
