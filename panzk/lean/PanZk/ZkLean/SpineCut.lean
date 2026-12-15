import PanZk.ZkLean.ProofCompiler
import PanZk.ZkLean.SpineCert

/-! A checked instantiation can discharge a closed reflection cut. The
untrusted indexer can affect which candidate is tried, never acceptance.
Every lookup rechecks the proposed instance against the requested type. -/
namespace PanZk.ZkLean.SpineCert

def cuts (T : TCtx) (pool : Array Block) (select : Expr → Option Nat) :
    ProofCompiler.ReflectionCutTable T where
  extractCert? := select
  fastCheck goal i := match pool[i]? with
    | none => false
    | some b => accepts T [] goal b
  hSound goal i h := by
    split at h
    · contradiction
    · exact accepts_sound T [] goal _ h

#assert_std_axioms cuts

end PanZk.ZkLean.SpineCert
