import Dsig.Logic.WfsFlat

/-! Produce the entire assignment for an accepted CSR certificate. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

/-- Public statements carry the supplied truth bits in atom order. -/
def flatPublic (P : FlatProgram) (v : Values) : List (BitVec 64) :=
  (List.range P.n.toNat).flatMap fun a => [bitW (flatT v a),bitW (flatF v a)]

/-- Keep the closure in a record so native partial application cannot
move construction of the entire assignment inside each lookup. -/
structure Assignment where
  read : Nat → BitVec 64

@[noinline] def prepareAssignment (P : FlatProgram) (v : Values) (k : Levels) : Assignment :=
  if h : checkSingleFlat P v k = true then
    let ok := (checkSingleFlat_iff_wf P v k).mp h
    ⟨(fillSingle ok.1.2 ok.1.rules_lt ok.2.2.2).val⟩
  else ⟨fun _ => 0⟩

def proveWfsSingleRankWitness (P : FlatProgram) (v : Values) (k : Levels) : Nat → BitVec 64 :=
  (prepareAssignment P v k).read

theorem emitWfsSingleRankCircuit_eval_witness {P : FlatProgram} {v : Values} {k : Levels}
    (h : checkSingleFlat P v k = true) :
    (emitWfsSingleRankCircuit P.toGround).Sat (flatPublic P v) (proveWfsSingleRankWitness P v k) ∧
    ∀ a, a < P.n.toNat → (proveWfsSingleRankWitness P v k (atomSigma a)).toNat = readLevel k a := by
  obtain ⟨wf,_,_,hc⟩ := (checkSingleFlat_iff_wf P v k).mp h
  obtain ⟨ht,hf⟩ := (wfsSingleRank_iff wf.2.2.2 _ _).mp ⟨_,hc⟩
  have pub : flatPublic P v = wfsPubIo P.toGround := by
    unfold flatPublic
    rw [funext ht,funext hf]
    rfl
  rw [proveWfsSingleRankWitness, prepareAssignment, dite_eq_left h, pub]
  exact (fillSingle wf.2 wf.rules_lt hc).property

theorem witness_example :
    let P : FlatProgram := ⟨2,#[0,1],#[0,0,1],#[0],#[0,0,0],#[]⟩
    (emitWfsSingleRankCircuit P.toGround).Sat [1,0,1,0]
      (proveWfsSingleRankWitness P #[1,1] #[0,1]) :=
  (emitWfsSingleRankCircuit_eval_witness
    (P := ⟨2,#[0,1],#[0,0,1],#[0],#[0,0,0],#[]⟩) (v := #[1,1]) (k := #[0,1]) (by decide)).1

#assert_std_axioms emitWfsSingleRankCircuit_eval_witness witness_example
end Dsig.Logic.WfsSingleRank
