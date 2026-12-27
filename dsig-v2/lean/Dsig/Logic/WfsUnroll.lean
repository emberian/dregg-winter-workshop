import Dsig.Logic.WfsSccChain

/-! A comparison with explicit, unshared reduct layers. Charge one
literal test per occurrence, one conjunction per rule and one disjunction
per atom, including empty gates. No lower bound on other evaluators is
implied. On the guarded spine one consequence step already saturates each
reduct, so no internal positive iterations are charged. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

namespace Unroll

structure Layer where
  outputs : List Nat
  clauses : List GroundRule

def layer (P : GroundProgram) : Layer := ⟨List.range P.numAtoms, P.rules⟩

def Layer.eval (g : Layer) (j i : AtomSet) (a : Nat) : Bool :=
  g.outputs.contains a && g.clauses.any fun r =>
    (r.head == a) && r.pos.all i && r.neg.all (fun c => !j c)

theorem layer_eval (P : GroundProgram) (j i : AtomSet) :
    (layer P).eval j i = reductTp P j i := by
  funext a
  rw [Bool.eq_iff_iff,reductTp_iff]
  simp [Layer.eval,layer,and_assoc]

def Layer.gates (g : Layer) : Nat :=
  g.outputs.length + g.clauses.length +
    (g.clauses.map fun r => r.pos.length).sum + (g.clauses.map fun r => r.neg.length).sum

def unroll (P : GroundProgram) : Nat → List Layer
  | 0 => []
  | r+1 => layer P :: layer P :: unroll P r

def cost (gs : List Layer) : Nat := (gs.map Layer.gates).sum

theorem reduct_unroll_size (P : GroundProgram) (r : Nat) :
    cost (unroll P r) =
      2*r*(P.numAtoms + P.rules.length + positiveLiterals P + negativeLiterals P) := by
  induction r with
  | zero => simp [cost,unroll]
  | succ r ih =>
    unfold cost at *
    rw [unroll,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_succ,Nat.add_mul]
    simp only [Layer.gates,layer,List.length_range,positiveLiterals,negativeLiterals]
    omega

private theorem saturated (k : Nat) (j : AtomSet) :
    reductTp (singleSccChain k) j (fun _ => false) = gamma (singleSccChain k) j := by
  funext a
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact reductStage_sub_gamma _ _ 1 _
  · intro ha
    rw [← gamma_fix _ j _, reductTp_iff] at ha
    obtain ⟨bound,r,hr,he,hp,hn⟩ := ha
    refine reductTp_iff.mpr ⟨bound,r,hr,he,?_,hn⟩
    simp only [singleSccChain,List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hr
    rcases hr with rfl | rfl | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩
    · exact Bool.noConfusion ((singleSccChain_guard _ _).symm.trans (hp 0 (by simp)))
    · exact Bool.noConfusion ((singleSccChain_guard _ _).symm.trans (hp 0 (by simp)))
    · simp
    · exact Bool.noConfusion ((singleSccChain_guard _ _).symm.trans (hp 0 (by simp)))

theorem unroll_eval (k r : Nat) :
    (unroll (singleSccChain k) r).foldr (fun g j => g.eval j (fun _ => false))
      (fun _ => false) = alternating (singleSccChain k) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [unroll,List.foldr_cons,List.foldr_cons,ih,layer_eval,layer_eval,
      saturated,saturated,alternating]

private theorem arena_bound (m : Nat) : 2 ^ natLog2CeilPos (max 1 m) ≤ 2 * max 1 m := by
  let n := max 1 m
  suffices ∀ fuel k, 2^k ≤ 2*n → 2 ^ natLog2CeilPos.go n fuel k (2^k) ≤ 2*n from
    this 32 0 (by unfold n; simp; omega)
  have base (k : Nat) (hk : 2^k ≤ 2*n) : 2 ^ max 1 k ≤ 2*n := by
    cases k with
    | zero => unfold n; simp; omega
    | succ k => rwa [Nat.max_eq_right (by omega)]
  intro fuel
  induction fuel with
  | zero => exact base
  | succ fuel ih =>
    intro k hk
    rw [natLog2CeilPos.go]
    split
    · exact base k hk
    · rw [show 2 * 2^k = 2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm]]
      apply ih
      rw [Nat.pow_succ]
      omega

theorem chain_dimensions (k : Nat) :
    let p := singleSccChain k
    p.rules.length = 2*k+2 ∧ positiveLiterals p = k+3 ∧ negativeLiterals p = k := by
  simp [positiveLiterals,negativeLiterals,singleSccChain,List.sum_append,
    List.map_map,Function.comp_def,List.map_const']
  <;> omega

/-- A two-sided comparison at the *first* equality round, for all k.
The circuit count is the emitted word count, independent of r. -/
theorem singleSccChain_cost (k : Nat) :
    let p := singleSccChain k
    let r := (k+1)/2+1
    let n := k+1
    let w := (emitWfsSingleRankCircuit p).numWords
    Rounds p r ∧ (unroll p r).foldr (fun g j => g.eval j (fun _ => false))
      (fun _ => false) = wfsT p ∧
    26*n ≤ w ∧ w ≤ 39*n ∧ 5*n*n ≤ cost (unroll p r) ∧ cost (unroll p r) ≤ 18*n*n := by
  intro p r n w
  have hd := singleSccChain_rounds k
  have hm := rounds_model (singleSccChain_range k) hd
  refine ⟨hd,(unroll_eval k r).trans (funext hm),?_⟩
  obtain ⟨ml,pl,nl⟩ := chain_dimensions k
  have hw : w = 10 * (k+1) + ruleArenaLen p + 2 * p.rules.length +
      7 * positiveLiterals p + 5 * negativeLiterals p := (emitWfsSingleRankCircuit_size p).1
  have hb : ruleArenaLen p ≤ 2 * max 1 p.rules.length := arena_bound p.rules.length
  change p.rules.length = _ at ml
  change positiveLiterals p = _ at pl
  change negativeLiterals p = _ at nl
  have size : p.numAtoms = k+1 := rfl
  rw [reduct_unroll_size,size,ml,pl,nl]
  have lo := Nat.mul_le_mul (show n ≤ 2*r by unfold n r; omega)
    (show 5*n ≤ k+1+(2*k+2)+(k+3)+k by unfold n; omega)
  have hi := Nat.mul_le_mul (show 2*r ≤ 3*n by unfold n r; omega)
    (show k+1+(2*k+2)+(k+3)+k ≤ 6*n by unfold n; omega)
  rw [show n*(5*n) = 5*n*n by rw [Nat.mul_comm n (5*n)]] at lo
  rw [show 3*n*(6*n) = 18*n*n by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 3 n 6, Nat.mul_assoc 3 6 n]] at hi
  exact ⟨by unfold n; omega, by unfold n; omega, lo, hi⟩

/-- At k=7 the fourth round adds the last true atom. The fifth
confirms equality, even though both outputs already equal the model. -/
theorem cost_example :
    let p := singleSccChain 7
    cost (unroll p 4) = 328 ∧ cost (unroll p 5) = 410 ∧
    ¬ SameSet (alternating p 3) (alternating p 4) ∧
    alternating p 4 = wfsT p ∧ alternating p 5 = wfsT p := by
  intro p
  have hr : Rounds p 5 := singleSccChain_rounds 7
  have hm : alternating p 5 = wfsT p := funext (rounds_model (singleSccChain_range _) hr)
  exact ⟨by decide,by decide,hr.2.2 3 (by decide),(funext hr.2.1).trans hm,hm⟩

#assert_std_axioms layer_eval reduct_unroll_size unroll_eval chain_dimensions singleSccChain_cost cost_example
end Unroll
end Dsig.Logic.WfsSingleRank
