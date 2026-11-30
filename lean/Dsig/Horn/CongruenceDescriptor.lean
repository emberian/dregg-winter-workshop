import Dsig.Horn.Basic
import Dsig.Horn.Congruence

/-! # E-graph certificates through the `datalog` descriptor

The verifier publishes a term DAG (the e-nodes, children before parents) and two ids; the prover
shows the decoded terms are equal modulo the rewrite system `R` with a private explanation: which
rules fired where, the congruence steps and the transitivity chain. `egraphDescriptor_sound` is
`Dsig.Horn.hornDescriptor_sound` followed by `dagEqProgram_sound`.

`decode` is total: an id outside the DAG decodes to `.leaf 0`, so the theorem takes the
verifier's statement check `egraphStatementOk` (DAG well formed, both ids inside it;
`egraphStatementOk_ids`), which `dsig_certs::horn::EgraphCertificate` runs before building the
statement.

The public DAG must contain every e-node the explanation mentions, including the right-hand
sides the rules produced, so the size of the e-graph is public. Hiding it needs e-nodes as private
facts with a functional key, which the `datalog` descriptor does not have (its EDB rows are public).

Negative results:
* `egraph_cong_ignoring_op_equates_sum_and_product`: congruence that does not require the same operator equates
  `a + b` and `a · b` with no rules at all.
* `egraph_unmatched_rule_rhs_equates_unrelated_terms`: a rule instance whose right-hand side is not matched
  against e-nodes (the prover names it) equates `a + 0` and `b` with `R = {x + 0 = x}`.
* `egraph_forged_eq_fact_equates_distinct_leaves`: an EDB holding an `eq` fact equates two distinct leaves.

Each comes with the algebra (`Alg`) that separates the two terms while satisfying `R`, so the
real program cannot derive them (`Equiv.eval_eq` and `dagEqProgram_sound`). -/
namespace Dsig.Horn.Congruence

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop

set_option autoImplicit false

def eqCircuit (R : Rules) (logRows logRange : Nat) : DatalogCircuit :=
  Dsig.Horn.circuitOf (Dsig.Horn.canonProgram (eqProgram R)) logRows logRange

def eqNames : List (String × Nat) := [("leaf", 2), ("node", 4), ("eq", 2)]

def eqDlText (R : Rules) (logRows logRange : Nat) : String :=
  Dsig.Horn.programDlText eqNames (eqProgram R) logRows logRange

/-- `DagWf` as a check the verifier runs on the public DAG. -/
def dagWfB (nodes : List DNode) : Bool :=
  nodes.zipIdx.all fun (n, i) => match n with
    | .leaf _ => true
    | .node _ a b => decide (a < i) && decide (b < i)

theorem dagWf_of_dagWfB {nodes : List DNode} (h : dagWfB nodes = true) : DagWf nodes := by
  intro i op a b hn
  have hm : (DNode.node op a b, i) ∈ nodes.zipIdx := List.mem_zipIdx_iff_getElem?.2 hn
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- The statement check the verifier runs (`dsig_certs::horn::EgraphCertificate::statement`):
children precede their parents and both claimed ids are e-nodes of the DAG. -/
def egraphStatementOk (nodes : List DNode) (x y : Nat) : Bool :=
  dagWfB nodes && decide (x < nodes.length) && decide (y < nodes.length)

/-- **Soundness of an e-graph certificate.** For a statement the verifier accepts, the terms the
two e-nodes denote are equal modulo `R`. -/
theorem egraphDescriptor_sound (R : Rules) (nodes : List DNode) (x y : Nat)
    (hok : egraphStatementOk nodes x y = true)
    (logRows logRange : Nat) (hwf : (eqCircuit R logRows logRange).wf = true)
    (pub w : TableAssignment) (h : Sat (compileDatalogDescriptor (eqCircuit R logRows logRange)) pub w)
    (hedb : ∀ f ∈ edbFacts (eqCircuit R logRows logRange) pub, f ∈ dagEdb nodes)
    (hgoal : goalFact (eqCircuit R logRows logRange) pub = eqFact x y) :
    Equiv R (decode nodes x) (decode nodes y) := by
  have hdag : dagWfB nodes = true := by
    unfold egraphStatementOk at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1
  have hd := Dsig.Horn.hornDescriptor_sound _ logRows logRange hwf pub w h
  rw [← eqCircuit, hgoal] at hd
  exact dagEqProgram_sound R nodes (dagWf_of_dagWfB hdag) hedb hd

/-- For an accepted statement, `decode` reads e-nodes of the DAG: neither id falls back to the
out-of-range `.leaf 0`. -/
theorem egraphStatementOk_ids {nodes : List DNode} {x y : Nat} (h : egraphStatementOk nodes x y = true) :
    x < nodes.length ∧ y < nodes.length := by
  unfold egraphStatementOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

/-! ## Fixture: `a · (b + 0) ≈ a · b` -/

def plusOp : Nat := 1
def timesOp : Nat := 2
def zeroC : Nat := 0
def oneC : Nat := 1

/-- `x + 0 = x`, `x · 1 = x`, `x + y = y + x`, `x · (y + z) = x · y + x · z`. -/
def ringRules : Rules :=
  [(.node plusOp (.var 0) (.leaf zeroC), .var 0),
   (.node timesOp (.var 0) (.leaf oneC), .var 0),
   (.node plusOp (.var 0) (.var 1), .node plusOp (.var 1) (.var 0)),
   (.node timesOp (.var 0) (.node plusOp (.var 1) (.var 2)),
    .node plusOp (.node timesOp (.var 0) (.var 1)) (.node timesOp (.var 0) (.var 2)))]

/-- `0 = a`, `1 = b`, `2 = 0`, `3 = b + 0`, `4 = a · (b + 0)`, `5 = a · b`. -/
def fixtureDag : List DNode :=
  [.leaf 10, .leaf 11, .leaf zeroC, .node plusOp 1 2, .node timesOp 0 3, .node timesOp 0 1]

example : dagWfB fixtureDag = true := by decide
example : (eqCircuit ringRules 6 6).wf = true := by decide

#guard ((parseDatalog (eqDlText ringRules 6 6)).toOption.map (·.circuit)) ==
  some (eqCircuit ringRules 6 6)

/-- The fixture's claim has a derivation: `x + 0 = x` at `3`, then congruence at `4, 5`. -/
theorem fixture_derives : Derives (eqProgram ringRules) (dagEdb fixtureDag) (eqFact 4 5) := by
  have e31 : Derives (eqProgram ringRules) (dagEdb fixtureDag) (eqFact 3 1) :=
    Derives.fire (r := ruleOf ringRules[0]) (fun i => [1, 3, 2].getD i 0) (by decide)
      (fun a ha => by
        have hb : (ruleOf ringRules[0]).body =
            [⟨nodeRel, [.var 1, .const plusOp, .var 0, .var 2]⟩, ⟨leafRel, [.var 2, .const zeroC]⟩] :=
          rfl
        rw [hb] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Derives.edb (by decide)
        · exact Derives.edb (by decide))
  have e00 : Derives (eqProgram ringRules) (dagEdb fixtureDag) (eqFact 0 0) :=
    Derives.fire (r := baseRules[0]) (fun i => [0, 10].getD i 0) (by decide) (fun a ha => by
      simp only [baseRules, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  exact Derives.fire (r := baseRules[4]) (fun i => [4, timesOp, 0, 3, 5, 0, 1].getD i 0)
    (by decide) (fun a ha => by
      simp only [baseRules, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact Derives.edb (by decide)
      · exact Derives.edb (by decide)
      · exact e00
      · exact e31)

/-- And what it means. -/
example : Equiv ringRules (.node timesOp (.leaf 10) (.node plusOp (.leaf 11) (.leaf zeroC)))
    (.node timesOp (.leaf 10) (.leaf 11)) := by
  have := dagEqProgram_sound ringRules fixtureDag (dagWf_of_dagWfB (by decide)) (fun _ h => h)
    fixture_derives
  exact this

/-! ## Negative results -/

/-- `0 = a`, `1 = b`, `2 = a + b`, `3 = a · b`. -/
def sumProdDag : List DNode := [.leaf 10, .leaf 11, .node plusOp 0 1, .node timesOp 0 1]

/-- `a = 2`, `b = 3`, `+` and `·` as on `Nat`. -/
def natAlg : Alg :=
  { leafv := fun c => if c = 10 then 2 else if c = 11 then 3 else c
    opv := fun op x y => if op = plusOp then x + y else if op = timesOp then x * y else 0 }

theorem sumProd_not_equiv : ¬ Equiv [] (decode sumProdDag 2) (decode sumProdDag 3) := by
  intro h
  have := Equiv.eval_eq natAlg (fun _ _ h => absurd h (List.not_mem_nil)) h
  exact absurd this (by decide)

def congIgnoresOp : Program :=
  ⟨4, baseRules.take 4 ++
    [⟨⟨eqRel, [.var 0, .var 4]⟩,
      [⟨nodeRel, [.var 0, .var 1, .var 2, .var 3]⟩, ⟨nodeRel, [.var 4, .var 7, .var 5, .var 6]⟩,
       ⟨eqRel, [.var 2, .var 5]⟩, ⟨eqRel, [.var 3, .var 6]⟩]⟩]⟩

theorem egraph_cong_ignoring_op_equates_sum_and_product :
    Derives congIgnoresOp (dagEdb sumProdDag) (eqFact 2 3) ∧
      ¬ Derives (eqProgram []) (dagEdb sumProdDag) (eqFact 2 3) := by
  refine ⟨?_, fun h => sumProd_not_equiv
    (dagEqProgram_sound [] sumProdDag (dagWf_of_dagWfB (by decide)) (fun _ h => h) h)⟩
  have refl : ∀ i c, (leafRel, [i, c, 0, 0]) ∈ dagEdb sumProdDag →
      Derives congIgnoresOp (dagEdb sumProdDag) (eqFact i i) := fun i c hi =>
    Derives.fire (r := baseRules[0]) (fun j => [i, c].getD j 0) (by decide) (fun a ha => by
      simp only [baseRules, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb hi)
  exact Derives.fire (r := congIgnoresOp.rules[4]) (fun i => [2, plusOp, 0, 1, 3, 0, 1, timesOp].getD i 0)
    (by decide) (fun a ha => by
      simp only [congIgnoresOp, baseRules, List.take, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact Derives.edb (by decide)
      · exact Derives.edb (by decide)
      · exact refl 0 10 (by decide)
      · exact refl 1 11 (by decide))

/-- `0 = a`, `1 = 0`, `2 = a + 0`, `3 = b`. -/
def plusZeroDag : List DNode := [.leaf 10, .leaf zeroC, .node plusOp 0 1, .leaf 11]

def plusZero : Rules := [ringRules[0]]

theorem plusZero_not_equiv : ¬ Equiv plusZero (decode plusZeroDag 2) (decode plusZeroDag 3) := by
  intro h
  refine absurd (Equiv.eval_eq natAlg (fun l r hlr σ => ?_) h) (by decide)
  simp only [plusZero, ringRules, List.getElem_cons_zero, List.mem_singleton, Prod.mk.injEq] at hlr
  obtain ⟨rfl, rfl⟩ := hlr
  simp [Pat.inst, Alg.eval, natAlg, plusOp, timesOp, zeroC]

/-- `x + 0 = x` with the right-hand side named by the prover: `eq(v1, v3) :- node(v1, +, v0, v2),
leaf(v2, 0)`. -/
def rhsUnchecked : Program :=
  ⟨4, baseRules ++ [⟨⟨eqRel, [.var 1, .var 3]⟩,
    [⟨nodeRel, [.var 1, .const plusOp, .var 0, .var 2]⟩, ⟨leafRel, [.var 2, .const zeroC]⟩]⟩]⟩

theorem egraph_unmatched_rule_rhs_equates_unrelated_terms :
    Derives rhsUnchecked (dagEdb plusZeroDag) (eqFact 2 3) ∧
      ¬ Derives (eqProgram plusZero) (dagEdb plusZeroDag) (eqFact 2 3) := by
  refine ⟨?_, fun h => plusZero_not_equiv
    (dagEqProgram_sound plusZero plusZeroDag (dagWf_of_dagWfB (by decide)) (fun _ h => h) h)⟩
  exact Derives.fire (r := rhsUnchecked.rules[5]) (fun i => [0, 2, 1, 3].getD i 0) (by decide)
    (fun a ha => by
      simp only [rhsUnchecked, baseRules, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl
      · exact Derives.edb (by decide)
      · exact Derives.edb (by decide))

/-- An EDB with the fact `eq(0, 1)` equates the leaves `a` and `b`. -/
theorem egraph_forged_eq_fact_equates_distinct_leaves :
    Derives (eqProgram []) [eqFact 0 1] (eqFact 0 1) ∧
      ¬ Equiv [] (decode sumProdDag 0) (decode sumProdDag 1) := by
  refine ⟨Derives.edb List.mem_cons_self, fun h => ?_⟩
  have := Equiv.eval_eq natAlg (fun _ _ h => absurd h (List.not_mem_nil)) h
  exact absurd this (by decide)

end Dsig.Horn.Congruence
