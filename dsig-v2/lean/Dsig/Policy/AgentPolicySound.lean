import Dsig.Policy.AgentPolicy
import Dsig.Emit.StratSound

/-! # What a policy proof proves

`compilePolicy_sound`: if a policy compiles (`PolicySpec.ok`), every assignment satisfying its
descriptor whose public goal is `permitted(x)` certifies, in the perfect model of the policy over
the public facts:

* the request `request(x)` is one of the public facts;
* some allow rule fires for `x` (a ground instance of an `allowed` clause with head `allowed(x)`
  whose positive premises hold and negated premises fail);
* no deny rule fires for `x`.

The proof composes `compileStratDescriptor_sound` (the goal is in the perfect model) and
`edbFacts_inputs` with `permitted_iff` (the combining clause) and `perfect_input_iff` /
`perfect_derived_iff` (what membership of input and of derived facts means). -/
namespace Dsig.Policy.AgentPolicySound

open Dsig.Ir Dsig.Datalog.Positive Dsig.Datalog.Strat Dsig.Datalog.SccStratification Dsig.Emit.Strat
  Dsig.Policy.Agent Dsig.Emit.Strat.Sound

set_option autoImplicit false

theorem ground_varsAtom (w r k : Nat) {env : List Nat} (hlen : env.length = k) :
    (varsAtom r k).ground w (envFn env) = (r, padTo w env) := by
  unfold Atom.ground padTo
  congr 1
  refine List.map_congr_left fun j _ => ?_
  unfold Atom.termAt varsAtom
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < k
  · rw [List.getElem?_map, List.getElem?_range hj]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    show 0 = env.getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- A fact of an input relation is in the perfect model iff it is an EDB fact. -/
theorem perfect_input_iff {P : Dsig.Datalog.Strat.Program} (hwf : P.wf = true) (hs : P.stratOk = true) {edb : List Fact}
    {f : Fact} (hf : P.isInput f.1 = true) : perfectModel P edb f = true ↔ f ∈ edb := by
  have hst := (evalStrat_perfect (predOf P) (stratumOf P) (groundProgram P edb)
    (stratOk_ground hwf hs edb) (maxStratum P) (strata_bounded P edb)).1
  constructor
  · intro h
    cases (hst f).mp h with
    | fire r hr _ _ =>
      rcases List.mem_append.mp hr with he | hi
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he; exact hg
      · obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp hi
        exact absurd hf (instRule_head_rel hie)
  · intro h
    exact (hst f).mpr (.fire ⟨f, [], []⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨f, h, rfl⟩))
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil))

theorem combine_mem {P : Dsig.Datalog.Strat.Program} {k req A Pm : Nat} {D : Option Nat}
    (hshape : policyShape P k req A Pm D = true) : combineClause k req A Pm D ∈ P.clauses := by
  have := beq_iff_eq.mp hshape
  exact (List.mem_filter.mp (this ▸ List.mem_singleton_self _ : _ ∈ P.clauses.filter (·.head.rel == Pm))).1

theorem combine_unique {P : Dsig.Datalog.Strat.Program} {k req A Pm : Nat} {D : Option Nat}
    (hshape : policyShape P k req A Pm D = true) {cl : Clause} (hcl : cl ∈ P.clauses) (hrel : cl.head.rel = Pm) :
    cl = combineClause k req A Pm D := by
  have := beq_iff_eq.mp hshape
  have hm : cl ∈ P.clauses.filter (·.head.rel == Pm) := List.mem_filter.mpr ⟨hcl, by rw [hrel]; exact beq_self_eq_true _⟩
  rw [this] at hm
  exact List.mem_singleton.mp hm

/-- The combining clause: `permitted(x)` holds iff `request(x)` and `allowed(x)` hold and
`denied(x)` does not. -/
theorem permitted_iff {P : Dsig.Datalog.Strat.Program} (hwf : P.wf = true) (hs : P.stratOk = true) {k req A Pm : Nat}
    {D : Option Nat} (hshape : policyShape P k req A Pm D = true) {edb : List Fact}
    (hedb : ∀ f ∈ edb, P.isInput f.1 = true) {xs : List Nat} (hxs : xs ∈ tuples P.domain k) :
    perfectModel P edb (Pm, padTo P.width xs) = true ↔
      perfectModel P edb (req, padTo P.width xs) = true ∧ perfectModel P edb (A, padTo P.width xs) = true ∧
        ∀ d, D = some d → perfectModel P edb (d, padTo P.width xs) = false := by
  have hcm := combine_mem hshape
  have hlen := (mem_tuples.mp hxs).1
  have hPm : P.isInput Pm = false := by
    unfold Program.isInput
    cases h : P.clauses.all (·.head.rel != Pm) with
    | false => rfl
    | true => have := List.all_eq_true.mp h _ hcm; simp [combineClause, varsAtom] at this
  have hk : k ≤ P.width := by
    have ha := wf_clause hwf hcm _ List.mem_cons_self
    simp only [Program.atomWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨_, hr2⟩, hl⟩, _⟩ := ha
    have hw : P.arityOk = true := by simp only [Program.wf, Bool.and_eq_true] at hwf; exact hwf.1.1
    have hlen' : (combineClause k req A Pm D).head.args.length = k := by simp [combineClause, varsAtom]
    rw [hlen'] at hl
    have hrel : (combineClause k req A Pm D).head.rel - 1 < P.arity.length := by
      unfold Program.relCount at hr2; have := (atomWf_rel (wf_clause hwf hcm _ List.mem_cons_self)).1; omega
    have := of_decide_eq_true (List.all_eq_true.mp hw _ (List.getElem_mem hrel))
    rw [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrel]; exact this
  -- the ground combining clause at an environment of length `k`
  have gh : ∀ {env : List Nat}, env.length = k →
      ((combineClause k req A Pm D).ground P.width env).head = (Pm, padTo P.width env) :=
    fun hel => ground_varsAtom _ _ _ hel
  have gp : ∀ {env : List Nat}, env.length = k →
      ((combineClause k req A Pm D).ground P.width env).pos = [(req, padTo P.width env), (A, padTo P.width env)] := by
    intro env hel
    show [(varsAtom req k).ground _ _, (varsAtom A k).ground _ _] = _
    rw [ground_varsAtom _ _ _ hel, ground_varsAtom _ _ _ hel]
  have gn : ∀ {env : List Nat}, env.length = k →
      ((combineClause k req A Pm D).ground P.width env).neg = (D.map fun d => [(d, padTo P.width env)]).getD [] := by
    intro env hel
    cases D with
    | none => rfl
    | some d => show [(varsAtom d k).ground _ _] = _; rw [ground_varsAtom _ _ _ hel]; rfl
  rw [perfect_derived_iff hwf hs hedb hPm]
  constructor
  · rintro ⟨⟨i, env⟩, hie, hhead, hfire⟩
    obtain ⟨hi, henv⟩ := mem_instances.mp hie
    have hcl := combine_unique hshape (clauses_getD_mem hi) (by
      have := congrArg Prod.fst hhead; simpa [instRule, Clause.ground, Atom.ground] using this)
    have hel : env.length = k := by rw [(mem_tuples.mp henv).1, hcl]; rfl
    have hir : instRule P (i, env) = (combineClause k req A Pm D).ground P.width env := by
      show (P.clauses.getD i default).ground P.width env = _; rw [hcl]
    rw [hir] at hhead hfire
    rw [gh hel] at hhead
    have henvx : env = xs := padTo_inj (hel ▸ hk) (hlen.trans hel.symm) (Prod.mk.inj hhead).2
    subst henvx
    obtain ⟨hp, hn⟩ := (fires_iff _ _).mp hfire
    rw [gp hel] at hp
    rw [gn hel] at hn
    refine ⟨hp _ List.mem_cons_self, hp _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    subst hd
    exact hn _ List.mem_cons_self
  · rintro ⟨hr, ha, hd⟩
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hcm
    have hgi : P.clauses.getD i default = combineClause k req A Pm D := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hci
    have hir : instRule P (i, xs) = (combineClause k req A Pm D).ground P.width xs := by
      show (P.clauses.getD i default).ground P.width xs = _; rw [hgi]
    refine ⟨(i, xs), mem_instances.mpr ⟨hi, by rw [hgi]; exact hxs⟩, ?_, ?_⟩
    · rw [hir]; exact gh hlen
    · rw [hir]
      refine (fires_iff _ _).mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [gp hlen] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> assumption
      · rw [gn hlen] at hb
        cases D with
        | none => exact absurd hb List.not_mem_nil
        | some d => rw [List.mem_singleton.mp hb]; exact hd d rfl

/-- **What a policy proof proves.** -/
theorem compilePolicy_sound (s : PolicySpec) (hok : s.ok = true) (pub w : TableAssignment) (h : Sat (compileStratDescriptor s.strat.circuit) pub w)
    {xs : List Nat} (hxs : xs ∈ tuples s.strat.circuit.prog.domain s.fields.length)
    (hgoal : goalFact s.strat.circuit pub = (s.permitted, padTo s.strat.circuit.prog.width xs)) :
    let P := s.strat.circuit.prog
    let edb := edbFacts s.strat.circuit pub
    let x := padTo P.width xs
    (s.req, x) ∈ edb ∧
    (∃ ie ∈ instances P, (instRule P ie).head = (s.allowed, x) ∧
      fires (instRule P ie) (perfectModel P edb) = true) ∧
    (∀ d, s.denied = some d → ¬ ∃ ie ∈ instances P, (instRule P ie).head = (d, x) ∧
      fires (instRule P ie) (perfectModel P edb) = true) := by
  intro P edb x
  simp only [PolicySpec.ok, Bool.and_eq_true, Bool.not_eq_true', Option.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hwfc, hs⟩, hshape⟩, hreq⟩, hA⟩, hD'⟩ := hok
  have hD : ∀ d, s.denied = some d → s.strat.circuit.prog.isInput d = false := fun d hd => by
    have := hD' d hd; simpa using this
  have hwf := prog_wf hwfc
  have hedb := edbFacts_inputs _ hwfc pub w h
  have hg := compileStratDescriptor_sound _ hwfc hs pub w h
  rw [hgoal] at hg
  obtain ⟨hr, ha, hd⟩ := (permitted_iff hwf hs hshape hedb hxs).mp hg
  refine ⟨(perfect_input_iff hwf hs hreq).mp hr, (perfect_derived_iff hwf hs hedb hA).mp ha, fun d hds hex => ?_⟩
  have := (perfect_derived_iff hwf hs hedb (hD d hds)).mpr hex
  rw [hd d hds] at this; cases this

/-! ### Falsifier: the shape check

A program whose `permitted` clause forgets `!denied(x)` (`req 1, blocked 2, allowed 3, denied 4,
permitted 5`): it is well formed and stratified, so the stratified certificate covers it, but
`policyShape` rejects it, and its perfect model permits a request that a deny rule fires on. -/

def noNegProgram : Dsig.Datalog.Strat.Program :=
  { width := 1, arity := [1, 1, 1, 1, 1], domain := 1, stratum := [0, 0, 0, 0, 0],
    clauses := [⟨varsAtom 3 1, [varsAtom 1 1], [], 1⟩,
                ⟨varsAtom 4 1, [varsAtom 1 1, varsAtom 2 1], [], 1⟩,
                ⟨varsAtom 5 1, [varsAtom 1 1, varsAtom 3 1], [], 1⟩] }

theorem falsifier_policy_shape :
    noNegProgram.wf = true ∧ noNegProgram.stratOk = true ∧
    policyShape noNegProgram 1 1 3 5 (some 4) = false ∧
    perfectModel noNegProgram [(1, [0]), (2, [0])] (5, [0]) = true ∧
    (∃ ie ∈ instances noNegProgram, (instRule noNegProgram ie).head = (4, [0]) ∧
      fires (instRule noNegProgram ie) (perfectModel noNegProgram [(1, [0]), (2, [0])]) = true) := by
  decide

end Dsig.Policy.AgentPolicySound
