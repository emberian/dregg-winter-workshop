import Dsig.Horn.Basic
import Dsig.Horn.Ctl

/-! # CTL certificates through the `datalog` descriptor

`ctlDescriptor_sound`: a satisfying assignment of the `datalog` descriptor of `ctlProgram φ`,
whose public EDB rows lie in the encoding of the public Kripke structure `M` and whose public
goal is `satRel φ φ (w)`, means `M, w ⊨ φ`. The witness (which path for `EU`, which successor for
`EX`, the order of the universal walks) is the private derivation. Like `cfgDescriptor_sound`,
this is `Dsig.Horn.hornDescriptor_sound` followed by a semantic lemma; there is no new circuit.

Negative results: each is a weakened program, a structure, a world and a formula that fails there, and a
derivation of the goal by the weakened program from the honest EDB; the real program has none
(`ctlProgram_sound`).

* `ctl_ax_lowered_as_ex_accepts_false_ax`: `AX` lowered to one successor pull (as `EX`) accepts `AX p` at a world
  with a successor where `p` fails.
* `ctl_walk_from_any_edge_skips_a_successor`: a universal walk that may start at any edge instead of at `deg`
  skips the last successor.
* `ctl_au_without_first_edge_accepts_deadlock`: an `AU` step without its first-edge atom accepts `A[p U q]` at a
  deadlocked world where only `p` holds.
* `ctl_forged_lab_fact_proves_false_prop`: a prover-chosen EDB proves `p` from a forged `lab` fact. -/
namespace Dsig.Horn.Ctl

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop

set_option autoImplicit false

def ctlCircuit (φ : Ctl) (logRows logRange : Nat) : DatalogCircuit :=
  Dsig.Horn.circuitOf (Dsig.Horn.canonProgram (ctlProgram φ)) logRows logRange

/-- Relations `lab/2`, `nlab/2`, `edge/4`, `deg/2`, then `s{i}/1` and `c{i}/2` for subformula
`i`, numbered `5 + 2i` and `6 + 2i` as `satRel` and `chainRel` number them. -/
def ctlNames (φ : Ctl) : List (String × Nat) :=
  [("lab", 2), ("nlab", 2), ("edge", 4), ("deg", 2)] ++
    (List.range (subs φ).length).flatMap fun i => [(s!"s{i}", 1), (s!"c{i}", 2)]

def ctlDlText (φ : Ctl) (logRows logRange : Nat) : String :=
  Dsig.Horn.programDlText (ctlNames φ) (ctlProgram φ) logRows logRange

/-- **Soundness of a CTL certificate.** -/
theorem ctlDescriptor_sound (M : Kripke) (φ : Ctl) (logRows logRange : Nat)
    (hwf : (ctlCircuit φ logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (compileDatalogDescriptor (ctlCircuit φ logRows logRange)) pub w)
    (hedb : ∀ f ∈ edbFacts (ctlCircuit φ logRows logRange) pub, f ∈ kripkeEdb M) (world : Nat)
    (hgoal : goalFact (ctlCircuit φ logRows logRange) pub = goalOf φ world) :
    Holds M φ world := by
  have hd := Dsig.Horn.hornDescriptor_sound _ logRows logRange hwf pub w h
  rw [← ctlCircuit, hgoal] at hd
  exact ctlProgram_sound M φ hedb hd

/-- `(E[p U q] ∧ AX ¬q ∧ EX ⊤) ∨ A[p U q]`: every operator, a well-formed descriptor, and the
`.dl` text parses to the circuit. -/
def ctlFixture : Ctl :=
  .or (.and (.eu (.prop 0) (.prop 1)) (.and (.ax (.nprop 1)) (.ex .tt))) (.au (.prop 0) (.prop 1))

example : (ctlCircuit ctlFixture 6 6).wf = true := by decide

/-- The subformula indices `crates/dsig-certs/tests/horn.rs` names its goals by. -/
example : (subs ctlFixture).idxOf (.eu (.prop 0) (.prop 1)) = 2 ∧
    (subs ctlFixture).idxOf (.ax (.nprop 1)) = 4 ∧ (subs ctlFixture).idxOf (.ex .tt) = 6 ∧
    (subs ctlFixture).idxOf (.au (.prop 0) (.prop 1)) = 11 ∧ (subs ctlFixture).idxOf ctlFixture = 12 := by
  decide

#guard ((parseDatalog (ctlDlText ctlFixture 6 6)).toOption.map (·.circuit)) ==
  some (ctlCircuit ctlFixture 6 6)

/-! ## Negative results -/

/-- World `0` has successors `1` and `2`; `p = 0` holds at `1` only. -/
def fork : Kripke :=
  { worlds := 3, props := 1, succs := fun w => if w = 0 then [1, 2] else [],
    label := fun w _ => w = 1 }

def axP : Ctl := .ax (.prop 0)

theorem fork_not_axP : ¬ Holds fork axP 0 := by
  intro h
  cases h with
  | ax hall =>
    have := hall 2 (by decide)
    cases this with
    | prop hl => exact absurd hl (by decide)

theorem fork_axP_underivable : ¬ Derives (ctlProgram axP) (kripkeEdb fork) (goalOf axP 0) :=
  fun h => fork_not_axP (ctlProgram_sound fork axP (fun _ hf => hf) h)

/-- `AX p` as `EX p`: `S(w) :- edge(w, k, k1, u), P(u)`. -/
def axAsEx : Program :=
  ⟨4, [⟨⟨satRel axP (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
       ⟨⟨satRel axP axP, [.var 0]⟩,
         [⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩, ⟨satRel axP (.prop 0), [.var 3]⟩]⟩]⟩

theorem ctl_ax_lowered_as_ex_accepts_false_ax :
    Derives axAsEx (kripkeEdb fork) (goalOf axP 0) ∧
      ¬ Derives (ctlProgram axP) (kripkeEdb fork) (goalOf axP 0) := by
  refine ⟨?_, fork_axP_underivable⟩
  have p1 : Derives axAsEx (kripkeEdb fork) (satRel axP (.prop 0), [1, 0, 0, 0]) :=
    Derives.fire (r := axAsEx.rules[0]) (fun _ => 1) (by decide) (fun a ha => by
      simp only [axAsEx, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  exact Derives.fire (r := axAsEx.rules[1]) (fun i => [0, 0, 1, 1].getD i 0) (by decide)
    (fun a ha => by
      simp only [axAsEx, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Derives.edb (by decide)
      · exact p1)

/-- A universal walk that may start at any edge: `C(w, k1) :- edge(w, k, k1, u)` replaces
`C(w, d) :- deg(w, d)`. -/
def chainSkips : Program :=
  let ch := chainRel axP axP
  ⟨4, [⟨⟨satRel axP (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
       ⟨⟨satRel axP axP, [.var 0]⟩, [⟨ch, [.var 0, .const 0]⟩]⟩,
       ⟨⟨ch, [.var 0, .var 2]⟩, [⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩]⟩,
       ⟨⟨ch, [.var 0, .var 1]⟩,
         [⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩, ⟨satRel axP (.prop 0), [.var 3]⟩,
          ⟨ch, [.var 0, .var 2]⟩]⟩]⟩

theorem ctl_walk_from_any_edge_skips_a_successor :
    Derives chainSkips (kripkeEdb fork) (goalOf axP 0) ∧
      ¬ Derives (ctlProgram axP) (kripkeEdb fork) (goalOf axP 0) := by
  refine ⟨?_, fork_axP_underivable⟩
  have p1 : Derives chainSkips (kripkeEdb fork) (satRel axP (.prop 0), [1, 0, 0, 0]) :=
    Derives.fire (r := chainSkips.rules[0]) (fun _ => 1) (by decide) (fun a ha => by
      simp only [chainSkips, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  -- `C(0, 1)` from the edge `edge(0, 0, 1, 1)`: claims every successor from index 1 on
  have c1 : Derives chainSkips (kripkeEdb fork) (chainRel axP axP, [0, 1, 0, 0]) :=
    Derives.fire (r := chainSkips.rules[2]) (fun i => [0, 0, 1, 1].getD i 0) (by decide)
      (fun a ha => by
        simp only [chainSkips, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_singleton] at ha
        subst ha; exact Derives.edb (by decide))
  have c0 : Derives chainSkips (kripkeEdb fork) (chainRel axP axP, [0, 0, 0, 0]) :=
    Derives.fire (r := chainSkips.rules[3]) (fun i => [0, 0, 1, 1].getD i 0) (by decide)
      (fun a ha => by
        simp only [chainSkips, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact Derives.edb (by decide)
        · exact p1
        · exact c1)
  exact Derives.fire (r := chainSkips.rules[1]) (fun _ => 0) (by decide) (fun a ha => by
    simp only [chainSkips, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_singleton] at ha
    subst ha; exact c0)

/-- One deadlocked world where `p = 0` holds and `q = 1` does not. -/
def stuck : Kripke := { worlds := 1, props := 2, succs := fun _ => [], label := fun _ p => p = 0 }

def auPQ : Ctl := .au (.prop 0) (.prop 1)

theorem stuck_not_auPQ : ¬ Holds stuck auPQ 0 := by
  intro h
  cases h with
  | auNow hq => cases hq with | prop hl => exact absurd hl (by decide)
  | auStep _ hne _ => exact hne rfl

/-- The `AU` step without `edge(w, 0, k1, u)`: `S(w) :- P(w), C(w, 0)`. -/
def auNoEdge : Program :=
  let ch := chainRel auPQ auPQ
  ⟨4, [⟨⟨satRel auPQ (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
       ⟨⟨satRel auPQ auPQ, [.var 0]⟩, [⟨satRel auPQ (.prop 0), [.var 0]⟩, ⟨ch, [.var 0, .const 0]⟩]⟩,
       ⟨⟨ch, [.var 0, .var 1]⟩, [⟨degRel, [.var 0, .var 1]⟩]⟩]⟩

theorem ctl_au_without_first_edge_accepts_deadlock :
    Derives auNoEdge (kripkeEdb stuck) (goalOf auPQ 0) ∧
      ¬ Derives (ctlProgram auPQ) (kripkeEdb stuck) (goalOf auPQ 0) := by
  refine ⟨?_, fun h => stuck_not_auPQ (ctlProgram_sound stuck auPQ (fun _ hf => hf) h)⟩
  have p0 : Derives auNoEdge (kripkeEdb stuck) (satRel auPQ (.prop 0), [0, 0, 0, 0]) :=
    Derives.fire (r := auNoEdge.rules[0]) (fun _ => 0) (by decide) (fun a ha => by
      simp only [auNoEdge, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  have c0 : Derives auNoEdge (kripkeEdb stuck) (chainRel auPQ auPQ, [0, 0, 0, 0]) :=
    Derives.fire (r := auNoEdge.rules[2]) (fun _ => 0) (by decide) (fun a ha => by
      simp only [auNoEdge, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  exact Derives.fire (r := auNoEdge.rules[1]) (fun _ => 0) (by decide) (fun a ha => by
    simp only [auNoEdge, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact p0
    · exact c0)

/-- With a prover-chosen EDB, `lab(2, 0)` proves `p` at world `2` of `fork`, where it fails. -/
theorem ctl_forged_lab_fact_proves_false_prop :
    Derives (ctlProgram (.prop 0)) [(labRel, [2, 0, 0, 0])] (goalOf (.prop 0) 2) ∧
      (labRel, [2, 0, 0, 0]) ∉ kripkeEdb fork ∧ ¬ Holds fork (.prop 0) 2 := by
  refine ⟨Derives.fire (r := (ctlProgram (.prop 0)).rules[0]) (fun _ => 2) (by decide)
    (fun a ha => by
      have hb : (ctlProgram (.prop 0)).rules[0].body = [⟨labRel, [.var 0, .const 0]⟩] := rfl
      rw [hb, List.mem_singleton] at ha
      subst ha; exact Derives.edb List.mem_cons_self), by decide, ?_⟩
  intro h
  cases h with | prop hl => exact absurd hl (by decide)

end Dsig.Horn.Ctl
