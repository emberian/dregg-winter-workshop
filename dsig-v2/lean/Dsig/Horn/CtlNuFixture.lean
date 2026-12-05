import Dsig.Horn.CtlNu
import Dsig.Horn.CtlDescriptor

/-! # Negative results and a fixture for the greatest-fixpoint layer

* `gfp_reading_of_eu_rules_accepts_unfounded_eu`: least-fixpoint rules must not be read with greatest-fixpoint
  semantics. The `E[p U q]` rules of `Dsig.Horn.Ctl` have a post-fixpoint containing `E[p U q]`
  at a `p`-self-loop where `q` never holds, so `E[p U q]` is false there.
* `eg_without_successor_accepts_deadlock`: `EG p` without its successor atom accepts a deadlocked world.
* `gfp_needed_for_eg`: the converse direction. On the `p`-self-loop the least model of
  `nuProgram (EG p)` does not contain `EG p`, its greatest model does, and `EG p` holds: the
  rank-bounded descriptor cannot certify the invariant. -/
namespace Dsig.Horn.CtlNu

open Dsig.Datalog.Positive Dsig.Emit.Datalog
open Dsig.Horn (PostFixed GfpDerives)
open Dsig.Horn.Ctl (Kripke kripkeEdb labRel nlabRel edgeRel degRel)

set_option autoImplicit false

/-- One world, its own successor; `p = 0` holds and `q = 1` does not. -/
def loop : Kripke := { worlds := 1, props := 2, succs := fun _ => [0], label := fun _ p => p = 0 }

theorem loop_edb : kripkeEdb loop =
    [(labRel, [0, 0, 0, 0]), (nlabRel, [0, 1, 0, 0]), (edgeRel, [0, 0, 1, 0]), (degRel, [0, 1, 0, 0])] := by
  decide

def euPQ : Dsig.Horn.Ctl.Ctl := .eu (.prop 0) (.prop 1)

theorem loop_not_euPQ : ¬ Dsig.Horn.Ctl.Holds loop euPQ 0 := by
  suffices ∀ φ w, Dsig.Horn.Ctl.Holds loop φ w → φ = euPQ → False from fun h => this _ _ h rfl
  intro φ w h
  induction h with
  | euNow hq => intro he; cases he; cases hq with | prop hl => simp [loop] at hl
  | euStep _ _ _ _ ih => intro he; exact ih he
  | _ => intro he; cases he

/-- The `E[p U q]` rules read coinductively: `E[p U q](0)` justifies itself through the loop. -/
theorem gfp_reading_of_eu_rules_accepts_unfounded_eu :
    GfpDerives (Dsig.Horn.Ctl.ctlProgram euPQ) (kripkeEdb loop) (Dsig.Horn.Ctl.goalOf euPQ 0) ∧
      ¬ Dsig.Horn.Ctl.Holds loop euPQ 0 := by
  refine ⟨⟨fun f => f ∈ kripkeEdb loop ∨ f = (Dsig.Horn.Ctl.satRel euPQ (.prop 0), [0, 0, 0, 0]) ∨
      f = Dsig.Horn.Ctl.goalOf euPQ 0, ?_, Or.inr (Or.inr rfl)⟩, loop_not_euPQ⟩
  rintro f (hf | rfl | rfl)
  · exact Or.inl hf
  · refine Or.inr ⟨⟨⟨Dsig.Horn.Ctl.satRel euPQ (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
      by decide, fun _ => 0, rfl, fun a ha => ?_⟩
    simp only [List.mem_singleton] at ha; subst ha
    exact Or.inl (by decide)
  · refine Or.inr ⟨⟨⟨Dsig.Horn.Ctl.satRel euPQ euPQ, [.var 0]⟩,
      [⟨Dsig.Horn.Ctl.satRel euPQ (.prop 0), [.var 0]⟩, ⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩,
       ⟨Dsig.Horn.Ctl.satRel euPQ euPQ, [.var 3]⟩]⟩,
      by decide, fun i => [0, 0, 1, 0].getD i 0, rfl, fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr rfl)

/-- One deadlocked world where `p = 0` holds. -/
def stuck : Kripke := { worlds := 1, props := 1, succs := fun _ => [], label := fun _ _ => true }

def egP : NuCtl := .eg (.prop 0)

theorem stuck_not_egP : ¬ HoldsNu stuck egP 0 := by
  rintro ⟨f, -, hf⟩
  exact absurd (hf 0).1 (by simp [stuck])

/-- `EG p` as `S(w) :- P(w)`. -/
def egNoSucc : Program :=
  ⟨4, [⟨⟨satRel egP (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
       ⟨⟨satRel egP egP, [.var 0]⟩, [⟨satRel egP (.prop 0), [.var 0]⟩]⟩]⟩

theorem eg_without_successor_accepts_deadlock :
    GfpDerives egNoSucc (kripkeEdb stuck) (goalOf egP 0) ∧
      ¬ GfpDerives (nuProgram egP) (kripkeEdb stuck) (goalOf egP 0) := by
  refine ⟨Dsig.Horn.gfpDerives_of_derives ?_,
    fun h => stuck_not_egP (gfpDerives_sound stuck egP (fun _ hf => hf) h)⟩
  have p0 : Derives egNoSucc (kripkeEdb stuck) (satRel egP (.prop 0), [0, 0, 0, 0]) :=
    Derives.fire (r := egNoSucc.rules[0]) (fun _ => 0) (by decide) (fun a ha => by
      simp only [egNoSucc, List.getElem_cons_zero, List.mem_singleton] at ha
      subst ha; exact Derives.edb (by decide))
  exact Derives.fire (r := egNoSucc.rules[1]) (fun _ => 0) (by decide) (fun a ha => by
    simp only [egNoSucc, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_singleton] at ha
    subst ha; exact p0)

/-- On the `p`-self-loop `EG p` holds, its greatest model has it, and its least model does not. -/
theorem gfp_needed_for_eg :
    HoldsNu loop egP 0 ∧ GfpDerives (nuProgram egP) (kripkeEdb loop) (goalOf egP 0) ∧
      ¬ Derives (nuProgram egP) (kripkeEdb loop) (goalOf egP 0) := by
  refine ⟨⟨fun _ => 0, rfl, fun _ => ⟨by simp [loop], by simp [HoldsNu, loop]⟩⟩, ?_, ?_⟩
  · refine ⟨fun f => f ∈ kripkeEdb loop ∨ f = (satRel egP (.prop 0), [0, 0, 0, 0]) ∨
        f = goalOf egP 0, ?_, Or.inr (Or.inr rfl)⟩
    rintro f (hf | rfl | rfl)
    · exact Or.inl hf
    · refine Or.inr ⟨⟨⟨satRel egP (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
        by decide, fun _ => 0, rfl, fun a ha => ?_⟩
      simp only [List.mem_singleton] at ha; subst ha
      exact Or.inl (by decide)
    · refine Or.inr ⟨⟨⟨satRel egP egP, [.var 0]⟩,
        [⟨satRel egP (.prop 0), [.var 0]⟩, ⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩,
         ⟨satRel egP egP, [.var 3]⟩]⟩, by decide, fun i => [0, 0, 1, 0].getD i 0, rfl, fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inr rfl)
  · -- every derivation of an `EG p` fact needs a strictly smaller one
    suffices ∀ f, Derives (nuProgram egP) (kripkeEdb loop) f → f.1 ≠ satRel egP egP from
      fun h => this _ h rfl
    intro f h
    induction h with
    | edb hf =>
      rw [loop_edb] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    | @fire r env hr _ ih =>
      have hrs : r ∈ [⟨⟨satRel egP (.prop 0), [.var 0]⟩, [⟨labRel, [.var 0, .const 0]⟩]⟩,
          ⟨⟨satRel egP egP, [.var 0]⟩,
            [⟨satRel egP (.prop 0), [.var 0]⟩, ⟨edgeRel, [.var 0, .var 1, .var 2, .var 3]⟩,
             ⟨satRel egP egP, [.var 3]⟩]⟩] := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with rfl | rfl
      · show satRel egP (.prop 0) ≠ satRel egP egP; decide
      · exact absurd rfl (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-! ## Fixture: `AG (p ∨ q) ∧ EG p ∧ AX ⊤` -/

def nuNames (φ : NuCtl) : List (String × Nat) :=
  [("lab", 2), ("nlab", 2), ("edge", 4), ("deg", 2)] ++
    (List.range (subs φ).length).flatMap fun i => [(s!"s{i}", 1), (s!"c{i}", 2)]

def nuDlText (φ : NuCtl) (logRows logRange : Nat) : String :=
  Dsig.Horn.programDlText (nuNames φ) (nuProgram φ) logRows logRange

def nuFixture : NuCtl := .and (.ag (.or (.prop 0) (.prop 1))) (.and (.eg (.prop 0)) (.ax .tt))

example : (nuCircuit nuFixture 6 6).wf = true := by decide

/-- The subformula indices `crates/dsig-certs/tests/horn.rs` names its goals by. -/
example : (subs nuFixture).idxOf (.ag (.or (.prop 0) (.prop 1))) = 3 ∧
    (subs nuFixture).idxOf (.eg (.prop 0)) = 5 ∧ (subs nuFixture).idxOf (.ax .tt) = 7 ∧
    (subs nuFixture).idxOf nuFixture = 9 := by
  decide

#guard ((parseDatalog (nuDlText nuFixture 6 6)).toOption.map (·.circuit)) ==
  some (nuCircuit nuFixture 6 6)

end Dsig.Horn.CtlNu
