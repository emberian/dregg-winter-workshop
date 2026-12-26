-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.CompiledFloor
import PanZk.Bushel.CompiledExamples
import PanZk.Bushel.TabFloorInstance

/-! # A live floor for the compiled tab escrow

An open escrow with a reachable deadline can be reclaimed by its payer.
When the deadline overflows, the payee can still draw if a unit remains.
The progress witness carries the two delta words as well as the new cells. -/
namespace PanZk.Bushel.CompiledFloor
open PanZk.Bushel.Examples PanZk.Bushel.TabFloor PanZk.Pancake
set_option autoImplicit false

def encodeTab (b : TabBehaviour) : OpBehaviour :=
  ⟨tabArgs b.ctx b.op, tabCells b.pre ++ [0#64, 0#64],
    some (tabCells b.post ++ deltaPort b.deltas)⟩

def tabRegistry (R : CompiledRegistry) : CompiledRegistry :=
  { R with
    sg := tabSg
    liveAt := fun cells => ∃ s, cells = tabCells s ++ [0#64, 0#64] ∧ Movable s
    progress := fun cells call => ∃ s b, cells = tabCells s ++ [0#64, 0#64] ∧
      Progress s b ∧ call = encodeTab b }

theorem tab_eval (q : TabParams) (b : TabBehaviour) (h : TabCode.shows tabStep b) :
    evalProg tabSg tabProg (encodeTab b) := by
  refine ⟨?_, rfl, ?_⟩
  · change (tabArgs b.ctx b.op).length = 7
    cases b.op <;> rfl
  · have hs : TabEscrowBushel.step? b.ctx q b.pre b.op = some (b.post, b.deltas) :=
      StepOutcome.toOption_eq_some.mpr h
    unfold encodeTab
    simp only [tab_prog_step b.ctx q b.pre b.op, hs, Option.map_some]

theorem tab_floor_live (R : CompiledRegistry) (q : TabParams) :
    ProgFloorLive (tabRegistry R) tabProg := by
  rintro _ ⟨s, rfl, hm⟩
  obtain ⟨b, hp, hb, -⟩ := tab_exit s hm
  exact ⟨encodeTab b, ⟨s, b, rfl, hp, rfl⟩, tab_eval q b hb⟩

theorem padded_tab_live (R : CompiledRegistry) (q : TabParams) :
    ProgFloorLive (tabRegistry R) (padProg .small tabProg) := by
  intro σ hm
  obtain ⟨b, hp, ha, hc, hr⟩ := tab_floor_live R q σ hm
  refine ⟨b, hp, ha, hc, ?_⟩
  unfold padProg
  rw [BushelProg.padTo_run _ _ _ _ (by decide)]
  exact hr

/-- Every movable escrow has an accepted trace on the padded circuit.
The scratch words are arbitrary and the clock need only cover the bucket. -/
theorem tab_exit_trace (R : CompiledRegistry) (q : TabParams) (s : TabState)
    (hm : Movable s) (tmp : List Word) (clock : Word)
    (ht : tmp.length = progTmp tabSg (padProg .small tabProg))
    (hc : EnvelopeBucket.small.fuel ≤ clock.toNat) :
    ∃ b w, Progress s b ∧ (progCircuit tabSg (padProg .small tabProg)).Sat w ∧
      InputsCarry tabSg (padProg .small tabProg) w (tabArgs b.ctx b.op)
        (tabCells s ++ [0#64, 0#64]) tmp clock ∧
      observed tabSg (padProg .small tabProg) (progCircuit tabSg (padProg .small tabProg))
        w (tabArgs b.ctx b.op) (tabCells s ++ [0#64, 0#64]) = encodeTab b := by
  have hok := padProg_ok tabSg .small tabProg (by decide)
  obtain ⟨_, ⟨s', b, hs, hp, rfl⟩, _, trace⟩ := compiledBushelProg_exit_live
    (tabRegistry R) _ hok (padded_tab_live R q) _ ⟨s, rfl, hm⟩
  have eq : s = s' := by
    cases s; cases s'
    simp [tabCells] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
    rfl
  subst s'
  have fit : 1 + ((padProg .small tabProg).run (tabRegistry R).sg
      (opEnv (encodeTab b).args (encodeTab b).cells)).2.2 ≤ clock.toNat := by
    unfold padProg
    rw [BushelProg.padTo_run _ _ _ _ (by decide)]
    exact hc
  obtain ⟨w, sat, inp, obs⟩ := trace tmp clock ht fit
  change InputsCarry _ _ _ (tabArgs b.ctx b.op) (tabCells b.pre ++ [0#64, 0#64]) _ _ at inp
  have cells : (encodeTab b).cells = tabCells s ++ [0#64, 0#64] := by simp [encodeTab, hp.1]
  rw [hp.1] at inp
  rw [cells] at obs
  exact ⟨b, w, hp, sat, inp, obs⟩

#assert_std_axioms tab_floor_live padded_tab_live tab_exit_trace
end PanZk.Bushel.CompiledFloor
