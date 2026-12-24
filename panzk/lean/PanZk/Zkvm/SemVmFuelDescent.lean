import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmFuelDescent` — every call port of every book descends strictly in fuel

`PanZk.Zkvm.ExecLookup.exec_lookup_sound` needs, of every enabled lane, that each call it reads
has `fuel_in <` the lane's own `fuel_in`, and that an enabled call port reads only an enabled
lane. The region compiler's invariant (`SemVmRegionsEmit.SemReg.Inv`, kept by every operation,
`SemReg.good_step`) gives both for any region with `1 ≤ cost`:

* the preamble: `ok0 = en ∧ ¬(fuel_in < cost)` and the running fuel `fuel_in - cost`;
* each call: its enable is `ok & cond`, the running fuel becomes `fuel_out`, and `ok` is cleared by a
  nonzero child status;
* so while the calls return no more fuel than they were given (`CallsReturn`) the running fuel is
  below `fuel_in`, and a port whose enable has bit 0 set names that running fuel as the callee's
  `fuel_in`.

A lane does not check `CallsReturn`: a call's `fuel_out` is the end of a lane that started with less
fuel, and a lane ends with no more than it started with (`SemReg.compile_fuel_le`). For the lanes of
an accepted trace it holds of all of them together (`SemVmRefine.lanes_return`).

`books_fuel_strict`, `books_call_en` and `books_disabled` instantiate
`SemReg.compile_calls_fuel_strict`, `SemReg.compile_call_en` and `SemReg.compile_disabled` for the
seven books `sem_vm` loads.

`cost ≥ 1` carries weight: `tooth_cost_zero_no_descent` is a satisfying preamble with `cost = 0`,
`ok0 = !0` and the running fuel equal to `fuel_in`. Rust checks the book's `cost` field
(`SemVmProgram::new`, `from_lean_book_bytes`); for Lean-emitted books that field and the circuit's
constant come from the same `SemSrc`.
-/

namespace PanZk.Zkvm.SemVmFuelDescent

open PanZk.Zkvm.WordCompile PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- The property `books_fuel_strict` states of a region: in a lane whose calls return no more fuel
than they were given, every call port whose enable has bit 0 set names a callee `fuel_in` strictly
below its lane's `fuel_in`. -/
def FuelStrict (r : CompiledSemRegion) : Prop :=
  ∀ w : Nat → BitVec 64, r.circuit.Sat w → CallsReturn w r.effects →
    ∀ p, Effect.call p ∈ r.effects → (w p.en).getLsbD 0 = true → (w p.fuelIn).toNat < (w wFuelIn).toNat

theorem fuelStrict_compile (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) :
    FuelStrict (SemReg.compile src) :=
  fun w hsat hret => SemReg.compile_calls_fuel_strict src h1 h64 w hsat hret

/-- **Every call port of every book region descends strictly in fuel.** -/
theorem books_fuel_strict : ∀ b ∈ allSemBooks, ∀ r ∈ b.regions, FuelStrict r := by
  intro b hb r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h64⟩ := allSemBooks_costs b hb s hs
  exact fuelStrict_compile s h1 h64

/-- **Every book region's lanes and enabled call ports carry `en = !0`.** A lane's `en` is a mask,
and a call port whose enable has bit 0 set has enable `!0` and sits in a lane whose `en` is `!0`. -/
theorem books_call_en : ∀ b ∈ allSemBooks, ∀ r ∈ b.regions, ∀ w : Nat → BitVec 64, r.circuit.Sat w →
    IsMaskV (w wEn) ∧
    ∀ p, Effect.call p ∈ r.effects → (w p.en).getLsbD 0 = true →
      w p.en = BitVec.allOnes 64 ∧ w wEn = BitVec.allOnes 64 := by
  intro b hb r hr w hsat
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h64⟩ := allSemBooks_costs b hb s hs
  exact SemReg.compile_call_en s h1 h64 w hsat

/-- **A disabled effect of every book region holds its disabled values.** -/
theorem books_disabled : ∀ b ∈ allSemBooks, ∀ r ∈ b.regions, ∀ w : Nat → BitVec 64, r.circuit.Sat w →
    ∀ e ∈ r.effects, ∀ en, e.enWord? = some en → (w en).getLsbD 0 = false → e.Disabled w := by
  intro b hb r hr w hsat
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h64⟩ := allSemBooks_costs b hb s hs
  exact SemReg.compile_disabled s h1 h64 w hsat

/-- A preamble assignment with `cost = 0`: `en = !0`, `fuel_in = 5`, scan `0`, `ok0 = !0`. -/
def costZeroW : Nat → BitVec 64 := fun i =>
  if i = wEn then BitVec.allOnes 64 else if i = wFuelIn then 5#64
  else if i = wOk0 then BitVec.allOnes 64 else 0#64

/-- `cost = 0` leaves no descent: the preamble holds with `en = !0`, `ok0 = !0` and the running
fuel equal to `fuel_in = 5`, so a first call could pass the caller's own fuel. -/
theorem tooth_cost_zero_no_descent :
    (∀ r ∈ SemReg.preambleRows 0 0, r.Sat costZeroW) ∧ costZeroW wOk0 = BitVec.allOnes 64 ∧
      (SemReg.fuel0 0).eval costZeroW = costZeroW wFuelIn := by
  decide

#assert_std_axioms books_fuel_strict
#assert_std_axioms books_call_en
#assert_std_axioms books_disabled
#assert_std_axioms tooth_cost_zero_no_descent

end PanZk.Zkvm.SemVmFuelDescent
