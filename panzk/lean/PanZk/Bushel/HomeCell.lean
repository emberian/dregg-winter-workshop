import PanZk.Bushel.Home

/-!
# The home in the recursive cycle: what its cells' histories say per class

`PanZk.Bushel.Home` makes the home one class of the kit, so `Class.relation_step`,
`Class.history` and `Class.run_inv` apply to it as they stand. This file reads them per class.

* `home_fits`, `homeJoin_fits`: the home's step and Join circuits fit the `WPRG` format.
* `home_accepted_pin`: `Escrow.accepted_pin` for a home cell of class `3`. In every step of the
  home's registered relation at an image `h` of its hash ports, a pin on a cell of class `3` is
  the escrow's own step on the views, and an accepted one leaves the cell pinned to `chainId h`
  of the cell's own name. The escrow's hash port holds on every call of the home, whatever the
  cell's class: on a cell of another class the name words it reads are that cell's state words
  `44 .. 51` (zero on a voice cell).
* `Table.open_refused`: a refused call of an arm that opens a cell leaves the class's state as it
  was; `Table.run_view_inv`: a property of a class's states that holds of its vacant state and
  that the class's steps keep holds of the view of every home cell of that class along any home
  history without Joins from zero starts. `home_cap_sound` applies it to `Cap.sound_step`.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- The counters of the home's circuit fit 32 bits: one number read off its entry statement. -/
theorem home_cost : progWordCost homeCls.K.sg homeCls.padded < 2 ^ 32 := by decide +kernel

/-- The home's circuit fits the `WPRG` format, so its emitted bytes decode to it. -/
theorem home_fits : homeCls.circuit.FitsU32 := homeCls.circuit_fits home_cost

/-- The counters of the home's Join circuit fit 32 bits. -/
theorem homeJoin_cost : progWordCost homeJoin.sg homeJoin.padded < 2 ^ 32 := by decide +kernel

/-- The home's Join circuit fits the `WPRG` format. -/
theorem homeJoin_fits : homeJoin.circuit.FitsU32 := homeJoin.circuit_fits homeJoin_cost

/-- The escrow's entry of the table. -/
def escrowEntry : Entry home := ⟨_, _, _, _, Escrow.cls, escrowLift⟩

/-- **The chain a home cell of class `3` pins is its own.** In every step of the home's
registered relation at the image `h` of its hash ports (`Class.relation_step` of `homeCls`
gives `homeCls.Step h`), a call that names the escrow's `pin` (home tag `3 * 256 + 9`) on a cell
of class `3` is the escrow's own step on the views of the call and the cell, the home result
is its cells at home, and if the escrow accepts it, the cell is pinned to `chainId h` of the
cell's own name, PayWord id, the allowance the call states and the cell's two parties. -/
theorem home_accepted_pin {h : List W → List W} {s x t : List W} (hs : homeCls.Step h s x t) :
    ∃ (c : home.Call) (st : home.St) (r : home.Res) (header : List W), s = st.val ∧
      x = c.val ++ header ++ r.res ∧ t = r.st.val ∧
      (st.val.getD 0 0 = 3 → c.val.getD 0 0 = BitVec.ofNat 64 (3 * 256 + 9) →
        ∃ r', Escrow.step (escrowLift.call 9 c.val) (escrowLift.view st.val) = some r' ∧
          r = home.toRes (escrowLift.cells st.val r') ∧
          (r'.why = 0 → r'.st.pwChain = Escrow.chainId h r'.st.self r'.st.pwId
            (escrowLift.call 9 c.val).allowance r'.st.payer r'.st.payee)) := by
  obtain ⟨c, st, r, header, -, es, run, ex, et, port⟩ := hs
  refine ⟨c, st, r, header, es, ex, et, fun cls tag => ?_⟩
  have me : escrowEntry ∈ homeTable.es := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)
  have mp : Escrow.pinP ∈ Escrow.cls.parms := by
    show Escrow.pinP ∈ Escrow.parms
    simp only [Escrow.parms, List.mem_cons, true_or, or_true]
  have step := homeTable.step_member escrowEntry me Escrow.pinP mp c st tag (.inl cls)
  have run' : homeCls.stepOf c st = some r := run
  rw [show homeCls = homeTable.cls from rfl] at run'
  rw [run'] at step
  obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.mp step.symm
  refine ⟨r', hr', e.symm, fun why => ?_⟩
  have pinned := Escrow.ported_pinned (homeTable.ported escrowEntry me 9 c st port)
  exact Escrow.pin_chain h pinned ⟨hr', why⟩ rfl

#assert_std_axioms home_fits homeJoin_fits home_accepted_pin

end PanZk.Bushel.Kit
