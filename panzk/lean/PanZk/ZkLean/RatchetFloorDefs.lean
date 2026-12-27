-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.RatchetFloorValues

/-!
# PanZk.ZkLean.RatchetFloorDefs — the types of `Ratchets` are what their declarations say, and its definitions denote Lean's

For each type, that its names stand for what its description says, and that with a motive that is one type its recursor is Lean's. Then `den` goes through each exported body and Lean's
together.
-/

namespace PanZk.ZkLean.RatchetFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.RatchetFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.ParetoRatchetFloor (Step wireReads gateReads gateRows gateSteps perRow total cost steps reads Le Lt Within Same Ratchets)
open PanZk.ZkLean.VaultFloorModel (Pair wireCode wireAt wireAt_code gateCode gateAt gateAt_code gatesCode gatesAt gatesAt_code circuitDescCode circuitDescAt circuitDescAt_code circuitDesc_surj)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## `Wire` -/

theorem isWire : IsData (val M) wireData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, wireData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Wire) rfl,
     fun _ => Data.con_nil (T := Wire) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_nil (T := Wire) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_nil (T := Wire) rfl, trivial⟩ fun _ => rfl

theorem v_wireRec {X : Type} [Rep M X] {R e0 e1 e2 e3 : Expr} {A' : X} {B' : X} {C' : Nat → X} {D' : Nat → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') (h1 : V (val M) ℓ ρ e1 σ B') (h2 : V (val M) ℓ ρ e2 σ C') (h3 : V (val M) ℓ ρ e3 σ D') :
    V (val M) ℓ ρ (.app (.app (.app (.app (.app (.const iWireRec [.succ .zero]) (.lam (k iWire) R)) e0) e1) e2) e3) σ (@Wire.rec (fun _ => X) A' B' C' D' : Wire → X) :=
  Data.v_rec (T := Wire) (S := wireData) (es := [e0, e1, e2, e3]) (hs := [c A', c B', c C', c D']) isWire hR
    ⟨h0, h1, h2, h3, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_wireRec (fun _ => ?_) ?_ ?_ ?_ ?_)

/-! ## `Gate` -/

theorem isGate : IsData (val M) gateData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, gateData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := Wire) fun _ => Data.con_step (A := Wire) fun _ => Data.con_step (A := Wire) fun _ => Data.con_nil (T := Gate) rfl,
     fun _ => Data.con_step (A := Wire) fun _ => Data.con_step (A := Wire) fun _ => Data.con_step (A := Wire) fun _ => Data.con_nil (T := Gate) rfl, trivial⟩ fun _ => rfl

theorem v_gateRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : Wire → Wire → Wire → X} {B' : Wire → Wire → Wire → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') (h1 : V (val M) ℓ ρ e1 σ B') :
    V (val M) ℓ ρ (.app (.app (.app (.const iGateRec [.succ .zero]) (.lam (k iGate) R)) e0) e1) σ (@Gate.rec (fun _ => X) A' B' : Gate → X) :=
  Data.v_rec (T := Gate) (S := gateData) (es := [e0, e1]) (hs := [c A', c B']) isGate hR
    ⟨h0, h1, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_gateRec (fun _ => ?_) ?_ ?_)

/-! ## `Gates` -/

theorem isGates : IsData (val M) gatesData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, gatesData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Gates) rfl,
     fun _ => Data.con_step (A := Gate) fun _ => Data.con_step (A := Gates) fun _ => Data.con_nil (T := Gates) rfl, trivial⟩ fun _ => rfl

theorem v_gatesRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : X} {B' : Gate → Gates → X → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') (h1 : V (val M) ℓ ρ e1 σ B') :
    V (val M) ℓ ρ (.app (.app (.app (.const iGatesRec [.succ .zero]) (.lam (k iGates) R)) e0) e1) σ (@Gates.rec (fun _ => X) A' B' : Gates → X) :=
  Data.v_rec (T := Gates) (S := gatesData) (es := [e0, e1]) (hs := [c A', c B']) isGates hR
    ⟨h0, h1, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_gatesRec (fun _ => ?_) ?_ ?_)

/-! ## `CircuitDesc` -/

theorem isCircuitDesc : IsData (val M) circuitDescData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, circuitDescData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := Nat) fun _ => Data.con_step (A := Gates) fun _ => Data.con_nil (T := CircuitDesc) rfl, trivial⟩ fun _ => rfl

theorem v_circuitDescRec {X : Type} [Rep M X] {R e0 : Expr} {A' : Nat → Gates → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') :
    V (val M) ℓ ρ (.app (.app (.const iCircuitDescRec [.succ .zero]) (.lam (k iCircuitDesc) R)) e0) σ (@CircuitDesc.rec (fun _ => X) A' : CircuitDesc → X) :=
  Data.v_rec (T := CircuitDesc) (S := circuitDescData) (es := [e0]) (hs := [c A']) isCircuitDesc hR
    ⟨h0, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_circuitDescRec (fun _ => ?_) ?_)

/-! ## `Step` -/

theorem isStep : IsData (val M) stepData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, stepData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := CircuitDesc) fun _ => Data.con_step (A := CircuitDesc) fun _ => Data.con_nil (T := Step) rfl, trivial⟩ fun _ => rfl

theorem v_stepRec {X : Type} [Rep M X] {R e0 : Expr} {A' : CircuitDesc → CircuitDesc → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') :
    V (val M) ℓ ρ (.app (.app (.const iStepRec [.succ .zero]) (.lam (k iStep) R)) e0) σ (@Step.rec (fun _ => X) A' : Step → X) :=
  Data.v_rec (T := Step) (S := stepData) (es := [e0]) (hs := [c A']) isStep hR
    ⟨h0, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_stepRec (fun _ => ?_) ?_)

/-! ## The definitions -/

theorem d_mul : V (val M) ℓ ρ mulBody σ mul := by
  delta mulBody mul; den
theorem d_wireVal : V (val M) ℓ ρ wireValBody σ wireVal := by
  delta wireValBody wireVal; den
theorem d_gateSat (hN : 0 < N) : V (val M) ℓ ρ gateSatBody σ gateSat := by
  delta gateSatBody gateSat; den
theorem d_gatesSat (hN : 0 < N) : V (val M) ℓ ρ gatesSatBody σ gatesSat := by
  delta gatesSatBody gatesSat; den
theorem d_rowsSat (hN : 0 < N) : V (val M) ℓ ρ rowsSatBody σ rowsSat := by
  delta rowsSatBody rowsSat; den
theorem d_circuitSat (hN : 0 < N) : V (val M) ℓ ρ circuitSatBody σ CircuitSat := by
  delta circuitSatBody CircuitSat; den
theorem d_within : V (val M) ℓ ρ withinBody σ Within := by
  delta withinBody Within; den
theorem d_same : V (val M) ℓ ρ sameBody σ Same := by
  delta sameBody Same; den
theorem d_lt : V (val M) ℓ ρ ltBody σ Lt := by
  delta ltBody Lt; den
theorem d_perRow : V (val M) ℓ ρ perRowBody σ perRow := by
  delta perRowBody perRow; den
theorem d_total : V (val M) ℓ ρ totalBody σ total := by
  delta totalBody total; den
theorem d_gateRows : V (val M) ℓ ρ gateRowsBody σ gateRows := by
  delta gateRowsBody gateRows; den
theorem d_cost : V (val M) ℓ ρ costBody σ cost := by
  delta costBody cost; den
theorem d_le : V (val M) ℓ ρ leBody σ Le := by
  delta leBody Le; den
theorem d_gateSteps : V (val M) ℓ ρ gateStepsBody σ gateSteps := by
  delta gateStepsBody gateSteps; den
theorem d_steps : V (val M) ℓ ρ stepsBody σ steps := by
  delta stepsBody steps; den
theorem d_wireReads : V (val M) ℓ ρ wireReadsBody σ wireReads := by
  delta wireReadsBody wireReads; den
theorem d_gateReads : V (val M) ℓ ρ gateReadsBody σ gateReads := by
  delta gateReadsBody gateReads; den
theorem d_reads : V (val M) ℓ ρ readsBody σ reads := by
  delta readsBody reads; den
theorem d_ratchets (hN : 0 < N) : V (val M) ℓ ρ ratchetsBody σ Ratchets := by
  delta ratchetsBody Ratchets; den

end PanZk.ZkLean.RatchetFloorModel
