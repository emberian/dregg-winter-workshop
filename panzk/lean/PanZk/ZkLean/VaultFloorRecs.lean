-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorValues

/-!
# PanZk.ZkLean.VaultFloorRecs — the types of `VaultAdmits` are what their declarations say

For each type, that its names stand for what its description says (`isWire` …), from which `PanZk.ZkLean.KernelData` has its recursor and the
recursor's rules, and that with a motive that is one type the recursor is Lean's (`v_wireRec` …).
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.VaultFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim capOf Allows VaultSafe VaultLive VaultAdmits)
open Rep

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

/-! ## `FloorSpec` -/

theorem isFloorSpec : IsData (val M) floorSpecData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, floorSpecData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := Nat) fun _ => Data.con_step (A := Nat) fun _ => Data.con_nil (T := FloorSpec) rfl, trivial⟩ fun _ => rfl

theorem v_floorSpecRec {X : Type} [Rep M X] {R e0 : Expr} {A' : Nat → Nat → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') :
    V (val M) ℓ ρ (.app (.app (.const iFloorSpecRec [.succ .zero]) (.lam (k iFloorSpec) R)) e0) σ (@FloorSpec.rec (fun _ => X) A' : FloorSpec → X) :=
  Data.v_rec (T := FloorSpec) (S := floorSpecData) (es := [e0]) (hs := [c A']) isFloorSpec hR
    ⟨h0, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_floorSpecRec (fun _ => ?_) ?_)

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

/-! ## `Claim` -/

theorem isClaim : IsData (val M) claimData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, claimData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := FloorSpec) fun _ => Data.con_step (A := CircuitDesc) fun _ => Data.con_nil (T := Claim) rfl, trivial⟩ fun _ => rfl

theorem v_claimRec {X : Type} [Rep M X] {R e0 : Expr} {A' : FloorSpec → CircuitDesc → X}
    (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (h0 : V (val M) ℓ ρ e0 σ A') :
    V (val M) ℓ ρ (.app (.app (.const iClaimRec [.succ .zero]) (.lam (k iClaim) R)) e0) σ (@Claim.rec (fun _ => X) A' : Claim → X) :=
  Data.v_rec (T := Claim) (S := claimData) (es := [e0]) (hs := [c A']) isClaim hR
    ⟨h0, trivial⟩ fun t => by cases t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_claimRec (fun _ => ?_) ?_)

end PanZk.ZkLean.VaultFloorModel
