-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorLists
import PanZk.ZkLean.VaultFloorCases
import PanZk.ZkLean.VaultFloorLogic

/-!
# PanZk.ZkLean.VaultFloorDefs — each definition under `VaultAdmits` denotes the Lean definition it was exported from

`d_add … d_vaultAdmits` go through the exported bodies as Lean's own are built: the same applications, abstractions, recursors and
connectives.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelModel PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc add mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim Bits num capOf Allows VaultSafe VaultLive VaultAdmits)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem v_add : V (val M) ℓ ρ (k iAdd) σ add := v_const rfl
theorem v_numC : V (val M) ℓ ρ (k iNum) σ num := v_const rfl
theorem v_mul : V (val M) ℓ ρ (k iMul) σ mul := v_const rfl
theorem v_wireVal : V (val M) ℓ ρ (k iWireVal) σ wireVal := v_const rfl
theorem v_gateSat : V (val M) ℓ ρ (k iGateSat) σ gateSat := v_const rfl
theorem v_gatesSat : V (val M) ℓ ρ (k iGatesSat) σ gatesSat := v_const rfl
theorem v_rowsSat : V (val M) ℓ ρ (k iRowsSat) σ rowsSat := v_const rfl
theorem v_circuitSat : V (val M) ℓ ρ (k iCircuitSat) σ CircuitSat := v_const rfl
theorem v_capOf : V (val M) ℓ ρ (k iCapOf) σ capOf := v_const rfl
theorem v_allows : V (val M) ℓ ρ (k iAllows) σ Allows := v_const rfl
theorem v_vaultSafe : V (val M) ℓ ρ (k iVaultSafe) σ VaultSafe := v_const rfl
theorem v_vaultLive : V (val M) ℓ ρ (k iVaultLive) σ VaultLive := v_const rfl

/-- Numbers by number, and tables of them. -/
theorem ty_nn : IsT (val M) ℓ ρ (.forallE (k iNat) (k iNat)) σ (Nat → Nat) := is_fn ty_nat fun _ => ty_nat
theorem ty_nnn : IsT (val M) ℓ ρ (.forallE (k iNat) (.forallE (k iNat) (k iNat))) σ (Nat → Nat → Nat) := is_fn ty_nat fun _ => ty_nn

theorem d_add : V (val M) ℓ ρ addBody σ add :=
  v_lam (h_ty ty_nat) fun a : Nat => v_lam (h_ty ty_nat) fun b : Nat =>
    v_app (v_natRec (X := Nat) (a := a) (g := fun _ r => Nat.succ r) (fun _ => ty_nat) (v_var rfl)
      (v_lam (h_ty ty_nat) fun _ : Nat => v_lam (h_ty ty_nat) fun _ : Nat => v_app v_succ (v_var rfl))) (v_var (t := b) rfl)

theorem d_num : V (val M) ℓ ρ numBody σ num :=
  v_lam (h_ty ty_bits) fun b : Bits =>
    v_app (v_bitsRec (X := Nat) (a := 0) (F := fun _ r => add r r) (G := fun _ r => Nat.succ (add r r)) (fun _ => ty_nat) v_zero
      (v_lam (h_ty ty_bits) fun _ : Bits => v_lam (h_ty ty_nat) fun r : Nat => v_app (v_app v_add (v_var (t := r) rfl)) (v_var (t := r) rfl))
      (v_lam (h_ty ty_bits) fun _ : Bits => v_lam (h_ty ty_nat) fun r : Nat => v_app v_succ (v_app (v_app v_add (v_var (t := r) rfl)) (v_var (t := r) rfl))))
      (v_var (t := b) rfl)

theorem d_mul : V (val M) ℓ ρ mulBody σ mul :=
  v_lam (h_ty ty_nat) fun a : Nat => v_lam (h_ty ty_nat) fun b : Nat =>
    v_app (v_natRec (X := Nat) (a := 0) (g := fun _ r => add r a) (fun _ => ty_nat) v_zero
      (v_lam (h_ty ty_nat) fun _ : Nat => v_lam (h_ty ty_nat) fun r : Nat => v_app (v_app v_add (v_var (t := r) rfl)) (v_var (t := a) rfl))) (v_var (t := b) rfl)

theorem d_wireVal : V (val M) ℓ ρ wireValBody σ wireVal :=
  v_lam (h_ty ty_nat) fun i : Nat => v_lam (h_ty ty_nat) fun o : Nat => v_lam (h_ty ty_nn) fun w : Nat → Nat => v_lam (h_ty ty_wire) fun x : Wire =>
    v_app (v_wireRec (X := Nat) (I := i) (O := o) (F := w) (G := fun n => n) (fun _ => ty_nat) (v_var rfl) (v_var rfl) (v_var rfl)
      (v_lam (h_ty ty_nat) fun _ : Nat => v_var rfl)) (v_var (t := x) rfl)

/-- `wireVal i o w x`, from their places. -/
theorem v_wire {ei eo ew ex : Expr} {i o : Nat} {w : Nat → Nat} {x : Wire} (hi : V (val M) ℓ ρ ei σ i) (ho : V (val M) ℓ ρ eo σ o) (hw : V (val M) ℓ ρ ew σ w)
    (hx : V (val M) ℓ ρ ex σ x) : V (val M) ℓ ρ (.app (.app (.app (.app (k iWireVal) ei) eo) ew) ex) σ (wireVal i o w x) :=
  v_app (v_app (v_app (v_app v_wireVal hi) ho) hw) hx

theorem d_gateSat (hN : 0 < N) : V (val M) ℓ ρ gateSatBody σ gateSat :=
  v_lam (h_ty ty_nat) fun i : Nat => v_lam (h_ty ty_nat) fun o : Nat => v_lam (h_ty ty_nn) fun w : Nat → Nat => v_lam (h_ty ty_gate) fun g : Gate =>
    v_app (v_gateRec (X := Prop) (F := fun a b d => mul (wireVal i o w a) (wireVal i o w b) = wireVal i o w d)
        (G := fun a b d => add (wireVal i o w a) (wireVal i o w b) = wireVal i o w d) (fun _ => is_prop hN)
      (v_lam (h_ty ty_wire) fun a : Wire => v_lam (h_ty ty_wire) fun b : Wire => v_lam (h_ty ty_wire) fun d : Wire =>
        v_eq ty_nat (v_app (v_app v_mul (v_wire (x := a) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl))) (v_wire (x := b) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl)))
          (v_wire (x := d) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl)))
      (v_lam (h_ty ty_wire) fun a : Wire => v_lam (h_ty ty_wire) fun b : Wire => v_lam (h_ty ty_wire) fun d : Wire =>
        v_eq ty_nat (v_app (v_app v_add (v_wire (x := a) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl))) (v_wire (x := b) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl)))
          (v_wire (x := d) (v_var rfl) (v_var rfl) (v_var rfl) (v_var rfl)))) (v_var (t := g) rfl)

theorem d_gatesSat (hN : 0 < N) : V (val M) ℓ ρ gatesSatBody σ gatesSat :=
  v_lam (h_ty ty_nat) fun i : Nat => v_lam (h_ty ty_nat) fun o : Nat => v_lam (h_ty ty_nn) fun w : Nat → Nat => v_lam (h_ty ty_gates) fun gs : Gates =>
    v_app (v_gatesRec (X := Prop) (a := True) (f := fun g _ ih => And (gateSat i o w g) ih) (fun _ => is_prop hN) v_true
      (v_lam (h_ty ty_gate) fun g : Gate => v_lam (h_ty ty_gates) fun _ : Gates => v_lam (h_ty (is_prop hN)) fun ih : Prop =>
        v_and (v_app (v_app (v_app (v_app v_gateSat (v_var (t := i) rfl)) (v_var (t := o) rfl)) (v_var (t := w) rfl)) (v_var (t := g) rfl))
          (v_var (t := ih) rfl))) (v_var (t := gs) rfl)

theorem d_rowsSat (hN : 0 < N) : V (val M) ℓ ρ rowsSatBody σ rowsSat :=
  v_lam (h_ty ty_gates) fun gs : Gates => v_lam (h_ty ty_nnn) fun w : Nat → Nat → Nat => v_lam (h_ty ty_nat) fun n : Nat => v_lam (h_ty ty_nat) fun a : Nat =>
    h_eq (v_app (v_natRec (X := Nat → Prop) (a := fun b => a = b) (g := fun j ih b => ∃ m, And (ih m) (gatesSat m b (w j) gs))
      (fun _ => is_fn ty_nat fun _ => is_prop hN)
      (v_lam (h_ty ty_nat) fun b : Nat => v_eq ty_nat (v_var (t := a) rfl) (v_var (t := b) rfl))
      (v_lam (h_ty ty_nat) fun j : Nat => v_lam (h_ty (is_fn ty_nat fun _ => is_prop hN)) fun ih : Nat → Prop => v_lam (h_ty ty_nat) fun b : Nat =>
        v_ex (P := fun m => And (ih m) (gatesSat m b (w j) gs)) ty_nat (v_lam (h_ty ty_nat) fun m : Nat =>
          v_and (v_app (v_var (t := ih) rfl) (v_var (t := m) rfl))
            (v_app (v_app (v_app (v_app v_gatesSat (v_var (t := m) rfl)) (v_var (t := b) rfl)) (v_app (v_var (t := w) rfl) (v_var (t := j) rfl)))
              (v_var (t := gs) rfl))))) (v_var (t := n) rfl)) rfl rfl

theorem d_circuitSat (hN : 0 < N) : V (val M) ℓ ρ circuitSatBody σ CircuitSat :=
  v_lam (h_ty ty_circuit) fun vk : CircuitDesc => v_lam (h_ty ty_nat) fun i : Nat => v_lam (h_ty ty_nat) fun o : Nat => v_lam (h_ty ty_nnn) fun w : Nat → Nat → Nat =>
    h_eq (v_app (v_pairRec isCircuit (X := Prop) (g := fun rows gs => rowsSat gs w rows i o) (fun _ => is_prop hN)
      (v_lam (h_ty ty_nat) fun rows : Nat => v_lam (h_ty ty_gates) fun gs : Gates =>
        v_app (v_app (v_app (v_app (v_app v_rowsSat (v_var (t := gs) rfl)) (v_var (t := w) rfl)) (v_var (t := rows) rfl)) (v_var (t := i) rfl)) (v_var (t := o) rfl)))
      (v_var (t := vk) rfl)) (by cases vk; rfl) rfl

theorem d_capOf : V (val M) ℓ ρ capOfBody σ capOf :=
  v_lam (h_ty ty_floor) fun f : FloorSpec =>
    h_eq (v_app (v_pairRec isFloor (X := Nat) (g := fun u c => mul u c) (fun _ => ty_nat)
      (v_lam (h_ty ty_nat) fun u : Nat => v_lam (h_ty ty_nat) fun c : Nat => v_app (v_app v_mul (v_var (t := u) rfl)) (v_var (t := c) rfl)))
      (v_var (t := f) rfl)) (by cases f; rfl) rfl

theorem d_allows : V (val M) ℓ ρ allowsBody σ Allows :=
  v_lam (h_ty ty_floor) fun f : FloorSpec => v_lam (h_ty ty_nat) fun i : Nat => v_lam (h_ty ty_nat) fun o : Nat =>
    v_ex (P := fun w => And (add i w = o) (∃ room, add w room = capOf f)) ty_nat (v_lam (h_ty ty_nat) fun w : Nat =>
      v_and (v_eq ty_nat (v_app (v_app v_add (v_var (t := i) rfl)) (v_var (t := w) rfl)) (v_var (t := o) rfl))
        (v_ex (P := fun room => add w room = capOf f) ty_nat (v_lam (h_ty ty_nat) fun room : Nat =>
          v_eq ty_nat (v_app (v_app v_add (v_var (t := w) rfl)) (v_var (t := room) rfl)) (v_app v_capOf (v_var (t := f) rfl)))))

theorem d_vaultSafe : V (val M) ℓ ρ vaultSafeBody σ VaultSafe :=
  v_lam (h_ty ty_floor) fun f : FloorSpec => v_lam (h_ty ty_circuit) fun vk : CircuitDesc =>
    v_all (P := fun i => ∀ o wit, CircuitSat vk i o wit → Allows f i o) ty_nat fun i : Nat =>
      v_all (P := fun o => ∀ wit, CircuitSat vk i o wit → Allows f i o) ty_nat fun o : Nat =>
        v_all (P := fun wit => CircuitSat vk i o wit → Allows f i o) ty_nnn fun wit : Nat → Nat → Nat =>
          v_imp (v_app (v_app (v_app (v_app v_circuitSat (v_var (t := vk) rfl)) (v_var (t := i) rfl)) (v_var (t := o) rfl)) (v_var (t := wit) rfl))
            fun _ => v_app (v_app (v_app v_allows (v_var (t := f) rfl)) (v_var (t := i) rfl)) (v_var (t := o) rfl)

theorem d_vaultLive : V (val M) ℓ ρ vaultLiveBody σ VaultLive :=
  v_lam (h_ty ty_circuit) fun vk : CircuitDesc =>
    v_all (P := fun i => ∃ w, ∃ wit, CircuitSat vk i (add i (Nat.succ w)) wit) ty_nat fun i : Nat =>
      v_ex (P := fun w => ∃ wit, CircuitSat vk i (add i (Nat.succ w)) wit) ty_nat (v_lam (h_ty ty_nat) fun w : Nat =>
        v_ex (P := fun wit => CircuitSat vk i (add i (Nat.succ w)) wit) ty_nnn (v_lam (h_ty ty_nnn) fun wit : Nat → Nat → Nat =>
          v_app (v_app (v_app (v_app v_circuitSat (v_var (t := vk) rfl)) (v_var (t := i) rfl))
            (v_app (v_app v_add (v_var (t := i) rfl)) (v_app v_succ (v_var (t := w) rfl)))) (v_var (t := wit) rfl)))

theorem d_vaultAdmits (hN : 0 < N) : V (val M) ℓ ρ vaultAdmitsBody σ VaultAdmits :=
  v_lam (h_ty ty_claim) fun cl : Claim =>
    h_eq (v_app (v_pairRec isClaim (X := Prop) (g := fun f vk => And (VaultSafe f vk) (VaultLive vk)) (fun _ => is_prop hN)
      (v_lam (h_ty ty_floor) fun f : FloorSpec => v_lam (h_ty ty_circuit) fun vk : CircuitDesc =>
        v_and (v_app (v_app v_vaultSafe (v_var (t := f) rfl)) (v_var (t := vk) rfl)) (v_app v_vaultLive (v_var (t := vk) rfl))))
      (v_var (t := cl) rfl)) (by cases cl; rfl) rfl

end PanZk.ZkLean.VaultFloorModel
