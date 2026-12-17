-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitSound

/-!
# The ExitP extra kernel computes the forms read off the dummy rounds

`P3ExitTape.kernel` is the straight-line program `P3ExitRegular.extra` runs
after the round evaluator: operation `k` writes register `119 + k`, and the
result registers `offset` and `linearAt` are added to the round evaluator's
constant and matrix. This file proves what those two registers hold.

* `kernelRegs u v g` is what the 119 input registers must hold for a gate
  point `u` (20 coordinates), table point `v` (20) and `gamma`: zero, one,
  `u`, `v`, `gamma` at 2 to 42; the offset weights 25 to 28 of `u[6:11]` and
  of `v[6:11]` at 43 to 50; the 64 rotation correlations
  `Σ_i U[(i + s) % 64] V[i]` of the bit points at 51 to 114; and four
  contractions over the dummy ports' rows `r + 3`, `r < 24`, of the round
  coordinates `u[15:20]`, `v[15:20]`: `Σ_r U_{r+3} V_{r+3}` (115),
  `Σ_r U_{r+3} V_{r+4}` (116), `Σ_r U_{r+3}` (117), and `Σ_r U_{r+3}` times
  the bit weights of round constant `r` on `u[0:6]` (118).
* `kernel_registers`: for any input values with zero and one in registers 0
  and 1, the two result registers of `kernel` hold `kernelNaive` evaluated on
  the inputs and the two equality tables of `kernelPoints`, in every
  commutative ring of characteristic two. `kernelProposal` enters only
  through `Form.checked`.

`P3ExitDummy.kernel_dummy` proves that at `kernelRegs` the
two registers are the share of the round gates of ports 22 and 23 in
`exitRoundConst` and `exitRoundMatrix`. That the EVM fills registers 115 to
118 as `kernelRegs` says is not proved here.
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph

section Ring
variable {R : Type} [LawfulCommRing R]

/-- The kernel's table entries: its inputs, then the equality tables of
`kernelPoints`. -/
def kernelVal (inp : Nat → R) : Nat → Nat → R := ptsVal kernelInputs kernelPoints inp

/-- The two compiled kernel nodes hold `kernelNaive`. -/
theorem kernelCompile_spec (two : ∀ x : R, add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {c m : Nat} {dag : Dag} (h : kernelCompile.run {} = ((c, m), dag)) :
    den kernelInputs dag.ops inp c = kernelNaive.1.eval (kernelVal inp) ∧
      den kernelInputs dag.ops inp m = kernelNaive.2.eval (kernelVal inp) := by
  unfold kernelCompile at h
  rw [run_bind] at h
  rcases hT : (kernelPoints.mapM (eqT kernelInputs)).run {} with ⟨tables, d₁⟩
  obtain ⟨w₁, -, len, hold⟩ := tables_spec two hi kernelPoints (by decide) {} tables d₁
    (wf_empty (by decide)) hT
  rw [hT, run_bind] at h
  have hl := fun t i => lookup_pts (d := d₁) hi (show 2 ≤ kernelInputs by decide) len hold t i
  have hf : (fun t i => den kernelInputs d₁.ops inp (lookup kernelInputs tables t i)) = kernelVal inp :=
    funext fun t => funext fun i => (hl t i).2
  rcases hC : (offsetForm.run kernelInputs (lookup kernelInputs tables)).run d₁ with ⟨c', d₂⟩
  obtain ⟨w₂, e₂, l₂, v₂⟩ := run_spec two hi d₁ (lookup kernelInputs tables) (fun t i => (hl t i).1)
    offsetForm d₁ w₁ (Ext.refl _) c' d₂ hC
  rw [hC, run_bind] at h
  rcases hM : (linearForm.run kernelInputs (lookup kernelInputs tables)).run d₂ with ⟨m', d₃⟩
  obtain ⟨-, e₃, -, v₃⟩ := run_spec two hi d₁ (lookup kernelInputs tables) (fun t i => (hl t i).1)
    linearForm d₂ w₂ e₂ m' d₃ hM
  rw [hM] at h
  simp only [StateT.run, pure, StateT.pure] at h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  rw [hf] at v₂ v₃
  refine ⟨(den_ext e₃ inp c' l₂).trans ?_, v₃.trans ?_⟩
  · rw [v₂, offsetForm, Form.checked_eval two]
  · rw [linearForm, Form.checked_eval two]

/-- The operations `P3ExitRegular.extra` runs, as a `den` operation list
(opcode 1 a product). -/
def kernelOps : Array (Bool × Nat × Nat) := (kernel.ops.map fun o => (o.1 == 1, o.2)).toArray

/-- **The extra kernel's two result registers hold `kernelNaive`**: in every
commutative ring of characteristic two, for input values with zero and one
in registers 0 and 1, register `offset` of `kernel` holds the first form of
`kernelNaive` and register `linearAt` the second, over the inputs and the
equality tables of `kernelPoints`. -/
theorem kernel_registers (two : ∀ x : R, add x x = zero) (inp : Nat → R) (hi : Inputs inp) :
    den kernelInputs kernelOps inp kernel.offset = kernelNaive.1.eval (kernelVal inp) ∧
      den kernelInputs kernelOps inp kernel.linearAt = kernelNaive.2.eval (kernelVal inp) := by
  rcases hK : kernelCompile.run {} with ⟨⟨c, m⟩, dag⟩
  have hops : kernelOps = dag.ops := by
    unfold kernelOps kernel
    rw [hK]
    show ((dag.ops.toList.map fun (k, a, b) => ((if k then 1 else 0 : Nat), a, b)).map
      fun o => (o.1 == 1, o.2)).toArray = dag.ops
    rw [List.map_map]
    conv => rhs; rw [← Array.toArray_toList (xs := dag.ops)]
    refine congrArg List.toArray ?_
    conv => rhs; rw [← List.map_id dag.ops.toList]
    apply List.map_congr_left
    intro ⟨k, a, b⟩ _
    cases k <;> rfl
  have hc : kernel.offset = c := by unfold kernel; rw [hK]
  have hm : kernel.linearAt = m := by unfold kernel; rw [hK]
  rw [hops, hc, hm]
  exact kernelCompile_spec two hi hK

end Ring

/-! ## What the input registers hold -/

section Domain
variable {R : Type} [LawfulIntegralDomain R]

/-- `Σ_{b < 64}` the bit weights of the set bits of `c` on a bit point. -/
def bitsOn (c : BitVec 64) (pt : List R) : R :=
  total ((List.range 64).map fun b => mul (bitVal (c.getLsbD b)) (tab pt b))

/-- **The 119 kernel inputs** for a gate point `u`, a table point `v` and
`gamma`, as `P3ExitRegular.extra` must place them. Registers 115 to 118 are
the round contractions over the dummy rows `r + 3` of `u[15:20]` and
`v[15:20]`, rounds 0 to 23. -/
def kernelRegs (u v : List R) (g : R) (n : Nat) : R :=
  let U := tab ((u.drop 15).take 5)
  let V := tab ((v.drop 15).take 5)
  if n = 0 then zero
  else if n = 1 then one
  else if n < 22 then u.getD (n - 2) zero
  else if n < 42 then v.getD (n - 22) zero
  else if n = 42 then g
  else if n < 47 then tab ((u.drop 6).take 5) (25 + (n - 43))
  else if n < 51 then tab ((v.drop 6).take 5) (25 + (n - 47))
  else if n < 115 then
    total ((List.range 64).map fun i => mul (tab (u.take 6) ((i + (n - 51)) % 64)) (tab (v.take 6) i))
  else if n = 115 then total ((List.range 24).map fun r => mul (U (r + 3)) (V (r + 3)))
  else if n = 116 then total ((List.range 24).map fun r => mul (U (r + 3)) (V (r + 4)))
  else if n = 117 then total ((List.range 24).map fun r => U (r + 3))
  else if n = 118 then
    total ((List.range 24).map fun r => mul (U (r + 3)) (bitsOn (rcAt 22 r) (u.take 6)))
  else zero

theorem kernelRegs_lawful (u v : List R) (g : R) : Inputs (kernelRegs u v g) := ⟨rfl, rfl⟩

/-- `kernel_registers` at the kernel inputs of a transcript point. -/
theorem kernel_at_point (two : ∀ x : R, add x x = zero) (u v : List R) (g : R) :
    den kernelInputs kernelOps (kernelRegs u v g) kernel.offset =
        kernelNaive.1.eval (kernelVal (kernelRegs u v g)) ∧
      den kernelInputs kernelOps (kernelRegs u v g) kernel.linearAt =
        kernelNaive.2.eval (kernelVal (kernelRegs u v g)) :=
  kernel_registers two _ (kernelRegs_lawful u v g)

end Domain

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms kernelCompile_spec kernel_registers kernel_at_point
