-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv.Checked1
import PanZk.ZkHol.HolBaseEnv.Checked2
import PanZk.ZkHol.HolBaseEnv.Checked3
import PanZk.ZkHol.HolBaseEnv.Checked4
import PanZk.ZkHol.HolBaseEnv.Checked5

/-!
# HOL's base axioms are theorems of `PanZk.ZkLean` over equality and choice

`baseEnv_checked`: the kernel accepts every declaration of `HolBaseEnv.baseDecls` in the environment before it. `ax_proved`: so each
axiom of the base has a proof term there.
-/

namespace PanZk.ZkHol.HolBaseEnv

open PanZk.ZkLean

set_option autoImplicit false

/-- **Each declaration of `baseEnv` was accepted by the kernel in the environment before it.** -/
theorem baseEnv_checked : baseDecls.length = 32 ∧ ∀ i < 32, accepts (envBefore i) (baseDecls.getD i default) = true := by
  refine ⟨by decide, fun i h => ?_⟩
  match i with
  | 0 => exact accepted0
  | 1 => exact accepted1
  | 2 => exact accepted2
  | 3 => exact accepted3
  | 4 => exact accepted4
  | 5 => exact accepted5
  | 6 => exact accepted6
  | 7 => exact accepted7
  | 8 => exact accepted8
  | 9 => exact accepted9
  | 10 => exact accepted10
  | 11 => exact accepted11
  | 12 => exact accepted12
  | 13 => exact accepted13
  | 14 => exact accepted14
  | 15 => exact accepted15
  | 16 => exact accepted16
  | 17 => exact accepted17
  | 18 => exact accepted18
  | 19 => exact accepted19
  | 20 => exact accepted20
  | 21 => exact accepted21
  | 22 => exact accepted22
  | 23 => exact accepted23
  | 24 => exact accepted24
  | 25 => exact accepted25
  | 26 => exact accepted26
  | 27 => exact accepted27
  | 28 => exact accepted28
  | 29 => exact accepted29
  | 30 => exact accepted30
  | 31 => exact accepted31
  | _ + 32 => omega

/-- So an axiom of the base has a proof, over equality and choice alone. -/
theorem ax_proved (i : Nat) (h : i < 32) {n : Nat} {ty v : Expr} (e : baseDecls.getD i default = .thm n [] ty v) :
    HasType ⟨envBefore i, []⟩ [] v ty ∧ ∃ u, Level.isZero u = true ∧ HasType ⟨envBefore i, []⟩ [] ty (.sort u) := by
  have a := baseEnv_checked.2 i h
  rw [e] at a
  simp only [accepts] at a
  split at a
  · rename_i c _
    obtain ⟨env', he⟩ := Option.isSome_iff_exists.mp a
    have s := checkDeclCert_sound _ _ _ _ he
    exact ⟨s.2.1, s.1⟩
  · cases a

end PanZk.ZkHol.HolBaseEnv

#assert_std_axioms PanZk.ZkHol.HolBaseEnv.baseEnv_checked PanZk.ZkHol.HolBaseEnv.ax_proved
