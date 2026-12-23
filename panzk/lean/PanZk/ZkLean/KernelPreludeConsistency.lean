-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelPreludeModel
import PanZk.ZkLean.KernelConsistency

/-!
# PanZk.ZkLean.KernelPreludeConsistency — from a set model of an environment to what its derivations say

* `falseE_no_proof`: with a set model of `N` universes no derivation that types only sorts below `N` proves `∀ P : Prop, P`.
* `prop_of_proof`: one that proves a term which denotes the proposition `P` makes `P` true.
-/

namespace PanZk.ZkLean.KernelPreludeModel

open PanZk.ZkLean
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.KernelConsistency (Below)

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {env : Env}

/-- `∀ P : Prop, P`. -/
def falseE : Expr := .forallE (.sort .zero) (.bvar 0)

theorem falseE_no_proof (E : EnvModel M env) (hN : 0 < N) (lps : List Nat) : ¬ ∃ pf, EqIn (Below N) ⟨env, lps⟩ [] pf pf falseE :=
  no_proof_of_empty E (ℓ := fun _ => 0) (fun _ h => h) fun ρ => by
    have h : Ty M E.C (fun _ => 0) ρ falseE [] (M.pi (M.U 0) fun x => x) := ty_pi (t_sort .zero) fun _ hx => h_ty (n := 0) (h_var rfl hx)
    have u : M.El (M.pi (M.U 0) fun x => x) (M.U 0) := M.pi_U (M.U 0) (fun x => x) 1 0 (M.U_mem 0 hN) fun _ hx => hx
    have e := M.prop_fa _ u fun f hf => M.el_fa _ (M.app_mem f (M.U 0) (fun x => x) M.fa hf M.fa_U)
    exact e ▸ h

theorem prop_of_proof (E : EnvModel M env) {lps : List Nat} {pf g : Expr} {P : Prop} (hg : ∀ ρ, V E.C (fun _ => 0) ρ g [] P)
    (h : EqIn (Below N) ⟨env, lps⟩ [] pf pf g) : P := by
  obtain ⟨T, y, hT, _, _, hy⟩ := (eqIn_sound E (ℓ := fun _ => 0) (fun _ h => h) h trivial).2 (fun _ => (M.pt, M.tr)) (by simp [Sat])
  obtain rfl := ty_unique hT (h_ty (n := 0) (hg _))
  exact (of_prop hy).1

#assert_std_axioms falseE_no_proof prop_of_proof

end PanZk.ZkLean.KernelPreludeModel
