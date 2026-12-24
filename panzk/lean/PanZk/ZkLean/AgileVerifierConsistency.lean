-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierModel
import PanZk.ZkLean.KernelPreludeConsistency

/-!
# PanZk.ZkLean.AgileVerifierConsistency — what a kernel proof about a cell's verifier tells whoever checks it

About every derivation of the kernel's judgments over `AgileVerifierEnv.env`, the environment in which the statements about a cell's verifier
are exported, that types only the sorts `Prop`, `Type` and `Type 1`:

* `agile_consistent_below_three`: none proves `∀ P : Prop, P`.
* `agile_admits_consistent_below_three`: **one that proves the statement `AdmitsVerifier` about a verifier makes Lean's `AdmitsVerifier` about it true**;
* `agile_caged_below_three`, `agile_refines_below_three`, `agile_migrates_below_three`, `agile_pareto_below_three`: and so for `CagedVerifier`,
  `Refines`, `Migrates` and `ParetoEquiv`.

So the kernel proof is about the verifier, its key, the commitment and the view themselves and not only about a term. `agile_admits_of_certificate`
is the same for a certificate that lists only such sorts. None has a hypothesis besides: the sets are `KernelSets.threeUniverses`.
-/

namespace PanZk.ZkLean.AgileVerifierConsistency

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.AgileVerifierModel PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding entries val constVal
open PanZk.ZkLean.KernelConsistency (Below)
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Ports Lbls AdmitsVerifier CagedVerifier Refines Migrates ParetoEquiv)

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## The terms of a goal denote its arguments -/

theorem v_tmE : ∀ t, V (vals M) ℓ ρ (tmE t) σ t
  | .lit b => v_app (v_const (t := Tm.lit) rfl) (v_bitsE b)
  | .reg r => v_app (v_const (t := Tm.reg) rfl) (v_index r)
  | .rd a b => v_app (v_app (v_const (t := Tm.rd) rfl) (v_tmE a)) (v_tmE b)
  | .hash a b => v_app (v_app (v_const (t := Tm.hash) rfl) (v_tmE a)) (v_tmE b)
  | .add a b => v_app (v_app (v_const (t := Tm.add) rfl) (v_tmE a)) (v_tmE b)
  | .mul a b => v_app (v_app (v_const (t := Tm.mul) rfl) (v_tmE a)) (v_tmE b)
  | .op o a b => v_app (v_app (v_app (v_const (t := Tm.op) rfl) (v_bitsE o)) (v_tmE a)) (v_tmE b)
  | .sig a b d e => v_app (v_app (v_app (v_app (v_const (t := Tm.sig) rfl) (v_tmE a)) (v_tmE b)) (v_tmE d)) (v_tmE e)
  | .ext n => v_app (v_const (t := Tm.ext) rfl) (v_index n)

theorem v_fmE : ∀ f, V (vals M) ℓ ρ (fmE f) σ f
  | .tt => v_const rfl
  | .eq a b => v_app (v_app (v_const (t := Fm.eq) rfl) (v_tmE a)) (v_tmE b)
  | .and f g => v_app (v_app (v_const (t := Fm.and) rfl) (v_fmE f)) (v_fmE g)
  | .or f g => v_app (v_app (v_const (t := Fm.or) rfl) (v_fmE f)) (v_fmE g)

theorem v_codeE : ∀ e, V (vals M) ℓ ρ (codeE e) σ e
  | .set t => v_app (v_const (t := Code.set) rfl) (v_tmE t)
  | .assert f => v_app (v_const (t := Code.assert) rfl) (v_fmE f)
  | .seq a b => v_app (v_app (v_const (t := Code.seq) rfl) (v_codeE a)) (v_codeE b)
  | .loop n a => v_app (v_app (v_const (t := Code.loop) rfl) (v_bitsE n)) (v_codeE a)

theorem v_tmsE : ∀ l, V (vals M) ℓ ρ (tmsE l) σ l
  | .nil => v_const rfl
  | .cons t r => v_app (v_app (v_const (t := Tms.cons) rfl) (v_tmE t)) (v_tmsE r)

theorem v_portsE : ∀ l, V (vals M) ℓ ρ (portsE l) σ l
  | .nil => v_const rfl
  | .cons n b r => v_app (v_app (v_app (v_const (t := Ports.cons) rfl) (v_index n)) (v_bitsE b)) (v_portsE r)

theorem v_lblsE : ∀ l, V (vals M) ℓ ρ (lblsE l) σ l
  | .nil => v_const rfl
  | .cons n e r => v_app (v_app (v_app (v_const (t := Lbls.cons) rfl) (v_index n)) (v_codeE e)) (v_lblsE r)

section Goals
variable (ports : Ports) (exit : Nat) (permitted : Lbls) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits) (com : Tm) (view : Tms) (inv : Fm)
  (labels : Lbls)

theorem v_goalE : V (vals M) ℓ ρ (goalE ports exit permitted code vk rounds bound com view inv labels) σ
    (AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels) :=
  v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_const (t := AdmitsVerifier) rfl) (v_portsE ports)) (v_index exit))
    (v_lblsE permitted)) (v_codeE code)) (v_tmsE vk)) (v_index rounds)) (v_bitsE bound)) (v_tmE com)) (v_tmsE view)) (v_fmE inv)) (v_lblsE labels)

theorem v_goalCagedE : V (vals M) ℓ ρ (goalCagedE ports permitted code vk rounds bound com view inv labels) σ
    (CagedVerifier ports permitted code vk rounds bound com view inv labels) :=
  v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_const (t := CagedVerifier) rfl) (v_portsE ports)) (v_lblsE permitted))
    (v_codeE code)) (v_tmsE vk)) (v_index rounds)) (v_bitsE bound)) (v_tmE com)) (v_tmsE view)) (v_fmE inv)) (v_lblsE labels)

theorem v_goalRefinesE (spec : Code) : V (vals M) ℓ ρ (goalRefinesE code vk rounds bound spec) σ (Refines code vk rounds bound spec) :=
  v_app (v_app (v_app (v_app (v_app (v_const (t := Refines) rfl) (v_codeE code)) (v_tmsE vk)) (v_index rounds)) (v_bitsE bound)) (v_codeE spec)

theorem v_goalMigratesE (com' : Tm) (view' : Tms) (inv' : Fm) : V (vals M) ℓ ρ (goalMigratesE code vk rounds bound com view inv com' view' inv') σ
    (Migrates code vk rounds bound com view inv com' view' inv') :=
  v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_const (t := Migrates) rfl) (v_codeE code)) (v_tmsE vk)) (v_index rounds))
    (v_bitsE bound)) (v_tmE com)) (v_tmsE view)) (v_fmE inv)) (v_tmE com')) (v_tmsE view')) (v_fmE inv')

theorem v_goalParetoE (code' : Code) (vk' : Tms) (com' : Tm) (view' : Tms) (inv' : Fm) (to nxt wit back nxt' wit' : Tms) :
    V (vals M) ℓ ρ (goalParetoE ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit') σ
      (ParetoEquiv ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit') :=
  v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app (v_app
    (v_const (t := ParetoEquiv) rfl) (v_portsE ports)) (v_codeE code)) (v_tmsE vk)) (v_tmE com)) (v_tmsE view)) (v_fmE inv)) (v_codeE code'))
    (v_tmsE vk')) (v_tmE com')) (v_tmsE view')) (v_fmE inv')) (v_tmsE to)) (v_tmsE nxt)) (v_tmsE wit)) (v_tmsE back)) (v_tmsE nxt')) (v_tmsE wit')

end Goals

/-! ## Derivations -/

/-- **No derivation over the environment that types only `Prop`, `Type` and `Type 1` proves every proposition.** -/
theorem agile_consistent_below_three (lps : List Nat) : ¬ ∃ pf, EqIn (Below 3) ⟨env, lps⟩ [] pf pf falseE :=
  falseE_no_proof (agileModel KernelSets.threeUniverses (by decide)) (by decide) lps

/-- In a model that covers the sorts of a proof, a goal that denotes a proposition makes it true. -/
theorem of_model (M : SetModel.{w} N) (hN : 0 < N) {lps : List Nat} {pf g : Expr} {P : Prop} (hg : ∀ ρ, V (vals M) (fun _ => 0) ρ g [] P)
    (h : EqIn (Below N) ⟨env, lps⟩ [] pf pf g) : P :=
  prop_of_proof (agileModel M hN) hg h

section Below
variable {lps : List Nat} {ports : Ports} {exit : Nat} {permitted : Lbls} {code : Code} {vk : Tms} {rounds : Nat} {bound : Bits} {com : Tm}
  {view : Tms} {inv : Fm} {labels : Lbls} {pf : Expr}

/-- **A kernel proof of the statement about a cell's verifier makes Lean's statement about it true**, if it types only `Prop`, `Type` and
`Type 1`. -/
theorem agile_admits_consistent_below_three
    (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalE ports exit permitted code vk rounds bound com view inv labels)) :
    AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
  of_model KernelSets.threeUniverses (by decide) (fun _ => v_goalE ports exit permitted code vk rounds bound com view inv labels) h

/-- The same for the statement without the way out. -/
theorem agile_caged_below_three (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalCagedE ports permitted code vk rounds bound com view inv labels)) :
    CagedVerifier ports permitted code vk rounds bound com view inv labels :=
  of_model KernelSets.threeUniverses (by decide) (fun _ => v_goalCagedE ports permitted code vk rounds bound com view inv labels) h

/-- For the statement about a proof system alone. -/
theorem agile_refines_below_three {spec : Code} (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalRefinesE code vk rounds bound spec)) :
    Refines code vk rounds bound spec :=
  of_model KernelSets.threeUniverses (by decide) (fun _ => v_goalRefinesE code vk rounds bound spec) h

/-- For a change of layout. -/
theorem agile_migrates_below_three {com' : Tm} {view' : Tms} {inv' : Fm}
    (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalMigratesE code vk rounds bound com view inv com' view' inv')) :
    Migrates code vk rounds bound com view inv com' view' inv' :=
  of_model KernelSets.threeUniverses (by decide) (fun _ => v_goalMigratesE code vk rounds bound com view inv com' view' inv') h

/-- And for two verifiers that do the same: whoever has a proof for one can compute a proof for the other, by the programs in the statement. -/
theorem agile_pareto_below_three {code' : Code} {vk' : Tms} {com' : Tm} {view' : Tms} {inv' : Fm} {to nxt wit back nxt' wit' : Tms}
    (h : EqIn (Below 3) ⟨env, lps⟩ [] pf pf (goalParetoE ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit')) :
    ParetoEquiv ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit' :=
  of_model KernelSets.threeUniverses (by decide)
    (fun _ => v_goalParetoE ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit') h

/-- A certificate that lists only sorts below three and is accepted at the statement makes it true. -/
theorem agile_admits_of_certificate {ct : TyCert} (hs : sortsT (fun u => decide (Below 3 u)) ct = true)
    (h : checkTy ⟨env, lps⟩ [] ct = some (pf, goalE ports exit permitted code vk rounds bound com view inv labels)) :
    AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
  agile_admits_consistent_below_three ((checkTy_in _ _ ct _ _ hs h).mono fun _ hu => of_decide_eq_true hu)

end Below

#assert_std_axioms agileModel agile_consistent_below_three agile_admits_consistent_below_three agile_caged_below_three agile_refines_below_three
  agile_migrates_below_three agile_pareto_below_three agile_admits_of_certificate

end PanZk.ZkLean.AgileVerifierConsistency
