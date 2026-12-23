-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorRecs

/-!
# PanZk.ZkLean.VaultFloorLogic — `Eq`, `Exists`, `And` and `True` in the model

What the logical constants of `VaultAdmits` denote on represented types, and the rules of their recursors. `Exists.rec` eliminates into `Prop`
alone, so there is nothing to compute.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelModel PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

variable {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## Equations -/

/-- `Eq.{u} a x y`. -/
abbrev eqE (u : Level) (a x y : Expr) : Expr := .const iEq [u] ⬝ a ⬝ x ⬝ y

theorem h_eqE {u : Level} {ea ex ey : Expr} {α x y : M.V} (hα : H (val M) ℓ ρ ea σ α (M.U (u.eval ℓ))) (hx : H (val M) ℓ ρ ex σ x α)
    (hy : H (val M) ℓ ρ ey σ y α) : H (val M) ℓ ρ (eqE u ea ex ey) σ (eqv M x y) (M.U 0) :=
  h_red (h_red (h_red (h_const (C := val M) (c := iEq) (us := [u]) rfl (el_eq [u.eval ℓ])) hα) hx) hy

/-- `Eq` on a represented type. -/
theorem v_eq {T : Type} [Rep M T] {ea ex ey : Expr} {x y : T} (hα : IsT (val M) ℓ ρ ea σ T) (hx : V (val M) ℓ ρ ex σ x) (hy : V (val M) ℓ ρ ey σ y) :
    V (val M) ℓ ρ (eqE (.succ .zero) ea ex ey) σ (x = y) := by
  refine h_eq (h_eqE (u := .succ .zero) hα hx hy) ?_ rfl
  by_cases h : x = y
  · rw [h, eqv_self]; exact (c_true rfl).symm
  · rw [eqv, ite_eq_right fun e => h (inj e)]; exact (c_false h).symm

abbrev eqMotE : Expr := Pi (v 1) (Pi (eqE (.param 0) (v 2) (v 1) (v 0)) (.sort (.param 1)))
abbrev eqMinE : Expr := v 0 ⬝ v 1 ⬝ (.const iEqRefl [.param 0] ⬝ v 2 ⬝ v 1)

theorem t_eqMot {a α : M.V} (hα : M.El α (M.U (ℓ 0))) (ha : M.El a α) :
    Ty M (val M) ℓ ρ eqMotE ((a, α) :: (α, M.U (ℓ 0)) :: σ) (eqMotT M (M.U (ℓ 1)) α a) :=
  ty_pi (h_ty (h_var rfl hα)) fun _ hb => ty_pi (h_ty (h_eqE (u := .param 0) (h_var rfl hα) (h_var rfl ha) (h_var rfl hb))) fun _ _ => t_sort _

theorem t_eqMin {m a α : M.V} (ha : M.El a α) (hm : M.El m (eqMotT M (M.U (ℓ 1)) α a)) :
    Ty M (val M) ℓ ρ eqMinE ((m, eqMotT M (M.U (ℓ 1)) α a) :: (a, α) :: (α, M.U (ℓ 0)) :: σ) (M.app (M.app m a) M.pt) := by
  have h1 := h_app (h_var (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := (m, eqMotT M (M.U (ℓ 1)) α a) :: (a, α) :: (α, M.U (ℓ 0)) :: σ) (i := 0) rfl hm)
    (h_var (i := 1) rfl ha)
  simp only [eqv_self] at h1
  exact h_ty (h_app h1 (h_esc _))

theorem ty_eqRec (n1 n0 : Nat) : Ty M (val M) (ext [1, 0] [n1, n0] ℓ) ρ (Pi (.sort (.param 0)) (Pi (v 0) (Pi eqMotE (Pi eqMinE (Pi (v 3)
    (Pi (eqE (.param 0) (v 4) (v 3) (v 0)) (v 3 ⬝ v 1 ⬝ v 0))))))) [] (constVal M iEqRec [n1, n0]).2 :=
  ty_pi (t_sort _) fun _ hα => ty_pi (h_ty (h_var rfl hα)) fun a ha => ty_pi (t_eqMot hα ha) fun _ hm => ty_pi (t_eqMin ha hm) fun _ _ =>
    ty_pi (h_ty (h_var rfl hα)) fun _ hb => ty_pi (h_ty (h_eqE (u := .param 0) (h_var rfl hα) (h_var rfl ha) (h_var rfl hb))) fun _ he =>
      h_ty (n := n1) (h_app (B := fun _ => M.U n1) (h_app (B := fun b => M.pi (eqv M a b) fun _ => M.U n1) (h_var rfl hm) (h_var rfl hb)) (h_var rfl he))

theorem eqRec_rule {l1 l0 : Level} {α a m h b e : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iEqRec [l1, l0] ⬝ α ⬝ a ⬝ m ⬝ h ⬝ b ⬝ e) [] y S) :
    Den M (val M) ℓ ρ ((L (.sort (.param 0)) (L (v 0) (L eqMotE (L eqMinE (v 0))))).instLevels [1, 0] [l1, l0] ⬝ α ⬝ a ⬝ m ⬝ h) [] y S := by
  rcases ((((((Reads.const (C := val M) (c := iEqRec) (us := [l1, l0]) rfl).app).app).app).app).app).app _ _ d with k |
    ⟨⟨⟨⟨⟨⟨⟨_, αv⟩, av⟩, mv⟩, hv⟩, bv⟩, ev⟩, ⟨⟨⟨⟨⟨⟨_, dα, eα⟩, da, ea⟩, dm, em⟩, dh, eh⟩, db, eb⟩, de, ee⟩, rfl, rfl⟩
  · rw [den_pt d k, k]; exact den_esc _ _
  dsimp only at *
  obtain ⟨rfl, _, rfl⟩ := of_eqv ee
  have rhs : H (val M) (ext [1, 0] [l1.eval ℓ, l0.eval ℓ] ℓ) ρ (L (.sort (.param 0)) (L (v 0) (L eqMotE (L eqMinE (v 0))))) [] _ _ :=
    h_lam (t_sort _) fun _ hα => h_lam (h_ty (h_var rfl hα)) fun _ ha => h_lam (t_eqMot hα ha) fun _ hm => h_lam (t_eqMin ha hm) fun _ hh => h_var rfl hh
  have k := (h_red (h_red (h_red (h_red (h_inst [1, 0] [l1, l0] rhs) ⟨dα, eα⟩) ⟨da, ea⟩) ⟨dm, em⟩) ⟨dh, eh⟩).1
  rw [M.beta _ _ _ eα, M.beta _ _ _ ea, M.beta _ _ _ em, M.beta _ _ _ eh, M.beta _ _ _ eb, M.beta _ _ _ ee]
  exact k

/-- `congrArg`'s type is true. -/
theorem ty_congrArg (n0 n1 : Nat) : Ty M (val M) (ext [0, 1] [n0, n1] ℓ) ρ (Pi (.sort (.param 0)) (Pi (.sort (.param 1)) (Pi (v 1) (Pi (v 2)
    (Pi (Pi (v 3) (v 3)) (Pi (eqE (.param 0) (v 4) (v 2) (v 1)) (eqE (.param 1) (v 4) (v 1 ⬝ v 3) (v 1 ⬝ v 2)))))))) [] M.tr :=
  ty_true (t_sort _) fun α hα => ty_true (t_sort _) fun β hβ => ty_true (h_ty (h_var rfl hα)) fun a ha => ty_true (h_ty (h_var rfl hα)) fun b hb =>
    ty_true (ty_pi (h_ty (h_var rfl hα)) fun _ _ => h_ty (h_var rfl hβ)) fun f hf => ty_true (h_ty (h_eqE (u := .param 0) (h_var rfl hα) (h_var rfl ha) (h_var rfl hb)))
      fun e he => by
        obtain ⟨rfl, _⟩ := of_eqv he
        have := h_eqE (M := M) (ℓ := ext [0, 1] [n0, n1] ℓ) (ρ := ρ) (u := .param 1) (σ := [(e, eqv M a a), (f, M.pi α fun _ => β), (a, α), (a, α), (β, _),
            (α, M.U ((Level.param 0).eval (ext [0, 1] [n0, n1] ℓ)))])
          (h_var (i := 4) rfl hβ) (h_app (h_var (i := 1) rfl hf) (h_var (i := 3) rfl ha)) (h_app (h_var (i := 1) rfl hf) (h_var (i := 2) rfl ha))
        exact ty_eq 0 (eqv_self _) this.1

theorem ty_eqRefl (n : Nat) : Ty M (val M) (ext [0] [n] ℓ) ρ (Pi (.sort (.param 0)) (Pi (v 0) (eqE (.param 0) (v 1) (v 0) (v 0)))) [] M.tr :=
  ty_true (t_sort _) fun α hα => ty_true (h_ty (h_var rfl hα)) fun a ha => by
    have := h_eqE (M := M) (ℓ := ext [0] [n] ℓ) (ρ := ρ) (u := .param 0) (σ := [(a, α), (α, _)]) (h_var (i := 1) rfl hα) (h_var (i := 0) rfl ha) (h_var (i := 0) rfl ha)
    rw [eqv_self] at this
    exact h_ty this

/-! ## Existence -/

theorem h_exE {u : Level} {ea ep : Expr} {α p : M.V} (hα : H (val M) ℓ ρ ea σ α (M.U (u.eval ℓ))) (hp : H (val M) ℓ ρ ep σ p (M.pi α fun _ => M.U 0)) :
    H (val M) ℓ ρ (.const iExists [u] ⬝ ea ⬝ ep) σ (exv M α p) (M.U 0) :=
  h_red (h_red (h_const (C := val M) (c := iExists) (us := [u]) rfl (el_ex [u.eval ℓ])) hα) hp

theorem v_ex {T : Type} [Rep M T] {ea ep : Expr} {P : T → Prop} (hα : IsT (val M) ℓ ρ ea σ T) (hp : V (val M) ℓ ρ ep σ P) :
    V (val M) ℓ ρ (.const iExists [.succ .zero] ⬝ ea ⬝ ep) σ (∃ x, P x) := by
  have h := h_exE (u := .succ .zero) hα hp
  refine h_eq h (prop_eq h.2 ⟨fun e => ?_, fun ⟨x, hx⟩ => exv_tr (el x) ?_⟩) rfl
  · obtain ⟨⟨x, hx, e⟩, _⟩ := of_exv (M := M) (e := M.pt) (e ▸ (M.el_tr _).2 rfl)
    obtain ⟨x, rfl⟩ := of_el (T := T) hx
    rw [app_c] at e
    exact ⟨x, (of_prop (e ▸ (M.el_tr M.pt).2 rfl)).1⟩
  · rw [app_c]; exact c_true hx

theorem ty_exIntro' : Ty M (val M) ℓ ρ (Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi (v 1) (Pi (v 1 ⬝ v 0) (.const iExists [.param 0] ⬝ v 3 ⬝ v 2))))) [] M.tr :=
  ty_true (t_sort _) fun _ hα => ty_true (ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _) fun _ hp =>
    ty_true (h_ty (h_var rfl hα)) fun _ hx => ty_true (h_ty (h_app (B := fun _ => M.U 0) (h_var rfl hp) (h_var rfl hx))) fun _ hh =>
      ty_eq 0 (exv_tr hx (KernelModel.prop_of (M.app_mem _ _ _ _ hp hx) hh).1) (h_exE (u := .param 0) (h_var rfl hα) (h_var rfl hp)).1

abbrev exMotE : Expr := Pi (.const iExists [.param 0] ⬝ v 1 ⬝ v 0) propS
abbrev exMinE : Expr := Pi (v 2) (Pi (v 2 ⬝ v 0) (v 2 ⬝ (.const iExistsIntro [.param 0] ⬝ v 4 ⬝ v 3 ⬝ v 1 ⬝ v 0)))

theorem ty_exRec' : Ty M (val M) ℓ ρ (Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi exMotE (Pi exMinE
    (Pi (.const iExists [.param 0] ⬝ v 3 ⬝ v 2) (v 2 ⬝ v 0)))))) [] M.tr :=
  ty_true (t_sort _) fun α hα => ty_true (ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _) fun p hp =>
    ty_true (ty_pi (h_ty (h_exE (u := .param 0) (h_var rfl hα) (h_var rfl hp))) fun _ _ => t_sort _) fun m hm =>
    ty_true (Av := M.pi α fun x => M.pi (M.app p x) fun _ => M.app m M.pt) (ty_pi (h_ty (h_var rfl hα)) fun x hx =>
      ty_pi (h_ty (h_app (B := fun _ => M.U 0) (h_var rfl hp) (h_var rfl hx))) fun h hh => by
        have e := exv_tr hx (KernelModel.prop_of (M.app_mem _ _ _ _ hp hx) hh).1
        exact h_ty (n := 0) (h_app (A := exv M α p) (B := fun _ => M.U 0) (h_var rfl hm) (e ▸ h_esc _))) fun h hh =>
      ty_true (h_ty (h_exE (u := .param 0) (h_var rfl hα) (h_var rfl hp))) fun t ht => by
        obtain ⟨⟨x, hx, e⟩, _, rfl⟩ := of_exv ht
        have k := M.app_mem _ _ _ _ (M.app_mem _ _ _ _ hh hx) (e ▸ el_pt)
        exact ty_eq 0 (KernelModel.prop_of (M.app_mem _ _ _ _ hm ht) k).1 (h_app (B := fun _ => M.U 0) (h_var rfl hm) (h_var rfl ht)).1

/-! ## Conjunction and truth -/

theorem el_and : M.El (constVal M iAnd []).1 (constVal M iAnd []).2 := M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ _ => el (T := Prop) _

theorem h_andE {us : List Level} {ep eq : Expr} {p q : M.V} (hp : H (val M) ℓ ρ ep σ p (M.U 0)) (hq : H (val M) ℓ ρ eq σ q (M.U 0)) :
    H (val M) ℓ ρ (.const iAnd us ⬝ ep ⬝ eq) σ (andv p q) (M.U 0) := h_red (h_red (h_const (C := val M) (c := iAnd) (us := us) rfl el_and) hp) hq

theorem c_iff {P : Prop} : c (M := M) P = M.tr ↔ P := ⟨fun e => (of_prop (e ▸ (M.el_tr M.pt).2 rfl)).1, c_true⟩

theorem v_and {us : List Level} {ep eq : Expr} {P Q : Prop} (hp : V (val M) ℓ ρ ep σ P) (hq : V (val M) ℓ ρ eq σ Q) :
    V (val M) ℓ ρ (.const iAnd us ⬝ ep ⬝ eq) σ (P ∧ Q) :=
  h_eq (h_andE hp hq) (congrArg c (propext (and_congr c_iff c_iff))) rfl

theorem v_true {us : List Level} : V (val M) ℓ ρ (.const iTrue us) σ True := v_const rfl

/-- An element of a conjunction: both are true. -/
theorem of_andv {p q x : M.V} (h : M.El x (andv p q)) : (p = M.tr ∧ q = M.tr) ∧ andv p q = M.tr ∧ x = M.pt := by
  obtain ⟨k, e⟩ := of_prop h
  exact ⟨k, c_true k, e⟩

theorem ty_andIntro : Ty M (val M) ℓ ρ (Pi propS (Pi propS (Pi (v 1) (Pi (v 1) (k iAnd ⬝ v 3 ⬝ v 2))))) [] M.tr :=
  ty_true (t_sort .zero) fun _ hp => ty_true (t_sort .zero) fun _ hq => ty_true (h_ty (n := 0) (h_var rfl hp)) fun _ hx => ty_true (h_ty (n := 0) (h_var rfl hq)) fun _ hy =>
    ty_eq 0 (c_true ⟨(KernelModel.prop_of hp hx).1, (KernelModel.prop_of hq hy).1⟩) (h_andE (h_var rfl hp) (h_var rfl hq)).1

abbrev andMotE : Expr := Pi (k iAnd ⬝ v 1 ⬝ v 0) (.sort (.param 1))
abbrev andMinE : Expr := Pi (v 2) (Pi (v 2) (v 2 ⬝ (k iAndIntro ⬝ v 4 ⬝ v 3 ⬝ v 1 ⬝ v 0)))

theorem t_andMot {p q : M.V} (hp : M.El p (M.U 0)) (hq : M.El q (M.U 0)) :
    Ty M (val M) ℓ ρ andMotE ((q, M.U 0) :: (p, M.U 0) :: σ) (M.pi (andv p q) fun _ => M.U (ℓ 1)) :=
  ty_pi (h_ty (h_andE (h_var rfl hp) (h_var rfl hq))) fun _ _ => t_sort _

theorem t_andMin {p q m : M.V} {u : Nat} (hp : M.El p (M.U 0)) (hq : M.El q (M.U 0)) (hm : M.El m (M.pi (andv p q) fun _ => M.U u)) :
    Ty M (val M) ℓ ρ andMinE ((m, M.pi (andv p q) fun _ => M.U u) :: (q, M.U 0) :: (p, M.U 0) :: σ) (M.pi p fun _ => M.pi q fun _ => M.app m M.pt) :=
  ty_pi (h_ty (n := 0) (h_var rfl hp)) fun x hx => ty_pi (h_ty (n := 0) (h_var rfl hq)) fun y hy => by
    have e : andv p q = M.tr := c_true ⟨(KernelModel.prop_of hp hx).1, (KernelModel.prop_of hq hy).1⟩
    exact h_ty (n := u) (h_app (A := andv p q) (B := fun _ => M.U u) (h_var rfl hm) (e ▸ h_esc _))

theorem el_andRec (u : Nat) : M.El (andRec (M := M) u).1 (andRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun m _ => M.lam_mem _ _ _ fun _ hh => M.lam_mem _ _ _ fun t ht => by
    obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := of_andv ht
    exact M.app_mem _ _ (fun _ => M.app m M.pt) _ (M.app_mem _ _ (fun _ => M.pi M.tr fun _ => M.app m M.pt) _ hh el_pt) el_pt

theorem ty_andRec : Ty M (val M) ℓ ρ (Pi propS (Pi propS (Pi andMotE (Pi andMinE (Pi (k iAnd ⬝ v 3 ⬝ v 2) (v 2 ⬝ v 0)))))) [] (andRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_sort .zero) fun _ hp => ty_pi (t_sort .zero) fun _ hq => ty_pi (t_andMot hp hq) fun _ hm => ty_pi (t_andMin hp hq hm) fun _ _ =>
    ty_pi (h_ty (h_andE (h_var rfl hp) (h_var rfl hq))) fun _ ht => h_ty (n := ℓ 1) (h_app (B := fun _ => M.U (ℓ 1)) (h_var rfl hm) (h_var rfl ht))

theorem and_rule {l : Level} {cus : List Level} {p q m h p' q' x y : Expr} {z S : M.V}
    (d : Den M (val M) ℓ ρ (.const iAndRec [l] ⬝ p ⬝ q ⬝ m ⬝ h ⬝ (.const iAndIntro cus ⬝ p' ⬝ q' ⬝ x ⬝ y)) [] z S) :
    Den M (val M) ℓ ρ ((L propS (L propS (L andMotE (L andMinE (L (v 3) (L (v 3) (v 2 ⬝ v 1 ⬝ v 0))))))).instLevels [1] [l] ⬝ p ⬝ q ⬝ m ⬝ h ⬝ x ⬝ y) [] z S := by
  rcases (((((Reads.const (C := val M) (c := iAndRec) (us := [l]) rfl).app).app).app).app).app _ _ d with e |
    ⟨⟨⟨⟨⟨⟨_, pv⟩, qv⟩, mv⟩, hv⟩, tv⟩, ⟨⟨⟨⟨⟨_, dp, ep⟩, dq, eq⟩, dm, em⟩, dh, eh⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := of_andv et
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L propS (L propS (L andMotE (L andMinE (L (v 3) (L (v 3) (v 2 ⬝ v 1 ⬝ v 0))))))) [] _ _ :=
    h_lam (t_sort .zero) fun _ hp => h_lam (t_sort .zero) fun _ hq => h_lam (t_andMot hp hq) fun _ hm => h_lam (t_andMin hp hq hm) fun _ hh =>
      h_lam (h_ty (n := 0) (h_var rfl hp)) fun _ hx => h_lam (h_ty (n := 0) (h_var rfl hq)) fun _ hy => h_app (h_app (h_var rfl hh) (h_var rfl hx)) (h_var rfl hy)
  have k := (h_red (h_red (h_red (h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dp, ep⟩) ⟨dq, eq⟩) ⟨dm, em⟩) ⟨dh, eh⟩) (h_esc x)) (h_esc y)).1
  rw [M.beta _ _ _ ep, M.beta _ _ _ eq, M.beta _ _ _ em, M.beta _ _ _ eh, M.beta _ _ _ et]
  exact k

abbrev trueMotE : Expr := Pi (k iTrue) (.sort (.param 1))

theorem h_trueT : H (val M) ℓ ρ (k iTrue) σ M.tr (M.U 0) := h_eq v_true (c_true trivial) rfl

theorem t_trueMot : Ty M (val M) ℓ ρ trueMotE σ (M.pi M.tr fun _ => M.U (ℓ 1)) := ty_pi (h_ty h_trueT) fun _ _ => t_sort _

theorem t_trueMin {m : M.V} {u : Nat} (hm : M.El m (M.pi M.tr fun _ => M.U u)) :
    Ty M (val M) ℓ ρ (v 0 ⬝ k iTrueIntro) ((m, M.pi M.tr fun _ => M.U u) :: σ) (M.app m M.pt) :=
  h_ty (n := u) (h_app (B := fun _ => M.U u) (h_var rfl hm) (h_esc _))

theorem el_trueRec (u : Nat) : M.El (trueRec (M := M) u).1 (trueRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hh => M.lam_mem _ _ _ fun t ht => by
    rw [(M.el_tr t).1 ht]; exact hh

theorem ty_trueRec : Ty M (val M) ℓ ρ (Pi trueMotE (Pi (v 0 ⬝ k iTrueIntro) (Pi (k iTrue) (v 2 ⬝ v 0)))) [] (trueRec (M := M) (ℓ 1)).2 :=
  ty_pi t_trueMot fun _ hm => ty_pi (t_trueMin hm) fun _ _ => ty_pi (h_ty h_trueT) fun _ ht => h_ty (n := ℓ 1) (h_app (B := fun _ => M.U (ℓ 1)) (h_var rfl hm) (h_var rfl ht))

theorem true_rule {l : Level} {cus : List Level} {m h : Expr} {z S : M.V} (d : Den M (val M) ℓ ρ (.const iTrueRec [l] ⬝ m ⬝ h ⬝ .const iTrueIntro cus) [] z S) :
    Den M (val M) ℓ ρ ((L trueMotE (L (v 0 ⬝ k iTrueIntro) (v 0))).instLevels [1] [l] ⬝ m ⬝ h) [] z S := by
  rcases (((Reads.const (C := val M) (c := iTrueRec) (us := [l]) rfl).app).app).app _ _ d with e | ⟨⟨⟨⟨_, mv⟩, hv⟩, tv⟩, ⟨⟨⟨_, dm, em⟩, dh, eh⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := (M.el_tr _).1 et
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L trueMotE (L (v 0 ⬝ k iTrueIntro) (v 0))) [] _ _ :=
    h_lam t_trueMot fun _ hm => h_lam (t_trueMin hm) fun _ hh => h_var rfl hh
  have k := (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨dh, eh⟩).1
  rw [M.beta _ _ _ em, M.beta _ _ _ eh, M.beta _ _ _ et]
  exact k

end PanZk.ZkLean.VaultFloorModel
