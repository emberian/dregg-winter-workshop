-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.PaymentGoal

/-!
# PanZk.ZkLean.PaymentMeaning — what a proof of `goalE k` tells whoever checks it

The statement is a closed term of the kernel. `goal_true` reads it in a set model of `PanZk.ZkLean.KernelModel`: a proof of it
whose sorts the model covers makes it true of Lean's numbers and functions.
-/

namespace PanZk.ZkLean.NextSizeUpgrade

open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency

set_option autoImplicit false

universe w

attribute [local irreducible] E

/-! ### What the statement means -/

section Meaning
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-- `e` denotes the number `n`. -/
abbrev IsNum (ℓ : Nat → Nat) (ρ : Nat → Pt M) (σ : List (Pt M)) (e : Expr) (n : Nat) : Prop :=
  Den M (val M) ℓ ρ e σ (M.num n) M.nat

theorem num_suc {a : Expr} {n : Nat} (h : IsNum ℓ ρ σ a n) : IsNum ℓ ρ σ (sucE a) (n + 1) := by
  have := den_app (fun _ => M.nat) (d_succ (us := [])) el_succ h (el_num n)
  rwa [app_succ] at this

theorem num_lit (n : Nat) : IsNum ℓ ρ σ (.lit (.natVal n)) n := Esc.of ⟨rfl, rfl⟩

theorem num_rec {z s n : Expr} {a k : Nat} {f : Nat → Nat → Nat} (hz : IsNum ℓ ρ σ z a)
    (hs : ∀ j r, IsNum ℓ ρ ((M.num r, M.nat) :: (M.num j, M.nat) :: σ) s (f j r)) (hn : IsNum ℓ ρ σ n k) :
    IsNum ℓ ρ σ (recN z s n) (Nat.rec a f k) := by
  let m : M.V := M.lam M.nat fun _ => M.nat
  have fam : ∀ x, M.El x M.nat → M.app m x = M.nat := fun x hx => M.beta _ _ _ hx
  have dm : Den M (val M) ℓ ρ (.lam natT natT) σ m (motT M 1) ∧ M.El m (motT M 1) :=
    den_lam (den_ty d_nat) fun _ _ => ⟨d_nat, M.nat_U⟩
  -- the step, as a function on the model's numbers
  let F : M.V → M.V → M.V := fun j r => open Classical in
    if h : ∃ p : Nat × Nat, j = M.num p.1 ∧ r = M.num p.2 then M.num (f (choose h).1 (choose h).2) else M.pt
  have hF : ∀ j r, F (M.num j) (M.num r) = M.num (f j r) := fun j r => by
    have h : ∃ p : Nat × Nat, M.num j = M.num p.1 ∧ M.num r = M.num p.2 := ⟨(j, r), rfl, rfl⟩
    have c := Classical.choose_spec h
    simp only [F, h, dite_true]
    rw [← M.num_inj _ _ c.1, ← M.num_inj _ _ c.2]
  let S : M.V := M.lam M.nat fun j => M.lam M.nat (F j)
  have dS : Den M (val M) ℓ ρ (.lam natT (.lam natT s)) σ S (M.pi M.nat fun _ => M.pi M.nat fun _ => M.nat) ∧
      M.El S (M.pi M.nat fun _ => M.pi M.nat fun _ => M.nat) :=
    den_lam (den_ty d_nat) fun j hj => den_lam (den_ty d_nat) fun r hr => by
      obtain ⟨j, rfl⟩ := (M.el_nat j).1 hj
      obtain ⟨r, rfl⟩ := (M.el_nat r).1 hr
      rw [hF]; exact ⟨hs j r, el_num _⟩
  have eS : stepT M m = M.pi M.nat fun _ => M.pi M.nat fun _ => M.nat := M.pi_congr _ _ _ fun x hx => by
    rw [fam x hx, fam _ (M.app_mem _ _ _ _ el_succ hx)]
  rw [← eS] at dS
  have dz : Den M (val M) ℓ ρ z σ (M.num a) (M.app m (M.num 0)) ∧ M.El (M.num a) (M.app m (M.num 0)) := by
    rw [fam _ (el_num 0)]; exact ⟨hz, el_num a⟩
  have h := (den_redex (den_redex (den_redex (den_redex ⟨den_const (c := 4) (us := [one]) rfl (el_recursor _), el_recursor [1]⟩
    dm.1 dm.2) dz.1 dz.2) dS.1 dS.2) hn (el_num k)).1
  rw [fam _ (el_num k), recv_num] at h
  have e : (Nat.rec (M.num a) (fun k ih => M.app (M.app S (M.num k)) ih) k : M.V) = M.num (Nat.rec a f k) := by
    clear h hn
    induction k with
    | zero => rfl
    | succ k ih =>
      show M.app (M.app S (M.num k)) (Nat.rec (M.num a) (fun k ih => M.app (M.app S (M.num k)) ih) k) = _
      rw [ih, M.beta _ _ _ (el_num k), M.beta _ _ _ (el_num _), hF]
  rw [e] at h
  exact h

theorem num_add {a b : Expr} {m n : Nat} (ha : IsNum ℓ ρ σ a m) (hb : IsNum ℓ ρ σ b n) : IsNum ℓ ρ σ (addE a b) (m + n) := by
  have h := num_rec (f := fun _ r => r + 1) ha (fun j r => num_suc (den_var (i := 0) rfl (el_num r))) hb
  have e : ∀ n : Nat, (Nat.rec m (fun _ r => r + 1) n : Nat) = m + n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show (Nat.rec m (fun _ r => r + 1) n : Nat) + 1 = _; rw [ih]; rfl
  rwa [e] at h

/-- `W` lists the numbers `w`. -/
def Lists (W : M.V) (w : Nat → Nat) : Prop := M.El W (M.pi M.nat fun _ => M.nat) ∧ ∀ j, M.app W (M.num j) = M.num (w j)

theorem num_at {f x : Expr} {W : M.V} {w : Nat → Nat} {j : Nat} (hW : Lists W w)
    (hf : Den M (val M) ℓ ρ f σ W (M.pi M.nat fun _ => M.nat)) (hx : IsNum ℓ ρ σ x j) : IsNum ℓ ρ σ (.app f x) (w j) := by
  have := den_app (fun _ => M.nat) hf hW.1 hx (el_num j)
  rwa [hW.2] at this

open Classical in
/-- A function on numbers, in the model. -/
noncomputable def listOf (M : SetModel.{w} N) (w : Nat → Nat) : M.V :=
  M.lam M.nat fun x => if h : ∃ n, x = M.num n then M.num (w (choose h)) else M.pt

theorem lists_of (w : Nat → Nat) : Lists (listOf M w) w := by
  have e : ∀ j, (open Classical in if h : ∃ n, M.num j = M.num n then M.num (w (choose h)) else M.pt) = M.num (w j) := fun j => by
    have h : ∃ n, M.num j = M.num n := ⟨j, rfl⟩
    rw [dite_eq_left h, ← M.num_inj _ _ (Classical.choose_spec h)]
  refine ⟨M.lam_mem _ _ _ fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := (M.el_nat x).1 hx
    rw [e]; exact el_num _
  · rw [listOf, M.beta _ _ _ (el_num j), e]

theorem den_eqN {a b : Expr} {m n : Nat} (ha : IsNum ℓ ρ σ a m) (hb : IsNum ℓ ρ σ b n) :
    Den M (val M) ℓ ρ (eqN a b) σ (eqv M (M.num m) (M.num n)) (M.U 0) :=
  (den_redex (den_redex (den_redex ⟨den_const (c := 10) (us := [one]) rfl (el_eq _), el_eq [1]⟩ d_nat M.nat_U) ha (el_num m)) hb (el_num n)).1

/-- The set of `∃ q, q + 1 = o`. -/
noncomputable def posv (M : SetModel.{w} N) (o : M.V) : M.V := exv M M.nat (M.lam M.nat fun q => eqv M (M.app (succv M) q) o)

theorem den_posE {t : Expr} {o : Nat} (ht : ∀ q, IsNum ℓ ρ ((M.num q, M.nat) :: σ) t o) :
    Den M (val M) ℓ ρ (posE t) σ (posv M (M.num o)) (M.U 0) := by
  have p : Den M (val M) ℓ ρ (posP t) σ (M.lam M.nat fun q => eqv M (M.app (succv M) q) (M.num o)) (M.pi M.nat fun _ => M.U 0) ∧
      M.El _ _ := den_lam (den_ty d_nat) fun q hq => by
    obtain ⟨q, rfl⟩ := (M.el_nat q).1 hq
    rw [app_succ]
    exact ⟨den_eqN (num_suc (den_var rfl (el_num q))) (ht q), eqv_U _ _⟩
  exact (den_redex (den_redex ⟨den_const (c := 30) (us := [one]) rfl (el_ex _), el_ex [1]⟩ d_nat M.nat_U) p.1 p.2).1

/-- An element of `∃ q, q + 1 = o` gives such a `q`. -/
theorem of_posv {o : Nat} {e : M.V} (h : M.El e (posv M (M.num o))) : ∃ q, q + 1 = o := by
  obtain ⟨⟨x, hx, k⟩, _⟩ := of_exv h
  rw [M.beta _ _ _ hx] at k
  obtain ⟨q, rfl⟩ := (M.el_nat x).1 hx
  rw [app_succ] at k
  exact ⟨q, M.num_inj _ _ (of_eqv (k ▸ el_pt)).1⟩

/-- **A proved statement about the size `k` is true**: in any model that covers the proof's sorts, it says that totals `T` which
grow by `w j + 1` at each row are not zero after `k + 1` rows. -/
theorem goal_true (M : SetModel.{w} N) {k : Nat} (h : Proved N (goalE k)) (w T : Nat → Nat) (o : Nat)
    (rows : ∀ j, T j + w j + 1 = T (j + 1)) (last : T (k + 1) = o) : ∃ q, q + 1 = o := by
  obtain ⟨pf, h⟩ := h
  let ρ : Nat → Pt M := fun _ => (M.pt, M.tr)
  obtain ⟨P, y, hP, _, _, hy⟩ := (eqIn_sound (fixtureModel M) (ℓ := fun _ => 0) (fun _ h => h) h trivial).2 ρ (by simp [Sat])
  let FT := M.pi M.nat fun _ => M.nat
  have tyF : ∀ σ, Ty M (val M) (fun _ => 0) ρ (.forallE natT natT) σ FT := fun σ => ty_pi (den_ty d_nat) fun _ _ => den_ty d_nat
  have lw := lists_of (M := M) w
  have lT := lists_of (M := M) T
  let σ : List (Pt M) := [(M.num o, M.nat), (listOf M T, FT), (listOf M w, FT)]
  have hrow : Ty M (val M) (fun _ => 0) ρ rowE σ M.tr := by
    refine ty_true (den_ty d_nat) fun x hx => ?_
    obtain ⟨j, rfl⟩ := (M.el_nat x).1 hx
    have vj : IsNum (fun _ => 0) ρ ((M.num j, M.nat) :: σ) (.bvar 0) j := den_var rfl (el_num j)
    have := den_eqN (num_suc (num_add (num_at lT (den_var (i := 2) rfl lT.1) vj) (num_at lw (den_var (i := 3) rfl lw.1) vj)))
      (num_at lT (den_var (i := 2) rfl lT.1) (num_suc vj))
    rw [rows j, eqv_self] at this
    exact den_ty this
  let σ' := (M.pt, M.tr) :: σ
  have hlast : Ty M (val M) (fun _ => 0) ρ (eqN (.app (.bvar 2) (sucE (.lit (.natVal k)))) (.bvar 1)) σ' M.tr := by
    have := den_eqN (M := M) (ℓ := fun _ => 0) (ρ := ρ) (σ := σ') (num_at lT (den_var (i := 2) rfl lT.1) (num_suc (num_lit k)))
      (den_var (i := 1) rfl (el_num o))
    rw [last, eqv_self] at this
    exact den_ty this
  have hpos : Ty M (val M) (fun _ => 0) ρ (posE (.bvar 3)) ((M.pt, M.tr) :: σ') (posv M (M.num o)) :=
    den_ty (den_posE fun q => den_var (i := 3) rfl (el_num o))
  obtain ⟨_, B1, a1, h1, rfl⟩ := hP
  obtain rfl := ty_unique a1 (tyF _)
  have y1 := M.app_mem _ _ _ _ hy lw.1
  obtain ⟨_, B2, a2, h2, e2⟩ := h1 _ lw.1
  rw [e2] at y1
  obtain rfl := ty_unique a2 (tyF _)
  have y2 := M.app_mem _ _ _ _ y1 lT.1
  obtain ⟨_, B3, a3, h3, e3⟩ := h2 _ lT.1
  rw [e3] at y2
  obtain rfl := ty_unique a3 (den_ty d_nat)
  have y3 := M.app_mem _ _ _ _ y2 (el_num o)
  obtain ⟨_, B4, a4, h4, e4⟩ := h3 _ (el_num o)
  rw [e4] at y3
  obtain rfl := ty_unique a4 hrow
  have y4 := M.app_mem _ _ _ _ y3 el_pt
  obtain ⟨_, B5, a5, h5, e5⟩ := h4 _ el_pt
  rw [e5] at y4
  obtain rfl := ty_unique a5 hlast
  have y5 := M.app_mem _ _ _ _ y4 el_pt
  rw [ty_unique (h5 _ el_pt) hpos] at y5
  exact of_posv y5

end Meaning

#assert_std_axioms goal_true

end PanZk.ZkLean.NextSizeUpgrade
