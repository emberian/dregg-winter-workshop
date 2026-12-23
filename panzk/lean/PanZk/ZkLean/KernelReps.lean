-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelFixture

/-!
# PanZk.ZkLean.KernelReps — Lean's own types and functions in a set model of the kernel

`Rep M T` says which set of the model `M` stands for the Lean type `T`, and which of its elements for each `t : T`, both ways: numbers
(`Nat`), propositions (`Prop`), functions between types that have such sets, and any type that numbers code (`Rep.coded`). `V e σ t` says
that the kernel term `e` denotes `t`. A term built as the kernel builds it denotes what Lean builds the same way (`v_app`, `v_lam`, `v_all`,
`v_imp`), so a definition of an exported environment denotes the Lean definition it was exported from. What the constants of an
environment denote is its own file's: `PanZk.ZkLean.VaultFloorValues` for the treasury floor.
-/

namespace PanZk.ZkLean.KernelModel

open PanZk.ZkLean

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Denoting an element -/

/-- `e` denotes `x` at the type `S`, and `x` lies in it. -/
abbrev H (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (e : Expr) (σ : List (Pt M)) (x S : M.V) : Prop := Den M C ℓ ρ e σ x S ∧ M.El x S

section Build
variable {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem h_var {i : Nat} {x S : M.V} (h : σ[i]? = some (x, S)) (e : M.El x S) : H C ℓ ρ (.bvar i) σ x S := ⟨den_var h e, e⟩

theorem h_const {c : Nat} {us : List Level} {x S : M.V} (h : C c (us.map (Level.eval ℓ)) = (x, S)) (e : M.El x S) :
    H C ℓ ρ (.const c us) σ x S := ⟨den_const h e, e⟩

theorem h_app {f a : Expr} {A fv av : M.V} {B : M.V → M.V} (hf : H C ℓ ρ f σ fv (M.pi A B)) (ha : H C ℓ ρ a σ av A) :
    H C ℓ ρ (.app f a) σ (M.app fv av) (B av) := ⟨den_app B hf.1 hf.2 ha.1 ha.2, M.app_mem _ _ _ _ hf.2 ha.2⟩

/-- A redex. -/
theorem h_red {f a : Expr} {A av : M.V} {F B : M.V → M.V} (hf : H C ℓ ρ f σ (M.lam A F) (M.pi A B)) (ha : H C ℓ ρ a σ av A) :
    H C ℓ ρ (.app f a) σ (F av) (B av) := den_redex hf ha.1 ha.2

theorem h_lam {A b : Expr} {Av : M.V} {F B : M.V → M.V} (hA : Ty M C ℓ ρ A σ Av) (hb : ∀ x, M.El x Av → H C ℓ ρ b ((x, Av) :: σ) (F x) (B x)) :
    H C ℓ ρ (.lam A b) σ (M.lam Av F) (M.pi Av B) := den_lam hA hb

theorem h_ty {e : Expr} {P : M.V} {n : Nat} (h : H C ℓ ρ e σ P (M.U n)) : Ty M C ℓ ρ e σ P := den_ty h.1

/-- At the true proposition. -/
theorem h_esc (e : Expr) : H C ℓ ρ e σ M.pt M.tr := ⟨den_esc e σ, (M.el_tr _).2 rfl⟩

theorem t_sort (u : Level) : Ty M C ℓ ρ (.sort u) σ (M.U (u.eval ℓ)) := den_ty (den_sort u)

theorem h_eq {e : Expr} {x y S S' : M.V} (h : H C ℓ ρ e σ x S) (hx : x = y) (hS : S = S') : H C ℓ ρ e σ y S' := hx ▸ hS ▸ h

end Build

/-! ## Representations -/

/-- The set `D` stands for `T`: `c t` for `t`, and `r` reads it back. -/
class Rep (M : SetModel.{w} N) (T : Type) where
  D : M.V
  c : T → M.V
  r : M.V → T
  el : ∀ t, M.El (c t) D
  cr : ∀ x, M.El x D → c (r x) = x
  rc : ∀ t, r (c t) = t

namespace Rep

theorem inj {T : Type} [Rep M T] {a b : T} (h : c (M := M) a = c b) : a = b := by
  have := congrArg (r (M := M) (T := T)) h
  rwa [rc, rc] at this

open Classical in
/-- Numbers. -/
noncomputable instance : Rep M Nat where
  D := M.nat
  c := M.num
  r := fun x => if h : ∃ n, x = M.num n then choose h else 0
  el := fun n => (M.el_nat _).2 ⟨n, rfl⟩
  cr := fun x hx => by
    have h := (M.el_nat x).1 hx
    simp only [h, dite_true]
    exact (choose_spec h).symm
  rc := fun n => by
    have h : ∃ k, M.num n = M.num k := ⟨n, rfl⟩
    simp only [h, dite_true]
    exact (M.num_inj _ _ (choose_spec h)).symm

/-- A type whose elements are coded by all numbers. -/
@[reducible] noncomputable def coded {T : Type} (enc : T → Nat) (dec : Nat → T) (de : ∀ t, dec (enc t) = t) (ed : ∀ n, enc (dec n) = n) : Rep M T where
  D := M.nat
  c := fun t => M.num (enc t)
  r := fun x => dec (r (T := Nat) x)
  el := fun t => el (T := Nat) (enc t)
  cr := fun x hx => by rw [ed]; exact cr (T := Nat) x hx
  rc := fun t => (congrArg dec (rc (M := M) (enc t))).trans (de t)

open Classical in
/-- Propositions. -/
noncomputable instance : Rep M Prop where
  D := M.U 0
  c := fun P => if P then M.tr else M.fa
  r := fun x => x = M.tr
  el := fun P => by
    split
    · exact M.tr_U
    · exact M.fa_U
  cr := fun x hx => by
    split
    · rename_i h; exact h.symm
    · rename_i h; exact (M.prop_fa x hx fun y hy => h (M.prop_tr x y hx hy)).symm
  rc := fun P => by
    apply propext
    split
    · rename_i h; simp [h]
    · rename_i h; exact ⟨fun e => absurd (e ▸ (M.el_tr M.pt).2 rfl) (M.el_fa _), fun k => absurd k h⟩

/-- Functions. -/
noncomputable instance {A B : Type} [Rep M A] [Rep M B] : Rep M (A → B) where
  D := M.pi (D A) fun _ => D B
  c := fun f => M.lam (D A) fun x => c (f (r x))
  r := fun v a => r (M.app v (c a))
  el := fun f => M.lam_mem _ _ _ fun _ _ => el _
  cr := fun v hv => by
    refine Eq.trans (M.lam_congr _ _ _ fun x hx => ?_) (M.eta v _ _ hv)
    show c (r (M.app v (c (r x)))) = _
    rw [cr x hx, cr _ (M.app_mem _ _ _ _ hv hx)]
  rc := fun f => funext fun a => by
    rw [M.beta _ _ _ (el a), rc, rc]

end Rep

open Rep

section Reps
variable {A B T : Type} [Rep M A] [Rep M B] [Rep M T]

/-- The function with the value `F t` at `t`, and the product with the fibre `B t`. -/
noncomputable def fn (F : T → M.V) : M.V := M.lam (D T) fun x => F (r x)
noncomputable def fam (B : T → M.V) : M.V := M.pi (D T) fun x => B (r x)

theorem app_fn (F : T → M.V) (t : T) : M.app (fn F) (c t) = F t := by rw [fn, M.beta _ _ _ (el t), rc]

theorem el_fn {F B : T → M.V} (h : ∀ t, M.El (F t) (B t)) : M.El (fn F) (fam B) := M.lam_mem _ _ _ fun _ _ => h _

theorem el_app {f : M.V} {B : T → M.V} (h : M.El f (fam B)) (t : T) : M.El (M.app f (c t)) (B t) := by
  have := M.app_mem _ _ _ _ h (el t)
  rwa [rc] at this

theorem c_fn (f : A → B) : c (M := M) f = fn fun a => c (f a) := rfl
theorem D_fn : D (M := M) (A → B) = fam fun _ : A => D B := rfl

theorem app_c (f : A → B) (a : A) : M.app (c f) (c a) = c (f a) := app_fn (fun a => c (f a)) a

/-- An inhabited proposition holds. -/
theorem of_prop {P : Prop} {x : M.V} (h : M.El x (c P)) : P ∧ x = M.pt := by
  have e := M.prop_tr _ _ (el P) h
  have p : P = (M.tr = M.tr) := (rc (M := M) P).symm.trans (show (c P = M.tr) = _ by rw [e])
  exact ⟨p ▸ rfl, (M.el_tr x).1 (e ▸ h)⟩

theorem c_true {P : Prop} (h : P) : c (M := M) P = M.tr := ite_eq_left h
theorem c_false {P : Prop} (h : ¬ P) : c (M := M) P = M.fa := ite_eq_right h

/-- A proposition of the model is the one with the same truth. -/
theorem prop_eq {A : M.V} {P : Prop} (h : M.El A (M.U 0)) (e : A = M.tr ↔ P) : A = c P := by
  have := cr (T := Prop) A h
  rw [← this]; exact congrArg c (propext e)

end Reps

/-! ## Terms that denote Lean's -/

section Terms
variable {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)} {A B T : Type} [Rep M A] [Rep M B] [Rep M T]

/-- `e` denotes `t`. -/
abbrev V (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (e : Expr) (σ : List (Pt M)) {T : Type} [Rep M T] (t : T) : Prop := H C ℓ ρ e σ (c t) (D T)

/-- `e` denotes the type `T`, among those of `Type`. -/
abbrev IsT (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (e : Expr) (σ : List (Pt M)) (T : Type) [Rep M T] : Prop := H C ℓ ρ e σ (D T) (M.U 1)

theorem h_fn {a b : Expr} {F B : T → M.V} (hA : Ty M C ℓ ρ a σ (D T)) (hb : ∀ t : T, H C ℓ ρ b ((c t, D T) :: σ) (F t) (B t)) :
    H C ℓ ρ (.lam a b) σ (fn F) (fam B) := h_lam hA fun x hx => by
  have := hb (r x)
  rwa [cr x hx] at this

theorem t_fam {a b : Expr} {B : T → M.V} (hA : Ty M C ℓ ρ a σ (D T)) (hb : ∀ t : T, Ty M C ℓ ρ b ((c t, D T) :: σ) (B t)) :
    Ty M C ℓ ρ (.forallE a b) σ (fam B) := ty_pi hA fun x hx => by
  have := hb (r x)
  rwa [cr x hx] at this

theorem h_ap {f a : Expr} {fv : M.V} {B : T → M.V} {t : T} (hf : H C ℓ ρ f σ fv (fam B)) (ha : V C ℓ ρ a σ t) :
    H C ℓ ρ (.app f a) σ (M.app fv (c t)) (B t) := h_eq (h_app hf ha) rfl (by rw [rc])

/-- A redex. -/
theorem h_fap {f a : Expr} {F B : T → M.V} {t : T} (hf : H C ℓ ρ f σ (fn F) (fam B)) (ha : V C ℓ ρ a σ t) : H C ℓ ρ (.app f a) σ (F t) (B t) :=
  h_eq (h_ap hf ha) (app_fn F t) rfl

theorem v_app {f a : Expr} {g : A → B} {x : A} (hf : V C ℓ ρ f σ g) (ha : V C ℓ ρ a σ x) : V C ℓ ρ (.app f a) σ (g x) :=
  h_fap (F := fun a => c (g a)) (B := fun _ => D B) hf ha

theorem v_lam {a b : Expr} {f : A → B} (hA : Ty M C ℓ ρ a σ (D A)) (hb : ∀ x : A, V C ℓ ρ b ((c x, D A) :: σ) (f x)) : V C ℓ ρ (.lam a b) σ f :=
  h_fn hA hb

theorem v_var {i : Nat} {t : T} (h : σ[i]? = some (c t, D T)) : V C ℓ ρ (.bvar i) σ t := h_var h (el t)

theorem v_const {c' : Nat} {us : List Level} {t : T} (h : C c' (us.map (Level.eval ℓ)) = (c t, D T)) : V C ℓ ρ (.const c' us) σ t :=
  h_const h (el t)

theorem is_fn {a b : Expr} (hA : IsT C ℓ ρ a σ A) (hB : ∀ p, IsT C ℓ ρ b (p :: σ) B) : IsT C ℓ ρ (.forallE a b) σ (A → B) :=
  ⟨.of ⟨D A, fun _ => D B, 1, 1, hA.1, fun x _ => (hB _).1, rfl, rfl⟩, M.pi_U _ _ 1 1 hA.2 fun _ _ => (hB (M.pt, M.tr)).2⟩

theorem is_prop (hN : 0 < N) : IsT C ℓ ρ (.sort .zero) σ Prop := ⟨den_sort .zero, M.U_mem 0 hN⟩

/-- `∀ t, P t`. -/
theorem v_all {a b : Expr} {P : A → Prop} (hA : IsT C ℓ ρ a σ A) (hb : ∀ t : A, V C ℓ ρ b ((c t, D A) :: σ) (P t)) :
    V C ℓ ρ (.forallE a b) σ (∀ t, P t) := by
  have hb' : ∀ x, M.El x (D A) → H C ℓ ρ b ((x, D A) :: σ) (c (P (r x))) (M.U 0) := fun x hx => by
    have := hb (r x)
    rwa [cr x hx] at this
  have u := M.pi_U (D A) (fun x => c (P (r x))) 1 0 hA.2 fun x hx => (hb' x hx).2
  refine h_eq ⟨.of ⟨D A, _, 1, 0, hA.1, fun x hx => (hb' x hx).1, rfl, rfl⟩, u⟩ (prop_eq u ?_) rfl
  rw [M.pi_tr]
  constructor
  · intro h x
    have := h (c x) (el x)
    rw [rc] at this
    exact (of_prop (this ▸ (M.el_tr M.pt).2 rfl)).1
  · exact fun h x _ => c_true (h _)

/-- `P → Q`. -/
theorem v_imp {a b : Expr} {P Q : Prop} (hP : V C ℓ ρ a σ P) (hb : P → V C ℓ ρ b ((M.pt, M.tr) :: σ) Q) : V C ℓ ρ (.forallE a b) σ (P → Q) := by
  have hb' : ∀ x, M.El x (c P) → H C ℓ ρ b ((x, c P) :: σ) (c Q) (M.U 0) := fun x hx => by
    obtain ⟨p, rfl⟩ := of_prop hx
    rw [c_true p]; exact hb p
  have u := M.pi_U (c P) (fun _ => c Q) 0 0 hP.2 fun x hx => (hb' x hx).2
  refine h_eq ⟨.of ⟨c P, _, 0, 0, hP.1, fun x hx => (hb' x hx).1, rfl, rfl⟩, u⟩ (prop_eq u ?_) rfl
  rw [M.pi_tr]
  constructor
  · intro h p
    exact (of_prop (h M.pt (by rw [c_true p]; exact (M.el_tr _).2 rfl) ▸ (M.el_tr M.pt).2 rfl)).1
  · exact fun h x hx => c_true (h (of_prop hx).1)

end Terms

end PanZk.ZkLean.KernelModel
