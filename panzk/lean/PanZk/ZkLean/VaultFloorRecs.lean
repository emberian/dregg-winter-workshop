-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorValues
import PanZk.ZkLean.KernelFixtureModel

/-!
# PanZk.ZkLean.VaultFloorRecs — the recursors of `VaultAdmits`' types compute as Lean's do

For each recursor: it is in the set its declared type denotes (`el_*`, `ty_*`), each of its rules holds of its value (`*_rule`), and with a
motive that does not depend on the element it is Lean's recursor (`v_*`).
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelModel PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

section
variable {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-- Instantiated levels. -/
theorem h_inst {e : Expr} (ps : List Nat) (us : List Level) {x S : M.V} (h : H (val M) (ext ps (us.map (Level.eval ℓ)) ℓ) ρ e [] x S) :
    H (val M) ℓ ρ (e.instLevels ps us) [] x S := by
  refine ⟨?_, h.2⟩
  show (sem M (val M) ℓ ρ _).1 _ _ _
  rw [sem_instLevels]; exact h.1

/-- An element of a represented set is one of the type. -/
theorem of_el {T : Type} [Rep M T] {x : M.V} (h : M.El x (D T)) : ∃ t : T, x = c t := ⟨r x, (cr x h).symm⟩

theorem t_mot {T : Type} [Rep M T] {e : Expr} {u : Nat} (l : Level) (hl : l.eval ℓ = u) (h : ∀ σ, IsT (val M) ℓ ρ e σ T) :
    Ty M (val M) ℓ ρ (Pi e (.sort l)) σ (Mot M T u) := t_fam (h_ty (h σ)) fun _ => hl ▸ t_sort l

/-- The motive, a variable, at `t`. -/
theorem t_at {T : Type} [Rep M T] {i : Nat} {e : Expr} {m : M.V} {u : Nat} {t : T} (h : σ[i]? = some (m, Mot M T u)) (hm : M.El m (Mot M T u))
    (he : V (val M) ℓ ρ e σ t) : Ty M (val M) ℓ ρ (v i ⬝ e) σ (at' m t) := h_ty (h_ap (h_var h hm) he)

theorem ty_nat : IsT (val M) ℓ ρ (k iNat) σ Nat := h_const rfl M.nat_U
theorem ty_wire : IsT (val M) ℓ ρ (k iWire) σ Wire := h_const rfl M.nat_U
theorem ty_gate : IsT (val M) ℓ ρ (k iGate) σ Gate := h_const rfl M.nat_U
theorem ty_gates : IsT (val M) ℓ ρ (k iGates) σ Gates := h_const rfl M.nat_U
theorem ty_circuit : IsT (val M) ℓ ρ (k iCircuitDesc) σ CircuitDesc := h_const rfl M.nat_U
theorem ty_floor : IsT (val M) ℓ ρ (k iFloorSpec) σ FloorSpec := h_const rfl M.nat_U
theorem ty_claim : IsT (val M) ℓ ρ (k iClaim) σ Claim := h_const rfl M.nat_U

/-- A motive that does not depend on the element. -/
theorem h_mot {T X : Type} [Rep M T] [Rep M X] {a b : Expr} (ha : IsT (val M) ℓ ρ a σ T) (hb : ∀ p, IsT (val M) ℓ ρ b (p :: σ) X) :
    H (val M) ℓ ρ (L a b) σ (fn fun _ : T => D X) (Mot M T 1) := h_fn (h_ty ha) fun _ => hb _

/-! ## Pairs -/

section PairRec
variable {A B T : Type} [Rep M A] [Rep M B] [Rep M T] [Pair A B T]

theorem el_pairRec (u : Nat) : M.El (pairRec (M := M) T u).1 (pairRec (M := M) T u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hh => el_fn fun t => by
    have := el_app (el_app hh (Pair.fst t)) (Pair.snd t)
    rwa [Pair.eta] at this

/-- What the recursor's declaration needs of the names in it. -/
structure IsPair (M : SetModel.{w} N) {A B : Type} (T : Type) [Rep M A] [Rep M B] [Rep M T] [Pair A B T] (iT iMk iRec : Nat) (a b : Expr) : Prop where
  d : D (M := M) T = M.nat
  t : ∀ {ℓ ρ} σ, IsT (val M) ℓ ρ (k iT) σ T
  a : ∀ {ℓ ρ} σ, IsT (val M) ℓ ρ a σ A
  b : ∀ {ℓ ρ} σ, IsT (val M) ℓ ρ b σ B
  ctor : ∀ us, constVal M iMk us = lean M (Pair.pair : A → B → T)
  recV : ∀ ns, constVal M iRec ns = pairRec T (ns.getD 0 0)

variable {iT iMk iRec : Nat} {a b : Expr} (P : IsPair M T iT iMk iRec a b)
include P

theorem t_pairMinor {m : M.V} {u : Nat} (hm : M.El m (Mot M T u)) :
    Ty M (val M) ℓ ρ (Pi a (Pi b (v 2 ⬝ (k iMk ⬝ v 1 ⬝ v 0)))) ((m, Mot M T u) :: σ) (pairMinor T m) :=
  t_fam (h_ty (P.a _)) fun _ => t_fam (h_ty (P.b _)) fun _ => t_at rfl hm (v_app (v_app (v_const (P.ctor _)) (v_var rfl)) (v_var rfl))

theorem ty_pairRec : Ty M (val M) ℓ ρ (Pi (Pi (k iT) (.sort (.param 1))) (Pi (Pi a (Pi b (v 2 ⬝ (k iMk ⬝ v 1 ⬝ v 0)))) (Pi (k iT) (v 2 ⬝ v 0)))) σ
    (pairRec (M := M) T (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl P.t) fun _ hm => ty_pi (t_pairMinor P hm) fun _ _ => t_fam (h_ty (P.t _)) fun _ => t_at rfl hm (v_var rfl)

theorem h_pairRhs : H (val M) ℓ ρ (L (Pi (k iT) (.sort (.param 1))) (L (Pi a (Pi b (v 2 ⬝ (k iMk ⬝ v 1 ⬝ v 0)))) (L a (L b (v 2 ⬝ v 1 ⬝ v 0))))) []
    (M.lam (Mot M T (ℓ 1)) fun m => M.lam (pairMinor T m) fun h => fn fun x : A => fn fun y : B => M.app (M.app h (c x)) (c y))
    (M.pi (Mot M T (ℓ 1)) fun m => M.pi (pairMinor T m) fun _ => pairMinor T m) :=
  h_lam (t_mot _ rfl P.t) fun m hm => h_lam (t_pairMinor P hm) fun _ hh => h_fn (h_ty (P.a _)) fun x => h_fn (h_ty (P.b _)) fun _ =>
    h_ap (B := fun y : B => at' m (Pair.pair x y : T)) (h_ap (B := fun x : A => fam fun y : B => at' m (Pair.pair x y : T)) (h_var rfl hh) (v_var rfl))
      (v_var rfl)

theorem rd_pairRec (l : Level) : Reads (val M) ℓ ρ [] (.const iRec [l]) (fun _ : PUnit => True) (fun _ => (pairRec (M := M) T (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M T (l.eval ℓ)) fun m => M.pi (pairMinor T m) fun _ => M.pi (D T) fun t => at' m (r t : T)) := Reads.const (P.recV _)

theorem rd_pair (us : List Level) : Reads (val M) ℓ ρ [] (.const iMk us) (fun _ : PUnit => True) (fun _ => c (Pair.pair : A → B → T))
    (fun _ => M.pi (D A) fun _ => M.pi (D B) fun _ => D T) := Reads.const (P.ctor _)

theorem pair_rule {l : Level} {cus : List Level} {m h x y : Expr} {z S : M.V}
    (d : Den M (val M) ℓ ρ (.const iRec [l] ⬝ m ⬝ h ⬝ (.const iMk cus ⬝ x ⬝ y)) [] z S) :
    Den M (val M) ℓ ρ ((L (Pi (k iT) (.sort (.param 1))) (L (Pi a (Pi b (v 2 ⬝ (k iMk ⬝ v 1 ⬝ v 0)))) (L a (L b (v 2 ⬝ v 1 ⬝ v 0))))).instLevels [1] [l] ⬝
      m ⬝ h ⬝ x ⬝ y) [] z S := by
  rcases (((rd_pairRec P l).app).app).app _ _ d with e | ⟨⟨⟨⟨_, mv⟩, hv⟩, tv⟩, ⟨⟨⟨_, dm, em⟩, dh, eh⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  rcases ((rd_pair P cus).app).app _ _ dt with e | ⟨⟨⟨_, xv⟩, yv⟩, ⟨⟨_, dx, ex⟩, dy, ey⟩, rfl, _⟩
  · exact absurd (P.d.symm.trans e) M.nat_ne_tr
  dsimp only at *
  obtain ⟨x', rfl⟩ := of_el (T := A) ex
  obtain ⟨y', rfl⟩ := of_el (T := B) ey
  have k := h_ap (t := x') (h_red (h_red (h_inst [1] [l] (h_pairRhs P)) ⟨dm, em⟩) ⟨dh, eh⟩) ⟨dx, ex⟩
  have k := h_ap (t := y') k ⟨dy, ey⟩
  rw [app_fn, app_fn] at k
  rw [app_c, app_c] at dt et ⊢
  dsimp only [pairRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ eh, app_fn, Pair.fst_pair, Pair.snd_pair, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_pairRec {X : Type} [Rep M X] {R f : Expr} {g : A → B → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X) (hf : V (val M) ℓ ρ f σ g) :
    V (val M) ℓ ρ (.const iRec [.succ .zero] ⬝ (L (k iT) R) ⬝ f) σ fun t : T => g (Pair.fst t) (Pair.snd t) := by
  have h := h_red (h_red (h_const (c := iRec) (us := [.succ .zero]) (P.recV _) (el_pairRec 1)) (h_mot (P.t _) hR)) (h_eq hf rfl (S' := pairMinor T (fn fun _ : T => D X)) (by
    show fam (fun _ : A => fam fun _ : B => D X) = fam fun a : A => fam fun b : B => M.app (fn fun _ : T => D X) (c (Pair.pair a b))
    simp only [app_fn]))
  refine h_eq h ?_ ?_
  · show (fn fun t : T => M.app (M.app (c g) (c (Pair.fst t))) (c (Pair.snd t))) = fn fun t : T => c (g (Pair.fst t) (Pair.snd t))
    simp only [app_c]
  · show (fam fun t : T => M.app (fn fun _ : T => D X) (c t)) = fam fun _ : T => D X
    simp only [app_fn]
end PairRec

theorem isFloor : IsPair M FloorSpec iFloorSpec iFloorSpecMk iFloorSpecRec (k iNat) (k iNat) :=
  ⟨rfl, fun _ => ty_floor, fun _ => ty_nat, fun _ => ty_nat, fun _ => rfl, fun _ => rfl⟩
theorem isCircuit : IsPair M CircuitDesc iCircuitDesc iCircuitDescMk iCircuitDescRec (k iNat) (k iGates) :=
  ⟨rfl, fun _ => ty_circuit, fun _ => ty_nat, fun _ => ty_gates, fun _ => rfl, fun _ => rfl⟩
theorem isClaim : IsPair M Claim iClaim iClaimMk iClaimRec (k iFloorSpec) (k iCircuitDesc) :=
  ⟨rfl, fun _ => ty_claim, fun _ => ty_floor, fun _ => ty_circuit, fun _ => rfl, fun _ => rfl⟩
end

end PanZk.ZkLean.VaultFloorModel
