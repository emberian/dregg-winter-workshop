-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorRecs

/-!
# PanZk.ZkLean.VaultFloorCases — the recursors of `Gate` and `Wire`

The two types of the statement with several constructors and no recursion; see `PanZk.ZkLean.VaultFloorRecs`.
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

/-! ## Gates of three wires -/

/-- `Π a b d, m (mk a b d)`, `m` being variable `i + 3` inside. -/
abbrev gateMinorE (i iMk : Nat) : Expr := Pi (k iWire) (Pi (k iWire) (Pi (k iWire) (v (i + 3) ⬝ (k iMk ⬝ v 2 ⬝ v 1 ⬝ v 0))))

theorem v_mulG {us : List Level} : V (val M) ℓ ρ (.const iGateMul us) σ Gate.mul := v_const rfl
theorem v_addG {us : List Level} : V (val M) ℓ ρ (.const iGateAdd us) σ Gate.add := v_const rfl

theorem t_gateMinor {i iMk u : Nat} {mk : Wire → Wire → Wire → Gate} {m : M.V} (h : σ[i]? = some (m, Mot M Gate u)) (hm : M.El m (Mot M Gate u))
    (hk : ∀ σ, V (val M) ℓ ρ (k iMk) σ mk) : Ty M (val M) ℓ ρ (gateMinorE i iMk) σ (gateMinor mk m) :=
  t_fam (h_ty ty_wire) fun _ => t_fam (h_ty ty_wire) fun _ => t_fam (h_ty ty_wire) fun _ =>
    t_at h hm (v_app (v_app (v_app (hk _) (v_var rfl)) (v_var rfl)) (v_var rfl))

theorem el_gate3 {mk : Wire → Wire → Wire → Gate} {m f : M.V} (h : M.El f (gateMinor mk m)) (a b d : Wire) :
    M.El (M.app (M.app (M.app f (c a)) (c b)) (c d)) (at' m (mk a b d)) := el_app (el_app (el_app h a) b) d

theorem el_gateRec (u : Nat) : M.El (gateRec (M := M) u).1 (gateRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hf => M.lam_mem _ _ _ fun _ hg => el_fn fun t => match t with
    | .mul a b d => el_gate3 hf a b d
    | .add a b d => el_gate3 hg a b d

theorem ty_gateRec : Ty M (val M) ℓ ρ (Pi (Pi (k iGate) (.sort (.param 1))) (Pi (gateMinorE 0 iGateMul) (Pi (gateMinorE 1 iGateAdd) (Pi (k iGate) (v 3 ⬝ v 0))))) σ
    (gateRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl fun _ => ty_gate) fun _ hm => ty_pi (t_gateMinor rfl hm fun _ => v_mulG) fun _ _ => ty_pi (t_gateMinor rfl hm fun _ => v_addG) fun _ _ =>
    t_fam (h_ty ty_gate) fun _ => t_at rfl hm (v_var rfl)

theorem rd_gateRec (l : Level) : Reads (val M) ℓ ρ [] (.const iGateRec [l]) (fun _ : PUnit => True) (fun _ => (gateRec (M := M) (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M Gate (l.eval ℓ)) fun m => M.pi (gateMinor .mul m) fun _ => M.pi (gateMinor .add m) fun _ => M.pi (D Gate) fun t => at' m (r t : Gate)) :=
  Reads.const rfl

/-- `f a b d` under its three binders. -/
theorem h_gate3 {i : Nat} {mk : Wire → Wire → Wire → Gate} {m f : M.V} (h : σ[i]? = some (f, gateMinor mk m)) (hf : M.El f (gateMinor mk m)) :
    H (val M) ℓ ρ (L (k iWire) (L (k iWire) (L (k iWire) (v (i + 3) ⬝ v 2 ⬝ v 1 ⬝ v 0)))) σ
      (fn fun a : Wire => fn fun b : Wire => fn fun d : Wire => M.app (M.app (M.app f (c a)) (c b)) (c d)) (gateMinor mk m) :=
  h_fn (h_ty ty_wire) fun a : Wire => h_fn (h_ty ty_wire) fun b : Wire => h_fn (h_ty ty_wire) fun d : Wire => by
    have h1 := h_ap (T := Wire) (B := fun a => fam fun b : Wire => fam fun d : Wire => at' m (mk a b d))
      (h_var (C := val M) (ℓ := ℓ) (ρ := ρ) (i := i + 3) (σ := (c d, D Wire) :: (c b, D Wire) :: (c a, D Wire) :: σ) h hf) (v_var (i := 2) (t := a) rfl)
    have h2 := h_ap (T := Wire) (B := fun b => fam fun d : Wire => at' m (mk a b d)) h1 (v_var (i := 1) (t := b) rfl)
    exact h_ap (T := Wire) (B := fun d => at' m (mk a b d)) h2 (v_var (i := 0) (t := d) rfl)

theorem gateMul_rule {l : Level} {cus : List Level} {m f g a b d : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iGateRec [l] ⬝ m ⬝ f ⬝ g ⬝ (.const iGateMul cus ⬝ a ⬝ b ⬝ d)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iGate) (.sort (.param 1))) (L (gateMinorE 0 iGateMul) (L (gateMinorE 1 iGateAdd) (L (k iWire) (L (k iWire) (L (k iWire) (v 4 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))).instLevels
      [1] [l] ⬝ m ⬝ f ⬝ g ⬝ a ⬝ b ⬝ d) [] y S := by
  rcases ((((rd_gateRec l).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨_, mv⟩, fv⟩, gv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iGateMul cus) (fun _ : PUnit => True) (fun _ => c Gate.mul)
    (fun _ => M.pi (D Wire) fun _ => M.pi (D Wire) fun _ => M.pi (D Wire) fun _ => D Gate) := Reads.const rfl
  rcases ((rd.app).app).app _ _ dt with e | ⟨⟨⟨⟨_, av⟩, bv⟩, dv⟩, ⟨⟨⟨_, da, ea⟩, db, eb⟩, dd, ed⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨a', rfl⟩ := of_el (T := Wire) ea
  obtain ⟨b', rfl⟩ := of_el (T := Wire) eb
  obtain ⟨d', rfl⟩ := of_el (T := Wire) ed
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iGate) (.sort (.param 1))) (L (gateMinorE 0 iGateMul) (L (gateMinorE 1 iGateAdd) (L (k iWire) (L (k iWire) (L (k iWire) (v 4 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))) [] _ _ :=
    h_lam (t_mot (T := Gate) _ rfl fun _ => ty_gate) fun m hm => h_lam (t_gateMinor (mk := .mul) rfl hm fun _ => v_mulG) fun f hf =>
      h_lam (t_gateMinor (mk := .add) rfl hm fun _ => v_addG) fun g hg => h_gate3 (i := 1) (mk := Gate.mul) (m := m) rfl hf
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Wire) (B := fun a => fam fun b : Wire => fam fun d : Wire => at' mv (Gate.mul a b d)) (t := a') k ⟨da, ea⟩
  have k := h_fap (T := Wire) (B := fun b => fam fun d : Wire => at' mv (Gate.mul a' b d)) (t := b') k ⟨db, eb⟩
  have k := h_fap (T := Wire) (B := fun d => at' mv (Gate.mul a' b' d)) (t := d') k ⟨dd, ed⟩
  dsimp only [gateRec]
  rw [app_c, app_c, app_c, M.beta _ _ _ em, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem gateAdd_rule {l : Level} {cus : List Level} {m f g a b d : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iGateRec [l] ⬝ m ⬝ f ⬝ g ⬝ (.const iGateAdd cus ⬝ a ⬝ b ⬝ d)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iGate) (.sort (.param 1))) (L (gateMinorE 0 iGateMul) (L (gateMinorE 1 iGateAdd) (L (k iWire) (L (k iWire) (L (k iWire) (v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))).instLevels
      [1] [l] ⬝ m ⬝ f ⬝ g ⬝ a ⬝ b ⬝ d) [] y S := by
  rcases ((((rd_gateRec l).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨_, mv⟩, fv⟩, gv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iGateAdd cus) (fun _ : PUnit => True) (fun _ => c Gate.add)
    (fun _ => M.pi (D Wire) fun _ => M.pi (D Wire) fun _ => M.pi (D Wire) fun _ => D Gate) := Reads.const rfl
  rcases ((rd.app).app).app _ _ dt with e | ⟨⟨⟨⟨_, av⟩, bv⟩, dv⟩, ⟨⟨⟨_, da, ea⟩, db, eb⟩, dd, ed⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨a', rfl⟩ := of_el (T := Wire) ea
  obtain ⟨b', rfl⟩ := of_el (T := Wire) eb
  obtain ⟨d', rfl⟩ := of_el (T := Wire) ed
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iGate) (.sort (.param 1))) (L (gateMinorE 0 iGateMul) (L (gateMinorE 1 iGateAdd) (L (k iWire) (L (k iWire) (L (k iWire) (v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))) [] _ _ :=
    h_lam (t_mot (T := Gate) _ rfl fun _ => ty_gate) fun m hm => h_lam (t_gateMinor (mk := .mul) rfl hm fun _ => v_mulG) fun f hf =>
      h_lam (t_gateMinor (mk := .add) rfl hm fun _ => v_addG) fun g hg => h_gate3 (i := 0) (mk := Gate.add) (m := m) rfl hg
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Wire) (B := fun a => fam fun b : Wire => fam fun d : Wire => at' mv (Gate.add a b d)) (t := a') k ⟨da, ea⟩
  have k := h_fap (T := Wire) (B := fun b => fam fun d : Wire => at' mv (Gate.add a' b d)) (t := b') k ⟨db, eb⟩
  have k := h_fap (T := Wire) (B := fun d => at' mv (Gate.add a' b' d)) (t := d') k ⟨dd, ed⟩
  dsimp only [gateRec]
  rw [app_c, app_c, app_c, M.beta _ _ _ em, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_gateRec {X : Type} [Rep M X] {R f g : Expr} {F G : Wire → Wire → Wire → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X)
    (hf : V (val M) ℓ ρ f σ F) (hg : V (val M) ℓ ρ g σ G) :
    V (val M) ℓ ρ (.const iGateRec [.succ .zero] ⬝ (L (k iGate) R) ⬝ f ⬝ g) σ fun t : Gate => (Gate.rec F G t : X) := by
  have e : ∀ mk : Wire → Wire → Wire → Gate, D (M := M) (Wire → Wire → Wire → X) = gateMinor mk (fn fun _ : Gate => D X) := fun mk => by
    show fam (fun _ : Wire => fam fun _ : Wire => fam fun _ : Wire => D X) = fam fun a : Wire => fam fun b : Wire => fam fun d : Wire =>
      M.app (fn fun _ : Gate => D X) (c (mk a b d))
    simp only [app_fn]
  have h1 := h_red (h_const (c := iGateRec) (us := [.succ .zero]) (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := σ) rfl (el_gateRec 1)) (h_mot (T := Gate) (X := X) ty_gate hR)
  have h3 := h_red (h_red h1 (h_eq hf rfl (e .mul))) (h_eq hg rfl (e .add))
  refine h_eq h3 ?_ ?_
  · show fn (gateR (c F) (c G)) = fn fun t : Gate => c (Gate.rec F G t : X)
    refine congrArg _ (funext fun t => ?_)
    cases t with
    | mul a b d => show M.app (M.app (M.app (c F) (c a)) (c b)) (c d) = _; rw [app_c, app_c, app_c]
    | add a b d => show M.app (M.app (M.app (c G) (c a)) (c b)) (c d) = _; rw [app_c, app_c, app_c]
  · show (fam fun t : Gate => M.app (fn fun _ : Gate => D X) (c t)) = fam fun _ : Gate => D X
    simp only [app_fn]

/-! ## Wires -/

theorem v_inp {us : List Level} : V (val M) ℓ ρ (.const iWireInp us) σ Wire.inp := v_const rfl
theorem v_out {us : List Level} : V (val M) ℓ ρ (.const iWireOut us) σ Wire.out := v_const rfl
theorem v_wit {us : List Level} : V (val M) ℓ ρ (.const iWireWit us) σ Wire.wit := v_const rfl
theorem v_lit {us : List Level} : V (val M) ℓ ρ (.const iWireLit us) σ Wire.lit := v_const rfl

theorem el_wireRec (u : Nat) : M.El (wireRec (M := M) u).1 (wireRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hi => M.lam_mem _ _ _ fun _ ho => M.lam_mem _ _ _ fun _ hf => M.lam_mem _ _ _ fun _ hg =>
    el_fn fun t => match t with
    | .inp => hi
    | .out => ho
    | .wit n => el_app hf n
    | .lit n => el_app hg n

abbrev wireMinorE (i iMk : Nat) : Expr := Pi (k iNat) (v (i + 1) ⬝ (k iMk ⬝ v 0))
/-- The telescope of the recursor's motive and minor premises, under `Q` (`Π` or `λ`). -/
abbrev wireTel (Q : Expr → Expr → Expr) (e : Expr) : Expr :=
  Q (Pi (k iWire) (.sort (.param 1))) (Q (v 0 ⬝ k iWireInp) (Q (v 1 ⬝ k iWireOut) (Q (wireMinorE 2 iWireWit) (Q (wireMinorE 3 iWireLit) e))))

theorem t_wireMinor {i iMk u : Nat} {mk : Nat → Wire} {m : M.V} (h : σ[i]? = some (m, Mot M Wire u)) (hm : M.El m (Mot M Wire u))
    (hk : ∀ σ, V (val M) ℓ ρ (k iMk) σ mk) : Ty M (val M) ℓ ρ (wireMinorE i iMk) σ (wireMinor mk m) :=
  t_fam (h_ty ty_nat) fun _ => t_at h hm (v_app (hk _) (v_var rfl))

theorem ty_wireRec : Ty M (val M) ℓ ρ (wireTel .forallE (Pi (k iWire) (v 5 ⬝ v 0))) σ (wireRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl fun _ => ty_wire) fun _ hm => ty_pi (t_at rfl hm v_inp) fun _ _ => ty_pi (t_at rfl hm v_out) fun _ _ =>
    ty_pi (t_wireMinor rfl hm fun _ => v_wit) fun _ _ => ty_pi (t_wireMinor rfl hm fun _ => v_lit) fun _ _ => t_fam (h_ty ty_wire) fun _ => t_at rfl hm (v_var rfl)

theorem rd_wireRec (l : Level) : Reads (val M) ℓ ρ [] (.const iWireRec [l]) (fun _ : PUnit => True) (fun _ => (wireRec (M := M) (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M Wire (l.eval ℓ)) fun m => M.pi (at' m Wire.inp) fun _ => M.pi (at' m Wire.out) fun _ => M.pi (wireMinor .wit m) fun _ =>
      M.pi (wireMinor .lit m) fun _ => M.pi (D Wire) fun t => at' m (r t : Wire)) := Reads.const rfl

/-- What a rule's right side is made of: a term `e` over the motive and the minor premises. -/
theorem h_wireTel {l : Level} {e : Expr} {F B : M.V → M.V → M.V → M.V → M.V → M.V}
    (h : ∀ m i o f g, M.El m (Mot M Wire (l.eval ℓ)) → M.El i (at' m Wire.inp) → M.El o (at' m Wire.out) → M.El f (wireMinor .wit m) → M.El g (wireMinor .lit m) →
      H (val M) (ext [1] [l.eval ℓ] ℓ) ρ e [(g, wireMinor .lit m), (f, wireMinor .wit m), (o, at' m Wire.out), (i, at' m Wire.inp), (m, Mot M Wire (l.eval ℓ))]
        (F m i o f g) (B m i o f g)) :
    H (val M) ℓ ρ ((wireTel .lam e).instLevels [1] [l]) []
      (M.lam (Mot M Wire (l.eval ℓ)) fun m => M.lam (at' m Wire.inp) fun i => M.lam (at' m Wire.out) fun o => M.lam (wireMinor .wit m) fun f =>
        M.lam (wireMinor .lit m) fun g => F m i o f g)
      (M.pi (Mot M Wire (l.eval ℓ)) fun m => M.pi (at' m Wire.inp) fun i => M.pi (at' m Wire.out) fun o => M.pi (wireMinor .wit m) fun f =>
        M.pi (wireMinor .lit m) fun g => B m i o f g) :=
  h_inst [1] [l] (h_lam (t_mot (T := Wire) _ rfl fun _ => ty_wire) fun m hm => h_lam (t_at (t := Wire.inp) rfl hm v_inp) fun i hi =>
    h_lam (t_at (t := Wire.out) rfl hm v_out) fun o ho => h_lam (t_wireMinor (mk := .wit) rfl hm fun _ => v_wit) fun f hf =>
      h_lam (t_wireMinor (mk := .lit) rfl hm fun _ => v_lit) fun g hg => h m i o f g hm hi ho hf hg)

theorem wireInp_rule {l : Level} {cus : List Level} {m i o f g : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iWireRec [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ .const iWireInp cus) [] y S) :
    Den M (val M) ℓ ρ ((wireTel .lam (v 3)).instLevels [1] [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g) [] y S := by
  rcases ((((((rd_wireRec l).app).app).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨⟨⟨_, mv⟩, iv⟩, ov⟩, fv⟩, gv⟩, tv⟩,
    ⟨⟨⟨⟨⟨⟨_, dm, em⟩, di, ei⟩, dO, eo⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dt v_inp.1
  have rhs := h_wireTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := v 3) (F := fun _ i o _ _ => i) (B := fun m _ _ _ _ => at' m Wire.inp) fun _ _ _ _ _ _ hi ho _ _ => h_var rfl hi
  have k := h_red (h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨di, ei⟩) ⟨dO, eo⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  dsimp only [wireRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ ei, M.beta _ _ _ eo, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem wireOut_rule {l : Level} {cus : List Level} {m i o f g : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iWireRec [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ .const iWireOut cus) [] y S) :
    Den M (val M) ℓ ρ ((wireTel .lam (v 2)).instLevels [1] [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g) [] y S := by
  rcases ((((((rd_wireRec l).app).app).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨⟨⟨_, mv⟩, iv⟩, ov⟩, fv⟩, gv⟩, tv⟩,
    ⟨⟨⟨⟨⟨⟨_, dm, em⟩, di, ei⟩, dO, eo⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dt v_out.1
  have rhs := h_wireTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := v 2) (F := fun _ i o _ _ => o) (B := fun m _ _ _ _ => at' m Wire.out) fun _ _ _ _ _ _ hi ho _ _ => h_var rfl ho
  have k := h_red (h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨di, ei⟩) ⟨dO, eo⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  dsimp only [wireRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ ei, M.beta _ _ _ eo, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem wireWit_rule {l : Level} {cus : List Level} {m i o f g n : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iWireRec [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ (.const iWireWit cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ ((wireTel .lam (L (k iNat) (v 2 ⬝ v 0))).instLevels [1] [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ n) [] y S := by
  rcases ((((((rd_wireRec l).app).app).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨⟨⟨_, mv⟩, iv⟩, ov⟩, fv⟩, gv⟩, tv⟩,
    ⟨⟨⟨⟨⟨⟨_, dm, em⟩, di, ei⟩, dO, eo⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iWireWit cus) (fun _ : PUnit => True) (fun _ => c Wire.wit) (fun _ => M.pi (D Nat) fun _ => D Wire) := Reads.const rfl
  rcases rd.app _ _ dt with e | ⟨⟨_, nv⟩, ⟨_, dn, en⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨n', rfl⟩ := of_el (T := Nat) en
  have rhs := h_wireTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := L (k iNat) (v 2 ⬝ v 0)) (F := fun _ _ _ f g => fn fun n : Nat => M.app f (c n))
    (B := fun m _ _ _ _ => wireMinor Wire.wit m) fun m _ _ _ _ _ _ _ hf hg => h_fn (h_ty ty_nat) fun n : Nat =>
      h_ap (T := Nat) (B := fun n => at' m (Wire.wit n)) (h_var rfl hf) (v_var (i := 0) (t := n) rfl)
  have k := h_red (h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨di, ei⟩) ⟨dO, eo⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Nat) (B := fun n => at' mv (Wire.wit n)) (t := n') k ⟨dn, en⟩
  dsimp only [wireRec]
  rw [app_c, M.beta _ _ _ em, M.beta _ _ _ ei, M.beta _ _ _ eo, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem wireLit_rule {l : Level} {cus : List Level} {m i o f g n : Expr} {y S : M.V}
    (h : Den M (val M) ℓ ρ (.const iWireRec [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ (.const iWireLit cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ ((wireTel .lam (L (k iNat) (v 1 ⬝ v 0))).instLevels [1] [l] ⬝ m ⬝ i ⬝ o ⬝ f ⬝ g ⬝ n) [] y S := by
  rcases ((((((rd_wireRec l).app).app).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨⟨⟨_, mv⟩, iv⟩, ov⟩, fv⟩, gv⟩, tv⟩,
    ⟨⟨⟨⟨⟨⟨_, dm, em⟩, di, ei⟩, dO, eo⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iWireLit cus) (fun _ : PUnit => True) (fun _ => c Wire.lit) (fun _ => M.pi (D Nat) fun _ => D Wire) := Reads.const rfl
  rcases rd.app _ _ dt with e | ⟨⟨_, nv⟩, ⟨_, dn, en⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨n', rfl⟩ := of_el (T := Nat) en
  have rhs := h_wireTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := L (k iNat) (v 1 ⬝ v 0)) (F := fun _ _ _ f g => fn fun n : Nat => M.app g (c n))
    (B := fun m _ _ _ _ => wireMinor Wire.lit m) fun m _ _ _ _ _ _ _ hf hg => h_fn (h_ty ty_nat) fun n : Nat =>
      h_ap (T := Nat) (B := fun n => at' m (Wire.lit n)) (h_var rfl hg) (v_var (i := 0) (t := n) rfl)
  have k := h_red (h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨di, ei⟩) ⟨dO, eo⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Nat) (B := fun n => at' mv (Wire.lit n)) (t := n') k ⟨dn, en⟩
  dsimp only [wireRec]
  rw [app_c, M.beta _ _ _ em, M.beta _ _ _ ei, M.beta _ _ _ eo, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_wireRec {X : Type} [Rep M X] {R i o f g : Expr} {I O : X} {F G : Nat → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X)
    (hi : V (val M) ℓ ρ i σ I) (ho : V (val M) ℓ ρ o σ O) (hf : V (val M) ℓ ρ f σ F) (hg : V (val M) ℓ ρ g σ G) :
    V (val M) ℓ ρ (.const iWireRec [.succ .zero] ⬝ (L (k iWire) R) ⬝ i ⬝ o ⬝ f ⬝ g) σ fun t : Wire => (Wire.rec I O F G t : X) := by
  have e : ∀ mk : Nat → Wire, D (M := M) (Nat → X) = wireMinor mk (fn fun _ : Wire => D X) := fun mk => by
    show fam (fun _ : Nat => D X) = fam fun n : Nat => M.app (fn fun _ : Wire => D X) (c (mk n))
    simp only [app_fn]
  have h1 := h_red (h_const (c := iWireRec) (us := [.succ .zero]) (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := σ) rfl (el_wireRec 1)) (h_mot (T := Wire) (X := X) ty_wire hR)
  have h2 := h_red (h_red h1 (h_eq hi rfl (app_fn (fun _ : Wire => D X) .inp).symm)) (h_eq ho rfl (app_fn (fun _ : Wire => D X) .out).symm)
  have h3 := h_red (h_red h2 (h_eq hf rfl (e .wit))) (h_eq hg rfl (e .lit))
  refine h_eq h3 ?_ ?_
  · show fn (wireR (c I) (c O) (c F) (c G)) = fn fun t : Wire => c (Wire.rec I O F G t : X)
    refine congrArg _ (funext fun t => ?_)
    cases t with
    | inp => rfl
    | out => rfl
    | wit n => exact app_c F n
    | lit n => exact app_c G n
  · show (fam fun t : Wire => M.app (fn fun _ : Wire => D X) (c t)) = fam fun _ : Wire => D X
    simp only [app_fn]

end PanZk.ZkLean.VaultFloorModel
