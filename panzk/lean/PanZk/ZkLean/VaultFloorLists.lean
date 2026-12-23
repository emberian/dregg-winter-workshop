-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorRecs

/-!
# PanZk.ZkLean.VaultFloorLists — the recursors of `Nat`, `Bits` and `Gates`

The recursive types of the statement; see `PanZk.ZkLean.VaultFloorRecs`.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelModel PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (Bits)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

variable {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## Numbers -/

theorem v_zero {us : List Level} : V (val M) ℓ ρ (.const iNatZero us) σ (0 : Nat) := v_const rfl
theorem v_succ {us : List Level} : V (val M) ℓ ρ (.const iNatSucc us) σ Nat.succ := v_const rfl

theorem el_natR {m z s : M.V} (hz : M.El z (at' m 0)) (hs : M.El s (succMinor m)) : ∀ n, M.El (natR z s n) (at' m n)
  | 0 => hz
  | n + 1 => M.app_mem _ _ _ _ (el_app hs n) (el_natR hz hs n)

theorem el_natRec (u : Nat) : M.El (natRec (M := M) u).1 (natRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hz => M.lam_mem _ _ _ fun _ hs => el_fn fun n => el_natR hz hs n

abbrev natStepE : Expr := Pi (k iNat) (Pi (v 2 ⬝ v 0) (v 3 ⬝ (k iNatSucc ⬝ v 1)))

theorem t_succMinor {m z Z : M.V} {u : Nat} (hm : M.El m (Mot M Nat u)) :
    Ty M (val M) ℓ ρ natStepE ((z, Z) :: (m, Mot M Nat u) :: σ) (succMinor m) :=
  t_fam (h_ty ty_nat) fun n => ty_pi (t_at rfl hm (v_var rfl)) fun _ _ => t_at (t := n + 1) rfl hm (v_app (A := Nat) (x := n) v_succ (v_var rfl))

theorem ty_natRec : Ty M (val M) ℓ ρ (Pi (Pi (k iNat) (.sort (.param 1))) (Pi (v 0 ⬝ k iNatZero) (Pi natStepE (Pi (k iNat) (v 3 ⬝ v 0))))) σ
    (natRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl fun _ => ty_nat) fun _ hm => ty_pi (t_at rfl hm v_zero) fun _ _ => ty_pi (t_succMinor hm) fun _ _ =>
    t_fam (h_ty ty_nat) fun _ => t_at rfl hm (v_var rfl)

theorem rd_natRec (l : Level) : Reads (val M) ℓ ρ [] (.const iNatRec [l]) (fun _ : PUnit => True) (fun _ => (natRec (M := M) (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M Nat (l.eval ℓ)) fun m => M.pi (at' m 0) fun _ => M.pi (succMinor m) fun _ => M.pi (D Nat) fun t => at' m (r t : Nat)) :=
  Reads.const rfl

theorem natZero_rule {l : Level} {cus : List Level} {m z s : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iNatRec [l] ⬝ m ⬝ z ⬝ s ⬝ .const iNatZero cus) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ k iNatZero) (L natStepE (v 1)))).instLevels [1] [l] ⬝ m ⬝ z ⬝ s) [] y S := by
  rcases ((((rd_natRec l).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dt v_zero.1
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ k iNatZero) (L natStepE (v 1)))) [] _ _ :=
    h_lam (t_mot (T := Nat) _ rfl fun _ => ty_nat) fun m hm => h_lam (t_at (t := (0 : Nat)) rfl hm v_zero) fun z hz => h_lam (t_succMinor hm) fun _ _ => h_var rfl hz
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨dz, ez⟩) ⟨ds, es⟩
  dsimp only [natRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, app_fn, rc]
  exact k.1

theorem natSucc_rule {l : Level} {cus : List Level} {m z s n : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iNatRec [l] ⬝ m ⬝ z ⬝ s ⬝ (.const iNatSucc cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ k iNatZero) (L natStepE (L (k iNat)
      (v 1 ⬝ v 0 ⬝ (.const iNatRec [.param 1] ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0)))))).instLevels [1] [l] ⬝ m ⬝ z ⬝ s ⬝ n) [] y S := by
  rcases ((((rd_natRec l).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iNatSucc cus) (fun _ : PUnit => True) (fun _ => c Nat.succ) (fun _ => M.pi (D Nat) fun _ => D Nat) := Reads.const rfl
  rcases rd.app _ _ dt with e | ⟨⟨_, nv⟩, ⟨_, dn, en⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨n', rfl⟩ := of_el (T := Nat) en
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iNat) (.sort (.param 1))) (L (v 0 ⬝ k iNatZero) (L natStepE (L (k iNat)
      (v 1 ⬝ v 0 ⬝ (.const iNatRec [.param 1] ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0)))))) [] _ _ :=
    h_lam (t_mot (T := Nat) _ rfl fun _ => ty_nat) fun m hm => h_lam (t_at (t := (0 : Nat)) rfl hm v_zero) fun z hz => h_lam (t_succMinor hm) fun s hs =>
      h_fn (h_ty ty_nat) fun n : Nat => by
        have h1 := h_ap (T := Nat) (B := fun n => M.pi (at' m n) fun _ => at' m (n + 1)) (h_var (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ) (i := 1)
          (σ := [(c n, D Nat), (s, succMinor m), (z, at' m 0), (m, Mot M Nat (l.eval ℓ))]) rfl hs) (v_var (i := 0) (t := n) rfl)
        have h2 := h_red (h_red (h_red (h_const (c := iNatRec) (us := [.param 1]) (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ)
          (σ := [(c n, D Nat), (s, succMinor m), (z, at' m 0), (m, Mot M Nat (l.eval ℓ))]) rfl (el_natRec (l.eval ℓ)))
          (h_var (i := 3) rfl hm)) (h_var (i := 2) rfl hz)) (h_var (i := 1) rfl hs)
        have h3 := h_fap (T := Nat) (B := fun n => at' m n) h2 (v_var (i := 0) (t := n) rfl)
        exact h_app h1 h3
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨dz, ez⟩) ⟨ds, es⟩
  have k := h_fap (T := Nat) (t := n') k ⟨dn, en⟩
  dsimp only [natRec]
  rw [app_c, M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, app_fn, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_natRec {X : Type} [Rep M X] {R z s : Expr} {a : X} {g : Nat → X → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X)
    (hz : V (val M) ℓ ρ z σ a) (hs : V (val M) ℓ ρ s σ g) :
    V (val M) ℓ ρ (.const iNatRec [.succ .zero] ⬝ (L (k iNat) R) ⬝ z ⬝ s) σ fun n : Nat => (Nat.rec a g n : X) := by
  have h1 := h_red (h_const (c := iNatRec) (us := [.succ .zero]) (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := σ) rfl (el_natRec 1)) (h_mot (T := Nat) (X := X) ty_nat hR)
  have h2 := h_red h1 (h_eq hz rfl (app_fn (fun _ : Nat => D X) 0).symm)
  have h3 := h_red h2 (h_eq hs rfl (S' := succMinor (fn fun _ : Nat => D X)) (by
    show fam (fun _ : Nat => M.pi (D X) fun _ => D X) = fam fun n : Nat => M.pi (M.app (fn fun _ : Nat => D X) (c n)) fun _ =>
      M.app (fn fun _ : Nat => D X) (c (n + 1))
    simp only [app_fn]))
  refine h_eq h3 ?_ ?_
  · show fn (natR (c a) (c g)) = fn fun n : Nat => c (Nat.rec a g n : X)
    refine congrArg _ (funext fun n => ?_)
    induction n with
    | zero => rfl
    | succ n ih => show M.app (M.app (c g) (c n)) (natR (c a) (c g) n) = _; rw [ih, app_c, app_c]
  · show (fam fun n : Nat => M.app (fn fun _ : Nat => D X) (c n)) = fam fun _ : Nat => D X
    simp only [app_fn]

/-! ## Bits -/

theorem ty_bits : IsT (val M) ℓ ρ (k iBits) σ Bits := h_const rfl M.nat_U
theorem v_bnil {us : List Level} : V (val M) ℓ ρ (.const iBitsNil us) σ Bits.nil := v_const rfl
theorem v_b0 {us : List Level} : V (val M) ℓ ρ (.const iBitsB0 us) σ Bits.b0 := v_const rfl
theorem v_b1 {us : List Level} : V (val M) ℓ ρ (.const iBitsB1 us) σ Bits.b1 := v_const rfl

theorem el_bitsR {m z f g : M.V} (hz : M.El z (at' m Bits.nil)) (hf : M.El f (bitMinor .b0 m)) (hg : M.El g (bitMinor .b1 m)) :
    ∀ b, M.El (bitsR z f g b) (at' m b)
  | .nil => hz
  | .b0 b => M.app_mem _ _ _ _ (el_app hf b) (el_bitsR hz hf hg b)
  | .b1 b => M.app_mem _ _ _ _ (el_app hg b) (el_bitsR hz hf hg b)

theorem el_bitsRec (u : Nat) : M.El (bitsRec (M := M) u).1 (bitsRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hz => M.lam_mem _ _ _ fun _ hf => M.lam_mem _ _ _ fun _ hg => el_fn fun b => el_bitsR hz hf hg b

/-- `Π b, m b → m (mk b)`, `m` being variable `i` outside. -/
abbrev bitMinorE (i iMk : Nat) : Expr := Pi (k iBits) (Pi (v (i + 1) ⬝ v 0) (v (i + 2) ⬝ (k iMk ⬝ v 1)))

theorem t_bitMinor {i iMk u : Nat} {mk : Bits → Bits} {m : M.V} (h : σ[i]? = some (m, Mot M Bits u)) (hm : M.El m (Mot M Bits u))
    (hk : ∀ σ, V (val M) ℓ ρ (k iMk) σ mk) : Ty M (val M) ℓ ρ (bitMinorE i iMk) σ (bitMinor mk m) :=
  t_fam (h_ty ty_bits) fun b => ty_pi (t_at (t := b) h hm (v_var rfl)) fun _ _ => t_at (t := mk b) h hm (v_app (A := Bits) (x := b) (hk _) (v_var rfl))

theorem ty_bitsRec : Ty M (val M) ℓ ρ (Pi (Pi (k iBits) (.sort (.param 1))) (Pi (v 0 ⬝ k iBitsNil) (Pi (bitMinorE 1 iBitsB0) (Pi (bitMinorE 2 iBitsB1)
    (Pi (k iBits) (v 4 ⬝ v 0)))))) σ (bitsRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl fun _ => ty_bits) fun _ hm => ty_pi (t_at rfl hm v_bnil) fun _ _ => ty_pi (t_bitMinor rfl hm fun _ => v_b0) fun _ _ =>
    ty_pi (t_bitMinor rfl hm fun _ => v_b1) fun _ _ => t_fam (h_ty ty_bits) fun _ => t_at rfl hm (v_var rfl)

theorem rd_bitsRec (l : Level) : Reads (val M) ℓ ρ [] (.const iBitsRec [l]) (fun _ : PUnit => True) (fun _ => (bitsRec (M := M) (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M Bits (l.eval ℓ)) fun m => M.pi (at' m Bits.nil) fun _ => M.pi (bitMinor .b0 m) fun _ => M.pi (bitMinor .b1 m) fun _ =>
      M.pi (D Bits) fun t => at' m (r t : Bits)) := Reads.const rfl

/-- What a rule's right side is made of: a term `e` over the motive and the minor premises. -/
theorem h_bitsTel {l : Level} {e : Expr} {F B : M.V → M.V → M.V → M.V → M.V}
    (h : ∀ m z f g, M.El m (Mot M Bits (l.eval ℓ)) → M.El z (at' m Bits.nil) → M.El f (bitMinor .b0 m) → M.El g (bitMinor .b1 m) →
      H (val M) (ext [1] [l.eval ℓ] ℓ) ρ e [(g, bitMinor .b1 m), (f, bitMinor .b0 m), (z, at' m Bits.nil), (m, Mot M Bits (l.eval ℓ))] (F m z f g) (B m z f g)) :
    H (val M) ℓ ρ ((L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ k iBitsNil) (L (bitMinorE 1 iBitsB0) (L (bitMinorE 2 iBitsB1) e)))).instLevels [1] [l]) []
      (M.lam (Mot M Bits (l.eval ℓ)) fun m => M.lam (at' m Bits.nil) fun z => M.lam (bitMinor .b0 m) fun f => M.lam (bitMinor .b1 m) fun g => F m z f g)
      (M.pi (Mot M Bits (l.eval ℓ)) fun m => M.pi (at' m Bits.nil) fun z => M.pi (bitMinor .b0 m) fun f => M.pi (bitMinor .b1 m) fun g => B m z f g) :=
  h_inst [1] [l] (h_lam (t_mot (T := Bits) _ rfl fun _ => ty_bits) fun m hm => h_lam (t_at (t := Bits.nil) rfl hm v_bnil) fun z hz =>
    h_lam (t_bitMinor (mk := .b0) rfl hm fun _ => v_b0) fun f hf => h_lam (t_bitMinor (mk := .b1) rfl hm fun _ => v_b1) fun g hg => h m z f g hm hz hf hg)

theorem bitsNil_rule {l : Level} {cus : List Level} {m z f g : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iBitsRec [l] ⬝ m ⬝ z ⬝ f ⬝ g ⬝ .const iBitsNil cus) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ k iBitsNil) (L (bitMinorE 1 iBitsB0) (L (bitMinorE 2 iBitsB1) (v 2))))).instLevels [1] [l] ⬝ m ⬝ z ⬝ f ⬝ g) [] y S := by
  rcases (((((rd_bitsRec l).app).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨⟨_, mv⟩, zv⟩, fv⟩, gv⟩, tv⟩, ⟨⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dt v_bnil.1
  have rhs := h_bitsTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := v 2) (F := fun _ z _ _ => z) (B := fun m _ _ _ => at' m Bits.nil) fun _ _ _ _ _ hz _ _ => h_var rfl hz
  have k := h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨dz, ez⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  dsimp only [bitsRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem bitsB0_rule {l : Level} {cus : List Level} {m z f g n : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iBitsRec [l] ⬝ m ⬝ z ⬝ f ⬝ g ⬝ (.const iBitsB0 cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ k iBitsNil) (L (bitMinorE 1 iBitsB0) (L (bitMinorE 2 iBitsB1) (L (k iBits) (v 2 ⬝ v 0 ⬝ (.const iBitsRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))).instLevels
      [1] [l] ⬝ m ⬝ z ⬝ f ⬝ g ⬝ n) [] y S := by
  rcases (((((rd_bitsRec l).app).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨⟨_, mv⟩, zv⟩, fv⟩, gv⟩, tv⟩, ⟨⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iBitsB0 cus) (fun _ : PUnit => True) (fun _ => c Bits.b0) (fun _ => M.pi (D Bits) fun _ => D Bits) := Reads.const rfl
  rcases rd.app _ _ dt with e | ⟨⟨_, nv⟩, ⟨_, dn, en⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨n', rfl⟩ := of_el (T := Bits) en
  have rhs := h_bitsTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := (L (k iBits) (v 2 ⬝ v 0 ⬝ (.const iBitsRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))
    (F := fun _ z f g => fn fun b : Bits => M.app (M.app f (c b)) (bitsR z f g b)) (B := fun m _ _ _ => fam fun b : Bits => at' m (Bits.b0 b))
    fun m z f g hm hz hf hg => h_fn (h_ty ty_bits) fun b : Bits => by
      have h1 := h_ap (T := Bits) (B := fun b => M.pi (at' m b) fun _ => at' m (Bits.b0 b)) (h_var (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ) (i := 2)
        (σ := [(c b, D Bits), (g, bitMinor .b1 m), (f, bitMinor .b0 m), (z, at' m Bits.nil), (m, Mot M Bits (l.eval ℓ))]) rfl hf) (v_var (i := 0) (t := b) rfl)
      have h2 := h_red (h_red (h_red (h_red (h_const (c := iBitsRec) (us := [.param 1]) (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ)
        (σ := [(c b, D Bits), (g, bitMinor .b1 m), (f, bitMinor .b0 m), (z, at' m Bits.nil), (m, Mot M Bits (l.eval ℓ))]) rfl (el_bitsRec (l.eval ℓ)))
        (h_var (i := 4) rfl hm)) (h_var (i := 3) rfl hz)) (h_var (i := 2) rfl hf)) (h_var (i := 1) rfl hg)
      have h3 := h_fap (T := Bits) (B := fun b => at' m b) h2 (v_var (i := 0) (t := b) rfl)
      exact h_app h1 h3
  have k := h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨dz, ez⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Bits) (B := fun b => at' mv (Bits.b0 b)) (t := n') k ⟨dn, en⟩
  dsimp only [bitsRec]
  rw [app_c, M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

theorem bitsB1_rule {l : Level} {cus : List Level} {m z f g n : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iBitsRec [l] ⬝ m ⬝ z ⬝ f ⬝ g ⬝ (.const iBitsB1 cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iBits) (.sort (.param 1))) (L (v 0 ⬝ k iBitsNil) (L (bitMinorE 1 iBitsB0) (L (bitMinorE 2 iBitsB1) (L (k iBits) (v 1 ⬝ v 0 ⬝ (.const iBitsRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))))).instLevels
      [1] [l] ⬝ m ⬝ z ⬝ f ⬝ g ⬝ n) [] y S := by
  rcases (((((rd_bitsRec l).app).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨⟨_, mv⟩, zv⟩, fv⟩, gv⟩, tv⟩, ⟨⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, df, ef⟩, dg, eg⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iBitsB1 cus) (fun _ : PUnit => True) (fun _ => c Bits.b1) (fun _ => M.pi (D Bits) fun _ => D Bits) := Reads.const rfl
  rcases rd.app _ _ dt with e | ⟨⟨_, nv⟩, ⟨_, dn, en⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨n', rfl⟩ := of_el (T := Bits) en
  have rhs := h_bitsTel (ℓ := ℓ) (ρ := ρ) (l := l) (e := (L (k iBits) (v 1 ⬝ v 0 ⬝ (.const iBitsRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0))))
    (F := fun _ z f g => fn fun b : Bits => M.app (M.app g (c b)) (bitsR z f g b)) (B := fun m _ _ _ => fam fun b : Bits => at' m (Bits.b1 b))
    fun m z f g hm hz hf hg => h_fn (h_ty ty_bits) fun b : Bits => by
      have h1 := h_ap (T := Bits) (B := fun b => M.pi (at' m b) fun _ => at' m (Bits.b1 b)) (h_var (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ) (i := 1)
        (σ := [(c b, D Bits), (g, bitMinor .b1 m), (f, bitMinor .b0 m), (z, at' m Bits.nil), (m, Mot M Bits (l.eval ℓ))]) rfl hg) (v_var (i := 0) (t := b) rfl)
      have h2 := h_red (h_red (h_red (h_red (h_const (c := iBitsRec) (us := [.param 1]) (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ)
        (σ := [(c b, D Bits), (g, bitMinor .b1 m), (f, bitMinor .b0 m), (z, at' m Bits.nil), (m, Mot M Bits (l.eval ℓ))]) rfl (el_bitsRec (l.eval ℓ)))
        (h_var (i := 4) rfl hm)) (h_var (i := 3) rfl hz)) (h_var (i := 2) rfl hf)) (h_var (i := 1) rfl hg)
      have h3 := h_fap (T := Bits) (B := fun b => at' m b) h2 (v_var (i := 0) (t := b) rfl)
      exact h_app h1 h3
  have k := h_red (h_red (h_red (h_red rhs ⟨dm, em⟩) ⟨dz, ez⟩) ⟨df, ef⟩) ⟨dg, eg⟩
  have k := h_fap (T := Bits) (B := fun b => at' mv (Bits.b1 b)) (t := n') k ⟨dn, en⟩
  dsimp only [bitsRec]
  rw [app_c, M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ ef, M.beta _ _ _ eg, app_fn, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_bitsRec {X : Type} [Rep M X] {R z f g : Expr} {a : X} {F G : Bits → X → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X)
    (hz : V (val M) ℓ ρ z σ a) (hf : V (val M) ℓ ρ f σ F) (hg : V (val M) ℓ ρ g σ G) :
    V (val M) ℓ ρ (.const iBitsRec [.succ .zero] ⬝ (L (k iBits) R) ⬝ z ⬝ f ⬝ g) σ fun b : Bits => (Bits.rec a F G b : X) := by
  have e : ∀ mk : Bits → Bits, D (M := M) (Bits → X → X) = bitMinor mk (fn fun _ : Bits => D X) := fun mk => by
    show fam (fun _ : Bits => M.pi (D X) fun _ => D X) = fam fun b : Bits => M.pi (M.app (fn fun _ : Bits => D X) (c b)) fun _ =>
      M.app (fn fun _ : Bits => D X) (c (mk b))
    simp only [app_fn]
  have h1 := h_red (h_const (c := iBitsRec) (us := [.succ .zero]) (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := σ) rfl (el_bitsRec 1)) (h_mot (T := Bits) (X := X) ty_bits hR)
  have h2 := h_red h1 (h_eq hz rfl (app_fn (fun _ : Bits => D X) .nil).symm)
  have h3 := h_red (h_red h2 (h_eq hf rfl (e .b0))) (h_eq hg rfl (e .b1))
  refine h_eq h3 ?_ ?_
  · show fn (bitsR (c a) (c F) (c G)) = fn fun b : Bits => c (Bits.rec a F G b : X)
    refine congrArg _ (funext fun b => ?_)
    induction b with
    | nil => rfl
    | b0 b ih => show M.app (M.app (c F) (c b)) (bitsR (c a) (c F) (c G) b) = _; rw [ih, app_c, app_c]
    | b1 b ih => show M.app (M.app (c G) (c b)) (bitsR (c a) (c F) (c G) b) = _; rw [ih, app_c, app_c]
  · show (fam fun b : Bits => M.app (fn fun _ : Bits => D X) (c b)) = fam fun _ : Bits => D X
    simp only [app_fn]

/-! ## Gates -/

theorem v_nil {us : List Level} : V (val M) ℓ ρ (.const iGatesNil us) σ Gates.nil := v_const rfl
theorem v_cons {us : List Level} : V (val M) ℓ ρ (.const iGatesCons us) σ Gates.cons := v_const rfl

theorem el_gatesR {m z s : M.V} (hz : M.El z (at' m Gates.nil)) (hs : M.El s (consMinor m)) : ∀ gs, M.El (gatesR z s gs) (at' m gs)
  | .nil => hz
  | .cons g gs => M.app_mem _ _ _ _ (el_app (el_app hs g) gs) (el_gatesR hz hs gs)

theorem el_gatesRec (u : Nat) : M.El (gatesRec (M := M) u).1 (gatesRec (M := M) u).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hz => M.lam_mem _ _ _ fun _ hs => el_fn fun n => el_gatesR hz hs n

abbrev consE : Expr := Pi (k iGate) (Pi (k iGates) (Pi (v 3 ⬝ v 0) (v 4 ⬝ (k iGatesCons ⬝ v 2 ⬝ v 1))))

theorem t_consMinor {m z Z : M.V} {u : Nat} (hm : M.El m (Mot M Gates u)) :
    Ty M (val M) ℓ ρ consE ((z, Z) :: (m, Mot M Gates u) :: σ) (consMinor m) :=
  t_fam (h_ty ty_gate) fun _ => t_fam (h_ty ty_gates) fun _ => ty_pi (t_at rfl hm (v_var rfl)) fun _ _ =>
    t_at rfl hm (v_app (v_app v_cons (v_var rfl)) (v_var rfl))

theorem ty_gatesRec : Ty M (val M) ℓ ρ (Pi (Pi (k iGates) (.sort (.param 1))) (Pi (v 0 ⬝ k iGatesNil) (Pi consE (Pi (k iGates) (v 3 ⬝ v 0))))) σ
    (gatesRec (M := M) (ℓ 1)).2 :=
  ty_pi (t_mot _ rfl fun _ => ty_gates) fun _ hm => ty_pi (t_at rfl hm v_nil) fun _ _ => ty_pi (t_consMinor hm) fun _ _ =>
    t_fam (h_ty ty_gates) fun _ => t_at rfl hm (v_var rfl)

theorem rd_gatesRec (l : Level) : Reads (val M) ℓ ρ [] (.const iGatesRec [l]) (fun _ : PUnit => True) (fun _ => (gatesRec (M := M) (l.eval ℓ)).1)
    (fun _ => M.pi (Mot M Gates (l.eval ℓ)) fun m => M.pi (at' m Gates.nil) fun _ => M.pi (consMinor m) fun _ => M.pi (D Gates) fun t => at' m (r t : Gates)) :=
  Reads.const rfl

theorem gatesNil_rule {l : Level} {cus : List Level} {m z s : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iGatesRec [l] ⬝ m ⬝ z ⬝ s ⬝ .const iGatesNil cus) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iGates) (.sort (.param 1))) (L (v 0 ⬝ k iGatesNil) (L consE (v 1)))).instLevels [1] [l] ⬝ m ⬝ z ⬝ s) [] y S := by
  rcases ((((rd_gatesRec l).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dt v_nil.1
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iGates) (.sort (.param 1))) (L (v 0 ⬝ k iGatesNil) (L consE (v 1)))) [] _ _ :=
    h_lam (t_mot (T := Gates) _ rfl fun _ => ty_gates) fun m hm => h_lam (t_at (t := Gates.nil) rfl hm v_nil) fun z hz => h_lam (t_consMinor hm) fun _ _ => h_var rfl hz
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨dz, ez⟩) ⟨ds, es⟩
  dsimp only [gatesRec]
  rw [M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, app_fn, rc]
  exact k.1

theorem gatesCons_rule {l : Level} {cus : List Level} {m z s g gs : Expr} {y S : M.V}
    (d : Den M (val M) ℓ ρ (.const iGatesRec [l] ⬝ m ⬝ z ⬝ s ⬝ (.const iGatesCons cus ⬝ g ⬝ gs)) [] y S) :
    Den M (val M) ℓ ρ ((L (Pi (k iGates) (.sort (.param 1))) (L (v 0 ⬝ k iGatesNil) (L consE (L (k iGate) (L (k iGates)
      (v 2 ⬝ v 1 ⬝ v 0 ⬝ (.const iGatesRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 0))))))).instLevels [1] [l] ⬝ m ⬝ z ⬝ s ⬝ g ⬝ gs) [] y S := by
  rcases ((((rd_gatesRec l).app).app).app).app _ _ d with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, tv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dt, et⟩, rfl, rfl⟩
  · rw [den_pt d e, e]; exact den_esc _ _
  dsimp only at *
  have rd : Reads (val M) ℓ ρ [] (.const iGatesCons cus) (fun _ : PUnit => True) (fun _ => c Gates.cons)
    (fun _ => M.pi (D Gate) fun _ => M.pi (D Gates) fun _ => D Gates) := Reads.const rfl
  rcases (rd.app).app _ _ dt with e | ⟨⟨⟨_, gv⟩, hv⟩, ⟨⟨_, dg, eg⟩, dh, eh⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  obtain ⟨g', rfl⟩ := of_el (T := Gate) eg
  obtain ⟨h', rfl⟩ := of_el (T := Gates) eh
  have rhs : H (val M) (ext [1] [l.eval ℓ] ℓ) ρ (L (Pi (k iGates) (.sort (.param 1))) (L (v 0 ⬝ k iGatesNil) (L consE (L (k iGate) (L (k iGates)
      (v 2 ⬝ v 1 ⬝ v 0 ⬝ (.const iGatesRec [.param 1] ⬝ v 4 ⬝ v 3 ⬝ v 2 ⬝ v 0))))))) [] _ _ :=
    h_lam (t_mot (T := Gates) _ rfl fun _ => ty_gates) fun m hm => h_lam (t_at (t := Gates.nil) rfl hm v_nil) fun z hz => h_lam (t_consMinor hm) fun s hs =>
      h_fn (h_ty ty_gate) fun g : Gate => h_fn (h_ty ty_gates) fun gs : Gates => by
        have h1 := h_ap (T := Gate) (B := fun g => fam fun gs : Gates => M.pi (at' m gs) fun _ => at' m (Gates.cons g gs))
          (h_var (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ) (i := 2)
          (σ := [(c gs, D Gates), (c g, D Gate), (s, consMinor m), (z, at' m Gates.nil), (m, Mot M Gates (l.eval ℓ))]) rfl hs) (v_var (i := 1) (t := g) rfl)
        have h1 := h_ap (T := Gates) (B := fun gs => M.pi (at' m gs) fun _ => at' m (Gates.cons g gs)) h1 (v_var (i := 0) (t := gs) rfl)
        have h2 := h_red (h_red (h_red (h_const (c := iGatesRec) (us := [.param 1]) (C := val M) (ℓ := ext [1] [l.eval ℓ] ℓ) (ρ := ρ)
          (σ := [(c gs, D Gates), (c g, D Gate), (s, consMinor m), (z, at' m Gates.nil), (m, Mot M Gates (l.eval ℓ))]) rfl (el_gatesRec (l.eval ℓ)))
          (h_var (i := 4) rfl hm)) (h_var (i := 3) rfl hz)) (h_var (i := 2) rfl hs)
        have h3 := h_fap (T := Gates) (B := fun gs => at' m gs) h2 (v_var (i := 0) (t := gs) rfl)
        exact h_app h1 h3
  have k := h_red (h_red (h_red (h_inst [1] [l] rhs) ⟨dm, em⟩) ⟨dz, ez⟩) ⟨ds, es⟩
  have k := h_fap (T := Gate) (t := g') k ⟨dg, eg⟩
  have k := h_fap (T := Gates) (t := h') k ⟨dh, eh⟩
  dsimp only [gatesRec]
  rw [app_c, app_c, M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, app_fn, rc]
  exact k.1

/-- With a motive that is one type. -/
theorem v_gatesRec {X : Type} [Rep M X] {R z s : Expr} {a : X} {f : Gate → Gates → X → X} (hR : ∀ p, IsT (val M) ℓ ρ R (p :: σ) X)
    (hz : V (val M) ℓ ρ z σ a) (hs : V (val M) ℓ ρ s σ f) :
    V (val M) ℓ ρ (.const iGatesRec [.succ .zero] ⬝ (L (k iGates) R) ⬝ z ⬝ s) σ fun gs : Gates => (Gates.rec a f gs : X) := by
  have h1 := h_red (h_const (c := iGatesRec) (us := [.succ .zero]) (C := val M) (ℓ := ℓ) (ρ := ρ) (σ := σ) rfl (el_gatesRec 1)) (h_mot (T := Gates) (X := X) ty_gates hR)
  have h2 := h_red h1 (h_eq hz rfl (app_fn (fun _ : Gates => D X) .nil).symm)
  have h3 := h_red h2 (h_eq hs rfl (S' := consMinor (fn fun _ : Gates => D X)) (by
    show fam (fun _ : Gate => fam fun _ : Gates => M.pi (D X) fun _ => D X) = fam fun g : Gate => fam fun gs : Gates =>
      M.pi (M.app (fn fun _ : Gates => D X) (c gs)) fun _ => M.app (fn fun _ : Gates => D X) (c (Gates.cons g gs))
    simp only [app_fn]))
  refine h_eq h3 ?_ ?_
  · show fn (gatesR (c a) (c f)) = fn fun gs : Gates => c (Gates.rec a f gs : X)
    refine congrArg _ (funext fun gs => ?_)
    induction gs with
    | nil => rfl
    | cons g gs ih => show M.app (M.app (M.app (c f) (c g)) (c gs)) (gatesR (c a) (c f) gs) = _; rw [ih, app_c, app_c, app_c]
  · show (fam fun gs : Gates => M.app (fn fun _ : Gates => D X) (c gs)) = fam fun _ : Gates => D X
    simp only [app_fn]

end PanZk.ZkLean.VaultFloorModel
