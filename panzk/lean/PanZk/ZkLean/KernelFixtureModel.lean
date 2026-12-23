-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelFixture

/-!
# PanZk.ZkLean.KernelFixtureModel — the constants of `Teeth.E` are what their declarations say

`fixtureModel M : EnvModel M E`, for any set model `M`. See `PanZk.ZkLean.KernelFixture` for the values.
-/

namespace PanZk.ZkLean.KernelModel

open PanZk.ZkLean PanZk.ZkLean.Teeth

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

local infixl:90 " ⬝ " => Expr.app

/-! ## The constants -/

section Values

theorem el_num (n : Nat) : M.El (M.num n) M.nat := (M.el_nat _).2 ⟨n, rfl⟩

theorem succ_raw (n : Nat) : (open Classical in if h : ∃ k, M.num n = M.num k then M.num (choose h + 1) else M.pt) =
    M.num (n + 1) := by
  have h : ∃ k, M.num n = M.num k := ⟨n, rfl⟩
  simp only [h, dite_true]
  rw [← M.num_inj _ _ (Classical.choose_spec h)]

theorem app_succ (n : Nat) : M.app (succv M) (M.num n) = M.num (n + 1) := by
  rw [succv, M.beta _ _ _ (el_num n)]; exact succ_raw n

theorem el_succ : M.El (succv M) (M.pi M.nat fun _ => M.nat) := by
  refine M.lam_mem _ _ _ fun x hx => ?_
  obtain ⟨n, rfl⟩ := (M.el_nat x).1 hx
  rw [succ_raw]; exact el_num _

theorem recv_num (z s : M.V) (n : Nat) :
    recv M z s (M.num n) = Nat.rec z (fun k ih => M.app (M.app s (M.num k)) ih) n := by
  have h : ∃ k, M.num n = M.num k := ⟨n, rfl⟩
  rw [recv]
  simp only [h, dite_true]
  rw [← M.num_inj _ _ (Classical.choose_spec h)]

theorem el_rec {m z s : M.V} (hz : M.El z (M.app m (M.num 0))) (hs : M.El s (stepT M m)) (n : M.V) (hn : M.El n M.nat) :
    M.El (recv M z s n) (M.app m n) := by
  obtain ⟨n, rfl⟩ := (M.el_nat n).1 hn
  rw [recv_num]
  induction n with
  | zero => exact hz
  | succ n ih =>
    have h := M.app_mem _ _ _ _ (M.app_mem _ _ _ _ hs (el_num n)) (ih (el_num n))
    rwa [app_succ] at h

theorem el_recursor (ns : List Nat) : M.El (val M 4 ns).1 (val M 4 ns).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ hz => M.lam_mem _ _ _ fun _ hs => M.lam_mem _ _ _ fun n hn =>
    el_rec hz hs n hn

theorem eqv_self (a : M.V) : eqv M a a = M.tr := by simp [eqv]

/-- An inhabited equation is the true proposition, and its sides are equal. -/
theorem of_eqv {a b e : M.V} (h : M.El e (eqv M a b)) : a = b ∧ eqv M a b = M.tr ∧ e = M.pt := by
  unfold eqv at h ⊢
  split at h
  · rename_i hab; exact ⟨hab, by simp [hab], (M.el_tr _).1 h⟩
  · exact absurd h (M.el_fa _)

theorem el_eq (ns : List Nat) : M.El (val M 10 ns).1 (val M 10 ns).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ _ => eqv_U _ _

theorem el_eqRec (ns : List Nat) : M.El (val M 12 ns).1 (val M 12 ns).2 := by
  refine M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun a _ => M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun h hh =>
    M.lam_mem _ _ _ fun b _ => M.lam_mem _ _ _ fun e he => ?_
  obtain ⟨rfl, _, rfl⟩ := of_eqv he
  exact hh

theorem exv_U (α p : M.V) : M.El (exv M α p) (M.U 0) := by
  unfold exv; split
  · exact M.tr_U
  · exact M.fa_U

theorem exv_tr {α p x : M.V} (hx : M.El x α) (h : M.app p x = M.tr) : exv M α p = M.tr := by
  unfold exv; rw [ite_eq_left ⟨x, hx, h⟩]

theorem of_exv {α p e : M.V} (h : M.El e (exv M α p)) :
    (∃ x, M.El x α ∧ M.app p x = M.tr) ∧ exv M α p = M.tr ∧ e = M.pt := by
  unfold exv at h ⊢
  split at h
  · rename_i k; exact ⟨k, by simp [k], (M.el_tr _).1 h⟩
  · exact absurd h (M.el_fa _)

theorem el_ex (ns : List Nat) : M.El (val M 30 ns).1 (val M 30 ns).2 :=
  M.lam_mem _ _ _ fun _ _ => M.lam_mem _ _ _ fun _ _ => exv_U _ _

theorem el_hide (ns : List Nat) : M.El (val M 50 ns).1 (val M 50 ns).2 :=
  M.lam_mem _ _ _ fun _ hX => M.pi_U _ _ 1 0 hX fun _ _ => M.fa_U

theorem el_pt : M.El M.pt M.tr := (M.el_tr _).2 rfl

end Values

/-! ## What the pieces of the declarations denote -/

section Pieces
variable {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem ty_sort (u : Level) : Ty M (val M) ℓ ρ (.sort u) σ (M.U (u.eval ℓ)) := den_ty (den_sort u)

theorem d_nat {us : List Level} : Den M (val M) ℓ ρ (.const 1 us) σ M.nat (M.U 1) := den_const rfl M.nat_U
theorem d_zero {us : List Level} : Den M (val M) ℓ ρ (.const 2 us) σ (M.num 0) M.nat := den_const rfl (el_num 0)
theorem d_succ {us : List Level} : Den M (val M) ℓ ρ (.const 3 us) σ (succv M) (M.pi M.nat fun _ => M.nat) :=
  den_const rfl el_succ
theorem d_false {us : List Level} : Den M (val M) ℓ ρ (.const 20 us) σ M.fa (M.U 0) := den_const rfl M.fa_U
theorem d_two {us : List Level} : Den M (val M) ℓ ρ (.const 40 us) σ M.tr (M.U 0) := den_const rfl M.tr_U

theorem d_eq {eα ea eb : Expr} {α a b : M.V} (hα : Den M (val M) ℓ ρ eα σ α (M.U (ℓ 0))) (kα : M.El α (M.U (ℓ 0)))
    (ha : Den M (val M) ℓ ρ ea σ a α) (ka : M.El a α) (hb : Den M (val M) ℓ ρ eb σ b α) (kb : M.El b α) :
    Den M (val M) ℓ ρ (eq3 eα ea eb) σ (eqv M a b) (M.U 0) :=
  (den_redex (den_redex (den_redex ⟨den_const rfl (el_eq _), el_eq [ℓ 0]⟩ hα kα) ha ka) hb kb).1

theorem d_ex {eα ep : Expr} {α p : M.V} (hα : Den M (val M) ℓ ρ eα σ α (M.U (ℓ 0))) (kα : M.El α (M.U (ℓ 0)))
    (hp : Den M (val M) ℓ ρ ep σ p (M.pi α fun _ => M.U 0)) (kp : M.El p (M.pi α fun _ => M.U 0)) :
    Den M (val M) ℓ ρ (.const 30 [.param 0] ⬝ eα ⬝ ep) σ (exv M α p) (M.U 0) :=
  (den_redex (den_redex ⟨den_const rfl (el_ex _), el_ex [ℓ 0]⟩ hα kα) hp kp).1

theorem ty_natMot : Ty M (val M) ℓ ρ natMot σ (motT M (ℓ 1)) := ty_pi (den_ty d_nat) fun _ _ => ty_sort _

theorem ty_natStep {z Z m : M.V} (hm : M.El m (motT M (ℓ 1))) :
    Ty M (val M) ℓ ρ natStep ((z, Z) :: (m, motT M (ℓ 1)) :: σ) (stepT M m) :=
  ty_pi (den_ty d_nat) fun _ hn => ty_pi (den_ty (den_app (fun _ => M.U (ℓ 1)) (den_var rfl hm) hm (den_var rfl hn) hn))
    fun _ _ => den_ty (den_app (fun _ => M.U (ℓ 1)) (den_var rfl hm) hm (den_app (fun _ => M.nat) d_succ el_succ
      (den_var rfl hn) hn) (M.app_mem _ _ _ _ el_succ hn))

theorem ty_natBase {m : M.V} (hm : M.El m (motT M (ℓ 1))) :
    Ty M (val M) ℓ ρ (.bvar 0 ⬝ .const 2 []) ((m, motT M (ℓ 1)) :: σ) (M.app m (M.num 0)) :=
  den_ty (den_app (fun _ => M.U (ℓ 1)) (den_var rfl hm) hm d_zero (el_num 0))

theorem ty_eqMot {a α : M.V} (hα : M.El α (M.U (ℓ 0))) (ha : M.El a α) :
    Ty M (val M) ℓ ρ eqMot ((a, α) :: (α, M.U (ℓ 0)) :: σ) (eqMotT M (M.U (ℓ 1)) α a) :=
  ty_pi (den_ty (den_var rfl hα)) fun _ hb => ty_pi (den_ty (d_eq (den_var rfl hα) hα (den_var rfl ha) ha
    (den_var rfl hb) hb)) fun _ _ => ty_sort _

theorem ty_eqMin {m a α : M.V} (ha : M.El a α) (hm : M.El m (eqMotT M (M.U (ℓ 1)) α a)) :
    Ty M (val M) ℓ ρ eqMin ((m, eqMotT M (M.U (ℓ 1)) α a) :: (a, α) :: (α, M.U (ℓ 0)) :: σ) (M.app (M.app m a) M.pt) := by
  have h1 := den_app (ℓ := ℓ) (ρ := ρ) (σ := (m, eqMotT M (M.U (ℓ 1)) α a) :: (a, α) :: (α, M.U (ℓ 0)) :: σ)
    (C := val M) _ (den_var (i := 0) rfl hm) hm (den_var (i := 1) rfl ha) ha
  have e1 := M.app_mem _ _ _ _ hm ha
  simp only [eqv_self] at h1 e1
  exact den_ty (den_app (fun _ => M.U (ℓ 1)) h1 e1 (den_esc _ _) el_pt)

theorem ty_exMot {p α : M.V} (hα : M.El α (M.U (ℓ 0))) (hp : M.El p (M.pi α fun _ => M.U 0)) :
    Ty M (val M) ℓ ρ exMot ((p, M.pi α fun _ => M.U 0) :: (α, M.U (ℓ 0)) :: σ) (M.pi (exv M α p) fun _ => M.U 0) :=
  ty_pi (den_ty (d_ex (den_var rfl hα) hα (den_var rfl hp) hp)) fun _ _ => ty_sort _

theorem prop_of {A x : M.V} (h : M.El A (M.U 0)) (hx : M.El x A) : A = M.tr ∧ x = M.pt := by
  have := M.prop_tr _ _ h hx
  exact ⟨this, (M.el_tr _).1 (this ▸ hx)⟩

theorem ty_exMin {m p α : M.V} (hα : M.El α (M.U (ℓ 0))) (hp : M.El p (M.pi α fun _ => M.U 0))
    (hm : M.El m (M.pi (exv M α p) fun _ => M.U 0)) :
    Ty M (val M) ℓ ρ exMin ((m, M.pi (exv M α p) fun _ => M.U 0) :: (p, M.pi α fun _ => M.U 0) :: (α, M.U (ℓ 0)) :: σ)
      (M.pi α fun x => M.pi (M.app p x) fun _ => M.app m M.pt) := by
  refine ty_pi (den_ty (den_var rfl hα)) fun x hx => ty_pi (den_ty (den_app (fun _ => M.U 0) (den_var rfl hp) hp
    (den_var rfl hx) hx)) fun h hh => ?_
  have e := exv_tr hx (prop_of (M.app_mem _ _ _ _ hp hx) hh).1
  refine den_ty (n := 0) (den_app (A := exv M α p) (fun _ => M.U 0) (den_var rfl hm) hm ?_ ?_)
  · rw [e]; exact den_esc _ _
  · rw [e]; exact el_pt

end Pieces

/-! ## Rules -/

section Rules
variable {ℓ : Nat → Nat} {ρ : Nat → Pt M}

/-- A closed term with its value, an element of its type. -/
abbrev Has (ℓ : Nat → Nat) (ρ : Nat → Pt M) (e : Expr) (y S : M.V) : Prop := Den M (val M) ℓ ρ e [] y S ∧ M.El y S

theorem d_natZeroRhs : Has ℓ ρ natZeroRhs
      (M.lam (motT M (ℓ 1)) fun m => M.lam (M.app m (M.num 0)) fun z => M.lam (stepT M m) fun _ => z)
      (M.pi (motT M (ℓ 1)) fun m => M.pi (M.app m (M.num 0)) fun _ => M.pi (stepT M m) fun _ => M.app m (M.num 0)) :=
  den_lam ty_natMot fun _ hm => den_lam (ty_natBase hm) fun _ hz => den_lam (ty_natStep hm) fun _ _ => ⟨den_var rfl hz, hz⟩

theorem d_natSuccRhs : Has ℓ ρ natSuccRhs
      (M.lam (motT M (ℓ 1)) fun m => M.lam (M.app m (M.num 0)) fun z => M.lam (stepT M m) fun s =>
        M.lam M.nat fun n => M.app (M.app s n) (recv M z s n))
      (M.pi (motT M (ℓ 1)) fun m => M.pi (M.app m (M.num 0)) fun _ => M.pi (stepT M m) fun _ =>
        M.pi M.nat fun n => M.app m (M.app (succv M) n)) := by
  refine den_lam ty_natMot fun m hm => den_lam (ty_natBase hm) fun z hz => den_lam (ty_natStep hm) fun s hs =>
    den_lam (den_ty d_nat) fun n hn => ?_
  have sn := M.app_mem _ _ _ _ hs hn
  have rn := el_rec hz hs n hn
  refine ⟨den_app (fun _ => M.app m (M.app (succv M) n)) (den_app _ (den_var rfl hs) hs (den_var rfl hn) hn) sn ?_ rn,
    M.app_mem _ _ _ _ sn rn⟩
  exact (den_redex (den_redex (den_redex (den_redex ⟨den_const rfl (el_recursor _), el_recursor [ℓ 1]⟩
    (den_var rfl hm) hm) (den_var rfl hz) hz) (den_var rfl hs) hs) (den_var rfl hn) hn).1

theorem d_eqRhs : Has ℓ ρ eqRhs
      (M.lam (M.U (ℓ 0)) fun α => M.lam α fun a => M.lam (eqMotT M (M.U (ℓ 1)) α a) fun m =>
        M.lam (M.app (M.app m a) M.pt) fun h => h)
      (M.pi (M.U (ℓ 0)) fun α => M.pi α fun a => M.pi (eqMotT M (M.U (ℓ 1)) α a) fun m =>
        M.pi (M.app (M.app m a) M.pt) fun _ => M.app (M.app m a) M.pt) :=
  den_lam (ty_sort _) fun _ hα => den_lam (den_ty (den_var rfl hα)) fun _ ha => den_lam (ty_eqMot hα ha) fun _ hm =>
    den_lam (ty_eqMin ha hm) fun _ hh => ⟨den_var rfl hh, hh⟩

theorem has_inst {e : Expr} (ps : List Nat) (us : List Level) {y S : M.V}
    (h : Has (ext ps (us.map (Level.eval ℓ)) ℓ) ρ e y S) : Has ℓ ρ (e.instLevels ps us) y S := by
  refine ⟨?_, h.2⟩
  show (sem M (val M) ℓ ρ _).1 _ _ _
  rw [sem_instLevels]; exact h.1

theorem natZero_rule (l : Level) (cus : List Level) (m z s : Expr) (y S : M.V)
    (h : Den M (val M) ℓ ρ (.const 4 [l] ⬝ m ⬝ z ⬝ s ⬝ .const 2 cus) [] y S) :
    Den M (val M) ℓ ρ (natZeroRhs.instLevels [1] [l] ⬝ m ⬝ z ⬝ s) [] y S := by
  rcases ((((Reads.const (C := val M) (c := 4) (us := [l]) rfl).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, nv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dn, en⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  obtain rfl := den_unique dn d_zero
  have k := (den_redex (den_redex (den_redex (has_inst [1] [l] d_natZeroRhs) dm em) dz ez) ds es).1
  rw [M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, M.beta _ _ _ en, recv_num]
  exact k

theorem natSucc_rule (l : Level) (cus : List Level) (m z s n : Expr) (y S : M.V)
    (h : Den M (val M) ℓ ρ (.const 4 [l] ⬝ m ⬝ z ⬝ s ⬝ (.const 3 cus ⬝ n)) [] y S) :
    Den M (val M) ℓ ρ (natSuccRhs.instLevels [1] [l] ⬝ m ⬝ z ⬝ s ⬝ n) [] y S := by
  rcases ((((Reads.const (C := val M) (c := 4) (us := [l]) rfl).app).app).app).app _ _ h with e | ⟨⟨⟨⟨⟨_, mv⟩, zv⟩, sv⟩, nv⟩, ⟨⟨⟨⟨_, dm, em⟩, dz, ez⟩, ds, es⟩, dn, en⟩, rfl, rfl⟩
  · rw [den_pt h e, e]; exact den_esc _ _
  dsimp only at *
  rcases (Reads.const (C := val M) (c := 3) rfl).app _ _ dn with e | ⟨⟨_, kv⟩, ⟨_, dk, ek⟩, rfl, _⟩
  · exact absurd e M.nat_ne_tr
  dsimp only at *
  have k := (den_redex (den_redex (den_redex (den_redex (has_inst [1] [l] d_natSuccRhs) dm em) dz ez) ds es) dk ek).1
  obtain ⟨j, rfl⟩ := (M.el_nat kv).1 ek
  rw [M.beta _ _ _ em, M.beta _ _ _ ez, M.beta _ _ _ es, M.beta _ _ _ en]
  rw [app_succ, recv_num]
  rw [app_succ, recv_num] at k
  exact k

theorem eq_rule (l1 l0 : Level) (α a m h b e : Expr) (y S : M.V)
    (d : Den M (val M) ℓ ρ (.const 12 [l1, l0] ⬝ α ⬝ a ⬝ m ⬝ h ⬝ b ⬝ e) [] y S) :
    Den M (val M) ℓ ρ (eqRhs.instLevels [1, 0] [l1, l0] ⬝ α ⬝ a ⬝ m ⬝ h) [] y S := by
  rcases ((((((Reads.const (C := val M) (c := 12) (us := [l1, l0]) rfl).app).app).app).app).app).app _ _ d with k |
    ⟨⟨⟨⟨⟨⟨⟨_, αv⟩, av⟩, mv⟩, hv⟩, bv⟩, ev⟩, ⟨⟨⟨⟨⟨⟨_, dα, eα⟩, da, ea⟩, dm, em⟩, dh, eh⟩, db, eb⟩, de, ee⟩, rfl, rfl⟩
  · rw [den_pt d k, k]; exact den_esc _ _
  dsimp only at *
  obtain ⟨rfl, _, rfl⟩ := of_eqv ee
  have k := (den_redex (den_redex (den_redex (den_redex (has_inst [1, 0] [l1, l0] d_eqRhs) dα eα) da ea) dm em) dh eh).1
  rw [M.beta _ _ _ eα, M.beta _ _ _ ea, M.beta _ _ _ em, M.beta _ _ _ eh, M.beta _ _ _ eb, M.beta _ _ _ ee]
  exact k

end Rules

/-! ## The environment -/

theorem rec_entries {r : Nat} {lps : List Nat} {ri : RecInfo} (h : E.recInfo? r = some (lps, ri)) :
    (r = 43 ∧ lps = [] ∧ ri = twoRecInfo) ∨ (r = 32 ∧ lps = [0] ∧ ri = exRecInfo) ∨ (r = 4 ∧ lps = [1] ∧ ri = natRecInfo) ∨
      (r = 12 ∧ lps = [1, 0] ∧ ri = eqRecInfo) ∨ (r = 21 ∧ lps = [1] ∧ ri = falseRecInfo) := by
  unfold Env.recInfo? at h
  split at h
  · rename_i n lps' ty r' hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_entries hf
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false, false_or,
      ConstKind.recursor.injEq] at hm
    rcases hm with ⟨h1, h2, _, h3⟩ | ⟨h1, h2, _, h3⟩ | ⟨h1, h2, _, h3⟩ | ⟨h1, h2, _, h3⟩ | ⟨h1, h2, _, h3⟩ <;> simp [h1, h2, h3]
  · contradiction

theorem defn_entries {c : Nat} {lps : List Nat} {b : Expr} (h : E.defnVal? c = some (lps, b)) :
    c = 50 ∧ lps = [] ∧ b = hideVal := by
  unfold Env.defnVal? at h
  split at h
  · rename_i n lps' ty b' hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_entries hf
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false,
      ConstKind.defn.injEq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
  · contradiction

theorem no_projections (s : Nat) (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) : projType E s us ps e i = none := by
  by_cases h30 : s = 30
  · subst h30; exact exists_projType_none us ps e i
  · have : E.structInfo? s = none := by
      cases h : E.structInfo? s with
      | none => rfl
      | some p =>
        exfalso
        unfold Env.structInfo? Env.indInfo? at h
        split at h
        · rename_i j hj
          split at hj
          · rename_i n lps ty k hf
            simp only [Option.some.injEq] at hj
            subst hj
            obtain ⟨hm, rfl⟩ := find_entries hf
            simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false, false_or,
              ConstKind.induct.injEq] at hm
            rcases hm with ⟨_, _, _, rfl⟩ | ⟨h1, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · simp at h
            · exact h30 h1
            · simp at h
            · simp at h
            · simp at h
          · contradiction
        · contradiction
    simp [projType, this]

theorem two_values {f h1 : M.V} (hm : M.El f (M.pi M.tr fun _ => M.U 0)) (hh : M.El h1 (M.app f M.pt)) :
    ∀ t, M.El t M.tr → M.app f t = M.tr := by
  intro t ht
  rw [(M.el_tr t).1 ht]
  exact (prop_of (M.app_mem _ _ _ _ hm el_pt) hh).1

section Typed
variable {ℓ : Nat → Nat} {ρ : Nat → Pt M}

/-- A product whose fibres are true is the true proposition. -/
theorem ty_true {C : Vals M} {A B : Expr} {σ : List (Pt M)} {Av : M.V} (hA : Ty M C ℓ ρ A σ Av)
    (hB : ∀ x, M.El x Av → Ty M C ℓ ρ B ((x, Av) :: σ) M.tr) : Ty M C ℓ ρ (.forallE A B) σ M.tr := by
  have := ty_pi hA hB
  rwa [(M.pi_tr _ _).2 fun _ _ => rfl] at this

theorem ty_eq {C : Vals M} {e : Expr} {σ : List (Pt M)} {P Q : M.V} (n : Nat) (h : P = Q) (d : Den M C ℓ ρ e σ P (M.U n)) :
    Ty M C ℓ ρ e σ Q := h ▸ den_ty d

theorem ty_exIntro : Ty M (val M) ℓ ρ (.forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) propS) (.forallE (.bvar 1)
    (.forallE (.bvar 1 ⬝ .bvar 0) (.const 30 [.param 0] ⬝ .bvar 3 ⬝ .bvar 2))))) [] M.tr := by
  refine ty_true (ty_sort _) fun α hα => ty_true (ty_pi (den_ty (den_var rfl hα)) fun _ _ => ty_sort _) fun p hp =>
    ty_true (den_ty (den_var rfl hα)) fun x hx => ty_true (den_ty (den_app (fun _ => M.U 0) (den_var rfl hp) hp
      (den_var rfl hx) hx)) fun h hh => ?_
  exact ty_eq 0 (exv_tr hx (prop_of (M.app_mem _ _ _ _ hp hx) hh).1) (d_ex (den_var rfl hα) hα (den_var rfl hp) hp)

theorem ty_exRec : Ty M (val M) ℓ ρ (.forallE (.sort (.param 0)) (.forallE (.forallE (.bvar 0) propS) (.forallE exMot
    (.forallE exMin (.forallE (.const 30 [.param 0] ⬝ .bvar 3 ⬝ .bvar 2) (.bvar 2 ⬝ .bvar 0)))))) [] M.tr := by
  refine ty_true (ty_sort _) fun α hα => ty_true (ty_pi (den_ty (den_var rfl hα)) fun _ _ => ty_sort _) fun p hp =>
    ty_true (ty_exMot hα hp) fun m hm => ty_true (ty_exMin hα hp hm) fun h hh =>
      ty_true (den_ty (d_ex (den_var rfl hα) hα (den_var rfl hp) hp)) fun t ht => ?_
  obtain ⟨⟨x, hx, e⟩, _, rfl⟩ := of_exv ht
  have k := M.app_mem _ _ _ _ (M.app_mem _ _ _ _ hh hx) (e ▸ el_pt)
  exact ty_eq 0 (prop_of (M.app_mem _ _ _ _ hm ht) k).1 (den_app (fun _ => M.U 0) (den_var rfl hm) hm (den_var rfl ht) ht)

theorem ty_twoRec : Ty M (val M) ℓ ρ (.forallE (.forallE twoT propS) (.forallE (.bvar 0 ⬝ .const 41 []) (.forallE
    (.bvar 1 ⬝ .const 42 []) (.forallE twoT (.bvar 3 ⬝ .bvar 0))))) [] M.tr := by
  refine ty_true (ty_pi (den_ty d_two) fun _ _ => ty_sort _) fun m hm => ty_true (den_ty (den_app (fun _ => M.U 0)
    (den_var rfl hm) hm (den_esc _ _) el_pt)) fun h hh => ty_true (den_ty (den_app (fun _ => M.U 0) (den_var rfl hm) hm
      (den_esc _ _) el_pt)) fun h' _ => ty_true (den_ty d_two) fun t ht => ?_
  exact ty_eq 0 (two_values hm hh t ht) (den_app (fun _ => M.U 0) (den_var rfl hm) hm (den_var rfl ht) ht)

theorem d_hide : Has ℓ ρ hideVal (M.lam (M.U 1) fun X => M.pi X fun _ => M.fa) (M.pi (M.U 1) fun _ => M.U 0) := by
  refine den_lam (ty_sort _) fun X hX => ⟨Esc.of ⟨X, fun _ => M.fa, 1, 0, den_var rfl hX, fun _ _ => d_false, rfl, rfl⟩,
    M.pi_U _ _ 1 0 hX fun _ _ => M.fa_U⟩

end Typed

/-- **The environment `Teeth.E` in a set model.** -/
noncomputable def fixtureModel (M : SetModel.{w} N) : EnvModel M E where
  C := val M
  closed := by
    intro c ci h
    obtain ⟨hm, _⟩ := find_entries h
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sc, hideTy, propS, typeS, twoT, natT, natMot, natStep, eqMot, eqMin, exMot, exMin]
  typed := by
    intro c ci ns ℓ ρ h hl
    obtain ⟨hm, rfl⟩ := find_entries h
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ty_pi (ty_sort _) fun _ _ => ty_sort _, el_hide ns⟩
    · exact ⟨ty_sort _, M.tr_U⟩
    · exact ⟨den_ty d_two, el_pt⟩
    · exact ⟨den_ty d_two, el_pt⟩
    · exact ⟨ty_twoRec, el_pt⟩
    · match ns, hl with
      | [_], _ => exact ⟨ty_pi (ty_sort _) fun _ hα => ty_pi (ty_pi (den_ty (den_var rfl hα)) fun _ _ => ty_sort _) fun _ _ =>
          ty_sort _, el_ex _⟩
    · exact ⟨ty_exIntro, el_pt⟩
    · exact ⟨ty_exRec, el_pt⟩
    · exact ⟨ty_sort _, M.nat_U⟩
    · exact ⟨den_ty d_nat, el_num 0⟩
    · exact ⟨ty_pi (den_ty d_nat) fun _ _ => den_ty d_nat, el_succ⟩
    · match ns, hl with
      | [n], _ =>
        refine ⟨ty_pi ty_natMot fun m hm => ty_pi (ty_natBase hm) fun _ _ => ty_pi (ty_natStep hm) fun _ _ =>
          ty_pi (den_ty d_nat) fun _ hn => den_ty (n := n) (den_app (fun _ => M.U n) (den_var rfl hm) hm (den_var rfl hn) hn),
          el_recursor _⟩
    · match ns, hl with
      | [_], _ => exact ⟨ty_pi (ty_sort _) fun _ hα => ty_pi (den_ty (den_var rfl hα)) fun _ _ =>
          ty_pi (den_ty (den_var rfl hα)) fun _ _ => ty_sort _, el_eq _⟩
    · refine ⟨ty_true (ty_sort _) fun α hα => ty_true (den_ty (den_var rfl hα)) fun a ha => ?_, el_pt⟩
      have := d_eq (M := M) (ρ := ρ) (σ := [(a, α), (α, _)]) (den_var (i := 1) rfl hα) hα (den_var (i := 0) rfl ha) ha
        (den_var (i := 0) rfl ha) ha
      rw [eqv_self] at this
      exact den_ty this
    · match ns, hl with
      | [n1, n0], _ =>
        refine ⟨ty_pi (ty_sort _) fun α hα => ty_pi (den_ty (den_var rfl hα)) fun a ha => ty_pi (ty_eqMot hα ha) fun m hm =>
          ty_pi (ty_eqMin ha hm) fun _ _ => ty_pi (den_ty (den_var rfl hα)) fun b hb => ty_pi (den_ty (d_eq (den_var rfl hα) hα
            (den_var rfl ha) ha (den_var rfl hb) hb)) fun e he => ?_, el_eqRec _⟩
        exact den_ty (n := n1) (den_app (fun _ => M.U n1) (den_app (fun b => M.pi (eqv M a b) fun _ => M.U n1)
          (den_var rfl hm) hm (den_var rfl hb) hb) (M.app_mem _ _ _ _ hm hb) (den_var rfl he) he)
    · exact ⟨ty_sort _, M.fa_U⟩
    · refine ⟨?_, el_pt⟩
      have := ty_pi (M := M) (C := val M) (ℓ := ext [1] ns ℓ) (ρ := ρ) (σ := []) (A := .forallE (.const 20 []) (.sort (.param 1)))
        (B := .forallE (.const 20 []) (.bvar 1 ⬝ .bvar 0)) (ty_pi (den_ty d_false) fun _ _ => ty_sort _) fun m _ =>
          ty_pi (Bv := fun _ => M.tr) (den_ty d_false) fun x hx => absurd hx (M.el_fa x)
      rwa [(M.pi_tr _ _).2 fun _ _ => (M.pi_tr _ _).2 fun _ _ => rfl] at this
  defn_closed := by
    intro c lps b h
    obtain ⟨_, _, rfl⟩ := defn_entries h
    simp [Sc, hideVal, typeS]
  defn := by
    intro c lps b ns ℓ ρ h hl
    obtain ⟨rfl, rfl, rfl⟩ := defn_entries h
    exact d_hide.1
  rule_closed := by
    intro r lps ri k rule h hk
    have hk := List.mem_of_find?_eq_some hk
    rcases rec_entries h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [twoRecInfo, exRecInfo, natRecInfo, eqRecInfo, falseRecInfo, List.mem_cons, List.not_mem_nil, or_false] at hk
    · rcases hk with rfl | rfl <;> simp [Sc, twoRhs, twoT, propS]
    · subst hk; simp [Sc, exRhs, exMot, exMin, propS]
    · rcases hk with rfl | rfl <;> simp [Sc, natZeroRhs, natSuccRhs, natMot, natStep, natT]
    · subst hk; simp [Sc, eqRhs, eqMot, eqMin]
  rule := by
    intro r us lps ri pre k cus cargs rule ℓ ρ y S h hk hl hp hc d
    have hk' := List.find?_some hk
    have hk := List.mem_of_find?_eq_some hk
    have small : (∀ y S, Den M (val M) ℓ ρ (.const r us) [] y S → S = M.tr) →
        Den M (val M) ℓ ρ (Expr.mkApps (rule.rhs.instLevels lps us)
          (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams)) [] y S := fun c => by
      have e := spine_tr c _ _ _ d
      rw [den_pt d e, e]; exact den_esc _ _
    have pf : ∀ {c : Nat}, (∀ ns, val M c ns = (M.pt, M.tr)) → ∀ y S, Den M (val M) ℓ ρ (.const c us) [] y S → S = M.tr := by
      rintro c hc y S (e | ⟨e, _⟩)
      · exact e
      · rw [hc] at e; exact (Prod.mk.inj e).2.symm
    rcases rec_entries h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact small (pf fun _ => rfl)
    · exact small (pf fun _ => rfl)
    · simp only [natRecInfo, List.mem_cons, List.not_mem_nil, or_false] at hk
      match us, hl with
      | [l], _ =>
      match pre, hp with
      | [m, z, s], _ =>
      rcases hk with rfl | rfl
      · match cargs, hc with
        | [], _ =>
          simp only [beq_iff_eq] at hk'; subst hk'
          exact natZero_rule l cus m z s y S d
      · match cargs, hc with
        | [n], _ =>
          simp only [beq_iff_eq] at hk'; subst hk'
          exact natSucc_rule l cus m z s n y S d
    · simp only [eqRecInfo, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      match us, hl with
      | [l1, l0], _ =>
      match pre, hp with
      | [α, a, m, h, b], _ =>
      match cargs, hc with
      | [_, _], _ => exact eq_rule l1 l0 α a m h b _ y S d
    · simp [falseRecInfo] at hk
  proj := fun s us ps e i F _ _ _ _ h => by rw [no_projections] at h; cases h
  projStruct := by
    rintro s info k i cus cargs f ℓ ρ v T _ _ (⟨rfl, rfl⟩ | ⟨x, _, hx, _⟩)
    · exact den_esc _ _
    · exact absurd hx (M.el_fa x)
  lits := by
    intro nat z sc h
    rw [E_entries.2] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, _, rfl, el_succ, app_succ⟩

end PanZk.ZkLean.KernelModel
