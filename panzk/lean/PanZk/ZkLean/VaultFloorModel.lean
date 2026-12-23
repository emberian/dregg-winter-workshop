-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorDefs

/-!
# PanZk.ZkLean.VaultFloorModel — the exported environment of `VaultAdmits` in a set model

`vaultModel M : EnvModel M env`, for any set model `M` with a universe above the propositions: every constant lies in what its declared type
denotes, a definition has the value of its body, the rules of the recursors hold, and a projection of a constructor is its argument.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.VaultFloorEnv
open PanZk.ZkLean.KernelModel hiding entries
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## Reading the environment -/

theorem find_env {c : Nat} {ci : ConstInfo} (h : env.find? c = some ci) : ci ∈ entries ∧ ci.name = c :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- No loose bound variable and no free one. -/
def shut (e : Expr) : Bool := e.bvarRange == 0 && !e.hasFVar

theorem sc_of : ∀ (e : Expr) (n : Nat), e.bvarRange ≤ n → e.hasFVar = false → Sc (fun _ => False) n e
  | .bvar i, n, h, _ => h
  | .fvar _, _, _, h => by simp [Expr.hasFVar] at h
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => trivial
  | .app f a, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of f n h.1 k.1, sc_of a n h.2 k.2⟩
  | .lam f a, n, h, k | .forallE f a, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of f n h.1 k.1, sc_of a (n + 1) (by omega) k.2⟩
  | .letE t a b, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of t n h.1.1 k.1.1, sc_of a n h.1.2 k.1.2, sc_of b (n + 1) (by omega) k.2⟩
  | .proj _ _ e, n, h, k => sc_of e n h k

theorem sc_shut {e : Expr} (h : shut e = true) : Sc (fun _ => False) 0 e := by
  simp only [shut, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact sc_of e 0 (by omega) h.2

/-- The expressions of a declaration beside its type. -/
def bodies : ConstKind → List Expr
  | .defn v | .thm v => [v]
  | .recursor r => r.rules.map RecRule.rhs
  | _ => []

theorem entries_shut : ∀ ci ∈ entries, shut ci.type = true ∧ ∀ e ∈ bodies ci.kind, shut e = true := by decide +kernel

theorem defn_env {c : Nat} {lps : List Nat} {b : Expr} (h : env.defnVal? c = some (lps, b)) : ∃ ty, (⟨c, lps, ty, .defn b⟩ : ConstInfo) ∈ entries := by
  unfold Env.defnVal? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_env hf
    exact ⟨_, hm⟩
  · contradiction

theorem rec_env {r : Nat} {lps : List Nat} {ri : RecInfo} (h : env.recInfo? r = some (lps, ri)) :
    ∃ ty, (⟨r, lps, ty, .recursor ri⟩ : ConstInfo) ∈ entries := by
  unfold Env.recInfo? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_env hf
    exact ⟨_, hm⟩
  · contradiction

/-- The structures of the environment, with their constructors. -/
theorem struct_env {s k : Nat} {info : IndInfo} (h : env.structInfo? s = some (info, k)) :
    ((s = iFloorSpec ∧ k = iFloorSpecMk ∨ s = iCircuitDesc ∧ k = iCircuitDescMk ∨ s = iClaim ∧ k = iClaimMk) ∧ info.nparams = 0) ∨
      s = iAnd ∨ s = iExists ∨ s = iTrue := by
  unfold Env.structInfo? Env.indInfo? at h
  split at h
  · rename_i j hj
    split at hj
    · rename_i hf
      simp only [Option.some.injEq] at hj
      subst hj
      obtain ⟨hm, rfl⟩ := find_env hf
      simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false, false_or,
        ConstKind.induct.injEq] at hm
      rcases hm with ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ |
        ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ | ⟨h1, _, _, rfl⟩ <;>
        simp at h <;> simp [h1, ← h.1, ← h.2]
    · contradiction
  · contradiction

/-! ## Rules -/

theorem rules_env {r : Nat} {us : List Level} {lps : List Nat} {ri : RecInfo} {pre : List Expr} {k' : Nat} {cus : List Level} {cargs : List Expr} {rule : RecRule}
    {y S : M.V} (h : env.recInfo? r = some (lps, ri)) (hk : List.find? (fun rr => rr.ctor == k') ri.rules = some rule) (hl : us.length = lps.length)
    (hp : pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices) (hc : cargs.length = ri.nparams + rule.nfields)
    (d : Den M (val M) ℓ ρ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k' cus) cargs])) [] y S) :
    Den M (val M) ℓ ρ (Expr.mkApps (rule.rhs.instLevels lps us) (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams)) [] y S := by
  have hk' := List.find?_some hk
  have hr := List.mem_of_find?_eq_some hk
  clear hk
  simp only [beq_iff_eq] at hk'
  subst hk'
  obtain ⟨ty, hm⟩ := rec_env h
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false, false_or, ConstKind.recursor.injEq] at hm
  rcases hm with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ |
    ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _], _, [_, _], _ => exact pair_rule isClaim d
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _], _, [_, _], _ => exact pair_rule isCircuit d
  · rcases hr with rfl | rfl
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [], _ => exact gatesNil_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [_, _], _ => exact gatesCons_rule d
  · rcases hr with rfl | rfl
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [_, _, _], _ => exact gateMul_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [_, _, _], _ => exact gateAdd_rule d
  · rcases hr with rfl | rfl | rfl | rfl
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _, _], _, [], _ => exact wireInp_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _, _], _, [], _ => exact wireOut_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _, _], _, [_], _ => exact wireWit_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _, _], _, [_], _ => exact wireLit_rule d
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _], _, [_, _], _ => exact pair_rule isFloor d
  · rcases hr with rfl | rfl | rfl
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _], _, [], _ => exact bitsNil_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _], _, [_], _ => exact bitsB0_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _, _], _, [_], _ => exact bitsB1_rule d
  · rcases hr with rfl | rfl
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [], _ => exact natZero_rule d
    · match us, hl, pre, hp, cargs, hc with
      | [_], _, [_, _, _], _, [_], _ => exact natSucc_rule d
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _], _, [], _ => exact true_rule d
  · -- `Exists.rec` is a proof, whatever it is applied to
    have e := spine_tr (fun y S d => by
      rcases d with e | ⟨e, _⟩
      · exact e
      · exact (Prod.mk.inj e).2.symm) _ _ _ d
    rw [den_pt d e, e]; exact den_esc _ _
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _, _, _], _, [_, _, _, _], _ => exact and_rule d
  · subst hr
    match us, hl, pre, hp, cargs, hc with
    | [_, _], _, [_, _, _, _, _], _, [_, _], _ => exact eqRec_rule d

/-! ## Projections -/

/-- A term at a set of numbers takes no argument. -/
theorem no_more {g : Expr} (h : ∀ y S, Den M (val M) ℓ ρ g σ y S → S = M.tr ∨ S = M.nat) (a : Expr) (as : List Expr) (y S : M.V)
    (d : Den M (val M) ℓ ρ (Expr.mkApps (.app g a) as) σ y S) : S = M.tr := by
  refine spine_tr (f := .app g a) (fun y S d => ?_) as y S d
  rcases d with e | ⟨A, B, fv, av, hf, ef, _, ea, _, rfl⟩
  · exact e
  · rcases h _ _ hf with e | e
    · exact (M.pi_tr _ _).1 e _ ea
    · exact absurd e (M.pi_ne_nat _ _ _ ef)

/-- A pair's constructor at a set of numbers has two arguments, and is the pair of what they denote. -/
theorem pair_args {A B T : Type} [Rep M A] [Rep M B] [Rep M T] [Pair A B T] {iT iMk iRec : Nat} {a b : Expr} (P : IsPair M T iT iMk iRec a b)
    {cus : List Level} {x : M.V} : ∀ {cargs : List Expr}, Den M (val M) ℓ ρ (Expr.mkApps (.const iMk cus) cargs) [] x M.nat → M.El x M.nat →
      ∃ ea eb, cargs = [ea, eb] ∧ ∃ (a' : A) (b' : B), V (val M) ℓ ρ ea [] a' ∧ V (val M) ℓ ρ eb [] b' ∧ x = c (Pair.pair a' b' : T)
  | [], d, hx => by
    rcases rd_pair P cus _ _ d with e | ⟨_, _, _, e⟩
    · exact absurd e M.nat_ne_tr
    · dsimp only at e; exact absurd e.symm (M.pi_ne_nat x _ _ (e ▸ hx))
  | [_], d, hx => by
    rcases (rd_pair P cus).app _ _ d with e | ⟨_, _, _, e⟩
    · exact absurd e M.nat_ne_tr
    · dsimp only at e; exact absurd e.symm (M.pi_ne_nat x _ _ (e ▸ hx))
  | [ea, eb], d, _ => by
    rcases ((rd_pair P cus).app).app _ _ d with e | ⟨⟨⟨_, av⟩, bv⟩, ⟨⟨_, da, ha⟩, db, hb⟩, rfl, _⟩
    · exact absurd e M.nat_ne_tr
    dsimp only at *
    obtain ⟨a', rfl⟩ := of_el (T := A) ha
    obtain ⟨b', rfl⟩ := of_el (T := B) hb
    exact ⟨ea, eb, rfl, a', b', ⟨da, ha⟩, ⟨db, hb⟩, by rw [app_c, app_c]⟩
  | ea :: eb :: ed :: es, d, _ => by
    refine absurd (no_more (g := .app (.app (.const iMk cus) ea) eb) (fun y S d => ?_) ed es _ _ d) M.nat_ne_tr
    rcases ((rd_pair P cus).app).app _ _ d with e | ⟨_, _, _, e⟩
    · exact .inl e
    · exact .inr (e.trans P.d)

/-- A field of a pair, at the type of numbers. -/
theorem proj_pair {s i : Nat} {x v : M.V} (hs : (val M).dom s = M.nat) (hf : field s i x = v) (hv : M.El v M.nat) (hx : M.El x M.nat) (e : Expr)
    (d : Den M (val M) ℓ ρ e [] x M.nat) : Den M (val M) ℓ ρ (.proj s i e) [] v M.nat := .of ⟨x, hs ▸ d, hs ▸ hx, hf.symm, rfl, hv⟩

theorem exists_no_proj (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) : projType env iExists us ps e i = none := by
  unfold projType
  show (if us.length = 1 ∧ ps.length = 2 then _ else none) = none
  split
  · rename_i h
    match us, ps, h with
    | [_], [_, _], _ =>
      cases i <;> simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval, Expr.bvarRange]
  · rfl

theorem true_no_proj (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) : projType env iTrue us ps e i = none := by
  unfold projType
  show (if us.length = 0 ∧ ps.length = 0 then _ else none) = none
  split
  · rename_i h
    match us, ps, h with
    | [], [], _ => cases i <;> rfl
  · rfl

/-- The type of a field of `FloorSpec`, `CircuitDesc` or `Claim`. -/
def fieldTy (s i : Nat) : Option Expr :=
  match s, i with
  | iFloorSpec, 0 | iFloorSpec, 1 | iCircuitDesc, 0 => some (k iNat)
  | iCircuitDesc, 1 => some (k iGates)
  | iClaim, 0 => some (k iFloorSpec)
  | iClaim, 1 => some (k iCircuitDesc)
  | _, _ => none

theorem proj_data {s : Nat} (hs : s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim) (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) {F : Expr}
    (h : projType env s us ps e i = some F) : us = [] ∧ ps = [] ∧ fieldTy s i = some F := by
  rcases hs with rfl | rfl | rfl <;>
  · unfold projType at h
    change (if us.length = 0 ∧ ps.length = 0 then _ else none) = some F at h
    split at h
    · rename_i hl
      match us, ps, hl with
      | [], [], _ => exact ⟨rfl, rfl, by
        match i with
        | 0 | 1 => exact h
        | _ + 2 => simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval] at h⟩
    · contradiction

theorem den_field {s i : Nat} {F : Expr} (hF : fieldTy s i = some F) : H (val M) ℓ ρ F [] M.nat (M.U 1) := by
  unfold fieldTy at hF
  split at hF <;> first | contradiction | (simp only [Option.some.injEq] at hF; subst hF; exact h_const rfl M.nat_U)

theorem el_field {s i : Nat} {F : Expr} (hF : fieldTy s i = some F) (x : M.V) : M.El (field s i x) M.nat := by
  unfold fieldTy at hF
  split at hF <;> first | contradiction | exact el (T := Nat) _

/-- The conjuncts of an inhabited conjunction are true. -/
theorem of_andTy {us : List Level} {p q : Expr} {S x : M.V} (h : Ty M (val M) ℓ ρ (.app (.app (.const iAnd us) p) q) [] S) (hx : M.El x S) :
    Ty M (val M) ℓ ρ p [] M.tr ∧ Ty M (val M) ℓ ρ q [] M.tr := by
  obtain ⟨n, d⟩ := h
  rcases ((Reads.const (C := val M) (c := iAnd) (us := us) rfl).app).app _ _ d with e | ⟨⟨⟨_, pv⟩, qv⟩, ⟨⟨_, dp, ep⟩, dq, eq⟩, rfl, _⟩
  · exact absurd e (M.U_ne_tr n)
  dsimp only at *
  rw [M.beta _ _ _ ep, M.beta _ _ _ eq] at hx
  obtain ⟨⟨rfl, rfl⟩, _⟩ := of_andv hx
  exact ⟨den_ty dp, den_ty dq⟩

theorem ty_lift_inst {p a : Expr} {P x A : M.V} (h : Ty M (val M) ℓ ρ p [] P) (ha : Den M (val M) ℓ ρ a [] x A) :
    Ty M (val M) ℓ ρ (Expr.instAt 0 a (Expr.liftLoose 0 1 p)) [] P :=
  ty_inst1 (ha := ha) ((tr_lift [(x, A)] [] p []).2 _ h)

/-! ## The model -/

/-- **The environment of `VaultAdmits` in a set model.** -/
noncomputable def vaultModel (M : SetModel.{w} N) (hN : 0 < N) : EnvModel M env where
  C := val M
  closed := fun _ _ h => sc_shut (entries_shut _ (find_env h).1).1
  typed := by
    intro c ci ns ℓ ρ h hl
    obtain ⟨hm, rfl⟩ := find_env h
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- iVaultAdmits
      exact ⟨h_ty (is_fn ty_claim fun _ => is_prop hN), el _⟩
    · -- iVaultLive
      exact ⟨h_ty (is_fn ty_circuit fun _ => is_prop hN), el _⟩
    · -- iVaultSafe
      exact ⟨h_ty (is_fn ty_floor fun _ => is_fn ty_circuit fun _ => is_prop hN), el _⟩
    · -- iAllows
      exact ⟨h_ty (is_fn ty_floor fun _ => is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_prop hN), el _⟩
    · -- iCapOf
      exact ⟨h_ty (is_fn ty_floor fun _ => ty_nat), el _⟩
    · -- iCircuitSat
      exact ⟨h_ty (is_fn ty_circuit fun _ => is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_fn ty_nnn fun _ => is_prop hN), el _⟩
    · -- iRowsSat
      exact ⟨h_ty (is_fn ty_gates fun _ => is_fn ty_nnn fun _ => is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_prop hN), el _⟩
    · -- iGatesSat
      exact ⟨h_ty (is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_fn ty_nn fun _ => is_fn ty_gates fun _ => is_prop hN), el _⟩
    · -- iGateSat
      exact ⟨h_ty (is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_fn ty_nn fun _ => is_fn ty_gate fun _ => is_prop hN), el _⟩
    · -- iWireVal
      exact ⟨h_ty (is_fn ty_nat fun _ => is_fn ty_nat fun _ => is_fn ty_nn fun _ => is_fn ty_wire fun _ => ty_nat), el _⟩
    · -- iMul
      exact ⟨h_ty (is_fn ty_nat fun _ => ty_nn), el _⟩
    · -- iClaim
      exact ⟨t_sort _, M.nat_U⟩
    · -- iClaimMk
      exact ⟨h_ty (is_fn ty_floor fun _ => is_fn ty_circuit fun _ => ty_claim), el _⟩
    · -- iClaimRec
      match ns, hl with
      | [_], _ => exact ⟨ty_pairRec isClaim, el_pairRec _⟩
    · -- iCircuitDesc
      exact ⟨t_sort _, M.nat_U⟩
    · -- iCircuitDescMk
      exact ⟨h_ty (is_fn ty_nat fun _ => is_fn ty_gates fun _ => ty_circuit), el _⟩
    · -- iCircuitDescRec
      match ns, hl with
      | [_], _ => exact ⟨ty_pairRec isCircuit, el_pairRec _⟩
    · -- iGates
      exact ⟨t_sort _, M.nat_U⟩
    · -- iGatesNil
      exact ⟨h_ty (ty_gates), el _⟩
    · -- iGatesCons
      exact ⟨h_ty (is_fn ty_gate fun _ => is_fn ty_gates fun _ => ty_gates), el _⟩
    · -- iGatesRec
      match ns, hl with
      | [_], _ => exact ⟨ty_gatesRec, el_gatesRec _⟩
    · -- iGate
      exact ⟨t_sort _, M.nat_U⟩
    · -- iGateMul
      exact ⟨h_ty (is_fn ty_wire fun _ => is_fn ty_wire fun _ => is_fn ty_wire fun _ => ty_gate), el _⟩
    · -- iGateAdd
      exact ⟨h_ty (is_fn ty_wire fun _ => is_fn ty_wire fun _ => is_fn ty_wire fun _ => ty_gate), el _⟩
    · -- iGateRec
      match ns, hl with
      | [_], _ => exact ⟨ty_gateRec, el_gateRec _⟩
    · -- iWire
      exact ⟨t_sort _, M.nat_U⟩
    · -- iWireInp
      exact ⟨h_ty (ty_wire), el _⟩
    · -- iWireOut
      exact ⟨h_ty (ty_wire), el _⟩
    · -- iWireWit
      exact ⟨h_ty (is_fn ty_nat fun _ => ty_wire), el _⟩
    · -- iWireLit
      exact ⟨h_ty (is_fn ty_nat fun _ => ty_wire), el _⟩
    · -- iWireRec
      match ns, hl with
      | [_], _ => exact ⟨ty_wireRec, el_wireRec _⟩
    · -- iFloorSpec
      exact ⟨t_sort _, M.nat_U⟩
    · -- iFloorSpecMk
      exact ⟨h_ty (is_fn ty_nat fun _ => is_fn ty_nat fun _ => ty_floor), el _⟩
    · -- iFloorSpecRec
      match ns, hl with
      | [_], _ => exact ⟨ty_pairRec isFloor, el_pairRec _⟩
    · -- iNum
      exact ⟨h_ty (is_fn ty_bits fun _ => ty_nat), el _⟩
    · -- iAdd
      exact ⟨h_ty (is_fn ty_nat fun _ => ty_nn), el _⟩
    · -- iBits
      exact ⟨t_sort _, M.nat_U⟩
    · -- iBitsNil
      exact ⟨h_ty (ty_bits), el _⟩
    · -- iBitsB0
      exact ⟨h_ty (is_fn ty_bits fun _ => ty_bits), el _⟩
    · -- iBitsB1
      exact ⟨h_ty (is_fn ty_bits fun _ => ty_bits), el _⟩
    · -- iBitsRec
      match ns, hl with
      | [_], _ => exact ⟨ty_bitsRec, el_bitsRec _⟩
    · -- iNat
      exact ⟨t_sort _, M.nat_U⟩
    · -- iNatZero
      exact ⟨h_ty (ty_nat), el _⟩
    · -- iNatSucc
      exact ⟨h_ty (ty_nn), el _⟩
    · -- iNatRec
      match ns, hl with
      | [_], _ => exact ⟨ty_natRec, el_natRec _⟩
    · -- iTrue
      exact ⟨t_sort _, el (T := Prop) True⟩
    · -- iTrueIntro
      exact ⟨ty_eq 0 (c_true trivial) v_true.1, el_pt⟩
    · -- iTrueRec
      match ns, hl with
      | [_], _ => exact ⟨ty_trueRec, el_trueRec _⟩
    · -- iExists
      match ns, hl with
      | [_], _ => exact ⟨ty_pi (t_sort _) fun _ hα => ty_pi (ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _) fun _ _ => t_sort _, el_ex _⟩
    · -- iExistsIntro
      exact ⟨ty_exIntro', el_pt⟩
    · -- iExistsRec
      exact ⟨ty_exRec', el_pt⟩
    · -- iAnd
      exact ⟨ty_pi (t_sort _) fun _ _ => ty_pi (t_sort _) fun _ _ => t_sort _, el_and⟩
    · -- iAndIntro
      exact ⟨ty_andIntro, el_pt⟩
    · -- iAndRec
      match ns, hl with
      | [_], _ => exact ⟨ty_andRec, el_andRec _⟩
    · -- iCongrArg
      match ns, hl with
      | [_, _], _ => exact ⟨ty_congrArg _ _, el_pt⟩
    · -- iRfl
      match ns, hl with
      | [_], _ => exact ⟨ty_eqRefl _, el_pt⟩
    · -- iEq
      match ns, hl with
      | [_], _ => exact ⟨ty_pi (t_sort _) fun _ hα => ty_pi (h_ty (h_var rfl hα)) fun _ _ => ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _, el_eq _⟩
    · -- iEqRefl
      match ns, hl with
      | [_], _ => exact ⟨ty_eqRefl _, el_pt⟩
    · -- iEqRec
      match ns, hl with
      | [_, _], _ => exact ⟨ty_eqRec _ _, el_eqRec _⟩
  defn_closed := fun _ _ _ h => by
    obtain ⟨_, hm⟩ := defn_env h
    exact sc_shut ((entries_shut _ hm).2 _ (by simp [bodies]))
  defn := by
    intro c lps b ns ℓ ρ h _
    obtain ⟨_, hm⟩ := defn_env h
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false, ConstInfo.mk.injEq, reduceCtorEq, and_false, false_or, ConstKind.defn.injEq] at hm
    rcases hm with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩
    · exact (d_vaultAdmits hN).1
    · exact (d_vaultLive).1
    · exact (d_vaultSafe).1
    · exact (d_allows).1
    · exact (d_capOf).1
    · exact (d_circuitSat hN).1
    · exact (d_rowsSat hN).1
    · exact (d_gatesSat hN).1
    · exact (d_gateSat hN).1
    · exact (d_wireVal).1
    · exact (d_mul).1
    · exact (d_num).1
    · exact (d_add).1
    · exact den_esc _ _
  rule_closed := fun _ _ _ _ rule h hk => by
    obtain ⟨_, hm⟩ := rec_env h
    exact sc_shut ((entries_shut _ hm).2 _ (List.mem_map.2 ⟨rule, List.mem_of_find?_eq_some hk, rfl⟩))
  rule := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hk hl hp hc d => rules_env h hk hl hp hc d
  proj := by
    intro s us ps e i F ℓ ρ x S h hS d hx
    have hs : env.structInfo? s ≠ none := fun e => by simp [projType, e] at h
    obtain ⟨⟨info, k⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
    rcases struct_env hs with ⟨hs, _⟩ | rfl | rfl | rfl
    · have hs : s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim := hs.imp And.left (Or.imp And.left And.left)
      obtain ⟨rfl, rfl, hF⟩ := proj_data hs us ps e i h
      have hd : (val M).dom s = M.nat := ite_eq_left hs
      obtain rfl : S = M.nat := ty_unique hS (by rcases hs with rfl | rfl | rfl <;> exact h_ty (h_const rfl M.nat_U))
      exact ⟨_, M.nat, h_ty (den_field hF), el_field hF x, fun e' d' => proj_pair hd rfl (el_field hF x) hx e' d'⟩
    · unfold projType at h
      change (if us.length = 0 ∧ ps.length = 2 then _ else none) = some F at h
      split at h
      · rename_i hl
        match us, ps, hl with
        | [], [p, q], _ =>
          obtain ⟨tp, tq⟩ := of_andTy hS hx
          refine ⟨M.pt, M.tr, ?_, el_pt, fun _ _ => den_esc _ _⟩
          match i with
          | 0 =>
            obtain rfl := Option.some.inj h
            exact ty_lift_inst tp (den_esc q [])
          | 1 =>
            simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk] at h
            subst h
            exact ty_lift_inst tq (den_esc (.proj iAnd 0 e) [])
          | _ + 2 => simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk] at h
      · contradiction
    · rw [exists_no_proj] at h; cases h
    · rw [true_no_proj] at h; cases h
  projStruct := by
    rintro s info k i cus cargs f ℓ ρ v T hs hf (⟨rfl, rfl⟩ | ⟨x, d, hx, rfl, rfl, _⟩)
    · exact den_esc _ _
    have no : ¬ (s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim) → False := fun h => by
      have : (val M).dom s = M.fa := ite_eq_right h
      exact M.el_fa x (this ▸ hx)
    rcases struct_env hs with ⟨hs, hn⟩ | rfl | rfl | rfl
    · rw [hn, Nat.zero_add] at hf
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isFloor d hx
        match i with
        | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : FloorSpec => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : FloorSpec)).symm) rfl).1
        | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : FloorSpec => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : FloorSpec)).symm) rfl).1
        | _ + 2 => simp at hf
      · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isCircuit d hx
        match i with
        | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : CircuitDesc => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : CircuitDesc)).symm) rfl).1
        | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : CircuitDesc => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : CircuitDesc)).symm) rfl).1
        | _ + 2 => simp at hf
      · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isClaim d hx
        match i with
        | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : Claim => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : Claim)).symm) rfl).1
        | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : Claim => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : Claim)).symm) rfl).1
        | _ + 2 => simp at hf
    all_goals exact (no (by decide)).elim
  lits := by intro nat z sc h; cases h

end PanZk.ZkLean.VaultFloorModel
