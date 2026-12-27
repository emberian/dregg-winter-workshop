-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorDefs

/-!
# PanZk.ZkLean.VaultFloorModel — the exported environment of `VaultAdmits` in a set model

`vaultModel M : EnvModel M env`, for any set model `M` with a universe above the propositions: every constant lies in what its declared type
denotes, a definition has the value of its body, the rules of the recursors hold, and a projection of a constructor is its argument.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.VaultFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim capOf Allows VaultSafe VaultLive VaultAdmits)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem entries_shut : AllShut entries := by decide +kernel

/-- The structures of the environment. -/
theorem entries_structs : ∀ ci ∈ entries, isStruct ci = true →
    (ci.name = iFloorSpec ∨ ci.name = iCircuitDesc ∨ ci.name = iClaim) ∨ ci.name = iAnd ∨ ci.name = iExists ∨ ci.name = iTrue := by decide +kernel

theorem of_struct {s k : Nat} {info : IndInfo} (h : env.structInfo? s = some (info, k)) :
    (s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim) ∨ s = iAnd ∨ s = iExists ∨ s = iTrue := by
  obtain ⟨ci, hm, rfl, hi⟩ := struct_env h
  exact entries_structs ci hm hi

/-- The three with projections, with their constructors. -/
theorem struct_ctor {s k : Nat} {info : IndInfo} (hs : s = iFloorSpec ∨ s = iCircuitDesc ∨ s = iClaim) (h : env.structInfo? s = some (info, k)) :
    (s = iFloorSpec ∧ k = iFloorSpecMk ∨ s = iCircuitDesc ∧ k = iCircuitDescMk ∨ s = iClaim ∧ k = iClaimMk) ∧ info.nparams = 0 := by
  rcases hs with rfl | rfl | rfl <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp)

/-! ## Projections -/

/-- The constructor named `iMk` makes pairs. -/
structure IsPair (C : Vals M) {A B : Type} (T : Type) [Rep M A] [Rep M B] [Rep M T] [Pair A B T] (iMk : Nat) : Prop where
  d : D (M := M) T = M.nat
  ctor : ∀ us, C.const iMk us = lean M (Pair.pair : A → B → T)

theorem isFloor : IsPair (val M) FloorSpec iFloorSpecMk := ⟨rfl, fun _ => rfl⟩
theorem isCircuit : IsPair (val M) CircuitDesc iCircuitDescMk := ⟨rfl, fun _ => rfl⟩
theorem isClaimPair : IsPair (val M) Claim iClaimMk := ⟨rfl, fun _ => rfl⟩

variable {C : Vals M}

theorem rd_pair {A B T : Type} [Rep M A] [Rep M B] [Rep M T] [Pair A B T] {iMk : Nat} (P : IsPair C T iMk) (us : List Level) :
    Reads C ℓ ρ [] (.const iMk us) (fun _ : PUnit => True) (fun _ => c (Pair.pair : A → B → T))
      (fun _ => M.pi (D A) fun _ => M.pi (D B) fun _ => D T) := Reads.const (P.ctor _)

/-- A term at a set of numbers takes no argument. -/
theorem no_more {g : Expr} (h : ∀ y S, Den M C ℓ ρ g σ y S → S = M.tr ∨ S = M.nat) (a : Expr) (as : List Expr) (y S : M.V)
    (d : Den M C ℓ ρ (Expr.mkApps (.app g a) as) σ y S) : S = M.tr := by
  refine spine_tr (f := .app g a) (fun y S d => ?_) as y S d
  rcases d with e | ⟨A, B, fv, av, hf, ef, _, ea, _, rfl⟩
  · exact e
  · rcases h _ _ hf with e | e
    · exact (M.pi_tr _ _).1 e _ ea
    · exact absurd e (M.pi_ne_nat _ _ _ ef)

/-- A pair's constructor at a set of numbers has two arguments, and is the pair of what they denote. -/
theorem pair_args {A B T : Type} [Rep M A] [Rep M B] [Rep M T] [Pair A B T] {iMk : Nat} (P : IsPair C T iMk)
    {cus : List Level} {x : M.V} : ∀ {cargs : List Expr}, Den M C ℓ ρ (Expr.mkApps (.const iMk cus) cargs) [] x M.nat → M.El x M.nat →
      ∃ ea eb, cargs = [ea, eb] ∧ ∃ (a' : A) (b' : B), V C ℓ ρ ea [] a' ∧ V C ℓ ρ eb [] b' ∧ x = c (Pair.pair a' b' : T)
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
theorem proj_pair {s i : Nat} {x v : M.V} (hs : C.dom s = M.nat) (hf : C.fld s i x = v) (ht : M.nat = C.fty s i) (hv : M.El v M.nat) (hx : M.El x M.nat) (e : Expr)
    (d : Den M C ℓ ρ e [] x M.nat) : Den M C ℓ ρ (.proj s i e) [] v M.nat := .of ⟨x, hs ▸ d, hs ▸ hx, hf.symm, ht, hv⟩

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

/-! ## The model -/

/-- The declarations before the prelude's, newest first. -/
def own : List ConstInfo := entries.take 34

theorem own_ok (hN : 0 < N) : AllOk (val M) own :=
  ⟨ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_vaultAdmits hN,           -- iVaultAdmits
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_vaultLive,                -- iVaultLive
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_vaultSafe,                -- iVaultSafe
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_allows,                   -- iAllows
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_capOf,                    -- iCapOf
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_circuitSat hN,            -- iCircuitSat
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_rowsSat hN,               -- iRowsSat
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gatesSat hN,              -- iGatesSat
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_gateSat hN,               -- iGateSat
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_wireVal,                  -- iWireVal
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_mul,                      -- iMul
   ok_type isClaim,                                                         -- iClaim
   ok_lean _ rfl fun _ _ => by den,                                         -- iClaimMk
   ok_rec isClaim,                                                          -- iClaimRec
   ok_type isCircuitDesc,                                                   -- iCircuitDesc
   ok_lean _ rfl fun _ _ => by den,                                         -- iCircuitDescMk
   ok_rec isCircuitDesc,                                                    -- iCircuitDescRec
   ok_type isGates,                                                         -- iGates
   ok_lean _ rfl fun _ _ => by den,                                         -- iGatesNil
   ok_lean _ rfl fun _ _ => by den,                                         -- iGatesCons
   ok_rec isGates,                                                          -- iGatesRec
   ok_type isGate,                                                          -- iGate
   ok_lean _ rfl fun _ _ => by den,                                         -- iGateMul
   ok_lean _ rfl fun _ _ => by den,                                         -- iGateAdd
   ok_rec isGate,                                                           -- iGateRec
   ok_type isWire,                                                          -- iWire
   ok_lean _ rfl fun _ _ => by den,                                         -- iWireInp
   ok_lean _ rfl fun _ _ => by den,                                         -- iWireOut
   ok_lean _ rfl fun _ _ => by den,                                         -- iWireWit
   ok_lean _ rfl fun _ _ => by den,                                         -- iWireLit
   ok_rec isWire,                                                           -- iWireRec
   ok_type isFloorSpec,                                                     -- iFloorSpec
   ok_lean _ rfl fun _ _ => by den,                                         -- iFloorSpecMk
   ok_rec isFloorSpec,                                                      -- iFloorSpecRec
   trivial⟩

theorem logic_in : LogicIn env := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The environment of `VaultAdmits` in a set model.** -/
noncomputable def vaultModel (M : SetModel.{w} N) (hN : 0 < N) : EnvModel M env :=
  ofEntries (cs := own ++ prelude) (val M) entries_shut ((own_ok hN).append prelude_ok)
    (by
      intro s us ps e i F ℓ ρ x S h hS d hx
      have hs : env.structInfo? s ≠ none := fun e => by simp [projType, show Env.structInfo? ⟨own ++ prelude, none⟩ s = none from e] at h
      obtain ⟨⟨info, k⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
      rcases of_struct hs with hs | hs
      · obtain ⟨rfl, rfl, hF⟩ := proj_data hs us ps e i h
        have hd : (val M).dom s = M.nat := ite_eq_left hs
        obtain rfl : S = M.nat := ty_unique hS (by rcases hs with rfl | rfl | rfl <;> exact h_ty (h_const rfl M.nat_U))
        exact ⟨_, M.nat, h_ty (den_field hF), el_field hF x, fun e' d' => proj_pair hd rfl rfl (el_field hF x) hx e' d'⟩
      · exact proj_logic logic_in hs h hS hx)
    (by
      rintro s info k i cus cargs f ℓ ρ v T hs hf d
      rcases of_struct hs with h3 | h3
      · rcases d with ⟨rfl, rfl⟩ | ⟨x, d, hx, rfl, rfl, _⟩
        · exact den_esc _ _
        obtain ⟨hs, hn⟩ := struct_ctor h3 hs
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
          · obtain ⟨ea, eb, rfl, a, b, da, db, rfl⟩ := pair_args isClaimPair d hx
            match i with
            | 0 => obtain rfl := Option.some.inj hf; exact (h_eq da (congrArg (fun t : Claim => c (M := M) (Pair.fst t)) (rc (M := M) (Pair.pair a b : Claim)).symm) rfl).1
            | 1 => obtain rfl := Option.some.inj hf; exact (h_eq db (congrArg (fun t : Claim => c (M := M) (Pair.snd t)) (rc (M := M) (Pair.pair a b : Claim)).symm) rfl).1
            | _ + 2 => simp at hf
      · exact proj_fa (by rcases h3 with rfl | rfl | rfl <;> rfl) d)

end PanZk.ZkLean.VaultFloorModel
