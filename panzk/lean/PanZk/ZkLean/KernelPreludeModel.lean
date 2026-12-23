-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelPreludeLogic

/-!
# PanZk.ZkLean.KernelPreludeModel — the declarations of the prelude hold in every set model

* `prelude_ok`: in any environment whose names stand for what `preludeVal` says, the twenty-five declarations are right.
* `proj_logic`: so are the projections of `And`, `Exists` and `True`. A field of `And` is a proof; the others have none.

`models` puts an environment over the prelude together when it has no other structure.
-/

namespace PanZk.ZkLean.KernelPreludeModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.KernelData
open PanZk.ZkLean.KernelModel hiding val entries constVal
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {C : Vals M} [HasPrelude C] {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-- The value of a constant is the prelude's. -/
theorem ok_pv {i : Nat} {lps : List Nat} {ty : Expr} {kd : ConstKind} (hi : i ≤ 25)
    (h : ∀ ns ℓ ρ, ns.length = lps.length → Ty M C (ext lps ns ℓ) ρ ty [] (preludeVal M i ns).2 ∧ M.El (preludeVal M i ns).1 (preludeVal M i ns).2)
    (hk : KindOk C i lps kd := by exact trivial) : EntryOk C ⟨i, lps, ty, kd⟩ :=
  ⟨fun ns ℓ ρ hl => by
    show Ty M C _ ρ ty [] (C i ns).2 ∧ M.El (C i ns).1 (C i ns).2
    rw [pv (C := C) i ns hi]; exact h ns ℓ ρ hl, hk⟩

theorem ty_nn : IsT C ℓ ρ (.forallE (k iNat) (k iNat)) σ (Nat → Nat) := is_fn ty_nat fun _ => ty_nat
theorem ty_nnn : IsT C ℓ ρ (.forallE (k iNat) (.forallE (k iNat) (k iNat))) σ (Nat → Nat → Nat) := is_fn ty_nat fun _ => ty_nn

theorem prelude_ok : AllOk C prelude := by
  refine ⟨?num, ?add, ?bits, ?bnil, ?b0, ?b1, ?bitsRec, ?nat, ?zero, ?succ, ?natRec, ?true, ?trueI, ?trueRec, ?ex, ?exI, ?exRec, ?and, ?andI, ?andRec,
    ?congrArg, ?rfl, ?eq, ?eqRefl, ?eqRec, trivial⟩
  case num => exact ok_defn _ (pv _ _) (fun _ _ => is_fn ty_bits fun _ => ty_nat) fun _ _ => d_num
  case add => exact ok_defn _ (pv _ _) (fun _ _ => ty_nnn) fun _ _ => d_add
  case bits => exact ok_type isBits
  case bnil => exact ok_lean _ (pv _ _) fun _ _ => ty_bits
  case b0 => exact ok_lean _ (pv _ _) fun _ _ => is_fn ty_bits fun _ => ty_bits
  case b1 => exact ok_lean _ (pv _ _) fun _ _ => is_fn ty_bits fun _ => ty_bits
  case bitsRec => exact ok_rec isBits
  case nat => exact ok_type isNat
  case zero => exact ok_lean _ (pv _ _) fun _ _ => ty_nat
  case succ => exact ok_lean _ (pv _ _) fun _ _ => ty_nn
  case natRec => exact ok_rec isNat
  case true => exact ok_pv (by decide) fun _ _ _ _ => ⟨t_sort _, el (T := Prop) True⟩
  case trueI => exact ok_pv (by decide) fun _ _ _ _ => ⟨ty_eq 0 (c_true trivial) v_true.1, el_pt⟩
  case trueRec =>
    refine ok_pv (by decide) (fun ns _ _ hl => match ns, hl with | [_], _ => ⟨ty_trueRec, el_trueRec _⟩) fun rule hr us pre cus cargs ℓ ρ y T hl hp hc d => ?_
    obtain rfl := List.mem_singleton.1 hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _], _, [], _ => exact true_rule d
  case ex =>
    exact ok_pv (by decide) fun ns _ _ hl => match ns, hl with
      | [_], _ => ⟨ty_pi (t_sort _) fun _ hα => ty_pi (ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _) fun _ _ => t_sort _, el_ex _⟩
  case exI => exact ok_pv (by decide) fun _ _ _ _ => ⟨ty_exIntro', el_pt⟩
  case exRec =>
    refine ok_pv (by decide) (fun _ _ _ _ => ⟨ty_exRec', el_pt⟩) fun rule hr us pre cus cargs ℓ ρ y T hl hp hc d => ?_
    -- `Exists.rec` is a proof, whatever it is applied to
    have e := spine_tr (fun y S d => by
      rcases d with e | ⟨e, _⟩
      · exact e
      · have k := pv (C := C) iExistsRec (us.map (Level.eval ℓ))
        exact (Prod.mk.inj (k.symm.trans e)).2.symm) _ _ _ d
    rw [den_pt d e, e]; exact den_esc _ _
  case and => exact ok_pv (by decide) fun _ _ _ _ => ⟨ty_pi (t_sort _) fun _ _ => ty_pi (t_sort _) fun _ _ => t_sort _, el_and⟩
  case andI => exact ok_pv (by decide) fun _ _ _ _ => ⟨ty_andIntro, el_pt⟩
  case andRec =>
    refine ok_pv (by decide) (fun ns _ _ hl => match ns, hl with | [_], _ => ⟨ty_andRec, el_andRec _⟩) fun rule hr us pre cus cargs ℓ ρ y T hl hp hc d => ?_
    obtain rfl := List.mem_singleton.1 hr
    match us, hl, pre, hp, cargs, hc with
    | [_], _, [_, _, _, _], _, [_, _, _, _], _ => exact and_rule d
  case congrArg => exact ok_pv (by decide) fun ns _ _ hl => match ns, hl with | [_, _], _ => ⟨ty_congrArg _ _, el_pt⟩
  case rfl =>
    exact ok_pv (by decide) (fun ns _ _ hl => match ns, hl with | [_], _ => ⟨ty_eqRefl _, el_pt⟩) fun ns ℓ ρ _ => by
      rw [pv (C := C) iRfl ns]; exact den_esc _ _
  case eq =>
    exact ok_pv (by decide) fun ns _ _ hl => match ns, hl with
      | [_], _ => ⟨ty_pi (t_sort _) fun _ hα => ty_pi (h_ty (h_var rfl hα)) fun _ _ => ty_pi (h_ty (h_var rfl hα)) fun _ _ => t_sort _, el_eq _⟩
  case eqRefl => exact ok_pv (by decide) fun ns _ _ hl => match ns, hl with | [_], _ => ⟨ty_eqRefl _, el_pt⟩
  case eqRec =>
    refine ok_pv (by decide) (fun ns _ _ hl => match ns, hl with | [_, _], _ => ⟨ty_eqRec _ _, el_eqRec _⟩) fun rule hr us pre cus cargs ℓ ρ y T hl hp hc d => ?_
    obtain rfl := List.mem_singleton.1 hr
    match us, hl, pre, hp, cargs, hc with
    | [_, _], _, [_, _, _, _, _], _, [_, _], _ => exact eqRec_rule d

/-! ## Projections -/

/-- The declaration of `c` in the prelude. -/
def declOf (c : Nat) : Option ConstInfo := prelude.find? fun ci => ci.name == c

/-- The structures of the prelude are the environment's. -/
structure LogicIn (env : Env) : Prop where
  and : env.find? iAnd = declOf iAnd
  andI : env.find? iAndIntro = declOf iAndIntro
  ex : env.find? iExists = declOf iExists
  exI : env.find? iExistsIntro = declOf iExistsIntro
  true : env.find? iTrue = declOf iTrue
  trueI : env.find? iTrueIntro = declOf iTrueIntro

section Proj
variable {env : Env} (E : LogicIn env)
include E

theorem exists_no_proj (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) : projType env iExists us ps e i = none := by
  unfold projType Env.structInfo? Env.indInfo?
  rw [E.ex]
  show (match env.find? iExistsIntro with | some ci => _ | none => none) = none
  rw [E.exI]
  show (if us.length = 1 ∧ ps.length = 2 then _ else none) = none
  split
  · rename_i h
    match us, ps, h with
    | [_], [_, _], _ =>
      cases i <;> simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval, Expr.bvarRange]
  · rfl

theorem true_no_proj (us : List Level) (ps : List Expr) (e : Expr) (i : Nat) : projType env iTrue us ps e i = none := by
  unfold projType Env.structInfo? Env.indInfo?
  rw [E.true]
  show (match env.find? iTrueIntro with | some ci => _ | none => none) = none
  rw [E.trueI]
  show (if us.length = 0 ∧ ps.length = 0 then _ else none) = none
  split
  · rename_i h
    match us, ps, h with
    | [], [], _ => cases i <;> rfl
  · rfl

omit E in
/-- The conjuncts of an inhabited conjunction are true. -/
theorem of_andTy {us : List Level} {p q : Expr} {S x : M.V} (h : Ty M C ℓ ρ (.app (.app (.const iAnd us) p) q) [] S) (hx : M.El x S) :
    Ty M C ℓ ρ p [] M.tr ∧ Ty M C ℓ ρ q [] M.tr := by
  obtain ⟨n, d⟩ := h
  rcases ((Reads.const (C := C) (c := iAnd) (us := us) (pv _ _)).app).app _ _ d with e | ⟨⟨⟨_, pv⟩, qv⟩, ⟨⟨_, dp, ep⟩, dq, eq⟩, rfl, _⟩
  · exact absurd e (M.U_ne_tr n)
  dsimp only at *
  rw [M.beta _ _ _ ep, M.beta _ _ _ eq] at hx
  obtain ⟨⟨rfl, rfl⟩, _⟩ := of_andv hx
  exact ⟨den_ty dp, den_ty dq⟩

omit E [HasPrelude C] in
theorem ty_lift_inst {p a : Expr} {P x A : M.V} (h : Ty M C ℓ ρ p [] P) (ha : Den M C ℓ ρ a [] x A) :
    Ty M C ℓ ρ (Expr.instAt 0 a (Expr.liftLoose 0 1 p)) [] P :=
  ty_inst1 (ha := ha) ((tr_lift [(x, A)] [] p []).2 _ h)

/-- **What a projection of `And`, `Exists` or `True` says.** -/
theorem proj_logic {s : Nat} (hs : s = iAnd ∨ s = iExists ∨ s = iTrue) {us : List Level} {ps : List Expr} {e : Expr} {i : Nat} {F : Expr} {x S : M.V}
    (h : projType env s us ps e i = some F) (hS : Ty M C ℓ ρ (Expr.mkApps (.const s us) ps) [] S) (hx : M.El x S) :
    ∃ v T, Ty M C ℓ ρ F [] T ∧ M.El v T ∧ ∀ e', Den M C ℓ ρ e' [] x S → Den M C ℓ ρ (.proj s i e') [] v T := by
  rcases hs with rfl | rfl | rfl
  · unfold projType Env.structInfo? Env.indInfo? at h
    rw [E.and] at h
    change (match env.find? iAndIntro with | some ci => _ | none => none) = some F at h
    rw [E.andI] at h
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
  · rw [exists_no_proj E] at h; cases h
  · rw [true_no_proj E] at h; cases h

end Proj

omit [HasPrelude C] in
/-- A projection of a type without a set of its own denotes a proof alone. -/
theorem proj_fa {s i : Nat} {e f : Expr} {v T : M.V} (hd : C.dom s = M.fa) (d : Den M C ℓ ρ (.proj s i e) [] v T) : Den M C ℓ ρ f [] v T := by
  rcases d with ⟨rfl, rfl⟩ | ⟨x, _, hx, _⟩
  · exact den_esc _ _
  · exact absurd (hd ▸ hx) (M.el_fa x)

/-- **A set model of an environment over the prelude**, from its other declarations, when none of them is a structure. -/
noncomputable def models {cs : List ConstInfo} (C : Vals M) [HasPrelude C] (hd : ∀ s, C.dom s = M.fa) (hs : AllShut (cs ++ prelude)) (h : AllOk C cs)
    (E : LogicIn ⟨cs ++ prelude, none⟩) (hst : ∀ ci ∈ cs ++ prelude, isStruct ci = true → ci.name = iAnd ∨ ci.name = iExists ∨ ci.name = iTrue) :
    EnvModel M ⟨cs ++ prelude, none⟩ :=
  ofEntries C hs (h.append prelude_ok)
    (fun s us ps e i F ℓ ρ x S hp hS _ hx => by
      have hs : Env.structInfo? ⟨cs ++ prelude, none⟩ s ≠ none := fun e => by simp [projType, e] at hp
      obtain ⟨⟨_, _⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
      obtain ⟨ci, hm, rfl, hi⟩ := struct_env hs
      exact proj_logic E (hst ci hm hi) hp hS hx)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ d => proj_fa (hd _) d

#assert_std_axioms prelude_ok proj_logic models

end PanZk.ZkLean.KernelPreludeModel
