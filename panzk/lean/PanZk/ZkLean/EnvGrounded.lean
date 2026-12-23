-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.TypeCheckCert
import Dsig.Tactics.StdAxioms

/-!
# PanZk.ZkLean.EnvGrounded — every definition of an environment unfolds to an end

`DefEq.delta` equates a constant with its value. In an environment where `c` is defined as `c + 1` it equates `c` with its own
successor (`loop_joins`), and nothing in the rules notices: a certificate is checked against the environment it is given.

`Grounded env`: definitions have ranks that fall along unfolding, and mention only declared constants.

* `checkDecl_grounded`: a declaration admitted by `checkDecl` keeps an environment grounded, so every environment built from
  the empty one by it is (`grounded_empty`).
* `ordered_grounded`: `ordered`, one pass over the list of constants, decides enough: names are distinct and a definition
  mentions constants declared before it. It is for an environment that comes from elsewhere, such as an interface file;
  `panzk_zkvm::zolean::HolographicEnv::from_zlface_tables` refuses one whose unfolding facts form a cycle.
* `Grounded.wf`: unfolding is well founded, so no chain of definitions returns to its start (`Grounded.no_loop`).

The reflective books (`PanZk.ZkLean.ReflectiveTacticBooks`) have ring laws, over the integers and about atoms they never unfold, and
the kernel has none as a rule of conversion: only a cycle of definitions could join two numerals, and this is what excludes one.
-/

namespace PanZk.ZkLean.EnvGrounded

open PanZk.ZkLean

set_option autoImplicit false

structure Grounded (env : Env) : Prop where
  closed : ∀ c lps v, env.defnVal? c = some (lps, v) → ∀ d ∈ v.consts, env.contains d = true
  ranked : ∃ rank : Nat → Nat, ∀ c lps v, env.defnVal? c = some (lps, v) → ∀ d ∈ v.consts,
    (env.defnVal? d).isSome = true → rank d < rank c

/-- `d` is a definition that the definition `c` mentions. -/
def Unfolds (env : Env) (d c : Nat) : Prop :=
  (env.defnVal? d).isSome = true ∧ ∃ lps v, env.defnVal? c = some (lps, v) ∧ d ∈ v.consts

theorem Grounded.wf {env : Env} (h : Grounded env) : WellFounded (Unfolds env) := by
  obtain ⟨rank, hr⟩ := h.ranked
  exact Subrelation.wf (fun ⟨hd, lps, v, hc, hm⟩ => hr _ lps v hc _ hm hd) (InvImage.wf rank Nat.lt_wfRel.wf)

theorem Grounded.no_loop {env : Env} (h : Grounded env) (c : Nat) : ¬ Relation.TransGen (Unfolds env) c c := by
  obtain ⟨rank, hr⟩ := h.ranked
  have step : ∀ {a b}, Unfolds env a b → rank a < rank b := fun ⟨hd, lps, v, hc, hm⟩ => hr _ lps v hc _ hm hd
  have : ∀ {a b}, Relation.TransGen (Unfolds env) a b → rank a < rank b := fun t => by
    induction t with
    | single s => exact step s
    | tail _ s ih => exact Nat.lt_trans ih (step s)
  exact fun t => Nat.lt_irrefl _ (this t)

theorem grounded_empty : Grounded .empty :=
  ⟨fun c lps v h => by simp [Env.defnVal?, Env.find?, Env.empty] at h,
    fun _ => 0, fun c lps v h => by simp [Env.defnVal?, Env.find?, Env.empty] at h⟩

/-! ## Declarations keep it -/

theorem defnVal_of_find {env : Env} {c : Nat} {lps : List Nat} {v : Expr} (h : env.defnVal? c = some (lps, v)) :
    ∃ ty, env.find? c = some ⟨c, lps, ty, .defn v⟩ := by
  unfold Env.defnVal? at h
  split at h
  · rename_i n lps' ty v' hf
    cases h
    have : n = c := by have := List.find?_some hf; simpa using this
    exact ⟨ty, this ▸ hf⟩
  · cases h

/-- Constants in front that are no definitions. -/
theorem grounded_append {env : Env} (h : Grounded env) (es : List ConstInfo) (nat : Option (Nat × Nat × Nat))
    (hes : ∀ ci ∈ es, ∀ v, ci.kind ≠ .defn v) : Grounded ⟨es ++ env.consts, nat⟩ := by
  have key : ∀ c r, Env.defnVal? ⟨es ++ env.consts, nat⟩ c = some r → env.defnVal? c = some r := fun c r hr => by
    obtain ⟨lps, v⟩ := r
    obtain ⟨ty, hf⟩ := defnVal_of_find hr
    simp only [Env.find?, List.find?_append] at hf
    cases he : es.find? (fun ci => ci.name == c) with
    | some ci =>
      rw [he] at hf
      simp only [Option.some_or, Option.some.injEq] at hf
      exact absurd (by rw [hf]) (hes ci (List.mem_of_find?_eq_some he) v)
    | none =>
      rw [he, Option.none_or] at hf
      simp only [Env.defnVal?, Env.find?, hf]
  have mono : ∀ d, env.contains d = true → Env.contains ⟨es ++ env.consts, nat⟩ d = true := fun d hd => by
    simp only [Env.contains, Env.find?, List.find?_append, Option.isSome_or, Bool.or_eq_true] at hd ⊢
    exact .inr hd
  obtain ⟨rank, hr⟩ := h.ranked
  refine ⟨fun c lps v hc d hd => mono d (h.closed c lps v (key c _ hc) d hd),
    rank, fun c lps v hc d hd hs => hr c lps v (key c _ hc) d hd ?_⟩
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp hs
  rw [key d r hr']; rfl

/-- A new definition over declared constants. -/
theorem grounded_defn {env : Env} (h : Grounded env) (n : Nat) (lps : List Nat) (ty v : Expr) (hn : env.contains n = false)
    (hv : ∀ d ∈ v.consts, env.contains d = true) : Grounded { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts } := by
  have old : ∀ c, c ≠ n → Env.find? { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts } c = env.find? c := fun c hc => by
    simp only [Env.find?, List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm hc)]
  have oldv : ∀ c, c ≠ n → Env.defnVal? { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts } c = env.defnVal? c := fun c hc => by
    simp only [Env.defnVal?, old c hc]
  have new : ∀ {c l e}, Env.defnVal? { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts } c = some (l, e) →
      (c = n ∧ e = v) ∨ (c ≠ n ∧ env.defnVal? c = some (l, e)) := fun {c l e} hc => by
    by_cases hcn : c = n
    · subst hcn
      simp only [Env.defnVal?, Env.find?, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hc
      exact .inl ⟨rfl, hc.2.symm⟩
    · exact .inr ⟨hcn, by rwa [oldv c hcn] at hc⟩
  have ne : ∀ d, env.contains d = true → d ≠ n := fun d hd e => by rw [e, hn] at hd; cases hd
  have mono : ∀ d, env.contains d = true → Env.contains { env with consts := ⟨n, lps, ty, .defn v⟩ :: env.consts } d = true := fun d hd => by
    rw [Env.contains, old d (ne d hd)]; exact hd
  obtain ⟨rank, hr⟩ := h.ranked
  refine ⟨fun c l e hc d hd => ?_, fun x => if x = n then (v.consts.map rank).foldr max 0 + 1 else rank x, fun c l e hc d hd hs => ?_⟩
  · rcases new hc with ⟨rfl, rfl⟩ | ⟨_, hc⟩
    · exact mono d (hv d hd)
    · exact mono d (h.closed c l e hc d hd)
  · have sup : ∀ (l : List Nat) x, x ∈ l → x ≤ l.foldr max 0 := fun l => by
      induction l with
      | nil => intro x hx; cases hx
      | cons y l ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)
    rcases new hc with ⟨rfl, rfl⟩ | ⟨hcn, hc⟩
    · have hd' := ne d (hv d hd)
      simp only [hd', ite_false, ite_true]
      exact Nat.lt_succ_of_le (sup _ _ (List.mem_map_of_mem hd))
    · have hd' := ne d (h.closed c l e hc d hd)
      simp only [hd', hcn, ite_false]
      exact hr c l e hc d hd (by rwa [oldv d hd'] at hs)

theorem synthBlock_no_defn {env : Env} {blk : IndBlock} {cert : IndCert} {es : List ConstInfo}
    (h : synthBlock env blk cert = some es) : ∀ ci ∈ es, ∀ v, ci.kind ≠ .defn v := by
  simp only [synthBlock, Option.map_eq_some_iff] at h
  obtain ⟨a, _, rfl⟩ := h
  intro ci hci v
  simp only [emitBlock, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map] at hci
  obtain ⟨⟨t, j⟩, _, hci⟩ := hci
  rcases hci with (rfl | ⟨⟨c, k⟩, _, rfl⟩) | hrec
  · simp
  · simp
  · simp only [List.not_mem_nil, or_false] at hrec
    subst hrec
    simp

/-- **An admitted declaration keeps an environment grounded.** -/
theorem checkDecl_grounded {env env' : Env} {d : Decl} {c : DeclCert} (hg : Grounded env) (h : checkDecl env d c = some env') :
    Grounded env' := by
  have consts : ∀ {n lps ty v cert u}, checkValue env n lps ty v cert = some u → ∀ x ∈ v.consts, env.contains x = true :=
    fun {n lps ty v cert u} hv x hx => by
      unfold checkValue at hv
      split at hv
      · rename_i hp
        exact List.all_eq_true.1 hp.2.2.2.2 x (List.mem_append_right _ hx)
      · cases hv
  cases d with
  | defn n lps ty v =>
    cases c with
    | val c =>
      simp only [checkDecl] at h
      split at h
      · rename_i u hv
        cases h
        exact grounded_defn hg n lps ty v (checkValue_sound _ _ _ _ _ _ _ hv).2.2.1 (consts hv)
      · cases h
    | ind _ | none => simp [checkDecl] at h
  | thm n lps ty v =>
    obtain ⟨_, _, _, _, rfl⟩ := checkDeclCert_sound env env' _ c h
    exact grounded_append hg [⟨n, lps, ty, .thm v⟩] env.natIds (by simp)
  | induct blk =>
    obtain ⟨ic, es, hs, rfl⟩ := checkDeclCert_sound env env' _ c h
    exact grounded_append hg es env.natIds (synthBlock_no_defn hs)
  | natLits nat z s =>
    obtain ⟨_, rfl⟩ := checkDeclCert_sound env env' _ c h
    exact grounded_append hg [] _ (by simp)

/-! ## An environment from elsewhere -/

def declared (cs : List ConstInfo) (c : Nat) : Bool := cs.any (·.name == c)

/-- Newest first: names are distinct, and a definition mentions constants declared before it. -/
def ordered : List ConstInfo → Bool
  | [] => true
  | ci :: rest => !declared rest ci.name && (match ci.kind with | .defn v => v.consts.all (declared rest) | _ => true) && ordered rest

/-- How many constants were declared by the time `c` was. -/
def place : List ConstInfo → Nat → Nat
  | [], _ => 0
  | ci :: rest, c => if ci.name = c then rest.length + 1 else place rest c

theorem place_le : ∀ (cs : List ConstInfo) (c : Nat), place cs c ≤ cs.length
  | [], _ => Nat.le_refl _
  | ci :: rest, c => by
    unfold place
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (place_le rest c)

theorem ordered_places : ∀ (cs : List ConstInfo), ordered cs = true → ∀ c ci v, cs.find? (fun ci => ci.name == c) = some ci →
    ci.kind = .defn v → ∀ d ∈ v.consts, declared cs d = true ∧ place cs d < place cs c
  | [], _, c, ci, v, h, _, _, _ => by simp at h
  | k :: rest, ho, c, ci, v, h, hk, d, hd => by
    simp only [ordered, Bool.and_eq_true, Bool.not_eq_true'] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    have fresh : ∀ x, declared rest x = true → k.name ≠ x := fun x hx e => by rw [e, hx] at h1; cases h1
    rw [List.find?_cons] at h
    split at h
    · rename_i hn
      cases h
      have hn : k.name = c := by simpa using hn
      rw [hk] at h2
      have hr := List.all_eq_true.1 h2 d hd
      refine ⟨by simp only [declared, List.any_cons, Bool.or_eq_true]; exact .inr hr, ?_⟩
      rw [place, place, ite_eq_right (fresh d hr), ite_eq_left hn]
      exact Nat.lt_succ_of_le (place_le rest d)
    · rename_i hn
      have hn : k.name ≠ c := by simpa using hn
      obtain ⟨i1, i2⟩ := ordered_places rest h3 c ci v h hk d hd
      refine ⟨by simp only [declared, List.any_cons, Bool.or_eq_true]; exact .inr i1, ?_⟩
      rwa [place, place, ite_eq_right (fresh d i1), ite_eq_right hn]

/-- **What the pass over an environment decides.** -/
theorem ordered_grounded {env : Env} (h : ordered env.consts = true) : Grounded env := by
  have key : ∀ c lps v, env.defnVal? c = some (lps, v) → ∀ d ∈ v.consts,
      declared env.consts d = true ∧ place env.consts d < place env.consts c := fun c lps v hc d hd => by
    obtain ⟨ty, hf⟩ := defnVal_of_find hc
    exact ordered_places _ h c _ v hf rfl d hd
  refine ⟨fun c lps v hc d hd => ?_, place env.consts, fun c lps v hc d hd _ => (key c lps v hc d hd).2⟩
  have := (key c lps v hc d hd).1
  simpa [Env.contains, Env.find?, List.find?_isSome, declared] using this

/-! ## A definition of itself -/

/-- `Nat` (1), its successor (2), and the constant 3 defined as its own successor. -/
def loopEnv : Env where
  consts := [⟨3, [], .const 1 [], .defn (.app (.const 2 []) (.const 3 []))⟩,
    ⟨2, [], .forallE (.const 1 []) (.const 1 []), .ctor 1 1 0 1⟩,
    ⟨1, [], .sort (.succ .zero), .induct ⟨0, 0, [2], [1], true, .succ .zero, []⟩⟩]
  natIds := none

/-- **There the kernel's rules equate a number with its successor.** -/
theorem loop_joins : DefEq ⟨loopEnv, []⟩ [] (.const 3 []) (.app (.const 2 []) (.const 3 [])) (.const 1 []) :=
  .delta (lps := []) (v := .app (.const 2 []) (.const 3 [])) rfl rfl
    (.const (T := ⟨loopEnv, []⟩) (Γ := []) (c := 3) (us := []) (ci := loopEnv.consts.head!) rfl rfl rfl)

theorem loop_not_grounded : ¬ Grounded loopEnv := fun h => by
  obtain ⟨rank, hr⟩ := h.ranked
  exact Nat.lt_irrefl _ (hr 3 [] (.app (.const 2 []) (.const 3 [])) rfl 3 (by decide) rfl)

#guard ordered loopEnv.consts == false

#assert_std_axioms Grounded.wf Grounded.no_loop checkDecl_grounded ordered_grounded loop_joins loop_not_grounded

end PanZk.ZkLean.EnvGrounded
