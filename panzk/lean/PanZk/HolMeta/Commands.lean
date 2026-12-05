import PanZk.HolMeta.ConstListRef
import PanZk.HolMeta.MatchRef

/-!
Every article command keeps the interpreter invariant.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-!
## The commands
-/

/-- Pushing what `defineTypeOp` returns. -/
theorem push_typeDef {s s₁ s' : Store} {td : TypeDef} (hi : Inv s)
    (hr : StoreOk s₁ ∧ Ext s s₁ ∧ TypeDefOk s₁ td)
    (h : (do
      push (Obj.tyop td.name td.prov)
      push (Obj.const td.absConst td.absProv)
      push (Obj.const td.repConst td.repProv)
      push (Obj.thm td.absRep)
      push (Obj.thm td.repAbs) : M Unit) s₁ = .ok () s') : Inv s' := by
  obtain ⟨hs₁, e, hprov, habs, hrep, tAR, tRA⟩ := hr
  have hi₁ := inv_ext hi hs₁ e
  obtain ⟨_, s₂, hp₁, k⟩ := bind_ok h
  obtain ⟨hi₂, g₂⟩ := push_inv (o := .tyop td.name td.prov) hi₁ hprov hp₁
  obtain ⟨_, s₃, hp₂, k⟩ := bind_ok k
  obtain ⟨hi₃, g₃⟩ := push_inv (o := .const td.absConst td.absProv) hi₂
    (CProvOk.grow g₂ habs) hp₂
  obtain ⟨_, s₄, hp₃, k⟩ := bind_ok k
  obtain ⟨hi₄, g₄⟩ := push_inv (o := .const td.repConst td.repProv) hi₃
    (CProvOk.grow (g₂.trans g₃) hrep) hp₃
  obtain ⟨_, s₅, hp₄, k⟩ := bind_ok k
  obtain ⟨hi₅, g₅⟩ := push_inv (o := .thm td.absRep) hi₄
    (tAR.grow ((g₂.trans g₃).trans g₄)) hp₄
  exact (push_inv (o := .thm td.repAbs) hi₅ (tRA.grow (((g₂.trans g₃).trans g₄).trans g₅)) k).1

/-- Every command keeps the invariant. -/
theorem runCmd_inv {cmd : String} {s s' : Store} (hi : Inv s)
    (h : runCmd cmd s = .ok () s') : Inv s' := by
  unfold runCmd at h
  split at h
  · -- absTerm
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_tm hi h
    obtain ⟨⟨n, ty⟩, s₂, hi₂, g₂, hty, k₂⟩ := pop_var hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₃, e₃, hrin, _, _⟩ := mkAbsVar_rel hi₂.ok hty (hb.grow g₂) hr
    exact (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃) hrin kp).1
  · -- absThm
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨⟨n, ty⟩, s₂, hi₂, g₂, hty, k₂⟩ := pop_var hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleAbs_rel hi₂.ok hi₂.normal hty (hth.grow g₂) hr) kp
  · -- appTerm
    obtain ⟨a, s₁, hi₁, g₁, ha, k₁⟩ := pop_tm hi h
    obtain ⟨f, s₂, hi₂, g₂, hf, k₂⟩ := pop_tm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    have ha₂ := ha.grow g₂
    obtain ⟨hs₃, e₃, hri, cod, hcod, hrk⟩ := mkApp_rel hi₂.ok hf.1 ha₂.1 hr
    exact (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃)
      ⟨hri, wt_app_of hf.2 ha₂.2 hcod hrk⟩ kp).1
  · -- appThm
    obtain ⟨a, s₁, hi₁, g₁, ha, k₁⟩ := pop_thm hi h
    obtain ⟨f, s₂, hi₂, g₂, hf, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleApp_rel hi₂.ok hi₂.normal hf (ha.grow g₂) hr) kp
  · -- assume
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleAssume_rel hi₁.ok ht hr) kp
  · -- axiom
    obtain ⟨c, s₁, hi₁, g₁, hc', k₁⟩ := pop_tm hi h
    obtain ⟨hs, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨ts, s₃, hloop, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hts⟩ := collectTms hobj hloop
    subst hse
    obtain ⟨th, s₄, hr, kp⟩ := bind_ok k₃
    exact push_thm hi₂ (ruleAxiom_rel hi₂.ok hts (hc'.grow g₂) hr) kp
  · -- betaConv
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleBeta_rel hi₁.ok ht hr) kp
  · -- cons
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_obj hi h
    obtain ⟨hd, s₂, hi₂, g₂, hh, k₂⟩ := pop_obj hi₁ k₁
    have ht₂ := ObjOk.grow g₂ ht
    cases t <;> first
      | exact (throw_ok k₂).elim
      | exact (push_inv (o := .cons hd _) hi₂ ⟨hh, ht₂⟩ k₂).1
  · -- const
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    exact (push_inv (o := .const n .undef) hi₁ trivial k₁).1
  · -- constTerm
    obtain ⟨ty, s₁, hi₁, g₁, hty, k₁⟩ := pop_ty hi h
    obtain ⟨⟨n, prov⟩, s₂, hi₂, g₂, hprov, k₂⟩ := pop_const hi₁ k₁
    try dsimp only at k₂
    obtain ⟨st, s₂', hget, k₂⟩ := bind_ok k₂
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₂
    obtain ⟨hck, k₂⟩ := ite_throw_ok k₂
    have hok : constTypeOk n prov ty = true := by
      simpa [hi₂.normal.2.2.2] using hck
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₃, e₃, hri, hrk⟩ := internTm_rel hi₂.ok (kind := .const n prov ty)
      ⟨hprov, g₂.ty _ hty, instE_of_constTypeOk hi₂.ok hprov (g₂.ty _ hty) hok⟩ hr
    refine (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃) ⟨hri, ?_⟩ kp).1
    rw [eraseTm_kind hrk, typeOf_const hrk]
    exact ⟨Wt.const [] _ _ _ 0⟩
  · -- deductAntisym
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleDeduct_rel hi₂.ok ha (hb.grow g₂) hr) kp
  · -- def
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨o, s₂, hpeek, k₂⟩ := bind_ok k₁
    obtain ⟨hs₂, hmem⟩ := peek_rel hpeek
    subst hs₂
    cases k₂
    refine inv_setDict hi₁ _ ?_
    intro j o' hg
    rw [Std.HashMap.get?_insert] at hg
    split at hg
    · cases hg
      exact hi₁.stack _ hmem
    · exact hi₁.dict j o' hg
  · -- defineConst
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨n, s₂, hi₂, g₂, k₂⟩ := pop_name hi₁ k₁
    obtain ⟨⟨prov, th, tag⟩, s₃, hr, k₃⟩ := bind_ok k₂
    have ht₂ := ht.grow g₂
    obtain ⟨hs₃, e₃, hprov, hwf, hth⟩ := ruleDefineConst_rel hi₂.ok ht₂ hr
    dsimp only at k₃ hprov hth
    subst hprov
    obtain ⟨u, s₄, hp₁, hp₂⟩ := bind_ok k₃
    obtain ⟨hi₄, g₄⟩ := push_inv (o := .const n (.def t)) (inv_ext hi₂ hs₃ e₃)
      ⟨e₃.tm _ ht₂.1, hwf⟩ hp₁
    exact (push_inv (o := .thm th) hi₄ (hth.grow g₄) hp₂).1
  · -- defineConstList
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨items, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨nvs, s₃, hloop, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hnvs⟩ := forIn_inv
      (fun ps : List (OTName × OTName × HolType) => ∀ p, p ∈ ps → tyImage s₂ p.2.2) _ s₂ items
      (by
        intro x b r s' hxm hb hx
        obtain ⟨⟨nv, vv⟩, s₄, hdp, kx⟩ := bind_ok hx
        obtain ⟨hse, hab⟩ := destPair_rel hdp
        try dsimp only at kx
        obtain ⟨nm, s₅, hen, kx₂⟩ := bind_ok kx
        obtain ⟨hse₂, _⟩ := expectName_rel hen
        obtain ⟨⟨vn, vt⟩, s₆, hev, kx₃⟩ := bind_ok kx₂
        obtain ⟨hse₃, hvv⟩ := expectVar_rel hev
        obtain ⟨hp, hs'⟩ := pure_ok kx₃
        refine ⟨by rw [← hs', ← hse₃, ← hse₂, ← hse], _, hp.symm, ?_⟩
        intro q hq
        cases List.mem_append.mp hq with
        | inl h' => exact hb q h'
        | inr h' =>
          simp only [List.mem_singleton] at h'
          subst h' hvv
          exact (hab (hobj x hxm)).2) [] nvs s₃ (fun _ h => by cases h) hloop
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₃
    obtain ⟨⟨cs, th2⟩, s₄, hr, k₄⟩ := bind_ok k₃
    obtain ⟨hs₄, e₄, hcs, hth2⟩ :=
      ruleDefineConstList_rel hi₂.ok hi₂.normal hnvs (hth.grow g₂) hr
    have hi₄ := inv_ext hi₂ hs₄ e₄
    try dsimp only at k₄ hcs hth2
    obtain ⟨o, s₅, hloop₂, k₅⟩ := bind_ok k₄
    obtain ⟨hse, ho⟩ := forIn_inv (fun o : Obj => ObjOk s₄ o) _ s₄ cs.reverse (by
      intro c b r s' hcm hb hx
      obtain ⟨hp, hs'⟩ := pure_ok hx
      exact ⟨hs'.symm, _, hp.symm, ⟨hcs c (List.mem_reverse.mp hcm), hb⟩⟩)
      Obj.nil o s₅ trivial hloop₂
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₅
    obtain ⟨_, s₆, hp₁, hp₂⟩ := bind_ok k₅
    obtain ⟨hi₆, g₆⟩ := push_inv hi₄ ho hp₁
    exact (push_inv (o := .thm th2) hi₆ (hth2.grow g₆) hp₂).1
  · -- defineTypeOp
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨vs, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨rep, s₃, hi₃, g₃, k₃⟩ := pop_name hi₂ k₂
    obtain ⟨ab, s₄, hi₄, g₄, k₄⟩ := pop_name hi₃ k₃
    obtain ⟨nm, s₅, hi₅, g₅, k₅⟩ := pop_name hi₄ k₄
    have hth₅ := hth.grow ((g₂.trans g₃).trans (g₄.trans g₅))
    try dsimp only at k₅
    obtain ⟨tyvars, s₆, hloop, k₆⟩ := bind_ok k₅
    obtain ⟨hse, _⟩ := forIn_inv (fun _ : List String => True) _ s₅ vs (by
      intro x b r s' _ _ hx
      obtain ⟨xn, s₇, hen, kx⟩ := bind_ok hx
      obtain ⟨hse, _⟩ := expectName_rel hen
      obtain ⟨_, kx'⟩ := ite_throw_ok kx
      obtain ⟨hp, hs'⟩ := pure_ok kx'
      exact ⟨by rw [← hs', ← hse], _, hp.symm, trivial⟩) [] tyvars s₆ trivial hloop
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₆
    obtain ⟨st, s₇, hget, k₇⟩ := bind_ok k₆
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₇
    try dsimp only at k₇
    by_cases hv : s₅.version ≥ 6
    · rw [if_pos hv] at k₇
      obtain ⟨td, s₈, hr, kp⟩ := bind_ok k₇
      exact push_typeDef hi₅ (ruleDefineTypeOp_rel hi₅.ok hth₅ hr) kp
    · rw [if_neg hv] at k₇
      obtain ⟨td, s₈, hr, kp⟩ := bind_ok k₇
      exact push_typeDef hi₅ (ruleDefineTypeOpLegacy_rel hi₅.ok hi₅.normal hth₅ hr) kp
  · -- eqMp
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleEqMp_rel hi₂.ok hi₂.normal ha (hb.grow g₂) hr) kp
  · -- hdTl
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    cases o <;> first
      | exact (throw_ok k₁).elim
      | (obtain ⟨u, s₂, hp₁, hp₂⟩ := bind_ok k₁
         obtain ⟨hi₂, g₂⟩ := push_inv hi₁ ho.1 hp₁
         exact (push_inv hi₂ (ObjOk.grow g₂ ho.2) hp₂).1)
  · -- nil
    exact (push_inv (o := .nil) hi trivial h).1
  · -- opType
    obtain ⟨ls, s₁, hi₁, g₁, hobj, k₁⟩ := pop_list hi h
    obtain ⟨⟨n, prov⟩, s₂, hi₂, g₂, hprov, k₂⟩ := pop_tyop hi₁ k₁
    try dsimp only at k₂
    obtain ⟨args, s₃, hloop, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hargs⟩ := collectTys (fun x hx => ObjOk.grow g₂ (hobj x hx)) hloop
    subst hse
    obtain ⟨r, s₄, hr, kp⟩ := bind_ok k₃
    obtain ⟨hs₄, e₄, hri, _⟩ := internTy_rel hi₂.ok (kind := .op n prov args)
      ⟨hprov, hargs⟩ hr
    exact (push_inv (o := .ty r) (inv_ext hi₂ hs₄ e₄) hri kp).1
  · -- pop
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    obtain ⟨_, hs⟩ := pure_ok k₁
    exact hs ▸ hi₁
  · -- pragma
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    obtain ⟨_, hs⟩ := pure_ok k₁
    exact hs ▸ hi₁
  · -- proveHyp
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleProveHyp_rel hi₂.ok hi₂.normal ha (hb.grow g₂) hr) kp
  · -- ref
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨st, s₂, hget, k₂⟩ := bind_ok k₁
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₂
    cases hd : s₁.dict.get? i with
    | none =>
      rw [hd] at k₂
      exact (throw_ok k₂).elim
    | some o =>
      rw [hd] at k₂
      exact (push_inv hi₁ (hi₁.dict i o hd) k₂).1
  · -- refl
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleRefl_rel hi₁.ok ht hr) kp
  · -- remove
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨st, s₂, hget, k₂⟩ := bind_ok k₁
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₂
    cases hd : s₁.dict.get? i with
    | none =>
      rw [hd] at k₂
      exact (throw_ok k₂).elim
    | some o =>
      rw [hd] at k₂
      obtain ⟨u, s₃, hmod, kp⟩ := bind_ok k₂
      cases hmod
      have hi₃ := inv_setDict hi₁ (s₁.dict.erase i) (fun j o' hg => by
        rw [Std.HashMap.get?_erase] at hg
        split at hg
        · cases hg
        · exact hi₁.dict j o' hg)
      have g : Grow s₁ { s₁ with dict := s₁.dict.erase i } := ⟨fun _ h => h, fun _ h => h⟩
      exact (push_inv hi₃ (ObjOk.grow g (hi₁.dict i o hd)) kp).1
  · -- subst
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨o, s₂, hi₂, g₂, ho, k₂⟩ := pop_obj hi₁ k₁
    obtain ⟨⟨tyL, tmL⟩, s₃, hdp, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hpair⟩ := destPair_rel hdp
    subst hse
    obtain ⟨hoL, hoM⟩ := hpair ho
    try dsimp only at k₃
    obtain ⟨lty, s₄, hrl, k₄⟩ := bind_ok k₃
    obtain ⟨hse, hlty⟩ := readList_rel hrl
    subst hse
    obtain ⟨tyPairs, s₅, hloop₁, k₅⟩ := bind_ok k₄
    obtain ⟨hse, htys⟩ := forIn_inv
      (fun ps : List (String × HolType) => ∀ p, p ∈ ps → tyImage s₂ p.2) _ s₂ lty (by
        intro x b r s' hxm hb hx
        obtain ⟨⟨a, b'⟩, s₆, hdp', kx⟩ := bind_ok hx
        obtain ⟨hse, hab⟩ := destPair_rel hdp'
        dsimp only at kx
        obtain ⟨nm, s₇, hen, kx₂⟩ := bind_ok kx
        obtain ⟨hse₂, hnm⟩ := expectName_rel hen
        obtain ⟨ty, s₈, het, kx₃⟩ := bind_ok kx₂
        obtain ⟨hse₃, hty⟩ := expectTy_rel het
        obtain ⟨_, kx₄⟩ := ite_throw_ok kx₃
        obtain ⟨hp, hs'⟩ := pure_ok kx₄
        refine ⟨by rw [← hs', ← hse₃, ← hse₂, ← hse], _, hp.symm, ?_⟩
        intro q hq
        cases List.mem_append.mp hq with
        | inl h' => exact hb q h'
        | inr h' =>
          simp only [List.mem_singleton] at h'
          subst h' hty
          exact (hab (hlty hoL x hxm)).2) [] tyPairs s₅ (fun _ h => by cases h) hloop₁
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₅
    obtain ⟨ltm, s₆, hrl₂, k₆⟩ := bind_ok k₅
    obtain ⟨hse, hltm⟩ := readList_rel hrl₂
    subst hse
    obtain ⟨tmPairs, s₇, hloop₂, k₇⟩ := bind_ok k₆
    obtain ⟨hse, htms⟩ := forIn_inv
      (fun ps : List ((OTName × HolType) × Term) => ∀ p, p ∈ ps → TmIn s₂ [] p.2) _ s₂ ltm (by
        intro x b r s' hxm hb hx
        obtain ⟨⟨a, b'⟩, s₈, hdp', kx⟩ := bind_ok hx
        obtain ⟨hse, hab⟩ := destPair_rel hdp'
        dsimp only at kx
        obtain ⟨⟨vn, vt⟩, s₉, hev, kx₂⟩ := bind_ok kx
        obtain ⟨hse₂, _⟩ := expectVar_rel hev
        dsimp only at kx₂
        obtain ⟨tm, s₁₀, het, kx₃⟩ := bind_ok kx₂
        obtain ⟨hse₃, htm⟩ := expectTm_rel het
        obtain ⟨hp, hs'⟩ := pure_ok kx₃
        refine ⟨by rw [← hs', ← hse₃, ← hse₂, ← hse], _, hp.symm, ?_⟩
        intro q hq
        cases List.mem_append.mp hq with
        | inl h' => exact hb q h'
        | inr h' =>
          simp only [List.mem_singleton] at h'
          subst h' htm
          exact (hab (hltm hoM x hxm)).2) [] tmPairs s₇ (fun _ h => by cases h) hloop₂
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₇
    obtain ⟨r, s₈, hr, kp⟩ := bind_ok k₇
    exact push_thm hi₂ (ruleSubst_rel hi₂.ok htys htms (hth.grow g₂) hr) kp
  · -- sym
    obtain ⟨st, s₁, hget, k₁⟩ := bind_ok h
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₁
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨th, s₂, hi₂, g₂, hth, k₃⟩ := pop_thm hi k₂
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₃
    exact push_thm hi₂ (ruleSym_rel hi₂.ok hi₂.normal hth hr) kp
  · -- thm
    obtain ⟨c, s₁, hi₁, g₁, hc', k₁⟩ := pop_tm hi h
    obtain ⟨hs, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨p, s₃, hi₃, g₃, hp, k₃⟩ := pop_thm hi₂ k₂
    obtain ⟨ts, s₄, hloop, k₄⟩ := bind_ok k₃
    obtain ⟨hse, hts⟩ := collectTms (fun x hx => ObjOk.grow g₃ (hobj x hx)) hloop
    subst hse
    obtain ⟨declared, s₅, hsort, k₅⟩ := bind_ok k₄
    obtain ⟨hse, hdecl⟩ := sortUnique_rel hsort
    subst hse
    try dsimp only at k₅
    obtain ⟨hchk, k₆⟩ := ite_throw_ok k₅
    obtain ⟨b, s₆, hb, k₇⟩ := bind_ok k₆
    obtain ⟨hs₆, e₆, _, _⟩ := internTy_rel hi₃.ok (kind := .op boolName .undef [])
      ⟨trivial, fun _ ha => by cases ha⟩ hb
    have hi₆ := inv_ext hi₃ hs₆ e₆
    obtain ⟨u, s₇, hloop₂, k₈⟩ := bind_ok k₇
    obtain ⟨hse, _⟩ := forIn_check (fun _ : Term => True) _ s₆ (by
      intro x r s' hx
      by_cases hbad : (x.typeOf.id != b.id) = true
      · rw [if_pos hbad] at hx
        obtain ⟨_, _, hthrow, _⟩ := bind_ok hx
        exact (throw_ok hthrow).elim
      · rw [if_neg hbad] at hx
        obtain ⟨hp', hs'⟩ := pure_ok hx
        exact ⟨hs'.symm, hp'.symm, trivial⟩) declared u s₇ hloop₂
    subst hse
    try dsimp only at k₈
    obtain ⟨_, k₉⟩ := ite_throw_ok k₈
    cases k₉
    have hsame : sameHyps declared p.hyps = true ∧ c.id = p.concl.id := by simpa using hchk
    have hd : declared = p.hyps := sameHyps_eq hi₃.ok declared p.hyps
      (fun x hx => (hts x (hdecl x hx)).1) hp.hyps hsame.1
    have hcc : c = p.concl :=
      hi₃.ok.inv.tmUniq _ _ (hc'.grow (g₂.trans g₃)).1 hp.concl hsame.2
    subst hd hcc
    exact inv_export hi₆ _ (ThmOk.mono e₆ (by cases p; exact hp))
  · -- trans
    obtain ⟨st, s₁, hget, k₁⟩ := bind_ok h
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₁
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨b, s₂, hi₂, g₂, hb, k₃⟩ := pop_thm hi k₂
    obtain ⟨a, s₃, hi₃, g₃, ha, k₄⟩ := pop_thm hi₂ k₃
    obtain ⟨r, s₄, hr, kp⟩ := bind_ok k₄
    exact push_thm hi₃ (ruleTrans_rel hi₃.ok hi₃.normal ha (hb.grow g₃) hr) kp
  · -- typeOp
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    exact (push_inv (o := .tyop n .undef) hi₁ trivial k₁).1
  · -- var
    obtain ⟨ty, s₁, hi₁, g₁, hty, k₁⟩ := pop_ty hi h
    obtain ⟨n, s₂, hi₂, g₂, k₂⟩ := pop_name hi₁ k₁
    exact (push_inv (o := .var n ty) hi₂ (g₂.ty _ hty) k₂).1
  · -- varTerm
    obtain ⟨⟨n, ty⟩, s₁, hi₁, g₁, hty, k₁⟩ := pop_var hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    obtain ⟨hs₂, e₂, hri, hrk⟩ := internTm_rel hi₁.ok (kind := .fvar n ty) hty hr
    refine (push_inv (o := .tm r) (inv_ext hi₁ hs₂ e₂) ⟨hri, ?_⟩ kp).1
    rw [eraseTm_kind hrk, typeOf_fvar hrk]
    exact ⟨Wt.fvar [] _ _ 0⟩
  · -- varType
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₂, e₂, hri, _⟩ := internTy_rel hi₁.ok (kind := .var (n.comps.head?.getD ""))
      trivial hr
    exact (push_inv (o := .ty r) (inv_ext hi₁ hs₂ e₂) hri kp).1
  · -- version
    exact (throw_ok h).elim
  · -- unknown command
    exact (throw_ok h).elim

end PanZk.HolMeta
