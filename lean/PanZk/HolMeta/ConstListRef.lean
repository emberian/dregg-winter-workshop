import PanZk.HolMeta.TypeOpRef

/-!
`defineConstList`: it defines one constant per listed variable, substitutes
the constants for the variables, and discharges the hypotheses with the
defining equations. Each step is a rule already shown to return derivable
sequents.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-- Every right-hand side is interned, closed and well typed, at the type its
key records. -/
def VmOk (s : Store) (vm : HashMap TmVarKey Term) : Prop :=
  ∀ key rep, vm.get? key = some rep → TmIn s [] rep ∧ rep.typeOf.id = key.ty

theorem ruleDefineConstList_rel {s s' : Store} {nvs : List (OTName × OTName × HolType)}
    {th : Thm} {res : List (OTName × CProv) × Thm} (hs : StoreOk s) (hn : Normal s)
    (hnv : ∀ x, x ∈ nvs → tyImage s x.2.2) (t₁ : ThmOk s th)
    (h : ruleDefineConstList nvs th s = .ok res s') :
    StoreOk s' ∧ Ext s s' ∧ (∀ c, c ∈ res.1 → CProvOk s' c.2) ∧ ThmOk s' res.2 := by
  unfold ruleDefineConstList at h
  obtain ⟨vm, s₁, hl₁, k₁⟩ := bind_ok h
  clear h
  obtain ⟨_, hbh⟩ := thmOk_isBool t₁
  obtain ⟨hse, hvm⟩ := forIn_inv (fun vm : HashMap TmVarKey Term => VmOk s vm) _ s th.hyps
    (by
      intro x b r s' hxm hb hx
      obtain ⟨⟨l, r'⟩, s₂, hd, k⟩ := bind_ok hx
      obtain ⟨w⟩ := hbh x hxm
      obtain ⟨hse, hli, hri, hlr, hsh⟩ := destEq_rel hs (t₁.hyps x hxm) hn.2.2.1 w hd
      obtain ⟨_, _, ⟨wr⟩⟩ := wt_semEq_inv (hsh ▸ w)
      have hrin : TmIn s [] r' := ⟨hri, ⟨hlr ▸ wr⟩⟩
      try dsimp only at k
      cases hlk : l.kind with
      | fvar n ty =>
        rw [hlk] at k
        try dsimp only at k
        obtain ⟨_, k'⟩ := ite_throw_ok k
        obtain ⟨hp, hs'⟩ := pure_ok k'
        refine ⟨by rw [← hs', ← hse], _, hp.symm, ?_⟩
        intro key rep hg
        rw [HashMap.get?_insert] at hg
        split at hg
        · rename_i hkey
          cases hg
          have hkey' : (⟨n, ty.id⟩ : TmVarKey) = key := eq_of_beq hkey
          subst hkey'
          refine ⟨hrin, ?_⟩
          show r'.typeOf.id = ty.id
          rw [← hlr, typeOf_fvar hlk]
        · exact hb key rep hg
      | const _ _ _ =>
        rw [hlk] at k
        obtain ⟨_, _, ht, _⟩ := bind_ok k
        exact (throw_ok ht).elim
      | bvar _ _ =>
        rw [hlk] at k
        obtain ⟨_, _, ht, _⟩ := bind_ok k
        exact (throw_ok ht).elim
      | app _ _ _ =>
        rw [hlk] at k
        obtain ⟨_, _, ht, _⟩ := bind_ok k
        exact (throw_ok ht).elim
      | abs _ _ _ =>
        rw [hlk] at k
        obtain ⟨_, _, ht, _⟩ := bind_ok k
        exact (throw_ok ht).elim)
    ∅ vm s₁ (fun key rep hg => by simp at hg) hl₁
  have hse' := hse.symm
  subst hse'
  clear hl₁
  try dsimp only at k₁
  obtain ⟨_, k₂⟩ := ite_throw_ok k₁
  clear k₁
  try dsimp only at k₂
  obtain ⟨st, s₂, hl₂, k₃⟩ := bind_ok k₂
  clear k₂
  have hJ := forIn_prefix
    (fun (_ : List (OTName × OTName × HolType))
        (b : HashMap TmVarKey Term × List ((OTName × HolType) × Term) × List Thm ×
          List (OTName × CProv)) (s₁ : Store) =>
      StoreOk s₁ ∧ Ext s s₁ ∧ VmOk s₁ b.1 ∧ (∀ p, p ∈ b.2.1 → TmIn s₁ [] p.2) ∧
        (∀ d, d ∈ b.2.2.1 → ThmOk s₁ d) ∧ (∀ c, c ∈ b.2.2.2 → CProvOk s₁ c.2))
    _ nvs [] (by
      intro x b s₁ r s₃ pre' hxm hJ hx
      obtain ⟨vm, smap, defThms, consts⟩ := b
      obtain ⟨name, vname, vty⟩ := x
      obtain ⟨hs₁, e₁, hvm₁, hsm₁, hdt₁, hc₁⟩ := hJ
      dsimp only at hx hvm₁ hsm₁ hdt₁ hc₁
      cases hg : vm.get? ⟨vname, vty.id⟩ with
      | none =>
        rw [hg] at hx
        obtain ⟨_, _, ht, _⟩ := bind_ok hx
        exact (throw_ok ht).elim
      | some rhs =>
        rw [hg] at hx
        try dsimp only at hx
        obtain ⟨⟨prov, dth, tag⟩, s₄, hdc, k⟩ := bind_ok hx
        have hrhs := (hvm₁ _ _ hg).1
        have hrty : rhs.typeOf = vty := hs₁.inv.tyUniq _ _ (typeOf_image hs₁ hrhs.1)
          ((e₁).ty _ (hnv _ hxm)) (hvm₁ _ _ hg).2
        obtain ⟨hs₄, e₄, hprov, hwf, hdth⟩ := ruleDefineConst_rel hs₁ hrhs hdc
        dsimp only at k hprov hdth
        subst hprov
        obtain ⟨cTm, s₅, hct, kp⟩ := bind_ok k
        obtain ⟨hs₅, e₅, hcIn, _⟩ := mkConst_rel hs₄ (prov := .def rhs) ⟨e₄.tm _ hrhs.1, hwf⟩
          ((e₁.trans e₄).ty _ (hnv _ hxm)) (hrty ▸ instE_def _ _) hct
        obtain ⟨hp, hse⟩ := pure_ok kp
        subst hse
        have e₁₅ := e₄.trans e₅
        refine ⟨_, hp.symm, hs₅, e₁.trans e₁₅, ?_, ?_, ?_, ?_⟩
        · intro key rep hg'
          rw [HashMap.get?_erase] at hg'
          split at hg'
          · cases hg'
          · exact ⟨(hvm₁ key rep hg').1.mono e₁₅, (hvm₁ key rep hg').2⟩
        · intro q hq
          cases List.mem_append.mp hq with
          | inl h' => exact (hsm₁ q h').mono e₁₅
          | inr h' =>
            simp only [List.mem_singleton] at h'
            subst h'
            exact hcIn
        · intro d hd
          cases List.mem_append.mp hd with
          | inl h' => exact (hdt₁ d h').mono e₁₅
          | inr h' =>
            simp only [List.mem_singleton] at h'
            subst h'
            exact hdth.mono e₅
        · intro c hc
          cases List.mem_append.mp hc with
          | inl h' => exact CProvOk.mono e₁₅ (hc₁ c h')
          | inr h' =>
            simp only [List.mem_singleton] at h'
            subst h'
            exact ⟨e₁₅.tm _ hrhs.1, hwf⟩)
    (vm, [], [], []) st s s₂
    ⟨hs, Ext.refl s, hvm, fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩ hl₂
  clear hl₂
  obtain ⟨vm', smap, defThms, consts⟩ := st
  obtain ⟨hs₂, e₂, _, hsm, hdt, hcs⟩ := hJ
  dsimp only at k₃ hsm hdt hcs
  obtain ⟨_, k₄⟩ := ite_throw_ok k₃
  clear k₃
  obtain ⟨cur, s₃, hsub, k₅⟩ := bind_ok k₄
  clear k₄
  obtain ⟨hs₃, e₃, tcur⟩ := ruleSubst_rel hs₂ (fun _ hp => by cases hp) hsm (t₁.mono e₂) hsub
  obtain ⟨cur', s₄, hl₃, k₆⟩ := bind_ok k₅
  clear k₅
  have hJ₃ := forIn_prefix
    (fun (_ : List Thm) (cur : Thm) (s₁ : Store) => StoreOk s₁ ∧ Ext s₃ s₁ ∧ ThmOk s₁ cur)
    _ defThms [] (by
      intro d b s₁ r s₅ pre' hdm hJ hx
      obtain ⟨hs₁, e₁, tb⟩ := hJ
      obtain ⟨c, s₆, hph, kp⟩ := bind_ok hx
      obtain ⟨hp, hse⟩ := pure_ok kp
      subst hse
      obtain ⟨hs₆, e₆, tc⟩ := ruleProveHyp_rel hs₁ (hn.mono ((e₂.trans e₃).trans e₁))
        ((hdt d hdm).mono (e₃.trans e₁)) tb hph
      exact ⟨_, hp.symm, hs₆, e₁.trans e₆, tc⟩)
    cur cur' s₃ s₄ ⟨hs₃, Ext.refl s₃, tcur⟩ hl₃
  obtain ⟨hs₄, e₄, tcur'⟩ := hJ₃
  obtain ⟨hp, hse⟩ := pure_ok k₆
  subst hp hse
  exact ⟨hs₄, (e₂.trans e₃).trans e₄,
    fun c hc => CProvOk.mono (e₃.trans e₄) (hcs c hc), tcur'⟩

end PanZk.HolMeta
