import PanZk.HolMeta.TyVarsRef

/-!
`axiom` and `defineConst`: each returns the sequent it records. An axiom's
theorem is derivable from that axiom, and a constant definition's theorem is
the defining equation, which the theorem lists as a definition.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

theorem throw_ok {α : Type} {e : String} {s s' : Store} {a : α}
    (h : (throw e : M α) s = .ok a s') : False := by
  cases h

/-- A loop that updates an accumulator and leaves the state alone. -/
theorem forIn_inv {α β : Type} (I : β → Prop) (f : α → β → M (ForInStep β)) (s : Store) :
    ∀ (xs : List α),
    (∀ x b r s', x ∈ xs → I b → f x b s = .ok r s' → s' = s ∧ ∃ b', r = .yield b' ∧ I b') →
    ∀ (b b' : β) (s' : Store), I b → forIn xs b f s = .ok b' s' → s' = s ∧ I b' := by
  intro xs
  induction xs with
  | nil =>
    intro _ b b' s' hb h
    simp only [List.forIn_nil] at h
    obtain ⟨hp, hs⟩ := pure_ok h
    exact ⟨hs.symm, hp ▸ hb⟩
  | cons x xs ih =>
    intro hf b b' s' hb h
    simp only [List.forIn_cons] at h
    obtain ⟨r, s₁, hx, k⟩ := bind_ok h
    obtain ⟨rfl, b₁, rfl, hb₁⟩ := hf x b r s₁ List.mem_cons_self hb hx
    exact ih (fun y b r s' hy => hf y b r s' (List.mem_cons_of_mem _ hy)) b₁ b' s' hb₁ k

theorem hypsBool_mem {b : HolType} : {hs : List Term} → hypsBool b hs = true →
    ∀ h, h ∈ hs → h.typeOf.id = b.id
  | [], _, _, hm => by cases hm
  | x :: xs, hb, h, hm => by
    simp only [hypsBool, Bool.and_eq_true, beq_iff_eq] at hb
    cases hm with
    | head => exact hb.1
    | tail _ hm => exact hypsBool_mem hb.2 h hm

/-- `mkThm` succeeds only on a boolean conclusion and boolean hypotheses. -/
theorem mkThm_bool {s s' : Store} {hyps : List Term} {concl : Term} {axs : List Ax}
    {defs : List DefTag} {th : Thm} (hs : StoreOk s) (hc : tmImage s concl)
    (hh : ∀ h, h ∈ hyps → tmImage s h) (h : mkThm hyps concl axs defs s = .ok th s') :
    eraseTy concl.typeOf = boolAt 0 ∧
      ∀ x, x ∈ normalizeHyps hyps → eraseTy x.typeOf = boolAt 0 := by
  unfold mkThm at h
  split at h
  · cases h
  · rename_i b s₁ hb
    obtain ⟨hs₁, e₁, hbi, hbk⟩ := internTy_rel hs (kind := .op boolName .undef [])
      ⟨trivial, fun _ ha => by cases ha⟩ hb
    split at h
    · cases h
    · rename_i hcb
      dsimp only at h
      split at h
      · cases h
      · rename_i hhb
        refine ⟨?_, ?_⟩
        · rw [hs₁.inv.tyUniq _ _ (e₁.ty _ (typeOf_image hs hc)) hbi (by simpa using hcb),
            eraseTy_bool_kind hbk]
        · intro x hx
          have hxi : tmImage s x := hh x ((normalizeHyps_mem hs hh x).mp hx)
          rw [hs₁.inv.tyUniq _ _ (e₁.ty _ (typeOf_image hs hxi)) hbi
            (hypsBool_mem (by simpa using hhb) x hx), eraseTy_bool_kind hbk]

theorem ruleAxiom_rel {s s' : Store} {hs' : List Term} {concl : Term} {th : Thm}
    (hs : StoreOk s) (hh : ∀ h, h ∈ hs' → TmIn s [] h) (hc : TmIn s [] concl)
    (h : ruleAxiom hs' concl s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleAxiom sortUnique at h
  obtain ⟨hyps, s₁, hsort, k₁⟩ := bind_ok h
  clear h
  obtain ⟨acc, s₂, hloop, k₂⟩ := bind_ok hsort
  obtain ⟨hse, hacc⟩ := forIn_inv (fun acc : List Term => ∀ z, z ∈ acc → z ∈ hs') _ s hs' (by
    intro x b r s' hxm hb hx
    by_cases hany : (b.any fun y => y.id == x.id) = true
    · rw [if_pos hany] at hx
      obtain ⟨_, _, ht, _⟩ := bind_ok hx
      exact (throw_ok ht).elim
    · rw [if_neg hany] at hx
      obtain ⟨hp, hs'⟩ := pure_ok hx
      refine ⟨hs'.symm, _, hp.symm, ?_⟩
      intro z hz
      cases mem_insertHyp hz with
      | inl h' => exact h' ▸ hxm
      | inr h' => exact hb z h') [] acc s₂ (fun _ h => by cases h) hloop
  have hse' := hse.symm
  subst hse'
  obtain ⟨hp, hs₁e⟩ := pure_ok k₂
  subst hp hs₁e
  obtain ⟨th₀, s₃, hmk, k₃⟩ := bind_ok k₁
  clear k₁
  have hhi : ∀ x, x ∈ acc → tmImage s x := fun x hx => (hh x (hacc x hx)).1
  obtain ⟨hcb, hhb⟩ := mkThm_bool hs hc.1 hhi hmk
  obtain ⟨hs₃, e₃, rfl⟩ := mkThm_rel hs hmk
  obtain ⟨hp, hs₃e⟩ := pure_ok k₃
  subst hp hs₃e
  have hnm : ∀ x, x ∈ normalizeHyps acc → x ∈ hs' :=
    fun x hx => hacc x ((normalizeHyps_mem hs hhi x).mp hx)
  have hbc : IsBool (eraseTm concl) := by
    obtain ⟨w⟩ := hc.2
    exact ⟨hcb ▸ w⟩
  have hbh : ∀ e, e ∈ (normalizeHyps acc).map eraseTm → IsBool e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨w⟩ := (hh x (hnm x hx)).2
    exact ⟨hhb x hx ▸ w⟩
  refine ⟨hs₃, e₃, ⟨fun x hx => e₃.tm _ (hh x (hnm x hx)).1, e₃.tm _ hc.1, ?_,
    fun _ hd => (by cases hd), ?_, fun _ hd => (by cases hd)⟩⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨e₃.tm _ hc.1, fun x hx => e₃.tm _ (hh x (hnm x hx)).1⟩
  · exact Deriv.ax _ _ (by simp [thAxs, axSeq]) hbc hbh

theorem ruleDefineConst_rel {s s' : Store} {name : OTName} {rhs : Term}
    {res : CProv × Thm × DefTag} (hs : StoreOk s) (ht : TmIn s [] rhs)
    (h : ruleDefineConst name rhs s = .ok res s') :
    StoreOk s' ∧ Ext s s' ∧ res.1 = .def rhs ∧ CdefWF rhs ∧ ThmOk s' res.2.1 := by
  unfold ruleDefineConst at h
  by_cases hc₁ : (!(collectFree rhs).isEmpty) = true
  · rw [if_pos hc₁] at h
    obtain ⟨_, _, hthrow, _⟩ := bind_ok h
    exact (throw_ok hthrow).elim
  · rw [if_neg hc₁] at h
    dsimp only at h
    rw [collectTyVarsTyMemo_eq hs (typeOf_image hs ht.1) ∅] at h
    by_cases hc₂ : (!(collectTyVarsTm rhs).all (collectTyVarsTy rhs.typeOf ∅).contains) = true
    · rw [if_pos hc₂] at h
      obtain ⟨_, _, hthrow, _⟩ := bind_ok h
      exact (throw_ok hthrow).elim
    · rw [if_neg hc₂] at h
      have hwf : CdefWF rhs := cdefWF_of_checks hs ht (by simpa using hc₁) (by simpa using hc₂)
      obtain ⟨cTm, s₁, hint, k₁⟩ := bind_ok h
      clear h
      obtain ⟨hs₁, e₁, hci, hck⟩ := internTm_rel hs
        (kind := .const name (.def rhs) rhs.typeOf) ⟨⟨ht.1, hwf⟩, typeOf_image hs ht.1, instE_def _ _⟩
        hint
      obtain ⟨eq, s₂, heq, k₂⟩ := bind_ok k₁
      clear k₁
      obtain ⟨hs₂, e₂, hei, _, hee, _⟩ := mkEq_rel hs₁ hci (e₁.tm _ ht.1) heq
      obtain ⟨th, s₃, hmk, k₃⟩ := bind_ok k₂
      clear k₂
      obtain ⟨hs₃, e₃, rfl⟩ := mkThm_rel hs₂ hmk
      obtain ⟨hp, hse⟩ := pure_ok k₃
      subst hp hse
      have e₁₃ := (e₁.trans e₂).trans e₃
      have hce : eraseTm cTm =
          .mk 0 (.const name (.def (eraseTm rhs)) (eraseTy rhs.typeOf)) := by
        rw [eraseTm_kind hck]
        rfl
      rw [hce, typeOf_const hck] at hee
      refine ⟨hs₃, e₁₃, rfl, hwf, thmOk_finish hs₃ (D := []) (fun _ hm => by cases hm)
        (e₃.tm _ hei) (fun _ ha => by cases ha) ?_ ?_ (fun _ he => by cases he)
        (fun _ hm => by cases hm) (fun d hd a ha => by
          simp only [List.mem_singleton] at hd
          subst hd
          simp [defAxs] at ha)⟩
      · intro d hd
        simp only [List.mem_singleton] at hd
        subst hd
        exact .cdef _ _ (e₁₃.tm _ ht.1) hwf
      · obtain ⟨w⟩ := ht.2
        refine Deriv.ax _ _ ?_ ?_ (fun _ hm => by cases hm)
        · rw [hee]
          simp [thAxs, defSeqs]
        · rw [hee]
          exact ⟨wtSemEq (Wt.const [] _ _ _ 0) w⟩

end PanZk.HolMeta
