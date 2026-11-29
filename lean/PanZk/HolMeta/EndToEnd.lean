import PanZk.HolMeta.Driver

/-!
What a checked article proves.

`checkText_derivable`: when `checkText` accepts an article that uses only
covered commands, the erased sequent of every exported theorem is derivable,
by the ten rules, from the sequents of the axioms and definitions the theorem
records. `checkText_sound` composes that with `deriv_sound`: the sequent
holds in every model of a closed class whose members satisfy those axioms
and definitions.

The commands `defineTypeOp` and `defineConstList` are not covered.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-- A token the proof covers. -/
def tokOk : Token → Prop
  | .cmd c => c ≠ "defineTypeOp" ∧ c ≠ "defineConstList"
  | _ => True

theorem inv_setCommands {s : Store} (hi : Inv s) (n : Nat) : Inv { s with commands := n } := by
  have g : Grow s { s with commands := n } := ⟨fun _ h => h, fun _ h => h⟩
  exact ⟨⟨⟨hi.ok.inv.tmLt, hi.ok.inv.tmKeyOk, hi.ok.inv.tmUniq, hi.ok.inv.tyLt,
    hi.ok.inv.tyKeyOk, hi.ok.inv.tyUniq⟩, hi.ok.tmOk, hi.ok.tyOk⟩, hi.normal,
    fun o ho => ObjOk.grow g (hi.stack o ho),
    fun i o hg => ObjOk.grow g (hi.dict i o hg),
    fun th hth => ThmOk.grow g (hi.exports th hth)⟩

theorem inv_setVersion {s : Store} (hi : Inv s) (v : Nat) : Inv { s with version := v } := by
  have g : Grow s { s with version := v } := ⟨fun _ h => h, fun _ h => h⟩
  exact ⟨⟨⟨hi.ok.inv.tmLt, hi.ok.inv.tmKeyOk, hi.ok.inv.tmUniq, hi.ok.inv.tyLt,
    hi.ok.inv.tyKeyOk, hi.ok.inv.tyUniq⟩, hi.ok.tmOk, hi.ok.tyOk⟩, hi.normal,
    fun o ho => ObjOk.grow g (hi.stack o ho),
    fun i o hg => ObjOk.grow g (hi.dict i o hg),
    fun th hth => ThmOk.grow g (hi.exports th hth)⟩

theorem empty_inv : Inv (Store.empty {}) :=
  ⟨empty_storeOk {}, ⟨rfl, rfl, rfl⟩, fun _ h => (by cases h),
    fun _ _ h => (by simp [Store.empty] at h), fun _ h => (by cases h)⟩

/-- A `try` whose handler always throws succeeds only when its body does. -/
theorem tryCatch_ok {α : Type} {x : M α} {handle : String → M α} {s s' : Store} {a : α}
    (h : (tryCatch x handle) s = .ok a s')
    (hh : ∀ e s₁ a s₂, handle e s₁ ≠ .ok a s₂) : x s = .ok a s' := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, EStateM.tryCatch] at h
  cases hx : x s with
  | ok b s₁ =>
    rw [hx] at h
    exact h
  | error e s₁ =>
    rw [hx] at h
    exact (hh _ _ _ _ h).elim

theorem execToken_inv {line : Nat} {tok : Token} {s s' : Store} (hi : Inv s)
    (htok : tokOk tok) (h : execToken line tok s = .ok () s') : Inv s' := by
  unfold execToken at h
  have hres := tryCatch_ok h (fun _ _ _ _ hc => throw_ok hc)
  cases tok with
  | num n =>
    obtain ⟨u, s₁, hp, hm⟩ := bind_ok hres
    obtain ⟨hi₁, _⟩ := push_inv (o := .num n) hi trivial hp
    cases hm
    exact inv_setCommands hi₁ _
  | name n =>
    obtain ⟨u, s₁, hp, hm⟩ := bind_ok hres
    obtain ⟨hi₁, _⟩ := push_inv (o := .name n) hi trivial hp
    cases hm
    exact inv_setCommands hi₁ _
  | cmd c =>
    obtain ⟨u, s₁, hr, hm⟩ := bind_ok hres
    have hi₁ := runCmd_inv hi htok hr
    cases hm
    exact inv_setCommands hi₁ _

theorem drive_inv {v : Nat} {toks : List (Nat × Token)} {r : Report} {s s' : Store}
    (hi : Inv s) (htoks : ∀ x, x ∈ toks → tokOk x.2) (h : drive v toks s = .ok r s') :
    Inv s' ∧ r.exports = s'.exports.reverse := by
  unfold drive at h
  obtain ⟨u, s₀, hmod, k₀⟩ := bind_ok h
  cases hmod
  have hi₀ := inv_setVersion hi v
  obtain ⟨u', s₁, hloop, k₁⟩ := bind_ok k₀
  have hi₁ : Inv s₁ := forIn_prefix (fun _ _ s => Inv s) _ toks [] (by
    intro x b s₂ r' s₃ pre' hxm hJ hx
    obtain ⟨line, tok⟩ := x
    obtain ⟨u'', s₄, he, kp⟩ := bind_ok hx
    obtain ⟨hp, hs⟩ := pure_ok kp
    exact ⟨_, hp.symm, hs ▸ execToken_inv hJ (htoks _ hxm) he⟩) _ u' _ s₁ hi₀ hloop
  obtain ⟨st, s₂, hget, kp⟩ := bind_ok k₁
  obtain ⟨hg₁, hg₂⟩ := get_ok hget
  obtain ⟨hp, hs⟩ := pure_ok kp
  subst hp
  rw [← hs, ← hg₂]
  exact ⟨hi₁, by rw [← hg₁]⟩

theorem consumeVersion_sub {toks toks' : List (Nat × Token)} {v : Nat}
    (h : consumeVersion toks = .ok (v, toks')) : ∀ x, x ∈ toks' → x ∈ toks := by
  unfold consumeVersion at h
  split at h
  · split at h
    · cases h
      intro x hx
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · cases h
  · cases h
    exact fun _ hx => hx

theorem covered_tokOk {text : String} {toks : List (Nat × Token)}
    (hcov : articleCovered text = true) (ht : tokenize text = .ok toks) :
    ∀ x, x ∈ toks → tokOk x.2 := by
  unfold articleCovered at hcov
  rw [ht] at hcov
  intro x hx
  have hx' := List.all_eq_true.mp hcov x hx
  obtain ⟨line, tok⟩ := x
  cases tok with
  | num _ => trivial
  | name _ => trivial
  | cmd c =>
    simp only [coveredCmd, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx'
    exact hx'

/-- Every theorem an accepted article exports is derivable from the axioms
and definitions it records. -/
theorem checkText_derivable {text : String} {r : Report}
    (hcov : articleCovered text = true) (h : checkText text = .ok r) :
    ∀ th, th ∈ r.exports →
      Deriv (thAxs th.axioms th.defs) (th.hyps.map eraseTm) (eraseTm th.concl) := by
  unfold checkText at h
  cases ht : tokenize text with
  | error e =>
    simp [ht, bind, Except.bind] at h
  | ok toks =>
    cases hv : consumeVersion toks with
    | error e =>
      simp [ht, hv, bind, Except.bind] at h
    | ok vt =>
      obtain ⟨v, toks'⟩ := vt
      simp only [ht, hv, bind, Except.bind] at h
      cases hd : EStateM.run (drive v toks') (Store.empty {}) with
      | error e s =>
        simp [hd] at h
      | ok r' s' =>
        simp only [hd] at h
        cases h
        obtain ⟨hi, hexp⟩ := drive_inv empty_inv
          (fun x hx => covered_tokOk hcov ht x (consumeVersion_sub hv x hx)) hd
        intro th hth
        rw [hexp] at hth
        exact (hi.exports th (List.mem_reverse.mp hth)).deriv

/-- Every theorem an accepted article exports holds in every model of a
closed class whose members satisfy the axioms and definitions the theorem
records. -/
theorem checkText_sound {text : String} {r : Report}
    (hcov : articleCovered text = true) (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (C : MClass)
    (hax : ∀ M, C.mem M → ∀ hs c, (hs, c) ∈ thAxs th.axioms th.defs → SeqTrue M hs c) :
    ∀ M, C.mem M → SeqTrue M (th.hyps.map eraseTm) (eraseTm th.concl) :=
  deriv_sound C hax (checkText_derivable hcov h th hth)

/-- An exported theorem with no axioms and no definitions holds in every
standard model. -/
theorem checkText_sound_pure {text : String} {r : Report}
    (hcov : articleCovered text = true) (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hax : th.axioms = []) (hdef : th.defs = [])
    (M : Model) : SeqTrue M (th.hyps.map eraseTm) (eraseTm th.concl) := by
  have hd := checkText_derivable hcov h th hth
  rw [hax, hdef] at hd
  exact deriv_sound_pure hd M

end PanZk.HolMeta
