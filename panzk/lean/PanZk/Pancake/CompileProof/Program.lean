import PanZk.Pancake.CompileProof.Frame

/-! The relations hold between a panLang program and its translation `compileToCrep`
(upstream `mk_ctxt_code_imp_code_rel`, `get_eids_imp_excp_rel`, `mk_ctxt_imp_locals_rel`). -/

namespace PanZk.Pancake.Compile

/-- Upstream `make_funcs`. -/
def progFuncs (code : List (Name × Pan.Function)) : List (Name × List Pan.Param) :=
  code.map (fun item => (item.1, item.2.params))

/-- The exception names of a program, without repetition. -/
def progEvents (code : List (Name × Pan.Function)) : List Name :=
  nub (code.foldr (fun item rest => expIds item.2.body ++ rest) [])

/-- Upstream `get_eids`. -/
def progEids (code : List (Name × Pan.Function)) : List (Name × Word) :=
  (List.range (progEvents code).length).map
    (fun n => ((progEvents code).getD n "", BitVec.ofNat 64 n))

/-- The context of upstream's top-level theorems: no variables, the program's functions and
exception identifiers. -/
def progCtxt (code : List (Name × Pan.Function)) : Context :=
  { vars := [], funcs := progFuncs code, eids := progEids code, vmax := 0 }

theorem compileToCrep_eq (code : List (Name × Pan.Function)) :
    compileToCrep code = code.map (compileFunction (progFuncs code) (progEids code)) := rfl

theorem lookup_map_key {α β : Type} (g : Name × α → Name × β) (hg : ∀ x, (g x).1 = x.1)
    (code : List (Name × α)) (f : Name) (fn : α) (h : lookup f code = some fn) :
    lookup f (code.map g) = some (g (f, fn)).2 := by
  induction code with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    have hk := hg (k, v)
    cases hgk : g (k, v) with
    | mk k' v' =>
      rw [hgk] at hk
      simp only at hk
      subst hk
      simp only [lookup] at h
      simp only [List.map_cons, hgk, lookup]
      by_cases hf : f = k'
      · subst hf
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h ⊢
        subst h
        rw [hgk]
      · have hb : (f == k') = false := by simpa using hf
        rw [hb] at h ⊢
        exact ih h

theorem mem_of_lookup {α : Type} {code : List (Name × α)} {f : Name} {fn : α}
    (h : lookup f code = some fn) : (f, fn) ∈ code := by
  induction code with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [lookup] at h
    by_cases hf : f = k
    · subst hf
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hb : (f == k) = false := by simpa using hf
      rw [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Upstream `mk_ctxt_code_imp_code_rel`. -/
theorem code_rel_progCtxt (code : List (Name × Pan.Function))
    (hloc : ∀ item ∈ code, localisedProg item.2.body = true) :
    code_rel (progCtxt code) code (compileToCrep code) := by
  intro f fn h
  refine ⟨hloc (f, fn) (mem_of_lookup h), ?_, ?_⟩
  · exact lookup_map_key (fun item => (item.1, item.2.params)) (fun _ => rfl) code f fn h
  · rw [compileToCrep_eq]
    exact lookup_map_key (compileFunction (progFuncs code) (progEids code)) (fun _ => rfl)
      code f fn h

theorem lookup_range_map {β : Type} (g : Nat → Name × β) (len : Nat) (e : Name) (w : β)
    (h : lookup e ((List.range len).map g) = some w) : ∃ n, n < len ∧ g n = (e, w) := by
  have key : ∀ (l : List Nat), lookup e (l.map g) = some w → ∃ n, n ∈ l ∧ g n = (e, w) := by
    intro l
    induction l with
    | nil => intro h; simp [lookup] at h
    | cons n l ih =>
      intro h
      cases hgn : g n with
      | mk k v =>
        simp only [List.map_cons, hgn, lookup] at h
        by_cases hf : e = k
        · subst hf
          simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
          subst h
          exact ⟨n, List.mem_cons_self, hgn⟩
        · have hb : (e == k) = false := by simpa using hf
          rw [hb] at h
          obtain ⟨m, hm, hgm⟩ := ih h
          exact ⟨m, List.mem_cons_of_mem _ hm, hgm⟩
  obtain ⟨n, hn, hgn⟩ := key _ h
  exact ⟨n, List.mem_range.mp hn, hgn⟩

/-- Upstream `get_eids_imp_excp_rel`. -/
theorem excp_rel_progEids (code : List (Name × Pan.Function)) (seids : List (Name × Pan.Shape))
    (hsize : (progEvents code).length < 2 ^ 64)
    (hdom : ∀ e, (lookup e seids).isSome ↔ (lookup e (progEids code)).isSome) :
    excp_rel (progEids code) seids := by
  refine ⟨hdom, ?_⟩
  intro e e' w h h'
  obtain ⟨n, hn, hgn⟩ := lookup_range_map _ _ e w h
  obtain ⟨n', hn', hgn'⟩ := lookup_range_map _ _ e' w h'
  simp only [Prod.mk.injEq] at hgn hgn'
  have hnn : n = n' := by
    have := congrArg BitVec.toNat (hgn.2.trans hgn'.2.symm)
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst hnn
  rw [← hgn.1, ← hgn'.1]

/-- Upstream `mk_ctxt_imp_locals_rel`. -/
theorem locals_rel_progCtxt (code : List (Name × Pan.Function)) (tl : List (Nat × WordLab)) :
    locals_rel (progCtxt code) [] tl := by
  refine ⟨⟨?_, ?_⟩, ?_, keysDistinct_nil, ?_⟩
  · intro x a xs h; simp [progCtxt, lookup] at h
  · intro x y a b xs ys h; simp [progCtxt, lookup] at h
  · intro x a xs h; simp [progCtxt, lookup] at h
  · intro vname v h; simp [lookup] at h

end PanZk.Pancake.Compile
