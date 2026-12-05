import PanZk.Pancake.CompileProof.PanSem

/-! Fresh crepLang variables: the variables `genList (vmax + 1) k` that the translation
declares, how `locals_rel` is established when a panLang variable is declared over them, and
how it is recovered when the declaration goes out of scope. -/

namespace PanZk.Pancake.Compile

theorem mem_genList (start count x : Nat) :
    x ∈ genList start count ↔ start ≤ x ∧ x < start + count := by
  unfold genList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - start, by omega, by omega⟩

theorem length_genList (start count : Nat) : (genList start count).length = count := by
  simp [genList]

theorem nodup_genList (start count : Nat) : (genList start count).Nodup := by
  unfold genList
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun h => by omega) (List.nodup_range (n := count))

/-- A variable above `ct.vmax` occurs in no compiled expression. -/
theorem fresh_not_mem_varExp {ct : Context} {es : List Crep.Exp} (h : VarsLe ct es) {n : Nat}
    (hn : ct.vmax < n) : ∀ e ∈ es, n ∉ varExp e :=
  fun e he hmem => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (h e he n hmem))

theorem map_eq_map_some_mem {α β : Type} {f : α → Option β} {l : List α} {vs : List β}
    (h : l.map f = vs.map some) {a : α} (ha : a ∈ l) : ∃ b, f a = some b := by
  have : f a ∈ l.map f := List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [h] at this
  obtain ⟨w, _, hw⟩ := List.mem_map.mp this
  exact ⟨w, hw.symm⟩

theorem code_rel_ctxt {ctxt ctxt' : Context} {sc : List (Name × Pan.Function)}
    {tc : List (Name × Crep.Function)} (hf : ctxt'.funcs = ctxt.funcs)
    (he : ctxt'.eids = ctxt.eids) (h : code_rel ctxt sc tc) : code_rel ctxt' sc tc := by
  unfold code_rel at *
  rw [hf, he]
  exact h

/-- `res_rel` moves along any change of context and states that keeps the exception
identifiers and the final globals, and carries `locals_out` across. -/
theorem res_rel_map {ctxt ctxt' : Context} {t t' : CrepState} {s1 s1' : PanState}
    {t1 t1' : CrepState} {res : Option PanResult} {res1 : Option CrepResult}
    (h : res_rel ctxt t s1 t1 res res1)
    (heids : ctxt'.eids = ctxt.eids) (htg : t1'.globals = t1.globals)
    (hlo : locals_out ctxt s1 t t1 → locals_out ctxt' s1' t' t1') :
    res_rel ctxt' t' s1' t1' res res1 := by
  have hg : ∀ v, globals_lookup t1' v = globals_lookup t1 v := by
    intro v; unfold globals_lookup; rw [htg]
  cases res with
  | none => exact ⟨h.1, hlo h.2⟩
  | some r =>
    cases r with
    | Error => exact h
    | TimeOut => exact h
    | Break => exact ⟨h.1, hlo h.2⟩
    | Continue => exact ⟨h.1, hlo h.2⟩
    | Return v =>
      simp only [res_rel] at h ⊢
      rw [hg]; exact h
    | Exception eid v =>
      simp only [res_rel] at h ⊢
      rw [hg, heids]; exact h
    | FinalFFI f => exact h

theorem pan_lookup_restoreLocal_ne {m n : Name} (h : m ≠ n) (orig l : List (Name × Pan.Value)) :
    lookup m (Pan.restoreLocal orig n l) = lookup m l := by
  unfold Pan.restoreLocal
  cases lookup n orig with
  | none => exact lookup_erase_ne h l
  | some x => exact lookup_insert_ne h x l

theorem keysDistinct_restoreLocal {orig l : List (Name × Pan.Value)} (n : Name)
    (h : KeysDistinct l) : KeysDistinct (Pan.restoreLocal orig n l) := by
  unfold Pan.restoreLocal
  cases lookup n orig with
  | none => exact keysDistinct_erase n h
  | some x => exact keysDistinct_insert n x h

/-- Declaring the panLang variable `v` over fresh crepLang variables `names`. -/
theorem locals_rel_dec_entry {ctxt : Context} {sl : List (Name × Pan.Value)}
    {tl : List (Nat × WordLab)} (hl : locals_rel ctxt sl tl) (v : Name) (value : Pan.Value)
    (names : List Nat) (k : Nat) (hnodup : names.Nodup)
    (hlen : names.length = (Pan.flatten value).length)
    (hfresh : ∀ n ∈ names, ctxt.vmax < n) (hmax : ∀ n ∈ names, n ≤ ctxt.vmax + k) :
    locals_rel { ctxt with vars := insert v (Pan.shapeOf value, names) ctxt.vars,
                           vmax := ctxt.vmax + k }
      (insert v value sl) (insertMany names (Pan.flatten value) tl) := by
  obtain ⟨⟨hno1, hno2⟩, hmx, hkd, hrel⟩ := hl
  have hlk : ∀ x a xs, lookup x (insert v (Pan.shapeOf value, names) ctxt.vars) = some (a, xs) →
      (x = v ∧ xs = names) ∨ (x ≠ v ∧ lookup x ctxt.vars = some (a, xs)) := by
    intro x a xs h
    by_cases hx : x = v
    · subst hx
      rw [lookup_insert_self] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨rfl, h.2.symm⟩
    · rw [lookup_insert_ne hx] at h
      exact Or.inr ⟨hx, h⟩
  refine ⟨⟨?_, ?_⟩, ?_, keysDistinct_insert v value hkd, ?_⟩
  · intro x a xs h
    rcases hlk x a xs h with ⟨_, rfl⟩ | ⟨_, h'⟩
    · exact hnodup
    · exact hno1 x a xs h'
  · intro x y a b xs ys hx hy ⟨n, hnx, hny⟩
    rcases hlk x a xs hx with ⟨rfl, rfl⟩ | ⟨hxv, hx'⟩
    · rcases hlk y b ys hy with ⟨rfl, _⟩ | ⟨_, hy'⟩
      · rfl
      · exact absurd (hmx y b ys hy' n hny) (Nat.not_le.mpr (hfresh n hnx))
    · rcases hlk y b ys hy with ⟨rfl, rfl⟩ | ⟨_, hy'⟩
      · exact absurd (hmx x a xs hx' n hnx) (Nat.not_le.mpr (hfresh n hny))
      · exact hno2 x y a b xs ys hx' hy' ⟨n, hnx, hny⟩
  · intro x a xs h n hn
    rcases hlk x a xs h with ⟨_, rfl⟩ | ⟨_, h'⟩
    · exact hmax n hn
    · exact Nat.le_trans (hmx x a xs h' n hn) (Nat.le_add_right _ _)
  · intro vname val h
    by_cases hx : vname = v
    · subst hx
      rw [lookup_insert_self] at h
      cases h
      exact ⟨names, lookup_insert_self _ _ _, map_lookup_insertMany names _ tl hnodup hlen⟩
    · rw [lookup_insert_ne hx] at h
      obtain ⟨ns, hns, hmap⟩ := hrel vname val h
      refine ⟨ns, by rw [lookup_insert_ne hx]; exact hns, ?_⟩
      rw [← hmap]
      apply List.map_congr_left
      intro n hn
      exact lookup_insertMany_of_not_mem names _ tl
        (fun hmem => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfresh n hmem) (hmx _ _ _ hns n hn)))

/-- Leaving the scope of a declaration of `v` over fresh crepLang variables `names`: the
relation on the outer context holds again, whatever the final values of `names` are. -/
theorem locals_out_dec_exit {ctxt : Context} {v : Name} {sh : Pan.Shape} {names : List Nat}
    {k : Nat} {sl stl : List (Name × Pan.Value)} {tl t1l X : List (Nat × WordLab)}
    {ev : List WordLab} (hl : locals_rel ctxt sl tl) (hfresh : ∀ n ∈ names, ctxt.vmax < n)
    (hl1 : locals_rel { ctxt with vars := insert v (sh, names) ctxt.vars,
                                  vmax := ctxt.vmax + k } stl t1l)
    (hf1 : locals_frame { ctxt with vars := insert v (sh, names) ctxt.vars,
                                    vmax := ctxt.vmax + k } (insertMany names ev tl) t1l)
    (hX : ∀ m, m ∉ names → lookup m X = lookup m t1l) :
    locals_rel ctxt (Pan.restoreLocal sl v stl) X ∧ locals_frame ctxt tl X := by
  obtain ⟨⟨hno1, hno2⟩, hmx, hkd, hrel⟩ := hl
  obtain ⟨_, _, hkd1, hrel1⟩ := hl1
  have hnot : ∀ n, n ≤ ctxt.vmax → n ∉ names :=
    fun n hn hmem => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfresh n hmem) hn)
  -- a variable of the outer frame, or of the shadowed `v`, keeps its value
  have keep : ∀ n x, n ≤ ctxt.vmax →
      (∀ y a xs, y ≠ v → lookup y ctxt.vars = some (a, xs) → n ∉ xs) →
      lookup n tl = some x → lookup n X = some x := by
    intro n x hn hout hlk
    rw [hX n (hnot n hn)]
    apply hf1 n x (Nat.le_trans hn (Nat.le_add_right _ _))
    · intro y a xs hy
      by_cases hyv : y = v
      · subst hyv
        rw [lookup_insert_self] at hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hy
        rw [← hy.2]
        exact hnot n hn
      · rw [lookup_insert_ne hyv] at hy
        exact hout y a xs hyv hy
    · rw [lookup_insertMany_of_not_mem names ev tl (hnot n hn)]
      exact hlk
  refine ⟨⟨⟨hno1, hno2⟩, hmx, keysDistinct_restoreLocal v hkd1, ?_⟩, ?_⟩
  · intro vname val h
    by_cases hx : vname = v
    · subst hx
      cases hsv : lookup vname sl with
      | none =>
        unfold Pan.restoreLocal at h
        rw [hsv] at h
        simp only at h
        rw [lookup_erase_self hkd1] at h
        cases h
      | some old =>
        unfold Pan.restoreLocal at h
        rw [hsv] at h
        simp only at h
        rw [lookup_insert_self] at h
        cases h
        obtain ⟨ns, hns, hmap⟩ := hrel vname val hsv
        refine ⟨ns, hns, ?_⟩
        rw [← hmap]
        apply List.map_congr_left
        intro n hn
        obtain ⟨x, hx⟩ := map_eq_map_some_mem hmap hn
        rw [hx]
        apply keep n x (hmx _ _ _ hns n hn) _ hx
        intro y a xs hyv hy hmem
        exact hyv (hno2 y vname a _ xs ns hy hns ⟨n, hmem, hn⟩)
    · rw [pan_lookup_restoreLocal_ne hx] at h
      obtain ⟨ns, hns, hmap⟩ := hrel1 vname val h
      rw [lookup_insert_ne hx] at hns
      refine ⟨ns, hns, ?_⟩
      rw [← hmap]
      apply List.map_congr_left
      intro n hn
      exact hX n (hnot n (hmx _ _ _ hns n hn))
  · intro n x hn hout hlk
    exact keep n x hn (fun y a xs _ hy => hout y a xs hy) hlk

end PanZk.Pancake.Compile
