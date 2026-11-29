import PanZk.Pancake.CompileProof.Frame

/-! The `ExtCall` case. -/

namespace PanZk.Pancake.Compile

theorem le_foldl_max (l : List Nat) : ∀ (init : Nat),
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l with
  | nil => intro init; simp
  | cons y ys ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (max init y)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    rintro x (rfl | hx)
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

/-- Nested declarations, when the declared variables may shadow variables that have a value:
every variable that had a value before, and is either declared or left alone by the body,
has that value afterwards. -/
theorem evaluate_nestedDecs_keep (ns : List Nat) :
    ∀ (es : List Crep.Exp) (ev : List WordLab) (t : CrepState) (p : Crep.Prog)
      (q : Option CrepResult) (r : CrepState),
      es.map (Crep.eval t) = ev.map some → ns.length = es.length →
      (∀ n ∈ ns, ∀ e ∈ es, n ∉ varExp e) →
      Crep.evaluate p { t with locals := insertMany ns ev t.locals } = .ok (q, r) →
      ∃ X, Crep.evaluate (nestedDecs ns es p) t = .ok (q, { r with locals := X }) ∧
        ∀ m x, lookup m t.locals = some x → (m ∈ ns ∨ lookup m r.locals = some x) →
          lookup m X = some x := by
  induction ns with
  | nil =>
    intro es ev t p q r hev hlen _ hp
    cases es with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨r.locals, by simpa [nestedDecs, insertMany] using hp, ?_⟩
      intro m x _ h
      simpa using h
  | cons n ns ih =>
    intro es ev t p q r hev hlen hfresh hp
    cases es with
    | nil => simp at hlen
    | cons e es =>
      cases ev with
      | nil => simp at hev
      | cons v ev =>
        simp only [List.map_cons, List.cons.injEq] at hev
        have hev' : es.map (Crep.eval { t with locals := insert n v t.locals }) = ev.map some := by
          rw [← hev.2]
          apply List.map_congr_left
          intro e' he'
          exact eval_insert_of_not_mem t n v e' (hfresh n (by simp) e' (by simp [he']))
        obtain ⟨X, hX, hXl⟩ := ih es ev { t with locals := insert n v t.locals } p q r hev'
          (by simpa using hlen)
          (fun n' hn' e' he' => hfresh n' (by simp [hn']) e' (by simp [he'])) hp
        refine ⟨Crep.restoreLocal t.locals n X, ?_, ?_⟩
        · simp only [nestedDecs]
          rw [evaluate_dec, hev.1]
          simp only [hX]
        · intro m x hm hor
          by_cases hmn : m = n
          · subst hmn
            exact lookup_restoreLocal_self hm X
          · rw [lookup_restoreLocal_ne hmn]
            apply hXl m x
            · show lookup m (insert n v t.locals) = some x
              rw [lookup_insert_ne hmn]; exact hm
            · rcases hor with h | h
              · simp only [List.mem_cons] at h
                rcases h with h | h
                · exact absurd h hmn
                · exact Or.inl h
              · exact Or.inr h

theorem eval_bind_asWord {s : PanState} {e : Pan.Exp} {w : Word}
    (h : (Pan.eval s e >>= Pan.asWord) = some w) : Pan.eval s e = some (.Val (.Word w)) := by
  cases hv : Pan.eval s e with
  | none => rw [hv] at h; simp at h
  | some v =>
    rw [hv] at h
    simp at h
    rw [asWord_eq_some h]

theorem correct_extCall (f : Name) (p1 l1 p2 l2 : Pan.Exp) (s : PanState) :
    CorrectAt (.ExtCall f p1 l1 p2 l2) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases h1 : (Pan.eval s p1 >>= Pan.asWord) with
  | none => rw [h1] at hev; cases hev; exact absurd rfl hres
  | some w1 =>
  cases h2 : (Pan.eval s l1 >>= Pan.asWord) with
  | none => rw [h1, h2] at hev; cases hev; exact absurd rfl hres
  | some w2 =>
  cases h3 : (Pan.eval s p2 >>= Pan.asWord) with
  | none => rw [h1, h2, h3] at hev; cases hev; exact absurd rfl hres
  | some w3 =>
  cases h4 : (Pan.eval s l2 >>= Pan.asWord) with
  | none => rw [h1, h2, h3, h4] at hev; cases hev; exact absurd rfl hres
  | some w4 =>
  rw [h1, h2, h3, h4] at hev
  simp only at hev
  obtain ⟨a1, hc1, he1⟩ := (compile_exp_val_rel hs hl p1 _ (eval_bind_asWord h1) hloc.1.1.1).word
  obtain ⟨a2, hc2, he2⟩ := (compile_exp_val_rel hs hl l1 _ (eval_bind_asWord h2) hloc.1.1.2).word
  obtain ⟨a3, hc3, he3⟩ := (compile_exp_val_rel hs hl p2 _ (eval_bind_asWord h3) hloc.1.2).word
  obtain ⟨a4, hc4, he4⟩ := (compile_exp_val_rel hs hl l2 _ (eval_bind_asWord h4) hloc.2).word
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hs
  rw [b1, b2, b5, b6, b7] at hev
  cases hr1 : readBytes t.memaddrs t.memory t.be w1 w2.toNat with
  | none => rw [hr1] at hev; cases hev; exact absurd rfl hres
  | some conf =>
  cases hr2 : readBytes t.memaddrs t.memory t.be w3 w4.toNat with
  | none => rw [hr1, hr2] at hev; cases hev; exact absurd rfl hres
  | some bytes =>
  rw [hr1, hr2] at hev
  cases hev
  rw [compile, hc1, hc2, hc3, hc4]
  simp only
  generalize hN : (([a1] ++ [a2] ++ [a3] ++ [a4]).foldr (fun e rest => varExp e ++ rest) []).foldl
    max 0 = N
  have hNle : ∀ a ∈ [a1, a2, a3, a4], ∀ m ∈ varExp a, m ≤ N := by
    intro a ha m hm
    rw [← hN]
    apply (le_foldl_max _ 0).2
    rw [mem_varExps]
    exact ⟨a, by simpa using ha, hm⟩
  have hfresh : ∀ n ∈ [N + 1, N + 2, N + 3, N + 4], ∀ a ∈ [a1, a2, a3, a4], n ∉ varExp a := by
    intro n hn a ha hmem
    have := hNle a ha n hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have hinner : Crep.evaluate (.ExtCall f (N + 1) (N + 2) (N + 3) (N + 4))
      { t with locals := (insertMany [N + 1, N + 2, N + 3, N + 4]
        [WordLab.Word w1, .Word w2, .Word w3, .Word w4] t.locals) } =
      .ok (none, { t with
        locals := (insertMany [N + 1, N + 2, N + 3, N + 4]
          [WordLab.Word w1, .Word w2, .Word w3, .Word w4] t.locals),
        memory := (writeBytes t.memaddrs t.be w3
          (deterministicOracle t.ffi f conf bytes).bytes t.memory),
        ffi := (deterministicOracle t.ffi f conf bytes).counter,
        io_events := t.io_events ++ [(deterministicOracle t.ffi f conf bytes).event] }) := by
    rw [Crep.evaluate]
    simp [insertMany, lookup_insert, hr1, hr2]
  obtain ⟨X, hX, hXl⟩ := evaluate_nestedDecs_keep [N + 1, N + 2, N + 3, N + 4] [a1, a2, a3, a4]
    [.Word w1, .Word w2, .Word w3, .Word w4] t _ _ _ (by simp [he1, he2, he3, he4]) rfl hfresh
    hinner
  have hkeep : ∀ m x, lookup m t.locals = some x → lookup m X = some x := by
    intro m x hm
    apply hXl m x hm
    by_cases hmem : m ∈ [N + 1, N + 2, N + 3, N + 4]
    · exact Or.inl hmem
    · refine Or.inr ?_
      show lookup m (insertMany [N + 1, N + 2, N + 3, N + 4] _ t.locals) = some x
      rw [lookup_insertMany_of_not_mem _ _ _ hmem]; exact hm
  refine ⟨none, { t with
      locals := X,
      memory := (writeBytes t.memaddrs t.be w3
        (deterministicOracle t.ffi f conf bytes).bytes t.memory),
      ffi := (deterministicOracle t.ffi f conf bytes).counter,
      io_events := t.io_events ++ [(deterministicOracle t.ffi f conf bytes).event] },
    by simpa [nestedDecs] using hX, ⟨rfl, rfl, b3, b4, rfl, rfl, rfl, b8, b9⟩, hc, he, rfl, ?_, ?_⟩
  · apply locals_rel_congr hl
    intro n _ hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    show lookup n X = lookup n t.locals
    rw [hx]; exact hkeep n x hx
  · intro n x _ _ hx
    exact hkeep n x hx

end PanZk.Pancake.Compile
