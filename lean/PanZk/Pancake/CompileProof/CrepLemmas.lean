import PanZk.Pancake.CompileProof.Rel

/-! One-step equations for `Crep.evaluate`, and the evaluation of the crepLang idioms the
translation emits: nested declarations, nested assignments, stores to consecutive addresses
and stores to consecutive globals. -/

namespace PanZk.Pancake.Compile

theorem map_some_inj {α : Type} {l1 l2 : List α} (h : l1.map some = l2.map some) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

theorem evalList_eq_some_iff (s : CrepState) (es : List Crep.Exp) (vs : List WordLab) :
    Crep.evalList s es = some vs ↔ es.map (Crep.eval s) = vs.map some := by
  induction es generalizing vs with
  | nil => rw [Crep.evalList]; cases vs <;> simp
  | cons e es ih =>
    rw [Crep.evalList]
    cases he : Crep.eval s e with
    | none => cases vs <;> simp [he]
    | some v =>
      cases hes : Crep.evalList s es with
      | none =>
        cases vs with
        | nil => simp
        | cons w ws =>
          have : ¬ es.map (Crep.eval s) = ws.map some := fun h => by
            have := (ih ws).mpr h
            simp [hes] at this
          simp [he, this]
      | some vs' =>
        have h' := (ih vs').mp hes
        cases vs with
        | nil => simp
        | cons w ws =>
          simp only [he, h', List.map_cons, List.cons.injEq, Option.some.injEq]
          constructor
          · intro h
            have : v :: vs' = w :: ws := by simpa using h
            simp only [List.cons.injEq] at this
            exact ⟨this.1, by rw [this.2]⟩
          · rintro ⟨rfl, h⟩
            have : vs' = ws := map_some_inj h
            simp [this]

theorem mem_varExps (m : Nat) (es : List Crep.Exp) :
    m ∈ es.foldr (fun e rest => varExp e ++ rest) [] ↔ ∃ e ∈ es, m ∈ varExp e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨e', he', h⟩)
      · exact ⟨e, by simp, h⟩
      · exact ⟨e', by simp [he'], h⟩
    · rintro ⟨e', he', h⟩
      cases he' with
      | head => exact Or.inl h
      | tail _ he'' => exact Or.inr ⟨e', he'', h⟩

mutual
theorem eval_locals_congr (t : CrepState) (l1 l2 : List (Nat × WordLab)) :
    (e : Crep.Exp) → (∀ m ∈ varExp e, lookup m l1 = lookup m l2) →
    Crep.eval { t with locals := l1 } e = Crep.eval { t with locals := l2 } e
  | .Const w, _ => by rw [Crep.eval, Crep.eval]
  | .Var v, h => by rw [Crep.eval, Crep.eval]; exact h v (by simp [varExp])
  | .Load a, h => by
    rw [Crep.eval, Crep.eval, eval_locals_congr t l1 l2 a (by simpa [varExp] using h)]
  | .Load32 a, h => by
    rw [Crep.eval, Crep.eval, eval_locals_congr t l1 l2 a (by simpa [varExp] using h)]
  | .LoadByte a, h => by
    rw [Crep.eval, Crep.eval, eval_locals_congr t l1 l2 a (by simpa [varExp] using h)]
  | .LoadGlob a, _ => by rw [Crep.eval, Crep.eval]
  | .Op op es, h => by
    rw [Crep.eval, Crep.eval, evalList_locals_congr t l1 l2 es
      (fun e he m hm => h m (by rw [varExp, mem_varExps]; exact ⟨e, he, hm⟩))]
  | .CrepopMul es, h => by
    rw [Crep.eval, Crep.eval, evalList_locals_congr t l1 l2 es
      (fun e he m hm => h m (by rw [varExp, mem_varExps]; exact ⟨e, he, hm⟩))]
  | .Cmp c l r, h => by
    rw [Crep.eval, Crep.eval, eval_locals_congr t l1 l2 l (fun m hm => h m (by simp [varExp, hm])),
      eval_locals_congr t l1 l2 r (fun m hm => h m (by simp [varExp, hm]))]
  | .Shift sh a n, h => by
    rw [Crep.eval, Crep.eval, eval_locals_congr t l1 l2 a (by simpa [varExp] using h)]
  | .BaseAddr, _ => by rw [Crep.eval, Crep.eval]
  | .TopAddr, _ => by rw [Crep.eval, Crep.eval]

theorem evalList_locals_congr (t : CrepState) (l1 l2 : List (Nat × WordLab)) :
    (es : List Crep.Exp) → (∀ e ∈ es, ∀ m ∈ varExp e, lookup m l1 = lookup m l2) →
    Crep.evalList { t with locals := l1 } es = Crep.evalList { t with locals := l2 } es
  | [], _ => by rw [Crep.evalList, Crep.evalList]
  | e :: es, h => by
    rw [Crep.evalList, Crep.evalList, eval_locals_congr t l1 l2 e (h e (by simp)),
      evalList_locals_congr t l1 l2 es (fun e' he' => h e' (by simp [he']))]
end

theorem eval_insert_of_not_mem (t : CrepState) (n : Nat) (v : WordLab) (e : Crep.Exp)
    (h : n ∉ varExp e) :
    Crep.eval { t with locals := insert n v t.locals } e = Crep.eval t e := by
  have := eval_locals_congr t (insert n v t.locals) t.locals e
    (fun m hm => lookup_insert_ne (by intro hmn; subst hmn; exact h hm) v t.locals)
  exact this

theorem evaluate_skip (s : CrepState) : Crep.evaluate .Skip s = .ok (none, s) := by
  rw [Crep.evaluate]

theorem evaluate_dec (v : Nat) (e : Crep.Exp) (body : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.Dec v e body) s =
      match Crep.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
        match Crep.evaluate body { s with locals := insert v value s.locals } with
        | .error m => .error m
        | .ok (r, st) => .ok (r, { st with locals := Crep.restoreLocal s.locals v st.locals }) := by
  rw [Crep.evaluate]
  cases Crep.eval s e with
  | none => rfl
  | some value =>
    simp only
    cases Crep.evaluate body { s with locals := insert v value s.locals } with
    | error m => rfl
    | ok p => obtain ⟨r, st⟩ := p; rfl

theorem evaluate_assign (v : Nat) (e : Crep.Exp) (s : CrepState) :
    Crep.evaluate (.Assign v e) s =
      match Crep.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
        match lookup v s.locals with
        | some _ => .ok (none, { s with locals := insert v value s.locals })
        | none => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases Crep.eval s e with
  | none => rfl
  | some value => cases lookup v s.locals <;> rfl

theorem evaluate_seq (a b : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.Seq a b) s =
      match Crep.evaluate a s with
      | .error m => .error m
      | .ok (none, s1) => Crep.evaluate b (Crep.fixClock s s1)
      | .ok (some r, s1) => .ok (some r, Crep.fixClock s s1) := by
  rw [Crep.evaluate]
  cases h : Crep.evaluate a s with
  | error m => rfl
  | ok p =>
    obtain ⟨r, s1⟩ := p
    cases r <;> rfl

theorem evaluate_if (c : Crep.Exp) (t e : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.If c t e) s =
      match Crep.eval s c with
      | some (.Word value) => Crep.evaluate (if value != 0 then t else e) s
      | none => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases h : Crep.eval s c with
  | none => rfl
  | some w => cases w; rfl

theorem evaluate_while (c : Crep.Exp) (b : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.While c b) s =
      match Crep.eval s c with
      | none => .ok (some .Error, s)
      | some (.Word value) =>
        if value == 0 then .ok (none, s)
        else if s.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals s)
        else
          match Crep.evaluate b (Crep.decClock s) with
          | .error m => .error m
          | .ok (r, s1) =>
            match r with
            | some .Continue | none =>
              Crep.evaluate (.While c b) (Crep.fixClock (Crep.decClock s) s1)
            | some .Break => .ok (none, Crep.fixClock (Crep.decClock s) s1)
            | _ => .ok (r, Crep.fixClock (Crep.decClock s) s1) := by
  rw [Crep.evaluate]
  cases h : Crep.eval s c with
  | none => rfl
  | some w =>
    cases w with
    | Word value =>
      simp only
      split
      · rfl
      · split
        · rfl
        · cases hb : Crep.evaluate b (Crep.decClock s) with
          | error m => rfl
          | ok p =>
            obtain ⟨r, s1⟩ := p
            rfl

theorem fixClock_of_le {old new : CrepState} (h : new.clock ≤ old.clock) :
    Crep.fixClock old new = new := by
  cases new
  simp only [Crep.fixClock, CrepState.mk.injEq, true_and, and_true] at *
  omega

theorem lookup_restoreLocal_ne {m n : Nat} (h : m ≠ n) (orig l : List (Nat × WordLab)) :
    lookup m (Crep.restoreLocal orig n l) = lookup m l := by
  unfold Crep.restoreLocal
  cases lookup n orig with
  | none => exact lookup_erase_ne h l
  | some x => exact lookup_insert_ne h x l

theorem lookup_restoreLocal_self {n : Nat} {x : WordLab} {orig : List (Nat × WordLab)}
    (h : lookup n orig = some x) (l : List (Nat × WordLab)) :
    lookup n (Crep.restoreLocal orig n l) = some x := by
  unfold Crep.restoreLocal
  rw [h]
  exact lookup_insert_self n x l

/-- Nested declarations run their body with the declared variables bound, and afterwards
every other variable is as the body left it. -/
theorem evaluate_nestedDecs (ns : List Nat) :
    ∀ (es : List Crep.Exp) (ev : List WordLab) (t : CrepState) (p : Crep.Prog)
      (q : Option CrepResult) (r : CrepState),
      es.map (Crep.eval t) = ev.map some → ns.length = es.length →
      (∀ n ∈ ns, ∀ e ∈ es, n ∉ varExp e) →
      Crep.evaluate p { t with locals := insertMany ns ev t.locals } = .ok (q, r) →
      ∃ X, Crep.evaluate (nestedDecs ns es p) t = .ok (q, { r with locals := X }) ∧
        ∀ m, m ∉ ns → lookup m X = lookup m r.locals := by
  induction ns with
  | nil =>
    intro es ev t p q r hev hlen _ hp
    cases es with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨r.locals, ?_, fun _ _ => rfl⟩
      simpa [nestedDecs, insertMany] using hp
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
        · intro m hm
          simp only [List.mem_cons, not_or] at hm
          rw [lookup_restoreLocal_ne hm.1, hXl m hm.2]

/-- Nested assignments of expressions that mention none of the assigned variables. -/
theorem evaluate_nestedAssign (ns : List Nat) :
    ∀ (es : List Crep.Exp) (ev : List WordLab) (t : CrepState),
      es.map (Crep.eval t) = ev.map some → ns.length = es.length →
      (∀ n ∈ ns, (lookup n t.locals).isSome) →
      (∀ n ∈ ns, ∀ e ∈ es, n ∉ varExp e) →
      Crep.evaluate (nestedSeq ((ns.zip es).map (fun item => Crep.Prog.Assign item.1 item.2))) t =
        .ok (none, { t with locals := insertMany ns ev t.locals }) := by
  induction ns with
  | nil =>
    intro es ev t _ hlen _ _
    cases es with
    | cons _ _ => simp at hlen
    | nil => simp [nestedSeq, insertMany, evaluate_skip]
  | cons n ns ih =>
    intro es ev t hev hlen hsome hfresh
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
        have hn : (lookup n t.locals).isSome := hsome n (by simp)
        obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hn
        have ih' := ih es ev { t with locals := insert n v t.locals } hev' (by simpa using hlen)
          (fun n' hn' => by
            show (lookup n' (insert n v t.locals)).isSome
            rw [lookup_insert]
            split
            · rfl
            · exact hsome n' (by simp [hn']))
          (fun n' hn' e' he' => hfresh n' (by simp [hn']) e' (by simp [he']))
        simp only [List.zip_cons_cons, List.map_cons, nestedSeq]
        rw [evaluate_seq, evaluate_assign, hev.1]
        simp only [hold]
        rw [fixClock_of_le (old := t) (new := { t with locals := insert n v t.locals })
          (Nat.le_refl _), ih']
        rfl

end PanZk.Pancake.Compile
