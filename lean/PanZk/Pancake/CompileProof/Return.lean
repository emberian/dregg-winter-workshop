import PanZk.Pancake.CompileProof.Frame

/-! The `Return` and `Raise` cases, and the crepLang globals that carry a returned or raised
value of more than one word. -/

namespace PanZk.Pancake.Compile

/-- Store a list of words at consecutive global addresses starting at `a`. -/
def insertGlobs : BitVec 5 → List WordLab → List (BitVec 5 × WordLab) → List (BitVec 5 × WordLab)
  | _, [], g => g
  | a, w :: ws, g => insertGlobs (a + 1) ws (insert a w g)

theorem evaluate_storeGlob_var (a : BitVec 5) (n : Nat) (w : WordLab) (t : CrepState)
    (h : lookup n t.locals = some w) :
    Crep.evaluate (.StoreGlob a (.Var n)) t =
      .ok (none, { t with globals := insert a w t.globals }) := by
  rw [Crep.evaluate, Crep.eval, h]

/-- Storing the variables `temps` to consecutive globals. -/
theorem evaluate_storeGlobals (temps : List Nat) :
    ∀ (ws : List WordLab) (a : BitVec 5) (t : CrepState),
      temps.map (fun n => lookup n t.locals) = ws.map some →
      Crep.evaluate (nestedSeq (storeGlobals a (temps.map Crep.Exp.Var))) t =
        .ok (none, { t with globals := insertGlobs a ws t.globals }) := by
  induction temps with
  | nil =>
    intro ws a t h
    cases ws with
    | cons _ _ => simp at h
    | nil => simp [storeGlobals, nestedSeq, insertGlobs, evaluate_skip]
  | cons n temps ih =>
    intro ws a t h
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, storeGlobals, nestedSeq]
      rw [evaluate_seq, evaluate_storeGlob_var a n w t h.1]
      simp only
      rw [fixClock_of_le (old := t) (new := { t with globals := insert a w t.globals })
        (Nat.le_refl _), ih ws (a + 1) { t with globals := insert a w t.globals } h.2]
      rfl

theorem word5_add_succ (a : BitVec 5) (i : Nat) :
    a + 1 + BitVec.ofNat 5 i = a + BitVec.ofNat 5 (i + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]
  rfl

theorem lookup_insertGlobs_of_ne (ws : List WordLab) :
    ∀ (a : BitVec 5) (g : List (BitVec 5 × WordLab)) (b : BitVec 5),
      (∀ i, i < ws.length → b ≠ a + BitVec.ofNat 5 i) →
      lookup b (insertGlobs a ws g) = lookup b g := by
  induction ws with
  | nil => intro a g b _; rfl
  | cons w ws ih =>
    intro a g b h
    simp only [insertGlobs]
    rw [ih (a + 1) _ b (fun i hi => by
      rw [word5_add_succ]; exact h (i + 1) (by simpa using hi))]
    exact lookup_insert_ne (by simpa using h 0 (by simp)) w g

/-- The globals written by `insertGlobs` read back, when there are at most 32 of them. -/
theorem map_lookup_insertGlobs (ws : List WordLab) :
    ∀ (a : BitVec 5) (g : List (BitVec 5 × WordLab)), ws.length ≤ 32 →
      (List.range ws.length).map (fun i => lookup (a + BitVec.ofNat 5 i) (insertGlobs a ws g)) =
        ws.map some := by
  induction ws with
  | nil => intro a g _; rfl
  | cons w ws ih =>
    intro a g hlen
    simp only [List.length_cons] at hlen
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, insertGlobs, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · rw [lookup_insertGlobs_of_ne ws (a + 1) _ _ (fun i hi => by
        rw [word5_add_succ]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega)]
      simpa using lookup_insert_self a w g
    · rw [← ih (a + 1) (insert a w g) (by omega)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, word5_add_succ]

theorem globals_lookup_insertGlobs (t : CrepState) (v : Pan.Value)
    (g : List (BitVec 5 × WordLab)) (hg : t.globals = insertGlobs 0 (Pan.flatten v) g)
    (hsz : Pan.sizeOfShape (Pan.shapeOf v) ≤ 32) :
    globals_lookup t v = (Pan.flatten v).map some := by
  unfold globals_lookup
  rw [hg, ← Pan.length_flatten,
    ← map_lookup_insertGlobs (Pan.flatten v) 0 g (by rw [Pan.length_flatten]; exact hsz)]
  apply List.map_congr_left
  intro i _
  simp

/-- The translation's idiom for a multi-word result: declare temporaries for the words and
store them to the globals from address 0. -/
theorem evaluate_storeTemps {ct : Context} (t : CrepState) (es : List Crep.Exp)
    (ws : List WordLab) (k : Nat) (hev : es.map (Crep.eval t) = ws.map some)
    (hk : es.length = k) (hvars : VarsLe ct es) :
    ∃ X, Crep.evaluate (nestedDecs (genList (ct.vmax + 1) k) es
        (nestedSeq (storeGlobals 0 ((genList (ct.vmax + 1) k).map Crep.Exp.Var)))) t =
      .ok (none, { t with locals := X, globals := insertGlobs 0 ws t.globals }) := by
  have hlen : ws.length = k := by
    have := congrArg List.length hev
    simp only [List.length_map] at this
    omega
  have hinner := evaluate_storeGlobals (genList (ct.vmax + 1) k) ws 0
    { t with locals := insertMany (genList (ct.vmax + 1) k) ws t.locals }
    (map_lookup_insertMany _ ws t.locals (nodup_genList _ _) (by rw [length_genList, hlen]))
  obtain ⟨X, hX, _⟩ := evaluate_nestedDecs (genList (ct.vmax + 1) k) es ws t _ _ _ hev
    (by rw [length_genList, hk])
    (fun n hn => fresh_not_mem_varExp hvars (by rw [mem_genList] at hn; omega)) hinner
  exact ⟨X, hX⟩

theorem correct_return (e : Pan.Exp) (s : PanState) : CorrectAt (.Return e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg] at hloc
  cases hv : Pan.eval s e with
  | none => rw [hv] at hev; cases hev; exact absurd rfl hres
  | some rv =>
    rw [hv] at hev
    simp only at hev
    by_cases h32 : Pan.sizeOfShape (Pan.shapeOf rv) ≤ 32
    · simp only [h32, ↓reduceIte] at hev
      cases hev
      obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e rv hv hloc
      have hvars := compileExp_varsLe hl.2.1 e
      have hlenf := Pan.length_flatten rv
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs
      rw [compile]
      cases hce : compileExp ctxt e with
      | mk es sh =>
        rw [hce] at h1 h2 h3 hvars
        simp only at h1 h2 h3 hvars
        subst h3
        simp only
        by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
        · simp only [c0, beq_self_eq_true, ite_true]
          refine ⟨some (.Return (.Word 0)), Crep.emptyLocals t, by rw [Crep.evaluate, Crep.eval],
            ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, hc, he, ?_⟩
          simp only [res_rel]
          exact ⟨fun _ => by first | rfl | trivial, fun h => by omega, fun h => by omega⟩
        · have hb0 : (Pan.sizeOfShape (Pan.shapeOf rv) == 0) = false := by simpa using c0
          simp only [hb0, Bool.false_eq_true, ite_false]
          cases es with
          | nil => simp at h2; omega
          | cons e0 rest =>
            simp only
            by_cases c1 : Pan.sizeOfShape (Pan.shapeOf rv) = 1
            · simp only [c1, beq_self_eq_true, ite_true]
              cases hf : Pan.flatten rv with
              | nil => rw [hf] at hlenf; simp at hlenf; omega
              | cons w ws =>
                rw [hf] at h1
                simp only [List.map_cons, List.cons.injEq] at h1
                refine ⟨some (.Return w), Crep.emptyLocals t, by rw [Crep.evaluate, h1.1],
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, hc, he, ?_⟩
                simp only [res_rel]
                exact ⟨fun h => by omega, fun _ => by first | (rw [hf]; rfl) | trivial, fun h => by omega⟩
            · have hb1 : (Pan.sizeOfShape (Pan.shapeOf rv) == 1) = false := by simpa using c1
              have hsz : (Pan.sizeOfShape (Pan.shapeOf rv) == (e0 :: rest).length) = true := by
                simp [h2]
              simp only [hb1, hsz, Bool.false_eq_true, ite_false, ite_true]
              obtain ⟨X, hX⟩ := evaluate_storeTemps (ct := ctxt) t (e0 :: rest) (Pan.flatten rv)
                (Pan.sizeOfShape (Pan.shapeOf rv)) h1 h2 hvars
              rw [evaluate_seq, hX]
              simp only
              refine ⟨some (.Return (.Word 0)), (Crep.emptyLocals (Crep.fixClock t
                { t with locals := X, globals := insertGlobs 0 (Pan.flatten rv) t.globals })),
                by rw [Crep.evaluate, Crep.eval], ?_, hc, he, ?_⟩
              · refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8, a9⟩
                show s.clock = min t.clock t.clock
                rw [Nat.min_self]; exact a4
              · simp only [res_rel]
                refine ⟨fun h => by omega, fun h => by omega, fun _ => ⟨by first | rfl | trivial, ?_, h32⟩⟩
                exact globals_lookup_insertGlobs _ rv t.globals rfl h32
    · simp only [h32, ↓reduceIte] at hev
      cases hev
      exact absurd rfl hres

theorem correct_raise (eid : Name) (e : Pan.Exp) (s : PanState) : CorrectAt (.Raise eid e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg] at hloc
  cases hsh : lookup eid s.eshapes with
  | none => rw [hsh] at hev; cases hev; exact absurd rfl hres
  | some shape =>
    cases hv : Pan.eval s e with
    | none => rw [hsh, hv] at hev; cases hev; exact absurd rfl hres
    | some rv =>
      rw [hsh, hv] at hev
      simp only at hev
      by_cases hcond : (Pan.shapeEq (Pan.shapeOf rv) shape && decide (Pan.sizeOfShape (Pan.shapeOf rv) ≤ 32)) = true
      · simp only [hcond, ↓reduceIte] at hev
        cases hev
        have h32 : Pan.sizeOfShape (Pan.shapeOf rv) ≤ 32 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.2
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ((he.1 eid).mp (by rw [hsh]; rfl))
        obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e rv hv hloc
        have hvars := compileExp_varsLe hl.2.1 e
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs
        rw [compile]
        simp only [hn]
        cases hce : compileExp ctxt e with
        | mk es sh =>
          rw [hce] at h1 h2 h3 hvars
          simp only at h1 h2 h3 hvars
          subst h3
          have hsz : (Pan.sizeOfShape (Pan.shapeOf rv) == es.length) = true := by simp [h2]
          simp only [hsz, ite_true]
          obtain ⟨X, hX⟩ := evaluate_storeTemps (ct := ctxt) t es (Pan.flatten rv)
            (Pan.sizeOfShape (Pan.shapeOf rv)) h1 h2 hvars
          rw [evaluate_seq, hX]
          simp only
          refine ⟨some (.Exception n), (Crep.emptyLocals (Crep.fixClock t
                { t with locals := X, globals := insertGlobs 0 (Pan.flatten rv) t.globals })),
            by rw [Crep.evaluate], ?_, hc, he, ?_⟩
          · refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8, a9⟩
            show s.clock = min t.clock t.clock
            rw [Nat.min_self]; exact a4
          · simp only [res_rel, hn]
            exact ⟨by first | rfl | trivial, fun _ => ⟨globals_lookup_insertGlobs _ rv t.globals rfl h32, h32⟩⟩
      · simp only [hcond] at hev
        cases hev
        exact absurd rfl hres

end PanZk.Pancake.Compile
