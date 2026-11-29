import PanZk.Pancake.CompileProof.Frame

/-! The `Store`, `Store32` and `StoreByte` cases. -/

namespace PanZk.Pancake.Compile

theorem state_rel_memory {s : PanState} {t : CrepState} (h : state_rel s t)
    (m : List (Word × WordLab)) :
    state_rel { s with memory := m } { t with memory := m } := by
  obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨rfl, a2, a3, a4, a5, a6, a7, a8, a9⟩

theorem correct_store32 (d e : Pan.Exp) (s : PanState) : CorrectAt (.Store32 d e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hdv : Pan.eval s d with
  | none => rw [hdv] at hev; simp at hev; exact absurd hev.1.symm hres
  | some dv =>
    cases hsv : Pan.eval s e with
    | none =>
      rw [hdv, hsv] at hev
      cases Pan.asWord dv <;> (simp at hev; exact absurd hev.1.symm hres)
    | some sv =>
      rw [hdv, hsv] at hev
      cases hdw : Pan.asWord dv with
      | none => simp [hdw] at hev; exact absurd hev.1.symm hres
      | some addr =>
        cases hsw : Pan.asWord sv with
        | none => simp [hdw, hsw] at hev; exact absurd hev.1.symm hres
        | some value =>
          simp only [hdw, hsw, Option.bind_eq_bind, Option.bind_some] at hev
          have i1 := compile_exp_val_rel hs hl d dv hdv hloc.1
          have i2 := compile_exp_val_rel hs hl e sv hsv hloc.2
          rw [asWord_eq_some hdw] at i1
          rw [asWord_eq_some hsw] at i2
          obtain ⟨a, hca, hea⟩ := i1.word
          obtain ⟨b, hcb, heb⟩ := i2.word
          rw [compile, hca, hcb]
          simp only
          rw [Crep.evaluate]
          simp only [hea, heb]
          cases hm : memStore32 s.memaddrs s.memory s.be addr value with
          | none => rw [hm] at hev; cases hev; exact absurd rfl hres
          | some m =>
            rw [hm] at hev
            cases hev
            rw [hs.1, hs.2.1, hs.2.2.2.2.1] at hm
            simp only [hm]
            exact ⟨none, _, rfl, state_rel_memory hs m, hc, he, rfl, hl, locals_frame_refl _ _⟩

theorem correct_storeByte (d e : Pan.Exp) (s : PanState) : CorrectAt (.StoreByte d e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hdv : Pan.eval s d with
  | none => rw [hdv] at hev; simp at hev; exact absurd hev.1.symm hres
  | some dv =>
    cases hsv : Pan.eval s e with
    | none =>
      rw [hdv, hsv] at hev
      cases Pan.asWord dv <;> (simp at hev; exact absurd hev.1.symm hres)
    | some sv =>
      rw [hdv, hsv] at hev
      cases hdw : Pan.asWord dv with
      | none => simp [hdw] at hev; exact absurd hev.1.symm hres
      | some addr =>
        cases hsw : Pan.asWord sv with
        | none => simp [hdw, hsw] at hev; exact absurd hev.1.symm hres
        | some value =>
          simp only [hdw, hsw, Option.bind_eq_bind, Option.bind_some] at hev
          have i1 := compile_exp_val_rel hs hl d dv hdv hloc.1
          have i2 := compile_exp_val_rel hs hl e sv hsv hloc.2
          rw [asWord_eq_some hdw] at i1
          rw [asWord_eq_some hsw] at i2
          obtain ⟨a, hca, hea⟩ := i1.word
          obtain ⟨b, hcb, heb⟩ := i2.word
          rw [compile, hca, hcb]
          simp only
          rw [Crep.evaluate]
          simp only [hea, heb]
          cases hm : memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 value.toNat) with
          | none => rw [hm] at hev; cases hev; exact absurd rfl hres
          | some m =>
            rw [hm] at hev
            cases hev
            rw [hs.1, hs.2.1, hs.2.2.2.2.1] at hm
            simp only [hm]
            exact ⟨none, _, rfl, state_rel_memory hs m, hc, he, rfl, hl, locals_frame_refl _ _⟩

/-- The stores the translation emits write the words at consecutive addresses, as
`Pan.memStores` does. -/
theorem evaluate_stores (adv : Nat) (addr : Word) (temps : List Nat) :
    ∀ (ws : List WordLab) (t : CrepState) (off : Word) (m' : List (Word × WordLab)),
      lookup adv t.locals = some (.Word addr) →
      temps.map (fun n => lookup n t.locals) = ws.map some →
      Pan.memStores (addr + off) ws t.memaddrs t.memory = some m' →
      Crep.evaluate (nestedSeq (stores (.Var adv) (temps.map Crep.Exp.Var) off)) t =
        .ok (none, { t with memory := m' }) := by
  induction temps with
  | nil =>
    intro ws t off m' _ hws hm
    cases ws with
    | cons _ _ => simp at hws
    | nil =>
      simp only [Pan.memStores, Option.some.injEq] at hm
      subst hm
      simp [stores, nestedSeq, evaluate_skip]
  | cons n temps ih =>
    intro ws t off m' hadv hws hm
    cases ws with
    | nil => simp at hws
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at hws
      simp only [Pan.memStores] at hm
      cases hu : memStoreWord t.memaddrs t.memory (addr + off) w with
      | none => rw [hu] at hm; simp at hm
      | some updated =>
        rw [hu] at hm
        simp only [Option.bind_eq_bind, Option.bind_some] at hm
        have hdest : Crep.eval t (if off == 0 then Crep.Exp.Var adv
            else Crep.Exp.Op .Add [.Var adv, .Const off]) = some (.Word (addr + off)) := by
          by_cases h0 : off = 0
          · subst h0
            simp [Crep.eval, hadv]
          · have hb : (off == 0) = false := by simpa using h0
            rw [hb]
            simp [Crep.eval, Crep.evalList, hadv, wordOp]
        have ih' := ih ws { t with memory := updated } (off + 8) m' hadv hws.2
          (by rw [← BitVec.add_assoc]; exact hm)
        simp only [List.map_cons, stores, nestedSeq]
        rw [evaluate_seq, Crep.evaluate, hdest]
        have hsrc : Crep.eval t (.Var n) = some w := by rw [Crep.eval]; exact hws.1
        simp only [hsrc, hu]
        rw [fixClock_of_le (old := t) (new := { t with memory := updated }) (Nat.le_refl _), ih']

theorem correct_store (d e : Pan.Exp) (s : PanState) : CorrectAt (.Store d e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [Pan.evaluate] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hdv : Pan.eval s d with
  | none => rw [hdv] at hev; simp at hev; exact absurd hev.1.symm hres
  | some dv =>
    rw [hdv] at hev
    cases hsv : Pan.eval s e with
    | none =>
      rw [hsv] at hev
      have : res = some .Error := by
        cases dv with
        | Struct _ => cases hev; rfl
        | Val x => cases x; cases hev; rfl
      exact absurd this hres
    | some value =>
      rw [hsv] at hev
      cases dv with
      | Struct _ => cases hev; exact absurd rfl hres
      | Val x =>
        cases x with
        | Word addr =>
          simp only at hev
          cases hm : Pan.memStores addr (Pan.flatten value) s.memaddrs s.memory with
          | none => rw [hm] at hev; cases hev; exact absurd rfl hres
          | some m' =>
            rw [hm] at hev
            cases hev
            obtain ⟨a, hca, hea⟩ := (compile_exp_val_rel hs hl d _ hdv hloc.1).word
            obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e value hsv hloc.2
            have hvd := compileExp_varsLe hl.2.1 d
            have hve := compileExp_varsLe hl.2.1 e
            rw [compile, hca]
            simp only
            cases hce : compileExp ctxt e with
            | mk es sh =>
              rw [hce] at h1 h2 h3 hve
              rw [hca] at hvd
              simp only at h1 h2 h3 hve hvd
              subst h3
              have hsz : (Pan.sizeOfShape (Pan.shapeOf value) == es.length) = true := by
                simp [h2]
              simp only [hsz, ite_true]
              have hlenf : (genList (ctxt.vmax + 1 + 1)
                  (Pan.sizeOfShape (Pan.shapeOf value))).length = (Pan.flatten value).length := by
                rw [length_genList, Pan.length_flatten]
              have hadv : ctxt.vmax + 1 ∉ genList (ctxt.vmax + 1 + 1)
                  (Pan.sizeOfShape (Pan.shapeOf value)) := by
                rw [mem_genList]; omega
              have hfresh : ∀ n ∈ (ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1)
                  (Pan.sizeOfShape (Pan.shapeOf value)), ctxt.vmax < n := by
                intro n hn
                cases hn with
                | head => omega
                | tail _ h => have h' := (mem_genList _ _ _).mp h; omega
              have hinner := evaluate_stores (ctxt.vmax + 1) addr
                (genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape (Pan.shapeOf value)))
                (Pan.flatten value)
                { t with locals := (insertMany ((ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1)
                    (Pan.sizeOfShape (Pan.shapeOf value)))
                    (WordLab.Word addr :: Pan.flatten value) t.locals) } 0 m'
                (by
                  show lookup (ctxt.vmax + 1) (insertMany _ _ (insert _ _ _)) = _
                  rw [lookup_insertMany_of_not_mem _ _ _ hadv, lookup_insert_self])
                (map_lookup_insertMany _ _ _ (nodup_genList _ _) hlenf)
                (by
                  show Pan.memStores (addr + 0) (Pan.flatten value) t.memaddrs t.memory = some m'
                  have h0 : addr + (0 : Word) = addr := BitVec.add_zero addr
                  rw [h0, ← hs.1, ← hs.2.1]; exact hm)
              obtain ⟨X, hX, hXl⟩ := evaluate_nestedDecs
                ((ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1)
                  (Pan.sizeOfShape (Pan.shapeOf value)))
                (a :: es) (WordLab.Word addr :: Pan.flatten value) t _ none _
                (by simp [hea, h1]) (by simp [length_genList, h2])
                (by
                  intro n hn e' he'
                  cases he' with
                  | head => exact fresh_not_mem_varExp hvd (hfresh n hn) a (by simp)
                  | tail _ h => exact fresh_not_mem_varExp hve (hfresh n hn) e' h)
                hinner
              have hXeq : ∀ n, n ≤ ctxt.vmax → lookup n X = lookup n t.locals := by
                intro n hn
                have hnot : n ∉ (ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1)
                    (Pan.sizeOfShape (Pan.shapeOf value)) :=
                  fun hmem => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfresh n hmem) hn)
                rw [hXl n hnot]
                exact lookup_insertMany_of_not_mem _ _ _ hnot
              refine ⟨none, _, hX, state_rel_memory hs m', hc, he, rfl, ?_, ?_⟩
              · exact locals_rel_congr hl (fun n hn _ => hXeq n hn)
              · intro n x hn _ hlk
                show lookup n X = some x
                rw [hXeq n hn]; exact hlk

end PanZk.Pancake.Compile
