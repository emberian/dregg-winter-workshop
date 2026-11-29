import PanZk.Pancake.CompileProof.Frame

/-! The `Assign` case. -/

namespace PanZk.Pancake.Compile

/-- A valid new value for a local: the variable is bound and the new value has the shape of
the old one. -/
theorem isValidValue_local {s : PanState} {v : Name} {value : Pan.Value}
    (h : Pan.isValidValue s .Local v value = true) :
    ∃ old, lookup v s.locals = some old ∧ Pan.shapeOf value = Pan.shapeOf old := by
  unfold Pan.isValidValue Pan.lookupKVar at h
  simp only at h
  cases hl : lookup v s.locals with
  | none => rw [hl] at h; cases h
  | some old => rw [hl] at h; exact ⟨old, rfl, Pan.shapeEq_eq _ _ h⟩

theorem lookup_insertMany_congr {α β : Type} [BEq α] [LawfulBEq α] {j : α} (ks : List α)
    (vs : List β) (l1 l2 : List (α × β)) (h : lookup j l1 = lookup j l2) :
    lookup j (insertMany ks vs l1) = lookup j (insertMany ks vs l2) := by
  induction ks generalizing vs l1 l2 with
  | nil => simpa [insertMany] using h
  | cons k ks ih =>
    cases vs with
    | nil => simpa [insertMany] using h
    | cons v vs =>
      simp only [insertMany]
      apply ih
      rw [lookup_insert, lookup_insert, h]

theorem zip_map_var (ns temps : List Nat) :
    (ns.zip temps).map (fun item => Crep.Prog.Assign item.1 (.Var item.2)) =
      (ns.zip (temps.map Crep.Exp.Var)).map (fun item => Crep.Prog.Assign item.1 item.2) := by
  induction ns generalizing temps with
  | nil => simp
  | cons n ns ih =>
    cases temps with
    | nil => simp
    | cons m temps => simp [ih]

/-- After the crepLang variables `ns` of the panLang variable `v` receive the words of
`value`, `locals_rel` holds for the updated panLang locals, and the frame is kept. -/
theorem locals_out_assign {ctxt : Context} {sl : List (Name × Pan.Value)}
    {tl T : List (Nat × WordLab)} {v : Name} {value old : Pan.Value} {ns : List Nat}
    (hl : locals_rel ctxt sl tl) (hsh : Pan.shapeOf value = Pan.shapeOf old)
    (hns : lookup v ctxt.vars = some (Pan.shapeOf old, ns))
    (hlen : ns.length = (Pan.flatten value).length)
    (hT : ∀ m, m ≤ ctxt.vmax → lookup m T = lookup m (insertMany ns (Pan.flatten value) tl)) :
    locals_rel ctxt (insert v value sl) T ∧ locals_frame ctxt tl T := by
  obtain ⟨⟨hno1, hno2⟩, hmx, hkd, hrel⟩ := hl
  have hnd : ns.Nodup := hno1 _ _ _ hns
  refine ⟨⟨⟨hno1, hno2⟩, hmx, keysDistinct_insert v value hkd, ?_⟩, ?_⟩
  · intro vname val h
    by_cases hx : vname = v
    · subst hx
      rw [lookup_insert_self] at h
      cases h
      refine ⟨ns, by rw [hsh]; exact hns, ?_⟩
      rw [← map_lookup_insertMany ns (Pan.flatten value) tl hnd hlen]
      apply List.map_congr_left
      intro n hn
      exact hT n (hmx _ _ _ hns n hn)
    · rw [lookup_insert_ne hx] at h
      obtain ⟨ns', hns', hmap⟩ := hrel vname val h
      refine ⟨ns', hns', ?_⟩
      rw [← hmap]
      apply List.map_congr_left
      intro n hn
      rw [hT n (hmx _ _ _ hns' n hn)]
      exact lookup_insertMany_of_not_mem _ _ _
        (fun hmem => hx (hno2 vname v _ _ ns' ns hns' hns ⟨n, hn, hmem⟩))
  · intro n x hn hout hlk
    rw [hT n hn, lookup_insertMany_of_not_mem _ _ _ (hout v _ ns hns)]
    exact hlk

theorem correct_assign (k : Pan.VarKind) (v : Name) (e : Pan.Exp) (s : PanState) :
    CorrectAt (.Assign k v e) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  cases k with
  | Global => simp [localisedProg] at hloc
  | Local =>
    simp only [localisedProg] at hloc
    rw [Pan.evaluate] at hev
    cases hv : Pan.eval s e with
    | none => rw [hv] at hev; cases hev; exact absurd rfl hres
    | some value =>
      rw [hv] at hev
      simp only at hev
      cases hval : Pan.isValidValue s .Local v value with
      | false =>
        rw [hval] at hev
        cases hev
        exact absurd rfl hres
      | true =>
        rw [hval] at hev
        cases hev
        obtain ⟨old, hold, hsh⟩ := isValidValue_local hval
        obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 v old hold
        obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e value hv hloc
        have hvars := compileExp_varsLe hl.2.1 e
        have hlenf : ns.length = (Pan.flatten value).length := by
          have := congrArg List.length hmap
          simp only [List.length_map] at this
          rw [this, Pan.length_flatten, Pan.length_flatten, hsh]
        have hnsle : ∀ n ∈ ns, n ≤ ctxt.vmax := hl.2.1 _ _ _ hns
        have hsome : ∀ n ∈ ns, (lookup n t.locals).isSome := by
          intro n hn
          obtain ⟨x, hx⟩ := map_eq_map_some_mem hmap hn
          rw [hx]; rfl
        rw [compile]
        cases hce : compileExp ctxt e with
        | mk es sh =>
          rw [hce] at h1 h2 h3 hvars
          simp only at h1 h2 h3 hvars
          subst h3
          have hlen : ns.length = es.length := by
            rw [hlenf, h2, Pan.length_flatten]
          have hne : (ns.length != es.length) = false := by simp [hlen]
          simp only [hns, hne, Bool.false_eq_true, ite_false]
          by_cases hdist : distinctLists ns (es.foldr (fun e rest => varExp e ++ rest) []) = true
          · simp only [hdist, ite_true]
            have hfr : ∀ n ∈ ns, ∀ e' ∈ es, n ∉ varExp e' := by
              intro n hn e' he' hmem
              unfold distinctLists at hdist
              have := List.all_eq_true.mp hdist n hn
              simp only [Bool.not_eq_true'] at this
              have hc' : (es.foldr (fun e rest => varExp e ++ rest) []).contains n = true := by
                rw [List.contains_iff_mem, mem_varExps]
                exact ⟨e', he', hmem⟩
              rw [hc'] at this
              cases this
            have hasg := evaluate_nestedAssign ns es (Pan.flatten value) t h1 hlen hsome hfr
            refine ⟨none, _, hasg, hs, hc, he, rfl, ?_⟩
            exact locals_out_assign hl hsh hns hlenf (fun m _ => rfl)
          · have hdist' : distinctLists ns (es.foldr (fun e rest => varExp e ++ rest) []) = false := by
              simpa using hdist
            simp only [hdist', Bool.false_eq_true, ite_false]
            have hfresh : ∀ n ∈ genList (ctxt.vmax + 1) ns.length, ctxt.vmax < n := by
              intro n hn
              have := (mem_genList _ _ _).mp hn
              omega
            have hlent : (genList (ctxt.vmax + 1) ns.length).length = (Pan.flatten value).length := by
              rw [length_genList, hlenf]
            have hinner := evaluate_nestedAssign ns
              ((genList (ctxt.vmax + 1) ns.length).map Crep.Exp.Var) (Pan.flatten value)
              { t with locals := (insertMany (genList (ctxt.vmax + 1) ns.length)
                  (Pan.flatten value) t.locals) }
              (by
                rw [List.map_map, ← map_lookup_insertMany (genList (ctxt.vmax + 1) ns.length)
                  (Pan.flatten value) t.locals (nodup_genList _ _) hlent]
                apply List.map_congr_left
                intro n _
                simp [Crep.eval])
              (by rw [List.length_map, length_genList])
              (fun n hn => lookup_insertMany_isSome _ _ _ n (hsome n hn))
              (by
                intro n hn e' he' hmem
                obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he'
                simp only [varExp, List.mem_singleton] at hmem
                subst hmem
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfresh n hm) (hnsle n hn)))
            rw [← zip_map_var] at hinner
            obtain ⟨X, hX, hXl⟩ := evaluate_nestedDecs (genList (ctxt.vmax + 1) ns.length) es
              (Pan.flatten value) t _ none _ h1 (by rw [length_genList, hlen])
              (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) hinner
            refine ⟨none, _, hX, hs, hc, he, rfl, ?_⟩
            refine locals_out_assign hl hsh hns hlenf ?_
            intro m hm
            have hnot : m ∉ genList (ctxt.vmax + 1) ns.length :=
              fun hmem => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfresh m hmem) hm)
            show lookup m X = _
            rw [hXl m hnot]
            exact lookup_insertMany_congr _ _ _ _ (lookup_insertMany_of_not_mem _ _ _ hnot)

end PanZk.Pancake.Compile
