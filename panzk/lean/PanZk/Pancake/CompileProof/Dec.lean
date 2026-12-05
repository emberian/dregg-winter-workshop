import PanZk.Pancake.CompileProof.Frame

/-! The `Dec` case. -/

namespace PanZk.Pancake.Compile

theorem correct_dec (v : Name) (sh0 : Pan.Shape) (e : Pan.Exp) (body : Pan.Prog) (s : PanState)
    (ih : ∀ s', s'.clock ≤ s.clock → CorrectAt body s') : CorrectAt (.Dec v sh0 e body) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [pan_evaluate_dec] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hv : Pan.eval s e with
  | none => rw [hv] at hev; cases hev; exact absurd rfl hres
  | some value =>
    rw [hv] at hev
    simp only at hev
    cases hb : Pan.evaluate body { s with locals := insert v value s.locals } with
    | error m => rw [hb] at hev; cases hev
    | ok pr =>
      obtain ⟨r, st⟩ := pr
      rw [hb] at hev
      cases hev
      obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e value hv hloc.1
      have hvars := compileExp_varsLe hl.2.1 e
      rw [compile]
      cases hce : compileExp ctxt e with
      | mk es sh =>
        rw [hce] at h1 h2 h3 hvars
        simp only at h1 h2 h3 hvars
        subst h3
        have hsz : (Pan.sizeOfShape (Pan.shapeOf value) == es.length) = true := by
          simp [h2]
        simp only [hsz, ite_true]
        have hfresh : ∀ n ∈ genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value)),
            ctxt.vmax < n := by
          intro n hn; rw [mem_genList] at hn; omega
        have hl' := locals_rel_dec_entry hl v value
          (genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value)))
          (Pan.sizeOfShape (Pan.shapeOf value)) (nodup_genList _ _)
          (by rw [length_genList, Pan.length_flatten]) hfresh
          (by intro n hn; rw [mem_genList] at hn; omega)
        obtain ⟨r1, t1, hcb, hs1, hc1, he1, hr1⟩ :=
          ih { s with locals := insert v value s.locals } (Nat.le_refl _)
            { ctxt with
              vars := insert v (Pan.shapeOf value,
                genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value))) ctxt.vars,
              vmax := ctxt.vmax + Pan.sizeOfShape (Pan.shapeOf value) }
            { t with locals := (insertMany
                (genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value)))
                (Pan.flatten value) t.locals) } res st hb hres (state_rel_locals hs _ _)
            (code_rel_ctxt rfl rfl hc) he hl' hloc.2
        obtain ⟨X, hX, hXl⟩ := evaluate_nestedDecs _ es (Pan.flatten value) t _ r1 t1 h1
          (by rw [length_genList, h2])
          (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) hcb
        refine ⟨r1, { t1 with locals := X }, hX, hs1, code_rel_ctxt rfl rfl hc1, he1, ?_⟩
        refine res_rel_map hr1 rfl rfl ?_
        intro hlo
        exact locals_out_dec_exit hl hfresh hlo.1 hlo.2 hXl

end PanZk.Pancake.Compile
