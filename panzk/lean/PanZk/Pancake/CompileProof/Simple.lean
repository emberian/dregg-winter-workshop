import PanZk.Pancake.CompileProof.PanSem

/-! The statement cases whose translation is one crepLang statement: `Skip`, `Annot`, `Break`,
`Continue`, `Tick`, `Seq`, `If`, `While`, `Store32`, `StoreByte`, and the shared-memory
statements (which the panLang evaluator here does not execute). -/

namespace PanZk.Pancake.Compile

theorem correct_skip (s : PanState) : CorrectAt .Skip s := by
  intro ctxt t res s1 hev hres hs hc he hl _
  rw [Pan.evaluate] at hev
  cases hev
  exact ⟨none, t, by rw [compile, Crep.evaluate], hs, hc, he, rfl, locals_out_refl hl⟩

theorem correct_annot (a b : Name) (s : PanState) : CorrectAt (.Annot a b) s := by
  intro ctxt t res s1 hev hres hs hc he hl _
  rw [Pan.evaluate] at hev
  cases hev
  exact ⟨none, t, by rw [compile, Crep.evaluate], hs, hc, he, rfl, locals_out_refl hl⟩

theorem correct_break (s : PanState) : CorrectAt .Break s := by
  intro ctxt t res s1 hev hres hs hc he hl _
  rw [Pan.evaluate] at hev
  cases hev
  exact ⟨some .Break, t, by rw [compile, Crep.evaluate], hs, hc, he, rfl, locals_out_refl hl⟩

theorem correct_continue (s : PanState) : CorrectAt .Continue s := by
  intro ctxt t res s1 hev hres hs hc he hl _
  rw [Pan.evaluate] at hev
  cases hev
  exact ⟨some .Continue, t, by rw [compile, Crep.evaluate], hs, hc, he, rfl, locals_out_refl hl⟩

theorem correct_tick (s : PanState) : CorrectAt .Tick s := by
  intro ctxt t res s1 hev hres hs hc he hl _
  rw [Pan.evaluate] at hev
  rw [compile, Crep.evaluate]
  have hclk : s.clock = t.clock := hs.2.2.2.1
  by_cases h0 : s.clock = 0
  · have h0' : t.clock = 0 := by rw [← hclk]; exact h0
    simp only [h0, beq_self_eq_true, ite_true] at hev
    cases hev
    exact ⟨some .TimeOut, Crep.emptyLocals t, by simp [h0'], hs, hc, he, rfl⟩
  · have h0' : ¬ t.clock = 0 := by rw [← hclk]; exact h0
    have hb : (s.clock == 0) = false := by simpa using h0
    rw [hb] at hev
    cases hev
    exact ⟨none, Crep.decClock t, by simp [h0'], state_rel_decClock hs, hc, he, rfl, hl,
      locals_frame_refl _ _⟩

theorem correct_shMemLoad (sz : Pan.OpSize) (k : Pan.VarKind) (v : Name) (a : Pan.Exp)
    (s : PanState) : CorrectAt (.ShMemLoad sz k v a) s := by
  intro ctxt t res s1 hev
  rw [Pan.evaluate] at hev
  cases hev

theorem correct_shMemStore (sz : Pan.OpSize) (a v : Pan.Exp) (s : PanState) :
    CorrectAt (.ShMemStore sz a v) s := by
  intro ctxt t res s1 hev
  rw [Pan.evaluate] at hev
  cases hev

theorem correct_seq (a b : Pan.Prog) (s : PanState) (iha : CorrectAt a s)
    (ihb : ∀ s', s'.clock ≤ s.clock → CorrectAt b s') : CorrectAt (.Seq a b) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [pan_evaluate_seq] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  rw [compile, evaluate_seq]
  cases ha : Pan.evaluate a s with
  | error m => rw [ha] at hev; cases hev
  | ok pr =>
    obtain ⟨r, raw⟩ := pr
    rw [ha] at hev
    cases r with
    | none =>
      simp only at hev
      obtain ⟨r1, t1, hca, hs1, hc1, he1, hr1⟩ :=
        iha ctxt t none raw ha (by simp) hs hc he hl hloc.1
      obtain ⟨rfl, hlo⟩ := hr1
      rw [hca]
      simp only
      obtain ⟨r2, t2, hcb, hs2, hc2, he2, hr2⟩ :=
        ihb (Pan.fixClock s raw) (Nat.min_le_left _ _) ctxt (Crep.fixClock t t1) res s1 hev hres
          (state_rel_fixClock hs hs1) hc1 he1 hlo.1 hloc.2
      exact ⟨r2, t2, hcb, hs2, hc2, he2, res_rel_frame (t' := Crep.fixClock t t1) hlo.2 hr2⟩
    | some r' =>
      simp only at hev
      cases hev
      obtain ⟨r1, t1, hca, hs1, hc1, he1, hr1⟩ :=
        iha ctxt t (some r') raw ha hres hs hc he hl hloc.1
      obtain ⟨c, rfl⟩ := res_rel_some hr1
      rw [hca]
      exact ⟨some c, Crep.fixClock t t1, rfl, state_rel_fixClock hs hs1, hc1, he1,
        res_rel_congr rfl rfl rfl hr1⟩

theorem correct_if (c : Pan.Exp) (p q : Pan.Prog) (s : PanState) (ihp : CorrectAt p s)
    (ihq : CorrectAt q s) : CorrectAt (.If c p q) s := by
  intro ctxt t res s1 hev hres hs hcr he hl hloc
  rw [pan_evaluate_if] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hv : Pan.eval s c with
  | none => rw [hv] at hev; cases hev; exact absurd rfl hres
  | some v =>
    rw [hv] at hev
    cases v with
    | Struct _ => cases hev; exact absurd rfl hres
    | Val x =>
      cases x with
      | Word w =>
        simp only at hev
        obtain ⟨a, hca, hea⟩ := (compile_exp_val_rel hs hl c _ hv hloc.1.1).word
        rw [compile, hca]
        simp only
        rw [evaluate_if, hea]
        simp only
        by_cases hw : w = 0
        · subst hw
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hev ⊢
          exact ihq ctxt t res s1 hev hres hs hcr he hl hloc.2
        · have hb : (w != 0) = true := by simpa using hw
          simp only [hb, ite_true] at hev ⊢
          exact ihp ctxt t res s1 hev hres hs hcr he hl hloc.1.2

theorem correct_while (c : Pan.Exp) (b : Pan.Prog) (s : PanState)
    (ihb : ∀ s', s'.clock < s.clock → CorrectAt b s')
    (ihw : ∀ s', s'.clock < s.clock → CorrectAt (.While c b) s') :
    CorrectAt (.While c b) s := by
  intro ctxt t res s1 hev hres hs hcr he hl hloc
  rw [pan_evaluate_while] at hev
  have hloc' := hloc
  simp only [localisedProg, Bool.and_eq_true] at hloc'
  cases hv : Pan.eval s c with
  | none => rw [hv] at hev; cases hev; exact absurd rfl hres
  | some v =>
    rw [hv] at hev
    cases v with
    | Struct _ => cases hev; exact absurd rfl hres
    | Val x =>
      cases x with
      | Word w =>
        simp only at hev
        obtain ⟨a, hca, hea⟩ := (compile_exp_val_rel hs hl c _ hv hloc'.1).word
        have hcomp : compile ctxt (.While c b) = .While a (compile ctxt b) := by
          rw [compile, hca]
        rw [hcomp, evaluate_while, hea]
        simp only
        have hclk : s.clock = t.clock := hs.2.2.2.1
        by_cases hw : w = 0
        · subst hw
          simp only [beq_self_eq_true, ite_true] at hev ⊢
          cases hev
          exact ⟨none, t, rfl, hs, hcr, he, rfl, locals_out_refl hl⟩
        · have hb : (w == 0) = false := by simpa using hw
          simp only [hb, Bool.false_eq_true, ite_false] at hev ⊢
          by_cases h0 : s.clock = 0
          · have h0' : t.clock = 0 := by rw [← hclk]; exact h0
            simp only [h0, h0', beq_self_eq_true, ite_true] at hev ⊢
            cases hev
            exact ⟨some .TimeOut, Crep.emptyLocals t, rfl, hs, hcr, he, rfl⟩
          · have h0' : ¬ t.clock = 0 := by rw [← hclk]; exact h0
            have hb0 : (s.clock == 0) = false := by simpa using h0
            have hb0' : (t.clock == 0) = false := by simpa using h0'
            simp only [hb0, hb0', Bool.false_eq_true, ite_false] at hev ⊢
            have hdec : (Pan.decClock s).clock < s.clock := by
              show s.clock - 1 < s.clock
              omega
            cases hbody : Pan.evaluate b (Pan.decClock s) with
            | error m => rw [hbody] at hev; cases hev
            | ok pr =>
              obtain ⟨r, raw⟩ := pr
              rw [hbody] at hev
              simp only at hev
              have hne : r ≠ some .Error := by
                rintro rfl
                simp only at hev
                cases hev
                exact hres rfl
              obtain ⟨r1, t1, hcb, hs1, hc1, he1, hr1⟩ :=
                ihb (Pan.decClock s) hdec ctxt (Crep.decClock t) r raw hbody hne
                  (state_rel_decClock hs) hcr he hl hloc'.2
              rw [hcb]
              simp only
              have hloop : ∀ (hlo : locals_out ctxt raw (Crep.decClock t) t1),
                  Pan.evaluate (.While c b) (Pan.fixClock (Pan.decClock s) raw) = .ok (res, s1) →
                  ∃ res1 t2, Crep.evaluate (.While a (compile ctxt b))
                      (Crep.fixClock (Crep.decClock t) t1) = .ok (res1, t2) ∧
                    state_rel s1 t2 ∧ code_rel ctxt s1.code t2.code ∧
                    excp_rel ctxt.eids s1.eshapes ∧ res_rel ctxt t s1 t2 res res1 := by
                intro hlo hev'
                obtain ⟨r2, t2, hcw, hs2, hc2, he2, hr2⟩ :=
                  ihw (Pan.fixClock (Pan.decClock s) raw)
                    (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hdec) ctxt
                    (Crep.fixClock (Crep.decClock t) t1) res s1 hev' hres
                    (state_rel_fixClock (state_rel_decClock hs) hs1) hc1 he1 hlo.1 hloc
                rw [hcomp] at hcw
                exact ⟨r2, t2, hcw, hs2, hc2, he2,
                  res_rel_frame (t' := Crep.fixClock (Crep.decClock t) t1) hlo.2 hr2⟩
              cases r with
              | none =>
                obtain ⟨rfl, hlo⟩ := hr1
                exact hloop hlo hev
              | some r' =>
                cases r' with
                | Error => exact absurd rfl hne
                | Continue =>
                  obtain ⟨rfl, hlo⟩ := hr1
                  exact hloop hlo hev
                | Break =>
                  obtain ⟨rfl, hlo⟩ := hr1
                  simp only at hev ⊢
                  cases hev
                  exact ⟨none, _, rfl, state_rel_fixClock (state_rel_decClock hs) hs1, hc1, he1,
                    rfl, hlo⟩
                | TimeOut =>
                  simp only [res_rel] at hr1
                  subst hr1
                  simp only at hev ⊢
                  cases hev
                  exact ⟨_, _, rfl, state_rel_fixClock (state_rel_decClock hs) hs1, hc1, he1, rfl⟩
                | Return rv =>
                  obtain ⟨cr, rfl⟩ := res_rel_some hr1
                  simp only at hev
                  cases hev
                  have hcr' : cr ≠ .Continue ∧ cr ≠ .Break := by
                    simp only [res_rel] at hr1
                    obtain ⟨h0, h1, h2⟩ := hr1
                    have hlen := Pan.length_flatten rv
                    by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
                    · have := h0 c0; simp at this; subst this; simp
                    · by_cases c1 : Pan.sizeOfShape (Pan.shapeOf rv) = 1
                      · have := h1 c1
                        cases hf : Pan.flatten rv with
                        | nil => rw [hf] at hlen; simp at hlen; omega
                        | cons w ws => rw [hf] at this; simp at this; subst this; simp
                      · have := (h2 (by omega)).1; simp at this; subst this; simp
                  refine ⟨some cr, Crep.fixClock (Crep.decClock t) t1, ?_,
                    state_rel_fixClock (state_rel_decClock hs) hs1, hc1, he1,
                    res_rel_congr rfl rfl rfl hr1⟩
                  cases cr <;> simp_all
                | Exception eid ev =>
                  obtain ⟨cr, rfl⟩ := res_rel_some hr1
                  simp only at hev
                  cases hev
                  have hcr' : ∃ n, cr = .Exception n := by
                    simp only [res_rel] at hr1
                    cases hlk : lookup eid ctxt.eids with
                    | none => rw [hlk] at hr1; exact hr1.elim
                    | some n => rw [hlk] at hr1; exact ⟨n, by simpa using hr1.1⟩
                  obtain ⟨n, rfl⟩ := hcr'
                  exact ⟨_, Crep.fixClock (Crep.decClock t) t1, rfl,
                    state_rel_fixClock (state_rel_decClock hs) hs1, hc1, he1,
                    res_rel_congr rfl rfl rfl hr1⟩
                | FinalFFI f =>
                  simp only [res_rel] at hr1
                  subst hr1
                  simp only at hev ⊢
                  cases hev
                  exact ⟨_, _, rfl, state_rel_fixClock (state_rel_decClock hs) hs1, hc1, he1, rfl⟩

end PanZk.Pancake.Compile
