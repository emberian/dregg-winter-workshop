import PanZk.Pancake.CompileProof.SafeExp

/-! # Failing checked statements fail in crepLang

`safe_error_reflected` is the converse half that `pc_compile_correct` leaves out, for the
statements `safeProg` accepts: if the panLang run of a checked statement fails, so does the
crepLang run of its translation, under the same relations. The panLang failures that remain
after the check are loads and stores outside `memaddrs`, and the translation reads and writes the
same words. The sub-runs before the failure are related by `pc_compile_correct`, and the locals
stay typed by `typed_preserved`.

`entry_error_reflected` lifts this to the entry call `Call none start []` of a program whose
entry function is parameterless and checked: a function body that ends without returning fails
in both languages. -/

namespace PanZk.Pancake.Compile

set_option autoImplicit false

/-- The statement proved for each checked statement and state. -/
def ErrAt (p : Pan.Prog) (s : PanState) : Prop :=
  ∀ (Γ : ShapeEnv) (ctxt : Context) (t : CrepState) (s1 : PanState),
    safeProg Γ p = true → TypedLocals Γ s.locals →
    Pan.evaluate p s = .ok (some .Error, s1) →
    state_rel s t → code_rel ctxt s.code t.code → excp_rel ctxt.eids s.eshapes →
    locals_rel ctxt s.locals t.locals →
    ∃ t1, Crep.evaluate (compile ctxt p) t = .ok (some .Error, t1)

theorem compileExp_one_of {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hΓ : TypedLocals Γ s.locals) (hl : locals_rel ctxt s.locals t.locals) {e : Pan.Exp}
    (h : typeExp Γ e = some .One) : ∃ a, compileExp ctxt e = ([a], .One) :=
  compileExp_one (compileExp_typed (varsAgree_of hΓ hl) e _ h)

/-- The one crepLang expression of a checked word expression that fails in panLang fails. -/
theorem compileExp_one_fail {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hs : state_rel s t) (hl : locals_rel ctxt s.locals t.locals) (hΓ : TypedLocals Γ s.locals)
    {e : Pan.Exp} {a : Crep.Exp} (h : typeExp Γ e = some .One)
    (ha : compileExp ctxt e = ([a], .One)) (hv : Pan.eval s e = none) : Crep.eval t a = none := by
  obtain ⟨c, hc, hce⟩ := compileExp_fail hs hl hΓ e _ h hv
  rw [ha] at hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact hce

/-- The one crepLang expression of a checked word expression evaluates to its word. -/
theorem compileExp_one_word {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hs : state_rel s t) (hl : locals_rel ctxt s.locals t.locals)
    {e : Pan.Exp} {a : Crep.Exp} {w : Word} (h : typeExp Γ e = some .One)
    (ha : compileExp ctxt e = ([a], .One)) (hv : Pan.eval s e = some (.Val (.Word w))) :
    Crep.eval t a = some (.Word w) := by
  obtain ⟨a', ha', hea⟩ := (compile_exp_val_rel hs hl e _ hv (localisedExp_of_typeExp Γ e _ h)).word
  rw [ha] at ha'
  cases ha'
  exact hea

theorem err_assign (x : Name) (e : Pan.Exp) (s : PanState) : ErrAt (.Assign .Local x e) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg] at hsafe
  cases hte : typeExp Γ e with
  | none => rw [hte] at hsafe; cases hsafe
  | some sh =>
    cases hx : lookup x Γ with
    | none => rw [hte, hx] at hsafe; cases hsafe
    | some sh' =>
      rw [hte, hx] at hsafe
      have hsh := Pan.shapeEq_eq _ _ hsafe
      subst hsh
      obtain ⟨old, hold, hsho⟩ := hΓ x sh hx
      rw [Pan.evaluate] at hev
      cases hv : Pan.eval s e with
      | some value =>
        exfalso
        rw [hv] at hev
        have hval : Pan.isValidValue s .Local x value = true := by
          unfold Pan.isValidValue Pan.lookupKVar
          simp only [hold]
          rw [eval_shape hΓ e sh value hte hv, hsho]
          exact shapeEq_refl _
        simp only [hval, ite_true] at hev
        cases hev
      | none =>
        obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 x old hold
        rw [hsho] at hns
        obtain ⟨hct, hlen⟩ := compileExp_typed (varsAgree_of hΓ hl) e sh hte
        have hvars := compileExp_varsLe hl.2.1 e
        obtain ⟨c, hcm, hce⟩ := compileExp_fail hs hl hΓ e sh hte hv
        have hnsle : ∀ n ∈ ns, n ≤ ctxt.vmax := hl.2.1 _ _ _ hns
        have hlenns : ns.length = Pan.sizeOfShape sh := by
          have := congrArg List.length hmap
          simp only [List.length_map] at this
          rw [this, Pan.length_flatten, hsho]
        have hsome : ∀ n ∈ ns, (lookup n t.locals).isSome := by
          intro n hn
          obtain ⟨y, hy⟩ := map_eq_map_some_mem hmap hn
          rw [hy]; rfl
        rw [compile]
        cases hce' : compileExp ctxt e with
        | mk es sh2 =>
          rw [hce'] at hct hlen hvars hcm
          simp only at hct hlen hvars hcm
          have hl' : ns.length = es.length := by rw [hlenns, hlen]
          have hne : (ns.length != es.length) = false := by simp [hl']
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
            obtain ⟨r, hr⟩ := evaluate_nestedAssign_fail ns es t hl' hsome hfr ⟨c, hcm, hce⟩
            exact ⟨r, hr⟩
          · have hdist' : distinctLists ns (es.foldr (fun e rest => varExp e ++ rest) []) =
                false := by simpa using hdist
            simp only [hdist', Bool.false_eq_true, ite_false]
            have hfresh : ∀ n ∈ genList (ctxt.vmax + 1) ns.length, ctxt.vmax < n := by
              intro n hn
              have := (mem_genList _ _ _).mp hn
              omega
            exact evaluate_nestedDecs_fail _ es t _ (by rw [length_genList, hl'])
              (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) ⟨c, hcm, hce⟩

theorem err_store (d e : Pan.Exp) (s : PanState) : ErrAt (.Store d e) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg, Bool.and_eq_true, isOne_iff] at hsafe
  obtain ⟨hd, hse⟩ := hsafe
  obtain ⟨she, hte⟩ := Option.isSome_iff_exists.mp hse
  obtain ⟨a, ha⟩ := compileExp_one_of hΓ hl hd
  obtain ⟨hct, hlen⟩ := compileExp_typed (varsAgree_of hΓ hl) e she hte
  have hvd := compileExp_varsLe hl.2.1 d
  have hve := compileExp_varsLe hl.2.1 e
  rw [compile, ha]
  simp only
  cases hce : compileExp ctxt e with
  | mk es sh2 =>
    rw [hce] at hct hlen hve
    simp only at hct hlen hve
    subst hct
    rw [ha] at hvd
    have hsz : (Pan.sizeOfShape sh2 == es.length) = true := by simp [hlen]
    simp only [hsz, ite_true]
    have hfresh : ∀ n ∈ (ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2),
        ctxt.vmax < n := by
      intro n hn
      cases hn with
      | head => omega
      | tail _ h => have h' := (mem_genList _ _ _).mp h; omega
    have hfr : ∀ n ∈ (ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2),
        ∀ e' ∈ a :: es, n ∉ varExp e' := by
      intro n hn e' he'
      cases he' with
      | head => exact fresh_not_mem_varExp hvd (hfresh n hn) a (by simp)
      | tail _ h => exact fresh_not_mem_varExp hve (hfresh n hn) e' h
    have hlen' : ((ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2)).length =
        (a :: es).length := by simp [length_genList, hlen]
    rw [Pan.evaluate] at hev
    cases hdv : Pan.eval s d with
    | none =>
      exact evaluate_nestedDecs_fail _ (a :: es) t _ hlen' hfr
        ⟨a, by simp, compileExp_one_fail hs hl hΓ hd ha hdv⟩
    | some dv =>
      obtain ⟨addr, rfl⟩ := shapeOf_eq_one (eval_shape hΓ d _ dv hd hdv)
      have hea := compileExp_one_word hs hl hd ha hdv
      cases hsv : Pan.eval s e with
      | none =>
        obtain ⟨c, hcm, hcev⟩ := compileExp_fail hs hl hΓ e _ hte hsv
        rw [hce] at hcm
        exact evaluate_nestedDecs_fail _ (a :: es) t _ hlen' hfr
          ⟨c, List.mem_cons_of_mem _ hcm, hcev⟩
      | some value =>
        rw [hdv, hsv] at hev
        simp only at hev
        cases hm : Pan.memStores addr (Pan.flatten value) s.memaddrs s.memory with
        | some m' => rw [hm] at hev; cases hev
        | none =>
          obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e value hsv
            (localisedExp_of_typeExp Γ e _ hte)
          rw [hce] at h1 h2 h3
          simp only at h1 h2 h3
          have hlenf : (genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2)).length =
              (Pan.flatten value).length := by
            rw [length_genList, Pan.length_flatten, h3]
          have hadv : ctxt.vmax + 1 ∉ genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2) := by
            rw [mem_genList]; omega
          obtain ⟨r, hr⟩ := evaluate_stores_fail (ctxt.vmax + 1) addr
            (genList (ctxt.vmax + 1 + 1) (Pan.sizeOfShape sh2)) (Pan.flatten value)
            { t with locals := (insertMany ((ctxt.vmax + 1) :: genList (ctxt.vmax + 1 + 1)
                (Pan.sizeOfShape sh2)) (WordLab.Word addr :: Pan.flatten value) t.locals) } 0
            (by
              show lookup (ctxt.vmax + 1) (insertMany _ _ (insert _ _ _)) = _
              rw [lookup_insertMany_of_not_mem _ _ _ hadv, lookup_insert_self])
            (map_lookup_insertMany _ _ _ (nodup_genList _ _) hlenf)
            (by
              show Pan.memStores (addr + 0) (Pan.flatten value) t.memaddrs t.memory = none
              have h0 : addr + (0 : Word) = addr := BitVec.add_zero addr
              rw [h0, ← hs.1, ← hs.2.1]; exact hm)
          obtain ⟨X, hX, _⟩ := evaluate_nestedDecs _ (a :: es) (WordLab.Word addr :: Pan.flatten value)
            t _ (some .Error) r (by simp [hea, h1]) hlen' hfr hr
          exact ⟨_, hX⟩

theorem err_return (e : Pan.Exp) (s : PanState) : ErrAt (.Return e) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg] at hsafe
  cases hte : typeExp Γ e with
  | none => rw [hte] at hsafe; cases hsafe
  | some sh =>
    rw [hte, decide_eq_true_iff] at hsafe
    rw [Pan.evaluate] at hev
    cases hv : Pan.eval s e with
    | some rv =>
      exfalso
      rw [hv] at hev
      simp only at hev
      rw [eval_shape hΓ e sh rv hte hv] at hev
      simp only [hsafe, ↓reduceIte] at hev
      cases hev
    | none =>
      by_cases c0 : Pan.sizeOfShape sh = 0
      · obtain ⟨v, hv'⟩ := eval_memFree hΓ e sh hte (typeExp_zero_memFree Γ e sh hte c0)
        rw [hv] at hv'; cases hv'
      · obtain ⟨hct, hlen⟩ := compileExp_typed (varsAgree_of hΓ hl) e sh hte
        have hvars := compileExp_varsLe hl.2.1 e
        obtain ⟨c, hcm, hce⟩ := compileExp_fail hs hl hΓ e sh hte hv
        rw [compile]
        cases hce' : compileExp ctxt e with
        | mk es sh2 =>
          rw [hce'] at hct hlen hvars hcm
          simp only at hct hlen hvars hcm
          subst hct
          simp only
          have hb0 : (Pan.sizeOfShape sh2 == 0) = false := by simpa using c0
          simp only [hb0, Bool.false_eq_true, ite_false]
          cases es with
          | nil => simp at hlen; omega
          | cons e0 rest =>
            simp only
            by_cases c1 : Pan.sizeOfShape sh2 = 1
            · simp only [c1, beq_self_eq_true, ite_true]
              have hrest : rest = [] := by
                rw [c1] at hlen; simp at hlen; exact hlen
              subst hrest
              simp only [List.mem_singleton] at hcm
              subst hcm
              exact ⟨t, by rw [Crep.evaluate, hce]⟩
            · have hb1 : (Pan.sizeOfShape sh2 == 1) = false := by simpa using c1
              have hsz : (Pan.sizeOfShape sh2 == (e0 :: rest).length) = true := by simp [hlen]
              simp only [hb1, hsz, Bool.false_eq_true, ite_false, ite_true]
              have hfresh : ∀ n ∈ genList (ctxt.vmax + 1) (Pan.sizeOfShape sh2), ctxt.vmax < n := by
                intro n hn; rw [mem_genList] at hn; omega
              obtain ⟨r, hr⟩ := evaluate_nestedDecs_fail _ (e0 :: rest) t _
                (by rw [length_genList, hlen])
                (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) ⟨c, hcm, hce⟩
              rw [evaluate_seq, hr]
              exact ⟨_, rfl⟩

theorem err_dec (v : Name) (sh0 : Pan.Shape) (e : Pan.Exp) (body : Pan.Prog) (s : PanState)
    (ih : ∀ s', s'.clock ≤ s.clock → ErrAt body s') : ErrAt (.Dec v sh0 e body) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg] at hsafe
  cases hte : typeExp Γ e with
  | none => rw [hte] at hsafe; cases hsafe
  | some sh =>
    rw [hte] at hsafe
    obtain ⟨hct, hlen⟩ := compileExp_typed (varsAgree_of hΓ hl) e sh hte
    have hvars := compileExp_varsLe hl.2.1 e
    have hfresh : ∀ n ∈ genList (ctxt.vmax + 1) (Pan.sizeOfShape sh), ctxt.vmax < n := by
      intro n hn; rw [mem_genList] at hn; omega
    rw [pan_evaluate_dec] at hev
    rw [compile]
    cases hce : compileExp ctxt e with
    | mk es sh2 =>
      rw [hce] at hct hlen hvars
      simp only at hct hlen hvars
      subst hct
      have hsz : (Pan.sizeOfShape sh2 == es.length) = true := by simp [hlen]
      simp only [hsz, ite_true]
      cases hv : Pan.eval s e with
      | none =>
        obtain ⟨c, hcm, hce'⟩ := compileExp_fail hs hl hΓ e _ hte hv
        rw [hce] at hcm
        exact evaluate_nestedDecs_fail _ es t _ (by rw [length_genList, hlen])
          (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) ⟨c, hcm, hce'⟩
      | some value =>
        rw [hv] at hev
        simp only at hev
        have hsh := eval_shape hΓ e _ value hte hv
        subst hsh
        cases hb : Pan.evaluate body { s with locals := insert v value s.locals } with
        | error m => rw [hb] at hev; cases hev
        | ok pr =>
          obtain ⟨r, st⟩ := pr
          rw [hb] at hev
          simp only [Except.ok.injEq, Prod.mk.injEq] at hev
          obtain ⟨rfl, -⟩ := hev
          obtain ⟨h1, h2, h3⟩ := compile_exp_val_rel hs hl e value hv
            (localisedExp_of_typeExp Γ e _ hte)
          rw [hce] at h1 h2 h3
          simp only at h1 h2 h3
          have hl' := locals_rel_dec_entry hl v value
            (genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value)))
            (Pan.sizeOfShape (Pan.shapeOf value)) (nodup_genList _ _)
            (by rw [length_genList, Pan.length_flatten]) hfresh
            (by intro n hn; rw [mem_genList] at hn; omega)
          obtain ⟨t1, hcb⟩ := ih { s with locals := insert v value s.locals } (Nat.le_refl _)
            (insert v (Pan.shapeOf value) Γ)
            { ctxt with
              vars := insert v (Pan.shapeOf value,
                genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value))) ctxt.vars,
              vmax := ctxt.vmax + Pan.sizeOfShape (Pan.shapeOf value) }
            { t with locals := (insertMany
                (genList (ctxt.vmax + 1) (Pan.sizeOfShape (Pan.shapeOf value)))
                (Pan.flatten value) t.locals) } st hsafe (typedLocals_insert hΓ v value) hb
            (state_rel_locals hs _ _) (code_rel_ctxt rfl rfl hc) he hl'
          obtain ⟨X, hX, _⟩ := evaluate_nestedDecs _ es (Pan.flatten value) t _ _ t1 h1
            (by rw [length_genList, h2])
            (fun n hn => fresh_not_mem_varExp hvars (hfresh n hn)) hcb
          exact ⟨_, hX⟩

theorem err_seq (a b : Pan.Prog) (s : PanState) (iha : ErrAt a s)
    (ihb : ∀ s', s'.clock ≤ s.clock → ErrAt b s') : ErrAt (.Seq a b) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg, Bool.and_eq_true] at hsafe
  rw [pan_evaluate_seq] at hev
  rw [compile, evaluate_seq]
  cases ha : Pan.evaluate a s with
  | error m => rw [ha] at hev; cases hev
  | ok pr =>
    obtain ⟨r, raw⟩ := pr
    rw [ha] at hev
    cases r with
    | none =>
      simp only at hev
      obtain ⟨r1, t1, hca, hs1, hc1, he1, hr1⟩ := pc_compile_correct a s t ctxt none raw ha
        (by simp) hs hc he hl (localisedProg_of_safe a Γ hsafe.1)
      obtain ⟨rfl, hlo⟩ := hr1
      have hraw := typed_preserved a s Γ none raw hsafe.1 hΓ ha trivial
      rw [hca]
      exact ihb (Pan.fixClock s raw) (Nat.min_le_left _ _) Γ ctxt (Crep.fixClock t t1) s1 hsafe.2
        hraw hev (state_rel_fixClock hs hs1) hc1 he1 hlo.1
    | some r' =>
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hev
      obtain ⟨rfl, -⟩ := hev
      obtain ⟨t1, hca⟩ := iha Γ ctxt t raw hsafe.1 hΓ ha hs hc he hl
      rw [hca]
      exact ⟨_, rfl⟩

theorem err_if (c : Pan.Exp) (p q : Pan.Prog) (s : PanState) (ihp : ErrAt p s) (ihq : ErrAt q s) :
    ErrAt (.If c p q) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  rw [safeProg, Bool.and_eq_true, Bool.and_eq_true, isOne_iff] at hsafe
  obtain ⟨a, ha⟩ := compileExp_one_of hΓ hl hsafe.1.1
  rw [compile, ha]
  simp only
  rw [pan_evaluate_if] at hev
  cases hv : Pan.eval s c with
  | none =>
    refine ⟨t, ?_⟩
    rw [evaluate_if, compileExp_one_fail hs hl hΓ hsafe.1.1 ha hv]
  | some v =>
    obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ c _ v hsafe.1.1 hv)
    rw [hv] at hev
    simp only at hev
    rw [evaluate_if, compileExp_one_word hs hl hsafe.1.1 ha hv]
    simp only
    by_cases hw : (w != 0) = true
    · simp only [hw, ↓reduceIte] at hev ⊢
      exact ihp Γ ctxt t s1 hsafe.1.2 hΓ hev hs hc he hl
    · have hw' := Bool.eq_false_iff.mpr hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte] at hev ⊢
      exact ihq Γ ctxt t s1 hsafe.2 hΓ hev hs hc he hl

theorem err_while (c : Pan.Exp) (b : Pan.Prog) (s : PanState)
    (ihb : ∀ s', s'.clock < s.clock → ErrAt b s')
    (ihw : ∀ s', s'.clock < s.clock → ErrAt (.While c b) s') : ErrAt (.While c b) s := by
  intro Γ ctxt t s1 hsafe hΓ hev hs hc he hl
  have hsafe' := hsafe
  rw [safeProg, Bool.and_eq_true, isOne_iff] at hsafe'
  obtain ⟨a, ha⟩ := compileExp_one_of hΓ hl hsafe'.1
  have hcomp : compile ctxt (.While c b) = .While a (compile ctxt b) := by rw [compile, ha]
  rw [hcomp]
  rw [pan_evaluate_while] at hev
  cases hv : Pan.eval s c with
  | none =>
    refine ⟨t, ?_⟩
    rw [evaluate_while, compileExp_one_fail hs hl hΓ hsafe'.1 ha hv]
  | some v =>
    obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ c _ v hsafe'.1 hv)
    rw [hv] at hev
    simp only at hev
    rw [evaluate_while, compileExp_one_word hs hl hsafe'.1 ha hv]
    simp only
    have hclk : s.clock = t.clock := hs.2.2.2.1
    by_cases hw : w = 0
    · subst hw
      simp only [beq_self_eq_true, ite_true] at hev
      cases hev
    · have hb : (w == 0) = false := by simpa using hw
      simp only [hb, Bool.false_eq_true, ite_false] at hev ⊢
      by_cases h0 : s.clock = 0
      · simp only [h0, beq_self_eq_true, ite_true] at hev
        cases hev
      · have h0' : ¬ t.clock = 0 := by rw [← hclk]; exact h0
        have hb0 : (s.clock == 0) = false := by simpa using h0
        have hb0' : (t.clock == 0) = false := by simpa using h0'
        simp only [hb0, hb0', Bool.false_eq_true, ite_false] at hev ⊢
        have hdec : (Pan.decClock s).clock < s.clock := by
          show s.clock - 1 < s.clock
          omega
        have hlt : ∀ raw : PanState, (Pan.fixClock (Pan.decClock s) raw).clock < s.clock :=
          fun raw => Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hdec
        cases hbody : Pan.evaluate b (Pan.decClock s) with
        | error m => rw [hbody] at hev; cases hev
        | ok pr =>
          obtain ⟨r, raw⟩ := pr
          rw [hbody] at hev
          simp only at hev
          have hloop : Normal r → r ≠ some .Error →
              Pan.evaluate (.While c b) (Pan.fixClock (Pan.decClock s) raw) =
                .ok (some .Error, s1) →
              ∃ r1 t1, Crep.evaluate (compile ctxt b) (Crep.decClock t) = .ok (r1, t1) ∧
                res_rel ctxt (Crep.decClock t) raw t1 r r1 ∧
                ∃ t2, Crep.evaluate (.While a (compile ctxt b))
                  (Crep.fixClock (Crep.decClock t) t1) = .ok (some .Error, t2) := by
            intro hn hne hev'
            obtain ⟨r1, t1, hcb, hs1, hc1, he1, hr1⟩ := pc_compile_correct b (Pan.decClock s)
              (Crep.decClock t) ctxt r raw hbody hne (state_rel_decClock hs) hc he hl
              (localisedProg_of_safe b Γ hsafe'.2)
            have hraw := typed_preserved b (Pan.decClock s) Γ r raw hsafe'.2 hΓ hbody hn
            have hlo : locals_out ctxt raw (Crep.decClock t) t1 := by
              match r, hr1, hn with
              | none, hr1, _ => exact hr1.2
              | some .Break, hr1, _ => exact hr1.2
              | some .Continue, hr1, _ => exact hr1.2
            obtain ⟨t2, hw2⟩ := ihw _ (hlt raw) Γ ctxt (Crep.fixClock (Crep.decClock t) t1) s1
              hsafe hraw hev' (state_rel_fixClock (state_rel_decClock hs) hs1) hc1 he1 hlo.1
            rw [hcomp] at hw2
            exact ⟨r1, t1, hcb, hr1, t2, hw2⟩
          cases r with
          | none =>
            obtain ⟨r1, t1, hcb, hr1, t2, hw2⟩ := hloop trivial (by simp) hev
            obtain ⟨rfl, -⟩ := hr1
            rw [hcb]
            exact ⟨t2, hw2⟩
          | some r' =>
            cases r' with
            | Continue =>
              obtain ⟨r1, t1, hcb, hr1, t2, hw2⟩ := hloop trivial (by simp) hev
              obtain ⟨rfl, -⟩ := hr1
              rw [hcb]
              exact ⟨t2, hw2⟩
            | Break => simp at hev
            | Error =>
              obtain ⟨t1, hcb⟩ := ihb (Pan.decClock s) hdec Γ ctxt (Crep.decClock t) raw
                hsafe'.2 hΓ hbody (state_rel_decClock hs) hc he hl
              rw [hcb]
              exact ⟨_, rfl⟩
            | TimeOut => simp at hev
            | Return _ => simp at hev
            | Exception _ _ => simp at hev
            | FinalFFI _ => simp at hev

/-- **Failing checked statements fail in crepLang.** -/
theorem safe_error_reflected : ∀ (p : Pan.Prog) (s : PanState), ErrAt p s := by
  refine prog_clock_induction _ ?_
  intro p s ihc ihs
  cases p with
  | Skip | Annot _ _ | Break | Continue =>
    intro Γ ctxt t s1 _ _ hev
    rw [Pan.evaluate] at hev; cases hev
  | Tick =>
    intro Γ ctxt t s1 _ _ hev
    rw [Pan.evaluate] at hev
    split at hev <;> cases hev
  | Assign k x e =>
    cases k with
    | Local => exact err_assign x e s
    | Global => intro Γ _ _ _ hsafe; simp [safeProg] at hsafe
  | Store d e => exact err_store d e s
  | Return e => exact err_return e s
  | Dec v sh0 e body =>
    exact err_dec v sh0 e body s (fun s' h => ihs body s' h (by simp +arith))
  | Seq a b =>
    exact err_seq a b s (ihs a s (Nat.le_refl _) (by simp +arith))
      (fun s' h => ihs b s' h (by simp +arith))
  | If c a b =>
    exact err_if c a b s (ihs a s (Nat.le_refl _) (by simp +arith))
      (ihs b s (Nat.le_refl _) (by simp +arith))
  | While c b => exact err_while c b s (fun s' h => ihc b s' h) (fun s' h => ihc _ s' h)
  | Store32 _ _ | StoreByte _ _ | Call _ _ _ | DecCall _ _ _ _ _ | ExtCall _ _ _ _ _
  | Raise _ _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ =>
    intro Γ _ _ _ hsafe; simp [safeProg] at hsafe

theorem typedLocals_nil (l : List (Name × Pan.Value)) : TypedLocals [] l := by
  intro x sh h; simp [lookup] at h

/-- **The failing entry call fails in crepLang.** For a program whose entry function `start`
is parameterless and checked, run from a state with no locals and the hypotheses of
`compile_prog_correct`: if the panLang call fails, so does the crepLang call of the
translated program. -/
theorem entry_error_reflected (code : List (Name × Pan.Function)) (start : Name)
    (fn : Pan.Function) (hfn : lookup start code = some fn) (hp : fn.params = [])
    (hsafe : safeProg [] fn.body = true)
    (s : PanState) (t : CrepState) (s1 : PanState)
    (hs : state_rel s t) (hsc : s.code = code) (htc : t.code = compileToCrep code)
    (hsl : s.locals = [])
    (hloc : ∀ item ∈ code, localisedProg item.2.body = true)
    (hsize : (progEvents code).length < 2 ^ 64)
    (hdom : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome)
    (hev : Pan.evaluate (.Call none start []) s = .ok (some .Error, s1)) :
    ∃ t1, Crep.evaluate (.Call none start []) t = .ok (some .Error, t1) := by
  have hc : code_rel (progCtxt code) s.code t.code := by
    rw [hsc, htc]; exact code_rel_progCtxt code hloc
  have he := excp_rel_progEids code s.eshapes hsize hdom
  have hl : locals_rel (progCtxt code) s.locals t.locals := by
    rw [hsl]; exact locals_rel_progCtxt code t.locals
  have hlc : Pan.lookupCode s.code start [] = some (fn.body, []) := by
    rw [hsc]
    unfold Pan.lookupCode
    simp [hfn, hp, allDistinct]
  have hnil : Pan.evalList s [] = some [] := by rw [Pan.evalList]
  obtain ⟨nctxt, tl', hf, heid, _, _, hclc, hl'⟩ :=
    call_setup (args := []) hs hc hl hnil rfl hlc
  rw [Pan.flatten_struct_nil] at hclc
  rw [pan_evaluate_call, hnil] at hev
  simp only [hlc] at hev
  rw [evaluate_call]
  have hcnil : Crep.evalList t [] = some [] := by rw [Crep.evalList]
  simp only [hcnil, hclc]
  have hclk : s.clock = t.clock := hs.2.2.2.1
  by_cases h0 : s.clock = 0
  · simp only [h0, beq_self_eq_true, ite_true] at hev
    cases hev
  · have hb0 : (s.clock == 0) = false := by simpa using h0
    have hb0' : (t.clock == 0) = false := by rw [← hclk]; exact hb0
    simp only [hb0, Bool.false_eq_true, ite_false] at hev
    simp only [hb0', Bool.false_eq_true, ite_false]
    have hs' : state_rel { Pan.decClock s with locals := [] } { Crep.decClock t with locals := tl' } :=
      state_rel_locals (state_rel_decClock hs) _ _
    have hc' : code_rel nctxt ({ Pan.decClock s with locals := [] } : PanState).code
        ({ Crep.decClock t with locals := tl' } : CrepState).code := code_rel_ctxt hf heid hc
    have he' : excp_rel nctxt.eids ({ Pan.decClock s with locals := [] } : PanState).eshapes := by
      rw [heid]; exact he
    have hlp := localisedProg_of_safe fn.body [] hsafe
    cases hb : Pan.evaluate fn.body { Pan.decClock s with locals := [] } with
    | error m => rw [hb] at hev; cases hev
    | ok pr =>
      obtain ⟨r, raw⟩ := pr
      rw [hb] at hev
      simp only at hev
      cases r with
      | none =>
        obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt none raw hb
          (by simp) hs' hc' he' hl' hlp
        obtain ⟨rfl, -⟩ := hr1
        rw [hcb]
        exact ⟨_, rfl⟩
      | some r' =>
        cases r' with
        | Break =>
          obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt _ raw hb
            (by simp) hs' hc' he' hl' hlp
          obtain ⟨rfl, -⟩ := hr1
          rw [hcb]
          exact ⟨_, rfl⟩
        | Continue =>
          obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt _ raw hb
            (by simp) hs' hc' he' hl' hlp
          obtain ⟨rfl, -⟩ := hr1
          rw [hcb]
          exact ⟨_, rfl⟩
        | Error =>
          obtain ⟨t1, hcb⟩ := safe_error_reflected fn.body _ [] nctxt _ raw hsafe
            (typedLocals_nil _) hb hs' hc' he' hl'
          rw [hcb]
          exact ⟨_, rfl⟩
        | TimeOut => simp [panCallRet] at hev
        | Return _ => simp [panCallRet] at hev
        | Exception _ _ => simp [panCallRet] at hev
        | FinalFFI _ => simp [panCallRet] at hev

/-- **The entry call of a checked parameterless function is defined.** -/
theorem entry_total (code : List (Name × Pan.Function)) (start : Name)
    (fn : Pan.Function) (hfn : lookup start code = some fn) (hp : fn.params = [])
    (hsafe : safeProg [] fn.body = true) (s : PanState) (hsc : s.code = code) :
    ∃ res s1, Pan.evaluate (.Call none start []) s = .ok (res, s1) := by
  have hlc : Pan.lookupCode s.code start [] = some (fn.body, []) := by
    rw [hsc]
    unfold Pan.lookupCode
    simp [hfn, hp, allDistinct]
  have hnil : Pan.evalList s [] = some [] := by rw [Pan.evalList]
  rw [pan_evaluate_call, hnil]
  simp only [hlc]
  split
  · exact ⟨_, _, rfl⟩
  · obtain ⟨⟨r, raw⟩, hb⟩ := safe_total fn.body { Pan.decClock s with locals := [] } [] hsafe
    rw [hb]
    simp only
    cases r with
    | none => simp [panCallRet]
    | some r => cases r <;> simp [panCallRet]

end PanZk.Pancake.Compile
