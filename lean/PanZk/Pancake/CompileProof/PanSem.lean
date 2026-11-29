import PanZk.Pancake.CompileProof.Exp

/-! One-step equations for `Pan.evaluate`, and the facts about the relations that every
statement case uses. -/

namespace PanZk.Pancake.Compile

theorem pan_evaluate_dec (v : Name) (sh : Pan.Shape) (e : Pan.Exp) (body : Pan.Prog)
    (s : PanState) :
    Pan.evaluate (.Dec v sh e body) s =
      match Pan.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
        match Pan.evaluate body { s with locals := insert v value s.locals } with
        | .error m => .error m
        | .ok (r, st) => .ok (r, { st with locals := Pan.restoreLocal s.locals v st.locals }) := by
  rw [Pan.evaluate]
  cases Pan.eval s e with
  | none => rfl
  | some value =>
    simp only
    cases Pan.evaluate body { s with locals := insert v value s.locals } with
    | error m => rfl
    | ok p => obtain ⟨r, st⟩ := p; rfl

theorem pan_evaluate_seq (a b : Pan.Prog) (s : PanState) :
    Pan.evaluate (.Seq a b) s =
      match Pan.evaluate a s with
      | .error m => .error m
      | .ok (none, s1) => Pan.evaluate b (Pan.fixClock s s1)
      | .ok (some r, s1) => .ok (some r, Pan.fixClock s s1) := by
  rw [Pan.evaluate]
  cases h : Pan.evaluate a s with
  | error m => rfl
  | ok p =>
    obtain ⟨r, s1⟩ := p
    cases r <;> rfl

theorem pan_evaluate_if (c : Pan.Exp) (t e : Pan.Prog) (s : PanState) :
    Pan.evaluate (.If c t e) s =
      match Pan.eval s c with
      | some (.Val (.Word value)) => Pan.evaluate (if value != 0 then t else e) s
      | _ => .ok (some .Error, s) := by
  rw [Pan.evaluate]
  cases h : Pan.eval s c with
  | none => rfl
  | some w =>
    cases w with
    | Val x => cases x; rfl
    | Struct _ => rfl

theorem pan_evaluate_while (c : Pan.Exp) (b : Pan.Prog) (s : PanState) :
    Pan.evaluate (.While c b) s =
      match Pan.eval s c with
      | some (.Val (.Word value)) =>
        if value == 0 then .ok (none, s)
        else if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
        else
          match Pan.evaluate b (Pan.decClock s) with
          | .error m => .error m
          | .ok (r, s1) =>
            match r with
            | some .Continue | none =>
              Pan.evaluate (.While c b) (Pan.fixClock (Pan.decClock s) s1)
            | some .Break => .ok (none, Pan.fixClock (Pan.decClock s) s1)
            | _ => .ok (r, Pan.fixClock (Pan.decClock s) s1)
      | _ => .ok (some .Error, s) := by
  rw [Pan.evaluate]
  cases h : Pan.eval s c with
  | none => rfl
  | some w =>
    cases w with
    | Struct _ => rfl
    | Val x =>
      cases x with
      | Word value =>
        simp only
        split
        · rfl
        · split
          · rfl
          · cases hb : Pan.evaluate b (Pan.decClock s) with
            | error m => rfl
            | ok p =>
              obtain ⟨r, s1⟩ := p
              rfl

theorem state_rel_fixClock {s s1 : PanState} {t t1 : CrepState} (h : state_rel s t)
    (h1 : state_rel s1 t1) : state_rel (Pan.fixClock s s1) (Crep.fixClock t t1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8, a9⟩
  show min s.clock s1.clock = min t.clock t1.clock
  rw [h.2.2.2.1, a4]

theorem state_rel_decClock {s : PanState} {t : CrepState} (h : state_rel s t) :
    state_rel (Pan.decClock s) (Crep.decClock t) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8, a9⟩
  show s.clock - 1 = t.clock - 1
  rw [a4]

theorem state_rel_locals {s : PanState} {t : CrepState} (h : state_rel s t)
    (sl : List (Name × Pan.Value)) (tl : List (Nat × WordLab)) :
    state_rel { s with locals := sl } { t with locals := tl } := h

theorem locals_out_refl {ctxt : Context} {s : PanState} {t : CrepState}
    (h : locals_rel ctxt s.locals t.locals) : locals_out ctxt s t t :=
  ⟨h, locals_frame_refl ctxt t.locals⟩

/-- `res_rel` reads the final states only through the panLang locals and the crepLang locals
and globals. -/
theorem res_rel_congr {ctxt : Context} {t : CrepState} {s1 s1' : PanState}
    {t1 t1' : CrepState} {res : Option PanResult} {res1 : Option CrepResult}
    (hsl : s1'.locals = s1.locals) (htl : t1'.locals = t1.locals)
    (htg : t1'.globals = t1.globals) (h : res_rel ctxt t s1 t1 res res1) :
    res_rel ctxt t s1' t1' res res1 := by
  have hlo : locals_out ctxt s1 t t1 → locals_out ctxt s1' t t1' := by
    intro h; unfold locals_out at *; rw [hsl, htl]; exact h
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
      rw [hg]; exact h
    | FinalFFI f => exact h

/-- The frame part of `res_rel` composes with a frame fact about an earlier step. -/
theorem res_rel_frame {ctxt : Context} {t t' : CrepState} {s1 : PanState} {t1 : CrepState}
    {res : Option PanResult} {res1 : Option CrepResult}
    (hf : locals_frame ctxt t.locals t'.locals) (h : res_rel ctxt t' s1 t1 res res1) :
    res_rel ctxt t s1 t1 res res1 := by
  have hlo : locals_out ctxt s1 t' t1 → locals_out ctxt s1 t t1 :=
    fun h => ⟨h.1, locals_frame_trans hf h.2⟩
  cases res with
  | none => exact ⟨h.1, hlo h.2⟩
  | some r =>
    cases r with
    | Error => exact h
    | TimeOut => exact h
    | Break => exact ⟨h.1, hlo h.2⟩
    | Continue => exact ⟨h.1, hlo h.2⟩
    | Return v => exact h
    | Exception eid v => exact h
    | FinalFFI f => exact h

/-- A panLang result that is not `none` corresponds to a crepLang result that is not `none`. -/
theorem res_rel_some {ctxt : Context} {t : CrepState} {s1 : PanState} {t1 : CrepState}
    {r : PanResult} {res1 : Option CrepResult} (h : res_rel ctxt t s1 t1 (some r) res1) :
    ∃ c, res1 = some c := by
  cases r with
  | Error => exact h.elim
  | TimeOut => exact ⟨_, h⟩
  | Break => exact ⟨_, h.1⟩
  | Continue => exact ⟨_, h.1⟩
  | Return v =>
    simp only [res_rel] at h
    obtain ⟨h0, h1, h2⟩ := h
    have hlen := Pan.length_flatten v
    by_cases c0 : Pan.sizeOfShape (Pan.shapeOf v) = 0
    · exact ⟨_, h0 c0⟩
    · by_cases c1 : Pan.sizeOfShape (Pan.shapeOf v) = 1
      · rw [h1 c1]
        cases hf : Pan.flatten v with
        | nil => rw [hf] at hlen; simp at hlen; omega
        | cons w ws => exact ⟨_, rfl⟩
      · exact ⟨_, (h2 (by omega)).1⟩
  | Exception eid v =>
    simp only [res_rel] at h
    cases hl : lookup eid ctxt.eids with
    | none => rw [hl] at h; exact h.elim
    | some n => rw [hl] at h; exact ⟨_, h.1⟩
  | FinalFFI f => exact ⟨_, h⟩

/-- Every compiled expression mentions only variables at most `ct.vmax`. -/
def VarsLe (ct : Context) (es : List Crep.Exp) : Prop :=
  ∀ e ∈ es, ∀ n ∈ varExp e, n ≤ ct.vmax

theorem varsLe_const (ct : Context) (w : Word) : VarsLe ct [.Const w] := by
  intro e he n hn
  simp only [List.mem_singleton] at he
  subst he
  simp [varExp] at hn

theorem mem_compField (i : Nat) (shs : List Pan.Shape) (es : List Crep.Exp) :
    ∀ x ∈ (compField i shs es).1, x ∈ es ∨ x = .Const 0 := by
  induction shs generalizing i es with
  | nil => intro x hx; simp [compField] at hx; exact Or.inr hx
  | cons sh shs ih =>
    intro x hx
    cases i with
    | zero => rw [compField_zero] at hx; exact Or.inl (List.mem_of_mem_take hx)
    | succ i =>
      rw [compField_succ] at hx
      cases ih i _ x hx with
      | inl h => exact Or.inl (List.mem_of_mem_drop h)
      | inr h => exact Or.inr h

theorem varExp_loadShape (e : Crep.Exp) (n : Nat) (off : Word) :
    ∀ x ∈ loadShape off n e, ∀ m ∈ varExp x, m ∈ varExp e := by
  induction n generalizing off with
  | zero => intro x hx; simp [loadShape] at hx
  | succ n ih =>
    intro x hx m hm
    simp only [loadShape, List.mem_cons] at hx
    cases hx with
    | inl h =>
      subst h
      split at hm
      · simpa [varExp] using hm
      · simpa [varExp] using hm
    | inr h => exact ih _ x h m hm

theorem mem_cexpHeads (ls : List (List Crep.Exp)) :
    ∀ hs, cexpHeads ls = some hs → ∀ h ∈ hs, ∃ l ∈ ls, h ∈ l := by
  induction ls with
  | nil => intro hs h; simp [cexpHeads] at h; subst h; simp
  | cons l ls ih =>
    intro hs h
    cases l with
    | nil => simp [cexpHeads] at h
    | cons e es =>
      simp only [cexpHeads] at h
      cases hh : cexpHeads ls with
      | none => rw [hh] at h; simp at h
      | some heads =>
        rw [hh] at h
        simp at h
        subst h
        intro x hx
        cases hx with
        | head => exact ⟨e :: es, by simp, by simp⟩
        | tail _ hx' =>
          obtain ⟨l', hl', hx''⟩ := ih heads hh x hx'
          exact ⟨l', by simp [hl'], hx''⟩

mutual
/-- Upstream `MEM_compile_exp_vmax`. -/
theorem compileExp_varsLe {ct : Context} (hm : ctxt_max ct.vmax ct.vars) :
    (exp : Pan.Exp) → VarsLe ct (compileExp ct exp).1
  | .Const w => by rw [compileExp]; exact varsLe_const ct w
  | .Var .Global name => by rw [compileExp]; exact varsLe_const ct 0
  | .Var .Local name => by
    rw [compileExp]
    cases hl : lookup name ct.vars with
    | none => exact varsLe_const ct 0
    | some p =>
      obtain ⟨sh, ns⟩ := p
      intro e he n hn
      simp only [List.mem_map] at he
      obtain ⟨m, hmem, rfl⟩ := he
      simp only [varExp, List.mem_singleton] at hn
      subst hn
      exact hm name sh ns hl n hmem
  | .Struct es => by
    rw [compileExp]
    intro e he
    have ih := compileExps_varsLe hm es
    simp only at he
    induction es with
    | nil => simp at he
    | cons x xs ihx =>
      simp only [List.map_cons, List.foldr_cons, List.mem_append] at he
      cases he with
      | inl h => exact ih x (by simp) e h
      | inr h => exact ihx h (fun y hy => ih y (by simp [hy]))
  | .Field index exp => by
    rw [compileExp]
    have ih := compileExp_varsLe hm exp
    cases hc : compileExp ct exp with
    | mk exps shape =>
      rw [hc] at ih
      cases shape with
      | One => exact varsLe_const ct 0
      | Comb shapes =>
        intro e he
        cases mem_compField index shapes exps e he with
        | inl h => exact ih e h
        | inr h => subst h; intro n hn; simp [varExp] at hn
  | .Load shape addr => by
    rw [compileExp]
    have ih := compileExp_varsLe hm addr
    split
    · rename_i e tl sh heq
      rw [heq] at ih
      intro x hx n hn
      exact ih e (by simp) n (varExp_loadShape e _ _ x hx n hn)
    · exact varsLe_const ct 0
  | .Load32 addr => by
    rw [compileExp]
    have ih := compileExp_varsLe hm addr
    split
    · rename_i e heq
      rw [heq] at ih
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      exact ih e (by simp) n (by simpa [varExp] using hn)
    · exact varsLe_const ct 0
  | .LoadByte addr => by
    rw [compileExp]
    have ih := compileExp_varsLe hm addr
    split
    · rename_i e heq
      rw [heq] at ih
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      exact ih e (by simp) n (by simpa [varExp] using hn)
    · exact varsLe_const ct 0
  | .Op op args => by
    rw [compileExp]
    have ih := compileExps_varsLe hm args
    split
    · rename_i hs heq
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      rw [varExp, mem_varExps] at hn
      obtain ⟨h, hh, hn'⟩ := hn
      obtain ⟨l, hl, hhl⟩ := mem_cexpHeads _ hs heq h hh
      simp only [List.map_map, List.mem_map, Function.comp] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ih a ha h hhl n hn'
    · exact varsLe_const ct 0
  | .PanopMul args => by
    rw [compileExp]
    have ih := compileExps_varsLe hm args
    split
    · rename_i hs heq
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      rw [varExp, mem_varExps] at hn
      obtain ⟨h, hh, hn'⟩ := hn
      obtain ⟨l, hl, hhl⟩ := mem_cexpHeads _ hs heq h hh
      simp only [List.map_map, List.mem_map, Function.comp] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ih a ha h hhl n hn'
    · exact varsLe_const ct 0
  | .Cmp cmp left right => by
    rw [compileExp]
    have ih1 := compileExp_varsLe hm left
    have ih2 := compileExp_varsLe hm right
    split
    · rename_i l tl1 sh1 r tl2 sh2 heq1 heq2
      rw [heq1] at ih1
      rw [heq2] at ih2
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [varExp, List.mem_append] at hn
      cases hn with
      | inl h => exact ih1 l (by simp) n h
      | inr h => exact ih2 r (by simp) n h
    · exact varsLe_const ct 0
  | .Shift shift exp amount => by
    rw [compileExp]
    have ih := compileExp_varsLe hm exp
    split
    · rename_i e tl sh heq
      rw [heq] at ih
      intro x hx n hn
      simp only [List.mem_singleton] at hx
      subst hx
      exact ih e (by simp) n (by simpa [varExp] using hn)
    · exact varsLe_const ct 0
  | .BaseAddr => by
    rw [compileExp]; intro e he n hn
    simp only [List.mem_singleton] at he; subst he; simp [varExp] at hn
  | .TopAddr => by
    rw [compileExp]; intro e he n hn
    simp only [List.mem_singleton] at he; subst he; simp [varExp] at hn
  | .BytesInWord => by rw [compileExp]; exact varsLe_const ct 8

theorem compileExps_varsLe {ct : Context} (hm : ctxt_max ct.vmax ct.vars) :
    (es : List Pan.Exp) → ∀ exp ∈ es, VarsLe ct (compileExp ct exp).1
  | [], _, h => by cases h
  | e :: es, exp, h => by
    cases h with
    | head => exact compileExp_varsLe hm e
    | tail _ h' => exact compileExps_varsLe hm es exp h'
end

end PanZk.Pancake.Compile
