import PanZk.Passkey.Gates

/-! # Handlers on the run's two ends (link P7)

`Step.handle` reads a step's response from the state *before* it and its requests (and a store's
value) from the state *after* it. The proof system cannot name those intermediate states: its
wiring ties a response variable to the program's *input* rows and a request or stored value to its
*output* rows. `runF` is the handlers as the proof system runs them, reading the initial state
`eI` and the final state `eF`.

`run_eq_runF` says the two agree when no step assigns a variable some step's handler reads from the
initial state, and no step assigns a variable an earlier step's handler reads from the after-state.
`passkey_run_eq_runF` proves both for the passkey program, for every shape. With it,
`passkey_sound_final` is `passkey_sound_gates` with the handlers read as the proof system reads
them. -/

namespace PanZk.Passkey

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## What a statement assigns -/

/-- Whether `s` may assign variable `v`: exactly, for assignments and sequences; conservatively
`true` for everything else. -/
def _root_.PanZk.Compile.FStmt.assigns (v : Nat) : FStmt → Bool
  | .skip => false
  | .assign i _ => i == v
  | .seq a b => a.assigns v || b.assigns v
  | _ => true

theorem getD_set_ne' (l : List Word) (i v : Nat) (w : Word) (h : i ≠ v) :
    (l.set i w).getD v 0 = l.getD v 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem mexec_preserves (L : Layout) (v : Nat) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    p.assigns v = false → (mexec L p en s).vars.getD v 0 = s.vars.getD v 0
  | .skip, _, _, _ => rfl
  | .assign i e, en, s, h => by
    simp only [FStmt.assigns, beq_eq_false_iff_ne, ne_eq] at h
    simp only [mexec]
    split
    · exact getD_set_ne' _ _ _ _ h
    · rfl
  | .seq a b, en, s, h => by
    simp only [FStmt.assigns, Bool.or_eq_false_iff] at h
    simp only [mexec]
    rw [mexec_preserves L v b en _ h.2, mexec_preserves L v a en s h.1]
  | .store _ _, _, _, h | .ite _ _ _, _, _, h | .while _ _ _, _, _, h => by simp [FStmt.assigns] at h

/-! ## The handlers on the two ends -/

/-- The variables a step's handler reads from the state before it. -/
def _root_.PanZk.Zkvm.Step.readsBefore : Step → List Nat
  | .load _ _ r _ => [r]
  | _ => []

/-- The variables a step's handler reads from the state after it. -/
def _root_.PanZk.Zkvm.Step.readsAfter : Step → List Nat
  | .pure _ => []
  | .load _ q _ _ => [q]
  | .store q qv _ _ => [q, qv]
  | .call _ _ qin qout => qin ++ qout

theorem readVars_congr (e e' : MSt) (qs : List Nat) (h : ∀ v ∈ qs, e.vars.getD v 0 = e'.vars.getD v 0) :
    readVars e qs = readVars e' qs := by
  simp only [readVars]
  exact List.map_congr_left fun v hv => h v hv

theorem handle_congr (H : Nat → List Word → List Word) (base : Word) (st : Step) (e e' eI eF : MSt)
    (h : List Word × Bool)
    (hI : ∀ v ∈ st.readsBefore, e.vars.getD v 0 = eI.vars.getD v 0)
    (hF : ∀ v ∈ st.readsAfter, e'.vars.getD v 0 = eF.vars.getD v 0) :
    st.handle H base e e' h = st.handle H base eI eF h := by
  obtain ⟨mem, ok⟩ := h
  cases st with
  | pure s => rfl
  | load x q r a =>
    simp only [Step.readsBefore, Step.readsAfter, List.mem_singleton, forall_eq] at hI hF
    simp only [Step.handle, hI, hF]
  | store q qv a v =>
    simp only [Step.readsAfter, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hF
    simp only [Step.handle, hF.1, hF.2]
  | call f pre qin qout =>
    simp only [Step.readsAfter, List.mem_append] at hF
    simp only [Step.handle, readVars_congr e' eF qin fun v hv => hF v (Or.inl hv),
      readVars_congr e' eF qout fun v hv => hF v (Or.inr hv)]

/-- The handlers as the proof system runs them: every response read from the initial state
`eI`, every request and stored value from the final state `eF`. -/
def runF (H : Nat → List Word → List Word) (base : Word) (eI eF : MSt) :
    List Step → List Word × Bool → List Word × Bool
  | [], h => h
  | st :: rest, h => runF H base eI eF rest (st.handle H base eI eF h)

/-- After a step, no later step assigns what it read. -/
def AfterStable : List Step → Prop
  | [] => True
  | st :: rest => (∀ v ∈ st.readsAfter, ∀ st' ∈ rest, st'.ext.assigns v = false) ∧ AfterStable rest

theorem run_preserves (H : Nat → List Word → List Word) (L : Layout) (v : Nat) :
    ∀ (P : List Step) (e : MSt) (h : List Word × Bool), (∀ st ∈ P, st.ext.assigns v = false) →
      (run H L P e h).1.vars.getD v 0 = e.vars.getD v 0
  | [], _, _, _ => rfl
  | st :: rest, e, h, hP => by
    show (run H L rest _ _).1.vars.getD v 0 = _
    rw [run_preserves H L v rest _ _ fun s hs => hP s (List.mem_cons_of_mem _ hs),
      mexec_preserves _ v _ _ _ (hP st List.mem_cons_self)]

/-- **The handlers may read the run's two ends.** -/
theorem run_eq_runF (H : Nat → List Word → List Word) (L : Layout) (eI : MSt) :
    ∀ (P : List Step) (e : MSt) (h : List Word × Bool),
      (∀ st ∈ P, ∀ v ∈ st.readsBefore, e.vars.getD v 0 = eI.vars.getD v 0) →
      (∀ st ∈ P, ∀ v ∈ st.readsBefore, ∀ st' ∈ P, st'.ext.assigns v = false) →
      AfterStable P →
      (run H L P e h).2 = runF H L.base eI (run H L P e h).1 P h
  | [], _, _, _, _, _ => rfl
  | st :: rest, e, h, hI, hB, hA => by
    let e' := mexec (extLayout L) st.ext true e
    have hrun : run H L (st :: rest) e h = run H L rest e' (st.handle H L.base e e' h) := rfl
    rw [hrun]
    have hcongr : st.handle H L.base e e' h =
        st.handle H L.base eI (run H L rest e' (st.handle H L.base e e' h)).1 h := by
      apply handle_congr
      · exact hI st List.mem_cons_self
      · intro v hv
        rw [run_preserves H L v rest e' _ (hA.1 v hv)]
    show _ = runF H L.base eI _ rest (st.handle H L.base eI _ h)
    rw [← hcongr]
    apply run_eq_runF H L eI rest e' _
    · intro s hs v hv
      rw [mexec_preserves _ v _ _ _ (hB s (List.mem_cons_of_mem _ hs) v hv st List.mem_cons_self)]
      exact hI s (List.mem_cons_of_mem _ hs) v hv
    · intro s hs v hv s' hs'
      exact hB s (List.mem_cons_of_mem _ hs) v hv s' (List.mem_cons_of_mem _ hs')
    · exact hA.2

/-! ## The passkey program -/

/-- What a plan's steps assign: requests from `q` on, and the loads' and stores' own variables. -/
theorem lower_assigns : ∀ (evs : List Ev) (q r : Nat) (st : Step), st ∈ lower evs q r → ∀ v,
    st.ext.assigns v = true →
      (q ≤ v ∧ v < q + (evs.map Ev.requests).sum) ∨
      (∃ x c, Ev.load x c ∈ evs ∧ v = x) ∨ (∃ qv c e, Ev.store qv c e ∈ evs ∧ v = qv)
  | [], _, _, _, h, _, _ => by simp [lower] at h
  | ev :: rest, q, r, st, h, v, hv => by
    cases ev with
    | load x c =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp only [Zkvm.Step.ext, FStmt.assigns, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with h1 | h1
        · left; simp only [List.map_cons, List.sum_cons, Ev.requests]; omega
        · right; left; exact ⟨x, c, List.mem_cons_self, h1.symm⟩
      · rcases lower_assigns rest (q + 1) (r + 1) st h v hv with h | ⟨x', c', hm, he⟩ | ⟨qv, c', e, hm, he⟩
        · left; simp only [List.map_cons, List.sum_cons, Ev.requests]; omega
        · right; left; exact ⟨x', c', List.mem_cons_of_mem _ hm, he⟩
        · right; right; exact ⟨qv, c', e, List.mem_cons_of_mem _ hm, he⟩
    | store qv c e =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp only [Zkvm.Step.ext, FStmt.assigns, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with h1 | h1
        · left; simp only [List.map_cons, List.sum_cons, Ev.requests]; omega
        · right; right; exact ⟨qv, c, e, List.mem_cons_self, h1.symm⟩
      · rcases lower_assigns rest (q + 1) r st h v hv with h | ⟨x', c', hm, he⟩ | ⟨qv', c', e', hm, he⟩
        · left; simp only [List.map_cons, List.sum_cons, Ev.requests]; omega
        · right; left; exact ⟨x', c', List.mem_cons_of_mem _ hm, he⟩
        · right; right; exact ⟨qv', c', e', List.mem_cons_of_mem _ hm, he⟩
    | call f ins outs =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · left
        simp only [Zkvm.Step.ext] at hv
        have := assigns_seqAll_assignCells q (ins ++ outs) v hv
        simp only [List.map_cons, List.sum_cons, Ev.requests, List.length_append] at this ⊢
        omega
      · rcases lower_assigns rest (q + ins.length + outs.length) r st h v hv with h | ⟨x', c', hm, he⟩ | ⟨qv, c', e, hm, he⟩
        · left; simp only [List.map_cons, List.sum_cons, Ev.requests]; omega
        · right; left; exact ⟨x', c', List.mem_cons_of_mem _ hm, he⟩
        · right; right; exact ⟨qv, c', e, List.mem_cons_of_mem _ hm, he⟩
where
  assigns_seqAll_assignCells : ∀ (q : Nat) (cs : List Nat) (v : Nat),
      (seqAll (assignCells q cs)).assigns v = true → q ≤ v ∧ v < q + cs.length
    | _, [], _, h => by simp [assignCells, seqAll, FStmt.assigns] at h
    | q, c :: cs, v, h => by
      simp only [assignCells, seqAll, FStmt.assigns, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · simp
      · have := assigns_seqAll_assignCells (q + 1) cs v h
        simp only [List.length_cons]; omega

/-- The variables the plan's loads fill and its stores' value variables. -/
def loadVars : List Ev → List Nat
  | [] => []
  | .load x _ :: rest => x :: loadVars rest
  | _ :: rest => loadVars rest

def storeVars : List Ev → List Nat
  | [] => []
  | .store qv _ _ :: rest => qv :: storeVars rest
  | _ :: rest => storeVars rest

theorem mem_loadVars {evs : List Ev} {x c : Nat} (h : Ev.load x c ∈ evs) : x ∈ loadVars evs := by
  induction evs with
  | nil => simp at h
  | cons ev rest ih =>
    cases ev with
    | load x' c' =>
      simp only [loadVars, List.mem_cons, Ev.load.injEq] at h ⊢
      rcases h with ⟨rfl, -⟩ | h
      · exact Or.inl rfl
      · exact Or.inr (ih h)
    | store _ _ _ => simp only [loadVars, List.mem_cons, reduceCtorEq, false_or] at h ⊢; exact ih h
    | call _ _ _ => simp only [loadVars, List.mem_cons, reduceCtorEq, false_or] at h ⊢; exact ih h

theorem mem_storeVars {evs : List Ev} {qv c : Nat} {e : FExp} (h : Ev.store qv c e ∈ evs) : qv ∈ storeVars evs := by
  induction evs with
  | nil => simp at h
  | cons ev rest ih =>
    cases ev with
    | store qv' c' e' =>
      simp only [storeVars, List.mem_cons, Ev.store.injEq] at h ⊢
      rcases h with ⟨rfl, -, -⟩ | h
      · exact Or.inl rfl
      · exact Or.inr (ih h)
    | load _ _ => simp only [storeVars, List.mem_cons, reduceCtorEq, false_or] at h ⊢; exact ih h
    | call _ _ _ => simp only [storeVars, List.mem_cons, reduceCtorEq, false_or] at h ⊢; exact ih h

/-- A store's value variable is filled by no later load and stored by no later store. -/
def StoresFresh : List Ev → Prop
  | [] => True
  | .store qv _ _ :: rest => qv ∉ loadVars rest ∧ qv ∉ storeVars rest ∧ StoresFresh rest
  | _ :: rest => StoresFresh rest

theorem readsBefore_lower : ∀ (evs : List Ev) (q r : Nat) (st : Step), st ∈ lower evs q r →
    ∀ v ∈ st.readsBefore, r ≤ v
  | [], _, _, _, h, _, _ => by simp [lower] at h
  | ev :: rest, q, r, st, h, v, hv => by
    cases ev with
    | load x c =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp only [Zkvm.Step.readsBefore, List.mem_singleton] at hv; omega
      · have := readsBefore_lower rest (q + 1) (r + 1) st h v hv; omega
    | store qv c e =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Zkvm.Step.readsBefore] at hv
      · exact readsBefore_lower rest (q + 1) r st h v hv
    | call f ins outs =>
      simp only [lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Zkvm.Step.readsBefore] at hv
      · exact readsBefore_lower rest _ r st h v hv

theorem readsAfter_lower_head (ev : Ev) (rest : List Ev) (q r : Nat) (st : Step)
    (hst : st = (lower (ev :: rest) q r).head (by cases ev <;> simp [lower])) :
    ∀ v ∈ st.readsAfter, (q ≤ v ∧ v < q + ev.requests) ∨ (∃ qv c e, ev = .store qv c e ∧ v = qv) := by
  intro v hv
  subst hst
  cases ev with
  | load x c => simp only [lower, List.head_cons, Zkvm.Step.readsAfter, List.mem_singleton] at hv; left; simp [Ev.requests]; omega
  | store qv c e =>
    simp only [lower, List.head_cons, Zkvm.Step.readsAfter, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with h1 | h1
    · left; simp only [Ev.requests]; omega
    · right; exact ⟨qv, c, e, rfl, h1⟩
  | call f ins outs =>
    simp only [lower, List.head_cons, Zkvm.Step.readsAfter, List.mem_append, List.mem_map, List.mem_range] at hv
    left; simp only [Ev.requests]
    rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

theorem lower_afterStable (q0 : Nat) : ∀ (evs : List Ev) (q r : Nat) (T : List Step),
    (∀ x ∈ loadVars evs, x < q0) → (∀ qv ∈ storeVars evs, qv < q0) → q0 ≤ q → StoresFresh evs →
    (∀ st' ∈ T, ∀ v, st'.ext.assigns v = true → v < q0 ∧ v ∉ storeVars evs) → AfterStable T →
    AfterStable (lower evs q r ++ T)
  | [], _, _, _, _, _, _, _, _, hT => hT
  | ev :: rest, q, r, T, hx, hqv, hq, hfresh, hTa, hT => by
    have hlater : ∀ st' ∈ lower rest (q + ev.requests) (r + ev.responses) ++ T, ∀ v,
        st'.ext.assigns v = true →
          q + ev.requests ≤ v ∨ v ∈ loadVars rest ∨ v ∈ storeVars rest ∨ (v < q0 ∧ v ∉ storeVars (ev :: rest)) := by
      intro st' hs v hv
      rcases List.mem_append.mp hs with hs | hs
      · rcases lower_assigns rest _ _ st' hs v hv with h | ⟨x, c, hm, rfl⟩ | ⟨qv, c, e, hm, rfl⟩
        · exact Or.inl h.1
        · exact Or.inr (Or.inl (mem_loadVars hm))
        · exact Or.inr (Or.inr (Or.inl (mem_storeVars hm)))
      · exact Or.inr (Or.inr (Or.inr (hTa st' hs v hv)))
    have hrest_eq : lower (ev :: rest) q r ++ T =
        (lower (ev :: rest) q r).head (by cases ev <;> simp [lower]) ::
          (lower rest (q + ev.requests) (r + ev.responses) ++ T) := by
      cases ev <;> simp [lower, Ev.requests, Ev.responses, Nat.add_assoc]
    rw [hrest_eq]
    refine ⟨?_, ?_⟩
    · intro v hv st' hs'
      cases hb : st'.ext.assigns v
      · rfl
      · exfalso
        have hl := hlater st' hs' v hb
        rcases readsAfter_lower_head ev rest q r _ rfl v hv with ⟨h1, h2⟩ | ⟨qv, c, e, rfl, rfl⟩
        · -- a request of this step: below every later request, above every program variable
          rcases hl with h | h | h | h
          · omega
          · have := hx v (by cases ev <;> simp only [loadVars] <;> first | exact List.mem_cons_of_mem _ h | exact h); omega
          · have := hqv v (by cases ev <;> simp only [storeVars] <;> first | exact List.mem_cons_of_mem _ h | exact h); omega
          · omega
        · -- this store's value variable
          simp only [StoresFresh] at hfresh
          have hqv0 : v < q0 := hqv v (by simp [storeVars])
          rcases hl with h | h | h | h
          · simp only [Ev.requests] at h; omega
          · exact hfresh.1 h
          · exact hfresh.2.1 h
          · exact h.2 (by simp [storeVars])
    · have hfr : StoresFresh rest := by cases ev <;> simp only [StoresFresh] at hfresh <;> first | exact hfresh | exact hfresh.2.2
      refine lower_afterStable q0 rest _ _ T (fun x hm => hx x ?_) (fun qv hm => hqv qv ?_) (by omega) hfr
        (fun st' hs v hv => ⟨(hTa st' hs v hv).1, fun hm => (hTa st' hs v hv).2 ?_⟩) hT
      · cases ev <;> simp only [loadVars] <;> first | exact List.mem_cons_of_mem _ hm | exact hm
      · cases ev <;> simp only [storeVars] <;> first | exact List.mem_cons_of_mem _ hm | exact hm
      · cases ev <;> simp only [storeVars] <;> first | exact List.mem_cons_of_mem _ hm | exact hm

theorem loadVars_append (a b : List Ev) : loadVars (a ++ b) = loadVars a ++ loadVars b := by
  induction a with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [loadVars, ih]

theorem storeVars_append (a b : List Ev) : storeVars (a ++ b) = storeVars a ++ storeVars b := by
  induction a with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [storeVars, ih]

theorem loadVars_loadsPlan (X C : Nat → Nat) (n : Nat) :
    loadVars (GlueSound.loadsPlan X C n) = (List.range n).map X := by
  simp only [GlueSound.loadsPlan]
  induction (List.range n) with
  | nil => rfl
  | cons i rest ih => simp [loadVars, ih]

theorem storeVars_loadsPlan (X C : Nat → Nat) (n : Nat) : storeVars (GlueSound.loadsPlan X C n) = [] := by
  simp only [GlueSound.loadsPlan]
  induction (List.range n) with
  | nil => rfl
  | cons i rest ih => simp [storeVars, ih]

theorem loadVars_storesPlan (X C : Nat → Nat) (E : Nat → FExp) (n : Nat) :
    loadVars (GlueSound.storesPlan X C E n) = [] := by
  simp only [GlueSound.storesPlan]
  induction (List.range n) with
  | nil => rfl
  | cons i rest ih => simp [loadVars, ih]

theorem storeVars_storesPlan (X C : Nat → Nat) (E : Nat → FExp) (n : Nat) :
    storeVars (GlueSound.storesPlan X C E n) = (List.range n).map X := by
  simp only [GlueSound.storesPlan]
  induction (List.range n) with
  | nil => rfl
  | cons i rest ih => simp [storeVars, ih]

theorem storeVars_plan (sh : Shape) : storeVars sh.plan = (List.range 5).map sh.vM := by
  rw [GlueSound.plan_eq]
  simp only [storeVars_append, storeVars_loadsPlan, storeVars_storesPlan, storeVars, List.nil_append,
    List.append_nil, List.cons_append]

theorem loadVars_plan (sh : Shape) : loadVars sh.plan =
    (List.range 5).map sh.vA ++ ((List.range 4).map sh.vH ++ ((List.range 4).map sh.vKH ++
      (sh.vOkP :: sh.vOkJ :: ((List.range sh.pw).map sh.vCp ++ [sh.vLast])))) := by
  rw [GlueSound.plan_eq]
  simp only [loadVars_append, loadVars_loadsPlan, loadVars_storesPlan, loadVars, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc]

/-- Distinct stores, none of them also a load, are fresh. -/
theorem storesFresh_of (evs : List Ev) (hnd : (storeVars evs).Nodup)
    (hdis : ∀ v ∈ storeVars evs, v ∉ loadVars evs) : StoresFresh evs := by
  induction evs with
  | nil => trivial
  | cons ev rest ih =>
    cases ev with
    | store qv c e =>
      simp only [storeVars, List.nodup_cons, loadVars] at hnd hdis
      refine ⟨hdis qv List.mem_cons_self, hnd.1, ih hnd.2 fun v hv => hdis v (List.mem_cons_of_mem _ hv)⟩
    | load x c =>
      simp only [storeVars, loadVars, List.mem_cons, not_or] at hnd hdis
      exact ih hnd fun v hv => (hdis v hv).2
    | call f ins outs =>
      simp only [storeVars, loadVars] at hnd hdis
      exact ih hnd hdis

theorem final_assigns (sh : Shape) (v : Nat) (h : (Step.pure (.assign Shape.vResult sh.mismatch)).ext.assigns v = true) :
    v = Shape.vResult := by
  simp only [Zkvm.Step.ext, FStmt.assigns, beq_iff_eq] at h
  exact h.symm

/-- **The passkey handlers may read the run's two ends**: for every shape, the handlers reading
each response from the initial state and each request and stored value from the final state
accept exactly when the step-time handlers do. -/
theorem passkey_run_eq_runF (sh : Shape) (H : Nat → List Word → List Word) (L : Layout) (e : MSt)
    (h : List Word × Bool) :
    (run H L sh.program e h).2 = runF H L.base e (run H L sh.program e h).1 sh.program h := by
  have hfr : sh.firstReq = 33 + 2 * sh.pw := rfl
  have hresp : sh.firstResp = sh.firstReq + sh.nReq := rfl
  -- every variable a step assigns is below the first response
  have hassign : ∀ st ∈ sh.program, ∀ v, st.ext.assigns v = true → v < sh.firstResp := by
    intro st hst v hv
    simp only [Shape.program, List.mem_append, List.mem_singleton] at hst
    rcases hst with hst | rfl
    · rcases lower_assigns sh.plan sh.firstReq sh.firstResp st hst v hv with h1 | ⟨x, c, hm, rfl⟩ | ⟨qv, c, ex, hm, rfl⟩
      · have : sh.nReq = (sh.plan.map Ev.requests).sum := rfl
        omega
      · have := plan_ok sh _ hm; simp only [Ev.Ok] at this; omega
      · have hmem := mem_storeVars hm
        rw [storeVars_plan] at hmem
        simp only [List.mem_map, List.mem_range] at hmem
        obtain ⟨i, hi, rfl⟩ := hmem
        simp only [Shape.vM]; omega
    · rw [final_assigns sh v hv]; simp only [Shape.vResult]; omega
  apply run_eq_runF H L e sh.program e h (fun _ _ _ _ => rfl)
  · intro st hst v hv st' hst'
    cases hb : st'.ext.assigns v
    · rfl
    · exfalso
      have h1 := hassign st' hst' v hb
      simp only [Shape.program, List.mem_append, List.mem_singleton] at hst
      rcases hst with hst | rfl
      · have := readsBefore_lower sh.plan sh.firstReq sh.firstResp st hst v hv; omega
      · simp [Zkvm.Step.readsBefore] at hv
  · apply lower_afterStable sh.firstReq sh.plan sh.firstReq sh.firstResp
    · intro x hx
      rw [loadVars_plan] at hx
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton,
        List.mem_nil_iff, or_false] at hx
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, rfl⟩ | rfl <;>
        simp only [Shape.vA, Shape.vH, Shape.vKH, Shape.vOkP, Shape.vOkJ, Shape.vCp, Shape.vLast] <;> omega
    · intro qv hq
      rw [storeVars_plan] at hq
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      simp only [Shape.vM]; omega
    · exact Nat.le_refl _
    · apply storesFresh_of
      · rw [storeVars_plan]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
          List.map_nil, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
          List.nodup_nil, Shape.vM]
        simp
      · intro v hv hl
        rw [storeVars_plan] at hv
        rw [loadVars_plan] at hl
        simp only [List.mem_map, List.mem_range] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton,
          List.mem_nil_iff, or_false] at hl
        rcases hl with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h | ⟨j, hj, h⟩ | h <;>
          simp only [Shape.vA, Shape.vH, Shape.vKH, Shape.vOkP, Shape.vOkJ, Shape.vCp, Shape.vLast,
            Shape.vM] at h <;> omega
    · intro st' hs v hv
      simp only [List.mem_singleton] at hs
      subst hs
      rw [final_assigns sh v hv, storeVars_plan]
      refine ⟨by simp only [Shape.vResult]; omega, ?_⟩
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro i _ h; simp only [Shape.vM, Shape.vResult] at h; omega
    · exact ⟨fun v hv => by simp [Zkvm.Step.readsAfter] at hv, trivial⟩

theorem runF_congr (H : Nat → List Word → List Word) (base : Word) (eI eF eF' : MSt) (hv : eF.vars = eF'.vars) :
    ∀ (P : List Step) (h : List Word × Bool), runF H base eI eF P h = runF H base eI eF' P h
  | [], _ => rfl
  | st :: rest, h => by
    show runF H base eI eF rest _ = runF H base eI eF' rest _
    rw [handle_congr H base st eI eF eI eF' h (fun _ _ => rfl) (fun v _ => by rw [hv])]
    exact runF_congr H base eI eF eF' hv rest _

/-- **The passkey chain, as the proof system reads it.** `passkey_sound_gates` with the handlers
reading every response from the state on the gate table's input rows and every request and stored
value from the state on its output rows: the two ends the wiring ties to the memory trace. -/
theorem passkey_sound_final (sh : Shape) (st : Statement) (base : Word) (mem : List Word)
    (resp : List Word) (k : Nat) (o x y : Nat → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hresp : resp.length = sh.nResp)
    (hsat : RowSat (rows (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program)))) o o x y)
    (hokIn : decodeWords o 0 (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hin : (decodeState (sh.layout 0) (decodeWords o 0 (nPorts (sh.layout 0)))).vars =
      inputVars sh st base resp)
    (hokOut : outputWords o (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)) (okPort (sh.layout 0)) = 1)
    (hres : (decodeState (sh.layout 0) (outputWords o
      (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length
      (nPorts (sh.layout 0)))).vars.getD Shape.vResult 1 = 0)
    (hhandlers : (runF (passkeyCalls sh) base
      (decodeState (sh.layout 0) (decodeWords o 0 (nPorts (sh.layout 0))))
      (decodeState (sh.layout 0) (outputWords o
        (regionGatesBit (fragRegion (sh.layout 0) (externalize sh.program))).length (nPorts (sh.layout 0))))
      sh.program (mem, true)).2 = true) :
    Relation st := by
  let L0 := sh.layout 0
  let L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
  let sIn := decodeState L0 (decodeWords o 0 (nPorts L0))
  obtain ⟨hwf, hb⟩ := externalize_wf sh L0 rfl
  obtain ⟨hvars, -⟩ := binary_mexec L0 (externalize sh.program) hwf hb o x y hsat hokIn
  have hfree : MemFree (externalize sh.program) := seqAll_ext_memFree sh.program (program_wf sh)
  have hmove := mexec_memFree L0 (extLayout L) (externalize sh.program) hfree true sIn sIn.mem
  rw [setMem_self] at hmove
  -- the run's final state has the output rows' variables
  have hfinal : (run (passkeyCalls sh) L sh.program sIn (mem, true)).1.vars =
      (decodeState L0 (outputWords o (regionGatesBit (fragRegion L0 (externalize sh.program))).length
        (nPorts L0))).vars := by
    rw [run_ext, show seqAll (sh.program.map Step.ext) = externalize sh.program from rfl, hmove,
      setMem_vars, hvars]
  refine passkey_sound_gates sh st base mem resp k o x y hpre hlt hlens hmem hbase hk hfit hresp hsat hokIn hin
    hokOut hres ?_
  rw [passkey_run_eq_runF sh (passkeyCalls sh) L sIn (mem, true)]
  rw [runF_congr _ _ _ _ _ hfinal]
  exact hhandlers

end PanZk.Passkey
