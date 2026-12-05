import PanZk.Zkvm.Events

/-! # Events inside conditionals

`PanZk.Zkvm.Events` puts loads and stores at statically known positions of a program: a `Step`
is an event or a memory-free statement, and a conditional with an event in an arm is not a
`Step`. Here an event may run under a *guard*, a variable holding `0` or not:

* `GStep.when g st` (for a load or store `st`) is, in the source semantics, the fragment's own
  `ite (var g) st skip`: under `mexec`'s enable bit a disabled load assigns nothing and a disabled
  store writes nothing. Its externalized statement is `ite (var g) st.ext skip`, still
  memory-free; its handler checks `st`'s event when `g ≠ 0` and does nothing otherwise.
* `grun_sound`: `run_sound` for programs of guarded steps.
* `flatIte_exec`: a conditional whose arms are one event each runs, in the source semantics,
  exactly as two fresh guard assignments (`gt := c ≠ 0`, `ge := c = 0`) followed by the two
  guarded events. So a conditional with events in its arms is externalized by that flattening,
  and `grun_sound` applies to it.

What the proof system does for a disabled event (an access that changes nothing: a read-only
cycle of a fixed cell, or a read-modify-write that writes back what it read) is the Rust wiring's
realization of "the handler does nothing", not a statement here. Loops with events (unrolling
`while` into its bound's copies, each copy's events guarded by that copy's live flag) are not
covered: `mloop`'s clock and `ok` bookkeeping per copy is not yet flattened.

`disabled_handler_would_accept_a_wrong_load`: a handler that ignores the guard and checks a
disabled load's response anyway refuses a run the source accepts (the disabled load's response
is whatever the variable held), so the guard in `GStep.handle` is needed. -/

namespace PanZk.Zkvm

open PanZk.Pancake PanZk.Compile

set_option autoImplicit false

/-! ## Disabled statements change nothing -/

/-- No `while`. -/
def LoopFree : FStmt → Prop
  | .skip | .assign _ _ | .store _ _ => True
  | .seq a b => LoopFree a ∧ LoopFree b
  | .ite _ t e => LoopFree t ∧ LoopFree e
  | .while _ _ _ => False

theorem selStore_false (a v : Word) : ∀ (m : List Word) (b : Word), selStore false m b a v = m
  | [], _ => rfl
  | x :: ms, b => by
    simp only [selStore, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [selStore_false a v ms (b + 8)]

/-- Under a false enable bit a loop-free statement leaves the state as it is. -/
theorem mexec_disabled (L : Layout) : ∀ t : FStmt, LoopFree t → ∀ s : MSt, mexec L t false s = s
  | .skip, _, _ => rfl
  | .assign _ _, _, s => by cases s; simp [mexec]
  | .store _ _, _, s => by cases s; simp [mexec, selStore_false]
  | .seq a b, h, s => by simp only [mexec, mexec_disabled L a h.1, mexec_disabled L b h.2]
  | .ite _ t e, h, s => by
    simp only [mexec, Bool.false_and, mexec_disabled L t h.1, mexec_disabled L e h.2]
    cases s; simp

/-- `ite (var g) t skip` is `t` under the enable bit `g ≠ 0`. -/
theorem mexec_ite_var (L : Layout) (g : Nat) (t : FStmt) (s : MSt) :
    mexec L (.ite (.var g) t .skip) true s = mexec L t (s.vars.getD g 0 != 0) s := by
  simp only [mexec, FExp.eval, Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_true]

/-! ## Guarded steps -/

/-- A load or a store. -/
def Step.IsEvent : Step → Prop
  | .load .. | .store .. => True
  | _ => False

/-- The variables a load or a store assigns. -/
def Step.writes : Step → List Nat
  | .load x q r _ => [x, q, r]
  | .store q qv _ _ => [q, qv]
  | _ => []

theorem Step.src_loopFree (st : Step) (h : st.IsEvent) : LoopFree st.src := by
  cases st <;> simp_all [Step.IsEvent, Step.src, LoopFree]

theorem Step.ext_loopFree (st : Step) (h : st.IsEvent) : LoopFree st.ext := by
  cases st <;> simp_all [Step.IsEvent, Step.ext, LoopFree]

theorem Step.exec_event (H : Nat → List Word → List Word) (L : Layout) (st : Step) (h : st.IsEvent)
    (s : MSt) : st.exec H L s = mexec L st.src true s := by
  cases st <;> simp_all [Step.IsEvent, Step.exec]

/-- A step, or a load or store under a guard variable. -/
inductive GStep where
  | step (st : Step)
  | when (g : Nat) (st : Step)

def GStep.WF : GStep → Prop
  | .step st => st.WF
  | .when g st => st.WF ∧ st.IsEvent ∧ g ∉ st.writes

/-- The source semantics: a guarded event is the fragment's `ite (var g) st skip`. -/
def GStep.exec (H : Nat → List Word → List Word) (L : Layout) : GStep → MSt → MSt
  | .step st, s => st.exec H L s
  | .when g st, s => mexec L (.ite (.var g) st.src .skip) true s

def GStep.ext : GStep → FStmt
  | .step st => st.ext
  | .when g st => .ite (.var g) st.ext .skip

/-- The handlers: a guarded event is checked when its guard is nonzero, and skipped otherwise. -/
def GStep.handle (H : Nat → List Word → List Word) (base : Word) :
    GStep → MSt → MSt → List Word × Bool → List Word × Bool
  | .step st, e, e', h => st.handle H base e e' h
  | .when g st, e, e', h => if e.vars.getD g 0 != 0 then st.handle H base e e' h else h

def gexecAll (H : Nat → List Word → List Word) (L : Layout) : List GStep → MSt → MSt
  | [], s => s
  | st :: rest, s => gexecAll H L rest (st.exec H L s)

def grun (H : Nat → List Word → List Word) (L : Layout) :
    List GStep → MSt → List Word × Bool → MSt × (List Word × Bool)
  | [], e, h => (e, h)
  | st :: rest, e, h =>
    let e' := mexec (extLayout L) st.ext true e
    grun H L rest e' (st.handle H L.base e e' h)

theorem ghandle_ok (H : Nat → List Word → List Word) (base : Word) (st : GStep) (e e' : MSt)
    (mem : List Word) (ok : Bool) (h : (st.handle H base e e' (mem, ok)).2 = true) : ok = true := by
  cases st with
  | step st => exact handle_ok H base st e e' mem ok h
  | when g st =>
    simp only [GStep.handle] at h
    split at h
    · exact handle_ok H base st e e' mem ok h
    · exact h

/-- `step_sound` for guarded steps. -/
theorem gstep_sound (H : Nat → List Word → List Word) (L : Layout) (st : GStep) (hwf : st.WF) (e : MSt)
    (mem : List Word)
    (h : (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, true)).2 = true) :
    st.exec H L (setMem e mem) =
      setMem (mexec (extLayout L) st.ext true e)
        (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, true)).1 := by
  cases st with
  | step st => exact step_sound H L st hwf e mem h
  | when g st =>
    obtain ⟨hst, hev, _⟩ := hwf
    simp only [GStep.exec, GStep.ext, GStep.handle] at h ⊢
    rw [mexec_ite_var, mexec_ite_var] at *
    simp only [setMem_vars] at *
    by_cases hg : (e.vars.getD g 0 != 0) = true
    · simp only [hg, ↓reduceIte] at h ⊢
      rw [← Step.exec_event H L st hev]
      exact step_sound H L st hst e mem h
    · simp only [Bool.not_eq_true] at hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      rw [mexec_disabled L st.src (Step.src_loopFree st hev),
        mexec_disabled (extLayout L) st.ext (Step.ext_loopFree st hev)]

theorem grun_sound_aux (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (P : List GStep), (∀ st ∈ P, st.WF) → ∀ (e : MSt) (mem : List Word) (ok : Bool),
      (grun H L P e (mem, ok)).2.2 = true →
      ok = true ∧ gexecAll H L P (setMem e mem) =
        setMem (grun H L P e (mem, ok)).1 (grun H L P e (mem, ok)).2.1
  | [], _, _, _, _, h => ⟨h, rfl⟩
  | st :: rest, hP, e, mem, ok, h => by
    have ih := grun_sound_aux H L rest (fun s hs => hP s (List.mem_cons_of_mem st hs))
      (mexec (extLayout L) st.ext true e)
      (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, ok)).1
      (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, ok)).2 h
    have hok : ok = true := ghandle_ok H L.base st e _ mem ok ih.1
    subst hok
    refine ⟨rfl, ?_⟩
    show gexecAll H L rest (st.exec H L (setMem e mem)) = _
    rw [gstep_sound H L st (hP st List.mem_cons_self) e mem ih.1]
    exact ih.2

/-- **Soundness of externalization with guarded events.** If the handlers accept every step of
the externalized run, the source program (with each guarded event as the fragment's
conditional) run on the handlers' initial memory ends in the externalized run's final state with
the handlers' final memory. -/
theorem grun_sound (H : Nat → List Word → List Word) (L : Layout) (P : List GStep)
    (hP : ∀ st ∈ P, st.WF) (e : MSt) (mem : List Word)
    (h : (grun H L P e (mem, true)).2.2 = true) :
    gexecAll H L P (setMem e mem) =
      setMem (grun H L P e (mem, true)).1 (grun H L P e (mem, true)).2.1 :=
  (grun_sound_aux H L P hP e mem true h).2

/-! ## Flattening a conditional with an event in each arm -/

/-- `e` reads variable `j`. -/
def _root_.PanZk.Compile.FExp.ReadsVar (j : Nat) : FExp → Prop
  | .const _ => False
  | .var i => i = j
  | .load a => a.ReadsVar j
  | .op _ a b | .mul a b | .cmp _ a b => a.ReadsVar j ∨ b.ReadsVar j
  | .shift _ a _ => a.ReadsVar j

/-- An expression's value depends only on the variables it reads and on the memory. -/
theorem eval_congr (L : Layout) (s s' : MSt) (hm : s'.mem = s.mem) :
    ∀ c : FExp, (∀ j, c.ReadsVar j → s'.vars.getD j 0 = s.vars.getD j 0) → c.eval L s' = c.eval L s
  | .const _, _ => rfl
  | .var i, h => by simp only [FExp.eval, h i rfl]
  | .load a, h => by simp only [FExp.eval, eval_congr L s s' hm a h, hm]
  | .op _ a b, h => by
    simp only [FExp.eval, eval_congr L s s' hm a (fun j hj => h j (Or.inl hj)),
      eval_congr L s s' hm b (fun j hj => h j (Or.inr hj))]
  | .mul a b, h => by
    simp only [FExp.eval, eval_congr L s s' hm a (fun j hj => h j (Or.inl hj)),
      eval_congr L s s' hm b (fun j hj => h j (Or.inr hj))]
  | .cmp _ a b, h => by
    simp only [FExp.eval, eval_congr L s s' hm a (fun j hj => h j (Or.inl hj)),
      eval_congr L s s' hm b (fun j hj => h j (Or.inr hj))]
  | .shift _ a _, h => by simp only [FExp.eval, eval_congr L s s' hm a h]

/-- A load or store, enabled or not, leaves every variable it does not assign. -/
theorem src_preserves (L : Layout) (st : Step) (hev : st.IsEvent) (j : Nat) (hj : j ∉ st.writes)
    (en : Bool) (s : MSt) : (mexec L st.src en s).vars.getD j 0 = s.vars.getD j 0 := by
  cases st with
  | load x q r a =>
    simp only [Step.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨hx, hq, hr⟩ := hj
    cases en <;> simp only [Step.src, mexec, Bool.false_eq_true, ↓reduceIte] <;>
      simp [Ne.symm hx, Ne.symm hq, Ne.symm hr]
  | store q qv a v =>
    simp only [Step.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨hq, hqv⟩ := hj
    cases en <;> simp only [Step.src, mexec, Bool.false_eq_true, ↓reduceIte] <;>
      simp [Ne.symm hq, Ne.symm hqv]
  | pure _ => exact hev.elim
  | call _ _ _ _ => exact hev.elim

/-- `c ≠ 0` and `c = 0` as `0`/`1` words. -/
def nzE (c : FExp) : FExp := .cmp .NotEqual c (.const 0)
def zE (c : FExp) : FExp := .cmp .Equal c (.const 0)

/-- The flattening of `ite c T E` for events `T`, `E`: compute both guards, then run each event
under its guard. -/
def flatIte (gt ge : Nat) (c : FExp) (T E : Step) : List GStep :=
  [.step (.pure (.assign gt (nzE c))), .step (.pure (.assign ge (zE c))), .when gt T, .when ge E]

theorem boolWord_ne_zero (b : Bool) : (boolWord b != 0) = b := by cases b <;> decide

theorem getD_set_same {α : Type} (d : α) (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD, List.getElem?_set_self h]

/-- **Flattening is exact.** The flattened steps run, in the source semantics, as the conditional
with the two guard assignments in front of it. With `gt`, `ge` fresh (not read by `c`, not
assigned by the events) the conditional's own effect is unchanged by them. -/
theorem flatIte_exec (H : Nat → List Word → List Word) (L : Layout) (gt ge : Nat) (c : FExp)
    (T E : Step) (hT : T.IsEvent) (hne : gt ≠ ge) (hcg : ¬ c.ReadsVar gt) (hce : ¬ c.ReadsVar ge)
    (hTe : ge ∉ T.writes) (s : MSt) (hgl : gt < s.vars.length) (hgel : ge < s.vars.length) :
    gexecAll H L (flatIte gt ge c T E) s =
      mexec L (.seq (.assign gt (nzE c)) (.seq (.assign ge (zE c)) (.ite c T.src E.src))) true s := by
  -- The state after the two guard assignments, and `c` there.
  let s1 := mexec L (.assign gt (nzE c)) true s
  let s2 := mexec L (.assign ge (zE c)) true s1
  have hc1 : c.eval L s1 = c.eval L s := eval_congr L s s1 rfl c fun j hj => by
    have : j ≠ gt := fun h => hcg (h ▸ hj)
    simp [s1, mexec, Ne.symm this]
  have hc2 : c.eval L s2 = c.eval L s := by
    rw [← hc1]
    exact eval_congr L s1 s2 rfl c fun j hj => by
      have : j ≠ ge := fun h => hce (h ▸ hj)
      simp [s2, mexec, Ne.symm this]
  have hgt : (s2.vars.getD gt 0 != 0) = ((c.eval L s).1 != 0) := by
    have e1 : s2.vars.getD gt 0 = s1.vars.getD gt 0 := by simp [s2, mexec, Ne.symm hne]
    rw [e1]
    simp only [s1, mexec, ↓reduceIte, nzE, FExp.eval, wordCmp]
    rw [getD_set_same 0 _ _ _ hgl, boolWord_ne_zero]
  have hge : (s2.vars.getD ge 0 != 0) = !((c.eval L s).1 != 0) := by
    simp only [s2, mexec, ↓reduceIte, zE, FExp.eval, wordCmp, hc1]
    have hl : ge < s1.vars.length := by simp [s1, mexec, hgel]
    rw [getD_set_same 0 _ _ _ hl, boolWord_ne_zero]
    simp [bne]
  have hok : { s2 with ok := s2.ok && (!true || (c.eval L s2).2) } = s2 := by
    rw [hc2]
    have : s2.ok = ((s.ok && ((c.eval L s).2 && true)) && ((c.eval L s1).2 && true)) := rfl
    rw [hc1] at this
    have hb : (s2.ok && (!true || (c.eval L s).2)) = s2.ok := by
      rw [this]; cases (c.eval L s).2 <;> simp
    rw [hb]
  show mexec L (.ite (.var ge) E.src .skip) true (mexec L (.ite (.var gt) T.src .skip) true s2) =
    mexec L (.ite c T.src E.src) true s2
  rw [mexec_ite_var, mexec_ite_var, hgt, src_preserves L T hT ge hTe, hge]
  simp only [mexec, Bool.true_and]
  rw [hok, hc2]

/-! ## The guard in the handler is needed -/

/-- One cell holding `7`; variables `g = 0`, `x`, `q = 0`, and `r = 5`, a response that is not the
cell's value. -/
def guardLayout : Layout := { nvars := 4, ncells := 1, base := 0 }
def guardState : MSt := { vars := [0, 0, 0, 5], mem := [], clock := 0, ok := true }
def guardStep : Step := .load 1 2 3 (.const 0)

/-- **A disabled load is not checked.** With its guard `0` the source semantics leaves the state as
it is and the guarded handler accepts; a handler that checked the load anyway would refuse the run,
because the disabled load's response variable holds whatever it held (`5`, not the cell's `7`). -/
theorem disabled_load_is_accepted_and_an_unguarded_handler_refuses_it :
    let e' := mexec (extLayout guardLayout) (GStep.when 0 guardStep).ext true guardState
    (GStep.when 0 guardStep).exec (fun _ x => x) guardLayout (setMem guardState [7]) = setMem guardState [7] ∧
      ((GStep.when 0 guardStep).handle (fun _ x => x) guardLayout.base guardState e' ([7], true)).2 = true ∧
      (guardStep.handle (fun _ x => x) guardLayout.base guardState e' ([7], true)).2 = false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Multi-event arms and nested conditionals -/

/-- Flatten a conditional whose arms are arbitrary lists of events (`Step.IsEvent`). -/
def flatIteSteps (gt ge : Nat) (c : FExp) (Ts Es : List Step) : List GStep :=
  [.step (.pure (.assign gt (nzE c))), .step (.pure (.assign ge (zE c)))] ++
    Ts.map (.when gt) ++ Es.map (.when ge)

theorem gexecAll_append (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (a b : List GStep) (s : MSt), gexecAll H L (a ++ b) s = gexecAll H L b (gexecAll H L a s)
  | [], _, _ => rfl
  | st :: rest, b, s => gexecAll_append H L rest b (st.exec H L s)

/-- Running a list of events all guarded by `g` (which none of them writes) equals running their
sequence under the enable bit `g ≠ 0`. -/
theorem gexecAll_map_when (H : Nat → List Word → List Word) (L : Layout) (g : Nat) :
    ∀ (ps : List Step), (∀ st ∈ ps, st.IsEvent ∧ g ∉ st.writes) → ∀ s : MSt,
      gexecAll H L (ps.map (.when g)) s =
        mexec L (seqAll (ps.map Step.src)) (s.vars.getD g 0 != 0) s
  | [], _, _ => rfl
  | st :: rest, hps, s => by
    obtain ⟨hev, hnw⟩ := hps st List.mem_cons_self
    have ih := gexecAll_map_when H L g rest (fun t ht => hps t (List.mem_cons_of_mem st ht))
      (mexec L st.src (s.vars.getD g 0 != 0) s)
    show gexecAll H L (rest.map (.when g)) (mexec L (.ite (.var g) st.src .skip) true s) =
      mexec L (seqAll (rest.map Step.src)) (s.vars.getD g 0 != 0) (mexec L st.src (s.vars.getD g 0 != 0) s)
    rw [mexec_ite_var, ih, src_preserves L st hev g hnw]

theorem seqAll_preserves (L : Layout) (j : Nat) :
    ∀ (ps : List Step), (∀ st ∈ ps, st.IsEvent ∧ j ∉ st.writes) → ∀ (en : Bool) (s : MSt),
      (mexec L (seqAll (ps.map Step.src)) en s).vars.getD j 0 = s.vars.getD j 0
  | [], _, _, _ => rfl
  | st :: rest, hps, en, s => by
    obtain ⟨hev, hnw⟩ := hps st List.mem_cons_self
    simp only [List.map_cons, seqAll, mexec]
    rw [seqAll_preserves L j rest (fun t ht => hps t (List.mem_cons_of_mem st ht)) en,
      src_preserves L st hev j hnw]

/-- **Multi-event flattening is exact.** A conditional with arbitrary sequences of loads and stores
in both arms runs identically to two guard assignments followed by the guarded event lists. -/
theorem flatIteSteps_exec (H : Nat → List Word → List Word) (L : Layout) (gt ge : Nat) (c : FExp)
    (Ts Es : List Step)
    (hT : ∀ st ∈ Ts, st.IsEvent ∧ gt ∉ st.writes ∧ ge ∉ st.writes)
    (hE : ∀ st ∈ Es, st.IsEvent ∧ ge ∉ st.writes)
    (hne : gt ≠ ge) (hcg : ¬ c.ReadsVar gt) (hce : ¬ c.ReadsVar ge)
    (s : MSt) (hgl : gt < s.vars.length) (hgel : ge < s.vars.length) :
    gexecAll H L (flatIteSteps gt ge c Ts Es) s =
      mexec L (.seq (.assign gt (nzE c))
        (.seq (.assign ge (zE c))
          (.ite c (seqAll (Ts.map Step.src)) (seqAll (Es.map Step.src))))) true s := by
  let s1 := mexec L (.assign gt (nzE c)) true s
  let s2 := mexec L (.assign ge (zE c)) true s1
  have hc1 : c.eval L s1 = c.eval L s := eval_congr L s s1 rfl c fun j hj => by
    have : j ≠ gt := fun h => hcg (h ▸ hj)
    simp [s1, mexec, Ne.symm this]
  have hc2 : c.eval L s2 = c.eval L s := by
    rw [← hc1]
    exact eval_congr L s1 s2 rfl c fun j hj => by
      have : j ≠ ge := fun h => hce (h ▸ hj)
      simp [s2, mexec, Ne.symm this]
  have hgt : (s2.vars.getD gt 0 != 0) = ((c.eval L s).1 != 0) := by
    have e1 : s2.vars.getD gt 0 = s1.vars.getD gt 0 := by simp [s2, mexec, Ne.symm hne]
    rw [e1]
    simp only [s1, mexec, ↓reduceIte, nzE, FExp.eval, wordCmp]
    rw [getD_set_same 0 _ _ _ hgl, boolWord_ne_zero]
  have hge : (s2.vars.getD ge 0 != 0) = !((c.eval L s).1 != 0) := by
    simp only [s2, mexec, ↓reduceIte, zE, FExp.eval, wordCmp, hc1]
    have hl : ge < s1.vars.length := by simp [s1, mexec, hgel]
    rw [getD_set_same 0 _ _ _ hl, boolWord_ne_zero]
    simp [bne]
  have hok : { s2 with ok := s2.ok && (!true || (c.eval L s2).2) } = s2 := by
    rw [hc2]
    have : s2.ok = ((s.ok && ((c.eval L s).2 && true)) && ((c.eval L s1).2 && true)) := rfl
    rw [hc1] at this
    have hb : (s2.ok && (!true || (c.eval L s).2)) = s2.ok := by
      rw [this]; cases (c.eval L s).2 <;> simp
    rw [hb]
  unfold flatIteSteps
  rw [gexecAll_append, gexecAll_append]
  show gexecAll H L (Es.map (.when ge)) (gexecAll H L (Ts.map (.when gt)) s2) =
    mexec L (.ite c (seqAll (Ts.map Step.src)) (seqAll (Es.map Step.src))) true s2
  rw [gexecAll_map_when H L gt Ts (fun st h => ⟨(hT st h).1, (hT st h).2.1⟩),
    gexecAll_map_when H L ge Es hE,
    seqAll_preserves L ge Ts (fun st h => ⟨(hT st h).1, (hT st h).2.2⟩), hgt, hge]
  simp only [mexec, Bool.true_and]
  rw [hok, hc2]

/-- Composed guard expressions for nested conditionals under an outer guard variable `gOuter`:
`(gOuter ≠ 0) & (c ≠ 0)` and `(gOuter ≠ 0) & (c = 0)`. -/
def andNzE (gOuter : Nat) (c : FExp) : FExp :=
  .op .And (nzE (.var gOuter)) (nzE c)

def andZE (gOuter : Nat) (c : FExp) : FExp :=
  .op .And (nzE (.var gOuter)) (zE c)

/-- Flatten a nested conditional under an outer guard variable `gOuter`. -/
def flatNestedIte (gOuter gt ge : Nat) (c : FExp) (Ts Es : List Step) : List GStep :=
  [.step (.pure (.assign gt (andNzE gOuter c))), .step (.pure (.assign ge (andZE gOuter c)))] ++
    Ts.map (.when gt) ++ Es.map (.when ge)

theorem boolWord_and (a b : Bool) : (boolWord a &&& boolWord b != 0) = (a && b) := by
  cases a <;> cases b <;> decide

theorem eval_defined_memFree (L : Layout) (st : MSt) : ∀ c : FExp, MemFreeE c → (c.eval L st).2 = true
  | .const _, _ | .var _, _ => rfl
  | .load _, h => h.elim
  | .op _ a b, h | .mul a b, h | .cmp _ a b, h => by
    simp [FExp.eval, eval_defined_memFree L st a h.1, eval_defined_memFree L st b h.2]
  | .shift _ a _, h => eval_defined_memFree L st a h

/-- **Nested conditional flattening is exact.** Under outer guard `gOuter`, composing
`gOuter ≠ 0` with `c ≠ 0` and `c = 0` matches `mexec` of `ite c Ts Es` under enable bit
`gOuter ≠ 0` (when `c` is memory-free). -/
theorem flatNestedIte_exec (H : Nat → List Word → List Word) (L : Layout)
    (gOuter gt ge : Nat) (c : FExp) (Ts Es : List Step)
    (hcmf : MemFreeE c)
    (hT : ∀ st ∈ Ts, st.IsEvent ∧ gt ∉ st.writes ∧ ge ∉ st.writes)
    (hE : ∀ st ∈ Es, st.IsEvent ∧ ge ∉ st.writes)
    (hne : gt ≠ ge) (hgo1 : gOuter ≠ gt) (hgo2 : gOuter ≠ ge)
    (hcg : ¬ c.ReadsVar gt) (hce : ¬ c.ReadsVar ge)
    (s : MSt) (hgl : gt < s.vars.length) (hgel : ge < s.vars.length) :
    gexecAll H L (flatNestedIte gOuter gt ge c Ts Es) s =
      mexec L (.seq (.assign gt (andNzE gOuter c))
        (.seq (.assign ge (andZE gOuter c))
          (.ite (.var gOuter) (.ite c (seqAll (Ts.map Step.src)) (seqAll (Es.map Step.src))) .skip)))
        true s := by
  have hcdef : ∀ st : MSt, (c.eval L st).2 = true := fun st => eval_defined_memFree L st c hcmf
  let s1 := mexec L (.assign gt (andNzE gOuter c)) true s
  let s2 := mexec L (.assign ge (andZE gOuter c)) true s1
  have hc1 : c.eval L s1 = c.eval L s := eval_congr L s s1 rfl c fun j hj => by
    have : j ≠ gt := fun h => hcg (h ▸ hj)
    simp [s1, mexec, Ne.symm this]
  have hc2 : c.eval L s2 = c.eval L s := by
    rw [← hc1]
    exact eval_congr L s1 s2 rfl c fun j hj => by
      have : j ≠ ge := fun h => hce (h ▸ hj)
      simp [s2, mexec, Ne.symm this]
  have hgo1' : s1.vars.getD gOuter 0 = s.vars.getD gOuter 0 := by simp [s1, mexec, Ne.symm hgo1]
  have hgo2' : s2.vars.getD gOuter 0 = s.vars.getD gOuter 0 := by
    rw [← hgo1']; simp [s2, mexec, Ne.symm hgo2]
  have hgt : (s2.vars.getD gt 0 != 0) = ((s.vars.getD gOuter 0 != 0) && ((c.eval L s).1 != 0)) := by
    have e1 : s2.vars.getD gt 0 = s1.vars.getD gt 0 := by simp [s2, mexec, Ne.symm hne]
    rw [e1]
    simp only [s1, mexec, ↓reduceIte, andNzE, nzE, FExp.eval, binopW, wordCmp]
    rw [getD_set_same 0 _ _ _ hgl, boolWord_and]
  have hge : (s2.vars.getD ge 0 != 0) = ((s.vars.getD gOuter 0 != 0) && !((c.eval L s).1 != 0)) := by
    simp only [s2, mexec, ↓reduceIte, andZE, nzE, zE, FExp.eval, binopW, wordCmp, hc1, hgo1']
    have hl : ge < s1.vars.length := by simp [s1, mexec, hgel]
    rw [getD_set_same 0 _ _ _ hl, boolWord_and]
    simp [bne]
  unfold flatNestedIte
  rw [gexecAll_append, gexecAll_append]
  show gexecAll H L (Es.map (.when ge)) (gexecAll H L (Ts.map (.when gt)) s2) =
    mexec L (.ite (.var gOuter) (.ite c (seqAll (Ts.map Step.src)) (seqAll (Es.map Step.src))) .skip) true s2
  rw [mexec_ite_var, hgo2',
    gexecAll_map_when H L gt Ts (fun st h => ⟨(hT st h).1, (hT st h).2.1⟩),
    gexecAll_map_when H L ge Es hE,
    seqAll_preserves L ge Ts (fun st h => ⟨(hT st h).1, (hT st h).2.2⟩), hgt, hge]
  simp only [mexec, hc2, hcdef s, Bool.or_true, Bool.and_true]

end PanZk.Zkvm
