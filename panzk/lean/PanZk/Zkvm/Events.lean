import PanZk.Compile.FragSem

/-! # Effects as events

The compiler of `PanZk.Compile` proves memory inside the circuit: a load is a chain of
multiplexers over every cell. The semantic zkVM (`docs/SEMANTIC_ZKVM.md`) instead treats a load,
a store and a coprocessor call as *events* answered outside the circuit: the compiled program
computes *requests* (an address, a value to store) into variables of its own and reads
*responses* (a loaded value) from variables it never assigns, and a memory argument and the
coprocessors check that the responses answer the requests.

A program is a list of `Step`s:

* `pure s`: a memory-free statement of the compiled fragment;
* `load x q r a`: `q := a; r := Load q; x := r`;
* `store q qv a v`: `q := a; qv := v; Store q qv`;
* `call f pre qin qout`: run the memory-free `pre` (which computes the request variables), read
  the cells addressed by the variables `qin`, apply coprocessor `f`'s function `H f`, and write
  its result to the cells addressed by the variables `qout`. Like crepLang's `ExtCall` its
  pointers are variables; it is not otherwise related to `ExtCall` here.

`Step.exec` is the source semantics: the fragment's own `mexec` for the first three (so
`mexec_sound` relates them to `Crep.evaluate`), and a direct definition for `call`.

`Step.ext` is the externalized statement, memory-free in every case: a load becomes
`q := a; x := r`. `Step.handle` is what the handlers check for one step, on a memory of their
own: for a load, that the address in `q` hits a cell whose value is the response in `r`.

* `run_sound`: if the handlers accept every step of the externalized run, the source program
  run on the handlers' initial memory ends in the externalized run's final state with the
  handlers' final memory.
* `run_ext`: the externalized run is `mexec` of one memory-free statement, the one the
  compiler compiles.
* `execAll_eq_mexec`: a program without calls is `mexec` of one statement of the fragment.
* teeth: a handler that does not compare the response accepts a run whose loaded value is
  wrong; one that does rejects it. -/

namespace PanZk.Zkvm

open PanZk.Pancake PanZk.Compile

set_option autoImplicit false

/-! ## Memory-free code -/

def MemFreeE : FExp → Prop
  | .const _ | .var _ => True
  | .load _ => False
  | .op _ a b | .mul a b | .cmp _ a b => MemFreeE a ∧ MemFreeE b
  | .shift _ a _ => MemFreeE a

def MemFree : FStmt → Prop
  | .skip => True
  | .assign _ e => MemFreeE e
  | .store _ _ => False
  | .seq a b => MemFree a ∧ MemFree b
  | .ite c t e => MemFreeE c ∧ MemFree t ∧ MemFree e
  | .while _ c b => MemFreeE c ∧ MemFree b

/-- `s` with its memory replaced. -/
def setMem (s : MSt) (m : List Word) : MSt := { s with mem := m }

@[simp] theorem setMem_vars (s : MSt) (m : List Word) : (setMem s m).vars = s.vars := rfl
@[simp] theorem setMem_mem (s : MSt) (m : List Word) : (setMem s m).mem = m := rfl
@[simp] theorem setMem_clock (s : MSt) (m : List Word) : (setMem s m).clock = s.clock := rfl
@[simp] theorem setMem_ok (s : MSt) (m : List Word) : (setMem s m).ok = s.ok := rfl

/-- A memory-free expression has the same value under any layout and memory. -/
theorem eval_memFree (L L' : Layout) (s : MSt) (m : List Word) :
    ∀ e : FExp, MemFreeE e → e.eval L' (setMem s m) = e.eval L s
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .load _, h => h.elim
  | .op _ a b, h => by
    simp only [FExp.eval, eval_memFree L L' s m a h.1, eval_memFree L L' s m b h.2]
  | .mul a b, h => by
    simp only [FExp.eval, eval_memFree L L' s m a h.1, eval_memFree L L' s m b h.2]
  | .cmp _ a b, h => by
    simp only [FExp.eval, eval_memFree L L' s m a h.1, eval_memFree L L' s m b h.2]
  | .shift _ a _, h => by
    simp only [FExp.eval, eval_memFree L L' s m a h]

/-- The state a loop iteration hands to its body. -/
def loopPre (L : Layout) (c : FExp) (en : Bool) (s : MSt) : MSt :=
  { s with
    ok := s.ok && (!en || (c.eval L s).2) && (!(en && (c.eval L s).1 != 0) || s.clock != 0)
    clock := if en && (c.eval L s).1 != 0 then s.clock - 1 else s.clock }

theorem mloop_succ (L : Layout) (c : FExp) (body : Bool → MSt → MSt) (n : Nat) (en : Bool)
    (s : MSt) :
    mloop L c body (n + 1) en s =
      mloop L c body n (en && (c.eval L s).1 != 0) (body (en && (c.eval L s).1 != 0) (loopPre L c en s)) :=
  rfl

theorem loopPre_setMem (L L' : Layout) (c : FExp) (hc : MemFreeE c) (en : Bool) (s : MSt)
    (m : List Word) : loopPre L' c en (setMem s m) = setMem (loopPre L c en s) m := by
  simp only [loopPre, eval_memFree L L' s m c hc]
  rfl

theorem mloop_memFree (L L' : Layout) (c : FExp) (hc : MemFreeE c) (body body' : Bool → MSt → MSt)
    (hb : ∀ (en : Bool) (s : MSt) (m : List Word), body' en (setMem s m) = setMem (body en s) m) :
    ∀ (n : Nat) (en : Bool) (s : MSt) (m : List Word),
      mloop L' c body' n en (setMem s m) = setMem (mloop L c body n en s) m
  | 0, en, s, m => by
    simp only [mloop, eval_memFree L L' s m c hc]
    rfl
  | n + 1, en, s, m => by
    rw [mloop_succ, mloop_succ, loopPre_setMem L L' c hc, eval_memFree L L' s m c hc, hb,
      mloop_memFree L L' c hc body body' hb n]

/-- The state a conditional hands to its arms. -/
def itePre (L : Layout) (c : FExp) (en : Bool) (s : MSt) : MSt :=
  { s with ok := s.ok && (!en || (c.eval L s).2) }

theorem mexec_ite (L : Layout) (c : FExp) (t e : FStmt) (en : Bool) (s : MSt) :
    mexec L (.ite c t e) en s =
      mexec L e (en && !((c.eval L s).1 != 0)) (mexec L t (en && (c.eval L s).1 != 0) (itePre L c en s)) :=
  rfl

theorem itePre_setMem (L L' : Layout) (c : FExp) (hc : MemFreeE c) (en : Bool) (s : MSt)
    (m : List Word) : itePre L' c en (setMem s m) = setMem (itePre L c en s) m := by
  simp only [itePre, eval_memFree L L' s m c hc]
  rfl

/-- A memory-free statement runs the same under any layout and memory, and leaves the memory
alone. -/
theorem mexec_memFree (L L' : Layout) : ∀ p : FStmt, MemFree p →
    ∀ (en : Bool) (s : MSt) (m : List Word), mexec L' p en (setMem s m) = setMem (mexec L p en s) m
  | .skip, _, _, _, _ => rfl
  | .assign _ e, h, en, s, m => by
    simp only [mexec, eval_memFree L L' s m e h]
    rfl
  | .store _ _, h, _, _, _ => h.elim
  | .seq a b, h, en, s, m => by
    simp only [mexec, mexec_memFree L L' a h.1 en s m, mexec_memFree L L' b h.2]
  | .ite c t e, h, en, s, m => by
    rw [mexec_ite, mexec_ite, itePre_setMem L L' c h.1, eval_memFree L L' s m c h.1,
      mexec_memFree L L' t h.2.1, mexec_memFree L L' e h.2.2]
  | .while n c b, h, en, s, m => by
    simp only [mexec]
    exact mloop_memFree L L' c h.1 _ _ (mexec_memFree L L' b h.2) n en s m

/-! ## Steps -/

inductive Step where
  | pure (s : FStmt)
  | load (x q r : Nat) (a : FExp)
  | store (q qv : Nat) (a v : FExp)
  | call (f : Nat) (pre : FStmt) (qin qout : List Nat)

def Step.WF : Step → Prop
  | .pure s => MemFree s
  | .load x q r a => MemFreeE a ∧ q ≠ x ∧ q ≠ r
  | .store _ _ a v => MemFreeE a ∧ MemFreeE v
  | .call _ pre _ _ => MemFree pre

/-- Read the cells at `addrs`, and whether every address is a cell. -/
def loadCells (mem : List Word) (base : Word) : List Word → List Word × Bool
  | [] => ([], true)
  | a :: as =>
    let c := selLoad mem base a
    let r := loadCells mem base as
    (c.1 :: r.1, c.2 && r.2)

/-- Write `vals` to the cells at `addrs`, and whether there is one value per address and every
address is a cell. -/
def storeCells (base : Word) : List Word → List Word → List Word → List Word × Bool
  | mem, [], [] => (mem, true)
  | mem, a :: as, v :: vs =>
    let r := storeCells base (selStore true mem base a v) as vs
    (r.1, (selLoad mem base a).2 && r.2)
  | mem, _, _ => (mem, false)

/-- The effect of a call on the memory: `H` of the cells at `ins`, written to the cells at
`outs`. -/
def callMem (H : List Word → List Word) (base : Word) (mem : List Word) (ins outs : List Word) :
    List Word × Bool :=
  let i := loadCells mem base ins
  let o := storeCells base mem outs (H i.1)
  (o.1, i.2 && o.2)

/-- The values of the variables `qs`. -/
def readVars (s : MSt) (qs : List Nat) : List Word := qs.map fun q => s.vars.getD q 0

/-- The statement of a step that is one, in the fragment with memory. -/
def Step.src : Step → FStmt
  | .pure s => s
  | .load x q r a => .seq (.assign q a) (.seq (.assign r (.load (.var q))) (.assign x (.var r)))
  | .store q qv a v => .seq (.assign q a) (.seq (.assign qv v) (.store (.var q) (.var qv)))
  | .call _ pre _ _ => pre

/-- The source semantics of a step, for the coprocessor functions `H`: call `f` applies `H f`. -/
def Step.exec (H : Nat → List Word → List Word) (L : Layout) : Step → MSt → MSt
  | .call f pre qin qout, s =>
    let s1 := mexec L pre true s
    let r := callMem (H f) L.base s1.mem (readVars s1 qin) (readVars s1 qout)
    { s1 with mem := r.1, ok := s1.ok && r.2 }
  | st, s => mexec L st.src true s

def execAll (H : Nat → List Word → List Word) (L : Layout) : List Step → MSt → MSt
  | [], s => s
  | st :: rest, s => execAll H L rest (st.exec H L s)

/-- The externalized statement of a step: memory-free, requests assigned, responses read. -/
def Step.ext : Step → FStmt
  | .pure s => s
  | .load x q r a => .seq (.assign q a) (.assign x (.var r))
  | .store q qv a v => .seq (.assign q a) (.assign qv v)
  | .call _ pre _ _ => pre

/-- What the handlers do for one step, given the externalized state before it (`e`) and after
it (`e'`): the memory after the step, and whether its requests and responses are consistent
with the memory before it. -/
def Step.handle (H : Nat → List Word → List Word) (base : Word) :
    Step → MSt → MSt → List Word × Bool → List Word × Bool
  | .pure _, _, _, h => h
  | .load _ q r _, e, e', (mem, ok) =>
    let c := selLoad mem base (e'.vars.getD q 0)
    (mem, ok && (c.2 && e.vars.getD r 0 == c.1))
  | .store q qv _ _, _, e', (mem, ok) =>
    let a := e'.vars.getD q 0
    (selStore true mem base a (e'.vars.getD qv 0), ok && (selLoad mem base a).2)
  | .call f _ qin qout, _, e', (mem, ok) =>
    let r := callMem (H f) base mem (readVars e' qin) (readVars e' qout)
    (r.1, ok && r.2)

/-- The layout of the externalized program: the same variables, no cells. -/
def extLayout (L : Layout) : Layout := { L with ncells := 0 }

/-- The externalized run with its handlers: each step's statement on the externalized state,
then the handlers on their memory. -/
def run (H : Nat → List Word → List Word) (L : Layout) :
    List Step → MSt → List Word × Bool → MSt × (List Word × Bool)
  | [], e, h => (e, h)
  | st :: rest, e, h =>
    let e' := mexec (extLayout L) st.ext true e
    run H L rest e' (st.handle H L.base e e' h)

/-! ## One step -/

theorem set_getD_self {α : Type} (d : α) : ∀ (l : List α) (i : Nat), l.set i (l.getD i d) = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    show a :: l.set i (l.getD i d) = a :: l
    rw [set_getD_self d l i]

theorem getD_set_ne {α : Type} (d : α) (l : List α) (i j : Nat) (v : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD, List.getElem?_set_ne h]

theorem handle_ok (H : Nat → List Word → List Word) (base : Word) (st : Step) (e e' : MSt)
    (mem : List Word) (ok : Bool) (h : (st.handle H base e e' (mem, ok)).2 = true) : ok = true := by
  cases st <;> simp only [Step.handle, Bool.and_eq_true] at h
  · exact h
  · exact h.1
  · exact h.1
  · exact h.1

/-- If the handlers accept a step, the source step on the handlers' memory ends in the
externalized state after the step with the handlers' memory after it. -/
theorem step_sound (H : Nat → List Word → List Word) (L : Layout) (st : Step) (hwf : st.WF) (e : MSt)
    (mem : List Word)
    (h : (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, true)).2 = true) :
    st.exec H L (setMem e mem) =
      setMem (mexec (extLayout L) st.ext true e)
        (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, true)).1 := by
  cases st with
  | pure s =>
    exact (mexec_memFree (extLayout L) L s hwf true e mem)
  | load x q r a =>
    obtain ⟨ha, hqx, hqr⟩ := hwf
    simp only [Step.handle, Step.ext, mexec, FExp.eval, Bool.true_and, Bool.and_eq_true,
      beq_iff_eq, Bool.not_true, Bool.false_or, ite_true, Bool.and_true] at h ⊢
    rw [getD_set_ne 0 _ x q _ (Ne.symm hqx)] at h
    obtain ⟨hhit, hval⟩ := h
    simp only [Step.exec, Step.src, mexec, FExp.eval, Bool.true_and, Bool.not_true,
      Bool.false_or, ite_true, Bool.and_true, setMem_vars, setMem_mem, setMem_ok,
      eval_memFree (extLayout L) L e mem a ha]
    have hr : (e.vars.set q (a.eval (extLayout L) e).1).getD r 0 = e.vars.getD r 0 :=
      getD_set_ne 0 _ q r _ hqr
    rw [← hval, ← hr, set_getD_self, hhit]
    simp [setMem]
  | store q qv a v =>
    obtain ⟨ha, hv⟩ := hwf
    simp only [Step.handle, Step.ext, mexec, Bool.true_and, Bool.not_true, Bool.false_or,
      ite_true] at h ⊢
    have hv' := eval_memFree (extLayout L) L
      ({ e with vars := e.vars.set q (a.eval (extLayout L) e).1,
                ok := e.ok && (a.eval (extLayout L) e).2 } : MSt) mem v hv
    simp only [setMem] at hv'
    simp only [Step.exec, Step.src, mexec, FExp.eval, Bool.not_true,
      Bool.false_or, ite_true, Bool.and_true, setMem_vars, setMem_mem, setMem_ok, setMem_clock,
      eval_memFree (extLayout L) L e mem a ha, hv', h]
    simp [setMem]
  | call f pre qin qout =>
    simp only [Step.handle, Step.ext, Bool.true_and, readVars] at h ⊢
    simp only [Step.exec, mexec_memFree (extLayout L) L pre hwf true e mem, setMem_mem,
      setMem_ok, readVars, setMem_vars, h, Bool.and_true]
    rfl

/-! ## The whole run -/

theorem run_sound_aux (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (P : List Step), (∀ st ∈ P, st.WF) → ∀ (e : MSt) (mem : List Word) (ok : Bool),
      (run H L P e (mem, ok)).2.2 = true →
      ok = true ∧ execAll H L P (setMem e mem) =
        setMem (run H L P e (mem, ok)).1 (run H L P e (mem, ok)).2.1
  | [], _, e, mem, ok, h => ⟨h, rfl⟩
  | st :: rest, hP, e, mem, ok, h => by
    have ih := run_sound_aux H L rest (fun s hs => hP s (List.mem_cons_of_mem st hs))
      (mexec (extLayout L) st.ext true e)
      (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, ok)).1
      (st.handle H L.base e (mexec (extLayout L) st.ext true e) (mem, ok)).2 h
    have hok : ok = true := handle_ok H L.base st e _ mem ok ih.1
    subst hok
    refine ⟨rfl, ?_⟩
    show execAll H L rest (st.exec H L (setMem e mem)) = _
    rw [step_sound H L st (hP st List.mem_cons_self) e mem ih.1]
    exact ih.2

/-- **Soundness of externalization.** If the handlers accept every step of the externalized
run from `e`, starting from the memory `mem`, then the source program run from `e` with that
memory ends in the externalized run's final state with the handlers' final memory. -/
theorem run_sound (H : Nat → List Word → List Word) (L : Layout) (P : List Step)
    (hP : ∀ st ∈ P, st.WF) (e : MSt) (mem : List Word)
    (h : (run H L P e (mem, true)).2.2 = true) :
    execAll H L P (setMem e mem) =
      setMem (run H L P e (mem, true)).1 (run H L P e (mem, true)).2.1 :=
  (run_sound_aux H L P hP e mem true h).2

/-- The steps as one statement. -/
def seqAll : List FStmt → FStmt
  | [] => .skip
  | s :: rest => .seq s (seqAll rest)

/-- The statement the compiler is given: every step externalized. -/
def externalize (P : List Step) : FStmt := seqAll (P.map Step.ext)

/-- The externalized run is `mexec` of one memory-free statement. -/
theorem run_ext (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (P : List Step) (e : MSt) (h : List Word × Bool),
      (run H L P e h).1 = mexec (extLayout L) (seqAll (P.map Step.ext)) true e
  | [], _, _ => rfl
  | st :: rest, e, h => by
    show (run H L rest _ _).1 = mexec (extLayout L) (seqAll (rest.map Step.ext)) true _
    exact run_ext H L rest _ _

theorem seqAll_ext_memFree : ∀ (P : List Step), (∀ st ∈ P, st.WF) →
    MemFree (seqAll (P.map Step.ext))
  | [], _ => trivial
  | st :: rest, hP => by
    refine ⟨?_, seqAll_ext_memFree rest (fun s hs => hP s (List.mem_cons_of_mem st hs))⟩
    have hwf := hP st List.mem_cons_self
    cases st with
    | pure s => exact hwf
    | load x q r a => exact ⟨hwf.1, trivial⟩
    | store q qv a v => exact ⟨hwf.1, hwf.2⟩
    | call f pre qin qout => exact hwf

def Step.isCall : Step → Bool
  | .call _ _ _ _ => true
  | _ => false

/-- A program without calls is `mexec` of one statement of the fragment with memory, which
`mexec_sound` and `mexec_complete` relate to `Crep.evaluate`. -/
theorem execAll_eq_mexec (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (P : List Step), (∀ st ∈ P, st.isCall = false) → ∀ s : MSt,
      execAll H L P s = mexec L (seqAll (P.map Step.src)) true s
  | [], _, _ => rfl
  | st :: rest, hP, s => by
    have hst := hP st List.mem_cons_self
    have hrest := execAll_eq_mexec H L rest (fun t ht => hP t (List.mem_cons_of_mem st ht))
    show execAll H L rest (st.exec H L s) = mexec L (seqAll (rest.map Step.src)) true (mexec L st.src true s)
    rw [hrest]
    cases st with
    | call f pre qin qout => simp [Step.isCall] at hst
    | pure s' => rfl
    | load x q r a => rfl
    | store q qv a v => rfl

/-! ## Teeth

One cell holding `7` at address `0`, three variables, and the program `x₀ := Load 0` with
request variable `1` and response variable `2`. The externalized run is given the response
`99`. -/

def toothLayout : Layout := { nvars := 3, ncells := 1, base := 0 }
def toothProgram : List Step := [.load 0 1 2 (.const 0)]
def toothState (response : Word) : MSt := { vars := [0, 0, response], mem := [], clock := 0, ok := true }

/-- The handlers reject the wrong response. -/
theorem tooth_wrong_response_rejected :
    (run (fun _ => id) toothLayout toothProgram (toothState 99) ([7], true)).2.2 = false := by decide

/-- They accept the right one, and the source program then loads it. -/
theorem tooth_right_response_accepted :
    (run (fun _ => id) toothLayout toothProgram (toothState 7) ([7], true)).2.2 = true ∧
      (execAll (fun _ => id) toothLayout toothProgram (setMem (toothState 7) [7])).vars = [7, 0, 7] := by decide

/-- A handler that checks only that the address is a cell, and not the value. -/
def weakHandle (base : Word) : Step → MSt → MSt → List Word × Bool → List Word × Bool
  | .load _ q _ _, _, e', (mem, ok) => (mem, ok && (selLoad mem base (e'.vars.getD q 0)).2)
  | st, e, e', h => st.handle (fun _ => id) base e e' h

/-- The weak handler accepts the wrong response, and the externalized run then ends with `99`
in `x₀` where the source program loads `7`: without the comparison the conclusion of
`run_sound` is false. -/
theorem tooth_weak_handler_accepts_a_wrong_load :
    (weakHandle toothLayout.base (.load 0 1 2 (.const 0)) (toothState 99)
        (mexec (extLayout toothLayout) (Step.ext (.load 0 1 2 (.const 0))) true (toothState 99))
        ([7], true)).2 = true ∧
      (mexec (extLayout toothLayout) (externalize toothProgram) true (toothState 99)).vars = [99, 0, 99] ∧
      (execAll (fun _ => id) toothLayout toothProgram (setMem (toothState 99) [7])).vars = [7, 0, 7] := by decide

end PanZk.Zkvm
