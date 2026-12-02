import PanZk.Compile.Proc
import PanZk.Compile.FragSem
import PanZk.Compile.CrepSem

/-! # Procedure bodies against crepLang evaluation

`Proc.exec` runs a procedure body in the shape of a circuit, with three flags for a pending
`Return`, `Break` or `Continue`. This file proves that it is `Crep.evaluate` on the body's
crepLang image:

* `exec_sound`: an accepted run is the crepLang evaluation, with the result the flags stand for;
* `exec_classify`: every crepLang evaluation within the loop bounds is the accepted run, or ends
  in `Error` or `TimeOut`;
* `execEntry_sound`, `execEntry_classify`: the same for the entry call `Call none f []`.

The crepLang locals are related to the slots by lookups, because `Dec` inserts and erases. A
`Dec` of a slot that is already in scope restores the outer binding into the locals that a
`Return` emptied, so after a `Return` the locals are empty only when no `Dec` shadows
(`Stmt.NoShadow`); in general their keys are distinct slots of the enclosing scope
(`exec_sound_scoped`). The entry call starts with no scope, where the two agree. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake

set_option autoImplicit false

/-! ## One-step equations for the remaining statements -/

theorem evaluate_dec (v : Nat) (e : Crep.Exp) (b : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.Dec v e b) s =
      match Crep.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
        match Crep.evaluate b { s with locals := Pancake.insert v value s.locals } with
        | .error m => .error m
        | .ok (r, st) =>
          .ok (r, { st with locals := Crep.restoreLocal s.locals v st.locals }) := by
  rw [Crep.evaluate]
  cases Crep.eval s e with
  | none => rfl
  | some value =>
    simp only
    cases Crep.evaluate b { s with locals := Pancake.insert v value s.locals } with
    | error m => rfl
    | ok p => rfl

theorem evaluate_return (e : Crep.Exp) (s : CrepState) :
    Crep.evaluate (.Return e) s =
      match Crep.eval s e with
      | some value => .ok (some (.Return value), Crep.emptyLocals s)
      | none => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases Crep.eval s e <;> rfl

theorem evaluate_break (s : CrepState) : Crep.evaluate .Break s = .ok (some .Break, s) := by
  rw [Crep.evaluate]

theorem evaluate_continue (s : CrepState) :
    Crep.evaluate .Continue s = .ok (some .Continue, s) := by
  rw [Crep.evaluate]

theorem evaluate_tick (s : CrepState) :
    Crep.evaluate .Tick s =
      if s.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals s)
      else .ok (none, Crep.decClock s) := by
  rw [Crep.evaluate]

/-- A call in tail position (`Call none`): the callee must end in `Return` or an exception. -/
theorem evaluate_call_tail (f : Name) (args : List Crep.Exp) (s : CrepState) :
    Crep.evaluate (.Call none f args) s =
      match Crep.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
        match Crep.lookupCode s.code f values with
        | none => .ok (some .Error, s)
        | some (body, newLocals) =>
          if s.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals s)
          else
            match Crep.evaluate body { Crep.decClock s with locals := newLocals } with
            | .error m => .error m
            | .ok (r, raw) =>
              match r with
              | none | some .Break | some .Continue =>
                .ok (some .Error, Crep.fixClock { Crep.decClock s with locals := newLocals } raw)
              | some result =>
                .ok (some result,
                  Crep.emptyLocals
                    (Crep.fixClock { Crep.decClock s with locals := newLocals } raw)) := by
  rw [Crep.evaluate]
  cases Crep.evalList s args with
  | none => rfl
  | some values =>
    simp only
    cases Crep.lookupCode s.code f values with
    | none => rfl
    | some q =>
      obtain ⟨body, newLocals⟩ := q
      simp only
      split
      · rfl
      · cases Crep.evaluate body { Crep.decClock s with locals := newLocals } with
        | error m => rfl
        | ok p =>
          obtain ⟨r, raw⟩ := p
          cases r with
          | none => rfl
          | some x => cases x <;> rfl

/-! ## Slots and association lists -/

theorem getD_set_self {d : Word} (l : List Word) (i : Nat) (x : Word) (h : i < l.length) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne {d : Word} (l : List Word) (i j : Nat) (x : Word) (h : j ≠ i) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem set_getD_self (l : List Word) (i : Nat) : l.set i (l.getD i 0) = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < l.length
    · simp [hi, List.getD_eq_getElem?_getD]
    · simp [hi]
  · simp [hij]

theorem lookup_eq_none_iff {β : Type} (k : Nat) (l : List (Nat × β)) :
    lookup k l = none ↔ k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [Pancake.lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h; simp [Pancake.lookup]
    · have hb : (k == k') = false := by simpa using h
      simp [Pancake.lookup, hb, ih, h]

theorem keys_insert_of_mem {β : Type} (k : Nat) (v : β) (l : List (Nat × β))
    (h : k ∈ l.map Prod.fst) : (Pancake.insert k v l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk; simp [Pancake.insert]
    · have hb : (k == k') = false := by simpa using hk
      have ht : k ∈ tl.map Prod.fst := by simpa [hk] using h
      simp [Pancake.insert, hb, ih ht]

theorem keys_insert_of_not_mem {β : Type} (k : Nat) (v : β) (l : List (Nat × β))
    (h : k ∉ l.map Prod.fst) : (Pancake.insert k v l).map Prod.fst = l.map Prod.fst ++ [k] := by
  induction l with
  | nil => simp [Pancake.insert]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    have hk : k ≠ k' := fun e => h (by simp [e])
    have hb : (k == k') = false := by simpa using hk
    have ht : k ∉ tl.map Prod.fst := fun m => h (by simp at m ⊢; exact .inr m)
    simp [Pancake.insert, hb, ih ht]

theorem keys_erase {β : Type} (k : Nat) (l : List (Nat × β)) :
    (Pancake.erase k l).map Prod.fst = (l.map Prod.fst).erase k := by
  induction l with
  | nil => simp [Pancake.erase]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk; simp [Pancake.erase]
    · have hb : (k == k') = false := by simpa using hk
      have hb' : (k' == k) = false := by simpa using Ne.symm hk
      simp [Pancake.erase, hb, hb', ih]

theorem lookup_erase_ne {β : Type} {k j : Nat} (h : j ≠ k) (l : List (Nat × β)) :
    lookup j (Pancake.erase k l) = lookup j l := by
  induction l with
  | nil => simp [Pancake.erase]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      have hb : (j == k) = false := by simpa using h
      simp [Pancake.erase, Pancake.lookup, hb]
    · have hb : (k == k') = false := by simpa using hk
      simp [Pancake.erase, Pancake.lookup, hb, ih]

theorem keys_insert_nodup {β : Type} (k : Nat) (v : β) (l : List (Nat × β))
    (h : (l.map Prod.fst).Nodup) : ((Pancake.insert k v l).map Prod.fst).Nodup := by
  by_cases hk : k ∈ l.map Prod.fst
  · rw [keys_insert_of_mem k v l hk]; exact h
  · rw [keys_insert_of_not_mem k v l hk, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb e
    simp at hb
    exact hk (hb ▸ e ▸ ha)

/-! ## The state relations -/

/-- The crepLang state `cs` holds `s` with exactly the slots of `scope` declared. -/
def Rel (L : Layout) (scope : List Nat) (s : St) (cs : CrepState) : Prop :=
  (∀ i, lookup i cs.locals = if i ∈ scope then some (.Word (s.m.vars.getD i 0)) else none) ∧
  cs.memaddrs = addrsFrom L.base s.m.mem.length ∧ cs.memory = memFrom L.base s.m.mem ∧
  cs.clock = s.m.clock.toNat

/-- After a `Return` crepLang has no locals; memory and clock are as in `Rel`. -/
def RelRet (L : Layout) (s : St) (cs : CrepState) : Prop :=
  cs.locals = [] ∧ cs.memaddrs = addrsFrom L.base s.m.mem.length ∧
  cs.memory = memFrom L.base s.m.mem ∧ cs.clock = s.m.clock.toNat

/-- After a `Return` under `Dec`s that may shadow: the locals left are distinct slots of
`scope` (the outer bindings the shadowing `Dec`s restored); memory and clock are as in `Rel`. -/
def RelRetIn (L : Layout) (scope : List Nat) (s : St) (cs : CrepState) : Prop :=
  (cs.locals.map Prod.fst).Nodup ∧ (∀ i, i ∉ scope → lookup i cs.locals = none) ∧
  cs.memaddrs = addrsFrom L.base s.m.mem.length ∧ cs.memory = memFrom L.base s.m.mem ∧
  cs.clock = s.m.clock.toNat

/-- The fields the fragment never touches. -/
def SameAmbient (cs cs' : CrepState) : Prop :=
  cs'.globals = cs.globals ∧ cs'.sh_memaddrs = cs.sh_memaddrs ∧ cs'.be = cs.be ∧
  cs'.base_addr = cs.base_addr ∧ cs'.top_addr = cs.top_addr ∧ cs'.code = cs.code ∧
  cs'.ffi = cs.ffi ∧ cs'.io_events = cs.io_events

/-- No `dec` redeclares a slot that is in scope. -/
def Stmt.NoShadow : List Nat → Stmt → Prop
  | _, .skip | _, .assign _ _ | _, .store _ _ | _, .ret _ | _, .brk | _, .cont | _, .tick => True
  | sc, .seq a b => a.NoShadow sc ∧ b.NoShadow sc
  | sc, .ite _ t e => t.NoShadow sc ∧ e.NoShadow sc
  | sc, .while _ _ b => b.NoShadow sc
  | sc, .dec v _ b => v ∉ sc ∧ b.NoShadow (v :: sc)

theorem SameAmbient.refl (cs : CrepState) : SameAmbient cs cs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameAmbient.trans {a b c : CrepState} (h1 : SameAmbient a b) (h2 : SameAmbient b c) :
    SameAmbient a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8⟩

/-- With no scope, the scoped relation after `Return` is the plain one. -/
theorem RelRetIn.nil {L : Layout} {s : St} {cs : CrepState} (h : RelRetIn L [] s cs) :
    RelRet L s cs := by
  refine ⟨?_, h.2.2⟩
  have hl := h.2.1
  cases hc : cs.locals with
  | nil => rfl
  | cons hd tl =>
    obtain ⟨k, v⟩ := hd
    have := hl k (by simp)
    rw [hc] at this
    simp [Pancake.lookup] at this

/-- What a run establishes: the ambient fields are kept, and the final states are related,
by `RelRetIn` after a `Return` (with no locals at all when `ns`), and otherwise by `Rel` with the
keys of the locals unchanged. -/
def Post (L : Layout) (scope : List Nat) (ns : Prop) (s' : St) (cs cs' : CrepState) : Prop :=
  SameAmbient cs cs' ∧
    if s'.ret then RelRetIn L scope s' cs' ∧ (ns → cs'.locals = [])
    else Rel L scope s' cs' ∧ cs'.locals.map Prod.fst = cs.locals.map Prod.fst

section Post

variable {L : Layout} {scope : List Nat} {ns : Prop} {s' : St} {cs cs' : CrepState}

theorem Post.of_run (hr : s'.ret = false) (ha : SameAmbient cs cs') (hrel : Rel L scope s' cs')
    (hk : cs'.locals.map Prod.fst = cs.locals.map Prod.fst) : Post L scope ns s' cs cs' := by
  refine ⟨ha, ?_⟩
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hrel, hk⟩

theorem Post.of_ret (hr : s'.ret = true) (ha : SameAmbient cs cs')
    (hrel : RelRetIn L scope s' cs') (hn : ns → cs'.locals = []) :
    Post L scope ns s' cs cs' := by
  refine ⟨ha, ?_⟩
  simp only [hr, ↓reduceIte]
  exact ⟨hrel, hn⟩

theorem Post.rel (h : Post L scope ns s' cs cs') (hr : s'.ret = false) :
    Rel L scope s' cs' ∧ cs'.locals.map Prod.fst = cs.locals.map Prod.fst := by
  have h2 := h.2
  simp only [hr, Bool.false_eq_true, ↓reduceIte] at h2
  exact h2

theorem Post.retrel (h : Post L scope ns s' cs cs') (hr : s'.ret = true) :
    RelRetIn L scope s' cs' ∧ (ns → cs'.locals = []) := by
  have h2 := h.2
  simp only [hr, ↓reduceIte] at h2
  exact h2

theorem Post.clock (h : Post L scope ns s' cs cs') : cs'.clock = s'.m.clock.toNat := by
  cases hr : s'.ret
  · exact (h.rel hr).1.2.2.2
  · exact (h.retrel hr).1.2.2.2.2

/-- The final state may be replaced by one with the same contents and `ret` flag. -/
theorem Post.congr {t : St} (h : Post L scope ns s' cs cs') (hm : t.m = s'.m)
    (hr : t.ret = s'.ret) : Post L scope ns t cs cs' := by
  unfold Post Rel RelRetIn at *
  rw [hm, hr]
  exact h

/-- The initial crepLang state may be replaced by one with the same ambient fields and keys. -/
theorem Post.rebase {cs0 : CrepState} (h : Post L scope ns s' cs cs') (ha : SameAmbient cs0 cs)
    (hk : cs.locals.map Prod.fst = cs0.locals.map Prod.fst) : Post L scope ns s' cs0 cs' := by
  cases hr : s'.ret
  · exact Post.of_run hr (ha.trans h.1) (h.rel hr).1 ((h.rel hr).2.trans hk)
  · exact Post.of_ret hr (ha.trans h.1) (h.retrel hr).1 (h.retrel hr).2

theorem Post.mono_ns {ns' : Prop} (h : Post L scope ns s' cs cs') (hn : ns' → ns) :
    Post L scope ns' s' cs cs' := by
  cases hr : s'.ret
  · exact Post.of_run hr h.1 (h.rel hr).1 (h.rel hr).2
  · exact Post.of_ret hr h.1 (h.retrel hr).1 (fun x => (h.retrel hr).2 (hn x))

end Post

/-! ## Expressions -/

theorem memLoad_rel {L : Layout} {scope : List Nat} {s : St} {cs : CrepState}
    (hrel : Rel L scope s cs) (a : Word) :
    memLoadWord cs.memaddrs cs.memory a =
      if (selLoad s.m.mem L.base a).2 then some (.Word (selLoad s.m.mem L.base a).1) else none := by
  simp only [memLoadWord, hrel.2.1, hrel.2.2.1, contains_addrsFrom, lookup_memFrom]
  split <;> rfl

/-- An expression over slots in scope evaluates in crepLang to its value, or to nothing when a
load misses the cells. -/
theorem eval_rel (L : Layout) (scope : List Nat) (s : St) (cs : CrepState)
    (hrel : Rel L scope s cs) :
    ∀ e : FExp, expWF L scope e →
      Crep.eval cs e.toCrep =
        if (e.eval L s.m).2 then some (.Word (e.eval L s.m).1) else none
  | .const w, _ => by simp [FExp.toCrep, Crep.eval, FExp.eval]
  | .var i, h => by
    have hl := hrel.1 i
    simp only [h.2, ↓reduceIte] at hl
    simp [FExp.toCrep, Crep.eval, FExp.eval, hl]
  | .load a, h => by
    have ih := eval_rel L scope s cs hrel a h
    rcases hra : a.eval L s.m with ⟨va, da⟩
    rw [hra] at ih
    cases da <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, ih, memLoad_rel hrel]
  | .op o a b, h => by
    have iha := eval_rel L scope s cs hrel a h.1
    have ihb := eval_rel L scope s cs hrel b h.2
    rcases hra : a.eval L s.m with ⟨va, da⟩
    rcases hrb : b.eval L s.m with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, Crep.evalList, FExp.eval, hra, hrb, iha, ihb, wordOp_pair]
  | .mul a b, h => by
    have iha := eval_rel L scope s cs hrel a h.1
    have ihb := eval_rel L scope s cs hrel b h.2
    rcases hra : a.eval L s.m with ⟨va, da⟩
    rcases hrb : b.eval L s.m with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, Crep.evalList, FExp.eval, hra, hrb, iha, ihb, wordMul]
  | .cmp c a b, h => by
    have iha := eval_rel L scope s cs hrel a h.1
    have ihb := eval_rel L scope s cs hrel b h.2
    rcases hra : a.eval L s.m with ⟨va, da⟩
    rcases hrb : b.eval L s.m with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, hrb, iha, ihb]
  | .shift sh a n, h => by
    have iha := eval_rel L scope s cs hrel a h.2
    rcases hra : a.eval L s.m with ⟨va, da⟩
    rw [hra] at iha
    cases da <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, iha, wordShift_lt sh _ n h.1]

theorem eval_defined {L : Layout} {scope : List Nat} {s : St} {cs : CrepState}
    (hrel : Rel L scope s cs) (e : FExp) (hwf : expWF L scope e) (hd : (e.eval L s.m).2 = true) :
    Crep.eval cs e.toCrep = some (.Word (e.eval L s.m).1) := by
  rw [eval_rel L scope s cs hrel e hwf, hd]; rfl

theorem eval_undefined {L : Layout} {scope : List Nat} {s : St} {cs : CrepState}
    (hrel : Rel L scope s cs) (e : FExp) (hwf : expWF L scope e) (hd : (e.eval L s.m).2 = false) :
    Crep.eval cs e.toCrep = none := by
  rw [eval_rel L scope s cs hrel e hwf, hd]; rfl

/-! ## Structure of the unrolled run -/

theorem flags_of_run {s : St} (h : s.run = true) :
    s.ret = false ∧ s.brk = false ∧ s.cnt = false := by
  simpa [St.run, and_assoc] using h

theorem result_of_run {s : St} (h : s.run = true) : s.result = none := by
  obtain ⟨h1, h2, h3⟩ := flags_of_run h
  simp [St.result, h1, h2, h3]

theorem result_some_of_not_run {s : St} (h : ¬ s.run = true) : ∃ x, s.result = some x := by
  cases hr : s.ret <;> cases hb : s.brk <;> cases hc : s.cnt <;>
    simp [St.run, St.result, hr, hb, hc] at h ⊢

/-- The state entering the taken branch of a conditional. -/
def guardSt (L : Layout) (c : FExp) (s : St) : St :=
  { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } }

/-- The state entering the body of a live loop copy. -/
def loopIn (L : Layout) (c : FExp) (s : St) : St :=
  { s with m := { s.m with
      ok := s.m.ok && (c.eval L s.m).2 && (s.m.clock != 0)
      clock := s.m.clock - 1 } }

/-- The state leaving a live loop copy: `Break` and `Continue` are consumed. -/
def loopOut (s : St) : St := { s with cnt := false, brk := false }

/-- The state entering the body of `dec v e`. -/
def decIn (L : Layout) (v : Nat) (e : FExp) (s : St) : St :=
  { s with m := { s.m with
      vars := s.m.vars.set v (e.eval L s.m).1
      ok := s.m.ok && (e.eval L s.m).2 } }

/-- The state leaving `dec v`, entered from `s`: slot `v` is restored. -/
def decOut (v : Nat) (s s2 : St) : St :=
  { s2 with m := { s2.m with vars := s2.m.vars.set v (s.m.vars.getD v 0) } }

theorem loop_inert (L : Layout) (c : FExp) (body : Bool → St → St) (hb : ∀ s, body false s = s) :
    ∀ (n : Nat) (en : Bool) (s : St), (en && s.run) = false → loop L c body n en s = s
  | 0, en, s, h => by
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [loop, h]
  | n + 1, en, s, h => by
    have ih := loop_inert L c body hb n false
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [loop, h, hb, ih]

/-- A statement that is disabled, or reached with a completion pending, does nothing. -/
theorem exec_inert (L : Layout) (p : Stmt) (en : Bool) (s : St) (h : (en && s.run) = false) :
    exec L p en s = s := by
  induction p generalizing en s with
  | skip => rfl
  | assign i e => obtain ⟨m, ret, rv, brk, cnt⟩ := s; cases m; simp [exec, h]
  | store a v => obtain ⟨m, ret, rv, brk, cnt⟩ := s; cases m; simp [exec, h, selStore_false]
  | seq a b iha ihb =>
    have e1 := iha en s h
    simp only [exec, e1]
    exact ihb en s h
  | ite c t e iht ihe =>
    have ht : ∀ s, exec L t false s = s := fun s => iht false s (Bool.false_and _)
    have he : ∀ s, exec L e false s = s := fun s => ihe false s (Bool.false_and _)
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [exec, h, ht, he]
  | «while» n c b ihb =>
    exact loop_inert L c (exec L b) (fun s => ihb false s (Bool.false_and _)) n en s h
  | dec v e b ihb =>
    have hb : ∀ s, exec L b false s = s := fun s => ihb false s (Bool.false_and _)
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [exec, h, hb]
    rw [← List.getD_eq_getElem?_getD]
    exact set_getD_self _ _
  | ret e => obtain ⟨m, ret, rv, brk, cnt⟩ := s; cases m; simp [exec, h]
  | brk => obtain ⟨m, ret, rv, brk, cnt⟩ := s; simp [exec, h]
  | cont => obtain ⟨m, ret, rv, brk, cnt⟩ := s; simp [exec, h]
  | tick => obtain ⟨m, ret, rv, brk, cnt⟩ := s; cases m; simp [exec, h]

/-- A disabled statement does nothing. -/
theorem exec_disabled (L : Layout) (p : Stmt) (s : St) : exec L p false s = s :=
  exec_inert L p false s (Bool.false_and _)

theorem exec_assign_run (L : Layout) (i : Nat) (e : FExp) (s : St) (hrun : s.run = true) :
    exec L (.assign i e) true s =
      { s with m := { s.m with
          vars := s.m.vars.set i (e.eval L s.m).1
          ok := s.m.ok && (e.eval L s.m).2 } } := by
  simp [exec, hrun]

theorem exec_store_run (L : Layout) (a v : FExp) (s : St) (hrun : s.run = true) :
    exec L (.store a v) true s =
      { s with m := { s.m with
          mem := selStore true s.m.mem L.base (a.eval L s.m).1 (v.eval L s.m).1
          ok := s.m.ok && ((a.eval L s.m).2 && (v.eval L s.m).2 &&
            (selLoad s.m.mem L.base (a.eval L s.m).1).2) } } := by
  simp [exec, hrun]

theorem exec_ite_zero (L : Layout) (c : FExp) (t e : Stmt) (s : St) (hrun : s.run = true)
    (h : (c.eval L s.m).1 = 0) :
    exec L (.ite c t e) true s = exec L e true (guardSt L c s) := by
  have hb : ((c.eval L s.m).1 != 0#64) = false := by simpa using h
  simp [exec, hrun, hb, exec_disabled, guardSt]

theorem exec_ite_nonzero (L : Layout) (c : FExp) (t e : Stmt) (s : St) (hrun : s.run = true)
    (h : (c.eval L s.m).1 ≠ 0) :
    exec L (.ite c t e) true s = exec L t true (guardSt L c s) := by
  have hb : ((c.eval L s.m).1 != 0#64) = true := by simpa using h
  simp [exec, hrun, hb, exec_disabled, guardSt]

theorem exec_dec_run (L : Layout) (v : Nat) (e : FExp) (b : Stmt) (s : St) (hrun : s.run = true) :
    exec L (.dec v e b) true s = decOut v s (exec L b true (decIn L v e s)) := by
  simp [exec, hrun, decIn, decOut]

theorem exec_ret_run (L : Layout) (e : FExp) (s : St) (hrun : s.run = true) :
    exec L (.ret e) true s =
      { s with
        m := { s.m with ok := s.m.ok && (e.eval L s.m).2 }
        ret := true
        rv := (e.eval L s.m).1 } := by
  simp [exec, hrun]

theorem exec_brk_run (L : Layout) (s : St) (hrun : s.run = true) :
    exec L .brk true s = { s with brk := true } := by
  simp [exec, hrun]

theorem exec_cont_run (L : Layout) (s : St) (hrun : s.run = true) :
    exec L .cont true s = { s with cnt := true } := by
  simp [exec, hrun]

theorem exec_tick_run (L : Layout) (s : St) (hrun : s.run = true) :
    exec L .tick true s =
      { s with m := { s.m with ok := s.m.ok && (s.m.clock != 0), clock := s.m.clock - 1 } } := by
  simp [exec, hrun]

theorem loop_zero (L : Layout) (c : FExp) (body : Bool → St → St) (s : St) (hrun : s.run = true) :
    loop L c body 0 true s =
      { s with m := { s.m with
          ok := s.m.ok && ((c.eval L s.m).2 && (c.eval L s.m).1 == 0) } } := by
  simp [loop, hrun]

theorem loop_succ_exit (L : Layout) (c : FExp) (body : Bool → St → St)
    (hb : ∀ s, body false s = s) (n : Nat) (s : St) (hrun : s.run = true)
    (h : (c.eval L s.m).1 = 0) :
    loop L c body (n + 1) true s = guardSt L c s := by
  have hl := loop_inert L c body hb n false
  obtain ⟨m, ret, rv, brk, cnt⟩ := s
  cases m
  simp at h
  simp [loop, hrun, h, hb, hl, guardSt]

theorem loop_succ_live (L : Layout) (c : FExp) (body : Bool → St → St) (n : Nat) (s : St)
    (hrun : s.run = true) (h : (c.eval L s.m).1 ≠ 0) :
    loop L c body (n + 1) true s =
      loop L c body n (!(body true (loopIn L c s)).brk) (loopOut (body true (loopIn L c s))) := by
  have hb : ((c.eval L s.m).1 != 0#64) = true := by simpa using h
  simp [loop, hrun, hb, loopIn, loopOut]

theorem loop_shaped (L : Layout) (c : FExp) (body : Bool → St → St)
    (hb : ∀ en s, s.m.Shaped L → (body en s).m.Shaped L) :
    ∀ (n : Nat) (en : Bool) (s : St), s.m.Shaped L → (loop L c body n en s).m.Shaped L
  | 0, _, _, hs => hs
  | n + 1, _, _, hs => loop_shaped L c body hb n _ _ (hb _ _ hs)

theorem exec_shaped (L : Layout) (p : Stmt) (en : Bool) (s : St) (hs : s.m.Shaped L) :
    (exec L p en s).m.Shaped L := by
  induction p generalizing s en with
  | skip => exact hs
  | assign i e =>
    refine ⟨?_, hs.2⟩
    simp only [exec]
    split <;> simp [hs.1]
  | store a v => exact ⟨hs.1, by simp [exec, selStore_length, hs.2]⟩
  | seq a b iha ihb => exact ihb _ _ (iha _ _ hs)
  | ite c t e iht ihe => exact ihe _ _ (iht _ _ hs)
  | «while» n c b ihb => exact loop_shaped L c (exec L b) (fun en s hs => ihb en s hs) n en s hs
  | dec v e b ihb =>
    have h1 : ∀ (g : Bool) (x : Word),
        ({ s with m := { s.m with
            vars := if g then s.m.vars.set v x else s.m.vars
            ok := s.m.ok && (!g || (e.eval L s.m).2) } } : St).m.Shaped L := by
      intro g x
      refine ⟨?_, hs.2⟩
      cases g <;> simp [hs.1]
    have h2 := ihb (en && s.run) _ (h1 (en && s.run) (e.eval L s.m).1)
    refine ⟨?_, h2.2⟩
    show (List.set _ v _).length = L.nvars
    rw [List.length_set]
    exact h2.1
  | ret e => exact hs
  | brk => exact hs
  | cont => exact hs
  | tick => exact hs

theorem loop_ok_mono (L : Layout) (c : FExp) (body : Bool → St → St)
    (hb : ∀ en s, (body en s).m.ok = true → s.m.ok = true) :
    ∀ (n : Nat) (en : Bool) (s : St), (loop L c body n en s).m.ok = true → s.m.ok = true
  | 0, en, s, h => by
    simp only [loop, Bool.and_eq_true] at h
    exact h.1
  | n + 1, en, s, h => by
    have h3 := loop_ok_mono L c body hb n _ _ h
    have h1 := hb _ _ (show (body _ _).m.ok = true from h3)
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1

/-- `ok` is never regained. -/
theorem exec_ok_mono (L : Layout) (p : Stmt) (en : Bool) (s : St)
    (h : (exec L p en s).m.ok = true) : s.m.ok = true := by
  induction p generalizing s en with
  | skip => exact h
  | assign i e => simp only [exec, Bool.and_eq_true] at h; exact h.1
  | store a v => simp only [exec, Bool.and_eq_true] at h; exact h.1
  | seq a b iha ihb => exact iha _ _ (ihb _ _ h)
  | ite c t e iht ihe =>
    have h1 := iht _ _ (ihe _ _ h)
    simp only [Bool.and_eq_true] at h1
    exact h1.1
  | «while» n c b ihb => exact loop_ok_mono L c (exec L b) (fun en s h => ihb en s h) n en s h
  | dec v e b ihb =>
    have h1 := ihb _ _ h
    simp only [Bool.and_eq_true] at h1
    exact h1.1
  | ret e => simp only [exec, Bool.and_eq_true] at h; exact h.1
  | brk => exact h
  | cont => exact h
  | tick => simp only [exec, Bool.and_eq_true] at h; exact h.1

theorem loop_clock_le (L : Layout) (c : FExp) (body : Bool → St → St)
    (hb0 : ∀ s, body false s = s)
    (hbm : ∀ en s, (body en s).m.ok = true → s.m.ok = true)
    (hbc : ∀ en s, (body en s).m.ok = true → (body en s).m.clock.toNat ≤ s.m.clock.toNat) :
    ∀ (n : Nat) (en : Bool) (s : St), (loop L c body n en s).m.ok = true →
      (loop L c body n en s).m.clock.toNat ≤ s.m.clock.toNat := by
  intro n
  induction n with
  | zero =>
    intro en s _
    by_cases hg : (en && s.run) = true
    · simp only [Bool.and_eq_true] at hg
      obtain ⟨rfl, hrun⟩ := hg
      rw [loop_zero L c body s hrun]
      exact Nat.le_refl _
    · rw [loop_inert L c body hb0 0 en s (by simpa using hg)]
      exact Nat.le_refl _
  | succ n ih =>
    intro en s h
    by_cases hg : (en && s.run) = true
    · simp only [Bool.and_eq_true] at hg
      obtain ⟨rfl, hrun⟩ := hg
      by_cases hz : (c.eval L s.m).1 = 0
      · rw [loop_succ_exit L c body hb0 n s hrun hz]
        exact Nat.le_refl _
      · rw [loop_succ_live L c body n s hrun hz] at h ⊢
        have h3 := loop_ok_mono L c body hbm n _ _ h
        have h2 : (body true (loopIn L c s)).m.ok = true := h3
        have h1 := hbm _ _ h2
        simp only [loopIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        have e1 : (loopIn L c s).m.clock.toNat = s.m.clock.toNat - 1 := toNat_sub_one _ h1.2
        have c2 := hbc _ _ h2
        have c3' := ih _ _ h
        have c3 : _ ≤ (body true (loopIn L c s)).m.clock.toNat := c3'
        omega
    · rw [loop_inert L c body hb0 (n + 1) en s (by simpa using hg)]
      exact Nat.le_refl _

/-- An accepted run does not raise the clock. -/
theorem exec_clock_le (L : Layout) (p : Stmt) (en : Bool) (s : St)
    (h : (exec L p en s).m.ok = true) : (exec L p en s).m.clock.toNat ≤ s.m.clock.toNat := by
  induction p generalizing s en with
  | skip => exact Nat.le_refl _
  | assign i e => exact Nat.le_refl _
  | store a v => exact Nat.le_refl _
  | seq a b iha ihb =>
    exact Nat.le_trans (ihb _ _ h) (iha _ _ (exec_ok_mono L b _ _ h))
  | ite c t e iht ihe =>
    exact Nat.le_trans (ihe _ _ h) (iht _ _ (exec_ok_mono L e _ _ h))
  | «while» n c b ihb =>
    exact loop_clock_le L c (exec L b) (exec_disabled L b) (exec_ok_mono L b)
      (fun en s h => ihb en s h) n en s h
  | dec v e b ihb => exact ihb _ _ h
  | ret e => exact Nat.le_refl _
  | brk => exact Nat.le_refl _
  | cont => exact Nat.le_refl _
  | tick =>
    by_cases hg : (en && s.run) = true
    · simp only [Bool.and_eq_true] at hg
      obtain ⟨rfl, hrun⟩ := hg
      rw [exec_tick_run L s hrun] at h ⊢
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have e1 := toNat_sub_one _ h.2
      simp only [e1]
      omega
    · rw [exec_inert L .tick en s (by simpa using hg)]
      exact Nat.le_refl _

theorem Stmt.Fits.mono {k k' : Nat} (hk : k' ≤ k) : ∀ p : Stmt, p.Fits k → p.Fits k'
  | .skip, _ | .assign _ _, _ | .store _ _, _ | .ret _, _ | .brk, _ | .cont, _ | .tick, _ => trivial
  | .seq a b, ⟨ha, hb⟩ => ⟨Stmt.Fits.mono hk a ha, Stmt.Fits.mono hk b hb⟩
  | .ite _ t e, ⟨ht, he⟩ => ⟨Stmt.Fits.mono hk t ht, Stmt.Fits.mono hk e he⟩
  | .while _ _ b, ⟨hn, hb⟩ => ⟨Nat.le_trans hk hn, Stmt.Fits.mono hk b hb⟩
  | .dec _ _ b, h => Stmt.Fits.mono hk b h

/-- Entering `dec v e` declares slot `v` on both sides. -/
theorem rel_decIn {L : Layout} {scope : List Nat} {s : St} {cs : CrepState} (v : Nat) (e : FExp)
    (hrel : Rel L scope s cs) (hv : v < s.m.vars.length) :
    Rel L (v :: scope) (decIn L v e s)
      { cs with locals := Pancake.insert v (.Word (e.eval L s.m).1) cs.locals } := by
  refine ⟨fun i => ?_, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩
  by_cases hiv : i = v
  · subst hiv
    simp [-List.getD_eq_getElem?_getD, decIn, lookup_insert_self, getD_set_self _ _ _ hv]
  · simp [-List.getD_eq_getElem?_getD, decIn, lookup_insert_ne hiv, hrel.1 i, hiv,
      getD_set_ne _ _ _ _ hiv]

/-! ## Soundness -/

/-- The statement proved by induction: an accepted run from a live state is the crepLang
evaluation, with the result the flags stand for. -/
def SoundAt (L : Layout) (scope : List Nat) (ns : Prop) (p : Stmt) : Prop :=
  ∀ (s : St) (cs : CrepState), s.m.Shaped L → s.run = true → Rel L scope s cs →
    (exec L p true s).m.ok = true →
    ∃ cs', Crep.evaluate p.toCrep cs = .ok ((exec L p true s).result, cs') ∧
      Post L scope ns (exec L p true s) cs cs'

theorem loop_sound (L : Layout) (scope : List Nat) (ns : Prop) (c : FExp) (b : Stmt)
    (hc : expWF L scope c) (ihb : SoundAt L scope ns b) :
    ∀ (n : Nat) (s : St) (cs : CrepState), s.m.Shaped L → s.run = true → Rel L scope s cs →
      (loop L c (exec L b) n true s).m.ok = true →
      ∃ cs', Crep.evaluate (.While c.toCrep b.toCrep) cs =
          .ok ((loop L c (exec L b) n true s).result, cs') ∧
        Post L scope ns (loop L c (exec L b) n true s) cs cs'
  | 0, s, cs, _, hrun, hrel, h => by
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [loop_zero L c _ s hrun] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ev := eval_defined hrel c hc h.2.1
    refine ⟨cs, ?_, Post.of_run hret (SameAmbient.refl cs) hrel rfl⟩
    rw [evaluate_while]
    simp [ev, h.2.2, St.result, hret, hbrk, hcnt]
  | n + 1, s, cs, hs, hrun, hrel, h => by
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    by_cases hz : (c.eval L s.m).1 = 0
    · rw [loop_succ_exit L c _ (exec_disabled L b) n s hrun hz] at h ⊢
      simp only [guardSt, Bool.and_eq_true] at h
      have ev := eval_defined hrel c hc h.2
      refine ⟨cs, ?_, Post.of_run hret (SameAmbient.refl cs) hrel rfl⟩
      rw [evaluate_while]
      simp [ev, hz, guardSt, St.result, hret, hbrk, hcnt]
    · rw [loop_succ_live L c _ n s hrun hz] at h ⊢
      have h3 := loop_ok_mono L c (exec L b) (exec_ok_mono L b) n _ _ h
      have h2 : (exec L b true (loopIn L c s)).m.ok = true := h3
      have h1 := exec_ok_mono L b _ _ h2
      simp only [loopIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      have ev := eval_defined hrel c hc h1.1.2
      have hck : s.m.clock ≠ 0 := h1.2
      have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      have hrel1 : Rel L scope (loopIn L c s) (Crep.decClock cs) :=
        ⟨hrel.1, hrel.2.1, hrel.2.2.1, by
          show cs.clock - 1 = (s.m.clock - 1).toNat
          rw [toNat_sub_one _ hck, hrel.2.2.2]⟩
      obtain ⟨cs2, eb, pb⟩ := ihb (loopIn L c s) (Crep.decClock cs) hs hrun hrel1 h2
      have cb : cs2.clock ≤ (Crep.decClock cs).clock := by
        rw [pb.clock, hrel1.2.2.2]
        exact exec_clock_le L b true _ h2
      have hne : ((c.eval L s.m).1 == 0) = false := by simpa using hz
      have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
      have pb' : Post L scope ns (loopOut (exec L b true (loopIn L c s))) cs cs2 :=
        (pb.congr rfl rfl).rebase (SameAmbient.refl cs) rfl
      rw [evaluate_while]
      simp only [ev, hne, hcn, Bool.false_eq_true, ↓reduceIte, eb]
      rw [fixClock_of_le cb]
      cases hr2 : (exec L b true (loopIn L c s)).ret with
      | true =>
        have hin : loop L c (exec L b) n (!(exec L b true (loopIn L c s)).brk)
            (loopOut (exec L b true (loopIn L c s))) = loopOut (exec L b true (loopIn L c s)) :=
          loop_inert L c _ (exec_disabled L b) n _ _ (by simp [St.run, loopOut, hr2])
        rw [hin]
        refine ⟨cs2, ?_, pb'⟩
        simp [St.result, loopOut, hr2]
      | false =>
        cases hb2 : (exec L b true (loopIn L c s)).brk with
        | true =>
          have hin : loop L c (exec L b) n (!true)
              (loopOut (exec L b true (loopIn L c s))) = loopOut (exec L b true (loopIn L c s)) :=
            loop_inert L c _ (exec_disabled L b) n _ _ (by simp)
          rw [hin]
          refine ⟨cs2, ?_, pb'⟩
          simp [St.result, loopOut, hr2, hb2]
        | false =>
          have hrun3 : (loopOut (exec L b true (loopIn L c s))).run = true := by
            simp [St.run, loopOut, hr2]
          have hrel3 : Rel L scope (loopOut (exec L b true (loopIn L c s))) cs2 :=
            (pb'.rel hr2).1
          rw [hb2] at h
          simp only [Bool.not_false] at h ⊢
          obtain ⟨cs3, ew, pw⟩ := loop_sound L scope ns c b hc ihb n
            (loopOut (exec L b true (loopIn L c s))) cs2
            (exec_shaped L b true (loopIn L c s) hs) hrun3 hrel3 h
          refine ⟨cs3, ?_, pw.rebase pb'.1 (pb'.rel hr2).2⟩
          rw [← ew]
          cases hc2 : (exec L b true (loopIn L c s)).cnt <;> simp [St.result, hr2, hb2, hc2]

theorem exec_soundAt (L : Layout) :
    ∀ (p : Stmt) (scope : List Nat), p.WF L scope → SoundAt L scope (p.NoShadow scope) p := by
  intro p
  induction p with
  | skip =>
    intro scope _ s cs _ hrun hrel _
    obtain ⟨hret, _, _⟩ := flags_of_run hrun
    have e : exec L .skip true s = s := rfl
    rw [e]
    exact ⟨cs, by rw [Stmt.toCrep, evaluate_skip, result_of_run hrun],
      Post.of_run hret (SameAmbient.refl cs) hrel rfl⟩
  | assign i e =>
    intro scope hwf s cs hs hrun hrel h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [exec_assign_run L i e s hrun] at h ⊢
    simp only [Bool.and_eq_true] at h
    have ev := eval_defined hrel e hwf.2.2 h.2
    have hi : i < s.m.vars.length := by rw [hs.1]; exact hwf.1
    have hl := hrel.1 i
    simp only [hwf.2.1, ↓reduceIte] at hl
    have hmem : i ∈ cs.locals.map Prod.fst := by
      apply Classical.byContradiction
      intro hn
      rw [(lookup_eq_none_iff i cs.locals).mpr hn] at hl
      cases hl
    refine ⟨{ cs with locals := Pancake.insert i (.Word (e.eval L s.m).1) cs.locals }, ?_, ?_⟩
    · simp [Stmt.toCrep, evaluate_assign, ev, hl, St.result, hret, hbrk, hcnt]
    · refine Post.of_run hret (SameAmbient.refl cs) ⟨fun j => ?_, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩
        (keys_insert_of_mem i _ cs.locals hmem)
      by_cases hji : j = i
      · subst hji
        simp [-List.getD_eq_getElem?_getD, lookup_insert_self, hwf.2.1, getD_set_self _ _ _ hi]
      · simp only [lookup_insert_ne hji, hrel.1 j, getD_set_ne _ _ _ _ hji]
  | store a v =>
    intro scope hwf s cs hs hrun hrel h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [exec_store_run L a v s hrun] at h ⊢
    simp only [Bool.and_eq_true] at h
    have eva := eval_defined hrel a hwf.1 h.2.1.1
    have evv := eval_defined hrel v hwf.2 h.2.1.2
    have hmem : (a.eval L s.m).1 ∈ addrsFrom L.base s.m.mem.length := by
      have := contains_addrsFrom s.m.mem L.base (a.eval L s.m).1
      rw [h.2.2] at this
      simpa using this
    refine ⟨{ cs with memory :=
        Pancake.insert (a.eval L s.m).1 (.Word (v.eval L s.m).1) cs.memory }, ?_, ?_⟩
    · simp only [Stmt.toCrep, evaluate_store, eva, evv]
      simp [memStoreWord, hrel.2.1, hmem, St.result, hret, hbrk, hcnt]
    · exact Post.of_run hret (SameAmbient.refl cs)
        ⟨hrel.1, by simp [hrel.2.1, selStore_length],
          by simp [hrel.2.2.1, insert_memFrom _ _ _ _ h.2.2], hrel.2.2.2⟩ rfl
  | seq a b iha ihb =>
    intro scope hwf s cs hs hrun hrel h
    have e : exec L (.seq a b) true s = exec L b true (exec L a true s) := rfl
    rw [e] at h ⊢
    have h1 := exec_ok_mono L b true _ h
    obtain ⟨cs1, ea, pa⟩ := iha scope hwf.1 s cs hs hrun hrel h1
    have ca : cs1.clock ≤ cs.clock := by
      rw [pa.clock, hrel.2.2.2]
      exact exec_clock_le L a true s h1
    by_cases hr1 : (exec L a true s).run = true
    · obtain ⟨hret1, _, _⟩ := flags_of_run hr1
      obtain ⟨hrel1, hk1⟩ := pa.rel hret1
      obtain ⟨cs2, eb, pb⟩ := ihb scope hwf.2 _ cs1 (exec_shaped L a true s hs) hr1 hrel1 h
      refine ⟨cs2, ?_, (pb.rebase pa.1 hk1).mono_ns (fun x => x.2)⟩
      simp only [Stmt.toCrep, evaluate_seq, ea, result_of_run hr1]
      rw [fixClock_of_le ca]
      exact eb
    · have hin : exec L b true (exec L a true s) = exec L a true s :=
        exec_inert L b true _ (by simpa using hr1)
      rw [hin]
      refine ⟨cs1, ?_, pa.mono_ns (fun x => x.1)⟩
      obtain ⟨x, hx⟩ := result_some_of_not_run hr1
      simp only [Stmt.toCrep, evaluate_seq, ea, hx]
      rw [fixClock_of_le ca]
  | ite c t e iht ihe =>
    intro scope hwf s cs hs hrun hrel h
    by_cases hz : (c.eval L s.m).1 = 0
    · have hnz : ((c.eval L s.m).1 != 0) = false := by simpa using hz
      rw [exec_ite_zero L c t e s hrun hz] at h ⊢
      have h0 := exec_ok_mono L e true _ h
      simp only [guardSt, Bool.and_eq_true] at h0
      have ev := eval_defined hrel c hwf.1 h0.2
      obtain ⟨cs', ee, pe⟩ := ihe scope hwf.2.2 (guardSt L c s) cs hs hrun hrel h
      refine ⟨cs', ?_, pe.mono_ns (fun x => x.2)⟩
      simp only [Stmt.toCrep, evaluate_if, ev, hnz, Bool.false_eq_true, ↓reduceIte]
      exact ee
    · have hnz : ((c.eval L s.m).1 != 0) = true := by simpa using hz
      rw [exec_ite_nonzero L c t e s hrun hz] at h ⊢
      have h0 := exec_ok_mono L t true _ h
      simp only [guardSt, Bool.and_eq_true] at h0
      have ev := eval_defined hrel c hwf.1 h0.2
      obtain ⟨cs', et, pt⟩ := iht scope hwf.2.1 (guardSt L c s) cs hs hrun hrel h
      refine ⟨cs', ?_, pt.mono_ns (fun x => x.1)⟩
      simp only [Stmt.toCrep, evaluate_if, ev, hnz, ↓reduceIte]
      exact et
  | «while» n c b ihb =>
    intro scope hwf s cs hs hrun hrel h
    exact loop_sound L scope _ c b hwf.1 (ihb scope hwf.2) n s cs hs hrun hrel h
  | dec v e b ihb =>
    intro scope hwf s cs hs hrun hrel h
    rw [exec_dec_run L v e b s hrun] at h ⊢
    have h2 : (exec L b true (decIn L v e s)).m.ok = true := h
    have h1 := exec_ok_mono L b _ _ h2
    simp only [decIn, Bool.and_eq_true] at h1
    have ev := eval_defined hrel e hwf.2.1 h1.2
    have hv : v < s.m.vars.length := by rw [hs.1]; exact hwf.1
    have hs1 : (decIn L v e s).m.Shaped L := ⟨by simp [decIn, hs.1], hs.2⟩
    have hrel1 := rel_decIn v e hrel hv
    obtain ⟨cs2, eb, pb⟩ := ihb (v :: scope) hwf.2.2 (decIn L v e s) _ hs1 hrun hrel1 h2
    have hv2 : v < (exec L b true (decIn L v e s)).m.vars.length := by
      rw [(exec_shaped L b true _ hs1).1]; exact hwf.1
    have hamb : SameAmbient cs
        { cs2 with locals := Crep.restoreLocal cs.locals v cs2.locals } := pb.1
    refine ⟨{ cs2 with locals := Crep.restoreLocal cs.locals v cs2.locals }, ?_, ?_⟩
    · simp only [Stmt.toCrep, evaluate_dec, ev, eb]
      rfl
    · by_cases hvs : v ∈ scope
      · -- the slot was in scope: its outer binding is put back
        have hl : lookup v cs.locals = some (.Word (s.m.vars.getD v 0)) := by
          simpa [hvs] using hrel.1 v
        have hres : Crep.restoreLocal cs.locals v cs2.locals =
            Pancake.insert v (.Word (s.m.vars.getD v 0)) cs2.locals := by
          simp [Crep.restoreLocal, hl]
        rw [hres] at hamb ⊢
        have hmem : v ∈ cs.locals.map Prod.fst := by
          apply Classical.byContradiction
          intro hn
          rw [(lookup_eq_none_iff v cs.locals).mpr hn] at hl
          cases hl
        cases hr2 : (exec L b true (decIn L v e s)).ret with
        | false =>
          obtain ⟨hrel2, hk2⟩ := pb.rel hr2
          have hk2' : cs2.locals.map Prod.fst = cs.locals.map Prod.fst := by
            rw [hk2]; exact keys_insert_of_mem v _ cs.locals hmem
          refine Post.of_run hr2 hamb ⟨fun i => ?_, hrel2.2.1, hrel2.2.2.1, hrel2.2.2.2⟩ ?_
          · by_cases hiv : i = v
            · subst hiv
              simp [-List.getD_eq_getElem?_getD, decOut, lookup_insert_self, hvs, getD_set_self _ _ _ hv2]
            · have := hrel2.1 i
              simp only [List.mem_cons, hiv, false_or] at this
              simp [-List.getD_eq_getElem?_getD, decOut, lookup_insert_ne hiv, this, getD_set_ne _ _ _ _ hiv]
          · show (Pancake.insert v _ cs2.locals).map Prod.fst = _
            rw [keys_insert_of_mem v _ cs2.locals (by rw [hk2']; exact hmem), hk2']
        | true =>
          obtain ⟨⟨hnd, hout, hmem2⟩, _⟩ := pb.retrel hr2
          refine Post.of_ret hr2 hamb ⟨keys_insert_nodup v _ _ hnd, fun i hi => ?_, hmem2⟩
            (fun x => absurd hvs x.1)
          have hiv : i ≠ v := fun e => hi (e ▸ hvs)
          show lookup i (Pancake.insert v _ cs2.locals) = none
          rw [lookup_insert_ne hiv]
          exact hout i (by simp [hiv, hi])
      · -- the slot was new: it is erased
        have hl : lookup v cs.locals = none := by simpa [hvs] using hrel.1 v
        have hres : Crep.restoreLocal cs.locals v cs2.locals = Pancake.erase v cs2.locals := by
          simp [Crep.restoreLocal, hl]
        rw [hres] at hamb ⊢
        have hnm : v ∉ cs.locals.map Prod.fst := (lookup_eq_none_iff v cs.locals).mp hl
        cases hr2 : (exec L b true (decIn L v e s)).ret with
        | false =>
          obtain ⟨hrel2, hk2⟩ := pb.rel hr2
          have hk2' : (Pancake.erase v cs2.locals).map Prod.fst = cs.locals.map Prod.fst := by
            rw [keys_erase, hk2]
            show ((Pancake.insert v _ cs.locals).map Prod.fst).erase v = _
            rw [keys_insert_of_not_mem v _ cs.locals hnm, List.erase_append_right _ hnm]
            simp
          refine Post.of_run hr2 hamb ⟨fun i => ?_, hrel2.2.1, hrel2.2.2.1, hrel2.2.2.2⟩ hk2'
          by_cases hiv : i = v
          · subst hiv
            show lookup i (Pancake.erase i cs2.locals) = _
            rw [(lookup_eq_none_iff i _).mpr (by rw [hk2']; exact hnm)]
            simp [hvs]
          · have := hrel2.1 i
            simp only [List.mem_cons, hiv, false_or] at this
            show lookup i (Pancake.erase v cs2.locals) = _
            rw [lookup_erase_ne hiv, this]
            simp [-List.getD_eq_getElem?_getD, decOut, getD_set_ne _ _ _ _ hiv]
        | true =>
          obtain ⟨⟨hnd, hout, hmem2⟩, hnil⟩ := pb.retrel hr2
          have hnd' : ((Pancake.erase v cs2.locals).map Prod.fst).Nodup := by
            rw [keys_erase]; exact hnd.erase v
          refine Post.of_ret hr2 hamb ⟨hnd', fun i hi => ?_, hmem2⟩ (fun x => ?_)
          · show lookup i (Pancake.erase v cs2.locals) = none
            by_cases hiv : i = v
            · subst hiv
              rw [lookup_eq_none_iff, keys_erase]
              exact hnd.not_mem_erase
            · rw [lookup_erase_ne hiv]
              exact hout i (by simp [hiv, hi])
          · show Pancake.erase v cs2.locals = []
            rw [hnil x.2]
            rfl
  | ret e =>
    intro scope hwf s cs _ hrun hrel h
    rw [exec_ret_run L e s hrun] at h ⊢
    simp only [Bool.and_eq_true] at h
    have ev := eval_defined hrel e hwf h.2
    refine ⟨Crep.emptyLocals cs, ?_, Post.of_ret rfl (SameAmbient.refl cs)
      ⟨by simp [Crep.emptyLocals], fun _ _ => rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩
      (fun _ => rfl)⟩
    simp [Stmt.toCrep, evaluate_return, ev, St.result]
  | brk =>
    intro scope _ s cs _ hrun hrel _
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [exec_brk_run L s hrun]
    refine ⟨cs, ?_, Post.of_run hret (SameAmbient.refl cs) hrel rfl⟩
    simp [Stmt.toCrep, evaluate_break, St.result, hret]
  | cont =>
    intro scope _ s cs _ hrun hrel _
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [exec_cont_run L s hrun]
    refine ⟨cs, ?_, Post.of_run hret (SameAmbient.refl cs) hrel rfl⟩
    simp [Stmt.toCrep, evaluate_continue, St.result, hret, hbrk]
  | tick =>
    intro scope _ s cs _ hrun hrel h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [exec_tick_run L s hrun] at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hck' : s.m.clock.toNat ≠ 0 := fun e => h.2 (BitVec.eq_of_toNat_eq e)
    have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
    refine ⟨Crep.decClock cs, ?_, Post.of_run hret (SameAmbient.refl cs)
      ⟨hrel.1, hrel.2.1, hrel.2.2.1, by
        show cs.clock - 1 = (s.m.clock - 1).toNat
        rw [toNat_sub_one _ h.2, hrel.2.2.2]⟩ rfl⟩
    simp [Stmt.toCrep, evaluate_tick, hcn, St.result, hret, hbrk, hcnt]

/-- Soundness with shadowing allowed: an accepted unrolled run is the crepLang evaluation. After
a `Return` the locals are distinct slots of `scope`. -/
theorem exec_sound_scoped (L : Layout) (scope : List Nat) (p : Stmt) (s : St) (cs : CrepState)
    (hwf : p.WF L scope) (hs : s.m.Shaped L) (hrun : s.run = true) (hrel : Rel L scope s cs)
    (h : (exec L p true s).m.ok = true) :
    ∃ cs', Crep.evaluate p.toCrep cs = .ok ((exec L p true s).result, cs') ∧ SameAmbient cs cs' ∧
      (if (exec L p true s).ret then RelRetIn L scope (exec L p true s) cs'
        else Rel L scope (exec L p true s) cs') := by
  obtain ⟨cs', e, post⟩ := exec_soundAt L p scope hwf s cs hs hrun hrel h
  refine ⟨cs', e, post.1, ?_⟩
  cases hr : (exec L p true s).ret
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (post.rel hr).1
  · simp only [↓reduceIte]
    exact (post.retrel hr).1

/-- Soundness: an accepted unrolled run is the crepLang evaluation. `hns` is needed for the
`RelRet` clause only: a shadowing `Dec` around a `Return` leaves its outer binding in the locals
(`exec_sound_needs_noShadow`). -/
theorem exec_sound (L : Layout) (scope : List Nat) (p : Stmt) (s : St) (cs : CrepState)
    (hwf : p.WF L scope) (hns : p.NoShadow scope) (hs : s.m.Shaped L) (hrun : s.run = true)
    (hrel : Rel L scope s cs) (h : (exec L p true s).m.ok = true) :
    ∃ cs', Crep.evaluate p.toCrep cs = .ok ((exec L p true s).result, cs') ∧ SameAmbient cs cs' ∧
      (if (exec L p true s).ret then RelRet L (exec L p true s) cs'
        else Rel L scope (exec L p true s) cs') := by
  obtain ⟨cs', e, post⟩ := exec_soundAt L p scope hwf s cs hs hrun hrel h
  refine ⟨cs', e, post.1, ?_⟩
  cases hr : (exec L p true s).ret
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (post.rel hr).1
  · simp only [↓reduceIte]
    exact ⟨(post.retrel hr).2 hns, (post.retrel hr).1.2.2⟩

/-! ## Completeness -/

/-- The statement proved by induction: from an accepted live state whose clock is within every
loop bound, a crepLang evaluation is the accepted run, or ends with `Error` or `TimeOut`. -/
def ClassAt (L : Layout) (scope : List Nat) (p : Stmt) : Prop :=
  ∀ (s : St) (cs cs' : CrepState) (r : Option CrepResult), s.m.Shaped L → s.run = true →
    s.m.ok = true → Rel L scope s cs → p.Fits s.m.clock.toNat →
    Crep.evaluate p.toCrep cs = .ok (r, cs') →
    ((exec L p true s).m.ok = true ∧ r = (exec L p true s).result) ∨
      r = some .Error ∨ r = some .TimeOut

theorem loop_classify (L : Layout) (scope : List Nat) (ns : Prop) (c : FExp) (b : Stmt)
    (hc : expWF L scope c) (hsound : SoundAt L scope ns b) (ihb : ClassAt L scope b) :
    ∀ (n : Nat) (s : St) (cs cs' : CrepState) (r : Option CrepResult), s.m.Shaped L →
      s.run = true → s.m.ok = true → Rel L scope s cs → s.m.clock.toNat ≤ n →
      b.Fits s.m.clock.toNat →
      Crep.evaluate (.While c.toCrep b.toCrep) cs = .ok (r, cs') →
      ((loop L c (exec L b) n true s).m.ok = true ∧
          r = (loop L c (exec L b) n true s).result) ∨
        r = some .Error ∨ r = some .TimeOut := by
  intro n
  induction n with
  | zero =>
    intro s cs cs' r _ hrun hok hrel hn _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s.m).2 = true
    · simp only [eval_defined hrel c hc hd] at h
      by_cases hz : (c.eval L s.m).1 = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
        cases h
        refine .inl ?_
        rw [loop_zero L c _ s hrun]
        simp [hok, hd, hz, St.result, hret, hbrk, hcnt]
      · have hne : ((c.eval L s.m).1 == 0) = false := by simpa using hz
        have hcn : (cs.clock == 0) = true := by
          simp only [hrel.2.2.2, beq_iff_eq]; omega
        simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact .inr (.inr rfl)
    · simp only [eval_undefined hrel c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | succ n ih =>
    intro s cs cs' r hs hrun hok hrel hn hfit h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s.m).2 = true
    · simp only [eval_defined hrel c hc hd] at h
      by_cases hz : (c.eval L s.m).1 = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
        cases h
        refine .inl ?_
        rw [loop_succ_exit L c _ (exec_disabled L b) n s hrun hz]
        simp [guardSt, hok, hd, St.result, hret, hbrk, hcnt]
      · have hne : ((c.eval L s.m).1 == 0) = false := by simpa using hz
        by_cases hck : s.m.clock = 0
        · have hcn : (cs.clock == 0) = true := by simp [hrel.2.2.2, hck]
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
          cases h
          exact .inr (.inr rfl)
        · have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
          have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
          have e1 : (loopIn L c s).m.clock.toNat = s.m.clock.toNat - 1 := toNat_sub_one _ hck
          have hckb : (s.m.clock != 0) = true := bne_iff_ne.mpr hck
          have hok1 : (loopIn L c s).m.ok = true := by
            show (s.m.ok && (c.eval L s.m).2 && (s.m.clock != 0)) = true
            rw [hok, hd, hckb]; rfl
          have hrel1 : Rel L scope (loopIn L c s) (Crep.decClock cs) :=
            ⟨hrel.1, hrel.2.1, hrel.2.2.1, by
              show cs.clock - 1 = (s.m.clock - 1).toNat
              rw [toNat_sub_one _ hck, hrel.2.2.2]⟩
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
          rw [loop_succ_live L c _ n s hrun hz]
          cases h1 : Crep.evaluate b.toCrep (Crep.decClock cs) with
          | error m => rw [h1] at h; cases h
          | ok q =>
            obtain ⟨r1, cs1⟩ := q
            rw [h1] at h
            have hfit1 : b.Fits (loopIn L c s).m.clock.toNat :=
              Stmt.Fits.mono (by rw [e1]; omega) b hfit
            rcases ihb (loopIn L c s) (Crep.decClock cs) cs1 r1 hs hrun hok1 hrel1 hfit1 h1
              with ⟨okb, rfl⟩ | rfl | rfl
            · obtain ⟨cs2, eb, pb⟩ := hsound (loopIn L c s) (Crep.decClock cs) hs hrun hrel1 okb
              have hcs : cs2 = cs1 := by simpa [eb] using h1
              subst hcs
              have cle := exec_clock_le L b true _ okb
              have cb : cs2.clock ≤ (Crep.decClock cs).clock := by
                rw [pb.clock, hrel1.2.2.2]
                exact cle
              have pb' : Post L scope ns (loopOut (exec L b true (loopIn L c s))) cs cs2 :=
                (pb.congr rfl rfl).rebase (SameAmbient.refl cs) rfl
              simp only at h
              rw [fixClock_of_le cb] at h
              cases hr2 : (exec L b true (loopIn L c s)).ret with
              | true =>
                have hin : loop L c (exec L b) n (!(exec L b true (loopIn L c s)).brk)
                    (loopOut (exec L b true (loopIn L c s))) =
                    loopOut (exec L b true (loopIn L c s)) :=
                  loop_inert L c _ (exec_disabled L b) n _ _ (by simp [St.run, loopOut, hr2])
                rw [hin]
                simp [St.result, hr2] at h
                exact .inl ⟨okb, by rw [← h.1]; simp [St.result, loopOut, hr2]⟩
              | false =>
                cases hb2 : (exec L b true (loopIn L c s)).brk with
                | true =>
                  have hin : loop L c (exec L b) n (!true)
                      (loopOut (exec L b true (loopIn L c s))) =
                      loopOut (exec L b true (loopIn L c s)) :=
                    loop_inert L c _ (exec_disabled L b) n _ _ (by simp)
                  rw [hin]
                  simp [St.result, hr2, hb2] at h
                  exact .inl ⟨okb, by rw [← h.1]; simp [St.result, loopOut, hr2]⟩
                | false =>
                  have hrun3 : (loopOut (exec L b true (loopIn L c s))).run = true := by
                    simp [St.run, loopOut, hr2]
                  have hw : Crep.evaluate (.While c.toCrep b.toCrep) cs2 = .ok (r, cs') := by
                    cases hc2 : (exec L b true (loopIn L c s)).cnt <;>
                      simpa [St.result, hr2, hb2, hc2] using h
                  simp only [Bool.not_false]
                  exact ih (loopOut (exec L b true (loopIn L c s))) cs2 cs' r
                    (exec_shaped L b true (loopIn L c s) hs) hrun3 okb (pb'.rel hr2).1
                    (by show (exec L b true (loopIn L c s)).m.clock.toNat ≤ n; omega)
                    (Stmt.Fits.mono
                      (by show (exec L b true (loopIn L c s)).m.clock.toNat ≤ _; omega) b hfit)
                    hw
            · simp only at h; cases h; exact .inr (.inl rfl)
            · simp only at h; cases h; exact .inr (.inr rfl)
    · simp only [eval_undefined hrel c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)

theorem exec_classAt (L : Layout) :
    ∀ (p : Stmt) (scope : List Nat), p.WF L scope → ClassAt L scope p := by
  intro p
  induction p with
  | skip =>
    intro scope _ s cs cs' r _ hrun hok _ _ h
    rw [Stmt.toCrep, evaluate_skip] at h
    cases h
    have e : exec L .skip true s = s := rfl
    rw [e]
    exact .inl ⟨hok, (result_of_run hrun).symm⟩
  | assign i e =>
    intro scope hwf s cs cs' r _ hrun hok hrel _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    simp only [Stmt.toCrep, evaluate_assign] at h
    rw [exec_assign_run L i e s hrun]
    by_cases hd : (e.eval L s.m).2 = true
    · have hl := hrel.1 i
      simp only [hwf.2.1, ↓reduceIte] at hl
      simp only [eval_defined hrel e hwf.2.2 hd, hl] at h
      cases h
      exact .inl (by simp [hok, hd, St.result, hret, hbrk, hcnt])
    · simp only [eval_undefined hrel e hwf.2.2 (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | store a v =>
    intro scope hwf s cs cs' r _ hrun hok hrel _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    simp only [Stmt.toCrep, evaluate_store] at h
    rw [exec_store_run L a v s hrun]
    by_cases hda : (a.eval L s.m).2 = true
    · by_cases hdv : (v.eval L s.m).2 = true
      · simp only [eval_defined hrel a hwf.1 hda, eval_defined hrel v hwf.2 hdv] at h
        by_cases hf : (selLoad s.m.mem L.base (a.eval L s.m).1).2 = true
        · have hmem : (a.eval L s.m).1 ∈ addrsFrom L.base s.m.mem.length := by
            have := contains_addrsFrom s.m.mem L.base (a.eval L s.m).1
            rw [hf] at this
            simpa using this
          simp [memStoreWord, hrel.2.1, hmem] at h
          exact .inl ⟨by simp [hok, hda, hdv, hf],
            by rw [← h.1]; simp [St.result, hret, hbrk, hcnt]⟩
        · have hmem : (a.eval L s.m).1 ∉ addrsFrom L.base s.m.mem.length := by
            have := contains_addrsFrom s.m.mem L.base (a.eval L s.m).1
            rw [Bool.not_eq_true] at hf
            rw [hf] at this
            simpa using this
          simp [memStoreWord, hrel.2.1, hmem] at h
          exact .inr (.inl h.1.symm)
      · simp only [eval_defined hrel a hwf.1 hda,
          eval_undefined hrel v hwf.2 (by simpa using hdv)] at h
        cases h
        exact .inr (.inl rfl)
    · simp only [eval_undefined hrel a hwf.1 (by simpa using hda)] at h
      cases h
      exact .inr (.inl rfl)
  | seq a b iha ihb =>
    intro scope hwf s cs cs' r hs hrun hok hrel hfit h
    have e : exec L (.seq a b) true s = exec L b true (exec L a true s) := rfl
    rw [e]
    simp only [Stmt.toCrep, evaluate_seq] at h
    cases h1 : Crep.evaluate a.toCrep cs with
    | error m => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨r1, cs1⟩ := q
      rw [h1] at h
      rcases iha scope hwf.1 s cs cs1 r1 hs hrun hok hrel hfit.1 h1 with ⟨oka, rfl⟩ | rfl | rfl
      · obtain ⟨cs2, ea, pa⟩ := exec_soundAt L a scope hwf.1 s cs hs hrun hrel oka
        have hcs : cs2 = cs1 := by simpa [ea] using h1
        subst hcs
        have cle := exec_clock_le L a true s oka
        have ca : cs2.clock ≤ cs.clock := by
          rw [pa.clock, hrel.2.2.2]
          exact cle
        by_cases hr1 : (exec L a true s).run = true
        · obtain ⟨hret1, _, _⟩ := flags_of_run hr1
          rw [result_of_run hr1] at h
          simp only at h
          rw [fixClock_of_le ca] at h
          exact ihb scope hwf.2 _ cs2 cs' r (exec_shaped L a true s hs) hr1 oka (pa.rel hret1).1
            (Stmt.Fits.mono cle b hfit.2) h
        · obtain ⟨x, hx⟩ := result_some_of_not_run hr1
          rw [hx] at h
          simp only at h
          cases h
          rw [exec_inert L b true _ (by simpa using hr1)]
          exact .inl ⟨oka, hx.symm⟩
      · simp only at h; cases h; exact .inr (.inl rfl)
      · simp only at h; cases h; exact .inr (.inr rfl)
  | ite c t e iht ihe =>
    intro scope hwf s cs cs' r hs hrun hok hrel hfit h
    simp only [Stmt.toCrep, evaluate_if] at h
    by_cases hd : (c.eval L s.m).2 = true
    · simp only [eval_defined hrel c hwf.1 hd] at h
      have hok0 : (guardSt L c s).m.ok = true := by simp [guardSt, hok, hd]
      by_cases hz : (c.eval L s.m).1 = 0
      · have hnz : ((c.eval L s.m).1 != 0) = false := by simpa using hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        rw [exec_ite_zero L c t e s hrun hz]
        exact ihe scope hwf.2.2 (guardSt L c s) cs cs' r hs hrun hok0 hrel hfit.2 h
      · have hnz : ((c.eval L s.m).1 != 0) = true := by simpa using hz
        simp only [hnz, ↓reduceIte] at h
        rw [exec_ite_nonzero L c t e s hrun hz]
        exact iht scope hwf.2.1 (guardSt L c s) cs cs' r hs hrun hok0 hrel hfit.1 h
    · simp only [eval_undefined hrel c hwf.1 (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | «while» n c b ihb =>
    intro scope hwf s cs cs' r hs hrun hok hrel hfit h
    exact loop_classify L scope _ c b hwf.1 (exec_soundAt L b scope hwf.2) (ihb scope hwf.2) n s
      cs cs' r hs hrun hok hrel hfit.1 hfit.2 h
  | dec v e b ihb =>
    intro scope hwf s cs cs' r hs hrun hok hrel hfit h
    simp only [Stmt.toCrep, evaluate_dec] at h
    rw [exec_dec_run L v e b s hrun]
    by_cases hd : (e.eval L s.m).2 = true
    · simp only [eval_defined hrel e hwf.2.1 hd] at h
      have hv : v < s.m.vars.length := by rw [hs.1]; exact hwf.1
      have hs1 : (decIn L v e s).m.Shaped L := ⟨by simp [decIn, hs.1], hs.2⟩
      have hok1 : (decIn L v e s).m.ok = true := by simp [decIn, hok, hd]
      cases h1 : Crep.evaluate b.toCrep
          { cs with locals := Pancake.insert v (.Word (e.eval L s.m).1) cs.locals } with
      | error m => rw [h1] at h; cases h
      | ok q =>
        obtain ⟨r1, cs1⟩ := q
        rw [h1] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rcases ihb (v :: scope) hwf.2.2 (decIn L v e s) _ cs1 _ hs1 hrun hok1
            (rel_decIn v e hrel hv) hfit h1 with ⟨okb, hr⟩ | hr | hr
        · exact .inl ⟨okb, hr⟩
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
    · simp only [eval_undefined hrel e hwf.2.1 (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | ret e =>
    intro scope hwf s cs cs' r _ hrun hok hrel _ h
    simp only [Stmt.toCrep, evaluate_return] at h
    rw [exec_ret_run L e s hrun]
    by_cases hd : (e.eval L s.m).2 = true
    · simp only [eval_defined hrel e hwf hd] at h
      cases h
      exact .inl (by simp [hok, hd, St.result])
    · simp only [eval_undefined hrel e hwf (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | brk =>
    intro scope _ s cs cs' r _ hrun hok _ _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    simp only [Stmt.toCrep, evaluate_break] at h
    cases h
    rw [exec_brk_run L s hrun]
    exact .inl (by simp [hok, St.result, hret])
  | cont =>
    intro scope _ s cs cs' r _ hrun hok _ _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    simp only [Stmt.toCrep, evaluate_continue] at h
    cases h
    rw [exec_cont_run L s hrun]
    exact .inl (by simp [hok, St.result, hret, hbrk])
  | tick =>
    intro scope _ s cs cs' r _ hrun hok hrel _ h
    obtain ⟨hret, hbrk, hcnt⟩ := flags_of_run hrun
    simp only [Stmt.toCrep, evaluate_tick] at h
    rw [exec_tick_run L s hrun]
    by_cases hck : s.m.clock = 0
    · have hcn : (cs.clock == 0) = true := by simp [hrel.2.2.2, hck]
      simp only [hcn, ↓reduceIte] at h
      cases h
      exact .inr (.inr rfl)
    · have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
      simp only [hcn, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      have hckb : (s.m.clock != 0) = true := bne_iff_ne.mpr hck
      exact .inl ⟨by show (s.m.ok && (s.m.clock != 0)) = true; rw [hok, hckb]; rfl,
        by simp [St.result, hret, hbrk, hcnt]⟩

/-- Completeness, as a classification of every crepLang evaluation within the loop bounds. -/
theorem exec_classify (L : Layout) (scope : List Nat) (p : Stmt) (s : St) (cs cs' : CrepState)
    (r : Option CrepResult) (hwf : p.WF L scope) (hs : s.m.Shaped L) (hrun : s.run = true)
    (hok : s.m.ok = true) (hrel : Rel L scope s cs) (hfit : p.Fits s.m.clock.toNat)
    (h : Crep.evaluate p.toCrep cs = .ok (r, cs')) :
    ((exec L p true s).m.ok = true ∧ r = (exec L p true s).result) ∨
      r = some .Error ∨ r = some .TimeOut :=
  exec_classAt L p scope hwf s cs cs' r hs hrun hok hrel hfit h

/-! ## The entry call -/

/-- The state entering the body of the entry function. -/
def entryIn (s : St) : St :=
  { s with m := { s.m with ok := s.m.ok && s.m.clock != 0, clock := s.m.clock - 1 } }

theorem lookupCode_entry {f : Name} {body : Crep.Prog} {code : List (Name × Crep.Function)}
    (hcode : lookup f code = some ⟨[], body⟩) : Crep.lookupCode code f [] = some (body, []) := by
  simp [Crep.lookupCode, hcode, allDistinct]

/-- The entry call. `code` maps `f` to a parameterless function with this body. -/
theorem execEntry_sound (L : Layout) (f : Name) (body : Stmt) (s : St) (cs : CrepState)
    (hwf : body.WF L []) (hs : s.m.Shaped L) (hrun : s.run = true) (hrel : Rel L [] s cs)
    (hcode : lookup f cs.code = some ⟨[], body.toCrep⟩)
    (h : (execEntry L body s).m.ok = true) :
    ∃ cs', Crep.evaluate (.Call none f []) cs =
        .ok (some (.Return (.Word (execEntry L body s).rv)), cs') ∧
      SameAmbient cs cs' ∧ RelRet L (execEntry L body s) cs' := by
  have h' : ((exec L body true (entryIn s)).m.ok && (exec L body true (entryIn s)).ret) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨h2, hr2⟩ := h'
  have h1 := exec_ok_mono L body _ _ h2
  simp only [entryIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  have hck : s.m.clock ≠ 0 := h1.2
  have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
  have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
  have hrel1 : Rel L [] (entryIn s) { Crep.decClock cs with locals := [] } :=
    ⟨fun i => by simp [Pancake.lookup], hrel.2.1, hrel.2.2.1, by
      show cs.clock - 1 = (s.m.clock - 1).toNat
      rw [toNat_sub_one _ hck, hrel.2.2.2]⟩
  obtain ⟨cs2, eb, pb⟩ := exec_soundAt L body [] hwf (entryIn s) _ hs hrun hrel1 h2
  have cb : cs2.clock ≤ ({ Crep.decClock cs with locals := [] } : CrepState).clock := by
    rw [pb.clock, hrel1.2.2.2]
    exact exec_clock_le L body true _ h2
  have hamb : SameAmbient cs (Crep.emptyLocals cs2) := pb.1
  refine ⟨Crep.emptyLocals cs2, ?_, hamb, rfl, (pb.retrel hr2).1.2.2⟩
  show _ = Except.ok (some (CrepResult.Return (.Word (exec L body true (entryIn s)).rv)), _)
  rw [evaluate_call_tail]
  simp only [Crep.evalList, lookupCode_entry hcode, hcn, Bool.false_eq_true, ↓reduceIte, eb]
  rw [fixClock_of_le cb]
  simp [St.result, hr2]

/-- Every crepLang evaluation of the entry call within the loop bounds is the accepted run, or
ends in `Error` or `TimeOut`. -/
theorem execEntry_classify (L : Layout) (f : Name) (body : Stmt) (s : St) (cs cs' : CrepState)
    (r : Option CrepResult) (hwf : body.WF L []) (hs : s.m.Shaped L) (hrun : s.run = true)
    (hok : s.m.ok = true) (hrel : Rel L [] s cs)
    (hcode : lookup f cs.code = some ⟨[], body.toCrep⟩)
    (hfit : body.Fits s.m.clock.toNat)
    (h : Crep.evaluate (.Call none f []) cs = .ok (r, cs')) :
    ((execEntry L body s).m.ok = true ∧
        r = some (.Return (.Word (execEntry L body s).rv))) ∨
      r = some .Error ∨ r = some .TimeOut := by
  show (((exec L body true (entryIn s)).m.ok && (exec L body true (entryIn s)).ret) = true ∧
      r = some (.Return (.Word (exec L body true (entryIn s)).rv))) ∨ _
  rw [evaluate_call_tail] at h
  simp only [Crep.evalList, lookupCode_entry hcode] at h
  by_cases hck : s.m.clock = 0
  · have hcn : (cs.clock == 0) = true := by simp [hrel.2.2.2, hck]
    simp only [hcn, ↓reduceIte] at h
    cases h
    exact .inr (.inr rfl)
  · have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
    have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
    have e1 : (entryIn s).m.clock.toNat = s.m.clock.toNat - 1 := toNat_sub_one _ hck
    have hckb : (s.m.clock != 0) = true := bne_iff_ne.mpr hck
    have hok1 : (entryIn s).m.ok = true := by
      show (s.m.ok && (s.m.clock != 0)) = true
      rw [hok, hckb]; rfl
    have hrel1 : Rel L [] (entryIn s) { Crep.decClock cs with locals := [] } :=
      ⟨fun i => by simp [Pancake.lookup], hrel.2.1, hrel.2.2.1, by
        show cs.clock - 1 = (s.m.clock - 1).toNat
        rw [toNat_sub_one _ hck, hrel.2.2.2]⟩
    have hfit1 : body.Fits (entryIn s).m.clock.toNat :=
      Stmt.Fits.mono (by rw [e1]; omega) body hfit
    simp only [hcn, Bool.false_eq_true, ↓reduceIte] at h
    cases h1 : Crep.evaluate body.toCrep { Crep.decClock cs with locals := [] } with
    | error m => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨r1, cs1⟩ := q
      rw [h1] at h
      rcases exec_classAt L body [] hwf (entryIn s) _ cs1 r1 hs hrun hok1 hrel1 hfit1 h1
        with ⟨okb, rfl⟩ | rfl | rfl
      · cases hr2 : (exec L body true (entryIn s)).ret with
        | true =>
          simp [St.result, hr2] at h
          exact .inl ⟨by simp [okb], h.1.symm⟩
        | false =>
          refine .inr (.inl ?_)
          cases hb2 : (exec L body true (entryIn s)).brk <;>
            cases hc2 : (exec L body true (entryIn s)).cnt <;>
            simp [St.result, hr2, hb2, hc2] at h <;> exact h.1.symm
      · simp only at h; cases h; exact .inr (.inl rfl)
      · simp only at h; cases h; exact .inr (.inr rfl)

/-! ## Parameterized entry calls (`fn.params != []`) -/

theorem evalList_consts (cs : CrepState) :
    ∀ (args : List Word), Crep.evalList cs (args.map .Const) = some (args.map WordLab.Word)
  | [] => by simp [Crep.evalList]
  | w :: ws => by
    simp only [List.map_cons]
    rw [Crep.evalList]
    simp [Crep.eval, evalList_consts cs ws]

private theorem allDistinct_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → allDistinct l = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    exact ⟨fun y hy hxy => h.1 (hxy ▸ hy), allDistinct_of_nodup h.2⟩

theorem lookupCode_entry_params {f : Name} {params : List Nat} {body : Crep.Prog}
    {code : List (Name × Crep.Function)} {args : List Word}
    (hcode : lookup f code = some ⟨params, body⟩) (hnd : params.Nodup)
    (hlen : params.length = args.length) :
    Crep.lookupCode code f (args.map WordLab.Word) = some (body, params.zip (args.map WordLab.Word)) := by
  simp [Crep.lookupCode, hcode, allDistinct_of_nodup hnd, hlen]

private theorem lookup_zip_params :
    ∀ (params : List Nat) (args : List Word) (vars : List Word),
      params.Nodup → params.length = args.length →
      (∀ k (hk : k < params.length), vars.getD params[k] 0 = args.getD k 0) →
      ∀ i, lookup i (params.zip (args.map WordLab.Word)) =
        if i ∈ params then some (WordLab.Word (vars.getD i 0)) else none
  | [], [], _, _, _, _, i => by simp [Pancake.lookup]
  | p :: ps, w :: ws, vars, hnd, hlen, hvars, i => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, Pancake.lookup, List.mem_cons]
    by_cases hi : i = p
    · subst hi
      simp only [beq_self_eq_true, ↓reduceIte, true_or]
      have h0 := hvars 0 (by simp)
      simp only [List.getElem_cons_zero, List.getD_cons_zero] at h0
      rw [h0]
    · have hb : (i == p) = false := by simpa using hi
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hi, false_or]
      exact lookup_zip_params ps ws vars hnd.2 (by simpa using hlen)
        (fun k hk => by
          have := hvars (k + 1) (by simp; omega)
          simpa [List.getElem_cons_succ, List.getD_cons_succ] using this) i

/-- Parameterized entry call soundness: `f` takes `params` bound to `args`, which are placed in
the corresponding variable slots of `s.m.vars`. -/
theorem execEntry_params_sound (L : Layout) (f : Name) (params : List Nat) (args : List Word)
    (body : Stmt) (s : St) (cs : CrepState)
    (hwf : body.WF L params) (hs : s.m.Shaped L) (hrun : s.run = true)
    (hmem : cs.memaddrs = addrsFrom L.base s.m.mem.length ∧
      cs.memory = memFrom L.base s.m.mem ∧ cs.clock = s.m.clock.toNat)
    (hcode : lookup f cs.code = some ⟨params, body.toCrep⟩)
    (hnd : params.Nodup) (hlen : params.length = args.length)
    (hargs : ∀ k (hk : k < params.length), s.m.vars.getD params[k] 0 = args.getD k 0)
    (h : (execEntry L body s).m.ok = true) :
    ∃ cs', Crep.evaluate (.Call none f (args.map .Const)) cs =
        .ok (some (.Return (.Word (execEntry L body s).rv)), cs') ∧
      SameAmbient cs cs' ∧ RelRet L (execEntry L body s) cs' := by
  have h' : ((exec L body true (entryIn s)).m.ok && (exec L body true (entryIn s)).ret) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨h2, hr2⟩ := h'
  have h1 := exec_ok_mono L body _ _ h2
  simp only [entryIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  have hck : s.m.clock ≠ 0 := h1.2
  have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
  have hcn : (cs.clock == 0) = false := by simpa [hmem.2.2] using hck'
  have hrel1 : Rel L params (entryIn s)
      { Crep.decClock cs with locals := params.zip (args.map .Word) } :=
    ⟨lookup_zip_params params args s.m.vars hnd hlen hargs, hmem.1, hmem.2.1, by
      show cs.clock - 1 = (s.m.clock - 1).toNat
      rw [toNat_sub_one _ hck, hmem.2.2]⟩
  obtain ⟨cs2, eb, pb⟩ := exec_soundAt L body params hwf (entryIn s) _ hs hrun hrel1 h2
  have cb : cs2.clock ≤ ({ Crep.decClock cs with locals := params.zip (args.map .Word) } : CrepState).clock := by
    rw [pb.clock, hrel1.2.2.2]
    exact exec_clock_le L body true _ h2
  have hamb : SameAmbient cs (Crep.emptyLocals cs2) := pb.1
  refine ⟨Crep.emptyLocals cs2, ?_, hamb, rfl, (pb.retrel hr2).1.2.2⟩
  show _ = Except.ok (some (CrepResult.Return (.Word (exec L body true (entryIn s)).rv)), _)
  rw [evaluate_call_tail]
  simp only [evalList_consts, lookupCode_entry_params hcode hnd hlen, hcn,
    Bool.false_eq_true, ↓reduceIte, eb]
  rw [fixClock_of_le cb]
  simp [St.result, hr2]

/-- Parameterized entry call classification (for completeness). -/
theorem execEntry_params_classify (L : Layout) (f : Name) (params : List Nat) (args : List Word)
    (body : Stmt) (s : St) (cs cs' : CrepState) (r : Option CrepResult)
    (hwf : body.WF L params) (hs : s.m.Shaped L) (hrun : s.run = true)
    (hok : s.m.ok = true)
    (hmem : cs.memaddrs = addrsFrom L.base s.m.mem.length ∧
      cs.memory = memFrom L.base s.m.mem ∧ cs.clock = s.m.clock.toNat)
    (hcode : lookup f cs.code = some ⟨params, body.toCrep⟩)
    (hnd : params.Nodup) (hlen : params.length = args.length)
    (hargs : ∀ k (hk : k < params.length), s.m.vars.getD params[k] 0 = args.getD k 0)
    (hfit : body.Fits s.m.clock.toNat)
    (h : Crep.evaluate (.Call none f (args.map .Const)) cs = .ok (r, cs')) :
    ((execEntry L body s).m.ok = true ∧
        r = some (.Return (.Word (execEntry L body s).rv))) ∨
      r = some .Error ∨ r = some .TimeOut := by
  show (((exec L body true (entryIn s)).m.ok && (exec L body true (entryIn s)).ret) = true ∧
      r = some (.Return (.Word (exec L body true (entryIn s)).rv))) ∨ _
  rw [evaluate_call_tail] at h
  simp only [evalList_consts, lookupCode_entry_params hcode hnd hlen] at h
  by_cases hck : s.m.clock = 0
  · have hcn : (cs.clock == 0) = true := by simp [hmem.2.2, hck]
    simp only [hcn, ↓reduceIte] at h
    cases h
    exact .inr (.inr rfl)
  · have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
    have hcn : (cs.clock == 0) = false := by simpa [hmem.2.2] using hck'
    have e1 : (entryIn s).m.clock.toNat = s.m.clock.toNat - 1 := toNat_sub_one _ hck
    have hckb : (s.m.clock != 0) = true := bne_iff_ne.mpr hck
    have hok1 : (entryIn s).m.ok = true := by
      show (s.m.ok && (s.m.clock != 0)) = true
      rw [hok, hckb]; rfl
    have hrel1 : Rel L params (entryIn s)
        { Crep.decClock cs with locals := params.zip (args.map .Word) } :=
      ⟨lookup_zip_params params args s.m.vars hnd hlen hargs, hmem.1, hmem.2.1, by
        show cs.clock - 1 = (s.m.clock - 1).toNat
        rw [toNat_sub_one _ hck, hmem.2.2]⟩
    have hfit1 : body.Fits (entryIn s).m.clock.toNat :=
      Stmt.Fits.mono (by rw [e1]; omega) body hfit
    simp only [hcn, Bool.false_eq_true, ↓reduceIte] at h
    cases h1 : Crep.evaluate body.toCrep
        { Crep.decClock cs with locals := params.zip (args.map .Word) } with
    | error m => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨r1, cs1⟩ := q
      rw [h1] at h
      rcases exec_classAt L body params hwf (entryIn s) _ cs1 r1 hs hrun hok1 hrel1 hfit1 h1
        with ⟨okb, rfl⟩ | rfl | rfl
      · cases hr2 : (exec L body true (entryIn s)).ret with
        | true =>
          simp [St.result, hr2] at h
          exact .inl ⟨by simp [okb], h.1.symm⟩
        | false =>
          refine .inr (.inl ?_)
          cases hb2 : (exec L body true (entryIn s)).brk <;>
            cases hc2 : (exec L body true (entryIn s)).cnt <;>
            simp [St.result, hr2, hb2, hc2] at h <;> exact h.1.symm
      · simp only at h; cases h; exact .inr (.inl rfl)
      · simp only at h; cases h; exact .inr (.inr rfl)

/-! ## Teeth

Each weakening of the definitions or of the hypotheses is refuted on a concrete program. -/

namespace Tooth

def L1 : Layout := ⟨1, 0, 0⟩

/-- One slot holding `v`, no cells, no completion pending. -/
def st (v clock : Word) : St := ⟨⟨[v], [], clock, true⟩, false, 0, false, false⟩

def cst (locals : List (Nat × WordLab)) (clock : Nat) (code : List (Name × Crep.Function)) :
    CrepState :=
  ⟨locals, [], [], [], [], clock, false, 0, 0, code, 0, []⟩

theorem rel_st (v clock : Word) (code : List (Name × Crep.Function)) :
    Rel L1 [0] (st v clock) (cst [(0, .Word v)] clock.toNat code) := by
  refine ⟨fun i => ?_, rfl, rfl, rfl⟩
  by_cases h : i = 0
  · subst h; simp [cst, st, Pancake.lookup]
  · simp [cst, Pancake.lookup, h]

/-- The mutant of `loop` in which a copy whose body broke does not disable the rest. -/
def loopKeep (L : Layout) (c : FExp) (body : Bool → St → St) : Nat → Bool → St → St
  | 0, en, s =>
    let g := en && s.run
    let r := c.eval L s.m
    { s with m := { s.m with ok := s.m.ok && (!g || (r.2 && r.1 == 0)) } }
  | n + 1, en, s =>
    let g := en && s.run
    let r := c.eval L s.m
    let live := g && r.1 != 0
    let s1 : St :=
      { s with m := { s.m with
          ok := s.m.ok && (!g || r.2) && (!live || s.m.clock != 0)
          clock := if live then s.m.clock - 1 else s.m.clock } }
    let s2 := body live s1
    let s3 : St := { s2 with cnt := s2.cnt && !live, brk := s2.brk && !live }
    loopKeep L c body n live s3

/-- `while (x) { x = x - 1; break }`. -/
def decBreak : Stmt := .seq (.assign 0 (.op .Sub (.var 0) (.const 1))) .brk

/-- Tooth 1: the mutant loop accepts a run from `x = 2` that ends with `x = 0`, but crepLang
leaves the loop at the `Break` with `x = 1`. -/
theorem loopKeep_accepts_wrong_state :
    (loopKeep L1 (.var 0) (exec L1 decBreak) 2 true (st 2 5)).m.ok = true ∧
    ∀ cs', Crep.evaluate (Stmt.while 2 (.var 0) decBreak).toCrep (cst [(0, .Word 2)] 5 []) =
        .ok (none, cs') →
      ¬ Rel L1 [0] (loopKeep L1 (.var 0) (exec L1 decBreak) 2 true (st 2 5)) cs' := by
  have hm : (loopKeep L1 (.var 0) (exec L1 decBreak) 2 true (st 2 5)).m.vars = [0] := by decide
  refine ⟨by decide, fun cs' he hrel => ?_⟩
  have hwf : (Stmt.while 2 (.var 0) decBreak).WF L1 [0] := by
    simp [Stmt.WF, expWF, decBreak, L1]
  have hok : (exec L1 (Stmt.while 2 (.var 0) decBreak) true (st 2 5)).m.ok = true := by decide
  have hret : (exec L1 (Stmt.while 2 (.var 0) decBreak) true (st 2 5)).ret = false := by decide
  have hv : (exec L1 (Stmt.while 2 (.var 0) decBreak) true (st 2 5)).m.vars = [1] := by decide
  obtain ⟨cs1, e1, _, r1⟩ := exec_sound_scoped L1 [0] _ (st 2 5) (cst [(0, .Word 2)] 5 [])
    hwf ⟨rfl, rfl⟩ rfl (rel_st 2 5 []) hok
  rw [he] at e1
  simp only [Except.ok.injEq, Prod.mk.injEq] at e1
  obtain ⟨_, rfl⟩ := e1
  simp only [hret, Bool.false_eq_true, ↓reduceIte] at r1
  have a := r1.1 0
  have b := hrel.1 0
  rw [hv] at a
  rw [hm] at b
  rw [a] at b
  simp at b

/-- Tooth 2a: without `hrun`, soundness fails. From a state with `Break` pending the run is
inert and stands for `Break`, but crepLang performs the assignment and ends normally. -/
theorem sound_needs_run :
    let s : St := { st 2 5 with brk := true }
    (Stmt.assign 0 (.const 7)).WF L1 [0] ∧ s.m.Shaped L1 ∧
    Rel L1 [0] s (cst [(0, .Word 2)] 5 []) ∧
    (exec L1 (.assign 0 (.const 7)) true s).m.ok = true ∧
    ¬ ∃ cs', Crep.evaluate (Stmt.assign 0 (.const 7)).toCrep (cst [(0, .Word 2)] 5 []) =
      .ok ((exec L1 (.assign 0 (.const 7)) true s).result, cs') := by
  refine ⟨by simp [Stmt.WF, expWF, L1], ⟨rfl, rfl⟩, rel_st 2 5 [], by decide, ?_⟩
  rintro ⟨cs', h⟩
  have hres : (exec L1 (.assign 0 (.const 7)) true { st 2 5 with brk := true }).result =
      some .Break := rfl
  rw [hres] at h
  simp [Stmt.toCrep, FExp.toCrep, evaluate_assign, Crep.eval, cst, Pancake.lookup] at h

/-- Tooth 2b: without the scope part of `Rel`, soundness fails. With slot `0` undeclared in
crepLang the unrolled run accepts the assignment, and crepLang reports `Error`. -/
theorem sound_needs_scope :
    let cs := cst [] 5 []
    (Stmt.assign 0 (.const 7)).WF L1 [0] ∧ (st 2 5).m.Shaped L1 ∧ (st 2 5).run = true ∧
    cs.memaddrs = addrsFrom L1.base (st 2 5).m.mem.length ∧
    cs.memory = memFrom L1.base (st 2 5).m.mem ∧ cs.clock = (st 2 5).m.clock.toNat ∧
    (exec L1 (.assign 0 (.const 7)) true (st 2 5)).m.ok = true ∧
    (exec L1 (.assign 0 (.const 7)) true (st 2 5)).result = none ∧
    Crep.evaluate (Stmt.assign 0 (.const 7)).toCrep cs = .ok (some .Error, cs) := by
  refine ⟨by simp [Stmt.WF, expWF, L1], ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
  simp [Stmt.toCrep, FExp.toCrep, evaluate_assign, Crep.eval, cst, Pancake.lookup]

/-- Tooth 2c: without `NoShadow`, the `RelRet` clause of `exec_sound` fails. A `Dec` of a slot
in scope around a `Return` leaves the outer binding in the crepLang locals. -/
theorem exec_sound_needs_noShadow :
    let p : Stmt := .dec 0 (.const 5) (.ret (.const 7))
    p.WF L1 [0] ∧ (exec L1 p true (st 2 5)).m.ok = true ∧ (exec L1 p true (st 2 5)).ret = true ∧
    ∃ cs', Crep.evaluate p.toCrep (cst [(0, .Word 2)] 5 []) =
        .ok ((exec L1 p true (st 2 5)).result, cs') ∧ cs'.locals = [(0, .Word 2)] := by
  refine ⟨by simp [Stmt.WF, expWF, L1], by decide, by decide, ?_⟩
  have hres : (exec L1 (.dec 0 (.const 5) (.ret (.const 7))) true (st 2 5)).result =
      some (.Return (.Word 7)) := rfl
  rw [hres]
  simp [Stmt.toCrep, FExp.toCrep, evaluate_dec, evaluate_return, Crep.eval, Crep.restoreLocal,
    Crep.emptyLocals, cst, Pancake.lookup, Pancake.insert]

/-- Tooth 3: `execEntry` without the requirement that the body returned accepts a body that
falls off its end, which crepLang reports as `Error`. -/
theorem entry_needs_ret :
    let cs := cst [] 5 [("f", ⟨[], Stmt.skip.toCrep⟩)]
    (exec L1 .skip true (entryIn (st 2 5))).m.ok = true ∧
    (execEntry L1 .skip (st 2 5)).m.ok = false ∧
    ∃ cs', Crep.evaluate (.Call none "f" []) cs = .ok (some .Error, cs') := by
  refine ⟨by decide, by decide, ?_⟩
  simp [evaluate_call_tail, Crep.evalList, Crep.lookupCode, cst, Pancake.lookup, allDistinct,
    Stmt.toCrep, evaluate_skip]

end Tooth

end PanZk.Compile.Proc
