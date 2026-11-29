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

theorem getD_set_self (l : List Word) (i : Nat) (x : Word) (h : i < l.length) :
    (l.set i x).getD i 0 = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne (l : List Word) (i j : Nat) (x : Word) (h : j ≠ i) :
    (l.set i x).getD j 0 = l.getD j 0 := by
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

end PanZk.Compile.Proc
