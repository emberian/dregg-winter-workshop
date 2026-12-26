import PanZk.Compile.Proc
import PanZk.Compile.ProcRecognize
import PanZk.Compile.Correct

/-! # Procedure bodies as dsig regions

`bodyRegion` translates a procedure body to dsig's `PureStmt` and lowers it with
`lowerPanToRegion`, as `fragRegion` does for the fragment, and `entryRegion` does the same for
the function a program enters. The ports are the fragment's (the variable slots, the cells, the
clock and `ok`) followed by `ret`, `rv`, `brk` and `cnt`.

* `bodyRegion_eval`, `entryRegion_eval`: on the encoding of a shaped state the regions compute
  the encodings of `exec` and `execEntry`;
* `bodyRegion_isWord`, `entryRegion_isWord`: the regions are word regions;
* `encodeP_lt`, `encodeP_inj`: the encoding is made of words and determines a shaped state;
* `bodyStmt_wordOps`, `entryStmt_wordOps`, `fragStmt_wordOps`: a source without
  multiplication, shifts, bitwise operators or bit tests translates to `add`, `sub`, `ltu`,
  `eq` and `ne` only;
* `tooth_break_keeps_looping`: a loop whose copies ignore `Break` differs from `exec`.

`exec` masks every statement by "enabled and no completion pending". The translation branches
instead. A statement is translated for a state in which nothing is pending, and a scratch flag
`halt` records whether its result has something pending. The statement after one that can
complete abruptly sits under an `ite` on `halt`, and a statement that cannot is followed
directly. A loop copy runs under the loop's flag as in the fragment, and after a body that can
complete abruptly the copy clears the flag on `Return` or `Break` and clears `brk` and `cnt`.
`dec` saves the slot in a scratch variable and restores it after the body. A body region runs
the translation under one `ite` on "nothing pending", so it is defined on every state.

Expressions, loads, stores and the loop test are the ones of `ToRegion.lean`: the four new
ports and the scratch flags lie where that file keeps its `live` flags. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## Statements over the slots of a layout -/

/-- `Stmt.WF` without the scope: every slot is a variable of the layout and every shift amount
is below `64`. The translation does not depend on which slots are declared. -/
def Stmt.InLayout (L : Layout) : Stmt → Prop
  | .skip | .brk | .cont | .tick => True
  | .assign i e => i < L.nvars ∧ e.WF L
  | .store a v => a.WF L ∧ v.WF L
  | .seq a b => a.InLayout L ∧ b.InLayout L
  | .ite c t e => c.WF L ∧ t.InLayout L ∧ e.InLayout L
  | .while _ c b => c.WF L ∧ b.InLayout L
  | .dec v e b => v < L.nvars ∧ e.WF L ∧ b.InLayout L
  | .ret e => e.WF L

theorem expWF_wf (L : Layout) (sc : List Nat) : ∀ e : FExp, expWF L sc e → e.WF L
  | .const _, _ => trivial
  | .var _, h => h.1
  | .load a, h => expWF_wf L sc a h
  | .op _ a b, h => ⟨expWF_wf L sc a h.1, expWF_wf L sc b h.2⟩
  | .mul a b, h => ⟨expWF_wf L sc a h.1, expWF_wf L sc b h.2⟩
  | .cmp _ a b, h => ⟨expWF_wf L sc a h.1, expWF_wf L sc b h.2⟩
  | .shift _ a _, h => ⟨h.1, expWF_wf L sc a h.2⟩

theorem Stmt.WF.inLayout (L : Layout) : ∀ (p : Stmt) (sc : List Nat), p.WF L sc → p.InLayout L
  | .skip, _, _ | .brk, _, _ | .cont, _, _ | .tick, _, _ => trivial
  | .assign _ e, sc, h => ⟨h.1, expWF_wf L sc e h.2.2⟩
  | .store a v, sc, h => ⟨expWF_wf L sc a h.1, expWF_wf L sc v h.2⟩
  | .seq a b, sc, h => ⟨Stmt.WF.inLayout L a sc h.1, Stmt.WF.inLayout L b sc h.2⟩
  | .ite c t e, sc, h =>
    ⟨expWF_wf L sc c h.1, Stmt.WF.inLayout L t sc h.2.1, Stmt.WF.inLayout L e sc h.2.2⟩
  | .while _ c b, sc, h => ⟨expWF_wf L sc c h.1, Stmt.WF.inLayout L b sc h.2⟩
  | .dec _ e b, sc, h => ⟨h.1, expWF_wf L sc e h.2.1, Stmt.WF.inLayout L b _ h.2.2⟩
  | .ret e, sc, h => expWF_wf L sc e h

/-- The statement contains a `Return`. -/
def Stmt.rets : Stmt → Bool
  | .skip | .assign _ _ | .store _ _ | .brk | .cont | .tick => false
  | .ret _ => true
  | .seq a b => a.rets || b.rets
  | .ite _ t e => t.rets || e.rets
  | .while _ _ b => b.rets
  | .dec _ _ b => b.rets

/-- The statement contains a `Break` or a `Continue` outside its loops. -/
def Stmt.brks : Stmt → Bool
  | .skip | .assign _ _ | .store _ _ | .ret _ | .tick | .while _ _ _ => false
  | .brk | .cont => true
  | .seq a b => a.brks || b.brks
  | .ite _ t e => t.brks || e.brks
  | .dec _ _ b => b.brks

/-! ## The unrolled semantics of a running statement -/

section Sem

variable (L : Layout)

private theorem set_getD_self (l : List Word) (i : Nat) : l.set i (l.getD i 0) = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < l.length
    · simp [hi, List.getD_eq_getElem?_getD]
    · simp [hi]
  · simp [hij]

private theorem flags_of_run {s : St} (h : s.run = true) :
    s.ret = false ∧ s.brk = false ∧ s.cnt = false := by
  simpa [St.run, and_assoc] using h

private theorem and3 {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem loop_inert (c : FExp) (body : Bool → St → St) (hb : ∀ s, body false s = s) :
    ∀ (n : Nat) (en : Bool) (s : St), (en && s.run) = false → loop L c body n en s = s
  | 0, en, s, h => by
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [loop, h]
  | n + 1, en, s, h => by
    have ih := loop_inert c body hb n false
    obtain ⟨m, ret, rv, brk, cnt⟩ := s
    cases m
    simp [loop, h, hb, ih]

/-- A statement that is disabled, or reached with a completion pending, does nothing. -/
private theorem exec_inert (p : Stmt) (en : Bool) (s : St) (h : (en && s.run) = false) :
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

private theorem exec_disabled (p : Stmt) (s : St) : exec L p false s = s :=
  exec_inert L p false s (Bool.false_and _)

private theorem loop_shaped (c : FExp) (body : Bool → St → St)
    (hb : ∀ en s, s.m.Shaped L → (body en s).m.Shaped L) :
    ∀ (n : Nat) (en : Bool) (s : St), s.m.Shaped L → (loop L c body n en s).m.Shaped L
  | 0, _, _, hs => hs
  | n + 1, _, _, hs => loop_shaped c body hb n _ _ (hb _ _ hs)

private theorem exec_shaped (p : Stmt) (en : Bool) (s : St) (hs : s.m.Shaped L) :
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

private theorem loop_ret (c : FExp) (body : Bool → St → St)
    (hb : ∀ en s, (body en s).ret = s.ret) :
    ∀ (n : Nat) (en : Bool) (s : St), (loop L c body n en s).ret = s.ret
  | 0, _, _ => rfl
  | n + 1, _, _ => (loop_ret c body hb n _ _).trans (hb _ _)

/-- A statement without `Return` leaves `ret` alone. -/
private theorem exec_ret (p : Stmt) (h : p.rets = false) (en : Bool) (s : St) :
    (exec L p en s).ret = s.ret := by
  induction p generalizing s en with
  | skip => rfl
  | assign i e => rfl
  | store a v => rfl
  | seq a b iha ihb =>
    simp only [Stmt.rets, Bool.or_eq_false_iff] at h
    exact (ihb h.2 _ _).trans (iha h.1 _ _)
  | ite c t e iht ihe =>
    simp only [Stmt.rets, Bool.or_eq_false_iff] at h
    exact (ihe h.2 _ _).trans (iht h.1 _ _)
  | «while» n c b ihb => exact loop_ret L c (exec L b) (fun en s => ihb h en s) n en s
  | dec v e b ihb => exact ihb h _ _
  | ret e => simp [Stmt.rets] at h
  | brk => rfl
  | cont => rfl
  | tick => rfl

private theorem loop_noBrk (c : FExp) (body : Bool → St → St) (hb : ∀ s, body false s = s) :
    ∀ (n : Nat) (en : Bool) (s : St), s.brk = false → s.cnt = false →
      (loop L c body n en s).brk = false ∧ (loop L c body n en s).cnt = false
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, en, s, h1, h2 => by
    have key : ∀ (live : Bool) (s1 : St), s1.brk = false → s1.cnt = false →
        ((body live s1).brk && !live) = false ∧ ((body live s1).cnt && !live) = false := by
      intro live s1 k1 k2
      cases live
      · rw [hb]; simp [k1, k2]
      · simp
    refine loop_noBrk c body hb n _ _ ?_ ?_
    · show ((body _ _).brk && !_) = false
      exact (key _ _ (by exact h1) (by exact h2)).1
    · show ((body _ _).cnt && !_) = false
      exact (key _ _ (by exact h1) (by exact h2)).2

/-- A statement without `Break` or `Continue` outside its loops leaves neither pending. -/
private theorem exec_noBrk (p : Stmt) (h : p.brks = false) (en : Bool) (s : St)
    (h1 : s.brk = false) (h2 : s.cnt = false) :
    (exec L p en s).brk = false ∧ (exec L p en s).cnt = false := by
  induction p generalizing s en with
  | skip => exact ⟨h1, h2⟩
  | assign i e => exact ⟨h1, h2⟩
  | store a v => exact ⟨h1, h2⟩
  | seq a b iha ihb =>
    simp only [Stmt.brks, Bool.or_eq_false_iff] at h
    obtain ⟨k1, k2⟩ := iha h.1 en s h1 h2
    exact ihb h.2 _ _ k1 k2
  | ite c t e iht ihe =>
    simp only [Stmt.brks, Bool.or_eq_false_iff] at h
    obtain ⟨k1, k2⟩ := iht h.1 (en && s.run && (c.eval L s.m).1 != 0)
      { s with m := { s.m with ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) } } h1 h2
    exact ihe h.2 _ _ k1 k2
  | «while» n c b _ => exact loop_noBrk L c (exec L b) (exec_disabled L b) n en s h1 h2
  | dec v e b ihb => exact ihb h _ _ h1 h2
  | ret e => exact ⟨h1, h2⟩
  | brk => simp [Stmt.brks] at h
  | cont => simp [Stmt.brks] at h
  | tick => exact ⟨h1, h2⟩

/-- A statement that cannot complete abruptly leaves nothing pending. -/
private theorem run_of_noStop (p : Stmt) (h : (p.rets || p.brks) = false) (s : St)
    (hr : s.run = true) : (exec L p true s).run = true := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨f1, f2, f3⟩ := flags_of_run hr
  obtain ⟨k2, k3⟩ := exec_noBrk L p h.2 true s f2 f3
  have k1 := (exec_ret L p h.1 true s).trans f1
  simp [St.run, k1, k2, k3]

private theorem exec_assign_run (i : Nat) (e : FExp) (s : St) (hrun : s.run = true) :
    exec L (.assign i e) true s =
      { s with m := { s.m with
          vars := s.m.vars.set i (e.eval L s.m).1
          ok := s.m.ok && (e.eval L s.m).2 } } := by
  simp [exec, hrun]

private theorem exec_store_run (a v : FExp) (s : St) (hrun : s.run = true) :
    exec L (.store a v) true s =
      { s with m := { s.m with
          mem := selStore true s.m.mem L.base (a.eval L s.m).1 (v.eval L s.m).1
          ok := s.m.ok && ((a.eval L s.m).2 && (v.eval L s.m).2 &&
            (selLoad s.m.mem L.base (a.eval L s.m).1).2) } } := by
  simp [exec, hrun]

private theorem exec_ite_zero (c : FExp) (t e : Stmt) (s : St) (hrun : s.run = true)
    (h : (c.eval L s.m).1 = 0) :
    exec L (.ite c t e) true s =
      exec L e true { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } } := by
  have hb : ((c.eval L s.m).1 != 0#64) = false := by simpa using h
  simp [exec, hrun, hb, exec_disabled]

private theorem exec_ite_nonzero (c : FExp) (t e : Stmt) (s : St) (hrun : s.run = true)
    (h : (c.eval L s.m).1 ≠ 0) :
    exec L (.ite c t e) true s =
      exec L t true { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } } := by
  have hb : ((c.eval L s.m).1 != 0#64) = true := by simpa using h
  simp [exec, hrun, hb, exec_disabled]

private theorem exec_dec_run (v : Nat) (e : FExp) (b : Stmt) (s : St) (hrun : s.run = true) :
    exec L (.dec v e b) true s =
      { exec L b true { s with m := { s.m with
            vars := s.m.vars.set v (e.eval L s.m).1
            ok := s.m.ok && (e.eval L s.m).2 } } with
        m := { (exec L b true { s with m := { s.m with
            vars := s.m.vars.set v (e.eval L s.m).1
            ok := s.m.ok && (e.eval L s.m).2 } }).m with
          vars := (exec L b true { s with m := { s.m with
            vars := s.m.vars.set v (e.eval L s.m).1
            ok := s.m.ok && (e.eval L s.m).2 } }).m.vars.set v (s.m.vars.getD v 0) } } := by
  simp [exec, hrun]

private theorem exec_ret_run (e : FExp) (s : St) (hrun : s.run = true) :
    exec L (.ret e) true s =
      { s with
        m := { s.m with ok := s.m.ok && (e.eval L s.m).2 }
        ret := true
        rv := (e.eval L s.m).1 } := by
  simp [exec, hrun]

private theorem exec_brk_run (s : St) (hrun : s.run = true) :
    exec L .brk true s = { s with brk := true } := by
  simp [exec, hrun]

private theorem exec_cont_run (s : St) (hrun : s.run = true) :
    exec L .cont true s = { s with cnt := true } := by
  simp [exec, hrun]

private theorem exec_tick_run (s : St) (hrun : s.run = true) :
    exec L .tick true s =
      { s with m := { s.m with ok := s.m.ok && (s.m.clock != 0), clock := s.m.clock - 1 } } := by
  simp [exec, hrun]

private theorem loop_zero_run (c : FExp) (body : Bool → St → St) (s : St)
    (hrun : s.run = true) :
    loop L c body 0 true s =
      { s with m := { s.m with
          ok := s.m.ok && ((c.eval L s.m).2 && (c.eval L s.m).1 == 0) } } := by
  simp [loop, hrun]

/-- A copy whose test fails, or that is not reached running, ends the loop: only the test's
definedness is recorded. -/
private theorem loop_dead (c : FExp) (body : Bool → St → St) (hb : ∀ s, body false s = s)
    (n : Nat) (e : Bool) (s : St) (h : (e && s.run && (c.eval L s.m).1 != 0) = false) :
    loop L c body (n + 1) e s =
      { s with m := { s.m with ok := s.m.ok && (!(e && s.run) || (c.eval L s.m).2) } } := by
  have hl : ∀ s, loop L c body n false s = s :=
    fun s => loop_inert L c body hb n false s (Bool.false_and _)
  obtain ⟨m, ret, rv, brk, cnt⟩ := s
  cases m
  simp only [loop, h]
  simp [hb, hl]

/-- A live copy: the clock is checked and decremented, the body runs, `brk` and `cnt` are
cleared, and the loop goes on unless the body broke. -/
private theorem loop_live (c : FExp) (body : Bool → St → St) (n : Nat) (s : St)
    (hrun : s.run = true) (h : ((c.eval L s.m).1 != 0) = true) :
    loop L c body (n + 1) true s =
      loop L c body n
        (!(body true { s with m := { s.m with
            ok := s.m.ok && (c.eval L s.m).2 && (s.m.clock != 0)
            clock := s.m.clock - 1 } }).brk)
        { body true { s with m := { s.m with
            ok := s.m.ok && (c.eval L s.m).2 && (s.m.clock != 0)
            clock := s.m.clock - 1 } } with cnt := false, brk := false } := by
  have h2 : ((c.eval L s.m).1 != 0#64) = true := h
  simp [loop, hrun, h2]

end Sem

/-! ## The translation

The environment is the one of `ToRegion.lean` with `m` scratch variables after the fragment's
`nPorts L` ports. From `nPorts L` they are `ret`, `rv`, `brk`, `cnt`, the flag `halt` at `+4`,
one variable for each enclosing loop or `dec` from `+5`, and from `nPorts L + nl` the
temporaries of the statement being run. -/

/-- Nesting depth of loops and `dec`s: a loop has its flag and a `dec` its saved slot. -/
def Stmt.depth : Stmt → Nat
  | .skip | .assign _ _ | .store _ _ | .ret _ | .brk | .cont | .tick => 0
  | .seq a b => max a.depth b.depth
  | .ite _ t e => max t.depth e.depth
  | .while _ _ b => b.depth + 1
  | .dec _ _ b => b.depth + 1

/-- The most temporaries a statement needs (see `FStmt.temps`). -/
def Stmt.temps : Stmt → Nat
  | .skip | .brk | .cont | .tick => 0
  | .assign _ e => e.loads
  | .store a v => a.loads + v.loads + 2
  | .seq a b => max a.temps b.temps
  | .ite c t e => max c.loads (max t.temps e.temps)
  | .while _ c b => max c.loads b.temps
  | .dec _ e b => max e.loads b.temps
  | .ret e => e.loads

section Tr

variable (L : Layout) (m nl : Nat)

/-- `st`, skipped when `b` says that the statement before it can leave a completion pending and
`halt` says that it did. -/
def guard (b : Bool) (st : PureStmt (nPorts L + m)) : PureStmt (nPorts L + m) :=
  if b then .ite (pv L m (nPorts L + 4)) (nop L m) st else st

private def copyEndFlags (rets brks : Bool) (lv : Nat) : PureStmt (nPorts L + m) :=
  if brks then
    .seq
      (sset L m (nPorts L + (5 + lv))
        (flagZ (pv L m (nPorts L + (5 + lv)))
          (.bin .add (pv L m (nPorts L)) (pv L m (nPorts L + 2)))))
      (.seq (sset L m (nPorts L + 3) (cb false))
        (.seq (sset L m (nPorts L + 2) (pv L m (nPorts L + 3)))
          (sset L m (nPorts L + 4) (pv L m (nPorts L)))))
  else if rets then
    sset L m (nPorts L + (5 + lv))
      (flagZ (pv L m (nPorts L + (5 + lv))) (pv L m (nPorts L + 4)))
  else nop L m

/-- The end of a live loop copy whose flag is `nPorts L + (5 + lv)`. After a body that can
break or continue, the flag stays set when neither `ret` nor `brk` is, `brk` and `cnt` are
cleared, and `halt` is `ret`. After a body that can only return, `halt` is `ret` already and the
flag stays set when it is clear. -/
def copyEnd (b : Stmt) (lv : Nat) : PureStmt (nPorts L + m) :=
  copyEndFlags L m b.rets b.brks lv

/-- The translation of a statement inside `lv` loops and `dec`s, for a state in which nothing
is pending. -/
def trP : Stmt → Nat → PureStmt (nPorts L + m)
  | .skip, _ => nop L m
  | .assign i e, _ => pre (prep L m nl e 0) (sset L m i (trV L m nl e 0))
  | .store a v, _ =>
    pre
      (prep L m nl a 0 ++
        (sset L m (nPorts L + nl + a.loads) (trV L m nl a 0) ::
          (prep L m nl v (a.loads + 1) ++
            [sset L m (nPorts L + nl + (a.loads + 1) + v.loads) (trV L m nl v (a.loads + 1))])))
      (storeCells L m (nPorts L + nl + a.loads) (nPorts L + nl + (a.loads + 1) + v.loads)
        L.ncells 0 L.base)
  | .seq a b, lv => .seq (trP a lv) (guard L m (a.rets || a.brks) (trP b lv))
  | .ite c t e, lv => pre (prep L m nl c 0) (.ite (trV L m nl c 0) (trP t lv) (trP e lv))
  | .while n c b, lv =>
    .seq (sset L m (nPorts L + (5 + lv)) (cb true))
      (.seq
        (.rep n (loopBody L m nl c (.seq (trP b (lv + 1)) (copyEnd L m b lv)) (5 + lv)))
        (loopExit L m nl c (5 + lv)))
  | .dec v e b, lv =>
    .seq (sset L m (nPorts L + (5 + lv)) (pv L m v))
      (pre (prep L m nl e 0)
        (.seq (sset L m v (trV L m nl e 0))
          (.seq (trP b (lv + 1)) (sset L m v (pv L m (nPorts L + (5 + lv)))))))
  | .ret e, _ =>
    pre (prep L m nl e 0)
      (.seq (sset L m (nPorts L + 1) (trV L m nl e 0))
        (.seq (sset L m (nPorts L) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L)))))
  | .brk, _ =>
    .seq (sset L m (nPorts L + 2) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L + 2)))
  | .cont, _ =>
    .seq (sset L m (nPorts L + 3) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L + 3)))
  | .tick, _ =>
    .seq
      (sset L m (L.nvars + L.ncells + 1)
        (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))))
      (sset L m (L.nvars + L.ncells) (.bin .sub (pv L m (L.nvars + L.ncells)) (cb true)))

/-- Compute both abrupt-completion flags with the translation. A loop
consumes the body's break flag but propagates its return flag. -/
private def trPSummary : Stmt → Nat → Bool × Bool × PureStmt (nPorts L + m)
  | .assign i e, _ =>
    let (_, x, out) := prepAcc L m nl true e 0 #[]
    (false, false, pre out.toList (sset L m i x))
  | .store a v, _ =>
    let (i, x, out) := prepAcc L m nl true a 0 #[]
    let ta := nPorts L + nl + i
    let (j, y, out) := prepAcc L m nl true v (i + 1) (out.push (sset L m ta x))
    let tv := nPorts L + nl + j
    (false, false, pre (out.push (sset L m tv y)).toList (storeCells L m ta tv L.ncells 0 L.base))
  | .seq a b, lv =>
    let (r, k, x) := trPSummary a lv
    let (s, l, y) := trPSummary b lv
    (r || s, k || l, .seq x (guard L m (r || k) y))
  | .ite c t e, lv =>
    let (_, v, out) := prepAcc L m nl true c 0 #[]
    let (r, k, x) := trPSummary t lv
    let (s, l, y) := trPSummary e lv
    (r || s, k || l, pre out.toList (.ite v x y))
  | .while n c b, lv =>
    let (r, k, body) := trPSummary b (lv + 1)
    (r, false, .seq (sset L m (nPorts L + (5 + lv)) (cb true))
      (.seq (.rep n (loopBody L m nl c (.seq body (copyEndFlags L m r k lv)) (5 + lv)))
        (loopExit L m nl c (5 + lv))))
  | .dec v e b, lv =>
    let (_, x, out) := prepAcc L m nl true e 0 #[]
    let (r, k, body) := trPSummary b (lv + 1)
    (r, k, .seq (sset L m (nPorts L + (5 + lv)) (pv L m v))
      (pre out.toList (.seq (sset L m v x)
        (.seq body (sset L m v (pv L m (nPorts L + (5 + lv))))))))
  | .ret e, _ =>
    let (_, x, out) := prepAcc L m nl true e 0 #[]
    (true, false, pre out.toList
      (.seq (sset L m (nPorts L + 1) x)
        (.seq (sset L m (nPorts L) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L))))))
  | .skip, _ => (false, false, nop L m)
  | .brk, _ => (false, true,
    .seq (sset L m (nPorts L + 2) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L + 2))))
  | .cont, _ => (false, true,
    .seq (sset L m (nPorts L + 3) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L + 3))))
  | .tick, _ => (false, false,
    .seq
      (sset L m (L.nvars + L.ncells + 1)
        (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))))
      (sset L m (L.nvars + L.ncells) (.bin .sub (pv L m (L.nvars + L.ncells)) (cb true))))

private theorem trPSummary_eq (p : Stmt) (lv : Nat) :
    trPSummary L m nl p lv = (p.rets, p.brks, trP L m nl p lv) := by
  induction p generalizing lv <;>
    simp_all [trPSummary, trP, Stmt.rets, Stmt.brks, copyEnd, prepAcc_eq, Nat.add_assoc]

def trPFast (p : Stmt) (lv : Nat) := (trPSummary L m nl p lv).2.2

@[csimp] theorem trP_eq_fast : trP = trPFast := by
  funext L m nl p lv
  simp only [trPFast, trPSummary_eq]

#assert_std_axioms trP_eq_fast

/-- `σ` holds the state `s`. -/
structure EncP (σ : State) (s : St) : Prop where
  m : Enc L σ s.m
  ret : σ.vars (nPorts L) = (boolWord s.ret).toNat
  rv : σ.vars (nPorts L + 1) = s.rv.toNat
  brk : σ.vars (nPorts L + 2) = (boolWord s.brk).toNat
  cnt : σ.vars (nPorts L + 3) = (boolWord s.cnt).toNat

/-- What a statement inside `lv` loops and `dec`s, run at counter depth `d`, leaves alone: the
variables of the enclosing loops and `dec`s, and the counters of the enclosing loops. -/
def KeepsP (lv d : Nat) (σ σ' : State) : Prop :=
  ∀ x, (nPorts L + 5 ≤ x ∧ x < nPorts L + 5 + lv) ∨ (nPorts L + m ≤ x ∧ x < nPorts L + m + d) →
    σ'.vars x = σ.vars x

variable {L m nl}

theorem EncP.withM {σ σ' : State} {s : St} (h : EncP L σ s) (m' : MSt) (hm : Enc L σ' m')
    (hf : ∀ x, nPorts L ≤ x → x < nPorts L + 4 → σ'.vars x = σ.vars x) :
    EncP L σ' { s with m := m' } :=
  ⟨hm, by rw [hf _ (by omega) (by omega)]; exact h.ret,
    by rw [hf _ (by omega) (by omega)]; exact h.rv,
    by rw [hf _ (by omega) (by omega)]; exact h.brk,
    by rw [hf _ (by omega) (by omega)]; exact h.cnt⟩

theorem EncP.updScratch {σ σ' : State} {s : St} (h : EncP L σ s)
    (hf : ∀ x, x < nPorts L + 4 → σ'.vars x = σ.vars x) : EncP L σ' s :=
  ⟨h.m.updScratch fun x hx => hf x (by omega), by rw [hf _ (by omega)]; exact h.ret,
    by rw [hf _ (by omega)]; exact h.rv, by rw [hf _ (by omega)]; exact h.brk,
    by rw [hf _ (by omega)]; exact h.cnt⟩

theorem halt_of_run {x : Nat} {s : St} (h0 : x = 0) (hr : s.run = true) :
    x = (boolWord (!s.run)).toNat := by
  rw [hr, h0]; rfl

theorem halt_of_stop {x : Nat} {s : St} (h : x = (boolWord true).toNat) (hr : s.run = false) :
    x = (boolWord (!s.run)).toNat := by
  rw [hr]; exact h

theorem copyEnd_runs (d lv : Nat) (b : Stmt) (hlf : nPorts L + (5 + lv) < nPorts L + m)
    {σ : State} {s2 : St} (henc : EncP L σ s2)
    (hG : σ.vars (nPorts L + (5 + lv)) = (boolWord true).toNat)
    (hH : σ.vars (nPorts L + 4) = (boolWord (!s2.run)).toNat)
    (hbr : b.brks = false → s2.brk = false ∧ s2.cnt = false)
    (hre : b.rets = false → s2.ret = false) :
    ∃ σ', Runs ((copyEnd L m b lv).toP d) σ σ' ∧
      EncP L σ' { s2 with cnt := false, brk := false } ∧
      σ'.vars (nPorts L + (5 + lv)) =
        (boolWord (!s2.brk && ({ s2 with cnt := false, brk := false } : St).run)).toNat ∧
      σ'.vars (nPorts L + 4) =
        (boolWord (!({ s2 with cnt := false, brk := false } : St).run)).toNat ∧
      ∀ x, x ≠ nPorts L + (5 + lv) → x ≠ nPorts L + 2 → x ≠ nPorts L + 3 → x ≠ nPorts L + 4 →
        σ'.vars x = σ.vars x := by
  obtain ⟨m0, ret, rv, brk, cnt⟩ := s2
  cases hb : b.brks with
  | true =>
    simp only [copyEnd, copyEndFlags, hb, ↓reduceIte]
    have hadd : (PureExp.bin .add (pv L m (nPorts L)) (pv L m (nPorts L + 2))).toP.eval σ =
        (boolWord ret + boolWord brk).toNat :=
      bin_eval σ ((pv_eval σ (by omega)).trans henc.ret) ((pv_eval σ (by omega)).trans henc.brk)
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (nPorts L + (5 + lv))
      (flagZ (pv L m (nPorts L + (5 + lv)))
        (.bin .add (pv L m (nPorts L)) (pv L m (nPorts L + 2)))) σ d hlf
      (flagZ_eval σ ((pv_eval σ hlf).trans hG) hadd)
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (L := L) (m := m) (nPorts L + 3) (cb false) σ1 d
      (by omega) (cb_eval σ1 false)
    obtain ⟨σ3, r3, v3, f3⟩ := step_sset (nPorts L + 2) (pv L m (nPorts L + 3)) σ2 d (by omega)
      ((pv_eval σ2 (by omega)).trans v2)
    have hret3 : σ3.vars (nPorts L) = (boolWord ret).toNat := by
      rw [f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact henc.ret
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset (nPorts L + 4) (pv L m (nPorts L)) σ3 d (by omega)
      ((pv_eval σ3 (by omega)).trans hret3)
    refine ⟨σ4, runs_seq r1 (runs_seq r2 (runs_seq r3 r4)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
      fun x h1 h2 h3 h4 => by rw [f4 x h4, f3 x h2, f2 x h3, f1 x h1]⟩
    · exact henc.m.updScratch fun x hx => by
        rw [f4 x (by omega), f3 x (by omega), f2 x (by omega), f1 x (by omega)]
    · rw [f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact henc.ret
    · rw [f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact henc.rv
    · rw [f4 _ (by omega)]; exact v3
    · rw [f4 _ (by omega), f3 _ (by omega)]; exact v2
    · rw [f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), v1]
      cases ret <;> cases brk <;> rfl
    · rw [v4]
      cases ret <;> rfl
  | false =>
    simp only [copyEnd, copyEndFlags, hb, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hbk, hcn⟩ := hbr hb
    have hbk : brk = false := hbk
    have hcn : cnt = false := hcn
    subst hbk hcn
    cases hr : b.rets with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨σ1, r1, v1, f1⟩ := step_sset (nPorts L + (5 + lv))
        (flagZ (pv L m (nPorts L + (5 + lv))) (pv L m (nPorts L + 4))) σ d hlf
        (flagZ_eval σ ((pv_eval σ hlf).trans hG) ((pv_eval σ (by omega)).trans hH))
      refine ⟨σ1, r1, henc.updScratch fun x hx => f1 x (by omega), ?_, ?_,
        fun x h1 _ _ _ => f1 x h1⟩
      · rw [v1]
        cases ret <;> rfl
      · rw [f1 _ (by omega)]; exact hH
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrt : ret = false := hre hr
      subst hrt
      exact ⟨σ, runs_nop L m σ d, henc, hG, hH, fun _ _ _ _ _ => rfl⟩

end Tr

/-! ## The run of a translated statement -/

/-- From a state holding `s` with nothing pending and `halt` clear, the translation of `p` runs
to a state holding `exec L p true s` in which `halt` says whether something is pending, and
leaves the variables and counters of the enclosing loops and `dec`s alone. -/
theorem trP_runs (L : Layout) (m nl : Nat) :
    ∀ (p : Stmt) (lv d : Nat) (σ : State) (s : St),
    p.InLayout L → p.BoundsWord → 5 + lv + p.depth ≤ nl → nl + p.temps ≤ m → s.m.Shaped L →
    s.run = true → EncP L σ s → σ.vars (nPorts L + 4) = 0 →
    ∃ σ', Runs ((trP L m nl p lv).toP d) σ σ' ∧ EncP L σ' (exec L p true s) ∧
      σ'.vars (nPorts L + 4) = (boolWord (!(exec L p true s).run)).toNat ∧ KeepsP L m lv d σ σ'
  | .skip, _, d, σ, _, _, _, _, _, _, hrun, henc, hH =>
    ⟨σ, runs_nop L m σ d, henc, halt_of_run hH hrun, fun _ _ => rfl⟩
  | .assign i e, lv, d, σ, s, hwf, _, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    have hi : i < L.nvars := hwf.1
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d e 0 hwf.2 (by omega) hs
      henc.m
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset i (trV L m nl e 0) σ1 d (by lomega)
      (hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have fr : ∀ x, nPorts L ≤ x → x < nPorts L + nl → σ2.vars x = σ.vars x := fun x h1 h2 => by
      rw [f2 x (by lomega), f1 x (by lomega) (Or.inl (by omega))]
    rw [exec_assign_run L i e s hrun]
    refine ⟨σ2, p1 _ _ r2,
      henc.withM _ (e1.updVar hs hi _ v2 fun x _ hx => f2 x hx) (fun x h1 h2 => fr x h1 (by omega)),
      halt_of_run ((fr _ (by omega) (by omega)).trans hH) hrun, fun x hx => ?_⟩
    rw [f2 x (by lomega), f1 x (by lomega) (by omega)]
  | .store a v, lv, d, σ, s, hwf, _, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, p1, e1, f1, hVa⟩ := prepE_runs (m := m) (nl := nl) d a 0 hwf.1 (by omega) hs
      henc.m
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (nPorts L + nl + a.loads) (trV L m nl a 0) σ1 d
      (by omega) (hVa σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have e2 := e1.updScratch fun x hx => f2 x (by omega)
    obtain ⟨σ3, p3, d3, f3, hVv⟩ := prep_runs (m := m) (nl := nl) s.m hs d v (a.loads + 1) σ2
      (s.m.ok && (a.eval L s.m).2) hwf.2 (by omega) ⟨e2.vars, e2.mem⟩ e2.ok
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset (nPorts L + nl + (a.loads + 1) + v.loads)
      (trV L m nl v (a.loads + 1)) σ3 d (by omega) (hVv σ3 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have port4 : ∀ x, x < nPorts L + nl → x ≠ L.nvars + L.ncells + 1 → σ4.vars x = σ2.vars x :=
      fun x hx h1 => by rw [f4 x (by omega), f3 x h1 (Or.inl (by omega))]
    obtain ⟨σ5, r5, hcells, hok5, f5⟩ := storeCells_runs (L := L) (m := m) d
      (nPorts L + nl + a.loads) (nPorts L + nl + (a.loads + 1) + v.loads) (by omega) (by omega)
      (by omega) (by omega) (a.eval L s.m).1 (v.eval L s.m).1 s.m.mem 0 L.base
      (s.m.ok && (a.eval L s.m).2 && (v.eval L s.m).2) σ4 (by rw [hs.2]; omega)
      (by rw [f4 _ (by omega), f3 _ (by lomega) (Or.inl (by omega))]; exact v2) v4
      (by rw [f4 _ (by lomega)]; exact d3)
      (fun i hi => by
        rw [Nat.zero_add, port4 _ (by have := hs.2; lomega) (by have := hs.2; omega)]
        exact e2.mem i (hs.2 ▸ hi))
    rw [hs.2] at r5 f5
    have fr : ∀ x, nPorts L ≤ x → x < nPorts L + nl → σ5.vars x = σ.vars x := fun x h1 h2 => by
      rw [f5 x (by lomega) (Or.inr (by lomega)), port4 x h2 (by lomega), f2 x (by omega),
        f1 x (by lomega) (Or.inl (by omega))]
    rw [exec_store_run L a v s hrun]
    refine ⟨σ5, (p1.append (Pre.cons r2 (p3.append (Pre.one r4)))) _ _ r5,
      henc.withM _ ?_ (fun x h1 h2 => fr x h1 (by omega)),
      halt_of_run ((fr _ (by omega) (by omega)).trans hH) hrun, fun x hx => ?_⟩
    · refine Enc.congr (s := { s.m with
          mem := selStore true s.m.mem L.base (a.eval L s.m).1 (v.eval L s.m).1
          ok := s.m.ok && (a.eval L s.m).2 && (v.eval L s.m).2 &&
            (selLoad s.m.mem L.base (a.eval L s.m).1).2 }) ?_ _ rfl rfl rfl ?_
      · exact
          ⟨fun i hi => by
              rw [f5 i (by omega) (Or.inl (by omega)), port4 i (by lomega) (by omega)]
              exact e2.vars i hi,
            fun j hj => by
              have := hcells j (hs.2 ▸ hj)
              rw [Nat.zero_add] at this
              exact this,
            by
              rw [f5 _ (by omega) (Or.inr (by omega)), port4 _ (by lomega) (by omega)]
              exact e2.clock,
            hok5⟩
      · simp only [Bool.and_assoc]
    · rw [f5 x (by lomega) (Or.inr (by lomega)), f4 x (by omega),
        f3 x (by lomega) (by omega), f2 x (by omega), f1 x (by lomega) (by omega)]
  | .seq a b, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, r1, e1, h1, k1⟩ := trP_runs L m nl a lv d σ s hwf.1 hbw.1 (by omega) (by omega)
      hs hrun henc hH
    show ∃ σ', Runs ((PureStmt.seq (trP L m nl a lv)
          (guard L m (a.rets || a.brks) (trP L m nl b lv))).toP d) σ σ' ∧
        EncP L σ' (exec L b true (exec L a true s)) ∧
        σ'.vars (nPorts L + 4) = (boolWord (!(exec L b true (exec L a true s)).run)).toNat ∧
        KeepsP L m lv d σ σ'
    cases hr : (exec L a true s).run with
    | false =>
      have hst : (a.rets || a.brks) = true := by
        cases hx : (a.rets || a.brks) with
        | true => rfl
        | false =>
          rw [run_of_noStop L a hx s hrun] at hr
          exact absurd hr (by decide)
      rw [exec_inert L b true _ (by rw [hr]; rfl), hst]
      exact ⟨σ1, runs_seq r1 (runs_ite_true (by rw [pv_eval σ1 (by omega), h1, hr]; decide)
        (runs_nop L m σ1 d)), e1, h1, k1⟩
    | true =>
      obtain ⟨σ2, r2, e2, h2, k2⟩ := trP_runs L m nl b lv d σ1 _ hwf.2 hbw.2 (by omega)
        (by omega) (exec_shaped L a true s hs) hr e1 (by rw [h1, hr]; rfl)
      refine ⟨σ2, runs_seq r1 ?_, e2, h2, fun x hx => (k2 x hx).trans (k1 x hx)⟩
      cases (a.rets || a.brks) with
      | true => exact runs_ite_false (by rw [pv_eval σ1 (by omega), h1, hr]; rfl) r2
      | false => exact r2
  | .ite c t e, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf.1 (by omega) hs
      henc.m
    have hV1 := hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl)
    have fr : ∀ x, nPorts L ≤ x → x < nPorts L + nl → σ1.vars x = σ.vars x :=
      fun x h1 h2 => f1 x (by lomega) (Or.inl (by omega))
    have enc1 : EncP L σ1 { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } } :=
      henc.withM _ e1 (fun x h1 h2 => fr x h1 (by omega))
    have hH1 : σ1.vars (nPorts L + 4) = 0 := (fr _ (by omega) (by omega)).trans hH
    have k1 : KeepsP L m lv d σ σ1 := fun x hx => f1 x (by lomega) (by omega)
    by_cases hz : (c.eval L s.m).1 = 0
    · obtain ⟨σ2, r2, e2, h2, k2⟩ := trP_runs L m nl e lv d σ1
        { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } } hwf.2.2 hbw.2 (by omega)
        (by omega) hs hrun enc1 hH1
      rw [exec_ite_zero L c t e s hrun hz]
      exact ⟨σ2, p1 _ _ (runs_ite_false (by rw [hV1, hz]; rfl) r2), e2, h2,
        fun x hx => (k2 x hx).trans (k1 x hx)⟩
    · obtain ⟨σ2, r2, e2, h2, k2⟩ := trP_runs L m nl t lv d σ1
        { s with m := { s.m with ok := s.m.ok && (c.eval L s.m).2 } } hwf.2.1 hbw.1 (by omega)
        (by omega) hs hrun enc1 hH1
      rw [exec_ite_nonzero L c t e s hrun hz]
      exact ⟨σ2, p1 _ _ (runs_ite_true
        (by rw [hV1]; exact fun h => hz ((toNat_eq_zero _).1 h)) r2), e2, h2,
        fun x hx => (k2 x hx).trans (k1 x hx)⟩
  | .while n c b, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    have hlf : nPorts L + (5 + lv) < nPorts L + m := by omega
    obtain ⟨σ0, r0, v0, f0⟩ := step_sset (L := L) (m := m) (nPorts L + (5 + lv)) (cb true) σ d
      hlf (cb_eval σ true)
    have enc0 : EncP L σ0 s := henc.updScratch fun x hx => f0 x (by omega)
    obtain ⟨σ1, rl, ⟨e, s1, hl1, enc1, hH1, hs1, k1, hml⟩, -⟩ :=
      forN_inv (nPorts L + m + d) n
        ((loopBody L m nl c (.seq (trP L m nl b (lv + 1)) (copyEnd L m b lv)) (5 + lv)).toP
          (d + 1))
        hbw.1
        (fun j t => ∃ (e : Bool) (sj : St),
          t.vars (nPorts L + (5 + lv)) = (boolWord (e && sj.run)).toNat ∧ EncP L t sj ∧
            t.vars (nPorts L + 4) = (boolWord (!sj.run)).toNat ∧ sj.m.Shaped L ∧
            KeepsP L m lv d σ t ∧
            loop L c (exec L b) n true s = loop L c (exec L b) (n - j) e sj)
        (by
          rintro j t hj hcnt ⟨e, sj, hl, enc, hHj, hsj, kp, hml⟩
          have hn : n - j = n - (j + 1) + 1 := by omega
          have hset : ∀ (t' : State) (x : Nat), x ≠ nPorts L + m + d →
              (t'.setVar (nPorts L + m + d) (j + 1)).vars x = t'.vars x :=
            fun t' x hx => setVar_ne _ _ _ _ hx
          obtain ⟨t1, r1, e1, v1, f1⟩ := testC_runs (m := m) (nl := nl) (d + 1) (5 + lv) c hwf.1
            (by omega) (by omega) hsj enc.m hl
          have kp1 : KeepsP L m lv d σ t1 :=
            fun x hx => (f1 x (by omega) (by omega)).trans (kp x hx)
          have hc1 : t1.vars (nPorts L + m + d) = j := (f1 _ (by omega) (by omega)).trans hcnt
          have enc1 : EncP L t1 { sj with m := { sj.m with
              ok := sj.m.ok && (!(e && sj.run) || (c.eval L sj.m).2) } } :=
            enc.withM _ e1 (fun x h1 h2 => f1 x (Or.inl ⟨h1, by omega⟩) (by omega))
          have hH1 : t1.vars (nPorts L + 4) = (boolWord (!sj.run)).toNat :=
            (f1 _ (Or.inl ⟨by omega, by omega⟩) (by omega)).trans hHj
          cases hlive : (e && sj.run && (c.eval L sj.m).1 != 0) with
          | false =>
            rw [hlive] at v1
            refine ⟨t1, runs_seq r1 (runs_ite_false ((pv_eval t1 hlf).trans v1)
                (runs_nop L m t1 (d + 1))), hc1, false, _,
              (hset t1 _ (by omega)).trans v1,
              enc1.updScratch fun x hx => hset t1 x (by omega),
              (hset t1 _ (by omega)).trans hH1, hsj,
              fun x hx => (hset t1 x (by omega)).trans (kp1 x hx), ?_⟩
            rw [hml, hn, loop_dead L c _ (exec_disabled L b) _ e sj hlive,
              loop_inert L c _ (exec_disabled L b) _ false _ (Bool.false_and _)]
          | true =>
            obtain ⟨he, hr, hnz⟩ := and3 hlive
            subst he
            rw [hlive] at v1
            have hlv1 := (pv_eval t1 hlf).trans v1
            have e1' : Enc L t1 { sj.m with ok := sj.m.ok && (c.eval L sj.m).2 } :=
              e1.congr _ rfl rfl rfl (by simp [hr])
            obtain ⟨t2, r2, v2, f2⟩ := step_sset (L.nvars + L.ncells + 1)
              (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))) t1 (d + 1)
              (by lomega)
              (flagNZ_eval t1 ((pv_eval t1 (by lomega)).trans e1'.ok)
                ((pv_eval t1 (by lomega)).trans e1'.clock))
            have e2 := e1'.updOk _ v2 fun x _ hx => f2 x hx
            have hsub : (PureExp.bin .sub (pv L m (L.nvars + L.ncells))
                (pv L m (nPorts L + (5 + lv)))).toP.eval t2 = (sj.m.clock - 1).toNat :=
              bin_eval t2 ((pv_eval t2 (by lomega)).trans e2.clock)
                ((pv_eval t2 hlf).trans ((f2 _ (by lomega)).trans v1))
            obtain ⟨t3, r3, v3, f3⟩ := step_sset (L.nvars + L.ncells) _ t2 (d + 1) (by lomega)
              hsub
            have e3 := e2.updClock _ v3 fun x _ hx => f3 x hx
            have fr3 : ∀ x, nPorts L ≤ x → t3.vars x = t1.vars x := fun x hx => by
              rw [f3 x (by lomega), f2 x (by lomega)]
            have enc3 : EncP L t3 { sj with m := { sj.m with
                ok := sj.m.ok && (c.eval L sj.m).2 && (sj.m.clock != 0)
                clock := sj.m.clock - 1 } } :=
              enc1.withM _ e3 (fun x h1 _ => fr3 x h1)
            obtain ⟨t4, r4, e4, h4, k4⟩ := trP_runs L m nl b (lv + 1) (d + 1) t3
              { sj with m := { sj.m with
                ok := sj.m.ok && (c.eval L sj.m).2 && (sj.m.clock != 0)
                clock := sj.m.clock - 1 } } hwf.2 hbw.2
              (by omega) (by omega) hsj hr enc3 (by rw [fr3 _ (by omega), hH1, hr]; rfl)
            obtain ⟨t5, r5, e5, g5, h5, f5⟩ := copyEnd_runs (d + 1) lv b hlf e4
              (by rw [k4 _ (Or.inl (by omega)), fr3 _ (by omega)]; exact v1) h4
              (fun h => exec_noBrk L b h true _ (flags_of_run hr).2.1 (flags_of_run hr).2.2)
              (fun h => (exec_ret L b h true _).trans (flags_of_run hr).1)
            have keep : ∀ x, (nPorts L + 5 ≤ x ∧ x < nPorts L + 5 + lv) ∨
                nPorts L + m ≤ x ∧ x < nPorts L + m + (d + 1) → t5.vars x = t1.vars x :=
              fun x hx => by
                rw [f5 x (by omega) (by omega) (by omega) (by omega), k4 x (by omega),
                  fr3 x (by omega)]
            refine ⟨t5,
              runs_seq r1 (runs_ite_true (ne_zero_of_true hlv1)
                (runs_seq r2 (runs_seq r3 (runs_seq r4 r5)))),
              (keep _ (Or.inr (by omega))).trans hc1, _, _,
              (hset t5 _ (by omega)).trans g5,
              e5.updScratch fun x hx => hset t5 x (by omega),
              (hset t5 _ (by omega)).trans h5,
              exec_shaped L b true _ hsj,
              fun x hx => by
                rw [hset t5 x (by omega), keep x (by omega)]
                exact kp1 x hx,
              ?_⟩
            rw [hml, hn]
            exact loop_live L c _ _ sj hr hnz)
        σ0
        ⟨true, s, by rw [setVar_ne _ _ _ _ (by omega), v0, hrun]; rfl,
          enc0.updScratch fun x hx => setVar_ne _ _ _ _ (by omega),
          by rw [setVar_ne _ _ _ _ (by omega), f0 _ (by omega), hH, hrun]; rfl, hs,
          fun x hx => by rw [setVar_ne _ _ _ _ (by omega), f0 x (by omega)], rfl⟩
    rw [Nat.sub_self] at hml
    show ∃ σ', Runs _ σ σ' ∧ EncP L σ' (loop L c (exec L b) n true s) ∧
      σ'.vars (nPorts L + 4) = (boolWord (!(loop L c (exec L b) n true s).run)).toNat ∧
      KeepsP L m lv d σ σ'
    rw [hml]
    cases hg : (e && s1.run) with
    | false =>
      rw [hg] at hl1
      rw [loop_inert L c _ (exec_disabled L b) 0 e s1 hg]
      exact ⟨σ1, runs_seq r0 (runs_seq rl (runs_ite_false ((pv_eval σ1 hlf).trans hl1)
        (runs_nop L m σ1 d))), enc1, hH1, k1⟩
    | true =>
      rw [hg] at hl1
      obtain ⟨he, hr⟩ : e = true ∧ s1.run = true := by
        cases e
        · exact absurd hg (by simp)
        · exact ⟨rfl, hg⟩
      subst he
      obtain ⟨σ2, p2, e2, f2, hV⟩ := prepE_runs (m := m) (nl := nl) d c 0 hwf.1 (by omega) hs1
        enc1.m
      obtain ⟨σ3, r3, v3, f3⟩ := step_sset (L.nvars + L.ncells + 1)
        (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0)) σ2 d (by lomega)
        (flagZ_eval σ2 ((pv_eval σ2 (by lomega)).trans e2.ok)
          (hV σ2 (fun _ _ => rfl) (fun _ _ _ => rfl)))
      have fr : ∀ x, nPorts L ≤ x → x < nPorts L + nl → σ3.vars x = σ1.vars x :=
        fun x h1 h2 => by rw [f3 x (by lomega), f2 x (by lomega) (Or.inl (by omega))]
      rw [loop_zero_run L c _ s1 hr]
      refine ⟨σ3, runs_seq r0 (runs_seq rl (runs_ite_true
          (ne_zero_of_true ((pv_eval σ1 hlf).trans hl1)) (p2 _ _ r3))),
        enc1.withM _ ?_ (fun x h1 h2 => fr x h1 (by omega)),
        (fr _ (by omega) (by omega)).trans hH1, fun x hx => ?_⟩
      · exact (e2.updOk _ v3 fun x _ hx => f3 x hx).congr _ rfl rfl rfl
          (by simp only [Bool.and_assoc])
      · rw [f3 x (by lomega), f2 x (by lomega) (by omega)]
        exact k1 x hx
  | .dec v e b, lv, d, σ, s, hwf, hbw, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    have hv : v < L.nvars := hwf.1
    obtain ⟨σ0, r0, v0, f0⟩ := step_sset (nPorts L + (5 + lv)) (pv L m v) σ d (by omega)
      ((pv_eval σ (by lomega)).trans (henc.m.vars v hv))
    have enc0 : Enc L σ0 s.m := henc.m.updScratch fun x hx => f0 x (by omega)
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d e 0 hwf.2.1 (by omega) hs
      enc0
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset v (trV L m nl e 0) σ1 d (by lomega)
      (hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    have fr : ∀ x, nPorts L ≤ x → x < nPorts L + nl → x ≠ nPorts L + (5 + lv) →
        σ2.vars x = σ.vars x := fun x h1 h2 h3 => by
      rw [f2 x (by lomega), f1 x (by lomega) (Or.inl (by omega)), f0 x h3]
    have enc2 : EncP L σ2 { s with m := { s.m with
        vars := s.m.vars.set v (e.eval L s.m).1
        ok := s.m.ok && (e.eval L s.m).2 } } :=
      henc.withM _ (e1.updVar hs hv _ v2 fun x _ hx => f2 x hx)
        (fun x h1 h2 => fr x h1 (by omega) (by omega))
    have hs1 : MSt.Shaped L { s.m with
        vars := s.m.vars.set v (e.eval L s.m).1
        ok := s.m.ok && (e.eval L s.m).2 } := ⟨by simp [hs.1], hs.2⟩
    obtain ⟨σ3, r3, e3, h3, k3⟩ := trP_runs L m nl b (lv + 1) d σ2
      { s with m := { s.m with
        vars := s.m.vars.set v (e.eval L s.m).1
        ok := s.m.ok && (e.eval L s.m).2 } } hwf.2.2 hbw (by omega)
      (by omega) hs1 hrun enc2 ((fr _ (by omega) (by omega) (by omega)).trans hH)
    have hs3 := exec_shaped L b true { s with m := { s.m with
        vars := s.m.vars.set v (e.eval L s.m).1
        ok := s.m.ok && (e.eval L s.m).2 } } hs1
    have hsave : σ3.vars (nPorts L + (5 + lv)) = (s.m.vars.getD v 0).toNat := by
      rw [k3 _ (Or.inl (by omega)), f2 _ (by lomega), f1 _ (by lomega) (Or.inl (by omega))]
      exact v0
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset v (pv L m (nPorts L + (5 + lv))) σ3 d (by lomega)
      ((pv_eval σ3 (by omega)).trans hsave)
    rw [exec_dec_run L v e b s hrun]
    refine ⟨σ4, runs_seq r0 (p1 _ _ (runs_seq r2 (runs_seq r3 r4))),
      e3.withM _ (e3.m.updVar hs3 hv _ v4 fun x _ hx => f4 x hx)
        (fun x h1 h2 => f4 x (by lomega)), ?_, fun x hx => ?_⟩
    · rw [f4 _ (by lomega)]
      exact h3
    · rw [f4 x (by lomega), k3 x (by omega), f2 x (by lomega), f1 x (by lomega) (by omega),
        f0 x (by omega)]
  | .ret e, lv, d, σ, s, hwf, _, hlv, hsz, hs, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, p1, e1, f1, hV⟩ := prepE_runs (m := m) (nl := nl) d e 0 hwf (by omega) hs henc.m
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (nPorts L + 1) (trV L m nl e 0) σ1 d (by omega)
      (hV σ1 (fun _ _ => rfl) (fun _ _ _ => rfl))
    obtain ⟨σ3, r3, v3, f3⟩ := step_sset (L := L) (m := m) (nPorts L) (cb true) σ2 d (by omega)
      (cb_eval σ2 true)
    obtain ⟨σ4, r4, v4, f4⟩ := step_sset (nPorts L + 4) (pv L m (nPorts L)) σ3 d (by omega)
      ((pv_eval σ3 (by omega)).trans v3)
    rw [exec_ret_run L e s hrun]
    refine ⟨σ4, p1 _ _ (runs_seq r2 (runs_seq r3 r4)), ⟨?_, ?_, ?_, ?_, ?_⟩,
      halt_of_stop v4 (by simp [St.run]), fun x hx => ?_⟩
    · exact e1.updScratch fun x hx => by rw [f4 x (by omega), f3 x (by omega), f2 x (by omega)]
    · rw [f4 _ (by omega)]; exact v3
    · rw [f4 _ (by omega), f3 _ (by omega)]; exact v2
    · rw [f4 _ (by omega), f3 _ (by omega), f2 _ (by omega),
        f1 _ (by lomega) (Or.inl (by omega))]
      exact henc.brk
    · rw [f4 _ (by omega), f3 _ (by omega), f2 _ (by omega),
        f1 _ (by lomega) (Or.inl (by omega))]
      exact henc.cnt
    · rw [f4 x (by omega), f3 x (by omega), f2 x (by omega), f1 x (by lomega) (by omega)]
  | .brk, lv, d, σ, s, _, _, hlv, hsz, _, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L := L) (m := m) (nPorts L + 2) (cb true) σ d
      (by omega) (cb_eval σ true)
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (nPorts L + 4) (pv L m (nPorts L + 2)) σ1 d (by omega)
      ((pv_eval σ1 (by omega)).trans v1)
    rw [exec_brk_run L s hrun]
    refine ⟨σ2, runs_seq r1 r2, ⟨?_, ?_, ?_, ?_, ?_⟩, halt_of_stop v2 (by simp [St.run]),
      fun x hx => ?_⟩
    · exact henc.m.updScratch fun x hx => by rw [f2 x (by omega), f1 x (by omega)]
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.ret
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.rv
    · rw [f2 _ (by omega)]; exact v1
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.cnt
    · rw [f2 x (by omega), f1 x (by omega)]
  | .cont, lv, d, σ, s, _, _, hlv, hsz, _, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L := L) (m := m) (nPorts L + 3) (cb true) σ d
      (by omega) (cb_eval σ true)
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (nPorts L + 4) (pv L m (nPorts L + 3)) σ1 d (by omega)
      ((pv_eval σ1 (by omega)).trans v1)
    rw [exec_cont_run L s hrun]
    refine ⟨σ2, runs_seq r1 r2, ⟨?_, ?_, ?_, ?_, ?_⟩, halt_of_stop v2 (by simp [St.run]),
      fun x hx => ?_⟩
    · exact henc.m.updScratch fun x hx => by rw [f2 x (by omega), f1 x (by omega)]
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.ret
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.rv
    · rw [f2 _ (by omega), f1 _ (by omega)]; exact henc.brk
    · rw [f2 _ (by omega)]; exact v1
    · rw [f2 x (by omega), f1 x (by omega)]
  | .tick, lv, d, σ, s, _, _, hlv, hsz, _, hrun, henc, hH => by
    simp only [Stmt.depth, Stmt.temps] at hlv hsz
    obtain ⟨σ1, r1, v1, f1⟩ := step_sset (L.nvars + L.ncells + 1)
      (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))) σ d (by lomega)
      (flagNZ_eval σ ((pv_eval σ (by lomega)).trans henc.m.ok)
        ((pv_eval σ (by lomega)).trans henc.m.clock))
    have e1 := henc.m.updOk _ v1 fun x _ hx => f1 x hx
    obtain ⟨σ2, r2, v2, f2⟩ := step_sset (L.nvars + L.ncells)
      (.bin .sub (pv L m (L.nvars + L.ncells)) (cb true)) σ1 d (by lomega)
      (bin_eval σ1 ((pv_eval σ1 (by lomega)).trans e1.clock) (cb_eval σ1 true))
    have e2 := e1.updClock _ v2 fun x _ hx => f2 x hx
    rw [exec_tick_run L s hrun]
    exact ⟨σ2, runs_seq r1 r2,
      henc.withM _ e2 (fun x h1 h2 => by rw [f2 x (by lomega), f1 x (by lomega)]),
      halt_of_run (by rw [f2 _ (by lomega), f1 _ (by lomega)]; exact hH) hrun,
      fun x hx => by rw [f2 x (by lomega), f1 x (by lomega)]⟩


/-! ## Shape of the translation -/

section Shape

open Sim

variable (L : Layout) (m nl : Nat)

theorem stmtOk_repsOk {k : Nat} : ∀ st : PureStmt k, stmtOk st → st.repsOk
  | .assign _ _, _ => trivial
  | .seq a b, h => ⟨stmtOk_repsOk a h.1, stmtOk_repsOk b h.2⟩
  | .ite _ t e, h => ⟨stmtOk_repsOk t h.2.1, stmtOk_repsOk e h.2.2⟩
  | .rep _ b, h => ⟨h.1, stmtOk_repsOk b h.2⟩

theorem stmtOk_nop : stmtOk (nop L m) := trivial

theorem stmtOk_guard (b : Bool) {st : PureStmt (nPorts L + m)} (h : stmtOk st) :
    stmtOk (guard L m b st) := by
  unfold guard
  split
  · exact ⟨trivial, trivial, h⟩
  · exact h

theorem stmtOk_copyEnd (b : Stmt) (lv : Nat) : stmtOk (copyEnd L m b lv) := by
  unfold copyEnd copyEndFlags
  split
  · exact ⟨expOk_flagZ trivial ⟨trivial, trivial, trivial⟩, expOk_cb false, trivial, trivial⟩
  · split
    · exact expOk_flagZ trivial trivial
    · trivial

/-- Constants and loop counts of the translation are words and shift amounts are below `64`. -/
theorem stmtOk_trP : ∀ (p : Stmt) (lv : Nat), p.InLayout L → p.BoundsWord →
    stmtOk (trP L m nl p lv)
  | .skip, _, _, _ => trivial
  | .assign i e, _, h, _ =>
    stmtOk_pre (allOk_prep L m nl e 0 h.2)
      (show stmtOk (sset L m i (trV L m nl e 0)) from expOk_trV L m nl e 0 h.2)
  | .store a v, _, h, _ =>
    stmtOk_pre
      ((allOk_prep L m nl a 0 h.1).append
        (AllS.cons (expOk_trV L m nl a 0 h.1)
          ((allOk_prep L m nl v _ h.2).append
            (AllS.cons (expOk_trV L m nl v _ h.2) AllS.nil))))
      (stmtOk_storeCells L m _ _ _ _ _)
  | .seq a b, lv, h, hb =>
    ⟨stmtOk_trP a lv h.1 hb.1, stmtOk_guard L m _ (stmtOk_trP b lv h.2 hb.2)⟩
  | .ite c t e, lv, h, hb =>
    stmtOk_pre (allOk_prep L m nl c 0 h.1)
      (show stmtOk (.ite (trV L m nl c 0) (trP L m nl t lv) (trP L m nl e lv)) from
        ⟨expOk_trV L m nl c 0 h.1, stmtOk_trP t lv h.2.1 hb.1, stmtOk_trP e lv h.2.2 hb.2⟩)
  | .while _ c b, lv, h, hb =>
    ⟨expOk_cb true,
      ⟨hb.1, stmtOk_testC L m nl c _ h.1, trivial,
        ⟨expOk_flagNZ trivial trivial, ⟨trivial, trivial, trivial⟩,
          stmtOk_trP b (lv + 1) h.2 hb.2, stmtOk_copyEnd L m b lv⟩,
        trivial⟩,
      trivial,
      stmtOk_pre (allOk_prep L m nl c 0 h.1)
        (show stmtOk (sset L m (L.nvars + L.ncells + 1)
          (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0))) from
          expOk_flagZ trivial (expOk_trV L m nl c 0 h.1)),
      trivial⟩
  | .dec v e b, lv, h, hb =>
    ⟨trivial,
      stmtOk_pre (allOk_prep L m nl e 0 h.2.1)
        (show stmtOk (.seq (sset L m v (trV L m nl e 0))
            (.seq (trP L m nl b (lv + 1)) (sset L m v (pv L m (nPorts L + (5 + lv)))))) from
          ⟨expOk_trV L m nl e 0 h.2.1, stmtOk_trP b (lv + 1) h.2.2 hb, trivial⟩)⟩
  | .ret e, _, h, _ =>
    stmtOk_pre (allOk_prep L m nl e 0 h)
      (show stmtOk (.seq (sset L m (nPorts L + 1) (trV L m nl e 0))
          (.seq (sset L m (nPorts L) (cb true)) (sset L m (nPorts L + 4) (pv L m (nPorts L)))))
        from ⟨expOk_trV L m nl e 0 h, expOk_cb true, trivial⟩)
  | .brk, _, _, _ => ⟨expOk_cb true, trivial⟩
  | .cont, _, _, _ => ⟨expOk_cb true, trivial⟩
  | .tick, _, _, _ => ⟨expOk_flagNZ trivial trivial, trivial, trivial, expOk_cb true⟩

end Shape

/-! ## The regions

A body's environment has `bodyK p` scratch variables after the `nPortsP L` state ports: the
flag `halt`, one variable for each nesting level of loops and `dec`s, and the temporaries. -/

/-- Ports: variable slots, cells, clock, ok (1/0), ret (1/0), rv, brk (1/0), cnt (1/0). -/
def nPortsP (L : Layout) : Nat := L.nvars + L.ncells + 6

/-- Port `i`: the fragment's ports (`encode`), then `ret` as 1/0, `rv`, `brk` as 1/0 and `cnt`
as 1/0. -/
def encodeP (L : Layout) (s : St) : Fin (nPortsP L) → Nat := fun i =>
  if h : i.val < nPorts L then encode L s.m ⟨i.val, h⟩
  else if i.val = nPorts L then (if s.ret then 1 else 0)
  else if i.val = nPorts L + 1 then s.rv.toNat
  else if i.val = nPorts L + 2 then (if s.brk then 1 else 0)
  else if s.cnt then 1 else 0

theorem encodeP_lt (L : Layout) (s : St) (i : Fin (nPortsP L)) : encodeP L s i < W64 := by
  unfold encodeP
  split
  · exact encode_lt L s.m _
  · split
    · split <;> decide
    · split
      · exact s.rv.isLt
      · split
        · split <;> decide
        · split <;> decide

theorem nPortsP_eq (L : Layout) : nPortsP L = nPorts L + 4 := by
  simp only [nPortsP, nPorts]

/-- `σ` holds `s` exactly when its first `nPortsP L` variables are the encoding of `s`. -/
theorem encP_iff (L : Layout) (σ : State) (s : St) :
    EncP L σ s ↔ ∀ i : Fin (nPortsP L), σ.vars i.val = encodeP L s i := by
  have hP := nPortsP_eq L
  constructor
  · intro h i
    have hi := i.2
    unfold encodeP
    split
    · exact (enc_iff L σ s.m).1 h.m ⟨i.val, _⟩
    · split
      · rename_i e; rw [e, h.ret, boolWord_toNat]
      · split
        · rename_i e; rw [e, h.rv]
        · split
          · rename_i e; rw [e, h.brk, boolWord_toNat]
          · rw [show i.val = nPorts L + 3 by omega, h.cnt, boolWord_toNat]
  · intro h
    have at_ : ∀ (j : Nat) (hj : j < nPortsP L), σ.vars j = encodeP L s ⟨j, hj⟩ :=
      fun j hj => h ⟨j, hj⟩
    refine ⟨(enc_iff L σ s.m).2 fun i => ?_, ?_, ?_, ?_, ?_⟩
    · rw [at_ i.val (by omega)]
      simp [encodeP, i.2]
    · rw [at_ (nPorts L) (by omega), boolWord_toNat]
      simp [encodeP]
    · rw [at_ (nPorts L + 1) (by omega)]
      simp [encodeP, show ¬(nPorts L + 1 < nPorts L) by omega]
    · rw [at_ (nPorts L + 2) (by omega), boolWord_toNat]
      simp [encodeP, show ¬(nPorts L + 2 < nPorts L) by omega]
    · rw [at_ (nPorts L + 3) (by omega), boolWord_toNat]
      simp [encodeP, show ¬(nPorts L + 3 < nPorts L) by omega]

theorem encodeP_inj {L : Layout} {s t : St} (hs : s.m.Shaped L) (ht : t.m.Shaped L)
    (h : encodeP L s = encodeP L t) : s = t := by
  have hP := nPortsP_eq L
  have at_ : ∀ (j : Nat) (hj : j < nPortsP L), encodeP L s ⟨j, hj⟩ = encodeP L t ⟨j, hj⟩ :=
    fun j hj => congrFun h ⟨j, hj⟩
  have hm : encode L s.m = encode L t.m := funext fun i => by
    have := at_ i.val (by omega)
    simpa [encodeP, i.2] using this
  obtain ⟨hv, hme, hc, ho⟩ := encode_inj hs ht hm
  have hr := at_ (nPorts L) (by omega)
  have hrv := at_ (nPorts L + 1) (by omega)
  have hb := at_ (nPorts L + 2) (by omega)
  have hc' := at_ (nPorts L + 3) (by omega)
  simp only [encodeP, Nat.lt_irrefl,
    show ¬(nPorts L + 1 < nPorts L) by omega, show nPorts L + 1 ≠ nPorts L by omega,
    show ¬(nPorts L + 2 < nPorts L) by omega, show nPorts L + 2 ≠ nPorts L by omega,
    show nPorts L + 2 ≠ nPorts L + 1 by omega,
    show ¬(nPorts L + 3 < nPorts L) by omega, show nPorts L + 3 ≠ nPorts L by omega,
    show nPorts L + 3 ≠ nPorts L + 1 by omega, show nPorts L + 3 ≠ nPorts L + 2 by omega,
    ↓reduceIte, ↓reduceDIte, BitVec.toNat_inj] at hr hrv hb hc'
  obtain ⟨⟨v1, m1, c1, o1⟩, r1, rv1, b1, n1⟩ := s
  obtain ⟨⟨v2, m2, c2, o2⟩, r2, rv2, b2, n2⟩ := t
  simp only at hv hme hc ho hr hrv hb hc'
  subst hv hme hc ho hrv
  cases r1 <;> cases r2 <;> cases b1 <;> cases b2 <;> cases n1 <;> cases n2 <;>
    simp_all

/-- `n` zero outputs evaluate to zero. -/
theorem zeros_eval : ∀ (n : Nat) (u : Fin 0 → Nat) (j : Fin n), (zeros n).eval u j = 0
  | 0, _, j => j.elim0
  | n + 1, u, j => by
    show Dsig.Category.appendVec _ _ j = 0
    unfold Dsig.Category.appendVec
    split
    · exact zeros_eval n _ _
    · rfl

/-- A region on an environment with `4 + k` scratch variables after the fragment's ports as a
region on the `nPortsP L` state ports: the remaining `k` scratch variables enter as zero and
are dropped at the end. -/
def wrapP (L : Layout) (k : Nat) (r : Region (nPorts L + (4 + k)) (nPorts L + (4 + k))) :
    Region (nPortsP L) (nPortsP L) :=
  .seq (.par (.idR (nPortsP L)) (zeros k) : Region (nPortsP L + 0) (nPortsP L + k))
    (.seq (.wire fun j => ⟨j.val, by have := j.2; simp only [nPortsP, nPorts] at *; omega⟩ :
        Region (nPortsP L + k) (nPorts L + (4 + k)))
      (.seq r (.wire fun j => ⟨j.val, by have := j.2; simp only [nPortsP, nPorts] at *; omega⟩)))

/-- A wrapped pure statement computes on the state ports what its runs from a zero scratch
do. -/
theorem wrapP_eval (L : Layout) (k : Nat) (st : PureStmt (nPorts L + (4 + k))) (hr : st.repsOk)
    (v w : Fin (nPortsP L) → Nat)
    (h : ∀ σ : State, (∀ i : Fin (nPortsP L), σ.vars i.val = v i) →
      (∀ x, nPortsP L ≤ x → σ.vars x = 0) →
      ∃ σ', Runs (st.toP 0) σ σ' ∧ ∀ i : Fin (nPortsP L), σ'.vars i.val = w i) :
    (wrapP L k (lowerPanToRegion st)).eval v = w := by
  have hP := nPortsP_eq L
  let init : Fin (nPortsP L + k) → Nat :=
    (Region.par (.idR (nPortsP L)) (zeros k) : Region (nPortsP L + 0) (nPortsP L + k)).eval v
  let σ : State := ⟨fun x => if hx : x < nPortsP L + k then init ⟨x, hx⟩ else 0, fun _ => 0⟩
  have hres : restrict (nPorts L + (4 + k)) σ = fun j => init ⟨j.val, by omega⟩ := by
    funext x
    simp [restrict, σ, show x.val < nPortsP L + k by omega]
  have hin : ∀ i : Fin (nPortsP L), σ.vars i.val = v i := by
    intro i
    have hi : i.val < nPortsP L + k := by omega
    simp [σ, init, hi, Region.eval, Region.idR, Dsig.Category.appendVec, Dsig.Category.fstVec]
  have hz : ∀ x, nPortsP L ≤ x → σ.vars x = 0 := by
    intro x hx
    by_cases hk : x < nPortsP L + k
    · simp only [σ, hk, dite_true, init, Region.eval]
      unfold Dsig.Category.appendVec
      split
      · rename_i h'
        simp at h'
        omega
      · exact zeros_eval k _ _
    · simp [σ, hk]
  obtain ⟨σ', r, hw⟩ := h σ hin hz
  obtain ⟨σ'', r', hreg, -⟩ := lowerPanToRegion_sound st 0 σ hr
  have e := Runs.det r r'
  subst e
  rw [hres] at hreg
  funext i
  have := congrFun hreg ⟨i.val, by omega⟩
  rw [← hw i]
  exact this.symm

/-- Scratch variables of a body after `nPortsP L`: `halt`, the nesting levels and the
temporaries. -/
def Stmt.bodyK (p : Stmt) : Nat := 1 + p.depth + p.temps

/-- `ret`, `brk` and `cnt` are clear: their sum is below `1`. -/
def runE (L : Layout) (m : Nat) : PureExp (nPorts L + m) :=
  flagZ (cb true)
    (.bin .add (.bin .add (pv L m (nPorts L)) (pv L m (nPorts L + 2))) (pv L m (nPorts L + 3)))

/-- The statement of a body: its translation when nothing is pending, nothing otherwise. -/
def bodyStmt (L : Layout) (p : Stmt) : PureStmt (nPorts L + (4 + p.bodyK)) :=
  .ite (runE L (4 + p.bodyK)) (trP L (4 + p.bodyK) (5 + p.depth) p 0) (nop L (4 + p.bodyK))

/-- The statement of the function a program enters: the call's clock check and decrement, the
body, and the check that it returned. -/
def entryStmt (L : Layout) (body : Stmt) : PureStmt (nPorts L + (4 + body.bodyK)) :=
  let m := 4 + body.bodyK
  .seq
    (sset L m (L.nvars + L.ncells + 1)
      (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (L.nvars + L.ncells))))
    (.seq (sset L m (L.nvars + L.ncells) (.bin .sub (pv L m (L.nvars + L.ncells)) (cb true)))
      (.seq (bodyStmt L body)
        (sset L m (L.nvars + L.ncells + 1)
          (flagNZ (pv L m (L.nvars + L.ncells + 1)) (pv L m (nPorts L))))))

def bodyRegion (L : Layout) (p : Stmt) : Region (nPortsP L) (nPortsP L) :=
  wrapP L p.bodyK (lowerPanToRegion (bodyStmt L p))

def entryRegion (L : Layout) (body : Stmt) : Region (nPortsP L) (nPortsP L) :=
  wrapP L body.bodyK (lowerPanToRegion (entryStmt L body))

theorem runE_val (a b c : Bool) :
    (true && bvOp .add (bvOp .add (boolWord a) (boolWord b)) (boolWord c) == 0) =
      (!a && !b && !c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem runE_eval {L : Layout} {m : Nat} (hm : 4 ≤ m) {σ : State} {s : St} (h : EncP L σ s) :
    (runE L m).toP.eval σ = (boolWord s.run).toNat := by
  rw [runE, flagZ_eval σ (cb_eval σ true)
    (bin_eval σ (bin_eval σ ((pv_eval σ (by omega)).trans h.ret)
      ((pv_eval σ (by omega)).trans h.brk)) ((pv_eval σ (by omega)).trans h.cnt)),
    runE_val]
  rfl

theorem bodyStmt_runs (L : Layout) (p : Stmt) (σ : State) (s : St) (hs : s.m.Shaped L)
    (hin : p.InLayout L) (hb : p.BoundsWord) (henc : EncP L σ s)
    (hz : σ.vars (nPorts L + 4) = 0) :
    ∃ σ', Runs ((bodyStmt L p).toP 0) σ σ' ∧ EncP L σ' (exec L p true s) := by
  have hr := runE_eval (m := 4 + p.bodyK) (by omega) henc
  cases hrun : s.run with
  | false =>
    rw [exec_inert L p true s (by rw [hrun]; rfl)]
    exact ⟨σ, runs_ite_false (by rw [hr, hrun]; rfl) (runs_nop L _ σ 0), henc⟩
  | true =>
    obtain ⟨σ', r, e, -, -⟩ := trP_runs L (4 + p.bodyK) (5 + p.depth) p 0 0 σ s hin hb
      (by omega) (by simp only [Stmt.bodyK]; omega) hs hrun henc hz
    exact ⟨σ', runs_ite_true (ne_zero_of_true (by rw [hr, hrun])) r, e⟩

theorem entryStmt_runs (L : Layout) (body : Stmt) (σ : State) (s : St) (hs : s.m.Shaped L)
    (hin : body.InLayout L) (hb : body.BoundsWord) (henc : EncP L σ s)
    (hz : σ.vars (nPorts L + 4) = 0) :
    ∃ σ', Runs ((entryStmt L body).toP 0) σ σ' ∧ EncP L σ' (execEntry L body s) := by
  obtain ⟨σ1, r1, v1, f1⟩ := step_sset (m := 4 + body.bodyK) (L.nvars + L.ncells + 1)
    (flagNZ (pv L _ (L.nvars + L.ncells + 1)) (pv L _ (L.nvars + L.ncells))) σ 0 (by lomega)
    (flagNZ_eval σ ((pv_eval σ (by lomega)).trans henc.m.ok)
      ((pv_eval σ (by lomega)).trans henc.m.clock))
  have e1 := henc.m.updOk _ v1 fun x _ hx => f1 x hx
  obtain ⟨σ2, r2, v2, f2⟩ := step_sset (m := 4 + body.bodyK) (L.nvars + L.ncells)
    (.bin .sub (pv L _ (L.nvars + L.ncells)) (cb true)) σ1 0 (by lomega)
    (bin_eval σ1 ((pv_eval σ1 (by lomega)).trans e1.clock) (cb_eval σ1 true))
  have e2 := e1.updClock _ v2 fun x _ hx => f2 x hx
  let s1 : St := { s with m := { s.m with
      ok := s.m.ok && (s.m.clock != 0), clock := s.m.clock - 1 } }
  have enc2 : EncP L σ2 s1 :=
    henc.withM _ e2 (fun x h1 h2 => by rw [f2 x (by lomega), f1 x (by lomega)])
  obtain ⟨σ3, r3, e3⟩ := bodyStmt_runs L body σ2 s1 hs hin hb enc2
    (by rw [f2 _ (by lomega), f1 _ (by lomega)]; exact hz)
  obtain ⟨σ4, r4, v4, f4⟩ := step_sset (m := 4 + body.bodyK) (L.nvars + L.ncells + 1)
    (flagNZ (pv L _ (L.nvars + L.ncells + 1)) (pv L _ (nPorts L))) σ3 0 (by lomega)
    (flagNZ_eval σ3 ((pv_eval σ3 (by lomega)).trans e3.m.ok)
      ((pv_eval σ3 (by lomega)).trans e3.ret))
  have e4 := e3.m.updOk _ v4 fun x _ hx => f4 x hx
  refine ⟨σ4, runs_seq r1 (runs_seq r2 (runs_seq r3 r4)),
    e3.withM { (exec L body true s1).m with
        ok := (exec L body true s1).m.ok && (exec L body true s1).ret }
      (e4.congr _ rfl rfl rfl ?_) (fun x h1 h2 => f4 x (by lomega))⟩
  cases (exec L body true s1).ret <;> rfl

theorem bodyStmt_stmtOk (L : Layout) (p : Stmt) (hin : p.InLayout L) (hb : p.BoundsWord) :
    Sim.stmtOk (bodyStmt L p) :=
  ⟨expOk_flagZ (expOk_cb true) ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
    stmtOk_trP L _ _ p 0 hin hb, trivial⟩

/-! ## The regions compute the unrolled semantics -/

theorem bodyRegion_eval (L : Layout) (scope : List Nat) (p : Stmt) (s : St) (hs : s.m.Shaped L)
    (hwf : p.WF L scope) (hb : p.BoundsWord) :
    (bodyRegion L p).eval (encodeP L s) = encodeP L (exec L p true s) :=
  wrapP_eval L _ (bodyStmt L p)
    (stmtOk_repsOk _ (bodyStmt_stmtOk L p (Stmt.WF.inLayout L p scope hwf) hb)) _ _
    fun σ hσ hz => by
      obtain ⟨σ', r, e⟩ := bodyStmt_runs L p σ s hs (Stmt.WF.inLayout L p scope hwf) hb
        ((encP_iff L σ s).2 hσ) (hz _ (by simp only [nPortsP, nPorts]; omega))
      exact ⟨σ', r, (encP_iff L σ' _).1 e⟩

theorem entryStmt_stmtOk (L : Layout) (body : Stmt) (hin : body.InLayout L)
    (hb : body.BoundsWord) : Sim.stmtOk (entryStmt L body) :=
  ⟨expOk_flagNZ trivial trivial, ⟨trivial, trivial, expOk_cb true⟩,
    ⟨expOk_flagZ (expOk_cb true) ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
      stmtOk_trP L _ _ body 0 hin hb, trivial⟩,
    expOk_flagNZ trivial trivial⟩

theorem entryRegion_eval_scope (L : Layout) (scope : List Nat) (body : Stmt) (s : St)
    (hs : s.m.Shaped L) (hwf : body.WF L scope) (hb : body.BoundsWord) :
    (entryRegion L body).eval (encodeP L s) = encodeP L (execEntry L body s) :=
  wrapP_eval L _ (entryStmt L body)
    (stmtOk_repsOk _ (entryStmt_stmtOk L body (Stmt.WF.inLayout L body scope hwf) hb)) _ _
    fun σ hσ hz => by
      obtain ⟨σ', r, e⟩ := entryStmt_runs L body σ s hs (Stmt.WF.inLayout L body scope hwf) hb
        ((encP_iff L σ s).2 hσ) (hz _ (by simp only [nPortsP, nPorts]; omega))
      exact ⟨σ', r, (encP_iff L σ' _).1 e⟩

theorem entryRegion_eval (L : Layout) (body : Stmt) (s : St) (hs : s.m.Shaped L)
    (hwf : body.WF L []) (hb : body.BoundsWord) :
    (entryRegion L body).eval (encodeP L s) = encodeP L (execEntry L body s) :=
  entryRegion_eval_scope L [] body s hs hwf hb

theorem wrapP_isWord (L : Layout) (k : Nat) (st : PureStmt (nPorts L + (4 + k)))
    (h : Sim.stmtOk st) : (wrapP L k (lowerPanToRegion st)).IsWord :=
  ⟨⟨trivial, zeros_isWord _⟩, trivial, lowerPanToRegion_isWord _ (stmtOk_constsOk _ h), trivial⟩

theorem bodyRegion_isWord (L : Layout) (scope : List Nat) (p : Stmt) (hwf : p.WF L scope)
    (hb : p.BoundsWord) : (bodyRegion L p).IsWord :=
  wrapP_isWord L _ _ (bodyStmt_stmtOk L p (Stmt.WF.inLayout L p scope hwf) hb)

theorem entryRegion_isWord_scope (L : Layout) (scope : List Nat) (body : Stmt)
    (hwf : body.WF L scope) (hb : body.BoundsWord) :
    (entryRegion L body).IsWord :=
  wrapP_isWord L _ _ (entryStmt_stmtOk L body (Stmt.WF.inLayout L body scope hwf) hb)

theorem entryRegion_isWord (L : Layout) (body : Stmt) (hwf : body.WF L []) (hb : body.BoundsWord) :
    (entryRegion L body).IsWord :=
  entryRegion_isWord_scope L [] body hwf hb

/-- Every procedure `while n c b` lowers directly to a structured RVSDG `Region.theta n` node. -/
theorem lowerPanToRegion_proc_while_is_theta (L : Layout) (m nl n lv : Nat) (c : FExp) (b : Stmt) :
    lowerPanToRegion (trP L m nl (.while n c b) lv) =
      .seq (lowerPanToRegion (sset L m (nPorts L + (5 + lv)) (cb true)))
        (.seq (.theta n (lowerPanToRegion (loopBody L m nl c
            (.seq (trP L m nl b (lv + 1)) (copyEnd L m b lv)) (5 + lv))))
          (lowerPanToRegion (loopExit L m nl c (5 + lv)))) := rfl

/-! ## Word operators

dsig's word backend makes `add`, `sub`, `ltu`, `eq` and `ne` cheap and the bitwise operators,
shifts and `mul` dear. A source without the dear operators translates to a statement with only
the cheap ones. -/

/-- The operator is one of `add`, `sub`, `ltu`, `eq`, `ne`. -/
def wordOp : BOp → Prop
  | .add | .sub | .ltu | .eq | .ne => True
  | _ => False

/-- Every operator of the expression is a word operator. -/
def _root_.Dsig.Compiler.PanCatenaWeld.PureExp.wordOps {k : Nat} : PureExp k → Prop
  | .const _ | .var _ => True
  | .bin op a b => wordOp op ∧ a.wordOps ∧ b.wordOps

/-- Every operator of the statement is a word operator. -/
def _root_.Dsig.Compiler.PanCatenaWeld.PureStmt.wordOps {k : Nat} : PureStmt k → Prop
  | .assign _ e => e.wordOps
  | .seq a b => a.wordOps ∧ b.wordOps
  | .ite c t e => c.wordOps ∧ t.wordOps ∧ e.wordOps
  | .rep _ b => b.wordOps

/-- The expression uses no multiplication, shift, bitwise operator or bit test. -/
def _root_.PanZk.Compile.FExp.WordOps : FExp → Prop
  | .const _ | .var _ => True
  | .load a => a.WordOps
  | .op o a b => (o = .Add ∨ o = .Sub) ∧ a.WordOps ∧ b.WordOps
  | .mul _ _ | .shift _ _ _ => False
  | .cmp c a b => (c ≠ .Test ∧ c ≠ .NotTest) ∧ a.WordOps ∧ b.WordOps

/-- Every expression of the fragment statement satisfies `FExp.WordOps`. -/
def _root_.PanZk.Compile.FStmt.WordOps : FStmt → Prop
  | .skip => True
  | .assign _ e => e.WordOps
  | .store a v => a.WordOps ∧ v.WordOps
  | .seq a b => a.WordOps ∧ b.WordOps
  | .ite c t e => c.WordOps ∧ t.WordOps ∧ e.WordOps
  | .while _ c b => c.WordOps ∧ b.WordOps

/-- Every expression of the procedure body satisfies `FExp.WordOps`. -/
def Stmt.WordOps : Stmt → Prop
  | .skip | .brk | .cont | .tick => True
  | .assign _ e | .ret e => e.WordOps
  | .store a v => a.WordOps ∧ v.WordOps
  | .seq a b => a.WordOps ∧ b.WordOps
  | .ite c t e => c.WordOps ∧ t.WordOps ∧ e.WordOps
  | .while _ c b => c.WordOps ∧ b.WordOps
  | .dec _ e b => e.WordOps ∧ b.WordOps

section WordOps

variable (L : Layout) (m nl : Nat)

theorem wordOps_pre {k : Nat} : ∀ {l : List (PureStmt k)} {st : PureStmt k},
    AllS PureStmt.wordOps l → st.wordOps → (pre l st).wordOps
  | [], _, _, h => h
  | x :: l, _, hl, h =>
    ⟨hl x (by simp), wordOps_pre (fun y hy => hl y (by simp [hy])) h⟩

theorem wordOps_cmpE (c : Cmp) (hc : c ≠ .Test ∧ c ≠ .NotTest) {k : Nat} {a b : PureExp k}
    (ha : a.wordOps) (hb : b.wordOps) : (cmpE c a b).wordOps := by
  cases c <;> simp_all [cmpE, notE, cw, PureExp.wordOps, wordOp]

theorem wordOps_trV : ∀ (e : FExp) (o : Nat), e.WordOps → (trV L m nl e o).wordOps
  | .const _, _, _ => trivial
  | .var _, _, _ => trivial
  | .load _, _, _ => trivial
  | .op f a b, o, h =>
    ⟨by rcases h.1 with rfl | rfl <;> trivial, wordOps_trV a o h.2.1, wordOps_trV b _ h.2.2⟩
  | .cmp c a b, o, h => wordOps_cmpE c h.1 (wordOps_trV a o h.2.1) (wordOps_trV b _ h.2.2)

theorem wordOps_loadCells (t : Nat) : ∀ (n j : Nat) (b : Word), (loadCells L m t n j b).wordOps
  | 0, _, _ => ⟨trivial, trivial⟩
  | n + 1, j, b => ⟨⟨trivial, trivial, trivial⟩, trivial, wordOps_loadCells t n (j + 1) (b + 8)⟩

theorem wordOps_prep : ∀ (e : FExp) (o : Nat), e.WordOps → AllS PureStmt.wordOps (prep L m nl e o)
  | .const _, _, _ => AllS.nil
  | .var _, _, _ => AllS.nil
  | .load a, o, h =>
    (wordOps_prep a o h).append
      (AllS.cons (wordOps_trV L m nl a o h) (AllS.cons (wordOps_loadCells L m _ _ _ _) AllS.nil))
  | .op _ a b, o, h => (wordOps_prep a o h.2.1).append (wordOps_prep b _ h.2.2)
  | .cmp _ a b, o, h => (wordOps_prep a o h.2.1).append (wordOps_prep b _ h.2.2)

theorem wordOps_storeCells (ta tv : Nat) : ∀ (n j : Nat) (b : Word),
    (storeCells L m ta tv n j b).wordOps
  | 0, _, _ => trivial
  | n + 1, j, b =>
    ⟨⟨trivial, trivial, trivial⟩, trivial, wordOps_storeCells ta tv n (j + 1) (b + 8)⟩

theorem wordOps_testC (c : FExp) (lv : Nat) (h : c.WordOps) : (testC L m nl c lv).wordOps := by
  have hf : (flagNZ (pv L m (nPorts L + lv)) (trV L m nl c 0)).wordOps :=
    ⟨trivial, ⟨trivial, wordOps_trV L m nl c 0 h, trivial⟩, trivial⟩
  unfold testC
  split
  · exact hf
  · exact ⟨trivial, wordOps_pre (wordOps_prep L m nl c 0 h) hf, trivial⟩

theorem wordOps_loop (n : Nat) (c : FExp) (body : PureStmt (nPorts L + m)) (lv : Nat)
    (hc : c.WordOps) (hb : body.wordOps) :
    (PureStmt.seq (sset L m (nPorts L + lv) (cb true))
      (.seq (.rep n (loopBody L m nl c body lv)) (loopExit L m nl c lv))).wordOps :=
  ⟨trivial,
    ⟨wordOps_testC L m nl c lv hc, trivial,
      ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial, trivial⟩, hb⟩,
      trivial⟩,
    trivial,
    wordOps_pre (wordOps_prep L m nl c 0 hc)
      (show (sset L m (L.nvars + L.ncells + 1)
        (flagZ (pv L m (L.nvars + L.ncells + 1)) (trV L m nl c 0))).wordOps from
        ⟨trivial, wordOps_trV L m nl c 0 hc, trivial⟩),
    trivial⟩

theorem wordOps_store (a v : FExp) (ha : a.WordOps) (hv : v.WordOps) :
    (pre
      (prep L m nl a 0 ++
        (sset L m (nPorts L + nl + a.loads) (trV L m nl a 0) ::
          (prep L m nl v (a.loads + 1) ++
            [sset L m (nPorts L + nl + (a.loads + 1) + v.loads) (trV L m nl v (a.loads + 1))])))
      (storeCells L m (nPorts L + nl + a.loads) (nPorts L + nl + (a.loads + 1) + v.loads)
        L.ncells 0 L.base)).wordOps :=
  wordOps_pre
    ((wordOps_prep L m nl a 0 ha).append
      (AllS.cons (wordOps_trV L m nl a 0 ha)
        ((wordOps_prep L m nl v _ hv).append
          (AllS.cons (wordOps_trV L m nl v _ hv) AllS.nil))))
    (wordOps_storeCells L m _ _ _ _ _)

theorem wordOps_trS : ∀ (p : FStmt) (lv : Nat), p.WordOps → (trS L m nl p lv).wordOps
  | .skip, _, _ => trivial
  | .assign i e, _, h =>
    wordOps_pre (wordOps_prep L m nl e 0 h)
      (show (sset L m i (trV L m nl e 0)).wordOps from wordOps_trV L m nl e 0 h)
  | .store a v, _, h => wordOps_store L m nl a v h.1 h.2
  | .seq a b, lv, h => ⟨wordOps_trS a lv h.1, wordOps_trS b lv h.2⟩
  | .ite c t e, lv, h =>
    wordOps_pre (wordOps_prep L m nl c 0 h.1)
      (show (PureStmt.ite (trV L m nl c 0) (trS L m nl t lv) (trS L m nl e lv)).wordOps from
        ⟨wordOps_trV L m nl c 0 h.1, wordOps_trS t lv h.2.1, wordOps_trS e lv h.2.2⟩)
  | .while n c b, lv, h => wordOps_loop L m nl n c _ lv h.1 (wordOps_trS b (lv + 1) h.2)

theorem wordOps_guard (b : Bool) {st : PureStmt (nPorts L + m)} (h : st.wordOps) :
    (guard L m b st).wordOps := by
  unfold guard
  split
  · exact ⟨trivial, trivial, h⟩
  · exact h

theorem wordOps_copyEnd (b : Stmt) (lv : Nat) : (copyEnd L m b lv).wordOps := by
  unfold copyEnd copyEndFlags
  split
  · exact ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩
  · split
    · exact ⟨trivial, trivial, trivial⟩
    · trivial

theorem wordOps_trP : ∀ (p : Stmt) (lv : Nat), p.WordOps → (trP L m nl p lv).wordOps
  | .skip, _, _ => trivial
  | .assign i e, _, h =>
    wordOps_pre (wordOps_prep L m nl e 0 h)
      (show (sset L m i (trV L m nl e 0)).wordOps from wordOps_trV L m nl e 0 h)
  | .store a v, _, h => wordOps_store L m nl a v h.1 h.2
  | .seq a b, lv, h => ⟨wordOps_trP a lv h.1, wordOps_guard L m _ (wordOps_trP b lv h.2)⟩
  | .ite c t e, lv, h =>
    wordOps_pre (wordOps_prep L m nl c 0 h.1)
      (show (PureStmt.ite (trV L m nl c 0) (trP L m nl t lv) (trP L m nl e lv)).wordOps from
        ⟨wordOps_trV L m nl c 0 h.1, wordOps_trP t lv h.2.1, wordOps_trP e lv h.2.2⟩)
  | .while n c b, lv, h =>
    wordOps_loop L m nl n c _ (5 + lv) h.1 ⟨wordOps_trP b (lv + 1) h.2, wordOps_copyEnd L m b lv⟩
  | .dec v e b, lv, h =>
    ⟨trivial,
      wordOps_pre (wordOps_prep L m nl e 0 h.1)
        (show (PureStmt.seq (sset L m v (trV L m nl e 0))
            (.seq (trP L m nl b (lv + 1)) (sset L m v (pv L m (nPorts L + (5 + lv)))))).wordOps
          from ⟨wordOps_trV L m nl e 0 h.1, wordOps_trP b (lv + 1) h.2, trivial⟩)⟩
  | .ret e, _, h =>
    wordOps_pre (wordOps_prep L m nl e 0 h)
      (show (PureStmt.seq (sset L m (nPorts L + 1) (trV L m nl e 0))
          (.seq (sset L m (nPorts L) (cb true))
            (sset L m (nPorts L + 4) (pv L m (nPorts L))))).wordOps
        from ⟨wordOps_trV L m nl e 0 h, trivial, trivial⟩)
  | .brk, _, _ => ⟨trivial, trivial⟩
  | .cont, _, _ => ⟨trivial, trivial⟩
  | .tick, _, _ => ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩

end WordOps

theorem fragStmt_wordOps (L : Layout) (p : FStmt) (h : p.WordOps) : (fragStmt L p).wordOps :=
  wordOps_trS L _ _ p 0 h

theorem bodyStmt_wordOps (L : Layout) (p : Stmt) (h : p.WordOps) : (bodyStmt L p).wordOps :=
  ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
    wordOps_trP L _ _ p 0 h, trivial⟩

theorem entryStmt_wordOps (L : Layout) (body : Stmt) (h : body.WordOps) :
    (entryStmt L body).wordOps :=
  ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial, trivial⟩,
    bodyStmt_wordOps L body h, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩⟩

/-! ## Tooth -/

def breakToothLayout : Layout := ⟨1, 0, 0⟩

/-- `while x0 < 3 (x0 := x0 + 1; break)`, unrolled three times. -/
def breakLoop : Stmt :=
  .while 3 (.cmp .Lower (.var 0) (.const 3)) (.seq (.assign 0 (.op .Add (.var 0) (.const 1))) .brk)

/-- The body statement of `breakLoop` with `ce` as the end of each loop copy. -/
def breakLoopWith (ce : PureStmt (nPorts breakToothLayout + (4 + breakLoop.bodyK))) :
    PureStmt (nPorts breakToothLayout + (4 + breakLoop.bodyK)) :=
  let L := breakToothLayout
  let m := 4 + breakLoop.bodyK
  let c : FExp := .cmp .Lower (.var 0) (.const 3)
  .ite (runE L m)
    (.seq (sset L m (nPorts L + 5) (cb true))
      (.seq
        (.rep 3 (loopBody L m (5 + breakLoop.depth) c
          (.seq (trP L m (5 + breakLoop.depth)
            (.seq (.assign 0 (.op .Add (.var 0) (.const 1))) .brk) 1) ce) 5))
        (loopExit L m (5 + breakLoop.depth) c 5)))
    (nop L m)

/-- The end of a loop copy that clears `brk` and `cnt` but leaves the loop's flag set. -/
def forgetBreak : PureStmt (nPorts breakToothLayout + (4 + breakLoop.bodyK)) :=
  let L := breakToothLayout
  let m := 4 + breakLoop.bodyK
  .seq (sset L m (nPorts L + 3) (cb false))
    (.seq (sset L m (nPorts L + 2) (pv L m (nPorts L + 3))) (sset L m (nPorts L + 4) (pv L m (nPorts L))))

/-- A loop copy that forgets to disable the remaining copies after `Break` is not `exec`: from
`x0 = 0` the loop leaves `x0 = 1`, and the region whose copies ignore the break leaves `3`. -/
#tooth tooth_break_keeps_looping :
    bodyStmt breakToothLayout breakLoop =
      breakLoopWith (copyEnd breakToothLayout (4 + breakLoop.bodyK)
        (.seq (.assign 0 (.op .Add (.var 0) (.const 1))) .brk) 0) ∧
    encodeP breakToothLayout
        (exec breakToothLayout breakLoop true ⟨⟨[0], [], 10, true⟩, false, 0, false, false⟩)
        ⟨0, by decide⟩ = 1 ∧
    (wrapP breakToothLayout breakLoop.bodyK (lowerPanToRegion (breakLoopWith forgetBreak))).eval
        (encodeP breakToothLayout ⟨⟨[0], [], 10, true⟩, false, 0, false, false⟩)
        ⟨0, by decide⟩ = 3 :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

end PanZk.Compile.Proc
