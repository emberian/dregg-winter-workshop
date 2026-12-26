import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import PanZk.Compile.PanCorrect
import PanZk.Compile.ProcCheck
import Dsig.Tooth

/-! # Verified bounded inlining of acyclic internal function calls

`inlineCalls code fuel fresh bound p` lowers a crepLang statement `p` containing internal calls
(`.Call none f args` tail calls and `.Call (some (rt, cont, none)) f args` non-tail calls without
exception handlers) into a call-free `Proc.Stmt`, using existing `Proc.Stmt` constructors
(`dec`, `tick`, `ite`, `while`, `assign`, `seq`).

Because the output is an ordinary `Proc.Stmt`, inlined multi-function programs flow straight into
`entryRegion` → `compileRegion` → `CanonicalDescriptor` and `BinaryCircuit` with zero duplication.

Key theorems:
* `captureRet_exec`: replacing `Return e` in a callee body by `rv := e; rf := 1` with `rf == 0`
  continuation guards and `if (rf != 0) break` loop exits simulates `Proc.exec` bit-for-bit.
* `inlineCalls_sound`: an accepted `Proc.exec` run of `inlineCalls code fuel fresh bound p` is a
  genuine `Crep.evaluate p` run against `code` (including all internal `.Call` steps, clock ticks,
  argument evaluation, and local restoration).
* `pan_inline_sound`: end-to-end soundness from multi-function `Pan.evaluate` to `panDescriptor`.
* `CallInline.pan_sound_strong`: every successful source call within the clock bound
  yields an accepted run with the same return, memory, remaining clock and event trace.
* `multiFn_example` and `multiFn_strong_example`: concrete 3-function Pancake program (`main` → `twice` → `add`) compiled and
  evaluated end-to-end.
* `tooth_inline_needs_rf_guard`: dropping the `rf == 0` guard after a non-tail callee falsely
  accepts a callee that falls off its body without returning. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake
open PanZk.Pancake.Compile
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor hiding boolWord

set_option autoImplicit false

/-! ## Variable-usage, length, and scope helpers -/

/-- Whether variable slot `x` appears in expression `e`. -/
def _root_.PanZk.Compile.FExp.usesVar (x : Nat) : FExp → Bool
  | .const _ => false
  | .var i => i == x
  | .load a => a.usesVar x
  | .op _ a b | .mul a b | .cmp _ a b => a.usesVar x || b.usesVar x
  | .shift _ a _ => a.usesVar x

/-- Whether variable slot `x` is read, assigned, or declared in statement `p`. -/
def Stmt.usesVar (x : Nat) : Stmt → Bool
  | .skip | .brk | .cont | .tick => false
  | .assign i e => (i == x) || e.usesVar x
  | .store a v => a.usesVar x || v.usesVar x
  | .seq a b => a.usesVar x || b.usesVar x
  | .ite c t e => c.usesVar x || t.usesVar x || e.usesVar x
  | .while _ c b => c.usesVar x || b.usesVar x
  | .dec v e b => (v == x) || e.usesVar x || b.usesVar x
  | .ret e => e.usesVar x

/-- Static scope check independent of layout size: every read/assigned slot is in `sc`. -/
def expInScope (sc : List Nat) : FExp → Bool
  | .const _ => true
  | .var i => sc.contains i
  | .load a => expInScope sc a
  | .op _ a b | .mul a b | .cmp _ a b => expInScope sc a && expInScope sc b
  | .shift _ a _ => expInScope sc a

/-- Static scope check for statements. -/
def stmtInScope (sc : List Nat) : Stmt → Bool
  | .skip | .brk | .cont | .tick => true
  | .assign i e => sc.contains i && expInScope sc e
  | .store a v => expInScope sc a && expInScope sc v
  | .seq a b => stmtInScope sc a && stmtInScope sc b
  | .ite c t e => expInScope sc c && stmtInScope sc t && stmtInScope sc e
  | .while _ c b => expInScope sc c && stmtInScope sc b
  | .dec v e b => expInScope sc e && stmtInScope (v :: sc) b
  | .ret e => expInScope sc e

theorem expWF_of_inLayout_inScope (L : Layout) (sc : List Nat) :
    ∀ e : FExp, e.WF L → expInScope sc e = true → expWF L sc e
  | .const _, _, _ => trivial
  | .var i, hwf, hsc => ⟨hwf, by simpa [expInScope, List.contains_iff_mem] using hsc⟩
  | .load a, hwf, hsc => expWF_of_inLayout_inScope L sc a hwf hsc
  | .op _ a b, hwf, hsc | .mul a b, hwf, hsc | .cmp _ a b, hwf, hsc => by
    simp only [expInScope, Bool.and_eq_true] at hsc
    exact ⟨expWF_of_inLayout_inScope L sc a hwf.1 hsc.1,
      expWF_of_inLayout_inScope L sc b hwf.2 hsc.2⟩
  | .shift _ a _, hwf, hsc => ⟨hwf.1, expWF_of_inLayout_inScope L sc a hwf.2 hsc⟩

theorem stmtWF_of_inLayout_inScope (L : Layout) :
    ∀ (p : Stmt) (sc : List Nat), p.InLayout L → stmtInScope sc p = true → p.WF L sc
  | .skip, _, _, _ | .brk, _, _, _ | .cont, _, _, _ | .tick, _, _, _ => trivial
  | .assign i e, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true, List.contains_iff_mem] at hsc
    exact ⟨hin.1, hsc.1, expWF_of_inLayout_inScope L sc e hin.2 hsc.2⟩
  | .store a v, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact ⟨expWF_of_inLayout_inScope L sc a hin.1 hsc.1,
      expWF_of_inLayout_inScope L sc v hin.2 hsc.2⟩
  | .seq a b, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact ⟨stmtWF_of_inLayout_inScope L a sc hin.1 hsc.1,
      stmtWF_of_inLayout_inScope L b sc hin.2 hsc.2⟩
  | .ite c t e, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact ⟨expWF_of_inLayout_inScope L sc c hin.1 hsc.1.1,
      stmtWF_of_inLayout_inScope L t sc hin.2.1 hsc.1.2,
      stmtWF_of_inLayout_inScope L e sc hin.2.2 hsc.2⟩
  | .while _ c b, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact ⟨expWF_of_inLayout_inScope L sc c hin.1 hsc.1,
      stmtWF_of_inLayout_inScope L b sc hin.2 hsc.2⟩
  | .dec v e b, sc, hin, hsc => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact ⟨hin.1, expWF_of_inLayout_inScope L sc e hin.2.1 hsc.1,
      stmtWF_of_inLayout_inScope L b (v :: sc) hin.2.2 hsc.2⟩
  | .ret e, sc, hin, hsc => expWF_of_inLayout_inScope L sc e hin hsc

theorem expWF_drop (L : Layout) (x : Nat) (sc : List Nat) :
    ∀ e : FExp, expWF L (x :: sc) e → e.usesVar x = false → expWF L sc e
  | .const _, _, _ => trivial
  | .var i, hwf, hu => by
    simp only [FExp.usesVar, beq_eq_false_iff_ne] at hu
    refine ⟨hwf.1, ?_⟩
    rcases List.mem_cons.mp hwf.2 with rfl | hm
    · exact absurd rfl hu
    · exact hm
  | .load a, hwf, hu => expWF_drop L x sc a hwf hu
  | .op _ a b, hwf, hu | .mul a b, hwf, hu | .cmp _ a b, hwf, hu => by
    simp only [FExp.usesVar, Bool.or_eq_false_iff] at hu
    exact ⟨expWF_drop L x sc a hwf.1 hu.1, expWF_drop L x sc b hwf.2 hu.2⟩
  | .shift _ a _, hwf, hu => ⟨hwf.1, expWF_drop L x sc a hwf.2 hu⟩

theorem _root_.PanZk.Compile.FExp.eval_congr_vars (L : Layout) (m1 m2 : MSt) (hmem : m1.mem = m2.mem) :
    ∀ e : FExp, (∀ i, e.usesVar i = true → m1.vars.getD i 0 = m2.vars.getD i 0) →
      e.eval L m1 = e.eval L m2
  | .const _, _ => rfl
  | .var i, h => by
    simp only [FExp.eval]
    rw [h i (by simp [FExp.usesVar])]
  | .load a, h => by
    simp only [FExp.eval]
    rw [FExp.eval_congr_vars L m1 m2 hmem a (fun i hi => h i hi), hmem]
  | .op o a b, h => by
    simp only [FExp.eval]
    rw [FExp.eval_congr_vars L m1 m2 hmem a (fun i hi => h i (by simp [FExp.usesVar, hi])),
      FExp.eval_congr_vars L m1 m2 hmem b (fun i hi => h i (by simp [FExp.usesVar, hi]))]
  | .mul a b, h => by
    simp only [FExp.eval]
    rw [FExp.eval_congr_vars L m1 m2 hmem a (fun i hi => h i (by simp [FExp.usesVar, hi])),
      FExp.eval_congr_vars L m1 m2 hmem b (fun i hi => h i (by simp [FExp.usesVar, hi]))]
  | .cmp c a b, h => by
    simp only [FExp.eval]
    rw [FExp.eval_congr_vars L m1 m2 hmem a (fun i hi => h i (by simp [FExp.usesVar, hi])),
      FExp.eval_congr_vars L m1 m2 hmem b (fun i hi => h i (by simp [FExp.usesVar, hi]))]
  | .shift sh a n, h => by
    simp only [FExp.eval]
    rw [FExp.eval_congr_vars L m1 m2 hmem a (fun i hi => h i hi)]

private theorem getD_set_restore (l1 l2 : List Word) (x : Nat) (hl : l1.length = l2.length) :
    (l1.set x (l2.getD x 0)).getD x 0 = l2.getD x 0 := by
  by_cases hx : x < l1.length
  · exact getD_set_self l1 x (l2.getD x 0) hx
  · have hx2 : ¬ x < l2.length := hl ▸ hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

private theorem loop_preserves_var (L : Layout) (c : FExp) (body : Bool → St → St) (x : Nat)
    (hb : ∀ en s, s.m.Shaped L → (body en s).m.vars.getD x 0 = s.m.vars.getD x 0)
    (hbs : ∀ en s, s.m.Shaped L → (body en s).m.Shaped L) :
    ∀ (n : Nat) (en : Bool) (s : St), s.m.Shaped L →
      (loop L c body n en s).m.vars.getD x 0 = s.m.vars.getD x 0
  | 0, _, _, _ => rfl
  | n + 1, en, s, hs => by
    let live := en && s.run && ((c.eval L s.m).1 != 0)
    let s1 : St := { s with m := { s.m with
      ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) && (!live || s.m.clock != 0)
      clock := if live then s.m.clock - 1 else s.m.clock } }
    have hs1 : s1.m.Shaped L := hs
    let s3 : St := { body live s1 with
      cnt := (body live s1).cnt && !live
      brk := (body live s1).brk && !live }
    have hs3 : s3.m.Shaped L := hbs live s1 hs1
    exact (loop_preserves_var L c body x hb hbs n (live && !(body live s1).brk) s3 hs3).trans (hb live s1 hs1)

/-- A statement whose writes stay inside `sc` (with `dec` restoring its slot) leaves every slot
outside `sc` equal to its initial value. -/
theorem exec_preserves_out_of_scope (L : Layout) :
    ∀ (p : Stmt) (sc : List Nat) (en : Bool) (s : St),
      s.m.Shaped L → stmtInScope sc p = true →
      ∀ x, x ∉ sc → (exec L p en s).m.vars.getD x 0 = s.m.vars.getD x 0
  | .skip, _, _, _, _, _, _, _ => rfl
  | .brk, _, _, _, _, _, _, _ => rfl
  | .cont, _, _, _, _, _, _, _ => rfl
  | .tick, _, _, _, _, _, _, _ => rfl
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .store _ _, _, _, _, _, _, _, _ => rfl
  | .assign i e, sc, en, s, _, hsc, x, hx => by
    simp only [stmtInScope, Bool.and_eq_true, List.contains_iff_mem] at hsc
    have hne : x ≠ i := fun h => hx (h ▸ hsc.1)
    simp only [exec]
    split
    · exact getD_set_ne s.m.vars i x _ hne
    · rfl
  | .seq a b, sc, en, s, hs, hsc, x, hx => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact (exec_preserves_out_of_scope L b sc en _ (exec_shaped L a en s hs) hsc.2 x hx).trans
      (exec_preserves_out_of_scope L a sc en s hs hsc.1 x hx)
  | .ite c t e, sc, en, s, hs, hsc, x, hx => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    let s0 : St := { s with m := { s.m with ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) } }
    exact (exec_preserves_out_of_scope L e sc _ _ (exec_shaped L t _ s0 hs) hsc.2 x hx).trans
      (exec_preserves_out_of_scope L t sc _ s0 hs hsc.1.2 x hx)
  | .while n c b, sc, en, s, hs, hsc, x, hx => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    exact loop_preserves_var L c (exec L b) x
      (fun en' s' hs' => exec_preserves_out_of_scope L b sc en' s' hs' hsc.2 x hx)
      (fun en' s' hs' => exec_shaped L b en' s' hs') n en s hs
  | .dec v e b, sc, en, s, hs, hsc, x, hx => by
    simp only [stmtInScope, Bool.and_eq_true] at hsc
    have hs1 : ({ s with m := { s.m with
        vars := if en && s.run then s.m.vars.set v (e.eval L s.m).1 else s.m.vars
        ok := s.m.ok && (!(en && s.run) || (e.eval L s.m).2) } } : St).m.Shaped L := by
      refine ⟨?_, hs.2⟩
      split <;> simp [hs.1]
    have hsb := exec_shaped L b (en && s.run) _ hs1
    simp only [exec]
    by_cases hxv : x = v
    · subst hxv
      have hlen : (exec L b (en && s.run) _).m.vars.length = s.m.vars.length :=
        hsb.1.trans hs.1.symm
      simpa [List.getD_eq_getElem?_getD] using getD_set_restore _ s.m.vars x hlen
    · rw [getD_set_ne _ v x _ hxv]
      have hxb := exec_preserves_out_of_scope L b (v :: sc) (en && s.run) _ hs1 hsc.2 x
        (by simp [hxv, hx])
      rw [hxb]
      split
      · exact getD_set_ne s.m.vars v x _ hxv
      · rfl

private theorem loop_noBrks (L : Layout) (c : FExp) (body : Bool → St → St)
    (hb : ∀ s, body false s = s) :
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
    let live := en && s.run && ((c.eval L s.m).1 != 0)
    let s1 : St := { s with m := { s.m with
      ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) && (!live || s.m.clock != 0)
      clock := if live then s.m.clock - 1 else s.m.clock } }
    exact loop_noBrks L c body hb n _ _ (key live s1 h1 h2).1 (key live s1 h1 h2).2

/-- A statement with `p.brks = false` never leaves `brk` or `cnt` pending. -/
theorem exec_noBrks (L : Layout) (p : Stmt) (h : p.brks = false) (en : Bool) (s : St)
    (h1 : s.brk = false) (h2 : s.cnt = false) :
    (exec L p en s).brk = false ∧ (exec L p en s).cnt = false := by
  induction p generalizing en s with
  | skip | assign _ _ | store _ _ | ret _ | tick => exact ⟨h1, h2⟩
  | brk | cont => simp [Stmt.brks] at h
  | seq a b iha ihb =>
    simp only [Stmt.brks, Bool.or_eq_false_iff] at h
    obtain ⟨a1, a2⟩ := iha h.1 en s h1 h2
    exact ihb h.2 en _ a1 a2
  | ite c t e iht ihe =>
    simp only [Stmt.brks, Bool.or_eq_false_iff] at h
    let s0 : St := { s with m := { s.m with ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) } }
    obtain ⟨t1, t2⟩ := iht h.1 _ s0 h1 h2
    exact ihe h.2 _ _ t1 t2
  | «while» n c b _ =>
    exact loop_noBrks L c (exec L b) (exec_disabled L b) n en s h1 h2
  | dec v e b ihb => exact ihb h _ _ h1 h2

/-! ## Capturing `Return` into `(rf, rv)` slots -/

/-- Transform a callee statement so that `Return e` sets `rv := e; rf := 1` and unwinds enclosing
sequences and loops cleanly without setting the outer `St.ret` flag. -/
def captureRet (rf rv : Nat) : Stmt → Stmt
  | .skip => .skip
  | .assign i e => .assign i e
  | .store a v => .store a v
  | .seq a b =>
    .seq (captureRet rf rv a)
      (.ite (.cmp .Equal (.var rf) (.const 0)) (captureRet rf rv b) .skip)
  | .ite c t e => .ite c (captureRet rf rv t) (captureRet rf rv e)
  | .while n c b =>
    .while n c
      (.seq (captureRet rf rv b)
        (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip))
  | .dec v e b => .dec v e (captureRet rf rv b)
  | .ret e => .seq (.assign rv e) (.assign rf (.const 1))
  | .brk => .brk
  | .cont => .cont
  | .tick => .tick

theorem captureRet_boundsWord (rf rv : Nat) : ∀ p : Stmt, p.BoundsWord → (captureRet rf rv p).BoundsWord
  | .skip, _ | .assign _ _, _ | .store _ _, _ | .brk, _ | .cont, _ | .tick, _ => trivial
  | .ret _, _ => ⟨trivial, trivial⟩
  | .seq a b, h => ⟨captureRet_boundsWord rf rv a h.1, captureRet_boundsWord rf rv b h.2, trivial⟩
  | .ite _ t e, h => ⟨captureRet_boundsWord rf rv t h.1, captureRet_boundsWord rf rv e h.2⟩
  | .while _ _ b, h => ⟨h.1, ⟨captureRet_boundsWord rf rv b h.2, ⟨trivial, trivial⟩⟩⟩
  | .dec _ _ b, h => captureRet_boundsWord rf rv b h

theorem captureRet_inLayout (L : Layout) (rf rv : Nat) (hrf : rf < L.nvars) (hrv : rv < L.nvars) :
    ∀ p : Stmt, p.InLayout L → (captureRet rf rv p).InLayout L
  | .skip, _ | .brk, _ | .cont, _ | .tick, _ => trivial
  | .assign _ _, h => h
  | .store _ _, h => h
  | .seq a b, h =>
    ⟨captureRet_inLayout L rf rv hrf hrv a h.1,
      ⟨⟨hrf, trivial⟩, captureRet_inLayout L rf rv hrf hrv b h.2, trivial⟩⟩
  | .ite _ t e, h =>
    ⟨h.1, captureRet_inLayout L rf rv hrf hrv t h.2.1, captureRet_inLayout L rf rv hrf hrv e h.2.2⟩
  | .while _ _ b, h =>
    ⟨h.1, ⟨captureRet_inLayout L rf rv hrf hrv b h.2, ⟨⟨hrf, trivial⟩, trivial, trivial⟩⟩⟩
  | .dec _ _ b, h => ⟨h.1, h.2.1, captureRet_inLayout L rf rv hrf hrv b h.2.2⟩
  | .ret _, h => ⟨⟨hrv, h⟩, ⟨hrf, trivial⟩⟩

theorem inLayout_of_captureRet (L : Layout) (rf rv : Nat) :
    ∀ p : Stmt, (captureRet rf rv p).InLayout L → p.InLayout L
  | .skip, _ | .brk, _ | .cont, _ | .tick, _ => trivial
  | .assign _ _, h => h
  | .store _ _, h => h
  | .seq a b, h => ⟨inLayout_of_captureRet L rf rv a h.1, inLayout_of_captureRet L rf rv b h.2.2.1⟩
  | .ite _ t e, h => ⟨h.1, inLayout_of_captureRet L rf rv t h.2.1, inLayout_of_captureRet L rf rv e h.2.2⟩
  | .while _ _ b, h => ⟨h.1, inLayout_of_captureRet L rf rv b h.2.1⟩
  | .dec _ _ b, h => ⟨h.1, h.2.1, inLayout_of_captureRet L rf rv b h.2.2⟩
  | .ret _, h => h.1.2

theorem captureRet_wf (L : Layout) (rf rv : Nat) (hrf : rf < L.nvars) (hrv : rv < L.nvars) :
    ∀ (p : Stmt) (sc : List Nat), rf ∈ sc → rv ∈ sc → p.WF L sc → (captureRet rf rv p).WF L sc
  | .skip, _, _, _, _ | .brk, _, _, _, _ | .cont, _, _, _, _ | .tick, _, _, _, _ => trivial
  | .assign _ _, _, _, _, h => h
  | .store _ _, _, _, _, h => h
  | .seq a b, sc, h1, h2, h =>
    ⟨captureRet_wf L rf rv hrf hrv a sc h1 h2 h.1,
      ⟨⟨⟨hrf, h1⟩, trivial⟩, captureRet_wf L rf rv hrf hrv b sc h1 h2 h.2, trivial⟩⟩
  | .ite _ t e, sc, h1, h2, h =>
    ⟨h.1, captureRet_wf L rf rv hrf hrv t sc h1 h2 h.2.1,
      captureRet_wf L rf rv hrf hrv e sc h1 h2 h.2.2⟩
  | .while _ _ b, sc, h1, h2, h =>
    ⟨h.1, ⟨captureRet_wf L rf rv hrf hrv b sc h1 h2 h.2,
      ⟨⟨⟨hrf, h1⟩, trivial⟩, trivial, trivial⟩⟩⟩
  | .dec v _ b, sc, h1, h2, h =>
    ⟨h.1, h.2.1, captureRet_wf L rf rv hrf hrv b (v :: sc)
      (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) h.2.2⟩
  | .ret _, _, h1, h2, h => ⟨⟨hrv, h2, h⟩, ⟨hrf, h1, trivial⟩⟩

/-- Simulation relation between direct `Proc.exec` (`s`) and return-captured `captureRet rf rv`
(`t`): `t` never sets `t.ret`, and instead signals `s.ret = true` with `vars[rf] = 1` and
`vars[rv] = s.rv`. -/
structure CapRel (L : Layout) (rf rv : Nat) (s t : St) : Prop where
  hs : s.m.Shaped L
  ht : t.m.Shaped L
  mem : t.m.mem = s.m.mem
  clock : t.m.clock = s.m.clock
  ok : t.m.ok = s.m.ok
  vars : ∀ i, i ≠ rf → i ≠ rv → t.m.vars.getD i 0 = s.m.vars.getD i 0
  tret : t.ret = false
  ret_true : s.ret = true →
    t.m.vars.getD rf 0 = 1 ∧ t.m.vars.getD rv 0 = s.rv ∧ t.brk = false ∧ t.cnt = false
  ret_false : s.ret = false →
    t.m.vars.getD rf 0 = 0 ∧ t.brk = s.brk ∧ t.cnt = s.cnt

private theorem capRel_eval {L : Layout} {rf rv : Nat} {s t : St}
    (hrel : CapRel L rf rv s t) (e : FExp)
    (hf : e.usesVar rf = false) (hv : e.usesVar rv = false) :
    e.eval L t.m = e.eval L s.m :=
  FExp.eval_congr_vars L t.m s.m hrel.mem e fun i hi => by
    have h1 : i ≠ rf := by rintro rfl; rw [hf] at hi; cases hi
    have h2 : i ≠ rv := by rintro rfl; rw [hv] at hi; cases hi
    exact hrel.vars i h1 h2

private theorem capRel_run {L : Layout} {rf rv : Nat} {s t : St}
    (hrel : CapRel L rf rv s t) (hnr : s.ret = false) : t.run = s.run := by
  obtain ⟨_, hb, hc⟩ := hrel.ret_false hnr
  simp [St.run, hrel.tret, hnr, hb, hc]

private theorem capRel_refl {L : Layout} {rf rv : Nat} {s : St}
    (hs : s.m.Shaped L) (hnr : s.ret = false) (hrf : s.m.vars.getD rf 0 = 0) :
    CapRel L rf rv s s where
  hs := hs
  ht := hs
  mem := rfl
  clock := rfl
  ok := rfl
  vars _ _ _ := rfl
  tret := hnr
  ret_true h := absurd h (by simp [hnr])
  ret_false _ := ⟨hrf, rfl, rfl⟩

/-- `captureRet rf rv` simulates `exec` bit-for-bit on every `Stmt` (including `ite`, `while`,
`dec`, `brk`, `cont`, `ret`). -/
theorem captureRet_exec (L : Layout) (rf rv : Nat) (hne : rf ≠ rv)
    (hrf : rf < L.nvars) (hrv : rv < L.nvars) :
    ∀ (p : Stmt) (en : Bool) (s t : St),
      p.usesVar rf = false → p.usesVar rv = false →
      s.ret = false → CapRel L rf rv s t →
      CapRel L rf rv (exec L p en s) (exec L (captureRet rf rv p) en t) := by
  intro p
  induction p with
  | skip => intro en s t _ _ _ hrel; exact hrel
  | brk =>
    intro en s t _ _ hnr hrel
    have hrun := capRel_run hrel hnr
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    exact ⟨hrel.hs, hrel.ht, hrel.mem, hrel.clock, hrel.ok, hrel.vars, hrel.tret,
      fun h => absurd h (by simp [exec, hnr]),
      fun _ => ⟨hrf0, by simp [captureRet, exec, hrun, hb], hc⟩⟩
  | cont =>
    intro en s t _ _ hnr hrel
    have hrun := capRel_run hrel hnr
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    exact ⟨hrel.hs, hrel.ht, hrel.mem, hrel.clock, hrel.ok, hrel.vars, hrel.tret,
      fun h => absurd h (by simp [exec, hnr]),
      fun _ => ⟨hrf0, hb, by simp [captureRet, exec, hrun, hc]⟩⟩
  | tick =>
    intro en s t _ _ hnr hrel
    have hrun := capRel_run hrel hnr
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    exact ⟨hrel.hs, hrel.ht, hrel.mem,
      by simp [captureRet, exec, hrun, hrel.clock],
      by simp [captureRet, exec, hrun, hrel.ok, hrel.clock],
      hrel.vars, hrel.tret,
      fun h => absurd h (by simp [exec, hnr]),
      fun _ => ⟨hrf0, hb, hc⟩⟩
  | assign i e =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf hv
    have hrun := capRel_run hrel hnr
    have hev := capRel_eval hrel e hf.2 hv.2
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    refine ⟨exec_shaped L (.assign i e) en s hrel.hs,
      exec_shaped L (.assign i e) en t hrel.ht,
      hrel.mem, hrel.clock, by simp [captureRet, exec, hrun, hev, hrel.ok], ?_, hrel.tret,
      fun h => absurd h (by simp [exec, hnr]), fun _ => ⟨?_, hb, hc⟩⟩
    · intro j hj1 hj2
      simp only [captureRet, exec, hrun, hev]
      split
      · by_cases hji : j = i
        · subst hji
          by_cases hi : j < L.nvars
          · rw [getD_set_self _ _ _ (hrel.ht.1 ▸ hi), getD_set_self _ _ _ (hrel.hs.1 ▸ hi)]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel.ht.1]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel.hs.1]; omega)]
        · rw [getD_set_ne _ i j _ hji, getD_set_ne _ i j _ hji]
          exact hrel.vars j hj1 hj2
      · exact hrel.vars j hj1 hj2
    · simp only [captureRet, exec, hrun, hev]
      split
      · rw [getD_set_ne _ i rf _ (Ne.symm hf.1)]; exact hrf0
      · exact hrf0
  | store a v =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff] at hf hv
    have hrun := capRel_run hrel hnr
    have ha := capRel_eval hrel a hf.1 hv.1
    have hvv := capRel_eval hrel v hf.2 hv.2
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    exact ⟨exec_shaped L (.store a v) en s hrel.hs,
      exec_shaped L (.store a v) en t hrel.ht,
      by simp [captureRet, exec, hrun, ha, hvv, hrel.mem],
      hrel.clock, by simp [captureRet, exec, hrun, ha, hvv, hrel.ok, hrel.mem],
      hrel.vars, hrel.tret,
      fun h => absurd h (by simp [exec, hnr]),
      fun _ => ⟨hrf0, hb, hc⟩⟩
  | ret e =>
    intro en s t hf hv hnr hrel
    have hrun := capRel_run hrel hnr
    have hev := capRel_eval hrel e hf hv
    obtain ⟨hrf0, hb, hc⟩ := hrel.ret_false hnr
    cases hg : (en && s.run) with
    | false =>
      have hgt : (en && t.run) = false := hrun ▸ hg
      rw [exec_inert L (.ret e) en s hg, exec_inert L (captureRet rf rv (.ret e)) en t hgt]
      exact hrel
    | true =>
      have hgt : (en && t.run) = true := hrun ▸ hg
      have he1 : en = true := (Bool.and_eq_true _ _ |>.mp hg).1
      have hsrun : s.run = true := (Bool.and_eq_true _ _ |>.mp hg).2
      have htrun : t.run = true := hrun ▸ hsrun
      obtain ⟨_, hsbrk, hscnt⟩ := flags_of_run hsrun
      obtain ⟨_, htbrk, htcnt⟩ := flags_of_run htrun
      subst he1
      rw [exec_ret_run L e s hsrun]
      have hstep : exec L (captureRet rf rv (.ret e)) true t =
          { t with m := { t.m with
              vars := (t.m.vars.set rv (e.eval L s.m).1).set rf 1#64
              ok := t.m.ok && (e.eval L s.m).2 } } := by
        simp [captureRet, exec, St.run, hrel.tret, htbrk, htcnt, hev, FExp.eval]
      rw [hstep]
      have hsh1 : (t.m.vars.set rv (e.eval L s.m).1).length = L.nvars := by
        rw [List.length_set]; exact hrel.ht.1
      have hsh2 : ((t.m.vars.set rv (e.eval L s.m).1).set rf 1#64).length = L.nvars := by
        rw [List.length_set]; exact hsh1
      refine ⟨hrel.hs, ⟨hsh2, hrel.ht.2⟩, hrel.mem, hrel.clock, by simp [hrel.ok], ?_,
        hrel.tret, ?_, fun h => by cases h⟩
      · intro i h1 h2
        rw [getD_set_ne _ rf i _ h1, getD_set_ne _ rv i _ h2]
        exact hrel.vars i h1 h2
      · intro _
        refine ⟨getD_set_self _ rf 1#64 (hsh1 ▸ hrf), ?_, htbrk, htcnt⟩
        rw [getD_set_ne _ rf rv _ (Ne.symm hne)]
        exact getD_set_self _ rv _ (hrel.ht.1 ▸ hrv)
  | seq a b iha ihb =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff] at hf hv
    have h1 := iha en s t hf.1 hv.1 hnr hrel
    simp only [captureRet, exec]
    cases hr1 : (exec L a en s).ret with
    | true =>
      obtain ⟨hrf1, hrv1, htb1, htc1⟩ := h1.ret_true hr1
      have hsr : (exec L a en s).run = false := by simp [St.run, hr1]
      rw [exec_inert L b en _ (by simp [hsr])]
      have hcmp : (FExp.cmp .Equal (.var rf) (.const 0)).eval L (exec L (captureRet rf rv a) en t).m =
          (0#64, true) := by
        simp only [FExp.eval, ← List.getD_eq_getElem?_getD, hrf1, wordCmp, boolWord]; decide
      have hskip : exec L .skip (en && (exec L (captureRet rf rv a) en t).run && (0#64 == 0#64))
          (exec L (captureRet rf rv b) (en && (exec L (captureRet rf rv a) en t).run && (0#64 != 0#64))
            { (exec L (captureRet rf rv a) en t) with
              m := { (exec L (captureRet rf rv a) en t).m with
                ok := (exec L (captureRet rf rv a) en t).m.ok &&
                  (!(en && (exec L (captureRet rf rv a) en t).run) || true) } }) =
          exec L (captureRet rf rv a) en t := by
        have hfalse : (en && (exec L (captureRet rf rv a) en t).run && (0#64 != 0#64)) = false := by
          simp
        rw [exec, hfalse, exec_disabled]
        simp
      simpa only [hcmp] using hskip.symm ▸ h1
    | false =>
      obtain ⟨hrf0, htb, htc⟩ := h1.ret_false hr1
      have hcmp : (FExp.cmp .Equal (.var rf) (.const 0)).eval L (exec L (captureRet rf rv a) en t).m =
          (1#64, true) := by
        simp only [FExp.eval, ← List.getD_eq_getElem?_getD, hrf0, wordCmp, boolWord]; decide
      have h2 := ihb (en && (exec L (captureRet rf rv a) en t).run)
        (exec L a en s) (exec L (captureRet rf rv a) en t) hf.2 hv.2 hr1 h1
      have hrun1 : (exec L (captureRet rf rv a) en t).run = (exec L a en s).run :=
        capRel_run h1 hr1
      have hbe : exec L b (en && (exec L (captureRet rf rv a) en t).run) (exec L a en s) =
          exec L b en (exec L a en s) := by
        cases hgr : (en && (exec L a en s).run)
        · rw [hrun1, hgr, exec_disabled, exec_inert L b en _ hgr]
        · have he : en = true := (Bool.and_eq_true _ _ |>.mp hgr).1
          rw [hrun1, hgr, he]
      rw [hbe] at h2
      have hnz1 : (1#64 != 0) = true := by decide
      have hok1 : ({ (exec L (captureRet rf rv a) en t) with
            m := { (exec L (captureRet rf rv a) en t).m with
              ok := (exec L (captureRet rf rv a) en t).m.ok &&
                (!(en && (exec L (captureRet rf rv a) en t).run) || true) } } : St) =
          exec L (captureRet rf rv a) en t := by simp
      simp only [hcmp, hnz1, Bool.and_true, hok1]
      exact h2
  | ite c tbr ebr iht ihe =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff] at hf hv
    have hrun := capRel_run hrel hnr
    have hc := capRel_eval hrel c hf.1.1 hv.1.1
    obtain ⟨hrf0, htb, htc⟩ := hrel.ret_false hnr
    let s0 : St := { s with m := { s.m with ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) } }
    let t0 : St := { t with m := { t.m with ok := t.m.ok && (!(en && s.run) || (c.eval L s.m).2) } }
    have hrel0 : CapRel L rf rv s0 t0 :=
      ⟨hrel.hs, hrel.ht, hrel.mem, hrel.clock, by simp [s0, t0, hrel.ok],
        hrel.vars, hrel.tret, fun h => absurd h (by simp [s0, hnr]),
        fun _ => ⟨hrf0, htb, htc⟩⟩
    have h1 := iht (en && s.run && ((c.eval L s.m).1 != 0)) s0 t0 hf.1.2 hv.1.2 hnr hrel0
    have hiteS : exec L (.ite c tbr ebr) en s =
        exec L ebr (en && s.run && !(c.eval L s.m).1 != 0)
          (exec L tbr (en && s.run && ((c.eval L s.m).1 != 0)) s0) := by
      simp only [exec]; rfl
    have hiteT : exec L (captureRet rf rv (.ite c tbr ebr)) en t =
        exec L (captureRet rf rv ebr) (en && s.run && !(c.eval L s.m).1 != 0)
          (exec L (captureRet rf rv tbr) (en && s.run && ((c.eval L s.m).1 != 0)) t0) := by
      simp only [captureRet, exec, hrun, hc]; rfl
    rw [hiteS, hiteT]
    by_cases hcz : (c.eval L s.m).1 = 0
    · have hnz : ((c.eval L s.m).1 != 0) = false := by simpa using hcz
      simp only [hnz, Bool.not_false, Bool.and_false, Bool.and_true]
      rw [exec_disabled L tbr s0, exec_disabled L (captureRet rf rv tbr) t0]
      exact ihe (en && s.run) s0 t0 hf.2 hv.2 hnr hrel0
    · have hnz : ((c.eval L s.m).1 != 0) = true := by simpa using hcz
      simp only [hnz, Bool.not_true, Bool.and_false, Bool.and_true] at h1 ⊢
      rw [exec_disabled L ebr, exec_disabled L (captureRet rf rv ebr)]
      exact h1
  | «while» n c b ihb =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff] at hf hv
    show CapRel L rf rv
      (loop L c (exec L b) n en s)
      (loop L c (exec L (.seq (captureRet rf rv b)
        (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip))) n en t)
    induction n generalizing en s t with
    | zero =>
      have hrun := capRel_run hrel hnr
      have hc := capRel_eval hrel c hf.1 hv.1
      obtain ⟨hrf0, htb, htc⟩ := hrel.ret_false hnr
      exact ⟨hrel.hs, hrel.ht, hrel.mem, hrel.clock, by simp [loop, hrun, hc, hrel.ok],
        hrel.vars, hrel.tret, fun h => absurd h (by simp [loop, hnr]),
        fun _ => ⟨hrf0, htb, htc⟩⟩
    | succ n ih =>
      have hrun := capRel_run hrel hnr
      have hc := capRel_eval hrel c hf.1 hv.1
      obtain ⟨hrf0, htb, htc⟩ := hrel.ret_false hnr
      let live : Bool := en && s.run && ((c.eval L s.m).1 != 0)
      let s1 : St := { s with m := { s.m with
        ok := s.m.ok && (!(en && s.run) || (c.eval L s.m).2) && (!live || s.m.clock != 0)
        clock := if live then s.m.clock - 1 else s.m.clock } }
      let t1 : St := { t with m := { t.m with
        ok := t.m.ok && (!(en && s.run) || (c.eval L s.m).2) && (!live || t.m.clock != 0)
        clock := if live then t.m.clock - 1 else t.m.clock } }
      have hrel1 : CapRel L rf rv s1 t1 :=
        ⟨hrel.hs, hrel.ht, hrel.mem,
          by simp [s1, t1, hrel.clock],
          by simp [s1, t1, hrel.ok, hrel.clock],
          hrel.vars, hrel.tret, fun h => absurd h (by simp [s1, hnr]),
          fun _ => ⟨hrf0, htb, htc⟩⟩
      have hrel2 := ihb live s1 t1 hf.2 hv.2 hnr hrel1
      have hloopS : loop L c (exec L b) (n + 1) en s =
          loop L c (exec L b) n (live && !(exec L b live s1).brk)
            { exec L b live s1 with
              cnt := (exec L b live s1).cnt && !live
              brk := (exec L b live s1).brk && !live } := rfl
      have hloopT : loop L c (exec L (.seq (captureRet rf rv b)
          (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip))) (n + 1) en t =
          loop L c (exec L (.seq (captureRet rf rv b)
            (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip))) n
            (live && !(exec L (.seq (captureRet rf rv b)
              (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) live t1).brk)
            { exec L (.seq (captureRet rf rv b)
                (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) live t1 with
              cnt := (exec L (.seq (captureRet rf rv b)
                (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) live t1).cnt && !live
              brk := (exec L (.seq (captureRet rf rv b)
                (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) live t1).brk && !live } := by
        simp only [loop, hrun, hc]
        rfl
      rw [hloopS, hloopT]
      cases hlv : live with
      | false =>
        have hsb : exec L b false s1 = s1 := exec_disabled L b s1
        have htb' : exec L (.seq (captureRet rf rv b)
            (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) false t1 = t1 :=
          exec_disabled L _ t1
        rw [hsb, htb']
        simp only [Bool.not_false, Bool.and_true, Bool.false_and]
        rw [loop_inert L c (exec L b) (exec_disabled L b) n false _ (Bool.false_and _),
          loop_inert L c _ (exec_disabled L _) n false _ (Bool.false_and _)]
        exact hrel1
      | true =>
        rw [hlv] at hrel2
        cases hr2 : (exec L b true s1).ret with
        | true =>
          obtain ⟨hrf1, hrv1, ht2b, ht2c⟩ := hrel2.ret_true hr2
          have ht2run : (exec L (captureRet rf rv b) true t1).run = true := by
            simp [St.run, hrel2.tret, ht2b, ht2c]
          have hcmp : (FExp.cmp .NotEqual (.var rf) (.const 0)).eval L
              (exec L (captureRet rf rv b) true t1).m = (1#64, true) := by
            simp only [FExp.eval, ← List.getD_eq_getElem?_getD, hrf1, wordCmp, boolWord]; decide
          have hstep : exec L (.seq (captureRet rf rv b)
              (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) true t1 =
              { exec L (captureRet rf rv b) true t1 with brk := true } := by
            rw [exec, exec_ite_nonzero L _ _ _ _ ht2run (by rw [hcmp]; decide)]
            have hgd : guardSt L (.cmp .NotEqual (.var rf) (.const 0)) (exec L (captureRet rf rv b) true t1) =
                exec L (captureRet rf rv b) true t1 := by simp [guardSt, FExp.eval]
            rw [hgd, exec_brk_run L _ ht2run]
          rw [hstep]
          simp only [Bool.not_true, Bool.and_false]
          have hs3run : ({ exec L b true s1 with cnt := false, brk := false } : St).run = false := by
            simp [St.run, hr2]
          rw [loop_inert L c (exec L b) (exec_disabled L b) n _ _ (by simp [hs3run]),
            loop_inert L c _ (exec_disabled L _) n false _ (Bool.false_and _)]
          exact ⟨hrel2.hs, hrel2.ht, hrel2.mem, hrel2.clock, hrel2.ok, hrel2.vars, hrel2.tret,
            fun _ => ⟨hrf1, hrv1, rfl, rfl⟩, fun h => absurd h (by simp [hr2])⟩
        | false =>
          obtain ⟨hrf20, ht2b, ht2c⟩ := hrel2.ret_false hr2
          have hcmp : (FExp.cmp .NotEqual (.var rf) (.const 0)).eval L
              (exec L (captureRet rf rv b) true t1).m = (0#64, true) := by
            simp only [FExp.eval, ← List.getD_eq_getElem?_getD, hrf20, wordCmp, boolWord]; decide
          have hstep : exec L (.seq (captureRet rf rv b)
              (.ite (.cmp .NotEqual (.var rf) (.const 0)) .brk .skip)) true t1 =
              exec L (captureRet rf rv b) true t1 := by
            rw [exec]
            cases ht2r : (exec L (captureRet rf rv b) true t1).run with
            | false => exact exec_inert L _ true _ (by simp [ht2r])
            | true =>
              rw [exec_ite_zero L _ _ _ _ ht2r (by rw [hcmp]; rfl)]
              simp [guardSt, exec, FExp.eval]
          rw [hstep]
          simp only [Bool.not_true, Bool.and_false, ht2b]
          exact ih _ _ _ hr2
            ⟨hrel2.hs, hrel2.ht, hrel2.mem, hrel2.clock, hrel2.ok, hrel2.vars, hrel2.tret,
              fun h => absurd h (by simp [hr2]), fun _ => ⟨hrf20, rfl, rfl⟩⟩
  | dec v e b ihb =>
    intro en s t hf hv hnr hrel
    simp only [Stmt.usesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf hv
    have hrun := capRel_run hrel hnr
    have he := capRel_eval hrel e hf.1.2 hv.1.2
    obtain ⟨hrf0, htb, htc⟩ := hrel.ret_false hnr
    let s1 : St := { s with m := { s.m with
      vars := if en && s.run then s.m.vars.set v (e.eval L s.m).1 else s.m.vars
      ok := s.m.ok && (!(en && s.run) || (e.eval L s.m).2) } }
    let t1 : St := { t with m := { t.m with
      vars := if en && s.run then t.m.vars.set v (e.eval L s.m).1 else t.m.vars
      ok := t.m.ok && (!(en && s.run) || (e.eval L s.m).2) } }
    have hs1 : s1.m.Shaped L := ⟨by simp only [s1]; split <;> simp [hrel.hs.1], hrel.hs.2⟩
    have ht1 : t1.m.Shaped L := ⟨by simp only [t1]; split <;> simp [hrel.ht.1], hrel.ht.2⟩
    have hrel1 : CapRel L rf rv s1 t1 := by
      refine ⟨hs1, ht1, hrel.mem, hrel.clock, by simp [s1, t1, hrel.ok], ?_, hrel.tret,
        fun h => absurd h (by simp [s1, hnr]), fun _ => ⟨?_, htb, htc⟩⟩
      · intro j hj1 hj2
        simp only [s1, t1]
        split
        · by_cases hjv : j = v
          · subst hjv
            by_cases hvlt : j < L.nvars
            · rw [getD_set_self _ _ _ (hrel.ht.1 ▸ hvlt), getD_set_self _ _ _ (hrel.hs.1 ▸ hvlt)]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel.ht.1]; omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel.hs.1]; omega)]
          · rw [getD_set_ne _ v j _ hjv, getD_set_ne _ v j _ hjv]
            exact hrel.vars j hj1 hj2
        · exact hrel.vars j hj1 hj2
      · simp only [t1]
        split
        · rw [getD_set_ne _ v rf _ (Ne.symm hf.1.1)]; exact hrf0
        · exact hrf0
    have hrel2 := ihb (en && s.run) s1 t1 hf.2 hv.2 hnr hrel1
    have hdecS : exec L (.dec v e b) en s =
        { exec L b (en && s.run) s1 with
          m := { (exec L b (en && s.run) s1).m with
            vars := (exec L b (en && s.run) s1).m.vars.set v (s.m.vars[v]?.getD 0) } } := rfl
    have hdecT : exec L (captureRet rf rv (.dec v e b)) en t =
        { exec L (captureRet rf rv b) (en && s.run) t1 with
          m := { (exec L (captureRet rf rv b) (en && s.run) t1).m with
            vars := (exec L (captureRet rf rv b) (en && s.run) t1).m.vars.set v (t.m.vars[v]?.getD 0) } } := by
      simp only [captureRet, exec, hrun, he]
      rfl
    rw [hdecS, hdecT]
    refine ⟨⟨by rw [List.length_set]; exact hrel2.hs.1, hrel2.hs.2⟩,
      ⟨by rw [List.length_set]; exact hrel2.ht.1, hrel2.ht.2⟩,
      hrel2.mem, hrel2.clock, hrel2.ok, ?_, hrel2.tret, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjv : j = v
      · subst hjv
        by_cases hvlt : j < L.nvars
        · rw [getD_set_self _ _ _ (hrel2.ht.1 ▸ hvlt), getD_set_self _ _ _ (hrel2.hs.1 ▸ hvlt)]
          simpa [List.getD_eq_getElem?_getD] using hrel.vars j hj1 hj2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel2.ht.1]; omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hrel2.hs.1]; omega)]
      · rw [getD_set_ne _ v j _ hjv, getD_set_ne _ v j _ hjv]
        exact hrel2.vars j hj1 hj2
    · intro hsr2
      obtain ⟨hrf1, hrv1, ht2b, ht2c⟩ := hrel2.ret_true hsr2
      exact ⟨by rw [getD_set_ne _ v rf _ (Ne.symm hf.1.1)]; exact hrf1,
        by rw [getD_set_ne _ v rv _ (Ne.symm hv.1.1)]; exact hrv1, ht2b, ht2c⟩
    · intro hsr2
      obtain ⟨hrf20, ht2b, ht2c⟩ := hrel2.ret_false hsr2
      exact ⟨by rw [getD_set_ne _ v rf _ (Ne.symm hf.1.1)]; exact hrf20, ht2b, ht2c⟩

/-! ## Nested `Dec` binding helpers for arguments and parameters -/

/-- Bind `(v_i, e_i)` sequentially via nested `.dec`, running `body` and restoring all `v_i`. -/
def bindDecs : List (Nat × FExp) → Stmt → Stmt
  | [], body => body
  | (v, e) :: rest, body => .dec v e (bindDecs rest body)

theorem bindDecs_boundsWord : ∀ (bs : List (Nat × FExp)) (body : Stmt),
    body.BoundsWord → (bindDecs bs body).BoundsWord
  | [], _, h => h
  | _ :: rest, body, h => bindDecs_boundsWord rest body h

theorem bindDecs_inLayout (L : Layout) : ∀ (bs : List (Nat × FExp)) (body : Stmt),
    (bindDecs bs body).InLayout L → body.InLayout L
  | [], _, h => h
  | _ :: rest, body, h => bindDecs_inLayout L rest body h.2.2

/-- General `bindDecs` step: binds `ts` to `es`, where every `e ∈ es` agrees between `s` and `sOrig`,
and no `t ∈ ts` is used by any `e ∈ es`. We can enter from either direction: the block
was accepted, or the input is live and the original argument list evaluated. -/
private theorem bindDecs_args_aux (L : Layout) (scope : List Nat) (sOrig : St) (cs : CrepState)
    (hrelOrig : Rel L scope sOrig cs) :
    ∀ (ts : List Nat) (es : List FExp) (body : Stmt) (s : St),
      ts.length = es.length → ts.Nodup →
      (∀ t ∈ ts, t < L.nvars) →
      (∀ t ∈ ts, ∀ e ∈ es, e.usesVar t = false) →
      (∀ e ∈ es, expWF L scope e) →
      (∀ e ∈ es, e.eval L s.m = e.eval L sOrig.m) →
      s.m.Shaped L → s.run = true →
      ((exec L (bindDecs (ts.zip es) body) true s).m.ok = true ∨
        s.m.ok = true ∧ (Crep.evalList cs (es.map FExp.toCrep)).isSome = true) →
      ∃ (vs : List Word) (sMid : St),
        vs.length = ts.length ∧
        Crep.evalList cs (es.map FExp.toCrep) = some (vs.map WordLab.Word) ∧
        sMid.m.Shaped L ∧ sMid.run = true ∧ sMid.m.ok = true ∧
        sMid.m.mem = s.m.mem ∧ sMid.m.clock = s.m.clock ∧
        (∀ k (hk : k < ts.length), sMid.m.vars.getD ts[k] 0 = vs.getD k 0) ∧
        (∀ i, i ∉ ts → sMid.m.vars.getD i 0 = s.m.vars.getD i 0) ∧
        (exec L (bindDecs (ts.zip es) body) true s).m.mem = (exec L body true sMid).m.mem ∧
        (exec L (bindDecs (ts.zip es) body) true s).m.clock = (exec L body true sMid).m.clock ∧
        (exec L (bindDecs (ts.zip es) body) true s).m.ok = (exec L body true sMid).m.ok ∧
        (exec L (bindDecs (ts.zip es) body) true s).ret = (exec L body true sMid).ret ∧
        (exec L (bindDecs (ts.zip es) body) true s).rv = (exec L body true sMid).rv ∧
        (exec L (bindDecs (ts.zip es) body) true s).brk = (exec L body true sMid).brk ∧
        (exec L (bindDecs (ts.zip es) body) true s).cnt = (exec L body true sMid).cnt ∧
        (∀ i, (exec L (bindDecs (ts.zip es) body) true s).m.vars.getD i 0 =
          if i ∈ ts then s.m.vars.getD i 0 else (exec L body true sMid).m.vars.getD i 0) := by
  intro ts
  induction ts with
  | nil =>
    intro es body s hlen _ _ _ _ _ hs hrun hok
    cases es with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨[], s, rfl, by simp [Crep.evalList], hs, hrun,
        hok.elim (exec_ok_mono L body true s) And.left, rfl, rfl,
        fun k hk => by simp at hk, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i => by simp [bindDecs]⟩
  | cons t ts ih =>
    intro es body s hlen hnd hlt hdisj hwf heq hs hrun hok
    cases es with
    | nil => simp at hlen
    | cons e es =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, bindDecs] at hok ⊢
      rw [exec_dec_run L t e _ s hrun] at hok ⊢
      have he0 : e.eval L s.m = e.eval L sOrig.m := heq e List.mem_cons_self
      have hok1 : s.m.ok = true ∧ (e.eval L s.m).2 = true := by
        rcases hok with hb | ⟨hsok, heval⟩
        · exact Bool.and_eq_true _ _ |>.mp
            (exec_ok_mono L (bindDecs (ts.zip es) body) true (decIn L t e s) hb)
        · refine ⟨hsok, ?_⟩
          rw [he0]
          apply Classical.byContradiction
          intro hn
          simp [Crep.evalList, eval_undefined hrelOrig e (hwf e List.mem_cons_self)
            (by simpa using hn)] at heval
      have hed : (e.eval L sOrig.m).2 = true := he0 ▸ hok1.2
      have heval_e : Crep.eval cs e.toCrep = some (.Word (e.eval L s.m).1) := by
        rw [he0]; exact eval_defined hrelOrig e (hwf e List.mem_cons_self) hed
      let s1 : St := { s with m := { s.m with
        vars := s.m.vars.set t (e.eval L s.m).1
        ok := s.m.ok && (e.eval L s.m).2 } }
      have hs1 : s1.m.Shaped L := ⟨by simp [s1, hs.1], hs.2⟩
      have heq1 : ∀ e' ∈ es, e'.eval L s1.m = e'.eval L sOrig.m := fun e' he' => by
        rw [← heq e' (List.mem_cons_of_mem _ he')]
        exact FExp.eval_congr_vars L s1.m s.m rfl e' fun i hi => by
          have hit : i ≠ t := by
            rintro rfl
            have := hdisj i List.mem_cons_self e' (List.mem_cons_of_mem _ he')
            rw [this] at hi; cases hi
          exact getD_set_ne s.m.vars t i _ hit
      obtain ⟨vs, sMid, hvlen, hlist, hsMid, hMidRun, hMidOk, hMidMem, hMidClk,
        hMidTs, hMidOut, hMem, hClk, hOk, hRet, hRv, hBrk, hCnt, hVars⟩ :=
        ih es body s1 (by simpa using hlen) hnd.2
          (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
          (fun x hx e' he' => hdisj x (List.mem_cons_of_mem _ hx) e' (List.mem_cons_of_mem _ he'))
          (fun e' he' => hwf e' (List.mem_cons_of_mem _ he'))
          heq1 hs1 hrun (by
            rcases hok with hb | ⟨_, heval⟩
            · exact .inl hb
            · refine .inr ⟨by simp [s1, hok1], ?_⟩
              cases htail : Crep.evalList cs (es.map FExp.toCrep) <;>
                simp [Crep.evalList, heval_e, htail] at heval ⊢)
      refine ⟨(e.eval L s.m).1 :: vs, sMid, by simp [hvlen], ?_,
        hsMid, hMidRun, hMidOk, hMidMem, hMidClk, ?_, ?_,
        hMem, hClk, hOk, hRet, hRv, hBrk, hCnt, ?_⟩
      · simp only [List.map_cons]
        rw [Crep.evalList]
        simp [heval_e, hlist]
      · intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getD_cons_zero]
          rw [hMidOut t hnd.1]
          exact getD_set_self s.m.vars t _ (hs.1 ▸ hlt t List.mem_cons_self)
        | succ k =>
          simpa [List.getElem_cons_succ, List.getD_cons_succ] using hMidTs k (by simp at hk; omega)
      · intro i hi
        simp only [List.mem_cons, not_or] at hi
        rw [hMidOut i hi.2]
        exact getD_set_ne s.m.vars t i _ hi.1
      · intro i
        have hlenOut : (exec L (bindDecs (ts.zip es) body) true s1).m.vars.length = L.nvars :=
          (exec_shaped L _ true s1 hs1).1
        by_cases hit : i = t
        · subst hit
          simp only [List.mem_cons, true_or, ↓reduceIte, decOut, decIn]
          rw [getD_set_self _ i _ (hlenOut ▸ hlt i List.mem_cons_self)]
        · simp only [List.mem_cons, hit, false_or, decOut, decIn]
          rw [getD_set_ne _ t i _ hit, hVars i]
          split
          · exact getD_set_ne s.m.vars t i _ hit
          · rfl

/-- Bind callee parameter slots `ps` to temp slots `ts` (already holding `vs`), running `body`
and restoring `ps`. -/
private theorem bindDecs_params_aux (L : Layout) :
    ∀ (ps ts : List Nat) (vs : List Word) (body : Stmt) (s : St),
      ps.length = ts.length → vs.length = ts.length → ps.Nodup →
      (∀ p ∈ ps, p < L.nvars) →
      (∀ p ∈ ps, p ∉ ts) →
      (∀ k (hk : k < ts.length), s.m.vars.getD ts[k] 0 = vs.getD k 0) →
      s.m.Shaped L → s.run = true →
      ∃ sCallee : St,
        sCallee.m.Shaped L ∧ sCallee.run = true ∧ sCallee.m.ok = s.m.ok ∧
        sCallee.m.mem = s.m.mem ∧ sCallee.m.clock = s.m.clock ∧
        (∀ k (hk : k < ps.length), sCallee.m.vars.getD ps[k] 0 = vs.getD k 0) ∧
        (∀ i, i ∉ ps → sCallee.m.vars.getD i 0 = s.m.vars.getD i 0) ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).m.mem = (exec L body true sCallee).m.mem ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).m.clock = (exec L body true sCallee).m.clock ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).m.ok = (exec L body true sCallee).m.ok ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).ret = (exec L body true sCallee).ret ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).rv = (exec L body true sCallee).rv ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).brk = (exec L body true sCallee).brk ∧
        (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).cnt = (exec L body true sCallee).cnt ∧
        (∀ i, (exec L (bindDecs (ps.zip (ts.map .var)) body) true s).m.vars.getD i 0 =
          if i ∈ ps then s.m.vars.getD i 0 else (exec L body true sCallee).m.vars.getD i 0) := by
  intro ps
  induction ps with
  | nil =>
    intro ts vs body s hlen hvlen _ _ _ _ hs hrun
    cases ts with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨s, hs, hrun, rfl, rfl, rfl, fun k hk => by simp at hk, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i => by simp [bindDecs]⟩
  | cons p ps ih =>
    intro ts vs body s hlen hvlen hnd hlt hdisj hts hs hrun
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      cases vs with
      | nil => simp at hvlen
      | cons v vs =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.zip_cons_cons, bindDecs]
        rw [exec_dec_run L p (.var t) _ s hrun]
        have hv0 : s.m.vars.getD t 0 = v := by
          have := hts 0 (by simp)
          simpa only [List.getElem_cons_zero, List.getD_cons_zero] using this
        let s1 : St := { s with m := { s.m with vars := s.m.vars.set p v } }
        have hs1 : s1.m.Shaped L := ⟨by simp [s1, hs.1], hs.2⟩
        have hts1 : ∀ k (hk : k < ts.length), s1.m.vars.getD ts[k] 0 = vs.getD k 0 := by
          intro k hk
          have hne : ts[k] ≠ p := fun h => hdisj p List.mem_cons_self (h ▸ List.mem_cons_of_mem _ (List.getElem_mem hk))
          rw [getD_set_ne s.m.vars p ts[k] v hne]
          have := hts (k + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ, List.getD_cons_succ] using this
        obtain ⟨sCallee, hsC, hCRun, hCOk, hCMem, hCClk, hCPs, hCOut,
          hMem, hClk, hOk, hRet, hRv, hBrk, hCnt, hVars⟩ :=
          ih ts vs body s1 (by simpa using hlen) (by simpa using hvlen) hnd.2
            (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
            (fun q hq hmem => hdisj q (List.mem_cons_of_mem _ hq) (List.mem_cons_of_mem _ hmem))
            hts1 hs1 hrun
        have heq1 : decIn L p (.var t) s = s1 := by
          simp only [decIn, s1, FExp.eval, hv0, Bool.and_true]
        rw [heq1]
        refine ⟨sCallee, hsC, hCRun, hCOk, hCMem, hCClk, ?_, ?_,
          hMem, hClk, hOk, hRet, hRv, hBrk, hCnt, ?_⟩
        · intro k hk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            rw [hCOut p hnd.1]
            exact getD_set_self s.m.vars p v (hs.1 ▸ hlt p List.mem_cons_self)
          | succ k =>
            have := hCPs k (by simp at hk; omega)
            simpa only [List.getElem_cons_succ, List.getD_cons_succ] using this
        · intro i hi
          simp only [List.mem_cons, not_or] at hi
          rw [hCOut i hi.2]
          exact getD_set_ne s.m.vars p i v hi.1
        · intro i
          have hlenOut : (exec L (bindDecs (ps.zip (ts.map .var)) body) true s1).m.vars.length = L.nvars :=
            (exec_shaped L _ true s1 hs1).1
          by_cases hip : i = p
          · subst hip
            simp only [List.mem_cons, true_or, ↓reduceIte, decOut]
            rw [getD_set_self _ i _ (hlenOut ▸ hlt i List.mem_cons_self)]
          · simp only [List.mem_cons, hip, false_or, decOut]
            rw [getD_set_ne _ p i _ hip, hVars i]
            split
            · exact getD_set_ne s.m.vars p i v hip
            · rfl

/-! ## Bounded acyclic call inliner -/

/-- Convert a list of crepLang expressions to `FExp`s. -/
def ofCrepExps : List Crep.Exp → Option (List FExp)
  | [] => some []
  | e :: es => do
    let e' ← FExp.ofCrep e
    let es' ← ofCrepExps es
    some (e' :: es')

theorem toCrep_ofCrepExps : ∀ (es : List Crep.Exp) (fs : List FExp),
    ofCrepExps es = some fs → fs.map FExp.toCrep = es
  | [], fs, h => by simp [ofCrepExps] at h; subst h; rfl
  | e :: es, fs, h => by
    simp only [ofCrepExps, Option.bind_eq_bind] at h
    cases he : FExp.ofCrep e with
    | none => simp [he] at h
    | some e' =>
      simp only [he, Option.bind_some] at h
      cases hes : ofCrepExps es with
      | none => simp [hes] at h
      | some es' =>
        simp only [hes, Option.bind_some, Option.some.injEq] at h
        subst h
        simp [FExp.toCrep_ofCrep e e' he, toCrep_ofCrepExps es es' hes]

private abbrev Scope := Std.HashSet Nat

private def expScoped (sc : Scope) : FExp → Bool
  | .const _ => true
  | .var i => sc.contains i
  | .load a | .shift _ a _ => expScoped sc a
  | .op _ a b | .mul a b | .cmp _ a b => expScoped sc a && expScoped sc b

private def stmtScoped (sc : Scope) : Stmt → Bool
  | .skip | .brk | .cont | .tick => true
  | .assign i e => sc.contains i && expScoped sc e
  | .store a v => expScoped sc a && expScoped sc v
  | .seq a b => stmtScoped sc a && stmtScoped sc b
  | .ite c t e => expScoped sc c && stmtScoped sc t && stmtScoped sc e
  | .while _ c b => expScoped sc c && stmtScoped sc b
  | .dec v e b => expScoped sc e && stmtScoped (sc.insert v) b
  | .ret e => expScoped sc e

private theorem expScoped_eq (s : Scope) (sc : List Nat)
    (hs : ∀ x, s.contains x = sc.contains x) (e : FExp) :
    expScoped s e = expInScope sc e := by
  induction e <;> simp_all [expScoped, expInScope]

private theorem stmtScoped_eq (s : Scope) (sc : List Nat)
    (hs : ∀ x, s.contains x = sc.contains x) (p : Stmt) :
    stmtScoped s p = stmtInScope sc p := by
  induction p generalizing s sc with
  | dec v e b ih =>
    rw [stmtScoped, stmtInScope, expScoped_eq s sc hs, ih _ (v :: sc)]
    intro x
    rw [Std.HashSet.contains_insert, hs, List.contains_cons, BEq.comm (a := v) (b := x)]
  | seq a b ha hb => rw [stmtScoped, stmtInScope, ha s sc hs, hb s sc hs]
  | ite c a b ha hb =>
    rw [stmtScoped, stmtInScope, expScoped_eq s sc hs, ha s sc hs, hb s sc hs]
  | «while» n c b hb => rw [stmtScoped, stmtInScope, expScoped_eq s sc hs, hb s sc hs]
  | _ => simp only [stmtScoped, stmtInScope, expScoped_eq s sc hs, hs]

def stmtInScopeFast (sc : List Nat) := stmtScoped (.ofList sc)

@[csimp] theorem stmtInScope_eq_fast : stmtInScope = stmtInScopeFast := by
  funext sc p
  exact (stmtScoped_eq _ sc (fun _ => Std.HashSet.contains_ofList) p).symm

/-- Test each variable occurrence against the set of temporary slots once. -/
private def avoids (temps : Scope) : FExp → Bool
  | .const _ => true
  | .var i => !temps.contains i
  | .load a | .shift _ a _ => avoids temps a
  | .op _ a b | .mul a b | .cmp _ a b => avoids temps a && avoids temps b

private theorem avoids_iff (ts : List Nat) (e : FExp) :
    avoids (.ofList ts) e = true ↔ ∀ t ∈ ts, e.usesVar t = false := by
  induction e <;> simp_all [avoids, FExp.usesVar, Std.HashSet.contains_ofList] <;> grind

private def freshArgs (ts : List Nat) (args : List FExp) :=
  ts.all (fun t => args.all (fun e => !e.usesVar t))

private def freshArgsFast (ts : List Nat) (args : List FExp) := args.all (avoids (.ofList ts))

@[csimp] private theorem freshArgs_eq_fast : freshArgs = freshArgsFast := by
  funext ts args
  rw [Bool.eq_iff_iff]
  simp only [freshArgs, freshArgsFast, List.all_eq_true, avoids_iff, Bool.not_eq_true']
  exact ⟨fun h e he t ht => h t ht e he, fun h t ht e he => h e he t ht⟩

private def freshParams (ts ps : List Nat) := ps.all (fun p => !ts.contains p)

private def freshParamsFast (ts ps : List Nat) :=
  let temps := Std.HashSet.ofList ts
  ps.all (fun p => !temps.contains p)

@[csimp] private theorem freshParams_eq_fast : freshParams = freshParamsFast := by
  funext ts ps
  simp [freshParams, freshParamsFast, Std.HashSet.contains_ofList]

private def uniqueParams (ps : List Nat) := allDistinct ps

private def paramSet (xs : List Nat) : Scope × Bool :=
  xs.foldr (fun x s =>
    let r := s.1.containsThenInsert x
    (r.2, !r.1 && s.2)) (∅, true)

private theorem paramSet_eq (xs : List Nat) :
    (∀ x, (paramSet xs).1.contains x = xs.contains x) ∧ (paramSet xs).2 = allDistinct xs := by
  induction xs with
  | nil => simp [paramSet, allDistinct]
  | cons x xs ih =>
    rw [paramSet, List.foldr_cons, ← paramSet.eq_def xs]
    simp only [Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]
    constructor
    · intro y
      rw [Std.HashSet.contains_insert, ih.1, List.contains_cons, BEq.comm (a := x) (b := y)]
    · simp only [ih.1, ih.2, allDistinct, List.contains_eq_any_beq]

private def uniqueParamsFast (ps : List Nat) := (paramSet ps).2

@[csimp] private theorem uniqueParams_eq_fast : uniqueParams = uniqueParamsFast := by
  funext ps
  exact (paramSet_eq ps).2.symm

#assert_std_axioms stmtInScope_eq_fast freshArgs_eq_fast freshParams_eq_fast uniqueParams_eq_fast

private def inlineWith (findFn : Name → Option Crep.Function) :
    Nat → Nat → Nat → Crep.Prog → Option Stmt
  | _, _, _, .Skip => some .skip
  | _, _, _, .Assign i e => (FExp.ofCrep e).map (.assign i)
  | _, _, _, .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v')
    | _, _ => none
  | fuel, fresh, bound, .Seq a b =>
    match inlineWith findFn fuel fresh bound a, inlineWith findFn fuel fresh bound b with
    | some a', some b' => some (.seq a' b')
    | _, _ => none
  | fuel, fresh, bound, .If c t e =>
    match FExp.ofCrep c, inlineWith findFn fuel fresh bound t, inlineWith findFn fuel fresh bound e with
    | some c', some t', some e' => some (.ite c' t' e')
    | _, _, _ => none
  | fuel, fresh, bound, .While c b =>
    match FExp.ofCrep c, inlineWith findFn fuel fresh bound b with
    | some c', some b' => some (.while bound c' b')
    | _, _ => none
  | fuel, fresh, bound, .Dec v e b =>
    match FExp.ofCrep e, inlineWith findFn fuel fresh bound b with
    | some e', some b' => some (.dec v e' b')
    | _, _ => none
  | _, _, _, .Return e => (FExp.ofCrep e).map .ret
  | _, _, _, .Break => some .brk
  | _, _, _, .Continue => some .cont
  | _, _, _, .Tick => some .tick
  | 0, _, _, .Call _ _ _ => none
  | fuel + 1, fresh, bound, .Call none f args =>
    match ofCrepExps args, findFn f with
    | some args', some fn =>
      let temps := genList fresh args'.length
      if uniqueParams fn.params && (fn.params.length == args'.length) &&
         freshParams temps fn.params &&
         freshArgs temps args' then
        match inlineWith findFn fuel (fresh + args'.length) bound fn.body with
        | some cb =>
          if !cb.brks && stmtInScope fn.params cb then
            some (bindDecs (temps.zip args')
              (.seq .tick
                (bindDecs (fn.params.zip (temps.map .var))
                  (.seq cb (.while 0 (.const 1) .skip)))))
          else none
        | none => none
      else none
    | _, _ => none
  | fuel + 1, fresh, bound, .Call (some (rt, cont, none)) f args =>
    match ofCrepExps args, findFn f with
    | some args', some fn =>
      let rf := fresh
      let rv := fresh + 1
      let temps := genList (fresh + 2) args'.length
      let targetOk := rt.elim true (fun target => target != rf && target != rv && !temps.contains target)
      if uniqueParams fn.params && (fn.params.length == args'.length) &&
         targetOk &&
         !fn.params.contains rf && !fn.params.contains rv &&
         freshParams temps fn.params &&
         args'.all (fun e => !e.usesVar rf && !e.usesVar rv) &&
         freshArgs temps args' then
        match inlineWith findFn fuel (fresh + 2 + args'.length) bound fn.body,
              inlineWith findFn (fuel + 1) fresh bound cont with
        | some cb, some cont' =>
          if !cb.brks && !cb.usesVar rf && !cb.usesVar rv && stmtInScope fn.params cb then
            let callCore :=
              bindDecs (temps.zip args')
                (.seq .tick
                  (bindDecs (fn.params.zip (temps.map .var))
                    (.seq (captureRet rf rv cb)
                      (.ite (.cmp .Equal (.var rf) (.const 0))
                        (.while 0 (.const 1) .skip) .skip))))
            let assignRet := match rt with
              | none => .skip
              | some target => .assign target (.var rv)
            some (.seq (.dec rf (.const 0) (.dec rv (.const 0) (.seq callCore assignRet))) cont')
          else none
        | _, _ => none
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- Bounded acyclic call inliner from crepLang into call-free `Proc.Stmt`.

* `fuel`: maximum call-graph depth (decremented on each callee entry; rejects cycles).
* `fresh`: base slot index for fresh `(rf, rv, temps)` per call site.
* `bound`: loop unrolling bound. -/
def inlineCalls (code : List (Name × Crep.Function)) : Nat → Nat → Nat → Crep.Prog → Option Stmt :=
  inlineWith (fun f => lookup f code)

/-- Insert from the right so that shadowed entries never replace the first
binding. Every recursive call and continuation shares the same index. -/
private def functionIndex (code : List (Name × Crep.Function)) : Std.HashMap Name Crep.Function :=
  code.foldr (fun kv m => m.insert kv.1 kv.2) ∅

private theorem functionIndex_eq (code : List (Name × Crep.Function)) (f : Name) :
    (functionIndex code)[f]? = lookup f code := by
  induction code with
  | nil => simp [functionIndex, lookup]
  | cons kv code ih =>
    obtain ⟨n, fn⟩ := kv
    rw [functionIndex, List.foldr_cons, ← functionIndex.eq_def code]
    simp [Std.HashMap.getElem?_insert, ih, lookup, BEq.comm]

def inlineCallsFast (code : List (Name × Crep.Function)) :=
  let functions := functionIndex code
  inlineWith (fun f => functions[f]?)

@[csimp] theorem inlineCalls_eq_fast : inlineCalls = inlineCallsFast := by
  funext code
  simp only [inlineCalls, inlineCallsFast, functionIndex_eq]

#assert_std_axioms inlineCalls_eq_fast

theorem inlineCalls_boundsWord (code : List (Name × Crep.Function)) (bound : Nat)
    (hb : bound < 2 ^ 64) :
    ∀ (fuel fresh : Nat) (p : Crep.Prog) (stmt : Stmt),
      inlineCalls code fuel fresh bound p = some stmt → stmt.BoundsWord := by
  intro fuel fresh p stmt h
  cases hp : p with
  | Skip | Break | Continue | Tick =>
    rw [hp] at h; simp only [inlineCalls, inlineWith, Option.some.injEq] at h; subst h; trivial
  | Assign _ _ | Return _ =>
    rw [hp] at h; simp only [inlineCalls, inlineWith, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | Store a v =>
    rw [hp] at h; simp only [inlineCalls, inlineWith] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> simp [ha, hv] at h
    subst h; trivial
  | Seq a b =>
    rw [hp] at h; simp only [inlineCalls, inlineWith] at h
    cases ha : inlineWith (fun f => lookup f code) fuel fresh bound a <;>
      cases hb' : inlineWith (fun f => lookup f code) fuel fresh bound b <;> simp [ha, hb'] at h
    subst h
    exact ⟨inlineCalls_boundsWord code bound hb fuel fresh a _ ha,
      inlineCalls_boundsWord code bound hb fuel fresh b _ hb'⟩
  | If c t e =>
    rw [hp] at h; simp only [inlineCalls, inlineWith] at h
    cases hc : FExp.ofCrep c <;> cases ht : inlineWith (fun f => lookup f code) fuel fresh bound t <;>
      cases he : inlineWith (fun f => lookup f code) fuel fresh bound e <;> simp [hc, ht, he] at h
    subst h
    exact ⟨inlineCalls_boundsWord code bound hb fuel fresh t _ ht,
      inlineCalls_boundsWord code bound hb fuel fresh e _ he⟩
  | While c b =>
    rw [hp] at h; simp only [inlineCalls, inlineWith] at h
    cases hc : FExp.ofCrep c <;> cases hbr : inlineWith (fun f => lookup f code) fuel fresh bound b <;>
      simp [hc, hbr] at h
    subst h
    exact ⟨hb, inlineCalls_boundsWord code bound hb fuel fresh b _ hbr⟩
  | Dec v e b =>
    rw [hp] at h; simp only [inlineCalls, inlineWith] at h
    cases he : FExp.ofCrep e <;> cases hbr : inlineWith (fun f => lookup f code) fuel fresh bound b <;>
      simp [he, hbr] at h
    subst h
    have hbw := inlineCalls_boundsWord code bound hb fuel fresh b _ hbr
    exact hbw
  | Call rp f args =>
    rw [hp] at h
    cases hfl : fuel with
    | zero => rw [hfl] at h; simp [inlineCalls, inlineWith] at h
    | succ fuel' =>
      rw [hfl] at h
      cases rp with
      | none =>
        simp only [inlineCalls, inlineWith] at h
        cases hargs : ofCrepExps args with
        | none => simp [hargs] at h
        | some args' =>
          cases hfn : lookup f code with
          | none => simp [hargs, hfn] at h
          | some fn =>
            simp only [hargs, hfn] at h
            split at h
            · cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + args'.length) bound fn.body with
              | none => simp [hcb] at h
              | some cb =>
                simp only [hcb] at h
                split at h
                · simp only [Option.some.injEq] at h; subst h
                  exact bindDecs_boundsWord _ _ ⟨trivial,
                    bindDecs_boundsWord _ _
                      ⟨inlineCalls_boundsWord code bound hb fuel' _ fn.body cb hcb, by decide, trivial⟩⟩
                · cases h
            · cases h
      | some rp =>
        obtain ⟨rt, cont, hdl⟩ := rp
        cases hdl with
        | some _ => simp [inlineCalls, inlineWith] at h
        | none =>
          unfold inlineCalls inlineWith at h
          cases hargs : ofCrepExps args with
          | none => simp [hargs] at h
          | some args' =>
            cases hfn : lookup f code with
            | none => simp [hargs, hfn] at h
            | some fn =>
              simp only [hargs, hfn] at h
              split at h
              · cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + 2 + args'.length) bound fn.body with
                | none => simp [hcb] at h
                | some cb =>
                  cases hcont : inlineWith (fun f => lookup f code) (fuel' + 1) fresh bound cont with
                  | none => simp [hcb, hcont] at h
                  | some cont' =>
                    simp only [hcb, hcont] at h
                    split at h
                    · simp only [Option.some.injEq] at h; subst h
                      refine ⟨⟨bindDecs_boundsWord _ _ ⟨trivial,
                        bindDecs_boundsWord _ _
                          ⟨captureRet_boundsWord _ _ cb
                              (inlineCalls_boundsWord code bound hb fuel' _ fn.body cb hcb),
                            ⟨by decide, trivial⟩, trivial⟩⟩, ?_⟩, ?_⟩
                      · cases rt <;> trivial
                      · exact inlineCalls_boundsWord code bound hb (fuel' + 1) fresh cont cont' hcont
                    · cases h
              · cases h
  | Store32 _ _ | StoreByte _ _ | StoreGlob _ _ | ExtCall _ _ _ _ _ | Raise _ | ShMem _ _ _ =>
    rw [hp] at h; cases fuel <;> simp [inlineCalls, inlineWith] at h
termination_by fuel fresh p _ _ => (fuel, sizeOf p)
decreasing_by
  all_goals
    try subst hfl
    try subst hp
    first
    | exact Prod.Lex.left _ _ (by omega)
    | (apply Prod.Lex.right; simp_wf; omega)

/-! ## Soundness of bounded call inlining against `Crep.evaluate` -/

private theorem lookup_zip_params_in {params : List Nat} {vs : List Word} {vars : List Word}
    (hnd : params.Nodup) (hlen : params.length = vs.length)
    (hvars : ∀ k (hk : k < params.length), vars.getD params[k] 0 = vs.getD k 0) :
    ∀ i, lookup i (params.zip (vs.map WordLab.Word)) =
      if i ∈ params then some (WordLab.Word (vars.getD i 0)) else none := by
  induction params generalizing vs with
  | nil =>
    cases vs with
    | nil => intro i; simp [Pancake.lookup]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons w ws =>
      rw [List.nodup_cons] at hnd
      intro i
      simp only [List.map_cons, List.zip_cons_cons, Pancake.lookup, List.mem_cons]
      by_cases hi : i = p
      · subst hi
        simp only [beq_self_eq_true, ↓reduceIte, true_or]
        have h0 := hvars 0 (by simp)
        simp only [List.getElem_cons_zero, List.getD_cons_zero] at h0
        rw [h0]
      · have hb : (i == p) = false := by simpa using hi
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hi, false_or]
        exact ih hnd.2 (by simpa using hlen) (fun k hk => by
          have := hvars (k + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ, List.getD_cons_succ] using this) i

private theorem bindDecs_wf_args (L : Layout) :
    ∀ (ts : List Nat) (es : List FExp) (body : Stmt) (sc : List Nat),
      ts.length = es.length →
      (∀ t ∈ ts, ∀ e ∈ es, e.usesVar t = false) →
      (bindDecs (ts.zip es) body).WF L sc →
      (∀ t ∈ ts, t < L.nvars) ∧ (∀ e ∈ es, expWF L sc e) ∧ body.InLayout L := by
  intro ts
  induction ts with
  | nil =>
    intro es body sc hlen _ hwf
    cases es with
    | cons _ _ => simp at hlen
    | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil),
        Stmt.WF.inLayout L body sc hwf⟩
  | cons t ts ih =>
    intro es body sc hlen hdisj hwf
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.zip_cons_cons, bindDecs, Stmt.WF] at hwf
      obtain ⟨h1, h2, h3⟩ := ih es body (t :: sc) (by simpa using hlen)
        (fun x hx e' he' => hdisj x (List.mem_cons_of_mem _ hx) e' (List.mem_cons_of_mem _ he'))
        hwf.2.2
      refine ⟨?_, ?_, h3⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hwf.1
        · exact h1 x hx'
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he''
        · exact hwf.2.1
        · exact expWF_drop L t sc e' (h2 e' he'')
            (hdisj t List.mem_cons_self e' (List.mem_cons_of_mem _ he''))

private theorem bindDecs_inLayout_params (L : Layout) :
    ∀ (ps : List Nat) (es : List FExp) (body : Stmt),
      ps.length = es.length →
      (bindDecs (ps.zip es) body).InLayout L →
      (∀ p ∈ ps, p < L.nvars) ∧ body.InLayout L := by
  intro ps
  induction ps with
  | nil =>
    intro es body hlen hin
    cases es with
    | cons _ _ => simp at hlen
    | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), hin⟩
  | cons p ps ih =>
    intro es body hlen hin
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.zip_cons_cons, bindDecs, Stmt.InLayout] at hin
      obtain ⟨h1, h2⟩ := ih es body (by simpa using hlen) hin.2.2
      exact ⟨fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hin.1
        · exact h1 q hq', h2⟩

private theorem loop_sound_inline (L : Layout) (code : List (Name × Crep.Function))
    (scope : List Nat) (c : FExp) (b : Crep.Prog) (b' : Stmt) (hc : expWF L scope c)
    (ihb : ∀ (s : St) (cs : CrepState),
      s.m.Shaped L → s.run = true → Rel L scope s cs → cs.code = code → (exec L b' true s).m.ok = true →
      ∃ cs', Crep.evaluate b cs = .ok ((exec L b' true s).result, cs') ∧
        Post L scope False (exec L b' true s) cs cs') :
    ∀ (n : Nat) (s : St) (cs : CrepState),
      s.m.Shaped L → s.run = true → Rel L scope s cs → cs.code = code →
      (loop L c (exec L b') n true s).m.ok = true →
      ∃ cs', Crep.evaluate (.While c.toCrep b) cs =
          .ok ((loop L c (exec L b') n true s).result, cs') ∧
        Post L scope False (loop L c (exec L b') n true s) cs cs' := by
  intro n
  induction n with
  | zero =>
    intro s cs _ hrun hrel _ hok
    rw [loop_zero L c (exec L b') s hrun] at hok ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨_, hd, hz⟩ := hok
    have hev := eval_defined hrel c hc hd
    rw [evaluate_while, hev, hz]
    obtain ⟨hr, hb, hc'⟩ := flags_of_run hrun
    refine ⟨cs, by simp [St.result, hr, hb, hc'], Post.of_run hr (SameAmbient.refl cs) hrel rfl⟩
  | succ n ih =>
    intro s cs hs hrun hrel hcode hok
    by_cases hz : (c.eval L s.m).1 = 0
    · rw [loop_succ_exit L c (exec L b') (exec_disabled L b') n s hrun hz] at hok ⊢
      have hok' : (s.m.ok && (c.eval L s.m).2) = true := hok
      simp only [Bool.and_eq_true] at hok'
      have hev := eval_defined hrel c hc hok'.2
      rw [evaluate_while, hev, hz]
      obtain ⟨hr, hb, hc'⟩ := flags_of_run hrun
      refine ⟨cs, by simp [guardSt, St.result, hr, hb, hc'],
        Post.of_run hr (SameAmbient.refl cs) hrel rfl⟩
    · rw [loop_succ_live L c (exec L b') n s hrun hz] at hok ⊢
      let s1 : St := loopIn L c s
      have hokb : (exec L b' true s1).m.ok = true :=
        loop_ok_mono L c (exec L b') (exec_ok_mono L b') n _ (loopOut (exec L b' true s1)) hok
      have hok1 : (s.m.ok && (c.eval L s.m).2 && (s.m.clock != 0)) = true :=
        exec_ok_mono L b' true s1 hokb
      simp only [Bool.and_eq_true, bne_iff_ne] at hok1
      have hd : (c.eval L s.m).2 = true := hok1.1.2
      have hck : s.m.clock ≠ 0 := hok1.2
      have hck' : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      have hcn : (cs.clock == 0) = false := by simpa [hrel.2.2.2] using hck'
      have hev := eval_defined hrel c hc hd
      have hzz : ((c.eval L s.m).1 == 0) = false := by simpa using hz
      have hrel1 : Rel L scope s1 (Crep.decClock cs) :=
        ⟨hrel.1, hrel.2.1, hrel.2.2.1, by
          show cs.clock - 1 = (s.m.clock - 1).toNat
          rw [toNat_sub_one _ hck, hrel.2.2.2]⟩
      obtain ⟨cs1, eb, pb⟩ := ihb s1 (Crep.decClock cs) hs hrun hrel1 hcode hokb
      have cb : cs1.clock ≤ (Crep.decClock cs).clock := by
        rw [pb.clock, hrel1.2.2.2]
        exact exec_clock_le L b' true s1 hokb
      have hfix := fixClock_of_le cb
      rw [evaluate_while, hev]
      simp only [hzz, hcn, Bool.false_eq_true, ↓reduceIte, eb, hfix]
      cases hret : (exec L b' true s1).ret with
      | true =>
        simp only [St.result, hret, ↓reduceIte]
        have hs3r : (loopOut (exec L b' true s1)).run = false := by
          simp [loopOut, St.run, hret]
        rw [loop_inert L c (exec L b') (exec_disabled L b') n _ _ (by rw [hs3r, Bool.and_false])]
        exact ⟨cs1, by simp [s1, loopOut, St.result, hret], pb.congr rfl rfl⟩
      | false =>
        cases hbrk : (exec L b' true s1).brk with
        | true =>
          simp only [St.result, hret, hbrk, Bool.false_eq_true, ↓reduceIte]
          rw [loop_inert L c (exec L b') (exec_disabled L b') n _ _ (by simp [hbrk])]
          exact ⟨cs1, by simp [s1, loopOut, St.result, hret], pb.congr rfl rfl⟩
        | false =>
          let s3 : St := loopOut (exec L b' true s1)
          have hs3run : s3.run = true := by simp [s3, loopOut, St.run, hret]
          have hrel3 : Rel L scope s3 cs1 := (pb.rel hret).1
          have hnotb : (!(exec L b' true (loopIn L c s)).brk) = true := by
            show !(exec L b' true s1).brk = true; simp [hbrk]
          rw [hnotb] at hok
          obtain ⟨cs2, ew, pw⟩ := ih s3 cs1 (exec_shaped L b' true s1 hs) hs3run hrel3
            (pb.1.2.2.2.2.2.1.trans hcode) hok
          cases hcnt : (exec L b' true s1).cnt
          · simp only [St.result, hret, hbrk, hcnt, Bool.false_eq_true, ↓reduceIte, hnotb]
            exact ⟨cs2, ew, pw.rebase pb.1 (pb.rel hret).2⟩
          · simp only [St.result, hret, hbrk, hcnt, Bool.false_eq_true, ↓reduceIte, hnotb]
            exact ⟨cs2, ew, pw.rebase pb.1 (pb.rel hret).2⟩

/-- **Soundness of `inlineCalls`.** Every accepted `Proc.exec` run of an inlined statement is a
genuine `Crep.evaluate` run of the original crepLang program with internal `.Call`s. -/
theorem inlineCalls_sound (L : Layout) (code : List (Name × Crep.Function)) (bound : Nat) :
    ∀ (fuel fresh : Nat) (p : Crep.Prog) (stmt : Stmt) (scope : List Nat) (s : St) (cs : CrepState),
      inlineCalls code fuel fresh bound p = some stmt →
      stmt.WF L scope → s.m.Shaped L → s.run = true →
      Rel L scope s cs → cs.code = code →
      (exec L stmt true s).m.ok = true →
      ∃ cs', Crep.evaluate p cs = .ok ((exec L stmt true s).result, cs') ∧
        Post L scope False (exec L stmt true s) cs cs' := by
  intro fuel fresh p stmt scope s cs hin hwf hs hrun hrel hcode hok
  cases hp : p with
  | Skip =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.some.injEq] at hin; subst hin
    rw [evaluate_skip]
    exact ⟨cs, by simp [exec, result_of_run hrun],
      Post.of_run (flags_of_run hrun).1 (SameAmbient.refl cs) hrel rfl⟩
  | Break =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.some.injEq] at hin; subst hin
    rw [evaluate_break, exec_brk_run L s hrun]
    exact ⟨cs, by simp [St.result, (flags_of_run hrun).1],
      Post.of_run (flags_of_run hrun).1 (SameAmbient.refl cs) hrel rfl⟩
  | Continue =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.some.injEq] at hin; subst hin
    rw [evaluate_continue, exec_cont_run L s hrun]
    exact ⟨cs, by simp [St.result, (flags_of_run hrun).1, (flags_of_run hrun).2.1],
      Post.of_run (flags_of_run hrun).1 (SameAmbient.refl cs) hrel rfl⟩
  | Tick =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.some.injEq] at hin; subst hin
    obtain ⟨cs', hev, hp'⟩ := exec_soundAt L .tick scope hwf s cs hs hrun hrel hok
    exact ⟨cs', hev, hp'.mono_ns (fun h => h.elim)⟩
  | Assign i e =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.map_eq_some_iff] at hin
    obtain ⟨e', he', rfl⟩ := hin
    have heq := FExp.toCrep_ofCrep e e' he'
    rw [← heq]
    obtain ⟨cs', hev, hp'⟩ := exec_soundAt L (.assign i e') scope hwf s cs hs hrun hrel hok
    exact ⟨cs', hev, hp'.mono_ns (fun h => h.elim)⟩
  | Store a v =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith] at hin
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> simp [ha, hv] at hin
    subst hin
    rw [← FExp.toCrep_ofCrep a _ ha, ← FExp.toCrep_ofCrep v _ hv]
    obtain ⟨cs', hev, hp'⟩ := exec_soundAt L (.store _ _) scope hwf s cs hs hrun hrel hok
    exact ⟨cs', hev, hp'.mono_ns (fun h => h.elim)⟩
  | Return e =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith, Option.map_eq_some_iff] at hin
    obtain ⟨e', he', rfl⟩ := hin
    rw [← FExp.toCrep_ofCrep e e' he']
    obtain ⟨cs', hev, hp'⟩ := exec_soundAt L (.ret e') scope hwf s cs hs hrun hrel hok
    exact ⟨cs', hev, hp'.mono_ns (fun h => h.elim)⟩
  | Seq a b =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith] at hin
    cases ha : inlineWith (fun f => lookup f code) fuel fresh bound a with
    | none => simp [ha] at hin
    | some a' =>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b with
      | none => simp [ha, hb] at hin
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at hin; subst hin
        have hoka := exec_ok_mono L b' true _ hok
        obtain ⟨cs1, ea, pa⟩ := inlineCalls_sound L code bound fuel fresh a a' scope s cs ha
          hwf.1 hs hrun hrel hcode hoka
        have hca : cs1.clock ≤ cs.clock := by
          rw [pa.clock, hrel.2.2.2]; exact exec_clock_le L a' true s hoka
        rw [evaluate_seq, ea]
        cases hra : (exec L a' true s).run with
        | false =>
          have hnr : ¬ (exec L a' true s).run = true := by simp [hra]
          obtain ⟨r, hr⟩ := result_some_of_not_run hnr
          have hinert : exec L b' true (exec L a' true s) = exec L a' true s :=
            exec_inert L b' true _ (by simp [hra])
          have hseq : exec L (.seq a' b') true s = exec L a' true s := by rw [exec, hinert]
          rw [hseq, hr]
          exact ⟨cs1, by dsimp only; rw [fixClock_of_le hca], pa⟩
        | true =>
          have hnr : (exec L a' true s).ret = false := (flags_of_run hra).1
          have hseq : exec L (.seq a' b') true s = exec L b' true (exec L a' true s) := rfl
          rw [result_of_run hra]
          dsimp only
          rw [fixClock_of_le hca, hseq]
          obtain ⟨cs2, eb, pb⟩ := inlineCalls_sound L code bound fuel fresh b b' scope
            (exec L a' true s) cs1 hb hwf.2 (exec_shaped L a' true s hs) hra
            (pa.rel hnr).1 (pa.1.2.2.2.2.2.1.trans hcode) hok
          exact ⟨cs2, eb, pb.rebase pa.1 (pa.rel hnr).2⟩
  | If c t e =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith] at hin
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at hin
    | some c' =>
      cases ht : inlineWith (fun f => lookup f code) fuel fresh bound t with
      | none => simp [hc, ht] at hin
      | some t' =>
        cases he : inlineWith (fun f => lookup f code) fuel fresh bound e with
        | none => simp [hc, ht, he] at hin
        | some e' =>
          simp only [hc, ht, he, Option.some.injEq] at hin; subst hin
          rw [← FExp.toCrep_ofCrep c c' hc, evaluate_if]
          by_cases hz : (c'.eval L s.m).1 = 0
          · rw [exec_ite_zero L c' t' e' s hrun hz] at hok ⊢
            have hok0 : (s.m.ok && (c'.eval L s.m).2) = true := exec_ok_mono L e' true _ hok
            simp only [Bool.and_eq_true] at hok0
            have hev := eval_defined hrel c' hwf.1 hok0.2
            simp only [hev, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact inlineCalls_sound L code bound fuel fresh e e' scope _ cs he hwf.2.2 hs hrun hrel hcode hok
          · rw [exec_ite_nonzero L c' t' e' s hrun hz] at hok ⊢
            have hok0 : (s.m.ok && (c'.eval L s.m).2) = true := exec_ok_mono L t' true _ hok
            simp only [Bool.and_eq_true] at hok0
            have hev := eval_defined hrel c' hwf.1 hok0.2
            have hnz : ((c'.eval L s.m).1 != 0) = true := by simpa using hz
            simp only [hev, hnz, ↓reduceIte]
            exact inlineCalls_sound L code bound fuel fresh t t' scope _ cs ht hwf.2.1 hs hrun hrel hcode hok
  | While c b =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith] at hin
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at hin
    | some c' =>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b with
      | none => simp [hc, hb] at hin
      | some b' =>
        simp only [hc, hb, Option.some.injEq] at hin; subst hin
        rw [← FExp.toCrep_ofCrep c c' hc]
        exact loop_sound_inline L code scope c' b b' hwf.1
          (fun s' cs' hs' hrun' hrel' hcode' hok' =>
            inlineCalls_sound L code bound fuel fresh b b' scope s' cs' hb hwf.2 hs' hrun' hrel'
              hcode' hok')
          bound s cs hs hrun hrel hcode hok
  | Dec v e b =>
    rw [hp] at hin; simp only [inlineCalls, inlineWith] at hin
    cases he : FExp.ofCrep e with
    | none => simp [he] at hin
    | some e' =>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b with
      | none => simp [he, hb] at hin
      | some b' =>
        simp only [he, hb, Option.some.injEq] at hin; subst hin
        rw [← FExp.toCrep_ofCrep e e' he, evaluate_dec]
        rw [exec_dec_run L v e' b' s hrun] at hok ⊢
        have hok1 : (s.m.ok && (e'.eval L s.m).2) = true := exec_ok_mono L b' true _ hok
        simp only [Bool.and_eq_true] at hok1
        have hev := eval_defined hrel e' hwf.2.1 hok1.2
        simp only [hev]
        let s1 : St := decIn L v e' s
        have hs1 : s1.m.Shaped L := ⟨by simp [s1, decIn, hs.1], hs.2⟩
        have hrel1 : Rel L (v :: scope) s1 { cs with locals := Pancake.insert v (.Word (e'.eval L s.m).1) cs.locals } :=
          rel_decIn v e' hrel (hs.1 ▸ hwf.1)
        obtain ⟨cs1, eb, pb⟩ := inlineCalls_sound L code bound fuel fresh b b' (v :: scope) s1 _ hb
          hwf.2.2 hs1 hrun hrel1 hcode hok
        rw [eb]
        have hv2 : v < (exec L b' true s1).m.vars.length := by
          rw [(exec_shaped L b' true s1 hs1).1]; exact hwf.1
        refine ⟨{ cs1 with locals := Crep.restoreLocal cs.locals v cs1.locals }, rfl, ?_⟩
        by_cases hvs : v ∈ scope
        · have hl : lookup v cs.locals = some (.Word (s.m.vars.getD v 0)) := by
            simpa [hvs] using hrel.1 v
          have hres : Crep.restoreLocal cs.locals v cs1.locals =
              Pancake.insert v (.Word (s.m.vars.getD v 0)) cs1.locals := by
            simp [Crep.restoreLocal, hl]
          have hmem : v ∈ cs.locals.map Prod.fst := by
            apply Classical.byContradiction
            intro hn
            rw [(lookup_eq_none_iff v cs.locals).mpr hn] at hl
            cases hl
          rw [hres]
          cases hr2 : (exec L b' true s1).ret with
          | false =>
            obtain ⟨hrel2, hk2⟩ := pb.rel hr2
            have hk2' : cs1.locals.map Prod.fst = cs.locals.map Prod.fst := by
              rw [hk2]; exact keys_insert_of_mem v _ cs.locals hmem
            refine Post.of_run hr2 pb.1 ⟨fun i => ?_, hrel2.2.1, hrel2.2.2.1, hrel2.2.2.2⟩ ?_
            · by_cases hiv : i = v
              · subst hiv
                simp [-List.getD_eq_getElem?_getD, decOut, lookup_insert_self, hvs]
                rw [getD_set_self _ _ _ hv2]
              · have := hrel2.1 i
                simp only [List.mem_cons, hiv, false_or] at this
                simp [-List.getD_eq_getElem?_getD, decOut, lookup_insert_ne hiv, this]
                rw [getD_set_ne _ _ _ _ hiv]
            · show (Pancake.insert v _ cs1.locals).map Prod.fst = _
              rw [keys_insert_of_mem v _ cs1.locals (by rw [hk2']; exact hmem), hk2']
          | true =>
            obtain ⟨⟨hnd, hout, hmem2⟩, _⟩ := pb.retrel hr2
            refine Post.of_ret hr2 pb.1 ⟨keys_insert_nodup v _ _ hnd, fun i hi => ?_, hmem2⟩
              (fun h => h.elim)
            have hiv : i ≠ v := fun e => hi (e ▸ hvs)
            show lookup i (Pancake.insert v _ cs1.locals) = none
            rw [lookup_insert_ne hiv]
            exact hout i (by simp [hiv, hi])
        · have hl : lookup v cs.locals = none := by simpa [hvs] using hrel.1 v
          have hres : Crep.restoreLocal cs.locals v cs1.locals = Pancake.erase v cs1.locals := by
            simp [Crep.restoreLocal, hl]
          have hnm : v ∉ cs.locals.map Prod.fst := (lookup_eq_none_iff v cs.locals).mp hl
          rw [hres]
          cases hr2 : (exec L b' true s1).ret with
          | false =>
            obtain ⟨hrel2, hk2⟩ := pb.rel hr2
            have hk2' : (Pancake.erase v cs1.locals).map Prod.fst = cs.locals.map Prod.fst := by
              rw [keys_erase, hk2]
              show ((Pancake.insert v _ cs.locals).map Prod.fst).erase v = _
              rw [keys_insert_of_not_mem v _ cs.locals hnm, List.erase_append_right _ hnm]
              simp
            refine Post.of_run hr2 pb.1 ⟨fun i => ?_, hrel2.2.1, hrel2.2.2.1, hrel2.2.2.2⟩ hk2'
            by_cases hiv : i = v
            · subst hiv
              show lookup i (Pancake.erase i cs1.locals) = _
              rw [(lookup_eq_none_iff i _).mpr (by rw [hk2']; exact hnm)]
              simp [hvs]
            · have := hrel2.1 i
              simp only [List.mem_cons, hiv, false_or] at this
              show lookup i (Pancake.erase v cs1.locals) = _
              rw [lookup_erase_ne hiv, this]
              simp [-List.getD_eq_getElem?_getD, decOut]
              rw [getD_set_ne _ _ _ _ hiv]
          | true =>
            obtain ⟨⟨hnd, hout, hmem2⟩, _⟩ := pb.retrel hr2
            have hnd' : ((Pancake.erase v cs1.locals).map Prod.fst).Nodup := by
              rw [keys_erase]; exact hnd.erase v
            refine Post.of_ret hr2 pb.1 ⟨hnd', fun i hi => ?_, hmem2⟩ (fun h => h.elim)
            show lookup i (Pancake.erase v cs1.locals) = none
            by_cases hiv : i = v
            · subst hiv
              rw [lookup_eq_none_iff, keys_erase]
              exact hnd.not_mem_erase
            · rw [lookup_erase_ne hiv]
              exact hout i (by simp [hiv, hi])
  | Call rp f args =>
    rw [hp] at hin
    cases hfl : fuel with
    | zero => rw [hfl] at hin; simp [inlineCalls, inlineWith] at hin
    | succ fuel' =>
      rw [hfl] at hin
      cases rp with
      | none =>
        simp only [inlineCalls, inlineWith] at hin
        cases hargs : ofCrepExps args with
        | none => simp [hargs] at hin
        | some args' =>
          cases hfn : lookup f code with
          | none => simp [hargs, hfn] at hin
          | some fn =>
            simp only [hargs, hfn] at hin
            split at hin
            · rename_i hcond
              cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + args'.length) bound fn.body with
              | none => simp [hcb] at hin
              | some cb =>
                simp only [hcb] at hin
                split at hin
                · rename_i hcbOk
                  simp only [Option.some.injEq] at hin; subst hin
                  simp only [uniqueParams, freshArgs, freshParams, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hcbOk
                  obtain ⟨⟨⟨hdist, hplen⟩, hpdisj⟩, hargdisj⟩ := hcond
                  obtain ⟨hbrks, hcbScope⟩ := hcbOk
                  have hpnd : fn.params.Nodup := (allDistinct_iff_nodup _).mp hdist
                  let temps := genList fresh args'.length
                  have htlen : temps.length = args'.length := length_genList fresh args'.length
                  have htnd : temps.Nodup := nodup_genList fresh args'.length
                  obtain ⟨htlt, hargwf, hinInner⟩ := bindDecs_wf_args L temps args' _ scope htlen
                    (fun t ht e he => hargdisj t ht e he) hwf
                  obtain ⟨vs, sMid, hvlen, hevalArgs, hsMid, hMidRun, _, hMidMem, hMidClk,
                    hMidTs, _, hMem, hClk, hOk, hRet, hRv, hBrk, hCnt, _⟩ :=
                    bindDecs_args_aux L scope s cs hrel temps args' _ s htlen htnd htlt
                      (fun t ht e he => hargdisj t ht e he) hargwf (fun _ _ => rfl) hs hrun (.inl hok)
                  rw [hOk] at hok
                  rw [exec] at hok
                  have hok_tick := exec_ok_mono L _ true (exec L .tick true sMid) hok
                  rw [exec_tick_run L sMid hMidRun] at hok hok_tick
                  simp only [Bool.and_eq_true, bne_iff_ne] at hok_tick
                  have hck : sMid.m.clock ≠ 0 := hok_tick.2
                  have hck' : cs.clock ≠ 0 := by
                    rw [hrel.2.2.2, ← hMidClk]; exact fun e => hck (BitVec.eq_of_toNat_eq e)
                  have hcn : (cs.clock == 0) = false := by simpa using hck'
                  let sTick : St := { sMid with m := { sMid.m with
                    ok := sMid.m.ok && (sMid.m.clock != 0), clock := sMid.m.clock - 1 } }
                  obtain ⟨hplt, hinCbSeq⟩ := bindDecs_inLayout_params L fn.params (temps.map .var) _
                    (by simp [hplen, htlen]) hinInner.2
                  obtain ⟨sCallee, hsC, hCRun, _, hCMem, hCClk, hCPs, _,
                    hMemC, hClkC, hOkC, hRetC, hRvC, _, _, _⟩ :=
                    bindDecs_params_aux L fn.params temps vs (.seq cb (.while 0 (.const 1) .skip))
                      sTick (by rw [hplen, htlen]) hvlen hpnd hplt
                      (fun p hp hmem => by have := hpdisj p hp; simp at this; exact this hmem)
                      hMidTs hsMid hMidRun
                  rw [hOkC] at hok
                  have hokCb := exec_ok_mono L (.while 0 (.const 1) .skip) true (exec L cb true sCallee) hok
                  have hcbRet : (exec L cb true sCallee).ret = true := by
                    cases hrc : (exec L cb true sCallee).ret with
                    | true => rfl
                    | false =>
                      obtain ⟨hb0, hc0⟩ := exec_noBrks L cb hbrks true sCallee
                        (flags_of_run hCRun).2.1 (flags_of_run hCRun).2.2
                      have hrunC : (exec L cb true sCallee).run = true := by
                        simp [St.run, hrc, hb0, hc0]
                      simp only [exec, loop_zero L (.const 1) _ _ hrunC, FExp.eval] at hok
                      simp at hok
                  have hrelC : Rel L fn.params sCallee
                      { Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) } :=
                    ⟨lookup_zip_params_in hpnd (by rw [hplen, ← htlen, hvlen]) hCPs,
                      by rw [hCMem, hMidMem]; exact hrel.2.1,
                      by rw [hCMem, hMidMem]; exact hrel.2.2.1,
                      by rw [hCClk]
                         show cs.clock - 1 = (sMid.m.clock - 1).toNat
                         rw [toNat_sub_one _ hck, hMidClk, hrel.2.2.2]⟩
                  have hcbWf : cb.WF L fn.params := stmtWF_of_inLayout_inScope L cb fn.params hinCbSeq.1 hcbScope
                  obtain ⟨cs2, ecb, pcb⟩ := inlineCalls_sound L code bound fuel'
                    (fresh + args'.length) fn.body cb fn.params sCallee _ hcb hcbWf hsC hCRun hrelC
                    hcode hokCb
                  have cbLe : cs2.clock ≤
                      ({ Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) } : CrepState).clock := by
                    rw [pcb.clock, hrelC.2.2.2]; exact exec_clock_le L cb true sCallee hokCb
                  have hwhileInert : exec L (.while 0 (.const 1) .skip) true (exec L cb true sCallee) =
                      exec L cb true sCallee :=
                    exec_inert L _ true _ (by simp [St.run, hcbRet])
                  have hretFin : (exec L (bindDecs (temps.zip args') (.seq .tick
                      (bindDecs (fn.params.zip (temps.map .var))
                        (.seq cb (.while 0 (.const 1) .skip))))) true s).ret = true := by
                    rw [hRet, exec, exec_tick_run L sMid hMidRun, hRetC, exec, hwhileInert, hcbRet]
                  have hrvFin : (exec L (bindDecs (temps.zip args') (.seq .tick
                      (bindDecs (fn.params.zip (temps.map .var))
                        (.seq cb (.while 0 (.const 1) .skip))))) true s).rv =
                      (exec L cb true sCallee).rv := by
                    rw [hRv, exec, exec_tick_run L sMid hMidRun, hRvC, exec, hwhileInert]
                  have hmemFin : (exec L (bindDecs (temps.zip args') (.seq .tick
                      (bindDecs (fn.params.zip (temps.map .var))
                        (.seq cb (.while 0 (.const 1) .skip))))) true s).m.mem =
                      (exec L cb true sCallee).m.mem := by
                    rw [hMem, exec, exec_tick_run L sMid hMidRun, hMemC, exec, hwhileInert]
                  have hclkFin : (exec L (bindDecs (temps.zip args') (.seq .tick
                      (bindDecs (fn.params.zip (temps.map .var))
                        (.seq cb (.while 0 (.const 1) .skip))))) true s).m.clock =
                      (exec L cb true sCallee).m.clock := by
                    rw [hClk, exec, exec_tick_run L sMid hMidRun, hClkC, exec, hwhileInert]
                  have hlc : Crep.lookupCode cs.code f (vs.map WordLab.Word) =
                      some (fn.body, fn.params.zip (vs.map WordLab.Word)) := by
                    simp [Crep.lookupCode, hcode, hfn, hdist, hplen, ← htlen, hvlen]
                  rw [evaluate_call, ← toCrep_ofCrepExps args args' hargs, hevalArgs]
                  simp only [hlc, hcn, Bool.false_eq_true, ↓reduceIte, ecb, fixClock_of_le cbLe,
                    crepCallRet, St.result, hcbRet]
                  dsimp only [temps] at hretFin hrvFin
                  refine ⟨Crep.emptyLocals cs2, by simp only [hretFin, hrvFin, ↓reduceIte],
                    Post.of_ret hretFin pcb.1
                    ⟨List.nodup_nil, fun _ _ => rfl, ?_, ?_, ?_⟩ (fun h => h.elim)⟩
                  · rw [hmemFin]; exact (pcb.retrel hcbRet).1.2.2.1
                  · rw [hmemFin]; exact (pcb.retrel hcbRet).1.2.2.2.1
                  · rw [hclkFin]; exact (pcb.retrel hcbRet).1.2.2.2.2
                · cases hin
            · cases hin
      | some rp =>
        obtain ⟨rt, cont, hdl⟩ := rp
        cases hdl with
        | some _ => simp [inlineCalls, inlineWith] at hin
        | none =>
          unfold inlineCalls inlineWith at hin
          cases hargs : ofCrepExps args with
          | none => simp [hargs] at hin
          | some args' =>
            cases hfn : lookup f code with
            | none => simp [hargs, hfn] at hin
            | some fn =>
              simp only [hargs, hfn] at hin
              split at hin
              · rename_i hcond
                cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + 2 + args'.length) bound fn.body with
                | none => simp [hcb] at hin
                | some cb =>
                  cases hcont : inlineWith (fun f => lookup f code) (fuel' + 1) fresh bound cont with
                  | none => simp [hcb, hcont] at hin
                  | some cont' =>
                    simp only [hcb, hcont] at hin
                    split at hin
                    · rename_i hcbOk
                      simp only [Option.some.injEq] at hin; subst hin
                      -- Extract all side conditions
                      simp only [uniqueParams, freshArgs, freshParams, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hcbOk
                      obtain ⟨⟨⟨⟨⟨⟨⟨hdist, hplen⟩, htok⟩, hrf_np⟩, hrv_np⟩, hpdisj⟩, harg_rfrv⟩, hargdisj⟩ := hcond
                      obtain ⟨⟨⟨hbrks, hcb_rf⟩, hcb_rv⟩, hcbScope⟩ := hcbOk
                      have hpnd : fn.params.Nodup := (allDistinct_iff_nodup _).mp hdist
                      let rf := fresh
                      let rv := fresh + 1
                      let temps := genList (fresh + 2) args'.length
                      have htlen : temps.length = args'.length := length_genList _ _
                      have htnd : temps.Nodup := nodup_genList _ _
                      have hrf_lt : rf < L.nvars := hwf.1.1
                      have hrv_lt : rv < L.nvars := hwf.1.2.2.1
                      have hrfrv_ne : rf ≠ rv := by simp [rf, rv]
                      have hrf_nt : rf ∉ temps := by
                        simp only [temps, mem_genList, rf]; omega
                      have hrv_nt : rv ∉ temps := by
                        simp only [temps, mem_genList, rv]; omega
                      -- Unfold outer seq (callBlock, cont')
                      have hokCall := exec_ok_mono L cont' true _ hok
                      -- Unfold `dec rf 0 (dec rv 0 (seq callCore assignRet))`
                      rw [exec_dec_run L rf (.const 0) _ s hrun] at hokCall
                      let s_rf : St := { s with m := { s.m with vars := s.m.vars.set rf 0#64 } }
                      have hs_rf : s_rf.m.Shaped L := ⟨by simp [s_rf, hs.1], hs.2⟩
                      have hdec1 : decIn L rf (.const 0) s = s_rf := by
                        rcases s with ⟨⟨vs_, mm_, ck_, ok_⟩, rt_, rv_, bk_, ct_⟩
                        simp [decIn, s_rf, FExp.eval]
                      rw [hdec1, exec_dec_run L rv (.const 0) _ s_rf hrun] at hokCall
                      let s_rv : St := { s_rf with m := { s_rf.m with vars := s_rf.m.vars.set rv 0#64 } }
                      have hs_rv : s_rv.m.Shaped L := ⟨by simp [s_rv, hs_rf.1], hs_rf.2⟩
                      have hdec2 : decIn L rv (.const 0) s_rf = s_rv := by
                        rcases s_rf with ⟨⟨vs_, mm_, ck_, ok_⟩, rt_, rv_, bk_, ct_⟩
                        simp [decIn, s_rv, FExp.eval]
                      rw [hdec2] at hokCall
                      simp only [decOut] at hokCall
                      rw [exec] at hokCall
                      have hokCore := exec_ok_mono L _ true _ hokCall
                      -- Get `expWF` of `args'` in `scope`
                      have hwfCore := hwf.1.2.2.2.2.1
                      obtain ⟨htlt, hargwf2, hinInner⟩ := bindDecs_wf_args L temps args' _
                        (rv :: rf :: scope) htlen (fun t ht e he => hargdisj t ht e he) hwfCore
                      have hargwf : ∀ e ∈ args', expWF L scope e := fun e he =>
                        expWF_drop L rf scope e
                          (expWF_drop L rv (rf :: scope) e (hargwf2 e he) (harg_rfrv e he).2)
                          (harg_rfrv e he).1
                      have hargEq : ∀ e ∈ args', e.eval L s_rv.m = e.eval L s.m := fun e he =>
                        FExp.eval_congr_vars L s_rv.m s.m rfl e fun i hi => by
                          have h1 : i ≠ rv := by rintro rfl; rw [(harg_rfrv e he).2] at hi; cases hi
                          have h2 : i ≠ rf := by rintro rfl; rw [(harg_rfrv e he).1] at hi; cases hi
                          simp only [s_rv, s_rf]
                          rw [getD_set_ne _ rv i _ h1, getD_set_ne _ rf i _ h2]
                      obtain ⟨vs, sMid, hvlen, hevalArgs, hsMid, hMidRun, _, hMidMem, hMidClk,
                        hMidTs, hMidOut, hMemA, hClkA, hOkA, hRetA, hRvA, hBrkA, hCntA, hVarsA⟩ :=
                        bindDecs_args_aux L scope s cs hrel temps args' _ s_rv htlen htnd htlt
                          (fun t ht e he => hargdisj t ht e he) hargwf hargEq hs_rv hrun (.inl hokCore)
                      rw [hOkA] at hokCore
                      rw [exec] at hokCore
                      have hok_tick := exec_ok_mono L _ true (exec L .tick true sMid) hokCore
                      rw [exec_tick_run L sMid hMidRun] at hokCore hok_tick
                      simp only [Bool.and_eq_true, bne_iff_ne] at hok_tick
                      have hck : sMid.m.clock ≠ 0 := hok_tick.2
                      have hck' : cs.clock ≠ 0 := by
                        rw [hrel.2.2.2, ← hMidClk]; exact fun e => hck (BitVec.eq_of_toNat_eq e)
                      have hcn : (cs.clock == 0) = false := by simpa using hck'
                      let sTick : St := { sMid with m := { sMid.m with
                        ok := sMid.m.ok && (sMid.m.clock != 0), clock := sMid.m.clock - 1 } }
                      obtain ⟨hplt, hinCapSeq⟩ := bindDecs_inLayout_params L fn.params (temps.map .var) _
                        (by simp [hplen, htlen]) hinInner.2
                      let innerBody : Stmt := .seq (captureRet rf rv cb)
                        (.ite (.cmp .Equal (.var rf) (.const 0)) (.while 0 (.const 1) .skip) .skip)
                      obtain ⟨sCallee, hsC, hCRun, _, hCMem, hCClk, hCPs, hCOut,
                        hMemC, hClkC, hOkC, hRetC, hRvC, hBrkC, hCntC, hVarsC⟩ :=
                        bindDecs_params_aux L fn.params temps vs innerBody sTick
                          (by rw [hplen, htlen]) hvlen hpnd hplt
                          (fun p hp hmem => by
                            have := hpdisj p hp
                            rw [List.contains_iff_mem.mpr hmem] at this; cases this)
                          hMidTs hsMid hMidRun
                      rw [hOkC] at hokCore
                      have hrf_np' : rf ∉ fn.params := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hrf_np; cases hrf_np
                      have hrv_np' : rv ∉ fn.params := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hrv_np; cases hrv_np
                      -- `sCallee` has `vars[rf] = 0` and `ret = false`
                      have hCrf0 : sCallee.m.vars.getD rf 0 = 0 := by
                        rw [hCOut rf hrf_np', hMidOut rf hrf_nt]
                        simp only [s_rv, s_rf]
                        rw [getD_set_ne _ rv rf _ hrfrv_ne]
                        exact getD_set_self s.m.vars rf 0#64 (hs.1 ▸ hrf_lt)
                      have hcap := captureRet_exec L rf rv hrfrv_ne hrf_lt hrv_lt cb true sCallee sCallee
                        hcb_rf hcb_rv (flags_of_run hCRun).1 (capRel_refl hsC (flags_of_run hCRun).1 hCrf0)
                      have hokCap := exec_ok_mono L _ true (exec L (captureRet rf rv cb) true sCallee) hokCore
                      have hokCb : (exec L cb true sCallee).m.ok = true := hcap.ok ▸ hokCap
                      have hcbRet : (exec L cb true sCallee).ret = true := by
                        cases hrc : (exec L cb true sCallee).ret with
                        | true => rfl
                        | false =>
                          obtain ⟨hrf0', htb, htc⟩ := hcap.ret_false hrc
                          obtain ⟨hb0, hc0⟩ := exec_noBrks L cb hbrks true sCallee
                            (flags_of_run hCRun).2.1 (flags_of_run hCRun).2.2
                          have htRun : (exec L (captureRet rf rv cb) true sCallee).run = true := by
                            simp [St.run, hcap.tret, htb, htc, hb0, hc0]
                          have hcmp : (FExp.cmp .Equal (.var rf) (.const 0)).eval L
                              (exec L (captureRet rf rv cb) true sCallee).m = (1#64, true) := by
                            simp only [FExp.eval, hrf0', wordCmp, boolWord]; decide
                          rw [show innerBody = .seq (captureRet rf rv cb)
                              (.ite (.cmp .Equal (.var rf) (.const 0)) (.while 0 (.const 1) .skip) .skip) from rfl,
                            exec, exec_ite_nonzero L _ _ _ _ htRun (by rw [hcmp]; decide)] at hokCore
                          have hgd : guardSt L (.cmp .Equal (.var rf) (.const 0))
                              (exec L (captureRet rf rv cb) true sCallee) =
                              exec L (captureRet rf rv cb) true sCallee := by simp [guardSt, FExp.eval]
                          rw [hgd, exec, loop_zero L (.const 1) _ _ htRun] at hokCore
                          simp [FExp.eval] at hokCore
                      obtain ⟨hrf1, hrv1, htb1, htc1⟩ := hcap.ret_true hcbRet
                      have htRun1 : (exec L (captureRet rf rv cb) true sCallee).run = true := by
                        simp [St.run, hcap.tret, htb1, htc1]
                      have hguardInert : exec L innerBody true sCallee =
                          exec L (captureRet rf rv cb) true sCallee := by
                        have hcmp : (FExp.cmp .Equal (.var rf) (.const 0)).eval L
                            (exec L (captureRet rf rv cb) true sCallee).m = (0#64, true) := by
                          simp only [FExp.eval, hrf1, wordCmp, boolWord]; decide
                        rw [show innerBody = .seq (captureRet rf rv cb)
                            (.ite (.cmp .Equal (.var rf) (.const 0)) (.while 0 (.const 1) .skip) .skip) from rfl,
                          exec, exec_ite_zero L _ _ _ _ htRun1 (by rw [hcmp]; rfl)]
                        simp [guardSt, exec, FExp.eval]
                      -- Extract `cb.InLayout L` from `captureRet`'s `InLayout`
                      have hcbInL : cb.InLayout L := inLayout_of_captureRet L rf rv cb hinCapSeq.1
                      have hcbWf : cb.WF L fn.params :=
                        stmtWF_of_inLayout_inScope L cb fn.params hcbInL hcbScope
                      have hrelC : Rel L fn.params sCallee
                          { Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) } :=
                        ⟨lookup_zip_params_in hpnd (by rw [hplen, ← htlen, hvlen]) hCPs,
                          by rw [hCMem, hMidMem]; exact hrel.2.1,
                          by rw [hCMem, hMidMem]; exact hrel.2.2.1,
                          by rw [hCClk]
                             show cs.clock - 1 = (sMid.m.clock - 1).toNat
                             rw [toNat_sub_one _ hck, hMidClk, hrel.2.2.2]⟩
                      obtain ⟨cs2, ecb, pcb⟩ := inlineCalls_sound L code bound fuel'
                        (fresh + 2 + args'.length) fn.body cb fn.params sCallee _ hcb hcbWf hsC
                        hCRun hrelC hcode hokCb
                      have cbLe : cs2.clock ≤
                          ({ Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) } : CrepState).clock := by
                        rw [pcb.clock, hrelC.2.2.2]; exact exec_clock_le L cb true sCallee hokCb
                      have hlc : Crep.lookupCode cs.code f (vs.map WordLab.Word) =
                          some (fn.body, fn.params.zip (vs.map WordLab.Word)) := by
                        simp [Crep.lookupCode, hcode, hfn, hdist, hplen, ← htlen, hvlen]
                      -- Compute the exact state right after `callBlock`
                      let callCore : Stmt :=
                        bindDecs (temps.zip args')
                          (.seq .tick (bindDecs (fn.params.zip (temps.map .var)) innerBody))
                      let assignRet : Stmt := match rt with
                        | none => .skip
                        | some target => .assign target (.var rv)
                      let callBlock : Stmt := .dec rf (.const 0) (.dec rv (.const 0) (.seq callCore assignRet))
                      let sCore : St := exec L callCore true s_rv
                      have hsCoreRun : sCore.run = true := by
                        show (!sCore.ret && !sCore.brk && !sCore.cnt) = true
                        simp only [sCore, callCore]
                        rw [hRetA, hBrkA, hCntA, exec, exec_tick_run L sMid hMidRun,
                          hRetC, hBrkC, hCntC, hguardInert, hcap.tret, htb1, htc1]
                        rfl
                      have hsCoreRv : sCore.m.vars.getD rv 0 = (exec L cb true sCallee).rv := by
                        simp only [sCore, callCore]
                        rw [hVarsA rv, if_neg hrv_nt, exec, exec_tick_run L sMid hMidRun,
                          hVarsC rv, if_neg hrv_np', hguardInert]
                        exact hrv1
                      have hsCoreVar : ∀ i, i ≠ rf → i ≠ rv → sCore.m.vars.getD i 0 = s.m.vars.getD i 0 := by
                        intro i hi1 hi2
                        simp only [sCore, callCore]
                        rw [hVarsA i]
                        by_cases hit : i ∈ temps
                        · rw [if_pos hit]
                          simp only [s_rv, s_rf]
                          rw [getD_set_ne _ rv i _ hi2, getD_set_ne _ rf i _ hi1]
                        · rw [if_neg hit, exec, exec_tick_run L sMid hMidRun, hVarsC i]
                          by_cases hip : i ∈ fn.params
                          · rw [if_pos hip, hMidOut i hit]
                            simp only [s_rv, s_rf]
                            rw [getD_set_ne _ rv i _ hi2, getD_set_ne _ rf i _ hi1]
                          · rw [if_neg hip, hguardInert, hcap.vars i hi1 hi2,
                              exec_preserves_out_of_scope L cb fn.params true sCallee hsC hcbScope i hip,
                              hCOut i hip, hMidOut i hit]
                            simp only [s_rv, s_rf]
                            rw [getD_set_ne _ rv i _ hi2, getD_set_ne _ rf i _ hi1]
                      have hsCoreMem : sCore.m.mem = (exec L cb true sCallee).m.mem := by
                        simp only [sCore, callCore]
                        rw [hMemA, exec, exec_tick_run L sMid hMidRun, hMemC, hguardInert, hcap.mem]
                      have hsCoreClk : sCore.m.clock = (exec L cb true sCallee).m.clock := by
                        simp only [sCore, callCore]
                        rw [hClkA, exec, exec_tick_run L sMid hMidRun, hClkC, hguardInert, hcap.clock]
                      have hsAfter : exec L callBlock true s =
                          { exec L assignRet true sCore with
                            m := { (exec L assignRet true sCore).m with
                              vars := ((exec L assignRet true sCore).m.vars.set rv (s_rf.m.vars[rv]?.getD 0)).set
                                rf (s.m.vars[rf]?.getD 0) } } := by
                        simp only [callBlock]
                        rw [exec_dec_run L rf (.const 0) _ s hrun, hdec1,
                          exec_dec_run L rv (.const 0) _ s_rf hrun, hdec2]
                        rfl
                      have hsAfterRun : (exec L callBlock true s).run = true := by
                        rw [hsAfter]
                        cases rt with
                        | none => exact hsCoreRun
                        | some target =>
                          show (exec L (.assign target (.var rv)) true sCore).run = true
                          rw [exec_assign_run L target (.var rv) sCore hsCoreRun]
                          exact hsCoreRun
                      have hsAfterMem : (exec L callBlock true s).m.mem = (exec L cb true sCallee).m.mem := by
                        rw [hsAfter]
                        cases rt with
                        | none => exact hsCoreMem
                        | some target =>
                          show (exec L (.assign target (.var rv)) true sCore).m.mem = _
                          rw [exec_assign_run L target (.var rv) sCore hsCoreRun]
                          exact hsCoreMem
                      have hsAfterClk : (exec L callBlock true s).m.clock = (exec L cb true sCallee).m.clock := by
                        rw [hsAfter]
                        cases rt with
                        | none => exact hsCoreClk
                        | some target =>
                          show (exec L (.assign target (.var rv)) true sCore).m.clock = _
                          rw [exec_assign_run L target (.var rv) sCore hsCoreRun]
                          exact hsCoreClk
                      -- Finish the `rt = none` and `rt = some target` branches
                      rw [evaluate_call, ← toCrep_ofCrepExps args args' hargs, hevalArgs]
                      simp only [hlc, hcn, Bool.false_eq_true, ↓reduceIte, ecb, fixClock_of_le cbLe,
                        crepCallRet, St.result, hcbRet]
                      have hshCore : sCore.m.Shaped L := exec_shaped L callCore true s_rv hs_rv
                      have hshAsgn : (exec L assignRet true sCore).m.Shaped L :=
                        exec_shaped L assignRet true sCore hshCore
                      cases rt with
                      | none =>
                        have hsAfterVars : ∀ i, (exec L callBlock true s).m.vars.getD i 0 = s.m.vars.getD i 0 := by
                          intro i
                          rw [hsAfter]
                          by_cases hi1 : i = rf
                          · subst hi1
                            rw [getD_set_self _ i _ (by simp [hshAsgn.1]; exact hrf_lt)]
                            rfl
                          · rw [getD_set_ne _ rf i _ hi1]
                            by_cases hi2 : i = rv
                            · subst hi2
                              rw [getD_set_self _ rv _ (hshAsgn.1 ▸ hrv_lt)]
                              simp only [s_rf, List.getD_eq_getElem?_getD]
                              exact getD_set_ne s.m.vars rf rv _ (Ne.symm hrfrv_ne)
                            · rw [getD_set_ne _ rv i _ hi2]
                              exact hsCoreVar i hi1 hi2
                        have hrelNext : Rel L scope (exec L callBlock true s) { cs2 with locals := cs.locals } :=
                          ⟨fun i => by rw [hsAfterVars i]; exact hrel.1 i,
                            by rw [hsAfterMem]; exact (pcb.retrel hcbRet).1.2.2.1,
                            by rw [hsAfterMem]; exact (pcb.retrel hcbRet).1.2.2.2.1,
                            by rw [hsAfterClk]; exact (pcb.retrel hcbRet).1.2.2.2.2⟩
                        obtain ⟨cs3, ec, pc⟩ := inlineCalls_sound L code bound (fuel' + 1) fresh
                          cont cont' scope (exec L callBlock true s) { cs2 with locals := cs.locals }
                          hcont hwf.2 (exec_shaped L callBlock true s hs) hsAfterRun hrelNext
                          (pcb.1.2.2.2.2.2.1.trans hcode) hok
                        exact ⟨cs3, ec, pc.rebase pcb.1 rfl⟩
                      | some target =>
                        simp only [Option.elim, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at htok
                        have htwf : target < L.nvars ∧ target ∈ rv :: rf :: scope :=
                          ⟨hwf.1.2.2.2.2.2.1, hwf.1.2.2.2.2.2.2.1⟩
                        have ht_in_scope : target ∈ scope := by
                          rcases List.mem_cons.mp htwf.2 with h1 | h2
                          · exact absurd h1 htok.1.2
                          · rcases List.mem_cons.mp h2 with h1 | h3
                            · exact absurd h1 htok.1.1
                            · exact h3
                        have hlk_t : lookup target cs.locals = some (.Word (s.m.vars.getD target 0)) := by
                          have := hrel.1 target; rwa [if_pos ht_in_scope] at this
                        simp only [hlk_t]
                        have hsAfterVars : ∀ i, (exec L callBlock true s).m.vars.getD i 0 =
                            if i = target then (exec L cb true sCallee).rv else s.m.vars.getD i 0 := by
                          intro i
                          rw [hsAfter]
                          by_cases hi1 : i = rf
                          · subst hi1
                            have hne_t : i ≠ target := Ne.symm htok.1.1
                            rw [if_neg hne_t, getD_set_self _ i _ (by simp [hshAsgn.1]; exact hrf_lt)]
                            rfl
                          · rw [getD_set_ne _ rf i _ hi1]
                            by_cases hi2 : i = rv
                            · subst hi2
                              have hne_t : rv ≠ target := Ne.symm htok.1.2
                              rw [if_neg hne_t, getD_set_self _ rv _ (hshAsgn.1 ▸ hrv_lt)]
                              simp only [s_rf, List.getD_eq_getElem?_getD]
                              exact getD_set_ne s.m.vars rf rv _ (Ne.symm hrfrv_ne)
                            · rw [getD_set_ne _ rv i _ hi2]
                              simp only [assignRet, exec_assign_run L target (.var rv) sCore hsCoreRun, FExp.eval]
                              by_cases hit : i = target
                              · subst hit
                                rw [if_pos rfl, getD_set_self _ i _ (hshCore.1 ▸ htwf.1), hsCoreRv]
                              · rw [if_neg hit, getD_set_ne _ target i _ hit]
                                exact hsCoreVar i hi1 hi2
                        have hrelNext : Rel L scope (exec L callBlock true s)
                            { cs2 with locals := insert target (.Word (exec L cb true sCallee).rv) cs.locals } :=
                          ⟨fun i => by
                            rw [hsAfterVars i]
                            by_cases hit : i = target
                            · subst hit
                              simp [lookup_insert_self, ht_in_scope]
                            · rw [lookup_insert_ne hit, if_neg hit]
                              exact hrel.1 i,
                            by rw [hsAfterMem]; exact (pcb.retrel hcbRet).1.2.2.1,
                            by rw [hsAfterMem]; exact (pcb.retrel hcbRet).1.2.2.2.1,
                            by rw [hsAfterClk]; exact (pcb.retrel hcbRet).1.2.2.2.2⟩
                        obtain ⟨cs3, ec, pc⟩ := inlineCalls_sound L code bound (fuel' + 1) fresh
                          cont cont' scope (exec L callBlock true s)
                          { cs2 with locals := insert target (.Word (exec L cb true sCallee).rv) cs.locals }
                          hcont hwf.2 (exec_shaped L callBlock true s hs) hsAfterRun hrelNext
                          (pcb.1.2.2.2.2.2.1.trans hcode) hok
                        have ht_mem : target ∈ cs.locals.map Prod.fst :=
                          Classical.byContradiction fun hn => by
                            rw [(lookup_eq_none_iff target cs.locals).mpr hn] at hlk_t; cases hlk_t
                        exact ⟨cs3, ec, pc.rebase pcb.1 (keys_insert_of_mem target _ cs.locals ht_mem)⟩
                    · cases hin
              · cases hin
  | Store32 _ _ | StoreByte _ _ | StoreGlob _ _ | ExtCall _ _ _ _ _ | Raise _ | ShMem _ _ _ =>
    rw [hp] at hin; cases fuel <;> simp [inlineCalls, inlineWith] at hin
termination_by fuel fresh p _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf p)
decreasing_by
  all_goals
    try subst hfl
    try subst hp
    first
    | exact Prod.Lex.left _ _ (by omega)
    | (apply Prod.Lex.right; simp_wf; omega)

/-! ## From a successful source execution to an accepted inlined execution

The inliner's zero-bound loops are deliberate failure guards. `Stmt.Fits` on the output
would therefore rule out real calls. Bound the source clock at each genuine loop instead.
After establishing `ok` for a prefix we can use `inlineCalls_sound` and determinism to
recover its *whole* postcondition, including the caller's locals. -/

private def finishes : Crep.EvalResult → Prop
  | .error _ => False
  | .ok (r, _) => r ≠ some .Error ∧ r ≠ some .TimeOut

private theorem finishes_atom (L : Layout) (sc : List Nat) (p : Stmt) (s : St) (cs : CrepState)
    (hw : p.WF L sc) (hs : s.m.Shaped L) (hr : s.run = true) (ho : s.m.ok = true)
    (hl : Rel L sc s cs) (hf : p.Fits s.m.clock.toNat) (h : finishes (Crep.evaluate p.toCrep cs)) :
    (exec L p true s).m.ok = true := by
  cases he : Crep.evaluate p.toCrep cs with
  | error _ => rw [he] at h; exact False.elim h
  | ok q =>
    obtain ⟨r, t⟩ := q
    rw [he] at h
    rcases exec_classify L sc p s cs t r hw hs hr ho hl hf he with h' | he' | ht
    · exact h'.1
    · exact absurd he' h.1
    · exact absurd ht h.2

private theorem finishes_loop (L : Layout) (code : List (Name × Crep.Function))
    (fuel fresh bound : Nat) (sc : List Nat) (c : FExp) (p : Crep.Prog) (b : Stmt)
    (hc : expWF L sc c) (hi : inlineCalls code fuel fresh bound p = some b) (hw : b.WF L sc)
    (ihb : ∀ (s : St) (cs : CrepState), s.m.Shaped L → s.run = true → s.m.ok = true → Rel L sc s cs →
      cs.code = code → s.m.clock.toNat ≤ bound → finishes (Crep.evaluate p cs) →
      (exec L b true s).m.ok = true) :
    ∀ (n : Nat) (s : St) (cs : CrepState), s.m.Shaped L → s.run = true → s.m.ok = true → Rel L sc s cs →
      cs.code = code → s.m.clock.toNat ≤ n → n ≤ bound →
      finishes (Crep.evaluate (.While c.toCrep p) cs) →
      (loop L c (exec L b) n true s).m.ok = true := by
  intro n
  induction n with
  | zero =>
    intro s cs _ hr ho hl _ hn _ h
    rw [evaluate_while, eval_rel L sc s cs hl c hc] at h
    rw [loop_zero L c _ s hr]
    have hz : cs.clock = 0 := by rw [hl.2.2.2]; omega
    cases hd : (c.eval L s.m).2 <;> by_cases he : (c.eval L s.m).1 = 0#64 <;>
      simp [hd, he, hz, ho, finishes] at h ⊢
  | succ n ih =>
    intro s cs hs hr ho hl hcode hn hbound h
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s.m).2 = true
    · simp only [eval_defined hl c hc hd] at h
      by_cases hz : (c.eval L s.m).1 = 0
      · rw [loop_succ_exit L c _ (exec_disabled L b) n s hr hz]
        simp [guardSt, ho, hd]
      have hnz : ((c.eval L s.m).1 == 0) = false := by simpa using hz
      have hck : s.m.clock ≠ 0 := by
        intro hzero
        simp only [hnz, hl.2.2.2, hzero, BitVec.toNat_zero, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
        simp [finishes] at h
      have hcn : (cs.clock == 0) = false := by
        have hne : s.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
        simpa [hl.2.2.2] using hne
      simp only [hnz, hcn, Bool.false_eq_true, ↓reduceIte] at h
      have hb : finishes (Crep.evaluate p (Crep.decClock cs)) := by
        cases he : Crep.evaluate p (Crep.decClock cs) with
        | error _ => rw [he] at h; exact h
        | ok q =>
          obtain ⟨r, t⟩ := q
          rw [he] at h
          constructor <;> rintro rfl <;> simp [finishes] at h
      let i := loopIn L c s
      have hiClk : i.m.clock.toNat = s.m.clock.toNat - 1 := toNat_sub_one _ hck
      have hiRel : Rel L sc i (Crep.decClock cs) :=
        ⟨hl.1, hl.2.1, hl.2.2.1, by rw [hiClk, ← hl.2.2.2]; rfl⟩
      have hiOk : i.m.ok = true := by simp only [i, loopIn, ho, hd, Bool.and_true, Bool.true_and]; exact bne_iff_ne.mpr hck
      have okb := ihb i _ hs hr hiOk hiRel hcode (by omega) hb
      obtain ⟨t, he, post⟩ := inlineCalls_sound L code bound fuel fresh p b sc i _
        hi hw hs hr hiRel hcode okb
      have hle := exec_clock_le L b true i okb
      have hct : t.clock ≤ (Crep.decClock cs).clock := by rw [post.clock, hiRel.2.2.2]; exact hle
      rw [loop_succ_live L c _ n s hr hz]
      by_cases hstop : (exec L b true i).ret = true ∨ (exec L b true i).brk = true
      · rw [loop_inert L c _ (exec_disabled L b) n _ _ (by
          rcases hstop with hret | hbrk
          · simp [St.run, loopOut, ← show i = loopIn L c s from rfl, hret]
          · simp [← show i = loopIn L c s from rfl, hbrk])]
        exact okb
      simp only [not_or, Bool.not_eq_true] at hstop
      obtain ⟨hrt, hbr⟩ := hstop
      rw [he] at h
      change (loop L c _ n (!(exec L b true i).brk) (loopOut (exec L b true i))).m.ok = true
      rw [hbr, Bool.not_false]
      refine ih _ t (exec_shaped L b true i hs) (by simp [St.run, loopOut, hrt]) okb
        (post.rel hrt).1 (post.1.2.2.2.2.2.1.trans hcode) ?_ (by omega) ?_
      · show (exec L b true i).m.clock.toNat ≤ n
        omega
      · cases hc' : (exec L b true i).cnt <;>
          simpa [St.result, hrt, hbr, hc', fixClock_of_le hct] using h
    · simp [eval_undefined hl c hc (by simpa using hd), finishes] at h

/-- Run the same non-tail call with an empty continuation to recover its restored state. -/
private theorem after_call (rt : Option Nat) (k : Crep.Prog) (f : Name) (args : List Crep.Exp)
    (cs mid : CrepState)
    (h : Crep.evaluate (.Call (some (rt, .Skip, none)) f args) cs = .ok (none, mid)) :
    Crep.evaluate (.Call (some (rt, k, none)) f args) cs = Crep.evaluate k mid := by
  rw [evaluate_call] at h ⊢
  cases ha : Crep.evalList cs args with
  | none => rw [ha] at h; cases h
  | some vs =>
    rw [ha] at h
    cases hl : Crep.lookupCode cs.code f vs with
    | none => simp [hl] at h
    | some q =>
      obtain ⟨b, ls⟩ := q
      simp only [hl] at h ⊢
      split at h
      · cases h
      · rename_i hn
        rw [if_neg hn]
        cases he : Crep.evaluate b { Crep.decClock cs with locals := ls } with
        | error _ => rw [he] at h; cases h
        | ok q =>
          obtain ⟨r, t⟩ := q
          rw [he] at h
          cases r with
          | none => cases h
          | some r =>
            cases r <;> try cases h
            cases rt with
            | none =>
              simp only [crepCallRet, evaluate_skip, Except.ok.injEq, Prod.mk.injEq, true_and] at h
              subst mid; rfl
            | some v =>
              cases hv : lookup v cs.locals <;> simp [crepCallRet, hv, evaluate_skip] at h ⊢
              subst mid; rfl

/-- A successful call has evaluated all its arguments and has fuel for the call tick. -/
private theorem call_ready {rp : Option Crep.ReturnPart} {f : Name} {args : List Crep.Exp}
    {cs : CrepState} (h : finishes (Crep.evaluate (.Call rp f args) cs)) :
    (Crep.evalList cs args).isSome = true ∧ cs.clock ≠ 0 := by
  rw [evaluate_call] at h
  cases he : Crep.evalList cs args with
  | none => simp [he, finishes] at h
  | some vs =>
    refine ⟨rfl, ?_⟩
    intro hz
    cases hl : Crep.lookupCode cs.code f vs with
    | none => simp [he, hl, finishes] at h
    | some pr => obtain ⟨b, ls⟩ := pr; simp [he, hl, hz, finishes] at h

/-- The same argument/parameter frame serves a tail call and a returning call. Only the
wrapper around the callee differs. The wrapper may rely on untouched slots (the return
flag starts at zero). -/
private theorem call_frame_ok (L : Layout) (code : List (Name × Crep.Function))
    (bound fuel fresh : Nat) (f : Name) (fn : Crep.Function) (cb inner : Stmt) (tail : Bool)
    (rp : Option Crep.ReturnPart) (args : List FExp) (temps sc : List Nat)
    (s frame : St) (cs : CrepState)
    (hfn : lookup f code = some fn) (hi : inlineCalls code fuel fresh bound fn.body = some cb)
    (hpnd : fn.params.Nodup) (hplen : fn.params.length = args.length)
    (hpt : ∀ p ∈ fn.params, p ∉ temps)
    (htlen : temps.length = args.length) (htnd : temps.Nodup) (htlt : ∀ t ∈ temps, t < L.nvars)
    (hdis : ∀ t ∈ temps, ∀ e ∈ args, e.usesVar t = false)
    (haw : ∀ e ∈ args, expWF L sc e) (ha : ∀ e ∈ args, e.eval L frame.m = e.eval L s.m)
    (hplt : ∀ p ∈ fn.params, p < L.nvars) (hw : cb.WF L fn.params)
    (hs : frame.m.Shaped L) (hr : frame.run = true) (ho : frame.m.ok = true)
    (hm : frame.m.mem = s.m.mem) (hclk : frame.m.clock = s.m.clock)
    (hl : Rel L sc s cs) (hcode : cs.code = code) (hb : s.m.clock.toNat ≤ bound)
    (h : finishes (Crep.evaluate (.Call rp f (args.map FExp.toCrep)) cs))
    (ih : ∀ (i : St) (t : CrepState), i.m.Shaped L → i.run = true → i.m.ok = true →
      Rel L fn.params i t → t.code = code → i.m.clock.toNat ≤ bound → finishes (Crep.evaluate fn.body t) →
      (exec L cb true i).m.ok = true)
    (wrap : ∀ i : St, i.m.Shaped L → i.run = true →
      (∀ x, x ∉ fn.params → x ∉ temps → i.m.vars.getD x 0 = frame.m.vars.getD x 0) →
      (exec L cb true i).m.ok = true → (exec L cb true i).ret = true →
      (exec L inner true i).m.ok = true ∧ (tail = false → (exec L inner true i).run = true)) :
    let out : St := exec L (bindDecs (temps.zip args)
      (.seq .tick (bindDecs (fn.params.zip (temps.map .var)) inner))) true frame
    out.m.ok = true ∧ (tail = false → out.run = true) := by
  dsimp only
  obtain ⟨hargs, hclock⟩ := call_ready h
  obtain ⟨vs, mid, hvlen, heval, hsm, hrm, hom, hmm, hcm, hts, hout, _, _, hea, hra, _, hba, hca, _⟩ :=
    bindDecs_args_aux L sc s cs hl temps args
      (.seq .tick (bindDecs (fn.params.zip (temps.map .var)) inner)) frame
      htlen htnd htlt hdis haw ha hs hr (.inr ⟨ho, hargs⟩)
  have hnz : mid.m.clock ≠ 0 := by
    intro hz; apply hclock; rw [hl.2.2.2, ← hclk, ← hcm, hz]; rfl
  let tick := entryIn mid
  have ht : tick.m.ok = true := by simp only [tick, entryIn, hom, Bool.true_and]; exact bne_iff_ne.mpr hnz
  obtain ⟨i, hsi, hri, hoi, hmi, hci, hps, hrest, _, _, hep, hrp, _, hbp, hcp, _⟩ :=
    bindDecs_params_aux L fn.params temps vs inner tick (hplen.trans htlen.symm)
      hvlen hpnd hplt hpt hts hsm hrm
  let t := { Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) }
  have hli : Rel L fn.params i t :=
    ⟨lookup_zip_params_in hpnd (by rw [hplen, hvlen, htlen]) hps,
      by rw [hmi]; change cs.memaddrs = addrsFrom _ mid.m.mem.length; rw [hmm, hm]; exact hl.2.1,
      by rw [hmi]; change cs.memory = memFrom _ mid.m.mem; rw [hmm, hm]; exact hl.2.2.1,
      by rw [hci]; show cs.clock - 1 = (mid.m.clock - 1).toNat
         rw [toNat_sub_one _ hnz, hcm, hclk, hl.2.2.2]⟩
  have hbi : i.m.clock.toNat ≤ bound := by
    rw [← hli.2.2.2]; show cs.clock - 1 ≤ bound; rw [hl.2.2.2]; omega
  have hlook : Crep.lookupCode cs.code f (vs.map WordLab.Word) =
      some (fn.body, fn.params.zip (vs.map WordLab.Word)) := by
    simp [Crep.lookupCode, hcode, hfn, (allDistinct_iff_nodup _).mpr hpnd, hplen, hvlen, htlen]
  have hcn : (cs.clock == 0) = false := by simpa using hclock
  rw [evaluate_call] at h
  simp only [heval, hlook, hcn, Bool.false_eq_true, ↓reduceIte] at h
  have hbody : finishes (Crep.evaluate fn.body t) := by
    unfold t
    cases he : Crep.evaluate fn.body { Crep.decClock cs with locals := fn.params.zip (vs.map WordLab.Word) } with
    | error _ => rw [he] at h; exact h
    | ok q =>
      obtain ⟨r, u⟩ := q
      rw [he] at h
      constructor <;> rintro rfl <;> simp [crepCallRet, finishes] at h
  have ok := ih i t hsi hri (hoi.trans ht) hli hcode hbi hbody
  obtain ⟨u, he, _⟩ := inlineCalls_sound L code bound fuel fresh fn.body cb fn.params i t
    hi hw hsi hri hli hcode ok
  have ret : (exec L cb true i).ret = true := by
    unfold t at he
    rw [he] at h
    cases hr' : (exec L cb true i).ret with
    | true => rfl
    | false =>
      cases hb' : (exec L cb true i).brk <;> cases hc' : (exec L cb true i).cnt <;>
        simp [St.result, hr', hb', hc', crepCallRet, finishes] at h
  obtain ⟨hok, hrun⟩ := wrap i hsi hri (fun x hx hy => (hrest x hx).trans (hout x hy)) ok ret
  constructor
  · rw [hea, exec, exec_tick_run L mid hrm]
    exact hep.trans hok
  · intro ht'
    unfold St.run
    rw [hra, hba, hca, exec, exec_tick_run L mid hrm]
    unfold tick at hrp hbp hcp
    simp only [entryIn] at hrp hbp hcp
    rw [hrp, hbp, hcp]
    exact hrun ht'

set_option maxHeartbeats 2000000 in
private theorem inline_ok (L : Layout) (code : List (Name × Crep.Function)) (bound : Nat) :
    ∀ (fuel fresh : Nat) (p : Crep.Prog) (stmt : Stmt) (scope : List Nat),
      inlineCalls code fuel fresh bound p = some stmt → stmt.WF L scope →
      ∀ (s : St) (cs : CrepState), s.m.Shaped L → s.run = true → s.m.ok = true →
        Rel L scope s cs → cs.code = code → s.m.clock.toNat ≤ bound →
        finishes (Crep.evaluate p cs) → (exec L stmt true s).m.ok = true := by
  intro fuel fresh p stmt scope hin hwf s cs hs hrun hok hrel hcode hbound h
  cases hp : p with
  | Skip | Break | Continue | Tick =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith, Option.some.injEq] at hin
    subst hin
    exact finishes_atom L scope _ s cs hwf hs hrun hok hrel trivial h
  | Assign i e | Return e =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith, Option.map_eq_some_iff] at hin
    obtain ⟨e', he', rfl⟩ := hin
    rw [← FExp.toCrep_ofCrep e e' he'] at h
    exact finishes_atom L scope _ s cs hwf hs hrun hok hrel trivial h
  | Store a v =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith] at hin
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> simp [ha, hv] at hin
    subst hin
    rw [← FExp.toCrep_ofCrep a _ ha, ← FExp.toCrep_ofCrep v _ hv] at h
    exact finishes_atom L scope _ s cs hwf hs hrun hok hrel trivial h
  | Seq a b =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith] at hin
    cases ha : inlineWith (fun f => lookup f code) fuel fresh bound a <;>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b <;> simp [ha, hb] at hin
    rename_i a' b'
    subst hin
    rw [evaluate_seq] at h
    have hfa : finishes (Crep.evaluate a cs) := by
      cases he : Crep.evaluate a cs with
      | error _ => rw [he] at h; exact h
      | ok q =>
        obtain ⟨r, t⟩ := q
        rw [he] at h
        constructor <;> rintro rfl <;> simp [finishes] at h
    have oka := inline_ok L code bound fuel fresh a a' scope ha hwf.1 s cs hs hrun hok
      hrel hcode hbound hfa
    rw [exec]
    by_cases hr : (exec L a' true s).run = true
    · obtain ⟨t, he, post⟩ := inlineCalls_sound L code bound fuel fresh a a' scope s cs
        ha hwf.1 hs hrun hrel hcode oka
      have hle := exec_clock_le L a' true s oka
      have hct : t.clock ≤ cs.clock := by rw [post.clock, hrel.2.2.2]; exact hle
      rw [he, result_of_run hr] at h
      simp only [fixClock_of_le hct] at h
      exact inline_ok L code bound fuel fresh b b' scope hb hwf.2 _ t (exec_shaped L a' true s hs)
        hr oka (post.rel (flags_of_run hr).1).1 (post.1.2.2.2.2.2.1.trans hcode) (Nat.le_trans hle hbound) h
    · rw [exec_inert L _ _ _ (by simpa using hr)]
      exact oka
  | If c t e =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith] at hin
    cases hc : FExp.ofCrep c <;>
      cases ht : inlineWith (fun f => lookup f code) fuel fresh bound t <;>
      cases he : inlineWith (fun f => lookup f code) fuel fresh bound e <;> simp [hc, ht, he] at hin
    rename_i c' t' e'
    subst hin
    rw [← FExp.toCrep_ofCrep c c' hc, evaluate_if] at h
    cases hd : (c'.eval L s.m).2 with
    | false => simp [eval_undefined hrel c' hwf.1 hd, finishes] at h
    | true =>
      have hok0 : (guardSt L c' s).m.ok = true := by simp [guardSt, hok, hd]
      by_cases hz : (c'.eval L s.m).1 = 0
      · simp [eval_defined hrel c' hwf.1 hd, hz] at h
        rw [exec_ite_zero L c' t' e' s hrun hz]
        exact inline_ok L code bound fuel fresh e e' scope he hwf.2.2 _ cs hs hrun hok0 hrel hcode hbound h
      · have hnz : ((c'.eval L s.m).1 != 0) = true := bne_iff_ne.mpr hz
        simp only [eval_defined hrel c' hwf.1 hd, hnz, ↓reduceIte] at h
        rw [exec_ite_nonzero L c' t' e' s hrun hz]
        exact inline_ok L code bound fuel fresh t t' scope ht hwf.2.1 _ cs hs hrun hok0 hrel hcode hbound h
  | While c b =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith] at hin
    cases hc : FExp.ofCrep c <;>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b <;> simp [hc, hb] at hin
    rename_i c' b'
    subst hin
    rw [← FExp.toCrep_ofCrep c c' hc] at h
    exact finishes_loop L code fuel fresh bound scope c' b b' hwf.1 hb hwf.2
      (inline_ok L code bound fuel fresh b b' scope hb hwf.2)
      bound s cs hs hrun hok hrel hcode hbound (Nat.le_refl _) h
  | Dec v e b =>
    rw [hp] at hin h
    simp only [inlineCalls, inlineWith] at hin
    cases he : FExp.ofCrep e <;>
      cases hb : inlineWith (fun f => lookup f code) fuel fresh bound b <;> simp [he, hb] at hin
    rename_i e' b'
    subst hin
    rw [← FExp.toCrep_ofCrep e e' he, evaluate_dec] at h
    cases hd : (e'.eval L s.m).2 with
    | false => simp [eval_undefined hrel e' hwf.2.1 hd, finishes] at h
    | true =>
      simp only [eval_defined hrel e' hwf.2.1 hd] at h
      rw [exec_dec_run L v e' b' s hrun]
      refine inline_ok L code bound fuel fresh b b' (v :: scope) hb hwf.2.2 (decIn L v e' s)
        _ ⟨by simp [decIn, hs.1], hs.2⟩ hrun (by simp [decIn, hok, hd])
        (rel_decIn v e' hrel (hs.1 ▸ hwf.1)) hcode hbound ?_
      cases heval : Crep.evaluate b { cs with locals := Pancake.insert v (.Word (e'.eval L s.m).1) cs.locals } with
      | error _ => rw [heval] at h; exact h
      | ok q => obtain ⟨r, t⟩ := q; rw [heval] at h; exact h
  | Call rp f args =>
    rw [hp] at hin h
    cases hfl : fuel with
    | zero => rw [hfl] at hin; simp [inlineCalls, inlineWith] at hin
    | succ fuel' =>
      rw [hfl] at hin
      cases rp with
      | none =>
        simp only [inlineCalls, inlineWith] at hin
        cases hargs : ofCrepExps args with
        | none => simp [hargs] at hin
        | some args' =>
          cases hfn : lookup f code with
          | none => simp [hargs, hfn] at hin
          | some fn =>
            simp only [hargs, hfn] at hin
            split at hin
            · rename_i hcond
              cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + args'.length) bound fn.body with
              | none => simp [hcb] at hin
              | some cb =>
                simp only [hcb] at hin
                split at hin
                · rename_i hcbOk
                  simp only [Option.some.injEq] at hin; subst hin
                  simp only [uniqueParams, freshArgs, freshParams, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hcbOk
                  obtain ⟨⟨⟨hdist, hplen⟩, hpdisj⟩, hargdisj⟩ := hcond
                  obtain ⟨hbrks, hcbScope⟩ := hcbOk
                  have hpnd : fn.params.Nodup := (allDistinct_iff_nodup _).mp hdist
                  let temps := genList fresh args'.length
                  have htlen : temps.length = args'.length := length_genList fresh args'.length
                  have htnd : temps.Nodup := nodup_genList fresh args'.length
                  obtain ⟨htlt, hargwf, hinInner⟩ := bindDecs_wf_args L temps args' _ scope htlen
                    (fun t ht e he => hargdisj t ht e he) hwf

                  obtain ⟨hplt, hinner⟩ := bindDecs_inLayout_params L fn.params (temps.map .var) _
                    (by simp [hplen, htlen]) hinInner.2
                  have hw := stmtWF_of_inLayout_inScope L cb fn.params hinner.1 hcbScope
                  rw [← toCrep_ofCrepExps args args' hargs] at h
                  refine (call_frame_ok L code bound fuel' (fresh + args'.length) f fn cb
                    (.seq cb (.while 0 (.const 1) .skip)) true none args' temps scope s s cs hfn hcb
                    hpnd hplen (fun p hp => by simpa using hpdisj p hp) htlen htnd htlt hargdisj
                    hargwf (fun _ _ => rfl) hplt hw hs hrun hok rfl rfl hrel hcode hbound h
                    (inline_ok L code bound fuel' (fresh + args'.length) fn.body cb fn.params hcb hw) ?_).1
                  intro i _ _ _ ok ret
                  rw [exec, exec_inert L _ _ _ (by simp [St.run, ret])]
                  exact ⟨ok, by simp⟩
                · cases hin
            · cases hin
      | some rp =>
        obtain ⟨rt, cont, hdl⟩ := rp
        cases hdl with
        | some _ => simp [inlineCalls, inlineWith] at hin
        | none =>
          unfold inlineCalls inlineWith at hin
          cases hargs : ofCrepExps args with
          | none => simp [hargs] at hin
          | some args' =>
            cases hfn : lookup f code with
            | none => simp [hargs, hfn] at hin
            | some fn =>
              simp only [hargs, hfn] at hin
              split at hin
              · rename_i hcond
                cases hcb : inlineWith (fun f => lookup f code) fuel' (fresh + 2 + args'.length) bound fn.body with
                | none => simp [hcb] at hin
                | some cb =>
                  cases hcont : inlineWith (fun f => lookup f code) (fuel' + 1) fresh bound cont with
                  | none => simp [hcb, hcont] at hin
                  | some cont' =>
                    simp only [hcb, hcont] at hin
                    split at hin
                    · rename_i hcbOk
                      simp only [Option.some.injEq] at hin; subst hin
                      have hcond' := hcond
                      have hcbOk' := hcbOk
                      simp only [uniqueParams, freshArgs, freshParams, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hcond hcbOk
                      obtain ⟨⟨⟨⟨⟨⟨⟨hdist, hplen⟩, htok⟩, hrf_np⟩, hrv_np⟩, hpdisj⟩, harg_rfrv⟩, hargdisj⟩ := hcond
                      obtain ⟨⟨⟨hbrks, hcb_rf⟩, hcb_rv⟩, hcbScope⟩ := hcbOk
                      have hpnd : fn.params.Nodup := (allDistinct_iff_nodup _).mp hdist
                      let rf := fresh
                      let rv := fresh + 1
                      let temps := genList (fresh + 2) args'.length
                      have htlen : temps.length = args'.length := length_genList _ _
                      have htnd : temps.Nodup := nodup_genList _ _
                      have hrf_lt : rf < L.nvars := hwf.1.1
                      have hrv_lt : rv < L.nvars := hwf.1.2.2.1
                      have hrfrv_ne : rf ≠ rv := by simp [rf, rv]
                      have hrf_nt : rf ∉ temps := by
                        simp only [temps, mem_genList, rf]; omega
                      let s_rf : St := { s with m := { s.m with vars := s.m.vars.set rf 0#64 } }
                      have hs_rf : s_rf.m.Shaped L := ⟨by simp [s_rf, hs.1], hs.2⟩
                      have hdec1 : decIn L rf (.const 0) s = s_rf := by
                        rcases s with ⟨⟨vs_, mm_, ck_, ok_⟩, rt_, rv_, bk_, ct_⟩
                        simp [decIn, s_rf, FExp.eval]
                      let s_rv : St := { s_rf with m := { s_rf.m with vars := s_rf.m.vars.set rv 0#64 } }
                      have hs_rv : s_rv.m.Shaped L := ⟨by simp [s_rv, hs_rf.1], hs_rf.2⟩
                      have hdec2 : decIn L rv (.const 0) s_rf = s_rv := by
                        rcases s_rf with ⟨⟨vs_, mm_, ck_, ok_⟩, rt_, rv_, bk_, ct_⟩
                        simp [decIn, s_rv, FExp.eval]
                      have hwfCore := hwf.1.2.2.2.2.1
                      obtain ⟨htlt, hargwf2, hinInner⟩ := bindDecs_wf_args L temps args' _
                        (rv :: rf :: scope) htlen (fun t ht e he => hargdisj t ht e he) hwfCore
                      have hargwf : ∀ e ∈ args', expWF L scope e := fun e he =>
                        expWF_drop L rf scope e
                          (expWF_drop L rv (rf :: scope) e (hargwf2 e he) (harg_rfrv e he).2)
                          (harg_rfrv e he).1
                      have hargEq : ∀ e ∈ args', e.eval L s_rv.m = e.eval L s.m := fun e he =>
                        FExp.eval_congr_vars L s_rv.m s.m rfl e fun i hi => by
                          have h1 : i ≠ rv := by rintro rfl; rw [(harg_rfrv e he).2] at hi; cases hi
                          have h2 : i ≠ rf := by rintro rfl; rw [(harg_rfrv e he).1] at hi; cases hi
                          simp only [s_rv, s_rf]
                          rw [getD_set_ne _ rv i _ h1, getD_set_ne _ rf i _ h2]
                      obtain ⟨hplt, hinCapSeq⟩ := bindDecs_inLayout_params L fn.params (temps.map .var) _
                        (by simp [hplen, htlen]) hinInner.2
                      let innerBody : Stmt := .seq (captureRet rf rv cb)
                        (.ite (.cmp .Equal (.var rf) (.const 0)) (.while 0 (.const 1) .skip) .skip)
                      let callCore : Stmt :=
                        bindDecs (temps.zip args')
                          (.seq .tick (bindDecs (fn.params.zip (temps.map .var)) innerBody))
                      let assignRet : Stmt := match (generalizing := false) rt with
                        | none => .skip
                        | some target => .assign target (.var rv)
                      let callBlock : Stmt := .dec rf (.const 0) (.dec rv (.const 0) (.seq callCore assignRet))
                      let sCore : St := exec L callCore true s_rv

                      have hw := stmtWF_of_inLayout_inScope L cb fn.params
                        (inLayout_of_captureRet L rf rv cb hinCapSeq.1) hcbScope
                      have hskip : inlineCalls code (fuel' + 1) fresh bound
                          (.Call (some (rt, .Skip, none)) f args) = some (.seq callBlock .skip) := by
                        unfold inlineCalls inlineWith
                        simp only [hargs, hfn, hcond', ↓reduceIte, hcb, inlineWith, hcbOk']
                        rfl
                      have hcore : sCore.m.ok = true ∧ (false = false → sCore.run = true) := by
                        rw [← toCrep_ofCrepExps args args' hargs] at h
                        refine call_frame_ok L code bound fuel' (fresh + 2 + args'.length) f fn cb
                          innerBody false (some (rt, cont, none)) args' temps scope s s_rv cs hfn hcb
                          hpnd hplen (fun p hp => by simpa using hpdisj p hp) htlen htnd htlt hargdisj
                          hargwf hargEq hplt hw hs_rv hrun hok rfl rfl hrel hcode hbound h
                          (inline_ok L code bound fuel' (fresh + 2 + args'.length) fn.body cb fn.params hcb hw) ?_
                        intro i hi hri hvars ok ret
                        have hz : i.m.vars.getD rf 0 = 0 := by
                          rw [hvars rf (by simpa [rf] using hrf_np) hrf_nt]
                          simp only [s_rv, s_rf]
                          rw [getD_set_ne _ rv rf _ hrfrv_ne]
                          exact getD_set_self _ _ _ (hs.1 ▸ hrf_lt)
                        have cap := captureRet_exec L rf rv hrfrv_ne hrf_lt hrv_lt cb true i i
                          hcb_rf hcb_rv (flags_of_run hri).1 (capRel_refl hi (flags_of_run hri).1 hz)
                        obtain ⟨hflag, _, hbr, hcnt⟩ := cap.ret_true ret
                        have hr : (exec L (captureRet rf rv cb) true i).run = true := by
                          simp [St.run, cap.tret, hbr, hcnt]
                        have hc : (FExp.cmp .Equal (.var rf) (.const 0)).eval L
                            (exec L (captureRet rf rv cb) true i).m = (0#64, true) := by
                          simp only [FExp.eval, hflag, wordCmp, boolWord]; decide
                        unfold innerBody
                        rw [exec, exec_ite_zero L _ _ _ _ hr (by rw [hc]; rfl)]
                        exact ⟨by simp only [exec, guardSt, hc, cap.ok, ok, Bool.and_true], fun _ => hr⟩
                      have hafter : (exec L callBlock true s).m.ok = true ∧
                          (exec L callBlock true s).run = true := by
                        unfold callBlock
                        rw [exec_dec_run L rf (.const 0) _ s hrun, hdec1,
                          exec_dec_run L rv (.const 0) _ s_rf hrun, hdec2]
                        change (exec L assignRet true sCore).m.ok = true ∧ (exec L assignRet true sCore).run = true
                        cases rt with
                        | none => exact ⟨hcore.1, hcore.2 rfl⟩
                        | some target =>
                          simp only [assignRet, exec_assign_run L target (.var rv) sCore (hcore.2 rfl), FExp.eval]
                          exact ⟨by simp [hcore.1], hcore.2 rfl⟩
                      obtain ⟨mid, he, post⟩ := inlineCalls_sound L code bound (fuel' + 1) fresh _ _ scope
                        s cs hskip ⟨hwf.1, trivial⟩ hs hrun hrel hcode hafter.1
                      change Crep.evaluate _ cs = .ok ((exec L callBlock true s).result, mid) at he
                      rw [result_of_run hafter.2] at he
                      rw [after_call rt cont f args cs mid he] at h
                      exact inline_ok L code bound (fuel' + 1) fresh cont cont' scope hcont hwf.2
                        (exec L callBlock true s) mid (exec_shaped L _ _ _ hs) hafter.2 hafter.1
                        (post.rel (flags_of_run hafter.2).1).1 (post.1.2.2.2.2.2.1.trans hcode)
                        (Nat.le_trans (exec_clock_le L callBlock true s hafter.1) hbound) h
                    · cases hin
              · cases hin
  | Store32 _ _ | StoreByte _ _ | StoreGlob _ _ | ExtCall _ _ _ _ _ | Raise _ | ShMem _ _ _ =>
    rw [hp] at hin; cases fuel <;> simp [inlineCalls, inlineWith] at hin
termination_by fuel fresh p _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf p)
decreasing_by
  all_goals
    try subst hfl
    try subst hp
    first
    | exact Prod.Lex.left _ _ (by omega)
    | (apply Prod.Lex.right; simp_wf; omega)

/-! ## Multi-function panLang entry compilation and end-to-end soundness -/

/-- Compile a multi-function panLang program to crepLang and inline all acyclic internal calls in
`start`'s body into a single call-free `Proc.Stmt`. -/
def panEntryInline (code : List (Name × Pan.Function)) (start : Name)
    (fuel fresh bound : Nat) : Option (List Nat × Stmt) :=
  let crepCode := compileToCrep code
  match lookup start crepCode with
  | some fn => (inlineCalls crepCode fuel fresh bound fn.body).map fun body => (fn.params, body)
  | none => none

private theorem compiled_params_nodup (code : List (Name × Pan.Function)) (start : Name)
    (fn : Crep.Function) (hfn : lookup start (compileToCrep code) = some fn) : fn.params.Nodup := by
  have key : ∀ (funcs : List (Name × List Pan.Param)) (eids : List (Name × Word))
      (c : List (Name × Pan.Function)),
      lookup start (c.map (compileFunction funcs eids)) = some fn → fn.params.Nodup := by
    intro funcs eids c
    induction c with
    | nil => intro hl; simp [lookup] at hl
    | cons hd tl ih =>
      intro hl; simp only [List.map_cons, compileFunction, lookup] at hl
      split at hl
      · simp only [Option.some.injEq] at hl; subst hl; exact nodup_genList _ _
      · exact ih hl
  exact key _ _ code hfn

/-- **End-to-end soundness for multi-function Pancake programs with internal calls.** -/
theorem pan_inline_sound (code : List (Name × Pan.Function)) (start : Name)
    (fuel fresh bound : Nat) (params : List Nat) (body : Stmt)
    (hentry : panEntryInline code start fuel fresh bound = some (params, body))
    (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  unfold panEntryInline at hentry
  cases hfn : lookup start (compileToCrep code) with
  | none => simp [hfn] at hentry
  | some fn =>
    simp only [hfn, Option.map_eq_some_iff, Prod.mk.injEq] at hentry
    obtain ⟨b, hbInl, hp, rfl⟩ := hentry
    have hnd : params.Nodup := by
      rw [← hp]
      exact compiled_params_nodup code start fn hfn
    have hbw : b.BoundsWord := inlineCalls_boundsWord (compileToCrep code) bound hbound fuel fresh fn.body b hbInl
    have hreg := compileRegion_sound (entryRegion L b)
      (entryRegion_isWord_scope L params b hwf hbw) hcost
      (encodeP L sIn) (encodeP_lt L sIn) (encodeP L sOut) (encodeP_lt L sOut) wit hsat
    rw [entryRegion_eval_scope L params b sIn hin hwf hbw] at hreg
    have heq : sOut = execEntry L b sIn := encodeP_inj hout (execEntry_shaped L b sIn hin) hreg
    subst heq
    have h' : ((exec L b true (entryIn sIn)).m.ok && (exec L b true (entryIn sIn)).ret) = true := hok
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h2, hr2⟩ := h'
    have h1 := exec_ok_mono L b _ _ h2
    simp only [entryIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    have hck : sIn.m.clock ≠ 0 := h1.2
    have hck' : sIn.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
    have hcn : ((crepOf s code).clock == 0) = false := by simpa [crepOf, hholds.1.2.2] using hck'
    have hrel1 : Rel L params (entryIn sIn)
        { Crep.decClock (crepOf s code) with locals := params.zip (args.map WordLab.Word) } :=
      ⟨lookup_zip_params_in hnd hholds.2.1 hholds.2.2, hholds.1.1, hholds.1.2.1, by
        show (crepOf s code).clock - 1 = (sIn.m.clock - 1).toNat
        rw [toNat_sub_one _ hck]; exact congrArg (· - 1) hholds.1.2.2⟩
    obtain ⟨cs2, ecb, pcb⟩ := inlineCalls_sound L (compileToCrep code) bound fuel fresh fn.body b
      params (entryIn sIn) _ hbInl hwf hin hrun hrel1 rfl h2
    have cbLe : cs2.clock ≤ ({ Crep.decClock (crepOf s code) with locals := params.zip (args.map WordLab.Word) } : CrepState).clock := by
      rw [pcb.clock, hrel1.2.2.2]; exact exec_clock_le L b true _ h2
    have hcrep : Crep.evaluate (.Call none start (args.map .Const)) (crepOf s code) =
        .ok (some (.Return (.Word (execEntry L b sIn).rv)), Crep.emptyLocals cs2) := by
      rw [evaluate_call_tail, evalList_consts]
      have hlc : Crep.lookupCode (crepOf s code).code start (args.map WordLab.Word) =
          some (fn.body, params.zip (args.map WordLab.Word)) := by
        simp [crepOf, Crep.lookupCode, hfn, hp, (allDistinct_iff_nodup _).mpr hnd, hholds.2.1]
      simp only [hlc, hcn, Bool.false_eq_true, ↓reduceIte, ecb, fixClock_of_le cbLe,
        St.result, hr2]
      rfl
    obtain ⟨res1, t1, hcrep', hrel1', hres1⟩ := compile_prog_correct_params code start args s
      (crepOf s code) res s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals
      hready.localised hready.events hready.eshapes hev hres
    rw [hcrep] at hcrep'
    injection hcrep' with e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    subst e1 e2
    obtain ⟨v, hv, hw⟩ := res_rel_return hres1
    obtain ⟨m1, m2, _, m4, _⟩ := hrel1'
    have hret := (pcb.retrel hr2).1.2.2
    exact ⟨v, hv, hw, m2.trans hret.1, m1.trans hret.2.1, m4.trans hret.2.2⟩

private theorem finishes_of_res_rel {ctxt : Context} {t t1 : CrepState} {s1 : PanState}
    {r : Option PanResult} {r' : Option CrepResult}
    (hr : res_rel ctxt t s1 t1 r r') (ht : r ≠ some .TimeOut) :
    r' ≠ some .Error ∧ r' ≠ some .TimeOut := by
  cases r with
  | none => rw [hr.1]; simp
  | some r =>
    cases r with
    | Error => exact False.elim hr
    | TimeOut => exact absurd rfl ht
    | Break | Continue => rw [hr.1]; simp
    | Return _ => exact res_rel_return_not hr
    | FinalFFI ev => rw [show r' = some (.FinalFFI ev) from hr]; simp
    | Exception e v =>
      simp only [res_rel] at hr
      split at hr
      · contradiction
      · rw [hr.1]; simp

/-- No multiword result is lost. Such a return would have to populate globals,
which the accepted fragment leaves empty. Zero-width values have the ABI word 0. -/
private theorem inline_return_exact {ctxt : Context} {t t1 : CrepState} {s1 : PanState}
    {r : Option PanResult} {w : Word} (hg : t1.globals = [])
    (hr : res_rel ctxt t s1 t1 r (some (.Return (.Word w)))) :
    ∃ v, r = some (.Return v) ∧
      (Pan.flatten v = [.Word w] ∨ (Pan.flatten v = [] ∧ w = 0)) := by
  obtain ⟨v, rfl, _⟩ := res_rel_return hr
  refine ⟨v, rfl, ?_⟩
  have hlen := Pan.length_flatten v
  cases he : Pan.flatten v with
  | nil =>
    rw [he] at hlen
    have hz := hr.1 hlen.symm
    simp at hz
    exact .inr ⟨rfl, hz⟩
  | cons a rest =>
    rw [he] at hlen
    cases rest with
    | nil =>
      have ho := hr.2.1 hlen.symm
      simp [he] at ho
      exact .inl (by rw [ho])
    | cons b bs =>
      have hm := (hr.2.2 (by simp at hlen; omega)).2.1
      have hex : some a ∈ globals_lookup t1 v := by rw [hm, he]; simp
      simp [globals_lookup, hg, lookup] at hex

/-- **Forward soundness for acyclic internal calls.** The depth check is the successful
`panEntryInline`. Only the clock after the entry tick needs to fit the loop bound.
No target acceptance, supplied witness or translation success is assumed. The observable
return is the complete flattened panLang value. The inlined machine has no FFI operations. -/
theorem CallInline.pan_sound_strong (code : List (Name × Pan.Function)) (start : Name)
    (fuel fresh bound : Nat) (params : List Nat) (body : Stmt)
    (hentry : panEntryInline code start fuel fresh bound = some (params, body))
    (L : Layout) (hwf : body.WF L params) (args : List Word) (sIn : St)
    (hin : sIn.m.Shaped L) (hrun : sIn.run = true) (hok : sIn.m.ok = true)
    (hbound : sIn.m.clock.toNat - 1 ≤ bound)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1))
    (hres : res ≠ some .Error) (ht : res ≠ some .TimeOut) :
    let out := execEntry L body sIn
    out.m.ok = true ∧ out.ret = true ∧
    (∃ v, res = some (.Return v) ∧
      (Pan.flatten v = [.Word out.rv] ∨ (Pan.flatten v = [] ∧ out.rv = 0))) ∧
    s1.memaddrs = addrsFrom L.base out.m.mem.length ∧ s1.memory = memFrom L.base out.m.mem ∧
    s1.clock = out.m.clock.toNat ∧ s1.ffi = s.ffi ∧ s1.io_events = s.io_events := by
  obtain ⟨res1, t1, he, hr, hrr⟩ := compile_prog_correct_params code start args s
    (crepOf s code) res s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals
    hready.localised hready.events hready.eshapes hev hres
  have hf : finishes (Crep.evaluate (.Call none start (args.map .Const)) (crepOf s code)) := by
    rw [he]; exact finishes_of_res_rel hrr ht
  have hck : sIn.m.clock ≠ 0 := by
    intro hz; apply (call_ready hf).2; simp [crepOf, hholds.1.2.2, hz]
  unfold panEntryInline at hentry
  cases hfn : lookup start (compileToCrep code) with
  | none => simp [hfn] at hentry
  | some fn =>
    simp only [hfn, Option.map_eq_some_iff, Prod.mk.injEq] at hentry
    obtain ⟨b, hi, hp, rfl⟩ := hentry
    have hnd : params.Nodup := by
      rw [← hp]
      exact compiled_params_nodup code start fn hfn
    have hcn : ((crepOf s code).clock == 0) = false := by
      have hn : sIn.m.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      simpa [crepOf, hholds.1.2.2] using hn
    have hlc : Crep.lookupCode (crepOf s code).code start (args.map WordLab.Word) =
        some (fn.body, params.zip (args.map WordLab.Word)) := by
      simp [crepOf, Crep.lookupCode, hfn, hp, (allDistinct_iff_nodup _).mpr hnd, hholds.2.1]
    let t := { Crep.decClock (crepOf s code) with locals := params.zip (args.map WordLab.Word) }
    have hl : Rel L params (entryIn sIn) t :=
      ⟨lookup_zip_params_in hnd hholds.2.1 hholds.2.2, hholds.1.1, hholds.1.2.1, by
        show (crepOf s code).clock - 1 = (sIn.m.clock - 1).toNat
        rw [toNat_sub_one _ hck]; exact congrArg (· - 1) hholds.1.2.2⟩
    rw [evaluate_call, evalList_consts] at hf he
    simp only [hlc, hcn, Bool.false_eq_true, ↓reduceIte] at hf he
    have hb : finishes (Crep.evaluate fn.body t) := by
      unfold t
      cases hbody : Crep.evaluate fn.body { Crep.decClock (crepOf s code) with
          locals := params.zip (args.map WordLab.Word) } with
      | error _ => rw [hbody] at hf; exact hf
      | ok q =>
        obtain ⟨r, u⟩ := q
        rw [hbody] at hf
        constructor <;> rintro rfl <;> simp [finishes, crepCallRet] at hf
    have ok := inline_ok L (compileToCrep code) bound fuel fresh fn.body b params hi hwf
      (entryIn sIn) t hin hrun (by simp only [entryIn, hok, Bool.true_and]; exact bne_iff_ne.mpr hck) hl rfl
      (by show (sIn.m.clock - 1).toNat ≤ bound; rwa [toNat_sub_one _ hck]) hb
    obtain ⟨u, eb, post⟩ := inlineCalls_sound L (compileToCrep code) bound fuel fresh fn.body b
      params (entryIn sIn) t hi hwf hin hrun hl rfl ok
    have hle : u.clock ≤ t.clock := by rw [post.clock, hl.2.2.2]; exact exec_clock_le L b true _ ok
    unfold t at eb hle
    rw [eb] at hf he
    have ret : (exec L b true (entryIn sIn)).ret = true := by
      cases hrt : (exec L b true (entryIn sIn)).ret with
      | true => rfl
      | false =>
        cases hbr : (exec L b true (entryIn sIn)).brk <;>
          cases hct : (exec L b true (entryIn sIn)).cnt <;>
          simp [St.result, hrt, hbr, hct, finishes, crepCallRet] at hf
    simp only [St.result, ret, ↓reduceIte, crepCallRet, fixClock_of_le hle, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have mem := (post.retrel ret).1.2.2
    obtain ⟨hm, ha, _, hc, _, hffi, hevts, _⟩ := hr
    obtain ⟨hg, _, _, _, _, _, hffi', hevts'⟩ := post.1
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨ok, ret⟩, ret, inline_return_exact (t1 := Crep.emptyLocals u) hg hrr,
      ha.trans mem.1, hm.trans mem.2.1, hc.trans mem.2.2, hffi.trans hffi', hevts.trans hevts'⟩

/-! ## Concrete 3-function example & `#tooth` -/

/-- Three-function Pancake program:
* `add(a, b) { return a + b; }`
* `twice(x) { return add(x, x); }` (tail call)
* `main(x, y) { var t = twice(x); return add(t, y); }` (non-tail `DecCall` + tail call) -/
def multiFnCode : List (Name × Pan.Function) :=
  [ ("add", ⟨[⟨"a", .One⟩, ⟨"b", .One⟩],
      .Return (.Op .Add [.Var .Local "a", .Var .Local "b"])⟩)
  , ("twice", ⟨[⟨"x", .One⟩],
      .Call none "add" [.Var .Local "x", .Var .Local "x"]⟩)
  , ("main", ⟨[⟨"x", .One⟩, ⟨"y", .One⟩],
      .DecCall "t" .One "twice" [.Var .Local "x"]
        (.Call none "add" [.Var .Local "t", .Var .Local "y"])⟩)
  ]

private theorem multiFn_inline (bound : Nat) :
    ∃ body, panEntryInline multiFnCode "main" 3 4 bound = some ([0, 1], body) ∧
      body.WF ⟨12, 1, 0⟩ [0, 1] ∧
      (execEntry ⟨12, 0, 0⟩ body
        ⟨⟨[10#64, 7#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], 20#64, true⟩,
          false, 0, false, false⟩).m.ok = true ∧
      (execEntry ⟨12, 0, 0⟩ body
        ⟨⟨[10#64, 7#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], 20#64, true⟩,
          false, 0, false, false⟩).rv = 27#64 := by
  have hcrepCode : compileToCrep multiFnCode =
      [ ("add", ⟨[0, 1], .Return (.Op .Add [.Var 0, .Var 1])⟩)
      , ("twice", ⟨[0], .Call none "add" [.Var 0, .Var 0]⟩)
      , ("main", ⟨[0, 1], .Dec 2 (.Const 0)
          (.Call (some (some 2, .Call none "add" [.Var 2, .Var 1], none)) "twice" [.Var 0])⟩)
      ] := by
    simp [multiFnCode, compileToCrep, compileFunction, makeVarMap, withShape,
      genList, List.range_succ, Pan.sizeOfShape, compile, compileExp, cexpHeads, wrapRt, retVar,
      lookup, Pancake.insert, expIds, nub]
  have hcode : panEntryInline multiFnCode "main" 3 4 bound =
      some ([0, 1],
        .dec 2 (.const 0)
          (.seq
            (.dec 4 (.const 0) (.dec 5 (.const 0)
              (.seq
                (bindDecs [(6, .var 0)]
                  (.seq .tick
                    (bindDecs [(0, .var 6)]
                      (.seq
                        (captureRet 4 5
                          (bindDecs [(7, .var 0), (8, .var 0)]
                            (.seq .tick
                              (bindDecs [(0, .var 7), (1, .var 8)]
                                (.seq (.ret (.op .Add (.var 0) (.var 1)))
                                  (.while 0 (.const 1) .skip))))))
                        (.ite (.cmp .Equal (.var 4) (.const 0))
                          (.while 0 (.const 1) .skip) .skip)))))
                (.assign 2 (.var 5)))))
            (bindDecs [(4, .var 2), (5, .var 1)]
              (.seq .tick
                (bindDecs [(0, .var 4), (1, .var 5)]
                  (.seq (.ret (.op .Add (.var 0) (.var 1)))
                    (.while 0 (.const 1) .skip))))))) := by
    rw [panEntryInline, hcrepCode]
    simp [lookup, inlineCalls, inlineWith, uniqueParams, freshParams, freshArgs, ofCrepExps, FExp.ofCrep, genList, List.range_succ, allDistinct,
      Stmt.brks, Stmt.usesVar, FExp.usesVar, stmtInScope, expInScope, bindDecs, captureRet]
  exact ⟨_, hcode, (Stmt.wfB_iff _ _ _).mp (by decide), by decide, by decide⟩

/-- End-to-end concrete verification: `main(10, 7) = 2 * 10 + 7 = 27` through `panEntryInline`
and `execEntry`. -/
theorem multiFn_example :
    ∃ body, panEntryInline multiFnCode "main" 3 4 0 = some ([0, 1], body) ∧
      (execEntry ⟨12, 0, 0⟩ body
        ⟨⟨[10#64, 7#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], 20#64, true⟩,
          false, 0, false, false⟩).m.ok = true ∧
      (execEntry ⟨12, 0, 0⟩ body
        ⟨⟨[10#64, 7#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], 20#64, true⟩,
          false, 0, false, false⟩).rv = 27#64 := by
  obtain ⟨b, hb, _, h⟩ := multiFn_inline 0
  exact ⟨b, hb, h⟩

private def multiFnStart : PanState :=
  { locals := [], globals := [], eshapes := [], memaddrs := [0], memory := [(0, .Word 99)],
    sh_memaddrs := [], clock := 4, be := false, base_addr := 0, top_addr := 0,
    code := multiFnCode, ffi := 1, io_events := [⟨.ExtCall "before", [], []⟩] }

private def multiFnInput : St :=
  ⟨⟨[10, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [99], 4, true⟩, false, 0, false, false⟩

/-- A tail call inside a non-tail call followed by a second tail call. Exactly four
ticks are available including entry. The source and target return 27, keep the cell
and the prior event, and finish at clock zero. -/
theorem multiFn_strong_example :
    ∃ body, panEntryInline multiFnCode "main" 3 4 3 = some ([0, 1], body) ∧
      body.WF ⟨12, 1, 0⟩ [0, 1] ∧
      Pan.evaluate (.Call none "main" [.Const 10, .Const 7]) multiFnStart =
        .ok (some (.Return (Pan.valWord 27)), { multiFnStart with clock := 0 }) ∧
      let out := execEntry ⟨12, 1, 0⟩ body multiFnInput
      out.m.ok = true ∧ out.ret = true ∧ out.rv = 27 ∧ out.m.clock.toNat = 0 ∧
      memFrom 0 out.m.mem = multiFnStart.memory := by
  have hev : Pan.evaluate (.Call none "main" [.Const 10, .Const 7]) multiFnStart =
      .ok (some (.Return (Pan.valWord 27)), { multiFnStart with clock := 0 }) := by
    have retEq (e : Pan.Exp) (s : PanState) :
        Pan.evaluate (.Return e) s =
          match Pan.eval s e with
          | some v => if Pan.sizeOfShape (Pan.shapeOf v) ≤ 32 then
              .ok (some (.Return v), Pan.emptyLocals s) else .ok (some .Error, s)
          | none => .ok (some .Error, s) := by
      rw [Pan.evaluate]
      cases Pan.eval s e <;> rfl
    have pair (x y : Word) :
        [Pan.Value.Val (.Word x), .Val (.Word y)].mapM Pan.asWord = some [x, y] := rfl
    simp [retEq, pair, Pancake.wordOp, Pan.sizeOfShape,
      pan_evaluate_call, pan_evaluate_decCall, panCallRet, panDecCallRet,
      multiFnStart, multiFnCode, Pan.evalList, Pan.eval, Pan.valWord, Pan.lookupKVar,
      Pan.lookupCode, lookup, allDistinct, Pan.shapeOf, Pan.shapeEq, Pan.decClock,
      Pan.emptyLocals, Pan.fixClock, Pan.restoreLocal, Pan.setKVar, Pancake.insert]
    all_goals rfl
  have ready : PanReady multiFnCode multiFnStart := by
    refine ⟨rfl, rfl, ?_, by decide, ?_⟩
    · intro item hm
      simp only [multiFnCode, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl
    · intro e; simp [multiFnStart, multiFnCode, lookup, progEids, progEvents, expIds, nub]
  have holds : HoldsParams ⟨12, 1, 0⟩ [0, 1] [10, 7] multiFnInput multiFnStart := by
    refine ⟨⟨rfl, rfl, rfl⟩, rfl, ?_⟩
    intro k hk
    match k with
    | 0 | 1 => rfl
    | _ + 2 => simp at hk; omega
  obtain ⟨b, hb, hw, _⟩ := multiFn_inline 3
  refine ⟨b, hb, hw, hev, ?_⟩
  obtain ⟨ok, ret, ⟨v, hv, hw'⟩, _, hm, hc, _, _⟩ :=
    CallInline.pan_sound_strong multiFnCode "main" 3 4 3 [0, 1] b hb ⟨12, 1, 0⟩ hw [10, 7] multiFnInput
      ⟨rfl, rfl⟩ rfl rfl (by decide) multiFnStart ready holds _ _ hev (by simp) (by simp)
  cases hv
  refine ⟨ok, ret, ?_, hc.symm, hm.symm⟩
  simpa [Pan.valWord, Pan.flatten, eq_comm] using hw'

/-- Tooth: Dropping the `rf == 0` guard after a non-tail callee allows a callee that falls off
its body without returning (which `Crep.evaluate` rejects with `Error`) to be accepted as
returning `0`. -/
#tooth tooth_inline_needs_rf_guard :
    let L : Layout := ⟨4, 0, 0⟩
    let s0 : St := ⟨⟨[0, 0, 0, 0], [], 10#64, true⟩, false, 0, false, false⟩
    let callee : Stmt := .skip
    let badInline : Stmt :=
      .dec 1 (.const 0) (.dec 2 (.const 0)
        (.seq (.seq .tick (captureRet 1 2 callee)) (.assign 0 (.var 2))))
    let goodInline : Stmt :=
      .dec 1 (.const 0) (.dec 2 (.const 0)
        (.seq (.seq .tick
          (.seq (captureRet 1 2 callee)
            (.ite (.cmp .Equal (.var 1) (.const 0)) (.while 0 (.const 1) .skip) .skip)))
          (.assign 0 (.var 2))))
    (exec L badInline true s0).m.ok = true ∧
    (exec L goodInline true s0).m.ok = false ∧
    Crep.evaluate (.Call (some (some 0, .Skip, none)) "bad" [])
      ⟨[(0, .Word 0)], [], [], [], [], 10, false, 0, 0, [("bad", ⟨[], .Skip⟩)], 0, []⟩ =
      .ok (some .Error,
        ⟨[], [], [], [], [], 9, false, 0, 0, [("bad", ⟨[], .Skip⟩)], 0, []⟩) := by
  refine ⟨by decide, by decide, ?_⟩
  simp [evaluate_call, Crep.evalList, Crep.lookupCode, Pancake.lookup, allDistinct,
    Crep.decClock, evaluate_skip, Crep.fixClock, crepCallRet]

#assert_std_axioms CallInline.pan_sound_strong multiFn_strong_example

end PanZk.Compile.Proc
