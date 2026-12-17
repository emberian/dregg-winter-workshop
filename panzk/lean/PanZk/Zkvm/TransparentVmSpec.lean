import PanZk.Zkvm.TransparentVm

/-! # What a `VM` computation adds to the program it builds

A verifier written in `TransparentVm.VM` produces a list of `VOp`s, and
`TransparentRun.accepts` folds over that list. This file states what one
`VM` computation contributes to that fold, so that the meaning of a whole
step is the conjunction of the meanings of its parts.

* `den S s` is the register file and verdict of the program built so far in
  the builder state `s`, on the streams `S`.
* `Ext S s s' c` says `s'` extends `s`: the registers of `s` keep their
  values, and the program of `s'` accepts exactly when the program of `s`
  accepts and the proposition `c` holds. `c` is what the computation checks.
* `Ext.trans` composes: the checks of a sequence are the conjunction.
* `value_ext`, `check_zero_ext`, `check_word_ext` and the cursor lemmas give
  `Ext` for every primitive of the monad, with the value each new register
  holds.

To state a step's meaning: run the step from a state with `Inv`, chain the
primitives' lemmas with `Ext.trans`, and read the conjunction; the registers
named in it are stream values (`extAt S ..`) and arithmetic on them. -/

namespace PanZk.Zkvm.TransparentVmSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField

set_option autoImplicit false

variable (S : Streams)

/-- The values and the verdict of the program built so far, on streams `S`. -/
def den (s : St) : VSt := run s.prog S

/-- The builder's register count is the number of values its program computes. -/
def Inv (s : St) : Prop := (den S s).regs.length = s.nreg

/-- `s'` extends `s` and adds exactly the checks `c`. -/
structure Ext (s s' : St) (c : Prop) : Prop where
  inv : Inv S s'
  mono : s.nreg ≤ s'.nreg
  frame : ∀ i, i < s.nreg → (den S s').x i = (den S s).x i
  ok : (den S s').ok = true ↔ ((den S s).ok = true ∧ c)

theorem inv_init (cur : Cursor) (epos : Nat) : Inv S { cur, epos } := rfl

theorem Ext.refl {s : St} (h : Inv S s) : Ext S s s True :=
  ⟨h, Nat.le_refl _, fun _ _ => rfl, by simp⟩

theorem Ext.trans {s s' s'' : St} {c₁ c₂ : Prop} (h₁ : Ext S s s' c₁) (h₂ : Ext S s' s'' c₂) :
    Ext S s s'' (c₁ ∧ c₂) :=
  ⟨h₂.inv, Nat.le_trans h₁.mono h₂.mono,
    fun i hi => (h₂.frame i (Nat.lt_of_lt_of_le hi h₁.mono)).trans (h₁.frame i hi),
    by rw [h₂.ok, h₁.ok, and_assoc]⟩

/-- The checks may be restated. -/
theorem Ext.congr {s s' : St} {c c' : Prop} (h : Ext S s s' c) (hc : c ↔ c') : Ext S s s' c' :=
  ⟨h.inv, h.mono, h.frame, by rw [h.ok, hc]⟩

/-- An accepting extension accepted before and passed its checks. -/
theorem Ext.sound {s s' : St} {c : Prop} (h : Ext S s s' c) (hok : (den S s').ok = true) :
    (den S s).ok = true ∧ c := h.ok.mp hok

theorem den_push (s : St) (op : VOp) (nreg : Nat) (cur : Cursor) (rcalls : List (Nat × Bool)) (epos : Nat) :
    den S { rops := op :: s.rops, nreg, cur, rcalls, epos } = vstep S (den S s) op := by
  simp [den, St.prog, run, List.foldl_append]

/-- The value a value-producing step appends, from the registers before it. -/
def stepVal (st : VSt) : VOp → Option BinExt320
  | .input s off => some (extAt S s off)
  | .const c => some c
  | .lin c ts => some (ts.foldl (fun acc t => acc + t.2 * st.x t.1) c)
  | .mul a b => some (st.x a * st.x b)
  | .zero _ => none
  | .word .. => none

theorem vstep_val {st : VSt} {op : VOp} {v : BinExt320} (h : stepVal S st op = some v) :
    vstep S st op = { st with regs := st.regs ++ [v] } := by
  cases op <;> simp_all [stepVal, vstep]

/-- **A value step.** `value op` returns the next register, which holds
`stepVal` of the registers before it; it checks nothing and leaves the cursor
and the exports position alone. -/
theorem value_ext {s : St} (h : Inv S s) {op : VOp} {v : BinExt320} (hv : stepVal S (den S s) op = some v) :
    ((value op).run s).1 = s.nreg ∧
    Ext S s ((value op).run s).2 True ∧
    (den S ((value op).run s).2).x s.nreg = v ∧
    ((value op).run s).2.nreg = s.nreg + 1 ∧
    ((value op).run s).2.cur = s.cur ∧ ((value op).run s).2.epos = s.epos ∧
    ((value op).run s).2.rcalls = s.rcalls := by
  have hd : den S ((value op).run s).2 = { den S s with regs := (den S s).regs ++ [v] } := by
    rw [← vstep_val S hv]; exact den_push S s op _ _ _ _
  refine ⟨rfl, ⟨?_, Nat.le_succ _, ?_, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
  · show (den S ((value op).run s).2).regs.length = s.nreg + 1
    rw [hd]; simp only [List.length_append, List.length_singleton]
    rw [show (den S s).regs.length = s.nreg from h]
  · intro i hi
    rw [hd]
    simp only [VSt.x, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [show (den S s).regs.length = s.nreg from h]; exact hi)]
  · rw [hd]; simp
  · rw [hd]
    have hl : (den S s).regs.length = s.nreg := h
    simp only [VSt.x, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_of_eq hl), hl]
    simp

/-- **A zero check.** `assertZero a` adds the check that register `a` is zero. -/
theorem check_zero_ext {s : St} (h : Inv S s) (a : V) :
    Ext S s ((check (.zero a)).run s).2 ((den S s).x a = 0) ∧
    ((check (.zero a)).run s).2.nreg = s.nreg ∧
    ((check (.zero a)).run s).2.cur = s.cur ∧ ((check (.zero a)).run s).2.epos = s.epos ∧
    ((check (.zero a)).run s).2.rcalls = s.rcalls := by
  have hd : den S ((check (.zero a)).run s).2 = vstep S (den S s) (.zero a) := den_push S s _ _ _ _ _
  refine ⟨⟨?_, Nat.le_refl _, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · show (den S ((check (.zero a)).run s).2).regs.length = s.nreg
    rw [hd]; exact h
  · intro i _; rw [hd]; rfl
  · rw [hd]; simp [vstep]

/-- **A word check.** `check (.word st off w)` adds the check that word `off`
of stream `st` is `w`. -/
theorem check_word_ext {s : St} (h : Inv S s) (st off : Nat) (w : BitVec 64) :
    Ext S s ((check (.word st off w)).run s).2 (S st off = w) ∧
    ((check (.word st off w)).run s).2.nreg = s.nreg ∧
    ((check (.word st off w)).run s).2.cur = s.cur ∧ ((check (.word st off w)).run s).2.epos = s.epos ∧
    ((check (.word st off w)).run s).2.rcalls = s.rcalls := by
  have hd : den S ((check (.word st off w)).run s).2 = vstep S (den S s) (.word st off w) :=
    den_push S s _ _ _ _ _
  refine ⟨⟨?_, Nat.le_refl _, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · show (den S ((check (.word st off w)).run s).2).regs.length = s.nreg
    rw [hd]; exact h
  · intro i _; rw [hd]; rfl
  · rw [hd]; simp [vstep]

/-- A computation that leaves the program alone extends with no checks. -/
theorem ext_of_rops {s s' : St} (h : Inv S s) (hr : s'.rops = s.rops) (hn : s'.nreg = s.nreg) :
    Ext S s s' True := by
  have hd : den S s' = den S s := by simp [den, St.prog, hr]
  exact ⟨by rw [Inv, hd, hn]; exact h, Nat.le_of_eq hn.symm, fun _ _ => by rw [hd], by rw [hd]; simp⟩

/-- **The cursor steps** build no program: `tickAbsorb` returns the absorbed
word's offset in stream 0 and moves the cursor as `Cursor.absorb`. -/
theorem tickAbsorb_ext {s : St} (h : Inv S s) :
    (tickAbsorb.run s).1 = s.cur.apos ∧ Ext S s (tickAbsorb.run s).2 True ∧
    (tickAbsorb.run s).2.cur = s.cur.absorb.1 ∧ (tickAbsorb.run s).2.nreg = s.nreg ∧
    (tickAbsorb.run s).2.epos = s.epos :=
  ⟨rfl, ext_of_rops S h rfl rfl, rfl, rfl, rfl⟩

/-- `tickDraw` returns the drawn word's offset in stream 1 and moves the cursor
as `Cursor.draw`. -/
theorem tickDraw_ext {s : St} (h : Inv S s) :
    (tickDraw.run s).1 = s.cur.draw.1 ∧ Ext S s (tickDraw.run s).2 True ∧
    (tickDraw.run s).2.cur = s.cur.draw.2.1 ∧ (tickDraw.run s).2.nreg = s.nreg ∧
    (tickDraw.run s).2.epos = s.epos :=
  ⟨rfl, ext_of_rops S h rfl rfl, rfl, rfl, rfl⟩

theorem align_ext {s : St} (h : Inv S s) :
    Ext S s (align.run s).2 True ∧ (align.run s).2.cur = s.cur.align.1 ∧
    (align.run s).2.nreg = s.nreg ∧ (align.run s).2.epos = s.epos :=
  ⟨ext_of_rops S h rfl rfl, rfl, rfl, rfl⟩

/-- **A whole program's verdict.** Built from the empty state, a computation
whose extension checks `c` yields a program that accepts exactly when `c`
holds. -/
theorem accepts_iff {α : Type} (m : VM α) (cur : Cursor) (epos : Nat) {c : Prop}
    (h : Ext S { cur, epos } (m.run { cur, epos }).2 c) :
    accepts (m.run { cur, epos }).2.prog S ↔ c := by
  have := h.ok
  simpa [den, accepts, St.prog, run] using this

#assert_std_axioms Ext.refl Ext.trans Ext.congr value_ext check_zero_ext check_word_ext tickAbsorb_ext
  tickDraw_ext align_ext accepts_iff

end PanZk.Zkvm.TransparentVmSpec
