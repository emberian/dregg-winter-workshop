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

variable {F : ChallengeField}

variable (S : Streams)

/-- The values and the verdict of the program built so far, on streams `S`. -/
def den (s : St F) : VSt F := run s.prog S

/-- The builder's register count is the number of values its program computes. -/
def Inv (s : St F) : Prop := (den S s).regs.length = s.nreg

/-- `s'` extends `s` and adds exactly the checks `c`. -/
structure Ext (s s' : St F) (c : Prop) : Prop where
  inv : Inv S s'
  mono : s.nreg ≤ s'.nreg
  frame : ∀ i, i < s.nreg → (den S s').x i = (den S s).x i
  ok : (den S s').ok = true ↔ ((den S s).ok = true ∧ c)

variable {S}

theorem inv_init (cur : Cursor) (epos : Nat) : Inv S ({ cur, epos } : St F) := rfl

theorem Ext.refl {s : St F} (h : Inv S s) : Ext S s s True :=
  ⟨h, Nat.le_refl _, fun _ _ => rfl, by simp⟩

theorem Ext.trans {s s' s'' : St F} {c₁ c₂ : Prop} (h₁ : Ext S s s' c₁) (h₂ : Ext S s' s'' c₂) :
    Ext S s s'' (c₁ ∧ c₂) :=
  ⟨h₂.inv, Nat.le_trans h₁.mono h₂.mono,
    fun i hi => (h₂.frame i (Nat.lt_of_lt_of_le hi h₁.mono)).trans (h₁.frame i hi),
    by rw [h₂.ok, h₁.ok, and_assoc]⟩

/-- The checks may be restated. -/
theorem Ext.congr {s s' : St F} {c c' : Prop} (h : Ext S s s' c) (hc : c ↔ c') : Ext S s s' c' :=
  ⟨h.inv, h.mono, h.frame, by rw [h.ok, hc]⟩

/-- An accepting extension accepted before and passed its checks. -/
theorem Ext.sound {s s' : St F} {c : Prop} (h : Ext S s s' c) (hok : (den S s').ok = true) :
    (den S s).ok = true ∧ c := h.ok.mp hok

theorem den_push (s s' : St F) (op : VOp F) (h : s'.rops = op :: s.rops) : den S s' = vstep S (den S s) op := by
  simp [den, St.prog, run, List.foldl_append, h]

/-- The value a value-producing step appends, from the registers before it. -/
def stepVal (S : Streams) (st : VSt F) : VOp F → Option F.E
  | .input s off => some (extAt S s off)
  | .const c => some c
  | .lin c ts => some (ts.foldl (fun acc t => acc + t.2 * st.x t.1) c)
  | .mul a b => some (st.x a * st.x b)
  | .zero _ => none
  | .word .. => none

theorem vstep_val {st : VSt F} {op : VOp F} {v : F.E} (h : stepVal S st op = some v) :
    vstep S st op = { st with regs := st.regs ++ [v] } := by
  cases op <;> simp_all [stepVal, vstep]

/-- **A value step.** `value op` returns the next register, which holds
`stepVal` of the registers before it; it checks nothing and leaves the cursor
and the exports position alone. -/
theorem value_ext {s : St F} (h : Inv S s) {op : VOp F} {v : F.E} (hv : stepVal S (den S s) op = some v) :
    ((value op).run s).1 = s.nreg ∧
    Ext S s ((value op).run s).2 True ∧
    (den S ((value op).run s).2).x s.nreg = v ∧
    ((value op).run s).2.nreg = s.nreg + 1 ∧
    ((value op).run s).2.cur = s.cur ∧ ((value op).run s).2.epos = s.epos ∧
    ((value op).run s).2.rcalls = s.rcalls := by
  have hd : den S ((value op).run s).2 = { den S s with regs := (den S s).regs ++ [v] } := by
    rw [← vstep_val hv]; exact den_push s _ op rfl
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
theorem check_zero_ext {s : St F} (h : Inv S s) (a : V) :
    Ext S s ((check (.zero a)).run s).2 ((den S s).x a = 0) ∧
    ((check (.zero a)).run s).2.nreg = s.nreg ∧
    ((check (.zero a)).run s).2.cur = s.cur ∧ ((check (.zero a)).run s).2.epos = s.epos ∧
    ((check (.zero a)).run s).2.rcalls = s.rcalls := by
  have hd : den S ((check (.zero a)).run s).2 = vstep S (den S s) (.zero a) := den_push s _ _ rfl
  refine ⟨⟨?_, Nat.le_refl _, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · show (den S ((check (.zero a)).run s).2).regs.length = s.nreg
    rw [hd]; exact h
  · intro i _; rw [hd]; rfl
  · rw [hd]; simp [vstep]

/-- **A word check.** `check (.word st off w)` adds the check that word `off`
of stream `st` is `w`. -/
theorem check_word_ext {s : St F} (h : Inv S s) (st off : Nat) (w : BitVec 64) :
    Ext S s ((check (.word st off w)).run s).2 (S st off = w) ∧
    ((check (.word st off w)).run s).2.nreg = s.nreg ∧
    ((check (.word st off w)).run s).2.cur = s.cur ∧ ((check (.word st off w)).run s).2.epos = s.epos ∧
    ((check (.word st off w)).run s).2.rcalls = s.rcalls := by
  have hd : den S ((check (.word st off w)).run s).2 = vstep S (den S s) (.word st off w) :=
    den_push s _ _ rfl
  refine ⟨⟨?_, Nat.le_refl _, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · show (den S ((check (.word st off w)).run s).2).regs.length = s.nreg
    rw [hd]; exact h
  · intro i _; rw [hd]; rfl
  · rw [hd]; simp [vstep]

/-- A computation that leaves the program alone extends with no checks. -/
theorem ext_of_rops {s s' : St F} (h : Inv S s) (hr : s'.rops = s.rops) (hn : s'.nreg = s.nreg) :
    Ext S s s' True := by
  have hd : den S s' = den S s := by simp [den, St.prog, hr]
  exact ⟨by rw [Inv, hd, hn]; exact h, Nat.le_of_eq hn.symm, fun _ _ => by rw [hd], by rw [hd]; simp⟩

/-- **The cursor steps** build no program: `tickAbsorb` returns the absorbed
word's offset in stream 0 and moves the cursor as `Cursor.absorb`. -/
theorem tickAbsorb_ext {s : St F} (h : Inv S s) :
    (tickAbsorb.run s).1 = s.cur.apos ∧ Ext S s (tickAbsorb.run s).2 True ∧
    (tickAbsorb.run s).2.cur = s.cur.absorb.1 ∧ (tickAbsorb.run s).2.nreg = s.nreg ∧
    (tickAbsorb.run s).2.epos = s.epos :=
  ⟨rfl, ext_of_rops h rfl rfl, rfl, rfl, rfl⟩

/-- `tickDraw` returns the drawn word's offset in stream 1 and moves the cursor
as `Cursor.draw`. -/
theorem tickDraw_ext {s : St F} (h : Inv S s) :
    (tickDraw.run s).1 = s.cur.draw.1 ∧ Ext S s (tickDraw.run s).2 True ∧
    (tickDraw.run s).2.cur = s.cur.draw.2.1 ∧ (tickDraw.run s).2.nreg = s.nreg ∧
    (tickDraw.run s).2.epos = s.epos :=
  ⟨rfl, ext_of_rops h rfl rfl, rfl, rfl, rfl⟩

theorem align_ext {s : St F} (h : Inv S s) :
    Ext S s (align.run s).2 True ∧ (align.run s).2.cur = s.cur.align.1 ∧
    (align.run s).2.nreg = s.nreg ∧ (align.run s).2.epos = s.epos :=
  ⟨ext_of_rops h rfl rfl, rfl, rfl, rfl⟩

/-- **A whole program's verdict.** Built from the empty state, a computation
whose extension checks `c` yields a program that accepts exactly when `c`
holds. -/
theorem accepts_iff {α : Type} (m : VM F α) (cur : Cursor) (epos : Nat) {c : Prop}
    (h : Ext S { cur, epos } (m.run { cur, epos }).2 c) :
    accepts (m.run { cur, epos }).2.prog S ↔ c := by
  have := h.ok
  simpa [den, accepts, St.prog, run] using this

/-! ## Composition

`Spec S s m c Q`: run from `s`, the computation `m` extends the program with
exactly the checks `c`, and its result and end state satisfy `Q`. `Holds`
states a register's value; it survives every extension, so a fact proved
when a value is computed is still there when a later step uses it. -/

/-- Register `v` of the program built so far holds `x`. -/
def Holds (S : Streams) (s : St F) (v : V) (x : F.E) : Prop := v < s.nreg ∧ (den S s).x v = x

theorem Holds.mono {s s' : St F} {c : Prop} {v : V} {x : F.E} (h : Ext S s s' c) (hv : Holds S s v x) :
    Holds S s' v x :=
  ⟨Nat.lt_of_lt_of_le hv.1 h.mono, (h.frame v hv.1).trans hv.2⟩

def Spec {α : Type} (S : Streams) (s : St F) (m : VM F α) (c : Prop) (Q : α → St F → Prop) : Prop :=
  Ext S s (m.run s).2 c ∧ Q (m.run s).1 (m.run s).2

theorem Spec.pure {α : Type} {s : St F} (h : Inv S s) (a : α) {Q : α → St F → Prop} (hQ : Q a s) :
    Spec S s (pure a) True Q := ⟨Ext.refl h, hQ⟩

theorem Spec.bind {α β : Type} {s : St F} {m : VM F α} {f : α → VM F β} {c₁ c₂ : Prop} {Q₁ : α → St F → Prop}
    {Q : β → St F → Prop} (h₁ : Spec S s m c₁ Q₁)
    (h₂ : ∀ a s', Ext S s s' c₁ → Q₁ a s' → Spec S s' (f a) c₂ Q) : Spec S s (m >>= f) (c₁ ∧ c₂) Q :=
  have h := h₂ _ _ h₁.1 h₁.2
  ⟨h₁.1.trans h.1, h.2⟩

/-- The checks may be restated and the postcondition weakened. -/
theorem Spec.conseq {α : Type} {s : St F} {m : VM F α} {c c' : Prop} {Q Q' : α → St F → Prop} (h : Spec S s m c Q)
    (hc : c ↔ c') (hQ : ∀ a s', Ext S s s' c' → Q a s' → Q' a s') : Spec S s m c' Q' :=
  ⟨h.1.congr hc, hQ _ _ (h.1.congr hc) h.2⟩

/-- `bind` after a computation that checks nothing. -/
theorem Spec.bindT {α β : Type} {s : St F} {m : VM F α} {f : α → VM F β} {c : Prop} {Q₁ : α → St F → Prop}
    {Q : β → St F → Prop} (h₁ : Spec S s m True Q₁)
    (h₂ : ∀ a s', Ext S s s' True → Q₁ a s' → Spec S s' (f a) c Q) : Spec S s (m >>= f) c Q :=
  (Spec.bind h₁ h₂).conseq (by simp) fun _ _ _ h => h

/-- `bind` before a computation that checks nothing. -/
theorem Spec.bind_T {α β : Type} {s : St F} {m : VM F α} {f : α → VM F β} {c : Prop} {Q₁ : α → St F → Prop}
    {Q : β → St F → Prop} (h₁ : Spec S s m c Q₁)
    (h₂ : ∀ a s', Ext S s s' c → Q₁ a s' → Spec S s' (f a) True Q) : Spec S s (m >>= f) c Q :=
  (Spec.bind h₁ h₂).conseq (by simp) fun _ _ _ h => h

/-- A specification transfers along equal runs. -/
theorem Spec.of_run {α : Type} {s : St F} {m m' : VM F α} {c : Prop} {Q : α → St F → Prop} (h : m.run s = m'.run s)
    (h' : Spec S s m' c Q) : Spec S s m c Q := by
  unfold Spec at *; rw [h]; exact h'

/-- **A structured operation is its steps**: marked, a computation checks and computes what it did, whatever is known of its end
state from the program there. -/
theorem marked_spec {α : Type} {s : St F} {m : VM F α} {c : Prop} {Q : α → St F → Prop} (kind : Kind) (params args : List Nat)
    (outs : α → List V) (h : Spec S s m c Q) (hQ : ∀ a s' ms, Q a s' → Q a { s' with marks := ms }) :
    Spec S s (marked kind params args outs m) c Q :=
  ⟨⟨h.1.inv, h.1.mono, h.1.frame, h.1.ok⟩, hQ _ _ _ h.2⟩

/-- **A `for` loop.** If every iteration from a state satisfying the invariant
at its index checks `C i`, yields, and re-establishes the invariant, the loop
checks every `C i` and ends in the invariant at the list's length. -/
theorem Spec.forIn {β γ : Type} (body : β → γ → VM F (ForInStep γ)) :
    ∀ (l : List β) (I : Nat → γ → St F → Prop) (C : Nat → Prop),
      (∀ i (hi : i < l.length) g s, Inv S s → I i g s →
        Spec S s (body l[i] g) (C i) (fun r s' => ∃ g', r = ForInStep.yield g' ∧ I (i + 1) g' s')) →
      ∀ g s, Inv S s → I 0 g s →
        Spec S s (forIn l g body) (∀ i, i < l.length → C i) (fun g' s' => I l.length g' s')
  | [], I, C, _, g, s, hs, h0 => by
    rw [List.forIn_nil]
    exact (Spec.pure hs g (Q := fun g' s' => I 0 g' s') h0).conseq (by simp) fun _ _ _ h => h
  | x :: l, I, C, hstep, g, s, hs, h0 => by
    rw [List.forIn_cons]
    have h1 := hstep 0 (Nat.succ_pos _) g s hs h0
    refine (Spec.bind h1 (c₂ := ∀ i, i < l.length → C (i + 1))
      (Q := fun g' s' => I (l.length + 1) g' s') ?_).conseq ?_ fun _ _ _ h => h
    · rintro r s' hE ⟨g', rfl, hI⟩
      exact Spec.forIn body l (fun i => I (i + 1)) (fun i => C (i + 1))
        (fun i hi g s hs hI => hstep (i + 1) (Nat.succ_lt_succ hi) g s hs hI) g' s' hE.inv hI
    · constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact hr i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

/-- **`mapM`.** `P i g` is what is known of the `i`-th result; it must survive
extensions, as `Holds` does. -/
theorem Spec.mapM {β γ : Type} (f : β → VM F γ) :
    ∀ (l : List β) (P : Nat → γ → St F → Prop) (I : Nat → St F → Prop) (C : Nat → Prop),
      (∀ i g s s' c, Ext S s s' c → P i g s → P i g s') →
      (∀ i (hi : i < l.length) s, Inv S s → I i s →
        Spec S s (f l[i]) (C i) (fun g s' => P i g s' ∧ I (i + 1) s')) →
      ∀ s, Inv S s → I 0 s →
        Spec S s (l.mapM f) (∀ i, i < l.length → C i)
          (fun gs s' => gs.length = l.length ∧ (∀ i (hi : i < gs.length), P i gs[i] s') ∧ I l.length s')
  | [], P, I, C, _, _, s, hs, h0 => by
    rw [List.mapM_nil]
    exact (Spec.pure hs ([] : List γ) (Q := fun gs s' => gs.length = 0 ∧
      (∀ i (hi : i < gs.length), P i gs[i] s') ∧ I 0 s') ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h0⟩).conseq
      (by simp) fun _ _ _ h => h
  | x :: l, P, I, C, hP, hstep, s, hs, h0 => by
    rw [List.mapM_cons]
    have h1 := hstep 0 (Nat.succ_pos _) s hs h0
    refine (Spec.bind h1 (c₂ := ∀ i, i < l.length → C (i + 1))
      (Q := fun gs s' => gs.length = l.length + 1 ∧ (∀ i (hi : i < gs.length), P i gs[i] s') ∧
        I (l.length + 1) s') ?_).conseq ?_ fun _ _ _ h => h
    · rintro b s1 hE ⟨hb, hI⟩
      have ih := Spec.mapM f l (fun i => P (i + 1)) (fun i => I (i + 1)) (fun i => C (i + 1))
        (fun i g s s' c h => hP (i + 1) g s s' c h)
        (fun i hi s hs hI => hstep (i + 1) (Nat.succ_lt_succ hi) s hs hI) s1 hE.inv hI
      refine Spec.bind_T ih ?_
      rintro bs s2 hE2 ⟨hlen, hbs, hI2⟩
      refine Spec.pure hE2.inv (b :: bs) ⟨by simp [hlen], ?_, hI2⟩
      intro i hi
      cases i with
      | zero => exact hP 0 b s1 s2 _ hE2 hb
      | succ i => exact hbs i (Nat.lt_of_succ_lt_succ hi)
    · constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact hr i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

/-- **`forM`.** -/
theorem Spec.forM {β : Type} (f : β → VM F PUnit) :
    ∀ (l : List β) (I : Nat → St F → Prop) (C : Nat → Prop),
      (∀ i (hi : i < l.length) s, Inv S s → I i s → Spec S s (f l[i]) (C i) (fun _ s' => I (i + 1) s')) →
      ∀ s, Inv S s → I 0 s →
        Spec S s (l.forM f) (∀ i, i < l.length → C i) (fun _ s' => I l.length s')
  | [], I, C, _, s, hs, h0 => by
    show Spec S s (Pure.pure PUnit.unit) _ _
    exact (Spec.pure hs PUnit.unit (Q := fun _ s' => I 0 s') h0).conseq (by simp) fun _ _ _ h => h
  | x :: l, I, C, hstep, s, hs, h0 => by
    show Spec S s (f x >>= fun _ => l.forM f) _ _
    have h1 := hstep 0 (Nat.succ_pos _) s hs h0
    refine (Spec.bind h1 (c₂ := ∀ i, i < l.length → C (i + 1)) (Q := fun _ s' => I (l.length + 1) s') ?_).conseq ?_
      fun _ _ _ h => h
    · rintro _ s1 hE hI
      exact Spec.forM f l (fun i => I (i + 1)) (fun i => C (i + 1))
        (fun i hi s hs hI => hstep (i + 1) (Nat.succ_lt_succ hi) s hs hI) s1 hE.inv hI
    · constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact hr i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

#assert_std_axioms Spec.bind Spec.conseq Spec.forIn Spec.mapM Spec.forM

/-! ## The operations of the monad

Each operation's checks, the value its result register holds, and what it
does to the duplex position and the exports position. -/

/-- The postcondition of an arithmetic step: the result holds `x`, and the
duplex and exports positions are those of `s`. -/
def Val (S : Streams) (s : St F) (x : F.E) (a : V) (s' : St F) : Prop :=
  Holds S s' a x ∧ s'.cur = s.cur ∧ s'.epos = s.epos

/-- The postcondition of a check: the positions are those of `s`. -/
def Same (s : St F) (s' : St F) : Prop := s'.cur = s.cur ∧ s'.epos = s.epos

theorem value_spec {s : St F} (h : Inv S s) {op : VOp F} {v : F.E} (hv : stepVal S (den S s) op = some v) :
    Spec S s (value op) True (Val S s v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := value_ext h hv
  exact ⟨h2, ⟨by rw [h1, h4]; exact Nat.lt_succ_self _, by rw [h1]; exact h3⟩, h5, h6⟩

theorem const_spec {s : St F} (h : Inv S s) (c : F.E) : Spec S s (TransparentVm.const c) True (Val S s c) :=
  value_spec h rfl

theorem mul_spec {s : St F} (h : Inv S s) {a b : V} {x y : F.E} (ha : Holds S s a x) (hb : Holds S s b y) :
    Spec S s (TransparentVm.mul a b) True (Val S s (x * y)) :=
  value_spec h (by show some (_ * _) = some _; rw [ha.2, hb.2])

theorem foldl_lin_congr (f g : V → F.E) :
    ∀ (ts : List (V × F.E)) (c : F.E), (∀ t ∈ ts, f t.1 = g t.1) →
      ts.foldl (fun acc t => acc + t.2 * f t.1) c = ts.foldl (fun acc t => acc + t.2 * g t.1) c
  | [], _, _ => rfl
  | t :: ts, c, h => by
    simp only [List.foldl_cons]
    rw [h t (List.mem_cons_self ..)]
    exact foldl_lin_congr f g ts _ fun t' ht' => h t' (List.mem_cons_of_mem _ ht')

/-- `lin c ts` holds `c + Σ κ · val v` when each named register `v` holds `val v`. -/
theorem lin_spec {s : St F} (h : Inv S s) (c : F.E) (ts : List (V × F.E)) (val : V → F.E)
    (hx : ∀ t ∈ ts, Holds S s t.1 (val t.1)) :
    Spec S s (TransparentVm.lin c ts) True (Val S s (ts.foldl (fun acc t => acc + t.2 * val t.1) c)) :=
  value_spec h (by
    show some (ts.foldl (fun acc t => acc + t.2 * (den S s).x t.1) c) = some _
    rw [foldl_lin_congr _ val ts c fun t ht => (hx t ht).2])

theorem add_spec {s : St F} (h : Inv S s) {a b : V} {x y : F.E} (ha : Holds S s a x) (hb : Holds S s b y) :
    Spec S s (TransparentVm.add a b) True (Val S s (x + y)) :=
  value_spec h (by
    show some (List.foldl (fun acc t => acc + t.2 * (den S s).x t.1) 0 [(a, 1), (b, 1)]) = some _
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ha.2, hb.2]; congr 1; grind)

theorem scale_spec {s : St F} (h : Inv S s) (k : F.E) {a : V} {x : F.E} (ha : Holds S s a x) :
    Spec S s (TransparentVm.scale k a) True (Val S s (k * x)) :=
  value_spec h (by
    show some (List.foldl (fun acc t => acc + t.2 * (den S s).x t.1) 0 [(a, k)]) = some _
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ha.2]; congr 1; grind)

theorem assertZero_spec {s : St F} (h : Inv S s) {a : V} {x : F.E} (ha : Holds S s a x) :
    Spec S s (assertZero a) (x = 0) (fun _ s' => Same s s') := by
  obtain ⟨hE, -, hc, he, -⟩ := check_zero_ext h a
  exact ⟨hE.congr (by rw [ha.2]), hc, he⟩

/-- `assertEq a b` checks that the two registers hold the same value. -/
theorem assertEq_spec {s : St F} (h : Inv S s) {a b : V} {x y : F.E} (ha : Holds S s a x)
    (hb : Holds S s b y) : Spec S s (assertEq a b) (x = y) (fun _ s' => Same s s') := by
  show Spec S s (TransparentVm.add a b >>= fun v => assertZero v) _ _
  refine Spec.bindT (add_spec h ha hb) fun v s' hE hV => ?_
  refine (assertZero_spec hE.inv hV.1).conseq ⟨fun h0 => by grind, fun h0 => by subst h0; grind⟩ ?_
  intro _ s'' _ hq
  exact ⟨hq.1.trans hV.2.1, hq.2.trans hV.2.2⟩

/-! ### The duplex position -/

/-- The position after `n` absorbed words. -/
def absorbN : Nat → Cursor → Cursor
  | 0, c => c
  | n + 1, c => (absorbN n c).absorb.1

/-- The position after `n` drawn words. -/
def drawN : Nat → Cursor → Cursor
  | 0, c => c
  | n + 1, c => (drawN n c).draw.2.1

theorem absorb_apos (c : Cursor) : c.absorb.1.apos = c.apos + 1 := by
  unfold Cursor.absorb; dsimp only; split <;> split <;> rfl

theorem absorb_sblocks (c : Cursor) : c.absorb.1.sblocks = c.sblocks := by
  unfold Cursor.absorb; dsimp only; split <;> split <;> rfl

theorem absorb_squeezing (c : Cursor) : c.absorb.1.squeezing = false := by
  unfold Cursor.absorb; dsimp only; split <;> split <;> simp_all

theorem absorbN_apos : ∀ (n : Nat) (c : Cursor), (absorbN n c).apos = c.apos + n
  | 0, _ => rfl
  | n + 1, c => by rw [absorbN, absorb_apos, absorbN_apos n c]; rfl

theorem absorbN_sblocks : ∀ (n : Nat) (c : Cursor), (absorbN n c).sblocks = c.sblocks
  | 0, _ => rfl
  | n + 1, c => by rw [absorbN, absorb_sblocks, absorbN_sblocks n c]

theorem absorbN_squeezing (n : Nat) (c : Cursor) : (absorbN (n + 1) c).squeezing = false := absorb_squeezing _

theorem absorbN_add : ∀ (m n : Nat) (c : Cursor), absorbN m (absorbN n c) = absorbN (n + m) c
  | 0, _, _ => rfl
  | m + 1, n, c => by show (absorbN m (absorbN n c)).absorb.1 = (absorbN (n + m) c).absorb.1; rw [absorbN_add m n c]

/-- Draws from a block that has the words left read on in it. -/
theorem drawN_squeezing (c : Cursor) (hs : c.squeezing = true) :
    ∀ k, c.spos + k ≤ 17 → drawN k c = { c with spos := c.spos + k }
  | 0, _ => rfl
  | k + 1, hk => by
    have hne : c.spos + k ≠ 17 := by omega
    rw [drawN, drawN_squeezing c hs k (by omega)]
    simp [Cursor.draw, hs, hne, Nat.add_assoc]

/-- `n ≤ 17` words drawn after an absorb are words `17 b .. 17 b + n - 1` of the drawn
stream, `b` the number of drawn-from calls before them: they are of one call's block. -/
theorem draw_words (c : Cursor) (h : c.squeezing = false) (n : Nat) (hn : n ≤ 17) :
    c.draw.1 = 17 * c.sblocks ∧ (drawN (n - 1) c.draw.2.1).apos = c.apos ∧
      (drawN (n - 1) c.draw.2.1).sblocks = c.sblocks + 1 ∧ (drawN (n - 1) c.draw.2.1).squeezing = true := by
  have hd : c.draw = (17 * c.sblocks, { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 },
      [(c.pend, true)]) := by
    simp [Cursor.draw, h]
  rw [hd]
  show _ ∧ (drawN (n - 1) { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 }).apos = _ ∧
    (drawN (n - 1) { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 }).sblocks = _ ∧
    (drawN (n - 1) { c with pend := 0, squeezing := true, spos := 1, sblocks := c.sblocks + 1 }).squeezing = _
  rw [drawN_squeezing _ rfl (n - 1) (by show 1 + (n - 1) ≤ 17; omega)]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem tickAbsorb_spec {s : St F} (h : Inv S s) :
    Spec S s tickAbsorb True (fun a s' => a = s.cur.apos ∧ s'.cur = s.cur.absorb.1 ∧ s'.epos = s.epos) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := tickAbsorb_ext h
  exact ⟨h2, h1, h3, h5⟩

theorem tickDraw_spec {s : St F} (h : Inv S s) :
    Spec S s tickDraw True (fun a s' => a = s.cur.draw.1 ∧ s'.cur = s.cur.draw.2.1 ∧ s'.epos = s.epos) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := tickDraw_ext h
  exact ⟨h2, h1, h3, h5⟩

/-- `absorbFree n` checks nothing; it returns the first absorbed word's offset. -/
theorem absorbFree_spec {s : St F} (h : Inv S s) (n : Nat) :
    Spec S s (absorbFree n) True (fun a s' => a = s.cur.apos ∧ s'.cur = absorbN n s.cur ∧ s'.epos = s.epos) := by
  refine Spec.of_run (m' := forIn (List.range n) PUnit.unit (fun _ _ => do
    let _ ← tickAbsorb
    Pure.pure (ForInStep.yield PUnit.unit)) >>= fun _ => Pure.pure s.cur.apos) rfl ?_
  refine Spec.bindT ((Spec.forIn _ (List.range n) (fun i _ s' => s'.cur = absorbN i s.cur ∧ s'.epos = s.epos)
    (fun _ => True) ?_ PUnit.unit s h ⟨rfl, rfl⟩).conseq (by simp) fun _ _ _ hq => hq) ?_
  · rintro i hi g s1 h1 ⟨hc, he⟩
    refine Spec.bindT (tickAbsorb_spec h1) ?_
    rintro _ s2 hE ⟨-, hc2, he2⟩
    exact Spec.pure hE.inv _ ⟨PUnit.unit, rfl, by rw [hc2, hc]; rfl, he2.trans he⟩
  · rintro _ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨rfl, hI⟩

/-- `drawWords n` checks nothing; it returns the first drawn word's offset. -/
theorem drawWords_spec {s : St F} (h : Inv S s) (n : Nat) :
    Spec S s (drawWords n) True
      (fun a s' => a = s.cur.draw.1 ∧ s'.cur = drawN (n - 1) s.cur.draw.2.1 ∧ s'.epos = s.epos) := by
  show Spec S s (tickDraw >>= fun off => forIn (List.range (n - 1)) PUnit.unit (fun _ _ => do
    let _ ← tickDraw
    Pure.pure (ForInStep.yield PUnit.unit)) >>= fun _ => Pure.pure off) _ _
  refine Spec.bindT (tickDraw_spec h) ?_
  rintro off s0 hE0 ⟨ho, hc0, he0⟩
  refine Spec.bindT ((Spec.forIn _ (List.range (n - 1))
    (fun i _ s' => s'.cur = drawN i s.cur.draw.2.1 ∧ s'.epos = s.epos)
    (fun _ => True) ?_ PUnit.unit s0 hE0.inv ⟨hc0, he0⟩).conseq (by simp) fun _ _ _ hq => hq) ?_
  · rintro i hi g s1 h1 ⟨hc, he⟩
    refine Spec.bindT (tickDraw_spec h1) ?_
    rintro _ s2 hE ⟨-, hc2, he2⟩
    exact Spec.pure hE.inv _ ⟨PUnit.unit, rfl, by rw [hc2, hc]; rfl, he2.trans he⟩
  · rintro _ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨ho, hI⟩

/-- **A value the prover sent**: the field value at the next `F.words` absorbed words. -/
theorem recv1_spec {s : St F} (h : Inv S s) :
    Spec S s recv1 True
      (fun a s' => Holds S s' a (extAt S 0 s.cur.apos) ∧ s'.cur = absorbN F.words s.cur ∧ s'.epos = s.epos) := by
  show Spec S s (absorbFree F.words >>= fun off => value (.input 0 off)) _ _
  refine Spec.bindT (absorbFree_spec h F.words) ?_
  rintro off s1 hE ⟨ho, hc, he⟩
  subst ho
  exact (value_spec hE.inv (op := .input 0 s.cur.apos) rfl).conseq Iff.rfl
    fun a s2 _ hv => ⟨hv.1, hv.2.1.trans hc, hv.2.2.trans he⟩

/-- **A drawn value**: the field value at `F.words` words of the drawn stream from
the next drawn word's offset. -/
theorem challenge_spec {s : St F} (h : Inv S s) :
    Spec S s challenge True
      (fun a s' => Holds S s' a (extAt S 1 s.cur.draw.1) ∧ s'.cur = drawN (F.words - 1) s.cur.draw.2.1 ∧
        s'.epos = s.epos) := by
  show Spec S s (drawWords F.words >>= fun off => value (.input 1 off)) _ _
  refine Spec.bindT (drawWords_spec h F.words) ?_
  rintro off s1 hE ⟨ho, hc, he⟩
  subst ho
  exact (value_spec hE.inv (op := .input 1 s.cur.draw.1) rfl).conseq Iff.rfl
    fun a s2 _ hv => ⟨hv.1, hv.2.1.trans hc, hv.2.2.trans he⟩

/-- **A value taken from the exports stream.** -/
theorem given_spec {s : St F} (h : Inv S s) :
    Spec S s given True
      (fun a s' => Holds S s' a (extAt S 2 s.epos) ∧ s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F) := by
  have hm : Spec S s (modifyGet fun st => (st.epos, { st with epos := st.epos + exportWords F }) : VM F Nat) True
      (fun a s' => a = s.epos ∧ s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F) :=
    ⟨ext_of_rops h rfl rfl, rfl, rfl, rfl⟩
  show Spec S s ((modifyGet fun st => (st.epos, { st with epos := st.epos + exportWords F }) : VM F Nat) >>=
    fun off => value (.input 2 off)) _ _
  refine Spec.bindT hm ?_
  rintro off s1 hE ⟨ho, hc, he⟩
  subst ho
  exact (value_spec hE.inv (op := .input 2 s.epos) rfl).conseq Iff.rfl
    fun a s2 _ hv => ⟨hv.1, hv.2.1.trans hc, hv.2.2.trans he⟩

/-- **An export**: the check that the next field value of the exports stream is the register's. -/
theorem export1_spec {s : St F} (h : Inv S s) {v : V} {x : F.E} (hv : Holds S s v x) :
    Spec S s (export1 v) (extAt S 2 s.epos = x) (fun _ s' => s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F) := by
  show Spec S s (given >>= fun g => assertEq g v) _ _
  refine Spec.bindT (given_spec h) ?_
  rintro g s1 hE ⟨hg, hc, he⟩
  exact (assertEq_spec hE.inv hg (hv.mono hE)).conseq Iff.rfl
    fun _ s2 _ hq => ⟨hq.1.trans hc, hq.2.trans he⟩

/-- **Exports**: value `i` of the list is checked against the exports stream at `epos + exportWords F * i`. -/
theorem export_spec {s : St F} (h : Inv S s) (vs : List V) (xs : Nat → F.E)
    (hv : ∀ i (hi : i < vs.length), Holds S s vs[i] (xs i)) :
    Spec S s («export» vs) (∀ i, i < vs.length → extAt S 2 (s.epos + exportWords F * i) = xs i)
      (fun _ s' => s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F * vs.length) := by
  refine (Spec.forM export1 vs
    (fun i s' => s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F * i ∧
      ∀ j (hj : j < vs.length), Holds S s' vs[j] (xs j))
    (fun i => extAt S 2 (s.epos + exportWords F * i) = xs i) ?_ s h ⟨rfl, rfl, hv⟩).conseq Iff.rfl
    fun _ s' _ hq => ⟨hq.1, hq.2.1⟩
  rintro i hi s1 h1 ⟨hc, he, hh⟩
  refine (export1_spec h1 (hh i hi)).conseq (by rw [he]) ?_
  intro _ s2 hE hq
  exact ⟨hq.1.trans hc, by rw [hq.2, he, Nat.mul_succ, Nat.add_assoc], fun j hj => (hh j hj).mono hE⟩

/-- **A header word**: the check that the next absorbed word is `w`. -/
theorem absorbConst_spec {s : St F} (h : Inv S s) (w : BitVec 64) :
    Spec S s (absorbConst w) (S 0 s.cur.apos = w) (fun _ s' => s'.cur = s.cur.absorb.1 ∧ s'.epos = s.epos) := by
  show Spec S s (tickAbsorb >>= fun off => check (.word 0 off w)) _ _
  refine Spec.bindT (tickAbsorb_spec h) ?_
  rintro off s1 hE ⟨ho, hc, he⟩
  subst ho
  obtain ⟨hE2, -, hc2, he2, -⟩ := check_word_ext hE.inv 0 s.cur.apos w
  exact ⟨hE2, hc2.trans hc, he2.trans he⟩

/-- **A pinned word**: `absorbPinned w` checks nothing in the program; it
records the absorbed word's offset with `w` for the step of pinned words. -/
theorem absorbPinned_spec {s : St F} (h : Inv S s) (w : BitVec 64) :
    Spec S s (absorbPinned w) True
      (fun _ s' => s'.cur = s.cur.absorb.1 ∧ s'.epos = s.epos ∧ s'.pins = (s.cur.apos, w) :: s.pins) :=
  ⟨ext_of_rops h rfl rfl, rfl, rfl, rfl⟩

/-- **A skipped export**: `skipExport b` reads nothing; it passes one field
value of the exports stream and records its offset with `b`. -/
theorem skipExport_spec {s : St F} (h : Inv S s) (b : Bool) :
    Spec S s (skipExport b) True
      (fun _ s' => s'.cur = s.cur ∧ s'.epos = s.epos + exportWords F ∧ s'.consts = (s.epos, b) :: s.consts) :=
  ⟨ext_of_rops h rfl rfl, rfl, rfl, rfl⟩

#assert_std_axioms value_spec lin_spec add_spec assertEq_spec recv1_spec challenge_spec given_spec export_spec
  absorbConst_spec absorbPinned_spec skipExport_spec draw_words

#assert_std_axioms Ext.refl Ext.trans Ext.congr value_ext check_zero_ext check_word_ext tickAbsorb_ext
  tickDraw_ext align_ext accepts_iff

end PanZk.Zkvm.TransparentVmSpec
