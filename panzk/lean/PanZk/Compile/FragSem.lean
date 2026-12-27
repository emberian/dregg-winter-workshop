import PanZk.Compile.Frag
import PanZk.Compile.CrepSem

/-! # The unrolled semantics against crepLang evaluation

`mexec` runs a fragment statement in the shape of a circuit. This file proves that it is
`Crep.evaluate` on the statement's crepLang image:

* `mexec_sound`: when the unrolled run ends with `ok`, crepLang evaluates normally to the same
  state;
* `mexec_complete`: a normal crepLang evaluation from a clock within every loop bound is
  accepted by the unrolled run.

Both follow from `mexec_classify`, which also shows that a rejected run is a crepLang `Error` or
`TimeOut`. -/

namespace PanZk.Compile

open PanZk.Pancake

set_option autoImplicit false

/-! ## Variables and cells as association lists -/

theorem lookup_localsFrom : ∀ (vs : List Word) (i j : Nat), j < vs.length →
    lookup (i + j) (localsFrom i vs) = some (.Word (vs.getD j 0))
  | [], _, _, h => by simp at h
  | v :: vs, i, 0, _ => by simp [localsFrom, Pancake.lookup]
  | v :: vs, i, j + 1, h => by
    have hb : (i + (j + 1) == i) = false := by simp
    have ih := lookup_localsFrom vs (i + 1) j (by simpa using h)
    have e : i + (j + 1) = i + 1 + j := by omega
    simp only [localsFrom, Pancake.lookup, hb, Bool.false_eq_true, ↓reduceIte]
    rw [e, ih]
    simp

theorem insert_localsFrom : ∀ (vs : List Word) (i j : Nat) (w : Word), j < vs.length →
    Pancake.insert (i + j) (.Word w) (localsFrom i vs) = localsFrom i (vs.set j w)
  | [], _, _, _, h => by simp at h
  | v :: vs, i, 0, w, _ => by simp [localsFrom, Pancake.insert]
  | v :: vs, i, j + 1, w, h => by
    have hb : (i + (j + 1) == i) = false := by simp
    have ih := insert_localsFrom vs (i + 1) j w (by simpa using h)
    have e : i + (j + 1) = i + 1 + j := by omega
    simp only [localsFrom, Pancake.insert, hb, Bool.false_eq_true, ↓reduceIte, List.set_cons_succ]
    rw [e, ih]

theorem contains_addrsFrom : ∀ (ms : List Word) (b a : Word),
    (addrsFrom b ms.length).contains a = (selLoad ms b a).2
  | [], _, _ => by simp [addrsFrom, selLoad]
  | m :: ms, b, a => by
    have ih := contains_addrsFrom ms (b + 8) a
    simp only [List.length_cons, addrsFrom, List.contains_cons, selLoad, ih]
    by_cases h : a = b
    · simp [h]
    · simp [h]

theorem lookup_memFrom : ∀ (ms : List Word) (b a : Word),
    lookup a (memFrom b ms) =
      if (selLoad ms b a).2 then some (.Word (selLoad ms b a).1) else none
  | [], _, _ => by simp [memFrom, selLoad, Pancake.lookup]
  | m :: ms, b, a => by
    have ih := lookup_memFrom ms (b + 8) a
    simp only [memFrom, Pancake.lookup, selLoad, ih]
    by_cases h : a = b
    · simp [h]
    · simp [h]

theorem selStore_false : ∀ (ms : List Word) (b a v : Word), selStore false ms b a v = ms
  | [], _, _, _ => rfl
  | m :: ms, b, a, v => by simp [selStore, selStore_false ms]

theorem insert_memFrom : ∀ (ms : List Word) (b a v : Word), (selLoad ms b a).2 = true →
    Pancake.insert a (.Word v) (memFrom b ms) = memFrom b (selStore true ms b a v)
  | [], _, _, _, h => by simp [selLoad] at h
  | m :: ms, b, a, v, h => by
    by_cases hab : a = b
    · subst hab
      simp [memFrom, Pancake.insert, selStore, selStore_false]
    · have hb : (a == b) = false := by simpa using hab
      simp only [selLoad, hb, Bool.false_eq_true, ↓reduceIte] at h
      have ih := insert_memFrom ms (b + 8) a v h
      simp only [memFrom, Pancake.insert, selStore, hb, Bool.false_eq_true, ↓reduceIte,
        Bool.and_false, Bool.not_false, Bool.and_true]
      rw [ih]

theorem selStore_length : ∀ (en : Bool) (ms : List Word) (b a v : Word),
    (selStore en ms b a v).length = ms.length
  | _, [], _, _, _ => rfl
  | en, m :: ms, b, a, v => by simp [selStore, selStore_length _ ms]

/-! ## Expressions -/

theorem wordOp_pair (o : Binop) (x y : Word) : wordOp o [x, y] = some (binopW o x y) := by
  cases o with
  | And =>
    simp only [wordOp, binopW, List.foldr, Option.some.injEq]
    rw [show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
  | _ => simp [wordOp, binopW]

theorem wordShift_lt (sh : Shift) (w : Word) (n : Nat) (h : n < 64) :
    wordShift sh w n = some (shiftW sh w n) := by
  have hk : (n != 0 && decide (n ≥ 64)) = false := by simp; omega
  cases sh <;> simp [wordShift, shiftW, hk]

theorem lookup_var (amb : CrepState) (base : Word) (s : MSt) (i : Nat) (h : i < s.vars.length) :
    lookup i (s.toCrep amb base).locals = some (.Word (s.vars.getD i 0)) := by
  have := lookup_localsFrom s.vars 0 i h
  simpa [MSt.toCrep] using this

theorem memLoad_toCrep (amb : CrepState) (base : Word) (s : MSt) (a : Word) :
    memLoadWord (s.toCrep amb base).memaddrs (s.toCrep amb base).memory a =
      if (selLoad s.mem base a).2 then some (.Word (selLoad s.mem base a).1) else none := by
  simp only [memLoadWord, MSt.toCrep, contains_addrsFrom, lookup_memFrom]
  split <;> rfl

/-- A well-formed expression evaluates in crepLang to its value, or to nothing when a load
misses the cells. -/
theorem eval_toCrep (L : Layout) (amb : CrepState) (s : MSt) (hs : s.Shaped L) :
    ∀ e : FExp, e.WF L →
      Crep.eval (s.toCrep amb L.base) e.toCrep =
        if (e.eval L s).2 then some (.Word (e.eval L s).1) else none
  | .const w, _ => by simp [FExp.toCrep, Crep.eval, FExp.eval]
  | .var i, h => by
    have hi : i < s.vars.length := by rw [hs.1]; exact h
    simp [FExp.toCrep, Crep.eval, FExp.eval, lookup_var amb L.base s i hi]
  | .load a, h => by
    have ih := eval_toCrep L amb s hs a h
    rcases hra : a.eval L s with ⟨va, da⟩
    rw [hra] at ih
    cases da <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, ih, memLoad_toCrep]
  | .op o a b, h => by
    have iha := eval_toCrep L amb s hs a h.1
    have ihb := eval_toCrep L amb s hs b h.2
    rcases hra : a.eval L s with ⟨va, da⟩
    rcases hrb : b.eval L s with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, Crep.evalList, FExp.eval, hra, hrb, iha, ihb, wordOp_pair]
  | .mul a b, h => by
    have iha := eval_toCrep L amb s hs a h.1
    have ihb := eval_toCrep L amb s hs b h.2
    rcases hra : a.eval L s with ⟨va, da⟩
    rcases hrb : b.eval L s with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, Crep.evalList, FExp.eval, hra, hrb, iha, ihb, wordMul]
  | .cmp c a b, h => by
    have iha := eval_toCrep L amb s hs a h.1
    have ihb := eval_toCrep L amb s hs b h.2
    rcases hra : a.eval L s with ⟨va, da⟩
    rcases hrb : b.eval L s with ⟨vb, db⟩
    rw [hra] at iha
    rw [hrb] at ihb
    cases da <;> cases db <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha ihb <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, hrb, iha, ihb]
  | .shift sh a n, h => by
    have iha := eval_toCrep L amb s hs a h.2
    rcases hra : a.eval L s with ⟨va, da⟩
    rw [hra] at iha
    cases da <;> simp only [Bool.false_eq_true, ↓reduceIte] at iha <;>
      simp [FExp.toCrep, Crep.eval, FExp.eval, hra, iha, wordShift_lt sh _ n h.1]

/-! ## Structure of the unrolled run -/

theorem mloop_zero (L : Layout) (c : FExp) (body : Bool → MSt → MSt) (s : MSt) :
    mloop L c body 0 true s =
      { s with ok := s.ok && ((c.eval L s).2 && (c.eval L s).1 == 0) } := by
  simp [mloop]

theorem mloop_disabled (L : Layout) (c : FExp) (body : Bool → MSt → MSt)
    (hb : ∀ s, body false s = s) : ∀ (n : Nat) (s : MSt), mloop L c body n false s = s
  | 0, s => by cases s; simp [mloop]
  | n + 1, s => by cases s; simp [mloop, hb, mloop_disabled L c body hb n]

theorem mloop_succ_exit (L : Layout) (c : FExp) (body : Bool → MSt → MSt)
    (hb : ∀ s, body false s = s) (n : Nat) (s : MSt) (h : (c.eval L s).1 = 0) :
    mloop L c body (n + 1) true s = { s with ok := s.ok && (c.eval L s).2 } := by
  cases s; simp [mloop, h, hb, mloop_disabled L c body hb n]

theorem mloop_succ_live (L : Layout) (c : FExp) (body : Bool → MSt → MSt) (n : Nat) (s : MSt)
    (h : (c.eval L s).1 ≠ 0) :
    mloop L c body (n + 1) true s =
      mloop L c body n true
        (body true { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 }) := by
  have hb : ((c.eval L s).1 != 0#64) = true := by simpa using h
  simp [mloop, hb]

/-- A disabled statement does nothing. -/
theorem mexec_disabled (L : Layout) (p : FStmt) (s : MSt) : mexec L p false s = s := by
  induction p generalizing s with
  | skip => rfl
  | assign i e => cases s; simp [mexec]
  | store a v => cases s; simp [mexec, selStore_false]
  | seq a b iha ihb => simp [mexec, iha, ihb]
  | ite c t e iht ihe => cases s; simp [mexec, iht, ihe]
  | «while» n c b ihb => exact mloop_disabled L c (mexec L b) ihb n s

theorem mloop_shaped (L : Layout) (c : FExp) (body : Bool → MSt → MSt)
    (hb : ∀ en s, s.Shaped L → (body en s).Shaped L) :
    ∀ (n : Nat) (en : Bool) (s : MSt), s.Shaped L → (mloop L c body n en s).Shaped L
  | 0, _, _, hs => hs
  | n + 1, _, _, hs => mloop_shaped L c body hb n _ _ (hb _ _ hs)

theorem mexec_shaped (L : Layout) (p : FStmt) (en : Bool) (s : MSt) (hs : s.Shaped L) :
    (mexec L p en s).Shaped L := by
  induction p generalizing s en with
  | skip => exact hs
  | assign i e =>
    refine ⟨?_, hs.2⟩
    simp only [mexec]
    split <;> simp [hs.1]
  | store a v => exact ⟨hs.1, by simp [mexec, selStore_length, hs.2]⟩
  | seq a b iha ihb => exact ihb _ _ (iha _ _ hs)
  | ite c t e iht ihe => exact ihe _ _ (iht _ _ hs)
  | «while» n c b ihb => exact mloop_shaped L c (mexec L b) (fun en s hs => ihb en s hs) n en s hs

theorem mloop_ok_mono (L : Layout) (c : FExp) (body : Bool → MSt → MSt)
    (hb : ∀ en s, (body en s).ok = true → s.ok = true) :
    ∀ (n : Nat) (en : Bool) (s : MSt), (mloop L c body n en s).ok = true → s.ok = true
  | 0, en, s, h => by
    simp only [mloop, Bool.and_eq_true] at h
    exact h.1
  | n + 1, en, s, h => by
    have h1 := hb _ _ (mloop_ok_mono L c body hb n _ _ h)
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1

/-- `ok` is never regained. -/
theorem mexec_ok_mono (L : Layout) (p : FStmt) (en : Bool) (s : MSt)
    (h : (mexec L p en s).ok = true) : s.ok = true := by
  induction p generalizing s en with
  | skip => exact h
  | assign i e => simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | store a v => simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | seq a b iha ihb => exact iha _ _ (ihb _ _ h)
  | ite c t e iht ihe =>
    have h1 := iht _ _ (ihe _ _ h)
    simp only [Bool.and_eq_true] at h1
    exact h1.1
  | «while» n c b ihb => exact mloop_ok_mono L c (mexec L b) (fun en s h => ihb en s h) n en s h

theorem FStmt.Fits.mono {k k' : Nat} (hk : k' ≤ k) : ∀ p : FStmt, p.Fits k → p.Fits k'
  | .skip, _ | .assign _ _, _ | .store _ _, _ => trivial
  | .seq a b, ⟨ha, hb⟩ => ⟨FStmt.Fits.mono hk a ha, FStmt.Fits.mono hk b hb⟩
  | .ite _ t e, ⟨ht, he⟩ => ⟨FStmt.Fits.mono hk t ht, FStmt.Fits.mono hk e he⟩
  | .while _ _ b, ⟨hn, hb⟩ => ⟨Nat.le_trans hk hn, FStmt.Fits.mono hk b hb⟩

theorem toNat_sub_one (w : Word) (h : w ≠ 0) : (w - 1).toNat = w.toNat - 1 := by
  have h0 : w.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have := w.isLt
  simp [BitVec.toNat_sub]
  omega

theorem decClock_toCrep (amb : CrepState) (base : Word) (s : MSt) (o : Bool) (h : s.clock ≠ 0) :
    Crep.decClock (s.toCrep amb base) =
      ({ s with ok := o, clock := s.clock - 1 } : MSt).toCrep amb base := by
  have e := toNat_sub_one _ h
  simp only [Crep.decClock, MSt.toCrep, e]

theorem eval_defined (L : Layout) (amb : CrepState) (s : MSt) (hs : s.Shaped L) (e : FExp)
    (hwf : e.WF L) (hd : (e.eval L s).2 = true) :
    Crep.eval (s.toCrep amb L.base) e.toCrep = some (.Word (e.eval L s).1) := by
  rw [eval_toCrep L amb s hs e hwf, hd]; rfl

theorem eval_undefined (L : Layout) (amb : CrepState) (s : MSt) (hs : s.Shaped L) (e : FExp)
    (hwf : e.WF L) (hd : (e.eval L s).2 = false) :
    Crep.eval (s.toCrep amb L.base) e.toCrep = none := by
  rw [eval_toCrep L amb s hs e hwf, hd]; rfl

theorem mexec_ite_zero (L : Layout) (c : FExp) (t e : FStmt) (s : MSt)
    (h : (c.eval L s).1 = 0) :
    mexec L (.ite c t e) true s = mexec L e true { s with ok := s.ok && (c.eval L s).2 } := by
  have hb : ((c.eval L s).1 != 0#64) = false := by simpa using h
  simp [mexec, hb, mexec_disabled]

theorem mexec_ite_nonzero (L : Layout) (c : FExp) (t e : FStmt) (s : MSt)
    (h : (c.eval L s).1 ≠ 0) :
    mexec L (.ite c t e) true s = mexec L t true { s with ok := s.ok && (c.eval L s).2 } := by
  have hb : ((c.eval L s).1 != 0#64) = true := by simpa using h
  simp [mexec, hb, mexec_disabled]

/-! ## Soundness -/

/-- The statement proved by induction: a run ending in `ok` is the crepLang evaluation, and it
does not raise the clock. -/
def SoundAt (L : Layout) (amb : CrepState) (p : FStmt) : Prop :=
  ∀ s : MSt, s.Shaped L → (mexec L p true s).ok = true →
    Crep.evaluate p.toCrep (s.toCrep amb L.base) =
        .ok (none, (mexec L p true s).toCrep amb L.base) ∧
      (mexec L p true s).clock.toNat ≤ s.clock.toNat

theorem mloop_sound (L : Layout) (amb : CrepState) (c : FExp) (b : FStmt) (hc : c.WF L)
    (ihb : SoundAt L amb b) :
    ∀ (n : Nat) (s : MSt), s.Shaped L → (mloop L c (mexec L b) n true s).ok = true →
      Crep.evaluate (.While c.toCrep b.toCrep) (s.toCrep amb L.base) =
          .ok (none, (mloop L c (mexec L b) n true s).toCrep amb L.base) ∧
        (mloop L c (mexec L b) n true s).clock.toNat ≤ s.clock.toNat
  | 0, s, hs, h => by
    rw [mloop_zero] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ev := eval_defined L amb s hs c hc h.2.1
    refine ⟨?_, Nat.le_refl _⟩
    rw [evaluate_while]
    simp only [ev, h.2.2, beq_self_eq_true, ↓reduceIte]
    rfl
  | n + 1, s, hs, h => by
    by_cases hz : (c.eval L s).1 = 0
    · rw [mloop_succ_exit L c _ (mexec_disabled L b) n s hz] at h ⊢
      simp only [Bool.and_eq_true] at h
      have ev := eval_defined L amb s hs c hc h.2
      refine ⟨?_, Nat.le_refl _⟩
      rw [evaluate_while]
      simp only [ev, hz, beq_self_eq_true, ↓reduceIte]
      rfl
    · rw [mloop_succ_live L c _ n s hz] at h ⊢
      have h2 := mloop_ok_mono L c (mexec L b) (fun en s h => mexec_ok_mono L b en s h) n _ _ h
      have h1 := mexec_ok_mono L b _ _ h2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
      have ev := eval_defined L amb s hs c hc h1.1.2
      have hck : s.clock ≠ 0 := h1.2
      have hck' : s.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
      have hdec := decClock_toCrep amb L.base s (s.ok && (c.eval L s).2 && (s.clock != 0)) hck
      obtain ⟨eb, cb⟩ := ihb { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } hs h2
      obtain ⟨ew, cw⟩ := mloop_sound L amb c b hc ihb n _
        (mexec_shaped L b true { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } hs) h
      have hne : ((c.eval L s).1 == 0) = false := by simpa using hz
      have hcn : ((s.toCrep amb L.base).clock == 0) = false := by simpa [MSt.toCrep] using hck'
      refine ⟨?_, ?_⟩
      · rw [evaluate_while]
        simp only [ev, hne, hcn, Bool.false_eq_true, ↓reduceIte, hdec, eb]
        rw [fixClock_of_le (by simpa [MSt.toCrep] using cb)]
        exact ew
      · have e := toNat_sub_one _ hck
        simp only [e] at cb
        omega

theorem mexec_soundAt (L : Layout) (amb : CrepState) : ∀ p : FStmt, p.WF L → SoundAt L amb p := by
  intro p
  induction p with
  | skip => intro _ s _ _; exact ⟨evaluate_skip _, Nat.le_refl _⟩
  | assign i e =>
    intro hwf s hs h
    simp only [mexec, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
    have ev := eval_defined L amb s hs e hwf.2 h.2
    have hi : i < s.vars.length := by rw [hs.1]; exact hwf.1
    have hins := insert_localsFrom s.vars 0 i (e.eval L s).1 hi
    simp only [Nat.zero_add] at hins
    refine ⟨?_, Nat.le_refl _⟩
    simp only [FStmt.toCrep, evaluate_assign, ev, lookup_var amb L.base s i hi]
    simp [mexec, MSt.toCrep, hins]
  | store a v =>
    intro hwf s hs h
    simp only [mexec, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
    have eva := eval_defined L amb s hs a hwf.1 h.2.1.1
    have evv := eval_defined L amb s hs v hwf.2 h.2.1.2
    have hmem : (a.eval L s).1 ∈ addrsFrom L.base s.mem.length := by
      have := contains_addrsFrom s.mem L.base (a.eval L s).1
      rw [h.2.2] at this
      simpa using this
    refine ⟨?_, Nat.le_refl _⟩
    simp only [FStmt.toCrep, evaluate_store, eva, evv]
    simp [mexec, MSt.toCrep, memStoreWord, hmem, insert_memFrom _ _ _ _ h.2.2, selStore_length]
  | seq a b iha ihb =>
    intro hwf s hs h
    have h1 := mexec_ok_mono L b true _ h
    obtain ⟨ea, ca⟩ := iha hwf.1 s hs h1
    obtain ⟨eb, cb⟩ := ihb hwf.2 _ (mexec_shaped L a true s hs) h
    refine ⟨?_, Nat.le_trans cb ca⟩
    simp only [FStmt.toCrep, evaluate_seq, ea]
    rw [fixClock_of_le (by simpa [MSt.toCrep] using ca)]
    exact eb
  | ite c t e iht ihe =>
    intro hwf s hs h
    by_cases hz : (c.eval L s).1 = 0
    · have hnz : ((c.eval L s).1 != 0) = false := by simpa using hz
      rw [mexec_ite_zero L c t e s hz] at h ⊢
      have h0 := mexec_ok_mono L e true _ h
      simp only [Bool.and_eq_true] at h0
      have ev := eval_defined L amb s hs c hwf.1 h0.2
      obtain ⟨ee, ce⟩ := ihe hwf.2.2 { s with ok := s.ok && (c.eval L s).2 } hs h
      refine ⟨?_, ce⟩
      simp only [FStmt.toCrep, evaluate_if, ev, hnz, Bool.false_eq_true, ↓reduceIte]
      exact ee
    · have hnz : ((c.eval L s).1 != 0) = true := by simpa using hz
      rw [mexec_ite_nonzero L c t e s hz] at h ⊢
      have h0 := mexec_ok_mono L t true _ h
      simp only [Bool.and_eq_true] at h0
      have ev := eval_defined L amb s hs c hwf.1 h0.2
      obtain ⟨et, ct⟩ := iht hwf.2.1 { s with ok := s.ok && (c.eval L s).2 } hs h
      refine ⟨?_, ct⟩
      simp only [FStmt.toCrep, evaluate_if, ev, hnz, ↓reduceIte]
      exact et
  | «while» n c b ihb =>
    intro hwf s hs h
    exact mloop_sound L amb c b hwf.1 (ihb hwf.2) n s hs h

/-- Soundness of the unrolled semantics. -/
theorem mexec_sound (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hs : s.Shaped L) (h : (mexec L p true s).ok = true) :
    Crep.evaluate p.toCrep (s.toCrep amb L.base) =
      .ok (none, (mexec L p true s).toCrep amb L.base) :=
  (mexec_soundAt L amb p hwf s hs h).1

/-! ## Completeness -/

/-- The statement proved by induction: from an accepted state whose clock is within every loop
bound, crepLang ends normally exactly when the unrolled run is accepted, and otherwise with
`Error` or `TimeOut`. -/
def ClassAt (L : Layout) (amb : CrepState) (p : FStmt) : Prop :=
  ∀ (s : MSt) (r : Option CrepResult) (cs' : CrepState), s.Shaped L → s.ok = true →
    p.Fits s.clock.toNat →
    Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (r, cs') →
    ((mexec L p true s).ok = true ∧ r = none) ∨ r = some .Error ∨ r = some .TimeOut

theorem mloop_classify (L : Layout) (amb : CrepState) (c : FExp) (b : FStmt) (hc : c.WF L)
    (hsound : SoundAt L amb b) (ihb : ClassAt L amb b) :
    ∀ (n : Nat) (s : MSt) (r : Option CrepResult) (cs' : CrepState), s.Shaped L → s.ok = true →
      s.clock.toNat ≤ n → b.Fits s.clock.toNat →
      Crep.evaluate (.While c.toCrep b.toCrep) (s.toCrep amb L.base) = .ok (r, cs') →
      ((mloop L c (mexec L b) n true s).ok = true ∧ r = none) ∨
        r = some .Error ∨ r = some .TimeOut := by
  intro n
  induction n with
  | zero =>
    intro s r cs' hs hok hn _ h
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hc hd] at h
      by_cases hz : (c.eval L s).1 = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
        cases h
        exact .inl ⟨by rw [mloop_zero]; simp [hok, hd, hz], rfl⟩
      · have hne : ((c.eval L s).1 == 0) = false := by simpa using hz
        have hcn : ((s.toCrep amb L.base).clock == 0) = true := by
          simp only [MSt.toCrep, beq_iff_eq]; omega
        simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact .inr (.inr rfl)
    · simp only [eval_undefined L amb s hs c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | succ n ih =>
    intro s r cs' hs hok hn hfit h
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hc hd] at h
      by_cases hz : (c.eval L s).1 = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
        cases h
        refine .inl ⟨?_, rfl⟩
        rw [mloop_succ_exit L c _ (mexec_disabled L b) n s hz]
        simp [hok, hd]
      · have hne : ((c.eval L s).1 == 0) = false := by simpa using hz
        by_cases hck : s.clock = 0
        · have hcn : ((s.toCrep amb L.base).clock == 0) = true := by
            simp [MSt.toCrep, hck]
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
          cases h
          exact .inr (.inr rfl)
        · have hck' : s.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
          have hcn : ((s.toCrep amb L.base).clock == 0) = false := by
            simpa [MSt.toCrep] using hck'
          have hdec := decClock_toCrep amb L.base s (s.ok && (c.eval L s).2 && (s.clock != 0)) hck
          have e1 := toNat_sub_one _ hck
          have hok1 : (s.ok && (c.eval L s).2 && (s.clock != 0)) = true := by
            have hb : (s.clock != 0) = true := bne_iff_ne.mpr hck
            rw [hok, hd, hb]; rfl
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte, hdec] at h
          rw [mloop_succ_live L c _ n s hz]
          cases h1 : Crep.evaluate b.toCrep
              (MSt.toCrep amb L.base { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 }) with
          | error m => rw [h1] at h; cases h
          | ok q =>
            obtain ⟨r1, cs1⟩ := q
            rw [h1] at h
            have hfit1 : b.Fits ({ s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } : MSt).clock.toNat :=
              FStmt.Fits.mono (by simp only [e1]; omega) b hfit
            rcases ihb { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } r1 cs1 hs hok1 hfit1 h1 with ⟨okb, rfl⟩ | rfl | rfl
            · obtain ⟨eb, cb⟩ := hsound { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } hs okb
              rw [eb] at h1
              cases h1
              simp only at h
              rw [fixClock_of_le (by simpa [MSt.toCrep] using cb)] at h
              simp only [e1] at cb
              rcases ih (mexec L b true { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 }) r cs' (mexec_shaped L b true { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 } hs) okb (by omega)
                  (FStmt.Fits.mono (by omega) b hfit) h with ⟨okw, rfl⟩ | hr | hr
              · exact .inl ⟨okw, rfl⟩
              · exact .inr (.inl hr)
              · exact .inr (.inr hr)
            · simp only at h; cases h; exact .inr (.inl rfl)
            · simp only at h; cases h; exact .inr (.inr rfl)
    · simp only [eval_undefined L amb s hs c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)

theorem mexec_classAt (L : Layout) (amb : CrepState) : ∀ p : FStmt, p.WF L → ClassAt L amb p := by
  intro p
  induction p with
  | skip =>
    intro _ s r cs' _ hok _ h
    rw [FStmt.toCrep, evaluate_skip] at h
    cases h
    exact .inl ⟨hok, rfl⟩
  | assign i e =>
    intro hwf s r cs' hs hok _ h
    have hi : i < s.vars.length := by rw [hs.1]; exact hwf.1
    simp only [FStmt.toCrep, evaluate_assign] at h
    by_cases hd : (e.eval L s).2 = true
    · simp only [eval_defined L amb s hs e hwf.2 hd, lookup_var amb L.base s i hi] at h
      cases h
      exact .inl ⟨by simp [mexec, hok, hd], rfl⟩
    · simp only [eval_undefined L amb s hs e hwf.2 (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | store a v =>
    intro hwf s r cs' hs hok _ h
    simp only [FStmt.toCrep, evaluate_store] at h
    by_cases hda : (a.eval L s).2 = true
    · by_cases hdv : (v.eval L s).2 = true
      · simp only [eval_defined L amb s hs a hwf.1 hda, eval_defined L amb s hs v hwf.2 hdv] at h
        by_cases hf : (selLoad s.mem L.base (a.eval L s).1).2 = true
        · have hmem : (a.eval L s).1 ∈ addrsFrom L.base s.mem.length := by
            have := contains_addrsFrom s.mem L.base (a.eval L s).1
            rw [hf] at this
            simpa using this
          simp [memStoreWord, MSt.toCrep, hmem] at h
          exact .inl ⟨by simp [mexec, hok, hda, hdv, hf], h.1.symm⟩
        · have hmem : (a.eval L s).1 ∉ addrsFrom L.base s.mem.length := by
            have := contains_addrsFrom s.mem L.base (a.eval L s).1
            rw [Bool.not_eq_true] at hf
            rw [hf] at this
            simpa using this
          simp [memStoreWord, MSt.toCrep, hmem] at h
          exact .inr (.inl h.1.symm)
      · simp only [eval_defined L amb s hs a hwf.1 hda,
          eval_undefined L amb s hs v hwf.2 (by simpa using hdv)] at h
        cases h
        exact .inr (.inl rfl)
    · simp only [eval_undefined L amb s hs a hwf.1 (by simpa using hda)] at h
      cases h
      exact .inr (.inl rfl)
  | seq a b iha ihb =>
    intro hwf s r cs' hs hok hfit h
    simp only [FStmt.toCrep, evaluate_seq] at h
    cases h1 : Crep.evaluate a.toCrep (s.toCrep amb L.base) with
    | error m => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨r1, cs1⟩ := q
      rw [h1] at h
      rcases iha hwf.1 s r1 cs1 hs hok hfit.1 h1 with ⟨oka, rfl⟩ | rfl | rfl
      · obtain ⟨ea, ca⟩ := mexec_soundAt L amb a hwf.1 s hs oka
        rw [ea] at h1
        cases h1
        simp only at h
        rw [fixClock_of_le (by simpa [MSt.toCrep] using ca)] at h
        rcases ihb hwf.2 (mexec L a true s) r cs' (mexec_shaped L a true s hs) oka
            (FStmt.Fits.mono ca b hfit.2) h with ⟨okb, rfl⟩ | hr | hr
        · exact .inl ⟨okb, rfl⟩
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
      · simp only at h; cases h; exact .inr (.inl rfl)
      · simp only at h; cases h; exact .inr (.inr rfl)
  | ite c t e iht ihe =>
    intro hwf s r cs' hs hok hfit h
    simp only [FStmt.toCrep, evaluate_if] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hwf.1 hd] at h
      have hok0 : (s.ok && (c.eval L s).2) = true := by simp [hok, hd]
      by_cases hz : (c.eval L s).1 = 0
      · have hnz : ((c.eval L s).1 != 0) = false := by simpa using hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        rw [mexec_ite_zero L c t e s hz]
        exact ihe hwf.2.2 { s with ok := s.ok && (c.eval L s).2 } r cs' hs hok0 hfit.2 h
      · have hnz : ((c.eval L s).1 != 0) = true := by simpa using hz
        simp only [hnz, ↓reduceIte] at h
        rw [mexec_ite_nonzero L c t e s hz]
        exact iht hwf.2.1 { s with ok := s.ok && (c.eval L s).2 } r cs' hs hok0 hfit.1 h
    · simp only [eval_undefined L amb s hs c hwf.1 (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | «while» n c b ihb =>
    intro hwf s r cs' hs hok hfit h
    exact mloop_classify L amb c b hwf.1 (mexec_soundAt L amb b hwf.2) (ihb hwf.2) n s r cs' hs hok
      hfit.1 hfit.2 h

/-- From an accepted state whose clock is within every loop bound, crepLang ends normally and the
unrolled run is accepted, or crepLang ends with `Error` or `TimeOut`. -/
theorem mexec_classify (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hs : s.Shaped L) (hok : s.ok = true) (hfit : p.Fits s.clock.toNat)
    (r : Option CrepResult) (cs' : CrepState)
    (h : Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (r, cs')) :
    ((mexec L p true s).ok = true ∧ r = none) ∨ r = some .Error ∨ r = some .TimeOut :=
  mexec_classAt L amb p hwf s r cs' hs hok hfit h

/-- Completeness: a normal crepLang evaluation whose initial clock is within every loop bound
is accepted by the unrolled semantics. -/
theorem mexec_complete (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hs : s.Shaped L) (hok : s.ok = true) (hfit : p.Fits s.clock.toNat)
    (cs' : CrepState)
    (h : Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (none, cs')) :
    (mexec L p true s).ok = true := by
  rcases mexec_classify L amb p s hwf hs hok hfit none cs' h with ⟨okp, _⟩ | hr | hr
  · exact okp
  · cases hr
  · cases hr

/-! ## Per-loop tight completeness (`FitsExec`)

`FStmt.Fits k` forces every loop (even deeply nested ones) to carry a bound `≥ initial.clock`,
causing `clock^depth` unrolling blowup. `FitsExec` instead requires only that each dynamic entry
to a loop `while n c b` takes at most `n` actual iterations before `c` becomes `0`. -/

/-- Each dynamic loop execution takes at most its own per-loop bound `n`. -/
def FitsLoop (L : Layout) (c : FExp) (b : FStmt) (fitsB : MSt → Prop) : Nat → MSt → Prop
  | 0, s => (c.eval L s).2 = true → (c.eval L s).1 = 0
  | n + 1, s =>
    ((c.eval L s).2 = true ∧ (c.eval L s).1 ≠ 0 ∧ s.clock ≠ 0) →
      let s1 : MSt := { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 }
      fitsB s1 ∧ FitsLoop L c b fitsB n (mexec L b true s1)

def FStmt.FitsExec (L : Layout) : FStmt → MSt → Prop
  | .skip, _ | .assign _ _, _ | .store _ _, _ => True
  | .seq a b, s => a.FitsExec L s ∧ b.FitsExec L (mexec L a true s)
  | .ite c t e, s =>
    let s0 : MSt := { s with ok := s.ok && (c.eval L s).2 }
    if (c.eval L s).1 ≠ 0 then t.FitsExec L s0 else e.FitsExec L s0
  | .while n c b, s => FitsLoop L c b (b.FitsExec L) n s

/-- An accepted unrolling witnesses its own iteration budget. At depth zero the
final guard is tested. At a live iteration acceptance propagates backwards through
the remaining iterations to the body, including its nested loops. -/
theorem fitsLoop_of_mloop_ok (L : Layout) (c : FExp) (b : FStmt)
    (body : ∀ s, (mexec L b true s).ok = true → b.FitsExec L s) :
    ∀ n s, (mloop L c (mexec L b) n true s).ok = true → FitsLoop L c b (b.FitsExec L) n s
  | 0, s, h => by
    rw [mloop_zero] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact fun _ => h.2.2
  | n + 1, s, h => by
    intro live
    rw [mloop_succ_live L c _ n s live.2.1] at h
    exact ⟨body _ (mloop_ok_mono L c _ (mexec_ok_mono L b) n true _ h),
      fitsLoop_of_mloop_ok L c b body n _ h⟩

theorem fitsExec_of_mexec_ok (L : Layout) (p : FStmt) (s : MSt)
    (h : (mexec L p true s).ok = true) : p.FitsExec L s := by
  induction p generalizing s with
  | skip | assign | store => trivial
  | seq a b iha ihb =>
    rw [mexec] at h
    exact ⟨iha _ (mexec_ok_mono L b _ _ h), ihb _ h⟩
  | ite c t e iht ihe =>
    by_cases z : (c.eval L s).1 = 0
    · rw [mexec_ite_zero L c t e s z] at h
      simpa only [FStmt.FitsExec, z, ne_eq, not_true_eq_false, ite_false] using ihe _ h
    · rw [mexec_ite_nonzero L c t e s z] at h
      simpa only [FStmt.FitsExec, if_pos z] using iht _ h
  | «while» n c b ih => exact fitsLoop_of_mloop_ok L c b ih n s h

/-- Tight per-loop classification: from an accepted state satisfying `FitsExec`, crepLang ends
normally iff the unrolled run is accepted, and otherwise with `Error` or `TimeOut`. -/
def ClassAtTight (L : Layout) (amb : CrepState) (p : FStmt) : Prop :=
  ∀ (s : MSt) (r : Option CrepResult) (cs' : CrepState), s.Shaped L → s.ok = true →
    p.FitsExec L s →
    Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (r, cs') →
    ((mexec L p true s).ok = true ∧ r = none) ∨ r = some .Error ∨ r = some .TimeOut

theorem mloop_classify_tight (L : Layout) (amb : CrepState) (c : FExp) (b : FStmt) (hc : c.WF L)
    (hsound : SoundAt L amb b) (ihb : ClassAtTight L amb b) :
    ∀ (n : Nat) (s : MSt) (r : Option CrepResult) (cs' : CrepState), s.Shaped L → s.ok = true →
      FitsLoop L c b (b.FitsExec L) n s →
      Crep.evaluate (.While c.toCrep b.toCrep) (s.toCrep amb L.base) = .ok (r, cs') →
      ((mloop L c (mexec L b) n true s).ok = true ∧ r = none) ∨
        r = some .Error ∨ r = some .TimeOut := by
  intro n
  induction n with
  | zero =>
    intro s r cs' hs hok hfit h
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hc hd] at h
      have hz : (c.eval L s).1 = 0 := hfit hd
      simp only [hz, beq_self_eq_true, ↓reduceIte] at h
      cases h
      exact .inl ⟨by rw [mloop_zero]; simp [hok, hd, hz], rfl⟩
    · simp only [eval_undefined L amb s hs c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)
  | succ n ih =>
    intro s r cs' hs hok hfit h
    rw [evaluate_while] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hc hd] at h
      by_cases hz : (c.eval L s).1 = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at h
        cases h
        refine .inl ⟨?_, rfl⟩
        rw [mloop_succ_exit L c _ (mexec_disabled L b) n s hz]
        simp [hok, hd]
      · have hne : ((c.eval L s).1 == 0) = false := by simpa using hz
        by_cases hck : s.clock = 0
        · have hcn : ((s.toCrep amb L.base).clock == 0) = true := by simp [MSt.toCrep, hck]
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte] at h
          cases h
          exact .inr (.inr rfl)
        · have hck' : s.clock.toNat ≠ 0 := fun e => hck (BitVec.eq_of_toNat_eq e)
          have hcn : ((s.toCrep amb L.base).clock == 0) = false := by simpa [MSt.toCrep] using hck'
          have hdec := decClock_toCrep amb L.base s (s.ok && (c.eval L s).2 && (s.clock != 0)) hck
          have hok1 : (s.ok && (c.eval L s).2 && (s.clock != 0)) = true := by
            have hb : (s.clock != 0) = true := bne_iff_ne.mpr hck
            rw [hok, hd, hb]; rfl
          let s1 : MSt := { s with ok := s.ok && (c.eval L s).2 && (s.clock != 0), clock := s.clock - 1 }
          obtain ⟨hfb, hfl⟩ := hfit ⟨hd, hz, hck⟩
          simp only [hne, hcn, Bool.false_eq_true, ↓reduceIte, hdec] at h
          rw [mloop_succ_live L c _ n s hz]
          cases h1 : Crep.evaluate b.toCrep (s1.toCrep amb L.base) with
          | error m => rw [h1] at h; cases h
          | ok q =>
            obtain ⟨r1, cs1⟩ := q
            rw [h1] at h
            rcases ihb s1 r1 cs1 hs hok1 hfb h1 with ⟨okb, rfl⟩ | rfl | rfl
            · obtain ⟨eb, cb⟩ := hsound s1 hs okb
              rw [eb] at h1; cases h1
              simp only at h
              have hle : ((mexec L b true s1).toCrep amb L.base).clock ≤
                  (s1.toCrep amb L.base).clock := cb
              rw [fixClock_of_le hle] at h
              exact ih (mexec L b true s1) r cs' (mexec_shaped L b true s1 hs) okb hfl h
            · simp only at h; cases h; exact .inr (.inl rfl)
            · simp only at h; cases h; exact .inr (.inr rfl)
    · simp only [eval_undefined L amb s hs c hc (by simpa using hd)] at h
      cases h
      exact .inr (.inl rfl)

theorem mexec_classAt_tight (L : Layout) (amb : CrepState) :
    ∀ p : FStmt, p.WF L → ClassAtTight L amb p := by
  intro p
  induction p with
  | skip =>
    intro _ s r cs' _ hok _ h
    rw [FStmt.toCrep, evaluate_skip] at h; cases h
    exact .inl ⟨hok, rfl⟩
  | assign i e =>
    intro hwf s r cs' hs hok _ h
    have hi : i < s.vars.length := by rw [hs.1]; exact hwf.1
    simp only [FStmt.toCrep, evaluate_assign] at h
    by_cases hd : (e.eval L s).2 = true
    · simp only [eval_defined L amb s hs e hwf.2 hd, lookup_var amb L.base s i hi] at h
      cases h; exact .inl ⟨by simp [mexec, hok, hd], rfl⟩
    · simp only [eval_undefined L amb s hs e hwf.2 (by simpa using hd)] at h
      cases h; exact .inr (.inl rfl)
  | store a v =>
    intro hwf s r cs' hs hok _ h
    simp only [FStmt.toCrep, evaluate_store] at h
    by_cases hda : (a.eval L s).2 = true
    · by_cases hdv : (v.eval L s).2 = true
      · simp only [eval_defined L amb s hs a hwf.1 hda, eval_defined L amb s hs v hwf.2 hdv] at h
        by_cases hf : (selLoad s.mem L.base (a.eval L s).1).2 = true
        · have hmem : (a.eval L s).1 ∈ addrsFrom L.base s.mem.length := by
            have := contains_addrsFrom s.mem L.base (a.eval L s).1; rw [hf] at this; simpa using this
          simp [memStoreWord, MSt.toCrep, hmem] at h
          exact .inl ⟨by simp [mexec, hok, hda, hdv, hf], h.1.symm⟩
        · have hmem : (a.eval L s).1 ∉ addrsFrom L.base s.mem.length := by
            have := contains_addrsFrom s.mem L.base (a.eval L s).1
            rw [Bool.not_eq_true] at hf; rw [hf] at this; simpa using this
          simp [memStoreWord, MSt.toCrep, hmem] at h
          exact .inr (.inl h.1.symm)
      · simp only [eval_defined L amb s hs a hwf.1 hda,
          eval_undefined L amb s hs v hwf.2 (by simpa using hdv)] at h
        cases h; exact .inr (.inl rfl)
    · simp only [eval_undefined L amb s hs a hwf.1 (by simpa using hda)] at h
      cases h; exact .inr (.inl rfl)
  | seq a b iha ihb =>
    intro hwf s r cs' hs hok hfit h
    simp only [FStmt.toCrep, evaluate_seq] at h
    cases h1 : Crep.evaluate a.toCrep (s.toCrep amb L.base) with
    | error _ => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨r1, cs1⟩ := q
      rw [h1] at h
      rcases iha hwf.1 s r1 cs1 hs hok hfit.1 h1 with ⟨oka, rfl⟩ | rfl | rfl
      · obtain ⟨ea, ca⟩ := mexec_soundAt L amb a hwf.1 s hs oka
        rw [ea] at h1; cases h1; simp only at h
        rw [fixClock_of_le (by simpa [MSt.toCrep] using ca)] at h
        exact ihb hwf.2 (mexec L a true s) r cs' (mexec_shaped L a true s hs) oka hfit.2 h
      · simp only at h; cases h; exact .inr (.inl rfl)
      · simp only at h; cases h; exact .inr (.inr rfl)
  | ite c t e iht ihe =>
    intro hwf s r cs' hs hok hfit h
    simp only [FStmt.toCrep, evaluate_if] at h
    by_cases hd : (c.eval L s).2 = true
    · simp only [eval_defined L amb s hs c hwf.1 hd] at h
      have hok0 : (s.ok && (c.eval L s).2) = true := by simp [hok, hd]
      by_cases hz : (c.eval L s).1 = 0
      · have hnz : ((c.eval L s).1 != 0) = false := by simpa using hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        have hfitE : e.FitsExec L { s with ok := s.ok && (c.eval L s).2 } := by
          unfold FStmt.FitsExec at hfit
          simp [hz] at hfit
          exact hfit
        rw [mexec_ite_zero L c t e s hz]
        exact ihe hwf.2.2 _ r cs' hs hok0 hfitE h
      · have hnz : ((c.eval L s).1 != 0) = true := by simpa using hz
        simp only [hnz, ↓reduceIte] at h
        have hfitT : t.FitsExec L { s with ok := s.ok && (c.eval L s).2 } := by
          unfold FStmt.FitsExec at hfit
          split at hfit
          · exact hfit
          · rename_i hneg; exact absurd hz hneg
        rw [mexec_ite_nonzero L c t e s hz]
        exact iht hwf.2.1 _ r cs' hs hok0 hfitT h
    · simp only [eval_undefined L amb s hs c hwf.1 (by simpa using hd)] at h
      cases h; exact .inr (.inl rfl)
  | «while» n c b ihb =>
    intro hwf s r cs' hs hok hfit h
    exact mloop_classify_tight L amb c b hwf.1 (mexec_soundAt L amb b hwf.2) (ihb hwf.2) n s r cs'
      hs hok hfit h

/-- **Tight per-loop completeness.** Each loop only needs its own tight trip count (`FitsExec`),
not `initial.clock`, avoiding `clock^depth` unrolling blowup on nested loops. -/
theorem mexec_complete_tight (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt) (cs' : CrepState)
    (hwf : p.WF L) (hs : s.Shaped L) (hok : s.ok = true) (hfit : p.FitsExec L s)
    (h : Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (none, cs')) :
    (mexec L p true s).ok = true := by
  rcases mexec_classAt_tight L amb p hwf s none cs' hs hok hfit h with ⟨okp, _⟩ | hr | hr
  · exact okp
  · cases hr
  · cases hr

end PanZk.Compile
