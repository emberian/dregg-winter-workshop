-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenPlacement
import PanZk.Zkvm.SemVmLinksPlain
import Dsig.Tooth

/-! # `PanZk.Zkvm.SemVmLaneWords` — a compiled region's ports and record read words of its lane

`regionFits` and `staticFits` ask that every word a region's ports and its record name is below
`2^wordVars`. They are decidable, but deciding them compiles the region in the kernel: one evaluation
of the sBPF entry region takes 20 seconds and 2 GB, and the fixed-point verifier's largest region
does not survive one. The compiler only names words it has allocated, so the property is a theorem.

* `Below M st`: every word the compiler's state `st` names (its values, its memoized and enable
  words, all operands of its AND and multiplication rows, the running `ok`, `status` and `fuel`, and
  the words named by its effects) is below `M`.
* `below_stepOp`, `below_fold`: an operation keeps it when the words it leaves allocated are below
  `M` and the field slots' words are too (`SlotsIn`: a field value names allocated slots only).
* `tidyOp`: what an operation carries itself: a static read is at a shift or at row 0, a hosted
  circuit's row operands and outputs are words of it, and the four words of each Twist cell fit.
* `region_fits`: a region of tidy operations meets `regionFits`, `staticFits` and `rowsZero`; nothing
  is compiled. The scan uses the initial reservation as a lower bound on the word count.
-/

namespace PanZk.Zkvm.LaneWords

set_option autoImplicit false

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open Dsig.BinField (BinExt320)
open PanZk.Zkvm.BinExtRecursion (BinExtLin)
open PanZk.Zkvm.HiddenLayoutWf PanZk.Zkvm.HiddenPlacement

/-! ## 1. Forms -/

/-- Every word of the form is below `M`. -/
def LB (M : Nat) (l : WordLin) : Prop := ∀ t ∈ l.terms, t.1 < M

variable {M : Nat}

@[simp] theorem lb_const (c : BitVec 64) : LB M (WordLin.const c) := fun _ h => nomatch h
@[simp] theorem lb_zero : LB M WordLin.zero := fun _ h => nomatch h
@[simp] theorem lb_word (i : Nat) : LB M (WordLin.word i) ↔ i < M := by simp [LB, WordLin.word]
@[simp] theorem lb_shift (i : Nat) (op : ShiftOp) : LB M (WordLin.shift i op) ↔ i < M := by simp [LB, WordLin.shift]
theorem mem_toggle {t a : Nat × ShiftOp} : ∀ {l : List (Nat × ShiftOp)}, t ∈ toggleTerm a l → t = a ∨ t ∈ l
  | [], h => Or.inl (List.mem_singleton.mp h)
  | u :: rest, h => by
    unfold toggleTerm at h
    split at h
    · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact (mem_toggle h).imp_right (List.mem_cons_of_mem _)

theorem lb_xor {x y : WordLin} (hx : LB M x) (hy : LB M y) : LB M (x.xorC y) := by
  have : ∀ (ys xs : List (Nat × ShiftOp)), (∀ t ∈ ys, t.1 < M) → (∀ t ∈ xs, t.1 < M) →
      ∀ t ∈ ys.foldl (fun acc t => toggleTerm t acc) xs, t.1 < M := by
    intro ys
    induction ys with
    | nil => exact fun _ _ h => h
    | cons a ys ih =>
      intro xs h1 h2
      refine ih _ (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) fun t ht => ?_
      rcases mem_toggle ht with rfl | ht
      · exact h1 _ List.mem_cons_self
      · exact h2 t ht
  exact this y.terms x.terms hy hx

theorem lb_not {l : WordLin} (h : LB M l) : LB M l.notC := lb_xor h (lb_const _)

theorem lb_bare {l : WordLin} {i : Nat} (h : bareWord? l = some i) (hl : LB M l) : i < M := by
  unfold bareWord? at h
  split at h
  · split at h
    · cases h; exact hl _ List.mem_cons_self
    · cases h
  · cases h

/-! ## 2. States -/

/-- The lane words named by an effect, including its ports. Field rows and slots
are separate indices, with the slot layout handled in `below_stepX`. -/
def portWordsOf : Effect → List Nat
  | .call p => p.vals
  | .read en a f s => [en, a, f, s]
  | .alloc en ptr cells => en :: ptr :: cells.flatMap fun c => [c.1, c.2.1, c.2.2]
  | .hash en ins outs => en :: (ins ++ outs)
  | .hashAl ins outs => ins ++ outs
  | .look p => p.portVals
  | .tread p => p.portVals
  | .mul a b lo hi => [a, b, lo, hi]
  | .block _ ins outs => ins ++ outs
  | .twistRd _ cell en a => [en, a, twInc cell, twOh cell, twRv cell, twT cell]
  | .twistWr cell v => [v, twInc cell, twOh cell, twRv cell, twT cell]
  | .field .. => []

/-- A fixed row is row 0. -/
def rowZ : StaticAt → Bool
  | .shift _ => true
  | .row r => r == 0

def rowOk : Effect → Prop
  | .look p => rowZ p.pos = true
  | _ => True

/-- The AND constraint's three forms and all four forms of a product must fit. -/
def RowBelow (M : Nat) (r : WordAndRow) : Prop := LB M r.a ∧ LB M r.b ∧ LB M r.c

def MulBelow (M : Nat) (r : IntMul64Row) : Prop :=
  LB M r.lhs ∧ LB M r.rhs ∧ LB M r.lo ∧ LB M r.hi

def RowsBelow (M : Nat) (rs : List WordAndRow) : Prop := ∀ r ∈ rs, RowBelow M r

theorem RowsBelow.cons {rs : List WordAndRow} {r : WordAndRow} (hr : RowBelow M r)
    (hs : RowsBelow M rs) : RowsBelow M (r :: rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hr
  · exact hs x hx

theorem RowsBelow.append {rs ts : List WordAndRow} (hr : RowsBelow M rs) (ht : RowsBelow M ts) :
    RowsBelow M (rs ++ ts) := fun x hx => (List.mem_append.mp hx).elim (hr x) (ht x)

theorem lb_shiftLinId {l : WordLin} (hl : LB M l) (op : ShiftOp) : LB M (shiftLinId l op) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hl u hu

theorem row_eq {a b : WordLin} (ha : LB M a) (hb : LB M b) : RowBelow M (WordAndRow.eqLin a b) :=
  ⟨lb_zero, lb_zero, fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)⟩

theorem row_pin {en v : WordLin} {i : Nat} (he : LB M en) (hi : i < M) (hv : LB M v) :
    RowBelow M (pinRow en i v) := ⟨lb_not he, lb_xor ((lb_word _).mpr hi) hv, lb_zero⟩

theorem rows_pin {en : WordLin} {is : List Nat} (he : LB M en) (hi : ∀ i ∈ is, i < M) :
    RowsBelow M (is.map fun i => pinRow en i WordLin.zero) := by
  intro r hr
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hr
  exact row_pin he (hi i hi') lb_zero

theorem rows_pin4 {en : WordLin} {n : Nat} {rs : List WordAndRow}
    (he : LB M en) (hn : n + 4 ≤ M) (hs : RowsBelow M rs) :
    RowsBelow M (pinRow en n WordLin.zero :: pinRow en (n + 1) WordLin.zero ::
      pinRow en (n + 2) WordLin.zero :: pinRow en (n + 3) WordLin.zero :: rs) :=
  .cons (row_pin he (by omega) lb_zero) (.cons (row_pin he (by omega) lb_zero)
    (.cons (row_pin he (by omega) lb_zero) (.cons (row_pin he (by omega) lb_zero) hs)))

theorem row_borrow {a b : WordLin} {i : Nat} (ha : LB M a) (hb : LB M b) (hi : i < M) :
    RowBelow M (borrowRow a b i) :=
  ⟨lb_xor ha hb, lb_xor hb ((lb_shift _ _).mpr hi),
   lb_xor ((lb_shift _ _).mpr hi) ((lb_word _).mpr hi)⟩

theorem row_add {a b : WordLin} {i : Nat} (ha : LB M a) (hb : LB M b) (hi : i < M) (c : Bool) :
    RowBelow M (add64Row a b i c) := by
  have hw := (lb_word _).mpr hi
  have hs := lb_xor (lb_xor ha hb) hw
  exact ⟨lb_shiftLinId (lb_xor hb hw) _, lb_shiftLinId (lb_xor ha hw) _,
    lb_xor (lb_xor hs (lb_const _)) (lb_shiftLinId hs _)⟩

theorem row_gate {a b : WordLin} {i : Nat} (g : Gate) (ha : LB M a) (hb : LB M b) (hi : i < M) :
    RowBelow M (g.row a b i) := by
  cases g with
  | and => exact ⟨ha, hb, (lb_word _).mpr hi⟩
  | or => exact ⟨lb_not ha, lb_not hb, lb_not ((lb_word _).mpr hi)⟩
  | bor => exact row_borrow ha hb hi
  | add => exact row_add ha hb hi false
  | sub => exact row_add ha (lb_not hb) hi true

/-- **Every word the state names is below `M`**, and every fixed row it reads is row 0. -/
structure Below (M : Nat) (st : RSt) : Prop where
  pos : 7 ≤ M
  env : ∀ l ∈ st.env, LB M l
  mat : ∀ e ∈ st.mat, e.2 < M ∧ LB M e.1
  memo : ∀ e ∈ st.memo, e.2.2.2 < M ∧ LB M e.2.1 ∧ LB M e.2.2.1
  ok : LB M st.ok
  status : LB M st.status
  trapped : LB M st.trapped
  fuel : LB M st.fuel
  eff : ∀ e ∈ st.effects, (∀ x ∈ portWordsOf e, x < M) ∧ rowOk e
  rows : RowsBelow M st.rows
  muls : ∀ r ∈ st.muls, MulBelow M r

/-- A cached form referring to the first word beyond the lane is rejected even when its destination fits. -/
#tooth tooth_cache_operand : ∀ {st : RSt}, 0 < M →
    ¬ Below M { st with mat := (WordLin.word M, 0) :: st.mat } := by
  intro st _ h
  exact Nat.lt_irrefl M ((lb_word _).mp (h.mat _ List.mem_cons_self).2)

/-- A gate with an out-of-lane input cannot be hidden in the rows. -/
#tooth tooth_row_operand : ∀ {st : RSt},
    ¬ Below M { st with rows := ⟨WordLin.word M, WordLin.zero, WordLin.zero⟩ :: st.rows } := by
  intro st h
  exact Nat.lt_irrefl M ((lb_word _).mp (h.rows _ List.mem_cons_self).1)

/-- An out-of-range high product limb also violates the invariant. -/
#tooth tooth_high_limb : ∀ {st : RSt},
    ¬ Below M { st with muls := ⟨WordLin.zero, WordLin.zero, WordLin.zero, WordLin.word M⟩ :: st.muls } := by
  intro st h
  exact Nat.lt_irrefl M ((lb_word _).mp (h.muls _ List.mem_cons_self).2.2.2)

/-- An effect alone cannot name a product operand outside the lane, even if
the multiplication row list is unchanged. -/
#tooth tooth_mul_effect : ∀ {st : RSt} {b lo hi : Nat},
    ¬ Below M { st with effects := [.mul M b lo hi] } := by
  intro st b lo hi h
  exact Nat.lt_irrefl M ((h.eff _ List.mem_cons_self).1 M List.mem_cons_self)

/-- The allocation pointer must fit even when the cell list is empty. -/
#tooth tooth_alloc_pointer : ∀ {st : RSt} {en : Nat},
    ¬ Below M { st with effects := [.alloc en M []] } := by
  intro st en h
  exact Nat.lt_irrefl M ((h.eff _ List.mem_cons_self).1 M (List.mem_cons_of_mem _ List.mem_cons_self))

/-- A state that only adds values, effects and rows keeps it. -/
theorem Below.add {s s' : RSt} (h : Below M s) (es : List WordLin) (fx : List Effect) (he : s'.env = s.env ++ es)
    (hf : s'.effects = fx ++ s.effects) (hm : s'.mat = s.mat) (hn : s'.memo = s.memo) (ho : s'.ok = s.ok)
    (hs : s'.status = s.status) (ht : s'.trapped = s.trapped) (hu : s'.fuel = s.fuel)
    (hr : RowsBelow M s'.rows) (hmu : ∀ r ∈ s'.muls, MulBelow M r) (hes : ∀ l ∈ es, LB M l)
    (hfx : ∀ e ∈ fx, (∀ x ∈ portWordsOf e, x < M) ∧ rowOk e) : Below M s' := by
  refine ⟨h.pos, fun l hl => ?_, by rw [hm]; exact h.mat, by rw [hn]; exact h.memo, by rw [ho]; exact h.ok,
    by rw [hs]; exact h.status, by rw [ht]; exact h.trapped, by rw [hu]; exact h.fuel, fun e hm' => ?_, hr, hmu⟩
  · rw [he] at hl
    exact (List.mem_append.mp hl).elim (h.env l) (hes l)
  · rw [hf] at hm'
    exact (List.mem_append.mp hm').elim (hfx e) (h.eff e)

theorem below_val {st : RSt} (h : Below M st) (i : Nat) : LB M (val st i) := by
  unfold val
  rw [List.getD_eq_getElem?_getD]
  cases hi : st.env[i]? with
  | none => exact lb_zero
  | some l => exact h.env l (List.mem_of_getElem? hi)

theorem below_vals {st : RSt} (h : Below M st) (is : List Nat) : ∀ l ∈ is.map (val st), LB M l := by
  intro l hl
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
  exact below_val h i

/-! ## 3. Committing a value -/

theorem next_mat (l : WordLin) (st : RSt) : st.next ≤ (materialize l st).2.next := by
  unfold materialize
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem below_mat {st : RSt} (h : Below M st) {l : WordLin} (hl : LB M l) (hM : (materialize l st).2.next ≤ M) :
    Below M (materialize l st).2 ∧ (materialize l st).1 < M := by
  unfold materialize at hM ⊢
  split
  · rename_i i hb; exact ⟨h, lb_bare hb hl⟩
  · rename_i hb
    rw [hb] at hM
    dsimp only at hM
    split
    · rename_i m hm; exact ⟨h, (h.mat m (List.mem_of_find?_eq_some hm)).1⟩
    · rename_i hm
      rw [hm] at hM
      have hlt : st.next < M := hM
      refine ⟨⟨h.pos, h.env, fun e he => ?_, h.memo, h.ok, h.status, h.trapped, h.fuel, h.eff,
        .cons (row_eq ((lb_word _).mpr hlt) hl) h.rows, h.muls⟩, hlt⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hlt, hl⟩
      · exact h.mat e he

theorem next_mask (c : WordLin) (st : RSt) : st.next ≤ (asMask c st).2.next := by
  unfold asMask
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · split
      · exact Nat.le_refl _
      · exact next_mat _ st
    · exact Nat.le_trans (next_mat c st) (next_mat _ _)

theorem lb_spread {l : WordLin} (h : LB M l) : LB M (spread l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem lb_of_mem {l r : WordLin} (hl : LB M l) (h : ∀ t ∈ r.terms, ∃ u ∈ l.terms, u.1 = t.1) : LB M r := by
  intro t ht
  obtain ⟨u, hu, e⟩ := h t ht
  exact e ▸ hl u hu

theorem lb_fuse {a b l : WordLin} (ha : LB M a) (hb : LB M b) (h : a.andFuse? b = some l) : LB M l := by
  intro t ht
  obtain ⟨u, hu, e⟩ := WordLin.andFuse?_mem h t ht
  rw [← e]
  exact (List.mem_append.mp hu).elim (ha u) (hb u)

theorem lb_lowBit {l : WordLin} (hl : LB M l) : LB M (lowBit l) := by
  unfold lowBit
  cases h : l.andC? 1#64 with
  | none => exact lb_zero
  | some x => exact lb_fuse hl (lb_const 1#64) h

theorem row_stop {ok a : WordLin} {i : Nat} (hok : LB M ok) (ha : LB M a) (hi : i < M) :
    RowBelow M (stopRow ok a i) := by
  have hs := lb_xor ((lb_shift i (.sll 1)).mpr hi) (lb_lowBit (lb_not hok))
  exact ⟨ha, lb_xor ha hs, lb_xor hs ((lb_word _).mpr hi)⟩

theorem below_mask {st : RSt} (h : Below M st) {c : WordLin} (hc : LB M c) (hM : (asMask c st).2.next ≤ M) :
    Below M (asMask c st).2 ∧ LB M (asMask c st).1 := by
  unfold asMask at hM ⊢
  split
  · exact ⟨h, hc⟩
  · rename_i h1
    rw [ite_eq_right h1] at hM
    dsimp only at hM ⊢
    cases ht : c.topForm? with
    | some t =>
      rw [ht] at hM
      have hlt : LB M t := lb_of_mem hc (WordLin.topForm?_mem ht)
      dsimp only at hM ⊢
      split
      · exact ⟨h, lb_xor (lb_spread hlt) (lb_const _)⟩
      · rename_i h2
        rw [ite_eq_right h2] at hM
        obtain ⟨hb, hx⟩ := below_mat h hlt hM
        exact ⟨hb, lb_xor ((lb_shift _ _).mpr hx) (lb_const _)⟩
    | none =>
      rw [ht] at hM
      dsimp only at hM ⊢
      obtain ⟨hb, hx⟩ := below_mat h hc (Nat.le_trans (next_mat _ _) hM)
      obtain ⟨hb2, hx2⟩ := below_mat hb ((lb_shift _ _).mpr hx) hM
      exact ⟨hb2, (lb_shift _ _).mpr hx2⟩

theorem next_gate (g : Gate) (a b : WordLin) (st : RSt) : st.next ≤ (gate g a b st).2.next := by
  unfold gate
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem below_gate {st : RSt} (h : Below M st) (g : Gate) (a b : WordLin) (ha : LB M a) (hb : LB M b) (hM : (gate g a b st).2.next ≤ M) :
    Below M (gate g a b st).2 ∧ (gate g a b st).1 < M := by
  unfold gate at hM ⊢
  cases hs : seen st.memo g a b with
  | some n =>
    refine ⟨h, ?_⟩
    unfold seen at hs
    split at hs
    · rename_i hf; cases hs; exact (h.memo _ (findGate_mem hf)).1
    · split at hs
      · exact (h.memo _ (findGate_mem hs)).1
      · cases hs
  | none =>
    rw [hs] at hM
    have hlt : st.next < M := hM
    refine ⟨⟨h.pos, h.env, h.mat, fun e he => ?_, h.ok, h.status, h.trapped, h.fuel, h.eff,
      .cons (row_gate g ha hb hlt) h.rows, h.muls⟩, hlt⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hlt, ha, hb⟩
    · exact h.memo e he

theorem next_id (l : WordLin) (st : RSt) : st.next ≤ (asId l st).2.next := by
  have := next_mat l st
  unfold asId
  split
  · exact Nat.le_refl _
  · exact this

theorem below_id {st : RSt} (h : Below M st) {l : WordLin} (hl : LB M l) (hM : (asId l st).2.next ≤ M) :
    Below M (asId l st).2 ∧ LB M (asId l st).1 := by
  unfold asId at hM ⊢
  split
  · exact ⟨h, hl⟩
  · rename_i h1
    rw [ite_eq_right h1] at hM
    obtain ⟨hm, hi⟩ := below_mat h hl hM
    exact ⟨hm, (lb_word _).mpr hi⟩

theorem next_list : ∀ (ls : List WordLin) (st : RSt), st.next ≤ (matList ls st).2.next
  | [], _ => Nat.le_refl _
  | l :: ls, st => Nat.le_trans (next_mat l st) (next_list ls _)

theorem below_list : ∀ {ls : List WordLin} {st : RSt}, Below M st → (∀ l ∈ ls, LB M l) → (matList ls st).2.next ≤ M →
    Below M (matList ls st).2 ∧ ∀ x ∈ (matList ls st).1, x < M
  | [], _, h, _, _ => ⟨h, fun _ hx => absurd hx List.not_mem_nil⟩
  | l :: ls, st, h, hl, hM => by
    have hM' : (matList ls (materialize l st).2).2.next ≤ M := hM
    obtain ⟨h1, hx⟩ := below_mat h (hl l List.mem_cons_self) (Nat.le_trans (next_list ls _) hM')
    obtain ⟨h2, hxs⟩ := below_list h1 (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) hM'
    refine ⟨h2, fun x hx' => ?_⟩
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact hx
    · exact hxs x hx'

theorem next_enable (c : WordLin) (st : RSt) : st.next ≤ (enable c st).2.next := by
  have h1 := next_mask c st
  unfold enable
  dsimp only
  split
  · exact Nat.le_trans h1 (next_mat _ _)
  · exact Nat.le_trans h1 (next_gate _ _ _ _)

theorem below_enable {st : RSt} (h : Below M st) {c : WordLin} (hc : LB M c) (hM : (enable c st).2.next ≤ M) :
    Below M (enable c st).2 ∧ (enable c st).1.1 < M ∧ LB M (enable c st).1.2 := by
  have hm := fun hx => below_mask h hc hx
  unfold enable at hM ⊢
  generalize asMask c st = r1 at hm hM ⊢
  obtain ⟨m, s1⟩ := r1
  dsimp only at hm hM ⊢
  split
  · rename_i h1
    rw [ite_eq_left h1] at hM
    obtain ⟨hb, _⟩ := hm (Nat.le_trans (next_mat _ _) hM)
    obtain ⟨hb2, hx⟩ := below_mat hb hb.ok hM
    exact ⟨hb2, hx, hb.ok⟩
  · rename_i h1
    rw [ite_eq_right h1] at hM
    obtain ⟨hb, hm⟩ := hm (Nat.le_trans (next_gate _ _ _ _) hM)
    obtain ⟨hb2, hx⟩ := below_gate hb .and s1.ok m hb.ok hm hM
    exact ⟨hb2, hx, (lb_shift _ _).mpr hx⟩

/-! ## 4. One operation -/

/-- A hosted block can carry an arbitrary AND circuit. Check each local word
before renaming it into the surrounding lane. -/
def tidyRow (n : Nat) (r : WordAndRow) : Bool :=
  [r.a, r.b, r.c].all fun l => l.terms.all fun t => decide (t.1 < n)

theorem tidyRow_rename {n : Nat} {r : WordAndRow} (h : tidyRow n r = true) {ρ : Nat → Nat}
    (hf : ∀ i, i < n → ρ i < M) : RowBelow M (r.rename ρ) := by
  have go : ∀ l ∈ [r.a, r.b, r.c], LB M (l.rename ρ) := by
    intro l hl t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hf u.1 (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h l hl) u hu))
  exact ⟨go _ (by simp), go _ (by simp), go _ (by simp)⟩

/-- What an operation says of its own words and rows. -/
def tidyOp (M : Nat) : SOp → Bool
  | .look _ _ pos _ _ _ => rowZ pos
  | .peek _ _ pos _ => rowZ pos
  | .block c _ => decide (c.val.outputOffset + c.val.outputWords ≤ c.val.numWords) && c.val.andRows.all (tidyRow c.val.numWords)
  | .twistRd _ cell .. | .twistWr cell _ => decide (twT cell < M)
  | _ => true

theorem next_add (sub : Bool) (a b : WordLin) (st : RSt) : st.next ≤ (opAdd sub a b st).next := by
  unfold opAdd
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_trans (next_id a st) (next_id b _)) (next_gate _ _ _ _)

theorem next_zero (neg : Bool) (a : WordLin) (st : RSt) : st.next ≤ (opZero neg a st).next := by
  unfold opZero
  split
  · exact Nat.le_refl _
  · exact next_gate _ _ _ _

theorem next_stepOp (st : RSt) (op : SOp) : st.next ≤ (stepOp st op).next := by
  cases op with
  | shift a op =>
    simp only [stepOp, opShift]
    split
    · exact Nat.le_refl _
    · exact next_mat _ _
  | add a b => exact next_add _ _ _ _
  | sub a b => exact next_add _ _ _ _
  | mul a b =>
    have h1 := next_mat (val st a) st
    have h2 := next_mat (val st b) (materialize (val st a) st).2
    exact Nat.le_add_right_of_le (Nat.le_trans h1 h2)
  | bit0 a => exact next_mask _ _
  | mux m t f =>
    simp only [stepOp, opMux]
    split
    · exact next_mask _ _
    · exact Nat.le_succ_of_le (next_mask _ _)
  | trap c => exact Nat.le_succ_of_le (next_mask _ _)
  | consRead c p => exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (next_mat _ _))
  | consAlloc c f g =>
    exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (next_mat _ _)))
  | hashRead c p =>
    exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (next_mat _ _)))
  | hashAlloc c v0 v1 v2 v3 => exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (next_list _ _))
  | hash c ins => exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (next_list _ _))
  | call c k a0 a1 cs adj =>
    exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_mat _ _)
      (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_list _ _) (next_mat _ _))))))
  | callRow0 c src a0 a1 cs =>
    exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_mat _ _)
      (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_list _ _) (next_mat _ _))))))
  | hashAl ins nout => exact Nat.le_add_right_of_le (next_list _ _)
  | look c src pos a0 a1 cs =>
    exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_mat _ _)
      (Nat.le_trans (next_mat _ _) (Nat.le_trans (next_list _ _) (next_mat _ _))))))
  | peek c src pos n =>
    exact Nat.le_succ_of_le (Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (Nat.le_trans (next_mat _ _) (next_mat _ _))))
  | tread c key tbl pos n => exact Nat.le_add_right_of_le (Nat.le_trans (next_enable _ _) (next_mat _ _))
  | block c ins => exact Nat.le_add_right_of_le (next_list _ _)
  | twistRd p cell c a => exact Nat.le_trans (next_enable _ _) (next_mat _ _)
  | twistWr cell v => exact next_mat _ _
  | reserve n => exact Nat.le_add_right _ _
  | and a b =>
    simp only [stepOp, opAnd]
    split
    · exact Nat.le_refl _
    · exact next_gate _ _ _ _
  | or a b =>
    simp only [stepOp, opOr]
    split
    · exact Nat.le_refl _
    · exact next_gate _ _ _ _
  | ltu a b => exact next_gate _ _ _ _
  | isZero a => exact next_zero _ _ _
  | neZero a => exact next_zero _ _ _
  | _ => exact Nat.le_refl _

theorem range_words {n k : Nat} (h : n + k ≤ M) : ∀ x ∈ (List.range k).map (n + ·), x < M := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  show n + i < M
  omega

theorem lb_words {xs : List Nat} (h : ∀ x ∈ xs, x < M) : ∀ l ∈ xs.map WordLin.word, LB M l := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  exact (lb_word x).mpr (h x hx)

/-- A pushed form of words below `M`. -/
theorem below_push {st : RSt} (h : Below M st) {l : WordLin} (hl : LB M l) : Below M (pushVal l st) :=
  h.add [_] [] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simpa using hl) (by simp)

theorem below_opAdd {st : RSt} (h : Below M st) (sub : Bool) {a b : WordLin} (ha : LB M a) (hb : LB M b)
    (hM : (opAdd sub a b st).next ≤ M) : Below M (opAdd sub a b st) := by
  unfold opAdd at hM ⊢
  split
  · exact below_push h ha
  · rename_i c1
    rw [ite_eq_right c1] at hM
    split
    · exact below_push h (lb_const _)
    · rename_i c2
      rw [ite_eq_right c2] at hM
      split
      · exact below_push h hb
      · rename_i c3
        rw [ite_eq_right c3] at hM
        have hM' : (gate (if sub then .sub else .add) (asId a st).1 (asId b (asId a st).2).1 (asId b (asId a st).2).2).2.next ≤ M := hM
        have n3 := next_gate (if sub then .sub else .add) (asId a st).1 (asId b (asId a st).2).1 (asId b (asId a st).2).2
        have n2 := next_id b (asId a st).2
        obtain ⟨h1, ha1⟩ := below_id h ha (by omega)
        obtain ⟨h2, hb2⟩ := below_id h1 hb (by omega)
        obtain ⟨h3, hx⟩ := below_gate h2 _ _ _ ha1 hb2 hM'
        exact below_push h3 ((lb_word _).mpr hx)

theorem below_opZero {st : RSt} (h : Below M st) (neg : Bool) {a : WordLin} (ha : LB M a)
    (hM : (opZero neg a st).next ≤ M) : Below M (opZero neg a st) := by
  unfold opZero at hM ⊢
  split
  · cases neg
    · exact below_push h ha
    · exact below_push h (lb_not ha)
  · rename_i c1
    rw [ite_eq_right c1] at hM
    obtain ⟨h1, hx⟩ := below_gate h .bor WordLin.zero a lb_zero ha hM
    cases neg
    · exact below_push h1 ((lb_shift _ _).mpr hx)
    · exact below_push h1 (lb_not ((lb_shift _ _).mpr hx))

theorem below_opCall {st : RSt} (h : Below M st) {c k a0 a1 : WordLin} {cs : List WordLin} (adj : Bool) (row0 : Option Nat)
    (hc : LB M c) (hk : LB M k) (h0 : LB M a0) (h1 : LB M a1) (hcs : ∀ l ∈ cs, LB M l)
    (hM : (opCall c k a0 a1 cs adj st row0).next ≤ M) : Below M (opCall c k a0 a1 cs adj st row0) := by
  unfold opCall at hM ⊢
  dsimp only at hM ⊢
  have m2 := next_mat k (enable c st).2
  generalize hr1 : enable c st = r1 at hM m2 ⊢
  have m3 := next_mat a0 (materialize k r1.2).2
  generalize hr2 : materialize k r1.2 = r2 at hM m2 m3 ⊢
  have m4 := next_mat a1 (materialize a0 r2.2).2
  generalize hr3 : materialize a0 r2.2 = r3 at hM m3 m4 ⊢
  have m5 := next_list cs (materialize a1 r3.2).2
  generalize hr4 : materialize a1 r3.2 = r4 at hM m4 m5 ⊢
  have m6 := next_mat (matList cs r4.2).2.fuel (matList cs r4.2).2
  generalize hrc : matList cs r4.2 = rc at hM m5 m6 ⊢
  generalize hr5 : materialize rc.2.fuel rc.2 = r5 at hM m6 ⊢
  have hM' : r5.2.next + 4 ≤ M := hM
  obtain ⟨b1, e1, en⟩ := hr1 ▸ below_enable h hc (by rw [hr1]; omega)
  obtain ⟨b2, e2⟩ := hr2 ▸ below_mat b1 hk (by rw [hr2]; omega)
  obtain ⟨b3, e3⟩ := hr3 ▸ below_mat b2 h0 (by rw [hr3]; omega)
  obtain ⟨b4, e4⟩ := hr4 ▸ below_mat b3 h1 (by rw [hr4]; omega)
  obtain ⟨b5, e5⟩ := hrc ▸ below_list b4 hcs (by rw [hrc]; omega)
  obtain ⟨b6, e6⟩ := hr5 ▸ below_mat b5 b5.fuel (by rw [hr5]; omega)
  have hw : ∀ i, i < 4 → r5.2.next + i < M := fun i hi => by omega
  refine ⟨b6.pos, fun l hl => ?_, b6.mat, b6.memo, lb_not ((lb_shift _ _).mpr (hw 3 (by decide))),
    lb_xor b6.status ((lb_word _).mpr (hw 2 (by decide))), b6.trapped, (lb_word _).mpr (hw 1 (by decide)), fun e he => ?_,
    .cons (row_pin en (hw 0 (by decide)) lb_zero)
      (.cons (row_pin en (hw 1 (by decide)) ((lb_word _).mpr e6))
        (.cons (row_pin en (hw 2 (by decide)) lb_zero)
          (.cons (row_stop b6.ok ((lb_word _).mpr (hw 2 (by decide))) (hw 3 (by decide))) b6.rows))),
    b6.muls⟩
  · rcases List.mem_append.mp hl with hl | hl
    · exact b6.env l hl
    · rw [List.mem_singleton.mp hl]; exact (lb_word _).mpr (hw 0 (by decide))
  · rcases List.mem_cons.mp he with rfl | he
    · refine ⟨fun x hx => ?_, trivial⟩
      rcases List.mem_append.mp (show x ∈ [_, _, _, _, _, _, _, _] ++ rc.1 from hx) with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have := hw 0 (by decide)
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · exact e5 x hx
    · exact b6.eff e he

theorem below_stepOp {st : RSt} (h : Below M st) (op : SOp) (hop : tidyOp M op = true) (hM : (stepOp st op).next ≤ M) :
    Below M (stepOp st op) := by
  have V := below_val h
  have Vs := below_vals h
  have P := h.pos
  cases op with
  | const c => exact h.add [_] [] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simp) (by simp)
  | xor a b => exact h.add [_] [] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simpa using lb_xor (V a) (V b)) (by simp)
  | not a => exact h.add [_] [] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simpa using lb_not (V a)) (by simp)
  | and a b =>
    simp only [stepOp, opAnd] at hM ⊢
    cases hl : (val st a).andFuse? (val st b) with
    | some l => exact below_push h (lb_fuse (V a) (V b) hl)
    | none =>
      rw [hl] at hM
      obtain ⟨h1, hx⟩ := below_gate h _ _ _ (V a) (V b) hM
      exact below_push h1 ((lb_word _).mpr hx)
  | or a b =>
    simp only [stepOp, opOr] at hM ⊢
    cases hl : (val st a).notC.andFuse? (val st b).notC with
    | some l => exact below_push h (lb_not (lb_fuse (lb_not (V a)) (lb_not (V b)) hl))
    | none =>
      rw [hl] at hM
      obtain ⟨h1, hx⟩ := below_gate h _ _ _ (V a) (V b) hM
      exact below_push h1 ((lb_word _).mpr hx)
  | shift a op =>
    simp only [stepOp, opShift] at hM ⊢
    cases hl : (val st a).shiftC? op with
    | some l => exact below_push h (lb_of_mem (V a) (WordLin.shiftC?_mem hl))
    | none =>
      rw [hl] at hM
      obtain ⟨h1, hx⟩ := below_mat h (V a) hM
      exact below_push h1 ((lb_shift _ _).mpr hx)
  | add a b => exact below_opAdd h false (V a) (V b) hM
  | sub a b => exact below_opAdd h true (V a) (V b) hM
  | mul a b =>
    have hM' : (materialize (val st b) (materialize (val st a) st).2).2.next + 2 ≤ M := hM
    have m2 := next_mat (val st b) (materialize (val st a) st).2
    obtain ⟨h1, ea⟩ := below_mat h (V a) (by omega)
    obtain ⟨h2, eb⟩ := below_mat h1 (V b) (by omega)
    exact h2.add [_, _] [_] (List.append_assoc _ [_] [_]) rfl rfl rfl rfl rfl rfl rfl
      h2.rows
      (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨(lb_word _).mpr ea, (lb_word _).mpr eb, (lb_word _).mpr (by omega), (lb_word _).mpr (by omega)⟩
        · exact h2.muls r hr)
      (by simp; omega)
      (by simp [portWordsOf, rowOk]; omega)
  | ltu a b =>
    obtain ⟨h1, hx⟩ := below_gate h .bor (val st a) (val st b) (V a) (V b) hM
    exact below_push h1 ((lb_shift _ _).mpr hx)
  | isZero a => exact below_opZero h true (V a) hM
  | neZero a => exact below_opZero h false (V a) hM
  | bit0 a =>
    obtain ⟨h1, hx⟩ := below_mask h (V a) hM
    exact below_push h1 hx
  | mux m t f =>
    simp only [stepOp, opMux] at hM ⊢
    cases hl : (asMask (val st m) st).1.andFuse? ((val st t).xorC (val st f)) with
    | some l =>
      rw [hl] at hM
      obtain ⟨h1, hx⟩ := below_mask h (V m) hM
      exact below_push h1 (lb_xor (lb_fuse hx (lb_xor (V t) (V f)) hl) (V f))
    | none =>
      rw [hl] at hM
      have hM' : (asMask (val st m) st).2.next < M := hM
      obtain ⟨h1, em⟩ := below_mask h (V m) (Nat.le_of_lt hM')
      exact h1.add [_] [] rfl rfl rfl rfl rfl rfl rfl rfl
        (.cons ⟨em, lb_xor (V t) (V f), lb_xor ((lb_word _).mpr hM') (V f)⟩ h1.rows) h1.muls
        (by simp; exact hM') (by simp)
  | trap c =>
    have hM' : (asMask (val st c) st).2.next < M := hM
    obtain ⟨h1, em⟩ := below_mask h (V c) (Nat.le_of_lt hM')
    have hn : LB M (WordLin.shift (asMask (val st c) st).2.next (.sar 63)) := (lb_shift _ _).mpr hM'
    refine ⟨h1.pos, h1.env, fun e he => ?_, h1.memo, hn, h1.status, lb_xor (lb_xor h1.trapped h1.ok) hn, h1.fuel, h1.eff,
      .cons ⟨h1.ok, lb_not em, (lb_word _).mpr hM'⟩ h1.rows, h1.muls⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hM', hn⟩
    · exact h1.mat e he
  | consRead c p =>
    have hM' : (materialize (val st p) (enable (val st c) st).2).2.next + 2 ≤ M := hM
    have m2 := next_mat (val st p) (enable (val st c) st).2
    obtain ⟨h1, e1, en⟩ := below_enable h (V c) (by omega)
    obtain ⟨h2, e2⟩ := below_mat h1 (V p) (by omega)
    exact h2.add [_, _] [_] (List.append_assoc _ [_] [_]) rfl rfl rfl rfl rfl rfl rfl
      (.cons (row_pin en (by omega) lb_zero) (.cons (row_pin en (by omega) lb_zero) h2.rows)) h2.muls
      (by simp; omega)
      (by simp [portWordsOf, rowOk]; omega)
  | consAlloc c f g =>
    have hM' : (materialize (val st g) (materialize (val st f) (enable (val st c) st).2).2).2.next + 1 ≤ M := hM
    have m2 := next_mat (val st f) (enable (val st c) st).2
    have m3 := next_mat (val st g) (materialize (val st f) (enable (val st c) st).2).2
    obtain ⟨h1, e1, en⟩ := below_enable h (V c) (by omega)
    obtain ⟨h2, e2⟩ := below_mat h1 (V f) (by omega)
    obtain ⟨h3, e3⟩ := below_mat h2 (V g) (by omega)
    exact h3.add [_] [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (.cons (row_pin en (by omega) lb_zero) h3.rows) h3.muls
      (by simp; omega) (by simp [portWordsOf, rowOk]; omega)
  | hashRead c p =>
    simp only [stepOp, opHashRead] at hM ⊢
    have m2 := next_mat (val st p) (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : materialize (val st p) r1.2 = r2 at hM m2 ⊢
    have m3 := next_mat ((WordLin.word r2.1).xorC (WordLin.const 1#64)) r2.2
    generalize hr3 : materialize ((WordLin.word r2.1).xorC (WordLin.const 1#64)) r2.2 = r3 at hM m3 ⊢
    have hM' : r3.2.next + 4 ≤ M := hM
    obtain ⟨h1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    obtain ⟨h2, e2⟩ := hr2 ▸ below_mat h1 (V p) (by rw [hr2]; omega)
    obtain ⟨h3, e3⟩ := hr3 ▸ below_mat h2 (lb_xor ((lb_word _).mpr e2) (lb_const _)) (by rw [hr3]; omega)
    clear hM
    refine h3.add [WordLin.word r3.2.next, WordLin.word (r3.2.next + 1), WordLin.word (r3.2.next + 2),
      WordLin.word (r3.2.next + 3)] [_, _] (by simp [pushVal]) rfl rfl rfl rfl rfl rfl rfl
      (rows_pin4 en hM' h3.rows) h3.muls
      (by simp; omega) fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals
      refine ⟨fun x hx => ?_, trivial⟩
      simp only [portWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  | hashAlloc c v0 v1 v2 v3 =>
    simp only [stepOp, opHashAlloc] at hM ⊢
    have m2 := next_list [val st v0, val st v1, val st v2, val st v3] (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : matList [val st v0, val st v1, val st v2, val st v3] r1.2 = r2 at hM m2 ⊢
    have hM' : r2.2.next + 2 ≤ M := hM
    obtain ⟨h1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    have hv : ∀ l ∈ [val st v0, val st v1, val st v2, val st v3], LB M l := Vs [v0, v1, v2, v3]
    obtain ⟨h2, e2⟩ := hr2 ▸ below_list h1 hv (by rw [hr2]; omega)
    have hd : ∀ k, r2.1.getD k 0 < M := fun k => by
      rw [List.getD_eq_getElem?_getD]
      cases hk : r2.1[k]? with
      | none => show 0 < M; omega
      | some x => exact e2 x (List.mem_of_getElem? hk)
    refine h2.add [_] [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (.cons (row_pin en (by omega) lb_zero)
        (.cons (row_eq ((lb_word _).mpr (by omega)) (lb_xor ((lb_word _).mpr (by omega)) (lb_const _))) h2.rows)) h2.muls
      (by simp; omega) ?_
    intro e he
    rw [List.mem_singleton.mp he]
    refine ⟨fun x hx => ?_, trivial⟩
    simp only [portWordsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e1
    · omega
    · omega
    · exact hd 0
    · exact hd 1
    · omega
    · exact hd 2
    · exact hd 3
  | hash c ins =>
    simp only [stepOp, opHash] at hM ⊢
    have m2 := next_list (ins.map (val st)) (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : matList (ins.map (val st)) r1.2 = r2 at hM m2 ⊢
    have hM' : r2.2.next + 4 ≤ M := hM
    obtain ⟨h1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    obtain ⟨h2, e2⟩ := hr2 ▸ below_list h1 (Vs ins) (by rw [hr2]; omega)
    clear hM
    refine h2.add [WordLin.word r2.2.next, WordLin.word (r2.2.next + 1), WordLin.word (r2.2.next + 2),
      WordLin.word (r2.2.next + 3)] [_] (by simp [pushVal]) rfl rfl rfl rfl rfl rfl rfl
      (rows_pin4 en hM' h2.rows) h2.muls
      (by simp; omega) ?_
    intro e he
    rw [List.mem_singleton.mp he]
    refine ⟨fun x hx => ?_, trivial⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact e1
    · rcases List.mem_append.mp hx with hx | hx
      · exact e2 x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  | call c k a0 a1 cs adj => exact below_opCall h adj none (V c) (V k) (V a0) (V a1) (Vs cs) hM
  | callRow0 c src a0 a1 cs => exact below_opCall h false (some src) (V c) (lb_const _) (V a0) (V a1) (Vs cs) hM
  | hashAl ins nout =>
    have hM' : (matList (ins.map (val st)) st).2.next + nout ≤ M := hM
    obtain ⟨h1, e1⟩ := below_list h (Vs ins) (by omega)
    have hr := range_words hM'
    refine h1.add _ [_] rfl rfl rfl rfl rfl rfl rfl rfl h1.rows h1.muls (lb_words hr) fun e he => ?_
    rw [List.mem_singleton.mp he]
    exact ⟨fun x hx => (List.mem_append.mp hx).elim (e1 x) (hr x), trivial⟩
  | look c src pos a0 a1 cs =>
    simp only [stepOp, opLook] at hM ⊢
    have m2 := next_mat (WordLin.const (BitVec.ofNat 64 src)) (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : materialize (WordLin.const (BitVec.ofNat 64 src)) r1.2 = r2 at hM m2 ⊢
    have m3 := next_mat (val st a0) r2.2
    generalize hr3 : materialize (val st a0) r2.2 = r3 at hM m3 ⊢
    have m4 := next_mat (val st a1) r3.2
    generalize hr4 : materialize (val st a1) r3.2 = r4 at hM m4 ⊢
    have m5 := next_list (cs.map (val st)) r4.2
    generalize hrc : matList (cs.map (val st)) r4.2 = rc at hM m5 ⊢
    have m6 := next_mat rc.2.fuel rc.2
    generalize hr5 : materialize rc.2.fuel rc.2 = r5 at hM m6 ⊢
    have hM' : r5.2.next + 5 ≤ M := hM
    obtain ⟨b1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    obtain ⟨b2, e2⟩ := hr2 ▸ below_mat b1 (lb_const _) (by rw [hr2]; omega)
    obtain ⟨b3, e3⟩ := hr3 ▸ below_mat b2 (V a0) (by rw [hr3]; omega)
    obtain ⟨b4, e4⟩ := hr4 ▸ below_mat b3 (V a1) (by rw [hr4]; omega)
    obtain ⟨b5, e5⟩ := hrc ▸ below_list b4 (Vs cs) (by rw [hrc]; omega)
    obtain ⟨b6, e6⟩ := hr5 ▸ below_mat b5 b5.fuel (by rw [hr5]; omega)
    refine b6.add [_, _, _, _] [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (rows_pin4 en (by omega)
        (.cons (row_borrow ((lb_word _).mpr e6) ((lb_word _).mpr (by omega)) (by omega))
          (.cons (row_eq ((lb_shift _ _).mpr (by omega)) ((lb_shift _ _).mpr e1)) b6.rows))) b6.muls
      (by simp; omega) fun e he => ?_
    rw [List.mem_singleton.mp he]
    refine ⟨fun x hx => ?_, hop⟩
    simp only [portWordsOf, LookPort.portVals, List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
    all_goals first | exact e5 _ hx | omega
  | peek c src pos n =>
    simp only [stepOp, opPeek] at hM ⊢
    have m2 := next_mat (WordLin.const (BitVec.ofNat 64 src)) (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : materialize (WordLin.const (BitVec.ofNat 64 src)) r1.2 = r2 at hM m2 ⊢
    have m3 := next_mat r2.2.fuel r2.2
    generalize hr3 : materialize r2.2.fuel r2.2 = r3 at hM m3 ⊢
    have hM' : r3.2.next + (6 + n) + 1 ≤ M := hM
    obtain ⟨b1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    obtain ⟨b2, e2⟩ := hr2 ▸ below_mat b1 (lb_const _) (by rw [hr2]; omega)
    obtain ⟨b3, e3⟩ := hr3 ▸ below_mat b2 b2.fuel (by rw [hr3]; omega)
    have hr := range_words (M := M) (n := r3.2.next) (k := 6 + n) (by omega)
    refine b3.add _ [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (.append (.append (rows_pin en hr)
        (.cons (row_borrow ((lb_word _).mpr e3) ((lb_word _).mpr (by omega)) (by omega))
          (.cons (row_eq ((lb_shift _ _).mpr (by omega)) ((lb_shift _ _).mpr e1)) (fun _ h => nomatch h))))
        b3.rows) b3.muls
      (lb_words hr) fun e he => ?_
    rw [List.mem_singleton.mp he]
    refine ⟨fun x hx => ?_, hop⟩
    rcases List.mem_append.mp (show x ∈ [_, _] ++ _ from hx) with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact e1
      · exact e2
    · exact hr x hx
  | tread c key tbl pos n =>
    simp only [stepOp, opTread] at hM ⊢
    have m2 := next_mat (val st key) (enable (val st c) st).2
    generalize hr1 : enable (val st c) st = r1 at hM m2 ⊢
    generalize hr2 : materialize (val st key) r1.2 = r2 at hM m2 ⊢
    have hM' : r2.2.next + n ≤ M := hM
    obtain ⟨b1, e1, en⟩ := hr1 ▸ below_enable h (V c) (by rw [hr1]; omega)
    obtain ⟨b2, e2⟩ := hr2 ▸ below_mat b1 (V key) (by rw [hr2]; omega)
    have hr := range_words hM'
    refine b2.add _ [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (.append (rows_pin en hr) b2.rows) b2.muls
      (lb_words hr) fun e he => ?_
    rw [List.mem_singleton.mp he]
    refine ⟨fun x hx => ?_, trivial⟩
    rcases List.mem_append.mp (show x ∈ [_, _] ++ _ from hx) with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact e1
      · exact e2
    · exact hr x hx
  | block c ins =>
    simp only [stepOp, opBlock] at hM ⊢
    have hl : ∀ l ∈ (List.range c.val.inputWords).map (fun i => (ins.map (val st)).getD i WordLin.zero), LB M l := by
      intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      rw [List.getD_eq_getElem?_getD]
      cases hi : (ins.map (val st))[i]? with
      | none => exact lb_zero
      | some x => exact Vs ins x (List.mem_of_getElem? hi)
    generalize hr : matList ((List.range c.val.inputWords).map fun i => (ins.map (val st)).getD i WordLin.zero) st = r at hM ⊢
    have hM' : r.2.next + (c.val.numWords - c.val.inputWords) ≤ M := hM
    obtain ⟨b1, e1⟩ := hr ▸ below_list h hl (by rw [hr]; omega)
    simp only [tidyOp, Bool.and_eq_true, decide_eq_true_eq] at hop
    obtain ⟨hfit, hrows⟩ := hop
    have bounded : ∀ i, i < c.val.numWords → blockWord c.val r.1 r.2.next i < M := by
      intro i hi
      unfold blockWord
      split
      · rw [List.getD_eq_getElem?_getD]
        cases hk : r.1[i]? with
        | none => show 0 < M; omega
        | some x => exact e1 x (List.mem_of_getElem? hk)
      · omega
    have out : ∀ x ∈ (List.range c.val.outputWords).map
        (fun j => blockWord c.val r.1 r.2.next (c.val.outputOffset + j)), x < M := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hj
      exact bounded _ (by omega)
    refine b1.add _ [_] rfl rfl rfl rfl rfl rfl rfl rfl (.append ?_ b1.rows) b1.muls
      (lb_words out) ?_
    · intro row hr
      obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
      exact tidyRow_rename (List.all_eq_true.mp hrows orig ho) bounded
    · intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨fun x hx => (List.mem_append.mp hx).elim (e1 x) (out x), trivial⟩
  | twistRd p cell c a =>
    have hT : twT cell < M := of_decide_eq_true hop
    have hv : twRv cell < M := Nat.lt_trans (Nat.lt_succ_self _) hT
    have m := next_mat (val st a) (enable (val st c) st).2
    obtain ⟨b1, ee, en⟩ := below_enable h (V c) (Nat.le_trans m hM)
    obtain ⟨b2, ea⟩ := below_mat b1 (V a) hM
    exact b2.add [_] [_] rfl rfl rfl rfl rfl rfl rfl rfl
      (.cons ⟨(lb_shift _ _).mpr ee, (lb_word _).mpr ea,
          lb_xor ((lb_word _).mpr hT) (lb_shiftLinId (lb_not ((lb_word _).mpr ee)) _)⟩
        (.cons (row_pin en hv lb_zero) b2.rows)) b2.muls
      (by simp [hv]) (by unfold twT at hT; simp [portWordsOf, rowOk, twInc, twOh, twRv, twT]; omega)
  | twistWr cell v =>
    have hT : twT cell < M := of_decide_eq_true hop
    have hv : twRv cell < M := by unfold twRv; unfold twT at hT; omega
    have hi : twInc cell < M := by unfold twInc; unfold twT at hT; omega
    obtain ⟨b1, ev⟩ := below_mat h (V v) hM
    exact b1.add [] [_] (List.append_nil _).symm rfl rfl rfl rfl rfl rfl rfl
      (.cons ⟨lb_not ((lb_shift _ _).mpr hT), lb_xor ((lb_word _).mpr hv) ((lb_word _).mpr ev),
        (lb_word _).mpr hi⟩ b1.rows) b1.muls
      (by simp) (by unfold twT at hT; simp [portWordsOf, rowOk, twInc, twOh, twRv, twT]; omega)
  | reserve n => exact h.add [] [] (List.append_nil _).symm rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simp) (by simp)
  | extLin _ _ => exact h
  | extMul _ _ => exact h
  | extFromWords _ => exact h
  | extToWords _ => exact h

/-! ## 5. Field operations -/

/-- The field values name allocated slots. -/
def SlotsIn (x : XSt) : Prop := ∀ l ∈ x.eenv, ∀ t ∈ l.terms, t.slot < x.nslot

theorem slots_val {x : XSt} (h : SlotsIn x) (i : Nat) : ∀ t ∈ (xval x i).terms, t.slot < x.nslot := by
  unfold xval
  rw [List.getD_eq_getElem?_getD]
  cases hi : x.eenv[i]? with
  | none => exact fun _ ht => nomatch ht
  | some l => exact h l (List.mem_of_getElem? hi)

theorem slots_push {x x' : XSt} (h : SlotsIn x) (l : BinExtLin) (he : x'.eenv = x.eenv ++ [l]) (hn : x.nslot ≤ x'.nslot)
    (hl : ∀ t ∈ l.terms, t.slot < x'.nslot) : SlotsIn x' := by
  intro l' hl' t ht
  rw [he] at hl'
  rcases List.mem_append.mp hl' with h' | h'
  · exact Nat.lt_of_lt_of_le (h l' h' t ht) hn
  · rw [List.mem_singleton.mp h'] at ht; exact hl t ht

theorem slots_terms {n : Nat} (env : List BinExtLin) (henv : ∀ l ∈ env, ∀ t ∈ l.terms, t.slot < n)
    (ts : List (Nat × Nat × BinExt320)) : ∀ acc : BinExtLin, (∀ t ∈ acc.terms, t.slot < n) →
      ∀ t ∈ (ts.foldl (fun acc t => ELin.add acc (ELin.scale t.2.2 (ELin.frobBy t.2.1 (env.getD t.1 (ELin.const 0))))) acc).terms,
        t.slot < n := by
  induction ts with
  | nil => exact fun _ h => h
  | cons a ts ih =>
    intro acc h
    refine ih _ fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp ht
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp ht1
      show t2.slot < n
      rw [List.getD_eq_getElem?_getD] at ht2
      cases hi : env[a.1]? with
      | none => rw [hi] at ht2; exact nomatch ht2
      | some l => rw [hi] at ht2; exact henv l (List.mem_of_getElem? hi) t2 ht2

theorem slots_bare {l : BinExtLin} {s n : Nat} (h : ELin.bareSlot? l = some s) (hl : ∀ t ∈ l.terms, t.slot < n) : s < n := by
  unfold ELin.bareSlot? at h
  split at h
  · rename_i t ht
    split at h
    · cases h; exact hl _ (by rw [ht]; exact List.mem_cons_self)
    · cases h
  · cases h

theorem below_slotVals {sb s n : Nat} (hs : s < n) (hM : sb + 8 * n ≤ M) : ∀ l ∈ slotVals sb s, LB M l := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hk
  refine (lb_word _).mpr ?_
  unfold slotWord; omega

theorem rows_slotPins (sb s : Nat) {st : RSt} (h : Below M st) (ws : List Nat)
    (hs : sb + 8 * (s + 1) ≤ M) : RowsBelow M (slotPins sb s (ws.map (val st))) := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  have := List.mem_range.mp hk
  refine row_eq ((lb_word _).mpr (by unfold slotWord; omega)) ?_
  rw [List.getD_eq_getElem?_getD]
  cases he : (ws.map (val st))[k]? with
  | none => exact lb_zero
  | some x => exact below_vals h ws x (List.mem_of_getElem? he)

/-- The words and slots after an operation, and what it keeps. -/
theorem stepX_grow (sb : Nat) (p : RSt × XSt) (op : SOp) :
    p.1.next ≤ (stepX sb p op).1.next ∧ p.2.nslot ≤ (stepX sb p op).2.nslot := by
  cases op
  case extToWords a =>
    simp only [stepX]
    split
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  case extLin c ts => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  case extMul a b => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  case extFromWords ws => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  all_goals exact ⟨next_stepOp p.1 _, Nat.le_refl _⟩

theorem below_stepX (sb : Nat) {p : RSt × XSt} (h : Below M p.1) (hx : SlotsIn p.2) (op : SOp) (hop : tidyOp M op = true)
    (hM : (stepX sb p op).1.next ≤ M) (hS : 0 < (stepX sb p op).2.nslot → sb + 8 * (stepX sb p op).2.nslot ≤ M) :
    Below M (stepX sb p op).1 ∧ SlotsIn (stepX sb p op).2 := by
  cases op
  case extLin c ts =>
    exact ⟨h, slots_push hx _ rfl (Nat.le_refl _) (slots_terms _ hx ts _ (by simp [ELin.const]))⟩
  case extMul a b =>
    refine ⟨h.add [] [_] (List.append_nil _).symm rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (by simp) (by simp [portWordsOf, rowOk]),
      slots_push hx (ELin.slot p.2.nslot) rfl (Nat.le_succ _) ?_⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact Nat.lt_succ_self p.2.nslot
  case extFromWords ws =>
    refine ⟨h.add [] [] (List.append_nil _).symm rfl rfl rfl rfl rfl rfl rfl
      (.append (rows_slotPins sb p.2.nslot h ws (hS (Nat.succ_pos _))) h.rows) h.muls
      (by simp) (by simp),
      slots_push hx (ELin.slot p.2.nslot) rfl (Nat.le_succ _) ?_⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact Nat.lt_succ_self p.2.nslot
  case extToWords a =>
    simp only [stepX] at hM hS ⊢
    split
    · rename_i s hs
      rw [hs] at hS
      have hlt := slots_bare hs (slots_val hx a)
      exact ⟨h.add _ [] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (below_slotVals hlt (hS (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))) (by simp), hx⟩
    · rename_i hs
      rw [hs] at hS
      exact ⟨h.add _ [_] rfl rfl rfl rfl rfl rfl rfl rfl h.rows h.muls (below_slotVals (Nat.lt_succ_self p.2.nslot) (hS (Nat.succ_pos _)))
        (by simp [portWordsOf, rowOk]), fun l hl t ht => Nat.lt_succ_of_lt (hx l hl t ht)⟩
  all_goals exact ⟨below_stepOp h _ hop hM, hx⟩

theorem stepCOp_grow (sb : Nat) (p : RSt × XSt) (op : COp) :
    p.1.next ≤ (stepCOp sb p op).1.next ∧ p.2.nslot ≤ (stepCOp sb p op).2.nslot := by
  cases op with
  | op o => exact stepX_grow sb p o
  | trapNz a => exact ⟨Nat.le_succ _, Nat.le_refl _⟩

theorem below_stepC (sb : Nat) {p : RSt × XSt} (h : Below M p.1) (hx : SlotsIn p.2) (op : COp)
    (hop : op.holds (tidyOp M) = true) (hM : (stepCOp sb p op).1.next ≤ M)
    (hS : 0 < (stepCOp sb p op).2.nslot → sb + 8 * (stepCOp sb p op).2.nslot ≤ M) :
    Below M (stepCOp sb p op).1 ∧ SlotsIn (stepCOp sb p op).2 := by
  cases op with
  | op o => exact below_stepX sb h hx o hop hM hS
  | trapNz a =>
    have hn : LB M (WordLin.shift p.1.next (.sar 63)).notC := lb_not ((lb_shift _ _).mpr hM)
    exact ⟨⟨h.pos, h.env, h.mat, h.memo, hn, h.status, lb_xor (lb_xor h.trapped h.ok) hn, h.fuel, h.eff,
      .cons (row_stop h.ok (below_val h a) hM) h.rows, h.muls⟩, hx⟩

theorem fold_grow (sb : Nat) : ∀ (ops : List COp) (p : RSt × XSt),
    p.1.next ≤ (ops.foldl (stepCOp sb) p).1.next ∧ p.2.nslot ≤ (ops.foldl (stepCOp sb) p).2.nslot
  | [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | op :: ops, p => ⟨Nat.le_trans (stepCOp_grow sb p op).1 (fold_grow sb ops _).1,
      Nat.le_trans (stepCOp_grow sb p op).2 (fold_grow sb ops _).2⟩

theorem below_fold (sb : Nat) : ∀ (ops : List COp) (p : RSt × XSt), ops.all (COp.holds (tidyOp M)) = true →
    Below M p.1 → SlotsIn p.2 → (ops.foldl (stepCOp sb) p).1.next ≤ M →
    (0 < (ops.foldl (stepCOp sb) p).2.nslot → sb + 8 * (ops.foldl (stepCOp sb) p).2.nslot ≤ M) →
    Below M (ops.foldl (stepCOp sb) p).1
  | [], _, _, h, _, _, _ => h
  | op :: ops, p, hops, h, hx, hM, hS => by
    rw [List.all_cons, Bool.and_eq_true] at hops
    obtain ⟨g1, g2⟩ := fold_grow sb ops (stepCOp sb p op)
    obtain ⟨h', hx'⟩ := below_stepC sb h hx op hops.1 (Nat.le_trans g1 hM) fun h0 => by
      have := hS (Nat.lt_of_lt_of_le h0 g2)
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 g2) sb) this
    exact below_fold sb ops _ hops.2 h' hx' hM hS

/-! ## 6. A compiled region -/

/-- The words a list of operations sets aside at its start. A constant takes no word of the lane, and
`SemM.region` emits its guard before the program, so constants before the reservation are passed over. -/
def leadingReserve : List SOp → Nat
  | .const _ :: ops => leadingReserve ops
  | .reserve n :: _ => n
  | _ => 0

theorem leadingReserve_acts (sb ret : Nat) : ∀ (ops : List SOp) (as : List Act) (n : Nat) (defs : List (Option SOp))
    (dead : Nat) (p : RSt × XSt), okActs ret n defs dead ops as = true →
      p.1.next + leadingReserve ops ≤ ((ops.zipWith Act.on as).foldl (stepCOp sb) p).1.next
  | [], _, _, _, _, _, _ => Nat.le_refl _
  | _ :: _, [], _, _, _, _, hk => by simp [okActs] at hk
  | op :: ops, a :: as, n, defs, dead, p, hk => by
    have h := Nat.le_trans (stepCOp_grow sb p (Act.on op a)).1 (fold_grow sb (ops.zipWith Act.on as) (stepCOp sb p (Act.on op a))).1
    rw [List.zipWith_cons_cons, List.foldl_cons]
    cases op
    case const c =>
      cases a with
      | keep =>
        simp only [okActs, Bool.and_eq_true] at hk
        exact leadingReserve_acts sb ret ops as _ _ _ (stepCOp sb p (.op (.const c))) hk.2
      | drop =>
        simp only [okActs, Bool.and_eq_true] at hk
        exact leadingReserve_acts sb ret ops as _ _ _ (stepCOp sb p (.op (.const 0#64))) hk.2
      | nz b => simp [okActs] at hk
    case reserve m =>
      cases a with
      | keep => exact (fold_grow sb (ops.zipWith Act.on as) (stepCOp sb p (.op (.reserve m)))).1
      | drop => simp [okActs, isPure] at hk
      | nz b => simp [okActs] at hk
    all_goals exact h

theorem leadingReserve_ops (sb : Nat) : ∀ (ops : List SOp) (p : RSt × XSt),
    p.1.next + leadingReserve ops ≤ ((ops.map COp.op).foldl (stepCOp sb) p).1.next
  | [], _ => Nat.le_refl _
  | op :: ops, p => by
    have h := Nat.le_trans (stepX_grow sb p op).1 (fold_grow sb (ops.map COp.op) (stepX sb p op)).1
    cases op
    case const c => exact leadingReserve_ops sb ops (stepX sb p (.const c))
    case reserve n => exact (fold_grow sb (ops.map COp.op) (stepX sb p (.reserve n))).1
    all_goals exact h

theorem next_seal (st : RSt) : st.next ≤ (sealStatus st).2.next := by
  unfold sealStatus
  split
  · exact next_mat _ _
  · exact Nat.le_succ _

theorem below_seal {st : RSt} (h : Below M st) (hM : (sealStatus st).2.next ≤ M) :
    Below M (sealStatus st).2 ∧ (sealStatus st).1 < M := by
  unfold sealStatus at hM ⊢
  split
  · rename_i h0
    rw [ite_eq_left h0] at hM
    exact below_mat h h.status hM
  · rename_i h0
    rw [ite_eq_right h0] at hM
    exact ⟨h.add [] [] (List.append_nil _).symm rfl rfl rfl rfl rfl rfl rfl
      (.cons ⟨h.trapped, lb_const _, lb_xor ((lb_word _).mpr hM) h.status⟩ h.rows) h.muls
      (by simp) (by simp), hM⟩

/-- The layout author reserves the Twist blocks at the start. Count those
words, the fixed header, carry and final two words, without evaluating the compiler. -/
def floorWords (src : SemSrc) : Nat := 7 + src.ncarry + leadingReserve src.ops + 2

theorem floor_le (src : SemSrc) : floorWords src ≤ (compile src).circuit.numWords := by
  have h : 7 + src.ncarry + leadingReserve src.ops ≤ (run2 src).1.next := by
    unfold run2 tight
    dsimp only
    split
    · rename_i hk
      exact leadingReserve_acts src.slotBase _ _ _ _ _ _ (initSt src.regionId src.cost src.ncarry, x0) hk
    · exact leadingReserve_ops src.slotBase src.ops (initSt src.regionId src.cost src.ncarry, x0)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h (next_seal _)) 2) (fuelOut_le_numWords src)

theorem tidy_mono {m n : Nat} (hm : m ≤ n) (op : SOp) (h : tidyOp m op = true) : tidyOp n op = true := by
  cases op <;> first | exact h | exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hm)

def tidySrc (src : SemSrc) : Bool := src.ops.all (tidyOp (floorWords src))

theorem tidySrc_sound (src : SemSrc) (h : tidySrc src = true) :
    src.ops.all (tidyOp (compile src).circuit.numWords) = true :=
  List.all_eq_true.mpr fun op hop => tidy_mono (floor_le src) op (List.all_eq_true.mp h op hop)

/-- **The record, ports, AND and multiplication rows of a compiled region fit its word count.** -/
theorem compile_below (src : SemSrc) (hops : src.ops.all (tidyOp (compile src).circuit.numWords) = true) :
    (∀ x ∈ (compile src).record, x < (compile src).circuit.numWords) ∧
      (∀ e ∈ (compile src).effects, (∀ x ∈ portWordsOf e, x < (compile src).circuit.numWords) ∧ rowOk e) ∧
      RowsBelow (compile src).circuit.numWords (compile src).circuit.andRows ∧
      ∀ r ∈ (compile src).circuit.mulRows, MulBelow (compile src).circuit.numWords r := by
  have hfo := fuelOut_le_numWords src
  have hslot : 0 < (run2 src).2.nslot → src.slotBase + 8 * (run2 src).2.nslot ≤ (compile src).circuit.numWords := by
    intro h0
    show _ ≤ (if (run2 src).2.nslot = 0 then _ else max _ (src.slotBase + 8 * 2 ^ SemReg.clog2 (run2 src).2.nslot))
    rw [ite_eq_right (by omega)]
    have := le_two_pow_clog2 (run2 src).2.nslot
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 this) _) (Nat.le_max_right _ _)
  have m1 := next_seal (run2 src).1
  have g : 7 + src.ncarry ≤ (run2 src).1.next := (fold_grow src.slotBase (tight src) (initSt src.regionId src.cost src.ncarry, x0)).1
  have hfo' : (sealStatus (run2 src).1).2.next + 2 ≤ (compile src).circuit.numWords := hfo
  generalize hN : (compile src).circuit.numWords = N at hfo hfo' hslot hops ⊢
  have hinit : Below N (initSt src.regionId src.cost src.ncarry) := by
    have w : ∀ i, i < 7 → i < N := fun i hi => by omega
    refine ⟨by omega, fun l hl => ?_, fun e he => ?_, fun e he => (nomatch he), (lb_shift _ _).mpr (w 6 (by decide)),
      (lb_shift _ _).mpr (w 5 (by decide)), lb_zero, lb_xor (lb_xor ((lb_word _).mpr (w 3 (by decide))) (lb_const _))
        ((lb_shift _ _).mpr (w 5 (by decide))), fun e he => (nomatch he),
      .cons ⟨(lb_shift _ _).mpr (w 0 (by decide)), lb_not ((lb_shift _ _).mpr (w 5 (by decide))),
          (lb_word _).mpr (w 6 (by decide))⟩
        (.cons (row_borrow ((lb_word _).mpr (w 3 (by decide))) (lb_const _) (w 5 (by decide)))
          (.cons (row_eq ((lb_word _).mpr (w 4 (by decide))) (lb_const _))
            (.cons (row_eq ((lb_word _).mpr (w 0 (by decide))) ((lb_shift _ _).mpr (w 0 (by decide))))
              (fun _ h => nomatch h)))), fun _ h => nomatch h⟩
    · rcases List.mem_append.mp hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact (lb_word _).mpr (w 1 (by decide))
        · exact (lb_word _).mpr (w 2 (by decide))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        have := List.mem_range.mp hi
        exact (lb_word _).mpr (by unfold wCarry; omega)
    · simp only [initSt, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨w 4 (by decide), lb_const _⟩
      · exact ⟨w 6 (by decide), (lb_shift _ _).mpr (w 6 (by decide))⟩
  have hrun : Below N (run2 src).1 :=
    below_fold src.slotBase _ _ (tight_holds _ rfl src hops) hinit (fun l hl => nomatch hl) (by show (run2 src).1.next ≤ N; omega) hslot
  obtain ⟨hmat, hst⟩ := below_seal hrun (by omega)
  have hrows : RowsBelow N (epilogueRows (sealStatus (run2 src).1).2 (val (run2 src).1 src.ret)
      (sealStatus (run2 src).1).2.next ++ (sealStatus (run2 src).1).2.rows) := by
    have hw := hmat.pos
    exact .cons ⟨below_val hrun _, hmat.ok, (lb_word _).mpr (by omega)⟩
      (.cons ⟨(lb_shift _ _).mpr (by unfold wFuelScan; omega),
        lb_xor ((lb_word _).mpr (by unfold wFuelIn; omega)) hmat.fuel,
        lb_xor ((lb_word _).mpr (by omega)) hmat.fuel⟩ hmat.rows)
  refine ⟨fun x hx => ?_, fun e he => hmat.eff e (List.mem_reverse.mp he),
    fun r hr => hrows r (List.mem_reverse.mp hr), fun r hr => hmat.muls r (List.mem_reverse.mp hr)⟩
  rcases List.mem_append.mp (show x ∈ [wEn, wRegion, wArg0, wArg1, wFuelIn,
      (sealStatus (run2 src).1).2.next + 1, (sealStatus (run2 src).1).2.next,
      (sealStatus (run2 src).1).1] ++ (List.range src.ncarry).map wCarry from hx) with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false, wEn, wRegion, wArg0, wArg1, wFuelIn] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hst | omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    unfold wCarry; omega

/-- The fixed rows of a region's static groups are row 0. -/
def rowsZero (r : CompiledSemRegion) : Bool := (staticKeys r).all fun k => rowZ k.2

theorem portFits_of {wv : Nat} {p : Port} (h1 : p.en < 2 ^ wv) (h2 : ∀ x ∈ p.vals, x < 2 ^ wv)
    (h3 : ∀ a, p.addr = some a → a < 2 ^ wv) : portFits wv p = true := by
  unfold portFits
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true h1, List.all_eq_true.mpr fun x hx => decide_eq_true (h2 x hx)⟩, ?_⟩
  cases ha : p.addr with
  | none => rfl
  | some a => exact decide_eq_true (h3 a ha)

/-- **A region of tidy operations fits its lane**: every port and its record read words of the
lane, and its static reads at a fixed row read row 0. -/
theorem region_fits (src : SemSrc) (hops : src.ops.all (tidyOp (compile src).circuit.numWords) = true) :
    regionFits (compile src) = true ∧ staticFits (compile src) = true ∧ rowsZero (compile src) = true := by
  obtain ⟨hrec, heff, _⟩ := compile_below src hops
  have hN : (compile src).circuit.numWords ≤ 2 ^ wordVars (compile src) := le_two_pow_lg _
  have hw : ∀ e ∈ (compile src).effects, ∀ x ∈ portWordsOf e, x < 2 ^ wordVars (compile src) :=
    fun e he x hx => Nat.lt_of_lt_of_le ((heff e he).1 x hx) hN
  have hEn : wEn < 2 ^ wordVars (compile src) := Nat.two_pow_pos _
  have port : ∀ (f : Effect → List Port), (∀ e p, p ∈ f e → (p.en = wEn ∨ p.en ∈ portWordsOf e) ∧
      (∀ x ∈ p.vals, x ∈ portWordsOf e) ∧ ∀ a, p.addr = some a → a ∈ portWordsOf e) →
      ∀ p ∈ (compile src).effects.flatMap f, portFits (wordVars (compile src)) p = true := by
    intro f hf p hp
    obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    obtain ⟨h1, h2, h3⟩ := hf e p hpe
    exact portFits_of (h1.elim (fun h => h ▸ hEn) (hw e he _)) (fun x hx => hw e he x (h2 x hx)) fun a ha => hw e he a (h3 a ha)
  have p1 := port Effect.lookupExecPorts fun e p hp => by
    cases e <;> simp only [Effect.lookupExecPorts, List.not_mem_nil] at hp
    split at hp
    · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton.mp hp]; exact ⟨Or.inr List.mem_cons_self, fun x hx => hx, fun a ha => nomatch ha⟩
  have p2 := port Effect.arenaPorts fun e p hp => by
    cases e <;> simp only [Effect.arenaPorts, List.not_mem_nil] at hp
    · rw [List.mem_singleton.mp hp]
      refine ⟨Or.inr List.mem_cons_self, fun x hx => ?_, fun a ha => ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      · cases ha; exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      refine ⟨Or.inr List.mem_cons_self, fun x hx => ?_, fun a ha => ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_of_mem _ hx⟩))
      · cases ha; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩))
  have p3 := port Effect.lookupHashPorts fun e p hp => by
    cases e <;> simp only [Effect.lookupHashPorts, List.not_mem_nil] at hp
    rw [List.mem_singleton.mp hp]
    exact ⟨Or.inr List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx, fun a ha => nomatch ha⟩
  have p4 := port Effect.adjPorts fun e p hp => by
    cases e <;> simp only [Effect.adjPorts, List.not_mem_nil] at hp
    split at hp
    · rw [List.mem_singleton.mp hp]; exact ⟨Or.inr List.mem_cons_self, fun x hx => hx, fun a ha => nomatch ha⟩
    · exact absurd hp List.not_mem_nil
  have p5 := port Effect.staticPorts fun e p hp => by
    cases e <;> simp only [Effect.staticPorts, List.not_mem_nil] at hp
    · split at hp
      · rw [List.mem_singleton.mp hp]; exact ⟨Or.inr List.mem_cons_self, fun x hx => hx, fun a ha => nomatch ha⟩
      · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton.mp hp]; exact ⟨Or.inr List.mem_cons_self, fun x hx => hx, fun a ha => nomatch ha⟩
  have p6 := port Effect.tablePorts fun e p hp => by
    cases e <;> simp only [Effect.tablePorts, List.not_mem_nil] at hp
    rw [List.mem_singleton.mp hp]; exact ⟨Or.inr List.mem_cons_self, fun x hx => hx, fun a ha => nomatch ha⟩
  have p7 := port Effect.alignedPorts fun e p hp => by
    cases e <;> simp only [Effect.alignedPorts, List.not_mem_nil] at hp
    rw [List.mem_singleton.mp hp]; exact ⟨Or.inl rfl, fun x hx => hx, fun a ha => nomatch ha⟩
  refine ⟨?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · exact (List.mem_append.mp hp).elim (p1 p) (p2 p)
    · exact p3 p hp
  · unfold staticFits
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun p hp => ?_, List.all_eq_true.mpr fun x hx =>
      decide_eq_true (Nat.lt_of_lt_of_le (hrec x hx) hN)⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact p4 p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact p5 p hp
    · exact (List.mem_append.mp hp).elim (p6 p) (p7 p)
  · refine List.all_eq_true.mpr fun k hk => ?_
    obtain ⟨e, he, hek⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hk)
    obtain ⟨kp, hkp, rfl⟩ := Option.map_eq_some_iff.mp hek
    have hr := (heff e he).2
    cases e with
    | look lp => simp only [staticPortOf, Option.some.injEq] at hkp; subst hkp; exact hr
    | call cp =>
      simp only [staticPortOf] at hkp
      split at hkp
      · exact absurd hkp (by simp)
      · obtain ⟨tg, _, rfl⟩ := Option.map_eq_some_iff.mp hkp; rfl
    | _ => simp [staticPortOf] at hkp

#assert_std_axioms tooth_mul_effect tooth_alloc_pointer
#assert_std_axioms tooth_cache_operand tooth_row_operand tooth_high_limb tidyRow_rename row_gate row_stop
#assert_std_axioms floor_le tidy_mono tidySrc_sound below_stepOp below_stepX below_fold compile_below region_fits

end PanZk.Zkvm.LaneWords
