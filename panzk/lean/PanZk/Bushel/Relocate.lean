import PanZk.Bushel.ClockPad
import Dsig.Tactics.StdAxioms

/-!
# Moving the slots of a `BushelProg`

A program names its slots by number: the arguments, the cells, the accept flag, then the slots
its `letE`s and loops bind, each at the end of the environment of the moment. `rename ρ` sends
slot `i` to slot `ρ i` everywhere a program reads or assigns one. Run on an environment that
holds every old slot's word at its new place, the renamed program computes what the program
computes.

What a renaming must satisfy (`Fits ρ d d'`, for an old environment of `d` slots and a new one
of `d'`): it is injective, it sends the `d` old slots below `d'`, and it sends the bound slots
`d + j` to `d' + j`, so that a `letE` of the renamed program binds the slot its body names.

* `BExp.eval_rename`: a renamed expression on an environment that agrees through `ρ` has the
  expression's value.
* `BBody.run_rename`: a renamed body leaves an environment that again agrees with the body's
  through `ρ`, leaves every new slot outside `ρ`'s image as it was, and takes the same ticks.
  Loops are covered: the loop index is bound like a `letE`.
* `BushelProg.run_rename`: the renamed program accepts exactly when the program does, and its
  committed cells are read from a final environment that agrees with the program's through `ρ`
  and that holds the starting word at every slot outside `ρ`'s image (`Commits`).
* `BushelProg.wf_rename`, `BushelProg.ok_rename`: the compiler's check transfers when `ρ` keeps
  unassigned slots unassigned; `need`, `maxLoop` and `maxTicks` are unchanged.

`lay` is the map that moves a class's slots into a home layout: argument `i` to argument `i`
(argument `0` optionally to a bound slot), state cell `j` to the home cell `1 + j` after the
home's class word, result cell `j` to home result `π j`, the accept flag to the home's, and the
bound slots to the home's bound slots. `lay_fits`, `lay_frozen` and `lay_agree` are the facts
the theorems above need of it, for every class and home size that fits; `lay_cells` reads the
home's committed cells off the class's.
-/

namespace PanZk.Bushel

open PanZk.Pancake (Word)

set_option autoImplicit false

/-! ## Renaming -/

def BExp.rename (ρ : Nat → Nat) : BExp → BExp
  | .const w => .const w
  | .var i => .var (ρ i)
  | .op o a b => .op o (a.rename ρ) (b.rename ρ)
  | .mul a b => .mul (a.rename ρ) (b.rename ρ)
  | .cmp c a b => .cmp c (a.rename ρ) (b.rename ρ)
  | .shift s a n => .shift s (a.rename ρ) n

def BBody.rename (ρ : Nat → Nat) : BBody → BBody
  | .skip => .skip
  | .seq a b => .seq (a.rename ρ) (b.rename ρ)
  | .set v e => .set (ρ v) (e.rename ρ)
  | .letE e b => .letE (e.rename ρ) (b.rename ρ)
  | .ite c t e => .ite (c.rename ρ) (t.rename ρ) (e.rename ρ)
  | .forRange k b => .forRange k (b.rename ρ)
  | .tick => .tick

def BushelProg.rename (ρ : Nat → Nat) : BushelProg → BushelProg
  | .letE e k => .letE (e.rename ρ) (k.rename ρ)
  | .block b k => .block (b.rename ρ) (k.rename ρ)
  | .ite c t e => .ite (c.rename ρ) (t.rename ρ) (e.rename ρ)
  | .reject => .reject
  | .accept => .accept

/-! ## Environments related through a renaming -/

/-- Every old slot's word is at its new slot. -/
def Agree (ρ : Nat → Nat) (e e' : List Word) : Prop := ∀ i, e'.getD (ρ i) 0 = e.getD i 0

/-- Every new slot outside `ρ`'s image holds what it held in `e0`. -/
def Off (ρ : Nat → Nat) (e0 e : List Word) : Prop :=
  ∀ i', (∀ i, ρ i ≠ i') → e.getD i' 0 = e0.getD i' 0

/-- What a renaming from an environment of `d` slots to one of `d'` must satisfy: it is
injective, sends the old slots below `d'`, and sends the bound slots `d + j` to `d' + j`. -/
structure Fits (ρ : Nat → Nat) (d d' : Nat) : Prop where
  inj : ∀ a b, ρ a = ρ b → a = b
  lt : ∀ i, i < d → ρ i < d'
  up : ∀ j, ρ (d + j) = d' + j

variable {ρ : Nat → Nat}

theorem Fits.at {d d' : Nat} (h : Fits ρ d d') : ρ d = d' := by
  simpa using h.up 0

theorem Fits.ge {d d' : Nat} (h : Fits ρ d d') (i : Nat) (hi : d ≤ i) : d' ≤ ρ i := by
  have := h.up (i - d)
  rw [Nat.add_sub_cancel' hi] at this
  omega

theorem Fits.lt_iff {d d' : Nat} (h : Fits ρ d d') (i : Nat) : ρ i < d' ↔ i < d := by
  constructor
  · intro hl
    exact Nat.lt_of_not_le fun hn => by have := h.ge i hn; omega
  · exact h.lt i

theorem Fits.succ {d d' : Nat} (h : Fits ρ d d') : Fits ρ (d + 1) (d' + 1) where
  inj := h.inj
  lt := fun i hi => by
    by_cases e : i = d
    · subst e; rw [h.at]; omega
    · have := h.lt i (by omega); omega
  up := fun j => by
    have := h.up (1 + j)
    rw [← Nat.add_assoc] at this
    rw [this]; omega

theorem getD_ge (l : List Word) (i : Nat) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Agreement below `d` is agreement: the slots above are zero on both sides. -/
theorem agree_of_lt {d d' : Nat} (hF : Fits ρ d d') {e e' : List Word} (he : e.length = d)
    (he' : e'.length = d') (h : ∀ i, i < d → e'.getD (ρ i) 0 = e.getD i 0) : Agree ρ e e' := by
  intro i
  by_cases hi : i < d
  · exact h i hi
  · rw [getD_ge e i (by omega), getD_ge e' _ (by have := hF.ge i (by omega); omega)]

theorem BExp.eval_rename {e e' : List Word} (h : Agree ρ e e') :
    ∀ x : BExp, (x.rename ρ).eval e' = x.eval e
  | .const _ => rfl
  | .var i => h i
  | .op o a b => by
    simp only [BExp.rename, BExp.eval, BExp.eval_rename h a, BExp.eval_rename h b]
  | .mul a b => by
    simp only [BExp.rename, BExp.eval, BExp.eval_rename h a, BExp.eval_rename h b]
  | .cmp c a b => by
    simp only [BExp.rename, BExp.eval, BExp.eval_rename h a, BExp.eval_rename h b]
  | .shift s a n => by
    simp only [BExp.rename, BExp.eval, BExp.eval_rename h a]

theorem Off.refl (e : List Word) : Off ρ e e := fun _ _ => rfl

theorem Off.trans {a b c : List Word} (h1 : Off ρ a b) (h2 : Off ρ b c) : Off ρ a c :=
  fun i' hi => (h2 i' hi).trans (h1 i' hi)

/-- Appending one word to both sides keeps agreement: the bound slot `d` goes to `d'`. -/
theorem agree_append {d d' : Nat} (hF : Fits ρ d d') {e e' : List Word} (he : e.length = d)
    (he' : e'.length = d') (h : Agree ρ e e') (x : Word) : Agree ρ (e ++ [x]) (e' ++ [x]) := by
  intro i
  by_cases hi : i < d
  · have := hF.lt i hi
    rw [getD_lt e' [x] _ _ (by omega), getD_lt e [x] _ _ (by omega)]
    exact h i
  · by_cases e2 : i = d
    · subst e2
      rw [hF.at, getD_at e' x 0 [] d' he', getD_at e x 0 [] i he]
    · have := hF.ge i (by omega)
      have := hF.up (i - d)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by simp; omega)]

/-- A slot outside the image is not the bound slot `d' = ρ d`: what holds relative to the
environment with one word appended holds relative to the environment. -/
theorem off_of_append {d d' : Nat} (hF : Fits ρ d d') {e' r : List Word} (he' : e'.length = d')
    (x : Word) (h : Off ρ (e' ++ [x]) r) : Off ρ e' r := by
  intro i' hi
  rw [h i' hi]
  by_cases lt : i' < d'
  · exact getD_lt e' [x] i' 0 (by omega)
  · have ne : i' ≠ d' := fun e => hi d (by rw [hF.at, e])
    rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by omega)]

/-- Dropping the bound slot from both sides keeps agreement, and the result holds the starting
word at every slot outside the image. -/
theorem agree_take {d d' : Nat} (hF : Fits ρ d d') {e' r r' : List Word} (he' : e'.length = d')
    (hr : r.length = d + 1) (hr' : r'.length = d' + 1) (h : Agree ρ r r') (x : Word)
    (ho : Off ρ (e' ++ [x]) r') : Agree ρ (r.take d) (r'.take d') ∧ Off ρ e' (r'.take d') := by
  refine ⟨agree_of_lt hF (by simp; omega) (by simp; omega) fun i hi => ?_, fun i' hi => ?_⟩
  · rw [getD_take _ _ _ _ (hF.lt i hi), getD_take _ _ _ _ hi]
    exact h i
  · by_cases lt : i' < d'
    · rw [getD_take _ _ _ _ lt, ho i' hi]
      exact getD_lt e' [x] i' 0 (by omega)
    · rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by omega)]

theorem getD_set_eq (l : List Word) (v j : Nat) (x : Word) :
    (l.set v x).getD j 0 = if v = j ∧ v < l.length then x else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : v = j
  · subst e
    by_cases lt : v < l.length
    · simp [lt]
    · simp [lt]
  · simp [e]

/-- Assigning slot `v` and its new slot `ρ v` keeps agreement and touches nothing outside the
image. -/
theorem agree_set {d d' : Nat} (hF : Fits ρ d d') {e e' : List Word} (he : e.length = d)
    (he' : e'.length = d') (h : Agree ρ e e') (v : Nat) (x : Word) :
    Agree ρ (e.set v x) (e'.set (ρ v) x) ∧ Off ρ e' (e'.set (ρ v) x) := by
  refine ⟨fun i => ?_, fun i' hi => ?_⟩
  · rw [getD_set_eq, getD_set_eq]
    by_cases iv : i = v
    · subst iv
      have := hF.lt_iff i
      by_cases lt : i < d
      · simp [lt, he, he', this.mpr lt]
      · have : ¬ ρ i < d' := fun c => lt (this.mp c)
        simp only [true_and, he, he', lt, this, ite_false]
        exact h i
    · have : ρ v ≠ ρ i := fun c => iv (hF.inj _ _ c).symm
      have iv' : v ≠ i := fun c => iv c.symm
      simp only [this, iv', false_and, ite_false]
      exact h i
  · rw [getD_set_eq]
    have : ρ v ≠ i' := hi v
    simp [this]

/-! ## Bodies -/

theorem forIter_rename (f f' : List Word → List Word × Nat) {d d' : Nat} (hF : Fits ρ d d')
    (hl : ∀ e, (f e).1.length = e.length) (hl' : ∀ e, (f' e).1.length = e.length)
    (hf : ∀ e e', e.length = d + 1 → e'.length = d' + 1 → Agree ρ e e' →
      Agree ρ (f e).1 (f' e').1 ∧ Off ρ e' (f' e').1 ∧ (f' e').2 = (f e).2) :
    ∀ (m i : Nat) (e e' : List Word), e.length = d → e'.length = d' → Agree ρ e e' →
      Agree ρ (forIter f d m i e).1 (forIter f' d' m i e').1 ∧
        Off ρ e' (forIter f' d' m i e').1 ∧ (forIter f' d' m i e').2 = (forIter f d m i e).2
  | 0, _, _, _, _, _, h => ⟨h, Off.refl _, rfl⟩
  | m + 1, i, e, e', he, he', h => by
    simp only [forIter]
    have ha := agree_append hF he he' h (BitVec.ofNat 64 i)
    obtain ⟨a1, o1, t1⟩ := hf _ _ (by simp [he]) (by simp [he']) ha
    obtain ⟨a2, o2⟩ := agree_take hF he' (by rw [hl]; simp [he]) (by rw [hl']; simp [he']) a1 _ o1
    obtain ⟨a3, o3, t3⟩ := forIter_rename f f' hF hl hl' hf m (i + 1) _ _
      (by simp [hl, he] <;> omega) (by simp [hl', he'] <;> omega) a2
    exact ⟨a3, o2.trans o3, by rw [t1, t3]⟩

/-- **A renamed body computes the body**: from environments that agree through a fitting `ρ`,
it leaves environments that agree through `ρ`, leaves every new slot outside `ρ`'s image as it
was, and takes the same ticks. -/
theorem BBody.run_rename : ∀ (b : BBody) (e e' : List Word), Fits ρ e.length e'.length →
    Agree ρ e e' →
    Agree ρ (b.run e).1 ((b.rename ρ).run e').1 ∧ Off ρ e' ((b.rename ρ).run e').1 ∧
      ((b.rename ρ).run e').2 = (b.run e).2
  | .skip, _, _, _, h => ⟨h, Off.refl _, rfl⟩
  | .tick, _, _, _, h => ⟨h, Off.refl _, rfl⟩
  | .seq a b, e, e', hF, h => by
    simp only [BBody.rename, BBody.run]
    obtain ⟨a1, o1, t1⟩ := BBody.run_rename a e e' hF h
    obtain ⟨a2, o2, t2⟩ := BBody.run_rename b _ _ (by rw [BBody.run_length, BBody.run_length]; exact hF) a1
    exact ⟨a2, o1.trans o2, by rw [t1, t2]⟩
  | .set v x, e, e', hF, h => by
    simp only [BBody.rename, BBody.run]
    rw [BExp.eval_rename h]
    obtain ⟨a, o⟩ := agree_set hF rfl rfl h v (x.eval e)
    exact ⟨a, o, by simp⟩
  | .letE x b, e, e', hF, h => by
    simp only [BBody.rename, BBody.run]
    rw [BExp.eval_rename h]
    have ha := agree_append hF rfl rfl h (x.eval e)
    obtain ⟨a1, o1, t1⟩ := BBody.run_rename b _ _ (by simpa using hF.succ) ha
    obtain ⟨a2, o2⟩ := agree_take hF rfl (by rw [BBody.run_length]; simp)
      (by rw [BBody.run_length]; simp) a1 _ o1
    exact ⟨a2, o2, t1⟩
  | .ite c t f, e, e', hF, h => by
    simp only [BBody.rename, BBody.run]
    rw [BExp.eval_rename h]
    split
    · exact BBody.run_rename f e e' hF h
    · exact BBody.run_rename t e e' hF h
  | .forRange k b, e, e', hF, h => by
    simp only [BBody.rename, BBody.run]
    exact forIter_rename b.run (b.rename ρ).run hF (BBody.run_length b) (BBody.run_length _)
      (fun e1 e1' h1 h1' a => BBody.run_rename b e1 e1' (by rw [h1, h1']; exact hF.succ) a)
      k 0 e e' rfl rfl h

/-! ## Programs -/

/-- The committed cells of a program and of its renaming: both refuse, or both accept with
cells read from final environments that agree through `ρ`, the new one holding `e0`'s word at
every slot outside `ρ`'s image. -/
def Commits (ρ : Nat → Nat) (sg sg' : ProgSig) (e0 : List Word) :
    Option (List Word) → Option (List Word) → Prop
  | none, none => True
  | some cs, some cs' => ∃ e e', Agree ρ e e' ∧ Off ρ e0 e' ∧ cs = cellsOf sg e ∧ cs' = cellsOf sg' e'
  | _, _ => False

theorem Commits.mono {sg sg' : ProgSig} {a b : List Word} (h : ∀ r, Off ρ a r → Off ρ b r) :
    ∀ {o o' : Option (List Word)}, Commits ρ sg sg' a o o' → Commits ρ sg sg' b o o'
  | none, none, _ => trivial
  | some _, some _, ⟨e, e', ag, of, c1, c2⟩ => ⟨e, e', ag, h _ of, c1, c2⟩
  | none, some _, c => c.elim
  | some _, none, c => c.elim

theorem Commits.none_iff {sg sg' : ProgSig} {a : List Word} :
    ∀ {o o' : Option (List Word)}, Commits ρ sg sg' a o o' → (o = none ↔ o' = none)
  | none, none, _ => Iff.rfl
  | some _, some _, _ => by simp
  | none, some _, c => c.elim
  | some _, none, c => c.elim

/-- **A renamed program computes the program**: from environments that agree through a fitting
`ρ`, it accepts exactly when the program does and commits cells related by `Commits`; it leaves
a final environment that agrees with the program's and holds the starting word outside `ρ`'s
image; and it takes the same ticks. -/
theorem BushelProg.run_rename (sg sg' : ProgSig) : ∀ (p : BushelProg) (e e' : List Word),
    Fits ρ e.length e'.length → Agree ρ e e' →
    Commits ρ sg sg' e' (p.run sg e).1 ((p.rename ρ).run sg' e').1 ∧
      Agree ρ (p.run sg e).2.1 ((p.rename ρ).run sg' e').2.1 ∧
      Off ρ e' ((p.rename ρ).run sg' e').2.1 ∧ ((p.rename ρ).run sg' e').2.2 = (p.run sg e).2.2
  | .reject, _, _, _, h => ⟨trivial, h, Off.refl _, rfl⟩
  | .accept, e, e', _, h => ⟨⟨e, e', h, Off.refl _, rfl, rfl⟩, h, Off.refl _, rfl⟩
  | .letE x k, e, e', hF, h => by
    simp only [BushelProg.rename, BushelProg.run]
    rw [BExp.eval_rename h]
    have ha := agree_append hF rfl rfl h (x.eval e)
    obtain ⟨c1, a1, o1, t1⟩ := BushelProg.run_rename sg sg' k _ _ (by simpa using hF.succ) ha
    obtain ⟨a2, o2⟩ := agree_take hF rfl (by rw [BushelProg.run_length]; simp)
      (by rw [BushelProg.run_length]; simp) a1 _ o1
    exact ⟨c1.mono fun r o => off_of_append hF rfl _ o, a2, o2, t1⟩
  | .block b k, e, e', hF, h => by
    simp only [BushelProg.rename, BushelProg.run]
    obtain ⟨a1, o1, t1⟩ := BBody.run_rename b e e' hF h
    obtain ⟨c2, a2, o2, t2⟩ := BushelProg.run_rename sg sg' k _ _
      (by rw [BBody.run_length, BBody.run_length]; exact hF) a1
    exact ⟨c2.mono fun r o => o1.trans o, a2, o1.trans o2, by rw [t1, t2]⟩
  | .ite c t f, e, e', hF, h => by
    simp only [BushelProg.rename, BushelProg.run]
    rw [BExp.eval_rename h]
    split
    · exact BushelProg.run_rename sg sg' f e e' hF h
    · exact BushelProg.run_rename sg sg' t e e' hF h

/-! ## The compiler's check, loops and ticks -/

theorem BExp.wf_rename {d d' : Nat} (h : ∀ i, i < d → ρ i < d') :
    ∀ x : BExp, x.wf d = true → (x.rename ρ).wf d' = true
  | .const _, _ => rfl
  | .var i, hw => by
    simp only [BExp.wf, decide_eq_true_eq] at hw
    simp only [BExp.rename, BExp.wf, decide_eq_true_eq]
    exact h i hw
  | .op _ a b, hw => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp only [BExp.rename, BExp.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename h a hw.1, BExp.wf_rename h b hw.2⟩
  | .mul a b, hw => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp only [BExp.rename, BExp.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename h a hw.1, BExp.wf_rename h b hw.2⟩
  | .cmp _ a b, hw => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp only [BExp.rename, BExp.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename h a hw.1, BExp.wf_rename h b hw.2⟩
  | .shift _ a _, hw => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    simp only [BExp.rename, BExp.wf, Bool.and_eq_true]
    exact ⟨hw.1, BExp.wf_rename h a hw.2⟩

/-- A renamed body passes the scope check when the body does, for a fitting `ρ` that keeps the
unfrozen slots unfrozen. -/
theorem BBody.wf_rename : ∀ (b : BBody) (d d' : Nat) (fz fz' : List Nat), Fits ρ d d' →
    (∀ v, v ∉ fz → ρ v ∉ fz') → b.wf d fz = true → (b.rename ρ).wf d' fz' = true
  | .skip, _, _, _, _, _, _, _ => rfl
  | .tick, _, _, _, _, _, _, _ => rfl
  | .seq a b, d, d', fz, fz', hF, hz, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.rename, BBody.wf, Bool.and_eq_true]
    exact ⟨BBody.wf_rename a d d' fz fz' hF hz hw.1, BBody.wf_rename b d d' fz fz' hF hz hw.2⟩
  | .set v x, d, d', fz, fz', hF, hz, hw => by
    simp only [BBody.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
    simp only [BBody.rename, BBody.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hF.lt v hw.1, ?_, BExp.wf_rename hF.lt x hw.2.2⟩
    have nv : v ∉ fz := fun m => by
      have := hw.2.1
      rw [List.contains_iff_mem.mpr m] at this
      cases this
    cases hc : fz'.contains (ρ v) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) (hz v nv)
  | .letE x b, d, d', fz, fz', hF, hz, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.rename, BBody.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename hF.lt x hw.1, BBody.wf_rename b (d + 1) (d' + 1) fz fz' hF.succ hz hw.2⟩
  | .ite c t f, d, d', fz, fz', hF, hz, hw => by
    simp only [BBody.wf, Bool.and_eq_true] at hw
    simp only [BBody.rename, BBody.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename hF.lt c hw.1, BBody.wf_rename t d d' fz fz' hF hz hw.2.1,
      BBody.wf_rename f d d' fz fz' hF hz hw.2.2⟩
  | .forRange k b, d, d', fz, fz', hF, hz, hw => by
    simp only [BBody.wf] at hw
    simp only [BBody.rename, BBody.wf]
    refine BBody.wf_rename b (d + 1) (d' + 1) (d :: fz) (d' :: fz') hF.succ (fun v hv => ?_) hw
    simp only [List.mem_cons, not_or] at hv ⊢
    exact ⟨fun e => hv.1 (hF.inj _ _ (by rw [e, hF.at])), hz v hv.2⟩

/-- The slots a program may not assign: its accept flag and its arguments. -/
def frozenOf (sg : ProgSig) : List Nat := (sg.nargs + sg.ncells) :: List.range sg.nargs

theorem BushelProg.wf_rename (sg sg' : ProgSig) (hz : ∀ v, v ∉ frozenOf sg → ρ v ∉ frozenOf sg') :
    ∀ (p : BushelProg) (d d' : Nat), Fits ρ d d' → p.wf sg d = true → (p.rename ρ).wf sg' d' = true
  | .reject, _, _, _, _ => rfl
  | .accept, _, _, _, _ => rfl
  | .letE x k, d, d', hF, hw => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.rename, BushelProg.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename hF.lt x hw.1, BushelProg.wf_rename sg sg' hz k _ _ hF.succ hw.2⟩
  | .block b k, d, d', hF, hw => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.rename, BushelProg.wf, Bool.and_eq_true]
    exact ⟨BBody.wf_rename b d d' _ _ hF hz hw.1, BushelProg.wf_rename sg sg' hz k _ _ hF hw.2⟩
  | .ite c t f, d, d', hF, hw => by
    simp only [BushelProg.wf, Bool.and_eq_true] at hw
    simp only [BushelProg.rename, BushelProg.wf, Bool.and_eq_true]
    exact ⟨BExp.wf_rename hF.lt c hw.1, BushelProg.wf_rename sg sg' hz t _ _ hF hw.2.1,
      BushelProg.wf_rename sg sg' hz f _ _ hF hw.2.2⟩

theorem BBody.need_rename : ∀ b : BBody, (b.rename ρ).need = b.need
  | .skip | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by simp only [BBody.rename, BBody.need, BBody.need_rename a, BBody.need_rename b]
  | .letE _ b => by simp only [BBody.rename, BBody.need, BBody.need_rename b]
  | .ite _ t f => by simp only [BBody.rename, BBody.need, BBody.need_rename t, BBody.need_rename f]
  | .forRange _ b => by simp only [BBody.rename, BBody.need, BBody.need_rename b]

theorem BBody.maxLoop_rename : ∀ b : BBody, (b.rename ρ).maxLoop = b.maxLoop
  | .skip | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by
    simp only [BBody.rename, BBody.maxLoop, BBody.maxLoop_rename a, BBody.maxLoop_rename b]
  | .letE _ b => by simp only [BBody.rename, BBody.maxLoop, BBody.maxLoop_rename b]
  | .ite _ t f => by
    simp only [BBody.rename, BBody.maxLoop, BBody.maxLoop_rename t, BBody.maxLoop_rename f]
  | .forRange _ b => by simp only [BBody.rename, BBody.maxLoop, BBody.maxLoop_rename b]

theorem BBody.maxTicks_rename : ∀ b : BBody, (b.rename ρ).maxTicks = b.maxTicks
  | .skip | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by
    simp only [BBody.rename, BBody.maxTicks, BBody.maxTicks_rename a, BBody.maxTicks_rename b]
  | .letE _ b => by simp only [BBody.rename, BBody.maxTicks, BBody.maxTicks_rename b]
  | .ite _ t f => by
    simp only [BBody.rename, BBody.maxTicks, BBody.maxTicks_rename t, BBody.maxTicks_rename f]
  | .forRange _ b => by simp only [BBody.rename, BBody.maxTicks, BBody.maxTicks_rename b]

theorem BushelProg.need_rename : ∀ p : BushelProg, (p.rename ρ).need = p.need
  | .reject | .accept => rfl
  | .letE _ k => by simp only [BushelProg.rename, BushelProg.need, BushelProg.need_rename k]
  | .block b k => by
    simp only [BushelProg.rename, BushelProg.need, BBody.need_rename b, BushelProg.need_rename k]
  | .ite _ t f => by
    simp only [BushelProg.rename, BushelProg.need, BushelProg.need_rename t,
      BushelProg.need_rename f]

theorem BushelProg.maxLoop_rename : ∀ p : BushelProg, (p.rename ρ).maxLoop = p.maxLoop
  | .reject | .accept => rfl
  | .letE _ k => by simp only [BushelProg.rename, BushelProg.maxLoop, BushelProg.maxLoop_rename k]
  | .block b k => by
    simp only [BushelProg.rename, BushelProg.maxLoop, BBody.maxLoop_rename b,
      BushelProg.maxLoop_rename k]
  | .ite _ t f => by
    simp only [BushelProg.rename, BushelProg.maxLoop, BushelProg.maxLoop_rename t,
      BushelProg.maxLoop_rename f]

/-- **Renaming leaves the tick bound as it was.** -/
theorem BushelProg.maxTicks_rename : ∀ p : BushelProg, (p.rename ρ).maxTicks = p.maxTicks
  | .reject | .accept => rfl
  | .letE _ k => by
    simp only [BushelProg.rename, BushelProg.maxTicks, BushelProg.maxTicks_rename k]
  | .block b k => by
    simp only [BushelProg.rename, BushelProg.maxTicks, BBody.maxTicks_rename b,
      BushelProg.maxTicks_rename k]
  | .ite _ t f => by
    simp only [BushelProg.rename, BushelProg.maxTicks, BushelProg.maxTicks_rename t,
      BushelProg.maxTicks_rename f]

/-- **The compiler's check transfers.** A program that passes `ok` at `sg`, renamed by a `ρ`
that fits the two starting environments and keeps unfrozen slots unfrozen, passes `ok` at
`sg'` when `sg'` has an argument word and fewer than `2 ^ 61` cells. -/
theorem BushelProg.ok_rename (sg sg' : ProgSig) (p : BushelProg) (h : p.ok sg = true)
    (hn : 1 ≤ sg'.nargs) (hc : sg'.ncells < 2 ^ 61)
    (hF : Fits ρ (sg.nargs + sg.ncells + 1) (sg'.nargs + sg'.ncells + 1))
    (hz : ∀ v, v ∉ frozenOf sg → ρ v ∉ frozenOf sg') : (p.rename ρ).ok sg' = true := by
  obtain ⟨_, _, hl, hw⟩ := BushelProg.ok_parts h
  simp only [BushelProg.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hn, hc, by rw [BushelProg.maxLoop_rename]; exact hl,
    BushelProg.wf_rename sg sg' hz p _ _ hF hw⟩

/-! ## Moving a class into a home layout

A class's program has `n` argument words and `k + r` cells: `k` state words, then `r` result
words. A home has `N` argument words and `1 + K + R` cells: one class word, `K` state words,
then `R` result words. `lay` sends

* argument `0` to `a0` (`0`, or a word the home binds before the class's program runs),
* argument `i` to `α i` (the identity for a class whose arguments are a prefix of the home's),
* state cell `j` to home cell `1 + j`, after the class word,
* result cell `j` to home result `π j`,
* the accept flag to the home's,
* bound slot `j` to the home's bound slot `e + j`, after `e` words the home binds first.

The class word and every home cell no class cell lands on are outside the image: the moved
program leaves them as they were. -/

/-- The slot map of a class with `n` arguments, `k` state and `r` result cells into a home with
`N` arguments, a class word, `K` state and `R` result cells. -/
def lay (n k r N K R : Nat) (π α : Nat → Nat) (a0 e : Nat) (i : Nat) : Nat :=
  if i = 0 then a0
  else if i < n then α i
  else if i < n + k then N + 1 + (i - n)
  else if i < n + k + r then N + 1 + K + π (i - (n + k))
  else if i = n + k + r then N + 1 + K + R
  else i - (n + k + r + 1) + (N + 1 + K + R + 1 + e)

/-- A class fits a home: it has an argument word and no more than the home, its other arguments
land on distinct home arguments other than `0`, it has no more state words than the home, its results land on distinct
home results, and argument `0` goes to argument `0` or to a word the home binds. -/
structure LayFit (n k r N K R : Nat) (π α : Nat → Nat) (a0 e : Nat) : Prop where
  n_pos : 1 ≤ n
  n_le : n ≤ N
  α_lt : ∀ i, i < n → 1 ≤ i → 1 ≤ α i ∧ α i < N
  α_inj : ∀ a, a < n → ∀ b, b < n → 1 ≤ a → 1 ≤ b → α a = α b → a = b
  k_le : k ≤ K
  π_lt : ∀ j, j < r → π j < R
  π_inj : ∀ a, a < r → ∀ b, b < r → π a = π b → a = b
  a0_at : a0 = 0 ∨ (N + 1 + K + R + 1 ≤ a0 ∧ a0 < N + 1 + K + R + 1 + e)

section lay

variable {n k r N K R : Nat} {π α : Nat → Nat} {a0 e : Nat}

/-- **The layout map fits**: it is injective, sends the class's starting environment of
`n + k + r + 1` slots into the home's of `N + 1 + K + R + 1 + e`, and its bound slots to the
home's. -/
theorem lay_fits (hf : LayFit n k r N K R π α a0 e) :
    Fits (lay n k r N K R π α a0 e) (n + k + r + 1) (N + 1 + K + R + 1 + e) := by
  have np := hf.n_pos
  have nl := hf.n_le
  have kl := hf.k_le
  refine ⟨fun a b h => ?_, fun i hi => ?_, fun j => ?_⟩
  · have a0 := hf.a0_at
    simp only [lay] at h
    repeat' split at h
    all_goals
      (try have := hf.α_lt a (by omega) (by omega))
      (try have := hf.α_lt b (by omega) (by omega))
      (try have := hf.π_lt (a - (n + k)) (by omega))
      (try have := hf.π_lt (b - (n + k)) (by omega))
      (try have := hf.α_inj a (by omega) b (by omega) (by omega) (by omega) (by omega))
      (try have := hf.π_inj (a - (n + k)) (by omega) (b - (n + k)) (by omega) (by omega))
      omega
  · have a0 := hf.a0_at
    simp only [lay]
    repeat' split
    all_goals
      (try have := hf.α_lt i (by omega) (by omega))
      (try have := hf.π_lt (i - (n + k)) (by omega))
      omega
  · simp only [lay]
    repeat' split
    all_goals omega

/-- **The layout map keeps unassigned slots unassigned**: a slot the class's program may assign
(not an argument, not the accept flag) goes to one the home's may assign. -/
theorem lay_frozen (hf : LayFit n k r N K R π α a0 e) (b b' : Word) :
    ∀ v, v ∉ frozenOf ⟨n, k + r, b⟩ → lay n k r N K R π α a0 e v ∉ frozenOf ⟨N, 1 + K + R, b'⟩ := by
  have np := hf.n_pos
  have nl := hf.n_le
  have kl := hf.k_le
  intro v hv
  simp only [frozenOf, List.mem_cons, List.mem_range, not_or] at hv ⊢
  simp only [lay]
  repeat' split
  all_goals
    (try have := hf.α_lt v (by omega) (by omega))
    (try have := hf.π_lt (v - (n + k)) (by omega))
    omega

theorem getD_app (a b : List Word) (i : Nat) :
    (a ++ b).getD i 0 = if i < a.length then a.getD i 0 else b.getD (i - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_zeros (m i : Nat) : (List.replicate m (0 : Word)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getD_single (x : Word) (i : Nat) : [x].getD i 0 = if i = 0 then x else 0 := by
  cases i <;> rfl

theorem opEnv_length (a b : List Word) : (opEnv a b).length = a.length + b.length + 1 := by
  simp only [opEnv, List.length_append, List.length_singleton]

theorem getD_opEnv (a b : List Word) (i : Nat) :
    (opEnv a b).getD i 0 =
      if i < a.length then a.getD i 0 else if i < a.length + b.length then b.getD (i - a.length) 0
      else 0 := by
  simp only [opEnv, getD_app, List.length_append, getD_single]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- **The class's starting environment agrees with the home's through the layout map**: the
class's call words `ca` (argument `0` read where `a0` points) and state `cs`, zero results, the
accept flag; and the home's call words `ha`, its state `hs` after the class word, zero results,
the accept flag, and `e` bound words. -/
theorem lay_agree (hf : LayFit n k r N K R π α a0 e) (ca cs ha hs ext : List Word)
    (hca : ca.length = n) (hcs : cs.length = k) (hha : ha.length = N) (hhs : hs.length = 1 + K)
    (hext : ext.length = e)
    (a0v : (opEnv ha (hs ++ List.replicate R 0) ++ ext).getD a0 0 = ca.getD 0 0)
    (args : ∀ i, 1 ≤ i → i < n → ha.getD (α i) 0 = ca.getD i 0)
    (state : ∀ j, j < k → hs.getD (1 + j) 0 = cs.getD j 0) :
    Agree (lay n k r N K R π α a0 e) (opEnv ca (cs ++ List.replicate r 0))
      (opEnv ha (hs ++ List.replicate R 0) ++ ext) := by
  have np := hf.n_pos
  have nl := hf.n_le
  have kl := hf.k_le
  have st : ∀ x, 1 ≤ x → x < 1 + k → hs.getD x 0 = cs.getD (x - 1) 0 := by
    intro x h1 h2
    have := state (x - 1) (by omega)
    rw [show 1 + (x - 1) = x by omega] at this
    exact this
  refine agree_of_lt (lay_fits hf) (by simp [opEnv, hca, hcs]; omega)
    (by simp [opEnv, hha, hhs, hext]; omega) fun i hi => ?_
  rw [getD_opEnv]
  by_cases z : i = 0
  · subst z
    simp only [lay, ite_true]
    rw [a0v, hca, ite_eq_left (by omega)]
  · simp only [lay, z, ite_false]
    simp only [getD_app, getD_opEnv, opEnv_length, List.length_append, List.length_replicate, hca,
      hcs, hha, hhs, getD_zeros]
    repeat' split
    all_goals
      (try have := hf.α_lt i (by omega) (by omega))
      first
      | rfl
      | omega
      | (apply args <;> omega)
      | (rw [st _ (by omega) (by omega)]; congr 1; omega)
      | (have := hf.π_lt (i - (n + k)) (by omega); omega)

/-- The home cells of a class's cells `cs` on a home state `hs`: the class word and the state
words past the class's `k` from `hs`, the class's state words after the class word, the class's
result `j` at home result `π j`, and zero at a home result no class result lands on. -/
def place (k r K R : Nat) (π : Nat → Nat) (hs cs : List Word) : List Word :=
  (List.range (1 + K + R)).map fun p =>
    if 1 ≤ p ∧ p < 1 + k then cs.getD (p - 1) 0
    else if p < 1 + K then hs.getD p 0
    else match (List.range r).find? (fun j => π j == p - (1 + K)) with
      | some j => cs.getD (k + j) 0
      | none => 0

/-- **The home's committed cells are the class's, placed**: when a final environment `e'` of the
moved program agrees with the class's final `e` through the layout map and holds the home's
starting word at every slot outside its image, the home cells it commits are `place` of the
class's cells and the home's starting state. -/
theorem lay_cells (hf : LayFit n k r N K R π α a0 e) (b b' : Word) (ha hs ext f f' : List Word)
    (hha : ha.length = N) (hhs : hs.length = 1 + K)
    (ag : Agree (lay n k r N K R π α a0 e) f f')
    (off : Off (lay n k r N K R π α a0 e) (opEnv ha (hs ++ List.replicate R 0) ++ ext) f') :
    cellsOf ⟨N, 1 + K + R, b'⟩ f' = place k r K R π hs (cellsOf ⟨n, k + r, b⟩ f) := by
  have np := hf.n_pos
  have nl := hf.n_le
  have kl := hf.k_le
  have home : ∀ p, p < 1 + K + R →
      (opEnv ha (hs ++ List.replicate R 0) ++ ext).getD (N + p) 0 =
        if p < 1 + K then hs.getD p 0 else 0 := by
    intro p hp
    simp only [opEnv, getD_app, List.length_append, List.length_replicate, hha, hhs, getD_zeros]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  have cls : ∀ j, j < k + r → (cellsOf ⟨n, k + r, b⟩ f).getD j 0 = f.getD (n + j) 0 := by
    intro j hj
    simp [cellsOf, List.getD_eq_getElem?_getD, hj]
  generalize cellsOf ⟨n, k + r, b⟩ f = cs at cls ⊢
  apply List.ext_getElem (by simp [cellsOf, place])
  intro p h1 h2
  simp only [cellsOf, place, List.length_map, List.length_range] at h1 h2
  simp only [cellsOf, place, List.getElem_map, List.getElem_range]
  by_cases s : 1 ≤ p ∧ p < 1 + k
  · simp only [s, and_self, ite_true]
    rw [cls (p - 1) (by omega), ← ag (n + (p - 1))]
    congr 1
    simp only [lay]
    repeat' split
    all_goals omega
  · simp only [s, ite_false]
    by_cases t : p < 1 + K
    · simp only [t, ite_true]
      rw [off (N + p) ?_, home p (by omega), ite_eq_left t]
      intro i hi
      have a0 := hf.a0_at
      simp only [lay] at hi
      repeat' split at hi
      all_goals
        (try have := hf.α_lt i (by omega) (by omega))
        (try have := hf.π_lt (i - (n + k)) (by omega))
        omega
    · simp only [t, ite_false]
      split
      · rename_i j hj
        have pj := List.find?_some hj
        have mj := List.mem_range.mp (List.mem_of_find?_eq_some hj)
        simp only [beq_iff_eq] at pj
        rw [cls (k + j) (by omega), ← ag (n + (k + j))]
        congr 1
        simp only [lay]
        repeat' split
        all_goals first | omega | (rw [show n + (k + j) - (n + k) = j by omega]; omega)
      · rename_i hn
        rw [off (N + p) ?_, home p (by omega), ite_eq_right t]
        intro i hi
        have a0 := hf.a0_at
        simp only [lay] at hi
        repeat' split at hi
        all_goals
          (try have := hf.α_lt i (by omega) (by omega))
          (try have := hf.π_lt (i - (n + k)) (by omega))
          first
          | omega
          | (have := List.find?_eq_none.mp hn (i - (n + k)) (List.mem_range.mpr (by omega))
             simp only [beq_iff_eq] at this
             omega)

end lay

#assert_std_axioms BExp.eval_rename BBody.run_rename BushelProg.run_rename BExp.wf_rename
  BBody.wf_rename BushelProg.wf_rename BushelProg.maxTicks_rename BushelProg.ok_rename
#assert_std_axioms lay_fits lay_frozen lay_agree lay_cells

end PanZk.Bushel
