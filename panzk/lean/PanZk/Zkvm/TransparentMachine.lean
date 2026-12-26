-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentRun
import Dsig.BinField.ChallengeFieldAlg
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-! # A child's verifier as data

`TransparentRun.VOp` programs are a child's verifier, written for its shape. `TransparentRun.runSrc` unrolls one into a
region of the parent's book, so a book verifies the shapes it was emitted for. Here a program is lowered to rows of one
arithmetic gate over a file of registers, which a region that knows no shape runs (`TransparentMachineBook`):

* a **load** gives a register a field value of a stream, or a constant (`Load`);
* a **gate** names three registers and states `M r = (κ + M x + M y) * M w`, `(κ + M x) * M w + M y` or
  `κ + M x + M y + M w`, `r` the next register, or, as a check (`z`), that the right side is zero (`Gate`);
* a **word check** states that a word of a stream is a constant.

A file `M` is any assignment of the registers: the rows are equations, so nothing says in which order they are run, and a
prover writes the file down. `Seg.Holds` is their conjunction, and **`lower_sound`**: a file and streams of which the rows
of `lower prog` hold are streams `prog` accepts, for every program over every challenge field. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.TransparentRun
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The rows -/

/-- What a register is loaded with: the field value at a word offset of a stream, or a constant. -/
inductive Load (F : ChallengeField) where
  | word (stream off : Nat)
  | const (c : F.E)
  deriving DecidableEq

/-- `(κ + M x + M y) * M w`, the value of the next register, or one that must be zero (`z`). With `s` the value `M y` is
added to the product and not to its factor; with `t` so is `M w`, and the factor in its place is one. -/
structure Gate where
  k : Bool
  s : Bool
  t : Bool
  z : Bool
  x : Nat
  y : Nat
  w : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A program for the machine. Its registers are the loads', in order, then those of the gates that are no checks. -/
structure Seg (F : ChallengeField) where
  loads : List (Load F)
  gates : List Gate
  words : List (Nat × Nat × BitVec 64)

def kap (b : Bool) : F.E := if b then 1 else 0

/-- The right side of a gate. -/
def Gate.val (M : Nat → F.E) (g : Gate) : F.E :=
  (kap g.k + M g.x + if g.s then 0 else M g.y) * (if g.t then 1 else M g.w) + (if g.s then M g.y else 0) + if g.t then M g.w else 0

def Load.val (S : Streams) : Load F → F.E
  | .word s off => extAt S s off
  | .const c => c

/-- A gate's equation at register `r`: a check's is with register `0`, which holds zero. -/
def Gate.Holds (M : Nat → F.E) (r : Nat) (g : Gate) : Prop := g.val M = if g.z then M 0 else M r

/-- The gates' equations, the first at register `r`. -/
def GatesHold (M : Nat → F.E) : Nat → List Gate → Prop
  | _, [] => True
  | r, g :: gs => g.Holds M r ∧ GatesHold M (if g.z then r else r + 1) gs

def LoadsHold (S : Streams) (M : Nat → F.E) (ls : List (Load F)) : Prop := ∀ i l, ls[i]? = some l → M i = l.val S

def Seg.Holds (S : Streams) (M : Nat → F.E) (s : Seg F) : Prop :=
  LoadsHold S M s.loads ∧ GatesHold M s.loads.length s.gates ∧ ∀ t ∈ s.words, S t.1 t.2.1 = t.2.2

/-! ## Lowering

A value of the program is known by a *form* `(κ + M a + M b) * M c + M d` that need not have been emitted: `1 + x + y` and
`x * y + z` are forms. Forms are merged where the program adds them, so most sums cost no gate. Registers `0` and `1`
hold zero and one. -/

structure Form where
  k : Bool
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr, Inhabited

def Form.val (M : Nat → F.E) (f : Form) : F.E := (kap f.k + M f.a + M f.b) * M f.c + M f.d

/-- `κ + M a + M b + M d`: a form without a product. -/
def lin (k : Bool) (a b d : Nat) : Form := { k, a, b, c := 1, d }
def reg (r : Nat) : Form := lin false r 0 0

/-- The registers a form without a product adds, when it is one. -/
def Form.terms? (f : Form) : Option (List Nat) :=
  if f.c = 1 then some ([f.a, f.b, f.d].filter (· ≠ 0)) else none

/-- The register a form is, when it is one. -/
def Form.reg? (f : Form) : Option Nat :=
  if f.k then none else
    match f.terms? with
    | some [] => some 0
    | some [r] => some r
    | _ => none

structure LSt where
  /-- The registers so far. -/
  next : Nat
  /-- The gates so far, each with the register it is at. -/
  out : Array (Nat × Gate) := #[]
  /-- Where in `out` a gate is. -/
  memo : Std.HashMap Gate Nat := {}

/-- The register of a gate's value: one that an equal gate has, or a new one. -/
def place (g : Gate) (st : LSt) : Nat × LSt :=
  let hit := do
    let i ← st.memo[g]?
    let (r, g') ← st.out[i]?
    if g' = g then some r else none
  match hit with
  | some r => (r, st)
  | none =>
    -- Read the old size before pushing, so the push can reuse the gate array.
    let i := st.out.size
    (st.next, { next := st.next + 1, out := st.out.push (st.next, g), memo := st.memo.insert g i })

/-- A form as a gate. One that names four registers takes a gate for its sum first. -/
def toGate (f : Form) (st : LSt) : Gate × LSt :=
  if f.c = 1 then (⟨f.k, false, true, false, f.a, f.b, f.d⟩, st)
  else if f.d = 0 then (⟨f.k, false, false, false, f.a, f.b, f.c⟩, st)
  else if f.b = 0 then (⟨f.k, true, false, false, f.a, f.d, f.c⟩, st)
  else
    let (r, st) := place ⟨f.k, false, true, false, f.a, f.b, 0⟩ st
    (⟨false, true, false, false, r, f.d, f.c⟩, st)

/-- The register of a form's value. -/
def toReg (f : Form) (st : LSt) : Nat × LSt :=
  match f.reg? with
  | some r => (r, st)
  | none =>
    let (g, st) := toGate f st
    place g st

/-- The check that a form's value is zero. -/
def checkZero (f : Form) (st : LSt) : LSt :=
  let (g, st) := toGate f st
  { st with out := st.out.push (st.next, { g with z := true }) }

/-- The form of the sum of `κ` and the registers `rs`, gates taken while there are more than three. -/
def ofSum : Nat → Bool → List Nat → LSt → Option (Form × LSt)
  | _, k, [], st => some (lin k 0 0 0, st)
  | _, k, [a], st => some (lin k a 0 0, st)
  | _, k, [a, b], st => some (lin k a b 0, st)
  | _, k, [a, b, d], st => some (lin k a b d, st)
  | 0, _, _, _ => none
  | fuel + 1, k, a :: b :: d :: rest, st =>
    let (r, st) := toReg (lin false a b d) st
    ofSum fuel k (r :: rest) st

/-- The form of the sum of two forms. -/
def addForm (x y : Form) (st : LSt) : Option (Form × LSt) :=
  match x.terms?, y.terms? with
  | some xs, some ys => ofSum 8 (x.k ^^ y.k) (xs ++ ys) st
  | none, _ =>
    -- `x` is a product: a register goes into its last place.
    if y = reg 0 then some (x, st) else
    let (r, st) := toReg y st
    if x.d = 0 then some ({ x with d := r }, st) else
      let (q, st) := toReg x st
      some (lin false q r 0, st)
  | some _, none =>
    if x = reg 0 then some (y, st) else
    let (r, st) := toReg x st
    if y.d = 0 then some ({ y with d := r }, st) else
      let (q, st) := toReg y st
      some (lin false q r 0, st)

/-- A form as a factor's sum `κ + M a + M b`. -/
def toFactor (f : Form) (st : LSt) : (Bool × Nat × Nat) × LSt :=
  if f.c = 1 ∧ f.d = 0 then ((f.k, f.a, f.b), st) else
    let (r, st) := toReg f st
    ((false, r, 0), st)

/-- The form of a product of two forms. -/
def mulForm (x y : Form) (st : LSt) : Form × LSt :=
  if x = reg 0 ∨ y = reg 0 then (reg 0, st) else
  if x = lin true 0 0 0 then (y, st) else
  if y = lin true 0 0 0 then (x, st) else
  -- The factor that is a register is `c`; else the one that is no sum becomes one.
  let (x, y) := if y.reg?.isSome then (x, y) else if x.reg?.isSome then (y, x) else
    if y.terms?.isSome then (y, x) else (x, y)
  let (c, st) := toReg y st
  let ((k, a, b), st) := toFactor x st
  ({ k, a, b, c, d := 0 }, st)

/-- What a load is looked up by. -/
def Load.key : Load F → Nat × Nat × List Nat
  | .word s off => (s + 1, off, [])
  | .const c => (0, 0, c.val.map (·.val))

/-- The loads of a segment and where each is. -/
structure Loads (F : ChallengeField) where
  loads : Array (Load F) := #[]
  at_ : Std.HashMap (Nat × Nat × List Nat) Nat := {}

def Loads.add (ls : Loads F) (l : Load F) : Loads F :=
  let k := l.key
  if ls.at_.contains k then ls else
    let i := ls.loads.size
    ⟨ls.loads.push l, ls.at_.insert k i⟩

/-- The register `l` is loaded in. -/
def Loads.find (ls : Loads F) (l : Load F) : Option Nat := do
  let i ← ls.at_[l.key]?
  if ls.loads[i]? = some l then some i else none

/-- The loads a program needs. -/
def needs (prog : List (VOp F)) : Loads F :=
  prog.foldl (init := (({} : Loads F).add (.const 0)).add (.const 1)) fun ls op => match op with
    | .input s off => ls.add (.word s off)
    | .const c => ls.add (.const c)
    | .lin c ts => ts.foldl (fun ls t => ls.add (.const t.2)) (ls.add (.const c))
    | _ => ls

/-- How often each value of a program is named. -/
def usesOf (prog : List (VOp F)) : Array Nat :=
  let n := (prog.filter fun op => match op with | .zero _ | .word .. => false | _ => true).length
  prog.foldl (init := Array.replicate n 0) fun u op => match op with
    | .lin _ ts => ts.foldl (fun u t => u.modify t.1 (· + 1)) u
    | .mul a b => (u.modify a (· + 1)).modify b (· + 1)
    | _ => u

def constForm (ls : Loads F) (c : F.E) : Option Form :=
  if c = 0 then some (reg 0) else if c = 1 then some (lin true 0 0 0) else (ls.find (.const c)).map reg

/-- A value named more than once has a register, unless its form is a sum of at most two. -/
def settle (uses : Nat) (f : Form) (st : LSt) : Form × LSt :=
  if 1 < uses ∧ (f.terms?.all (2 < ·.length)) = true then
    let (r, st) := toReg f st
    (reg r, st)
  else (f, st)

/-- The state of the lowering: the forms of the program's values so far, the gates, and the word checks. -/
structure Low where
  env : Array Form := #[]
  st : LSt
  words : Array (Nat × Nat × BitVec 64) := #[]

def addTerm (ls : Loads F) (env : Array Form) (p : Form × LSt) (t : Nat × F.E) : Option (Form × LSt) :=
  let f := env.getD t.1 (reg 0)
  if t.2 = 0 then some p else
  if t.2 = 1 then addForm p.1 f p.2 else do
    let k ← constForm ls t.2
    let (q, st) := mulForm f k p.2
    addForm p.1 q st

-- Inlining lets the linear and product cases consume `w.st` as they build its
-- replacement. Keeping the old `w` alive here would share the gate array and memo.
@[inline] def Low.value (w : Low) (uses : Array Nat) (p : Form × LSt) : Low :=
  let (f, st) := settle (uses.getD w.env.size 0) p.1 p.2
  { w with env := w.env.push f, st }

def lowerOp (ls : Loads F) (uses : Array Nat) (w : Low) : VOp F → Option Low
  | .input s off => (ls.find (.word s off)).map fun r => { w with env := w.env.push (reg r) }
  | .const c => (constForm ls c).map fun f => { w with env := w.env.push f }
  | .lin c ts => do
    let f ← constForm ls c
    let p ← ts.foldlM (addTerm ls w.env) (f, w.st)
    some (w.value uses p)
  | .mul a b => some (w.value uses (mulForm (w.env.getD a (reg 0)) (w.env.getD b (reg 0)) w.st))
  | .zero a => some { w with st := checkZero (w.env.getD a (reg 0)) w.st }
  | .word s off x => some { w with words := w.words.push (s, off, x) }

/-- The gates of a list, each with the register it is at, the first at `r`. -/
def number : Nat → List Gate → List (Nat × Gate)
  | _, [] => []
  | r, g :: gs => (r, g) :: number (if g.z then r else r + 1) gs

/-- The check `0 = 0`, which fills a lane. -/
def nop : Gate := ⟨false, false, false, true, 0, 0, 0⟩

/-- **The rows of a program**, the loads and the gates each a multiple of `per`. -/
def lower (per : Nat) (prog : List (VOp F)) : Option (Seg F) := do
  let ls := needs prog
  let pad (n : Nat) := (per - n % per) % per
  let loads : List (Load F) := ls.loads.toList ++ List.replicate (pad ls.loads.size) (.const 0)
  let w ← prog.foldlM (lowerOp ls (usesOf prog)) { st := { next := loads.length } }
  let gates := w.st.out.toList.map (·.2)
  if loads[0]? = some (Load.const (F := F) 0) ∧ loads[1]? = some (Load.const (F := F) 1) ∧ number loads.length gates = w.st.out.toList then
    some (Seg.mk loads (gates ++ List.replicate (pad gates.length) nop) w.words.toList)
  else none

/-! ## What the rows say -/

section Sound

variable {M : Nat → F.E}

theorem two (x : F.E) : x + x = 0 := F.add_self x

theorem val_lin (h1 : M 1 = 1) (k : Bool) (a b d : Nat) : (lin k a b d).val M = kap k + M a + M b + M d := by
  simp only [Form.val, lin, h1]
  grind

theorem val_reg (h0 : M 0 = 0) (h1 : M 1 = 1) (r : Nat) : (reg r).val M = M r := by
  rw [reg, val_lin h1, h0]
  simp only [kap, Bool.false_eq_true, ↓reduceIte]
  grind

/-- The sum of registers. -/
def sumR (M : Nat → F.E) : List Nat → F.E
  | [] => 0
  | r :: rs => M r + sumR M rs

theorem sumR_append (xs ys : List Nat) : sumR M (xs ++ ys) = sumR M xs + sumR M ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumR]; grind
  | cons x xs ih => simp only [List.cons_append, sumR, ih]; grind

theorem sumR_filter (h0 : M 0 = 0) (xs : List Nat) : sumR M (xs.filter (· ≠ 0)) = sumR M xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      rw [List.filter_cons_of_neg (by simp), ih]
      simp only [sumR, h0]; grind
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      simp only [sumR, ih]

theorem val_terms (h0 : M 0 = 0) (h1 : M 1 = 1) {f : Form} {rs : List Nat} (h : f.terms? = some rs) :
    f.val M = kap f.k + sumR M rs := by
  unfold Form.terms? at h
  split at h
  · rename_i hc
    cases h
    rw [sumR_filter h0]
    simp only [Form.val, hc, h1, sumR]
    grind
  · cases h

theorem val_reg? (h0 : M 0 = 0) (h1 : M 1 = 1) {f : Form} {r : Nat} (h : f.reg? = some r) : f.val M = M r := by
  unfold Form.reg? at h
  split at h
  · cases h
  · rename_i hk
    have hk : f.k = false := by simpa using hk
    split at h
    · rename_i ht; cases h
      rw [val_terms h0 h1 ht, hk, h0]; simp only [kap, sumR, Bool.false_eq_true, ↓reduceIte]; grind
    · rename_i ht; cases h
      rw [val_terms h0 h1 ht, hk]; simp only [kap, sumR, Bool.false_eq_true, ↓reduceIte]; grind
    · cases h

/-- Every gate emitted so far holds. -/
def Good (M : Nat → F.E) (st : LSt) : Prop := ∀ p ∈ st.out, p.2.Holds M p.1

theorem emit_sound (g : Gate) (hz : g.z = false) (st : LSt) (h : Good M (place g st).2) :
    Good M st ∧ M (place g st).1 = g.val M := by
  unfold place at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i r hr
    refine ⟨h, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨i, _, ⟨r', g'⟩, hi, hg⟩ := hr
    split at hg
    · rename_i hgg
      cases hg; subst hgg
      have := h _ (Array.mem_of_getElem? hi)
      unfold Gate.Holds at this
      dsimp only at this
      rw [hz] at this
      exact this.symm
    · cases hg
  · have hn := h (st.next, g) (by simp)
    refine ⟨fun p hp => h p (by simp [hp]), ?_⟩
    simp only [Gate.Holds, hz, Bool.false_eq_true, ↓reduceIte] at hn
    exact hn.symm

theorem toGate_z (f : Form) (st : LSt) : (toGate f st).1.z = false := by
  unfold toGate; repeat' split
  all_goals rfl

theorem toGate_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (f : Form) (st : LSt) (h : Good M (toGate f st).2) :
    Good M st ∧ (toGate f st).1.val M = f.val M := by
  by_cases c1 : f.c = 1
  · rw [toGate, ite_eq_left c1] at h ⊢
    refine ⟨h, ?_⟩
    simp only [Gate.val, Form.val, c1, h1, Bool.false_eq_true, ↓reduceIte]; grind
  by_cases c2 : f.d = 0
  · rw [toGate, ite_eq_right c1, ite_eq_left c2] at h ⊢
    refine ⟨h, ?_⟩
    simp only [Gate.val, Form.val, c2, h0, Bool.false_eq_true, ↓reduceIte]; grind
  by_cases c3 : f.b = 0
  · rw [toGate, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3] at h ⊢
    refine ⟨h, ?_⟩
    simp only [Gate.val, Form.val, c3, h0, Bool.false_eq_true, ↓reduceIte]; grind
  · rw [toGate, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3] at h ⊢
    dsimp only at h ⊢
    obtain ⟨g, e⟩ := emit_sound _ rfl _ h
    refine ⟨g, ?_⟩
    simp only [Gate.val, h0, Bool.false_eq_true, ↓reduceIte] at e
    simp only [Gate.val, Form.val, e, Bool.false_eq_true, ↓reduceIte, kap]; grind

theorem toReg_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (f : Form) (st : LSt) (h : Good M (toReg f st).2) :
    Good M st ∧ M (toReg f st).1 = f.val M := by
  unfold toReg at h ⊢
  split at h
  · rename_i r hr
    exact ⟨h, (val_reg? h0 h1 hr).symm⟩
  · dsimp only at h ⊢
    obtain ⟨g, e⟩ := emit_sound _ (toGate_z f st) _ h
    obtain ⟨g', e'⟩ := toGate_sound h0 h1 f st g
    exact ⟨g', e.trans e'⟩

theorem checkZero_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (f : Form) (st : LSt) (h : Good M (checkZero f st)) :
    Good M st ∧ f.val M = 0 := by
  unfold checkZero at h
  dsimp only at h
  have hz := h ((toGate f st).2.next, { (toGate f st).1 with z := true }) (by simp)
  obtain ⟨g, e⟩ := toGate_sound h0 h1 f st fun p hp => h p (by simp [hp])
  refine ⟨g, ?_⟩
  simp only [Gate.Holds, ↓reduceIte, h0] at hz
  rw [← e]; exact hz

theorem ofSum_sound (h0 : M 0 = 0) (h1 : M 1 = 1) : ∀ (fuel : Nat) (k : Bool) (rs : List Nat) (st : LSt) (p : Form × LSt),
    ofSum fuel k rs st = some p → Good M p.2 → Good M st ∧ p.1.val M = kap k + sumR M rs := by
  intro fuel
  induction fuel with
  | zero =>
    intro k rs st p h hg
    unfold ofSum at h
    split at h <;> first
      | (cases h; refine ⟨hg, ?_⟩; rw [val_lin h1]; simp only [sumR, h0]; grind)
      | cases h
      | simp_all
  | succ n ih =>
    intro k rs st p h hg
    unfold ofSum at h
    split at h <;> first
      | (cases h; refine ⟨hg, ?_⟩; rw [val_lin h1]; simp only [sumR, h0]; grind)
      | cases h
      | skip
    rename_i m a b d rest _ hn
    cases hn
    obtain ⟨g1, e1⟩ := ih _ _ _ _ (show ofSum n _ ((toReg (lin false a b d) _).1 :: rest) (toReg (lin false a b d) _).2 = some p from h) hg
    obtain ⟨g2, e2⟩ := toReg_sound h0 h1 _ _ g1
    refine ⟨g2, ?_⟩
    rw [val_lin h1] at e2
    rw [e1]
    simp only [sumR, e2, kap, Bool.false_eq_true, ↓reduceIte]
    grind

theorem kap_xor (a b : Bool) : (kap (a ^^ b) : F.E) = kap a + kap b := by
  have := two (1 : F.E)
  cases a <;> cases b <;> simp only [kap, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] <;> grind

theorem val_d (f : Form) (r : Nat) (h0 : M 0 = 0) (hd : f.d = 0) : ({ f with d := r } : Form).val M = f.val M + M r := by
  simp only [Form.val, hd, h0]; grind

theorem addForm_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (x y : Form) (st : LSt) (p : Form × LSt) (h : addForm x y st = some p)
    (hg : Good M p.2) : Good M st ∧ p.1.val M = x.val M + y.val M := by
  have side : ∀ (x y : Form) (p : Form × LSt), (if y = reg 0 then some (x, st) else
      let (r, st) := toReg y st
      if x.d = 0 then some ({ x with d := r }, st) else
        let (q, st) := toReg x st
        some (lin false q r 0, st)) = some p → Good M p.2 → Good M st ∧ p.1.val M = x.val M + y.val M := by
    intro x y p h hg
    split at h
    · rename_i hy
      cases h
      refine ⟨hg, ?_⟩
      rw [hy, val_reg h0 h1, h0]; grind
    · dsimp only at h
      split at h
      · rename_i hd
        cases h
        obtain ⟨g1, e1⟩ := toReg_sound h0 h1 _ _ hg
        exact ⟨g1, by rw [val_d _ _ h0 hd, e1]⟩
      · cases h
        obtain ⟨g1, e1⟩ := toReg_sound h0 h1 _ _ hg
        obtain ⟨g2, e2⟩ := toReg_sound h0 h1 _ _ g1
        refine ⟨g2, ?_⟩
        rw [val_lin h1, e1, e2, h0]
        simp only [kap, Bool.false_eq_true, ↓reduceIte]; grind
  unfold addForm at h
  split at h
  · rename_i xs ys hx hy
    obtain ⟨g1, e1⟩ := ofSum_sound h0 h1 _ _ _ _ _ h hg
    refine ⟨g1, ?_⟩
    rw [e1, sumR_append, kap_xor, val_terms h0 h1 hx, val_terms h0 h1 hy]; grind
  · exact side x y p h hg
  · obtain ⟨g, e⟩ := side y x p h hg
    exact ⟨g, by rw [e]; grind⟩

theorem toFactor_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (f : Form) (st : LSt) (h : Good M (toFactor f st).2) :
    Good M st ∧ kap (toFactor f st).1.1 + M (toFactor f st).1.2.1 + M (toFactor f st).1.2.2 = f.val M := by
  by_cases hc : f.c = 1 ∧ f.d = 0
  · rw [toFactor, ite_eq_left hc] at h ⊢
    refine ⟨h, ?_⟩
    simp only [Form.val, hc.1, hc.2, h0, h1]; grind
  · rw [toFactor, ite_eq_right hc] at h ⊢
    dsimp only at h ⊢
    obtain ⟨g, e⟩ := toReg_sound h0 h1 _ _ h
    refine ⟨g, ?_⟩
    rw [e, h0]; simp only [kap, Bool.false_eq_true, ↓reduceIte]; grind

theorem mulForm_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (x y : Form) (st : LSt) (h : Good M (mulForm x y st).2) :
    Good M st ∧ (mulForm x y st).1.val M = x.val M * y.val M := by
  have hz : (reg 0).val M = 0 := by rw [val_reg h0 h1, h0]
  have ho : (lin true 0 0 0).val M = 1 := by rw [val_lin h1, h0]; simp only [kap, ↓reduceIte]; grind
  have main : ∀ x y : Form, Good M (toFactor x (toReg y st).2).2 →
      Good M st ∧ (kap (toFactor x (toReg y st).2).1.1 + M (toFactor x (toReg y st).2).1.2.1 + M (toFactor x (toReg y st).2).1.2.2) *
        M (toReg y st).1 = x.val M * y.val M := by
    intro x y h
    obtain ⟨g1, e1⟩ := toFactor_sound h0 h1 _ _ h
    obtain ⟨g2, e2⟩ := toReg_sound h0 h1 _ _ g1
    exact ⟨g2, by rw [e1, e2]⟩
  have pick : ∀ (q : Form × Form), (q = (x, y) ∨ q = (y, x)) → Good M (toFactor q.1 (toReg q.2 st).2).2 →
      Good M st ∧ (Form.mk (toFactor q.1 (toReg q.2 st).2).1.1 (toFactor q.1 (toReg q.2 st).2).1.2.1
        (toFactor q.1 (toReg q.2 st).2).1.2.2 (toReg q.2 st).1 0).val M = x.val M * y.val M := by
    intro q hq h
    obtain ⟨g, e⟩ := main _ _ h
    refine ⟨g, ?_⟩
    have e' : Form.val M (Form.mk (toFactor q.1 (toReg q.2 st).2).1.1 (toFactor q.1 (toReg q.2 st).2).1.2.1
        (toFactor q.1 (toReg q.2 st).2).1.2.2 (toReg q.2 st).1 0) = q.1.val M * q.2.val M + M 0 := by rw [← e]; rfl
    rw [e', h0]
    have comm : ∀ a b : F.E, b * a + 0 = a * b := fun a b => by grind
    have triv : ∀ a : F.E, a + 0 = a := fun a => by grind
    rcases hq with rfl | rfl
    · exact triv _
    · exact comm _ _
  by_cases c0 : x = reg 0 ∨ y = reg 0
  · rw [mulForm, ite_eq_left c0] at h ⊢
    refine ⟨h, ?_⟩
    have z1 : ∀ a : F.E, 0 = 0 * a := fun a => by grind
    have z2 : ∀ a : F.E, 0 = a * 0 := fun a => by grind
    rcases c0 with hc | hc <;> rw [hc, hz]
    · exact z1 _
    · exact z2 _
  by_cases c1 : x = lin true 0 0 0
  · rw [mulForm, ite_eq_right c0, ite_eq_left c1] at h ⊢
    exact ⟨h, by rw [c1, ho]; grind⟩
  by_cases c2 : y = lin true 0 0 0
  · rw [mulForm, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2] at h ⊢
    exact ⟨h, by rw [c2, ho]; grind⟩
  rw [mulForm, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2] at h ⊢
  refine pick _ ?_ h
  repeat' split
  all_goals simp

theorem settle_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (u : Nat) (f : Form) (st : LSt) (h : Good M (settle u f st).2) :
    Good M st ∧ (settle u f st).1.val M = f.val M := by
  by_cases hc : 1 < u ∧ (f.terms?.all (2 < ·.length)) = true
  · rw [settle, ite_eq_left hc] at h ⊢
    obtain ⟨g, e⟩ := toReg_sound h0 h1 _ _ h
    exact ⟨g, by rw [val_reg h0 h1, e]⟩
  · rw [settle, ite_eq_right hc] at h ⊢
    exact ⟨h, rfl⟩

theorem constForm_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (ls : Loads F) (hls : ∀ l r, ls.find l = some r → ∀ c, l = .const c → M r = c)
    (c : F.E) (f : Form) (h : constForm ls c = some f) : f.val M = c := by
  unfold constForm at h
  split at h
  · rename_i hc; cases h; rw [val_reg h0 h1, h0, hc]
  split at h
  · rename_i hc; cases h; rw [val_lin h1, h0, hc]; simp only [kap, ↓reduceIte]; grind
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [val_reg h0 h1, hls _ _ hr _ rfl]

theorem addTerm_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (ls : Loads F)
    (hls : ∀ l r, ls.find l = some r → ∀ c, l = .const c → M r = c) (env : Array Form) (p q : Form × LSt) (t : Nat × F.E)
    (h : addTerm ls env p t = some q) (hg : Good M q.2) :
    Good M p.2 ∧ q.1.val M = p.1.val M + t.2 * (env.getD t.1 (reg 0)).val M := by
  unfold addTerm at h
  dsimp only at h
  split at h
  · rename_i hc; cases h; exact ⟨hg, by rw [hc]; grind⟩
  split at h
  · rename_i hc
    obtain ⟨g, e⟩ := addForm_sound h0 h1 _ _ _ _ h hg
    exact ⟨g, by rw [e, hc]; grind⟩
  · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, e⟩ := addForm_sound h0 h1 _ _ _ _ h hg
    obtain ⟨g', e'⟩ := mulForm_sound h0 h1 _ _ _ g
    exact ⟨g', by rw [e, e', constForm_sound h0 h1 ls hls _ _ hk]; grind⟩

theorem terms_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (ls : Loads F)
    (hls : ∀ l r, ls.find l = some r → ∀ c, l = .const c → M r = c) (env : Array Form) (x : Nat → F.E)
    (hx : ∀ i, (env.getD i (reg 0)).val M = x i) : ∀ (ts : List (Nat × F.E)) (p q : Form × LSt),
      ts.foldlM (addTerm ls env) p = some q → Good M q.2 →
        Good M p.2 ∧ q.1.val M = ts.foldl (fun acc t => acc + t.2 * x t.1) (p.1.val M)
  | [], p, q, h, hg => by cases h; exact ⟨hg, rfl⟩
  | t :: ts, p, q, h, hg => by
    rw [List.foldlM_cons] at h
    obtain ⟨p1, h1', h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, e⟩ := terms_sound h0 h1 ls hls env x hx ts p1 q h2 hg
    obtain ⟨g', e'⟩ := addTerm_sound h0 h1 ls hls env p p1 t h1' g
    exact ⟨g', by rw [e, e', hx, List.foldl_cons]⟩

/-- The forms are of the program's values. -/
def Inv (M : Nat → F.E) (w : Low) (v : VSt F) : Prop :=
  w.env.size = v.regs.length ∧ ∀ i, (w.env.getD i (reg 0)).val M = v.x i

theorem Inv.push {w : Low} {v : VSt F} (h : Inv M w v) (f : Form) (x : F.E) (hf : f.val M = x)
    (st : LSt) (ws : Array (Nat × Nat × BitVec 64)) (ok : Bool) :
    Inv M { env := w.env.push f, st, words := ws } { regs := v.regs ++ [x], ok } := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  have := h.2 i
  simp only [VSt.x, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] at this ⊢
  rw [Array.getElem?_push, h.1]
  by_cases hi : i = v.regs.length
  · subst hi; simp [hf]
  · rw [ite_eq_right hi]
    by_cases hl : i < v.regs.length
    · rw [List.getElem?_append_left hl]; exact this
    · rw [List.getElem?_eq_none (by simp; omega)]
      rw [List.getElem?_eq_none (by omega)] at this
      exact this

theorem value_sound (h0 : M 0 = 0) (h1 : M 1 = 1) {w : Low} {v : VSt F} (u : Array Nat) (p : Form × LSt) (x : F.E)
    (hg : Good M (w.value u p).st) :
    Good M p.2 ∧ (w.value u p).words = w.words ∧
      (p.1.val M = x → Inv M w v → Inv M (w.value u p) { v with regs := v.regs ++ [x] }) := by
  unfold Low.value at hg ⊢
  dsimp only at hg ⊢
  obtain ⟨g, e⟩ := settle_sound h0 h1 _ _ _ hg
  exact ⟨g, rfl, fun hp h => h.push _ _ (e.trans hp) _ _ _⟩

variable {S : Streams}

theorem lowerOp_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (ls : Loads F) (hls : ∀ l r, ls.find l = some r → M r = l.val S)
    (u : Array Nat) (op : VOp F) (w w' : Low) (h : lowerOp ls u w op = some w') (hg : Good M w'.st)
    (hw : ∀ t ∈ w'.words, S t.1 t.2.1 = t.2.2) :
    Good M w.st ∧ (∀ t ∈ w.words, S t.1 t.2.1 = t.2.2) ∧
      ∀ v : VSt F, Inv M w v → Inv M w' (vstep S v op) ∧ (vstep S v op).ok = v.ok := by
  have hls' : ∀ l r, ls.find l = some r → ∀ c, l = .const c → M r = c := fun l r hr c hc => by
    rw [hls l r hr, hc]; rfl
  cases op with
  | input s off =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hg, hw, fun v hv => ⟨hv.push _ _ (by rw [val_reg h0 h1, hls _ _ hr]; rfl) _ _ _, rfl⟩⟩
  | const c =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hg, hw, fun v hv => ⟨hv.push _ _ (constForm_sound h0 h1 ls hls' c f hf) _ _ _, rfl⟩⟩
  | lin c ts =>
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have gp := (value_sound (v := ⟨[], true⟩) h0 h1 u p 0 hg).1
    refine ⟨(terms_sound h0 h1 ls hls' w.env (fun i => (w.env.getD i (reg 0)).val M) (fun _ => rfl) ts _ _ hp gp).1, ?_, fun v hv => ⟨?_, rfl⟩⟩
    · rw [(value_sound (v := ⟨[], true⟩) h0 h1 u p 0 hg).2.1] at hw; exact hw
    · refine (value_sound h0 h1 u p _ hg).2.2 ?_ hv
      rw [(terms_sound h0 h1 ls hls' w.env v.x hv.2 ts _ _ hp gp).2, constForm_sound h0 h1 ls hls' c f hf]
  | mul a b =>
    cases h
    have V := fun (v : VSt F) (x : F.E) => value_sound (v := v) h0 h1 u (mulForm (w.env.getD a (reg 0)) (w.env.getD b (reg 0)) w.st) x hg
    obtain ⟨g, e⟩ := mulForm_sound h0 h1 _ _ _ (V ⟨[], true⟩ 0).1
    refine ⟨g, by rw [(V ⟨[], true⟩ 0).2.1] at hw; exact hw, fun v hv => ⟨(V v _).2.2 ?_ hv, rfl⟩⟩
    rw [e, hv.2, hv.2]
  | zero a =>
    cases h
    obtain ⟨g, e⟩ := checkZero_sound h0 h1 _ _ hg
    refine ⟨g, hw, fun v hv => ⟨⟨hv.1, hv.2⟩, ?_⟩⟩
    show (v.ok && decide (v.x a = 0)) = v.ok
    rw [← hv.2, e]; simp
  | word s off x =>
    cases h
    refine ⟨hg, fun t ht => hw t (by simp [ht]), fun v hv => ⟨⟨hv.1, hv.2⟩, ?_⟩⟩
    have := hw (s, off, x) (by simp)
    show (v.ok && decide (S s off = x)) = v.ok
    rw [this]; simp

theorem fold_sound (h0 : M 0 = 0) (h1 : M 1 = 1) (ls : Loads F) (hls : ∀ l r, ls.find l = some r → M r = l.val S)
    (u : Array Nat) : ∀ (prog : List (VOp F)) (w w' : Low), prog.foldlM (lowerOp ls u) w = some w' → Good M w'.st →
      (∀ t ∈ w'.words, S t.1 t.2.1 = t.2.2) → Good M w.st ∧ (∀ t ∈ w.words, S t.1 t.2.1 = t.2.2) ∧
        ∀ v : VSt F, Inv M w v → (prog.foldl (vstep S) v).ok = v.ok
  | [], w, w', h, hg, hw => by cases h; exact ⟨hg, hw, fun _ _ => rfl⟩
  | op :: prog, w, w', h, hg, hw => by
    rw [List.foldlM_cons] at h
    obtain ⟨w1, h1', h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hw1, hi⟩ := fold_sound h0 h1 ls hls u prog w1 w' h2 hg hw
    obtain ⟨g', hw', hi'⟩ := lowerOp_sound h0 h1 ls hls u op w w1 h1' g hw1
    refine ⟨g', hw', fun v hv => ?_⟩
    obtain ⟨a, b⟩ := hi' v hv
    rw [List.foldl_cons, hi _ a, b]

theorem gatesHold_append (M : Nat → F.E) : ∀ (xs ys : List Gate) (r : Nat), GatesHold M r (xs ++ ys) → GatesHold M r xs
  | [], _, _, _ => trivial
  | _ :: xs, ys, _, h => ⟨h.1, gatesHold_append M xs ys _ h.2⟩

theorem holds_of_number (M : Nat → F.E) : ∀ (gs : List Gate) (r : Nat), GatesHold M r gs → ∀ p ∈ number r gs, p.2.Holds M p.1
  | [], _, _, _, hp => nomatch hp
  | g :: gs, r, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact holds_of_number M gs _ h.2 p hp

/-- **The rows of a program say what the program checks**: with any register file `M`, streams `S` of which every row of
`lower per prog` holds are streams `prog` accepts. -/
theorem lower_sound (per : Nat) (prog : List (VOp F)) (s : Seg F) (h : lower per prog = some s) (hs : s.Holds S M) :
    accepts prog S := by
  unfold lower at h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨c0, c1, hn⟩ := hc
    cases h
    obtain ⟨hl, hg, hword⟩ := hs
    have h0 : M 0 = 0 := hl 0 _ c0
    have h1 : M 1 = 1 := hl 1 _ c1
    refine (fold_sound h0 h1 (needs prog) (fun l r hr => ?_) (usesOf prog) prog _ w hw (fun p hp => ?_) ?_).2.2 ⟨[], true⟩ ⟨rfl, fun i => ?_⟩
    · unfold Loads.find at hr
      obtain ⟨i, _, hr⟩ := Option.bind_eq_some_iff.mp hr
      split at hr
      · rename_i hi
        have hir : i = r := by injection hr
        subst hir
        refine hl i l ?_
        have hlt : i < (needs prog).loads.toList.length := by
          have := (Array.getElem?_eq_some_iff.mp hi).1; simpa using this
        rw [List.getElem?_append_left hlt]; simpa using hi
      · cases hr
    · refine holds_of_number M _ _ (gatesHold_append M _ _ _ hg) p ?_
      rw [hn]; simpa using hp
    · intro t ht; exact hword t (by simpa using ht)
    · show (Array.getD #[] i (reg 0)).val M = _
      have : (Array.getD (#[] : Array Form) i (reg 0)) = reg 0 := by simp
      rw [this, val_reg h0 h1, h0]; simp [VSt.x]
  · cases h

end Sound

#assert_std_axioms lower_sound

end PanZk.Zkvm.TransparentMachine
