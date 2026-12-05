import PanZk.Pancake.Crep

/-! # The compiled fragment of crepLang and its unrolled semantics

`FExp`/`FStmt` are the crepLang programs the compiler accepts: word arithmetic, comparisons,
constant shifts, loads and stores in a fixed block of word cells, assignment, sequencing,
conditionals, and `while` loops annotated with an unrolling bound. `toCrep` erases the bound, so
the source semantics is `Crep.evaluate` on the image.

`mexec` is the same computation in the shape of a circuit: every statement is executed under an
enable bit, both branches of a conditional are run, a loop is unrolled `bound` times, and a
single flag `ok` records that no enabled step failed, timed out, or needed more iterations than
its bound. -/

namespace PanZk.Compile

open PanZk.Pancake

set_option autoImplicit false

inductive FExp where
  | const (w : Word)
  | var (i : Nat)
  | load (addr : FExp)
  | op (o : Binop) (a b : FExp)
  | mul (a b : FExp)
  | cmp (c : Cmp) (a b : FExp)
  | shift (s : Shift) (a : FExp) (n : Nat)
  deriving Repr

inductive FStmt where
  | skip
  | assign (i : Nat) (e : FExp)
  | store (addr val : FExp)
  | seq (a b : FStmt)
  | ite (c : FExp) (t e : FStmt)
  | while (bound : Nat) (c : FExp) (body : FStmt)
  deriving Repr

def FExp.toCrep : FExp → Crep.Exp
  | .const w => .Const w
  | .var i => .Var i
  | .load a => .Load a.toCrep
  | .op o a b => .Op o [a.toCrep, b.toCrep]
  | .mul a b => .CrepopMul [a.toCrep, b.toCrep]
  | .cmp c a b => .Cmp c a.toCrep b.toCrep
  | .shift s a n => .Shift s a.toCrep n

def FStmt.toCrep : FStmt → Crep.Prog
  | .skip => .Skip
  | .assign i e => .Assign i e.toCrep
  | .store a v => .Store a.toCrep v.toCrep
  | .seq a b => .Seq a.toCrep b.toCrep
  | .ite c t e => .If c.toCrep t.toCrep e.toCrep
  | .while _ c b => .While c.toCrep b.toCrep

/-- `nvars` declared local variables `0 .. nvars - 1`, and `ncells` word cells at the addresses
`base, base + 8, …`. -/
structure Layout where
  nvars : Nat
  ncells : Nat
  base : Word
  deriving Repr

def FExp.WF (L : Layout) : FExp → Prop
  | .const _ => True
  | .var i => i < L.nvars
  | .load a => a.WF L
  | .op _ a b | .mul a b | .cmp _ a b => a.WF L ∧ b.WF L
  | .shift _ a n => n < 64 ∧ a.WF L

def FStmt.WF (L : Layout) : FStmt → Prop
  | .skip => True
  | .assign i e => i < L.nvars ∧ e.WF L
  | .store a v => a.WF L ∧ v.WF L
  | .seq a b => a.WF L ∧ b.WF L
  | .ite c t e => c.WF L ∧ t.WF L ∧ e.WF L
  | .while _ c b => c.WF L ∧ b.WF L

/-- Every loop bound is at least `k`. A loop entered with clock at most `k` then never needs
more iterations than its bound. -/
def FStmt.Fits (k : Nat) : FStmt → Prop
  | .skip | .assign _ _ | .store _ _ => True
  | .seq a b => a.Fits k ∧ b.Fits k
  | .ite _ t e => t.Fits k ∧ e.Fits k
  | .while n _ b => k ≤ n ∧ b.Fits k

/-- The state of the unrolled semantics: variable and cell contents, the clock as a word, and
the flag `ok`. -/
structure MSt where
  vars : List Word
  mem : List Word
  clock : Word
  ok : Bool
  deriving Repr

def MSt.Shaped (L : Layout) (s : MSt) : Prop :=
  s.vars.length = L.nvars ∧ s.mem.length = L.ncells

def binopW : Binop → Word → Word → Word
  | .Add, a, b => a + b
  | .Sub, a, b => a - b
  | .And, a, b => a &&& b
  | .Or, a, b => a ||| b
  | .Xor, a, b => a ^^^ b

def shiftW : Shift → Word → Nat → Word
  | .Lsl, v, n => v <<< n
  | .Lsr, v, n => v >>> n
  | .Asr, v, n => v.sshiftRight n
  | .Ror, v, n => v.rotateRight n

/-- Read the cell at address `a` from cells laid out from address `b`: the first cell whose
address is `a`, and whether there is one. -/
def selLoad : List Word → Word → Word → Word × Bool
  | [], _, _ => (0, false)
  | m :: ms, b, a => if a == b then (m, true) else selLoad ms (b + 8) a

/-- Write `v` to the first cell whose address is `a`, when `en`. -/
def selStore (en : Bool) : List Word → Word → Word → Word → List Word
  | [], _, _, _ => []
  | m :: ms, b, a, v =>
    (if en && a == b then v else m) :: selStore (en && !(a == b)) ms (b + 8) a v

/-- The value of an expression and whether it is defined (every load hit a cell). -/
def FExp.eval (L : Layout) (s : MSt) : FExp → Word × Bool
  | .const w => (w, true)
  | .var i => (s.vars.getD i 0, true)
  | .load a =>
    let r := a.eval L s
    let c := selLoad s.mem L.base r.1
    (c.1, r.2 && c.2)
  | .op o a b =>
    let ra := a.eval L s
    let rb := b.eval L s
    (binopW o ra.1 rb.1, ra.2 && rb.2)
  | .mul a b =>
    let ra := a.eval L s
    let rb := b.eval L s
    (ra.1 * rb.1, ra.2 && rb.2)
  | .cmp c a b =>
    let ra := a.eval L s
    let rb := b.eval L s
    (boolWord (wordCmp c ra.1 rb.1), ra.2 && rb.2)
  | .shift sh a n =>
    let ra := a.eval L s
    (shiftW sh ra.1 n, ra.2)

/-- A loop unrolled `n` times. Each copy tests the condition; when it is nonzero under `en` the
copy needs a nonzero clock, decrements it and runs the body. After the last copy the condition
must be zero. -/
def mloop (L : Layout) (c : FExp) (body : Bool → MSt → MSt) : Nat → Bool → MSt → MSt
  | 0, en, s =>
    let r := c.eval L s
    { s with ok := s.ok && (!en || (r.2 && r.1 == 0)) }
  | n + 1, en, s =>
    let r := c.eval L s
    let live := en && r.1 != 0
    let s1 : MSt :=
      { s with
        ok := s.ok && (!en || r.2) && (!live || s.clock != 0)
        clock := if live then s.clock - 1 else s.clock }
    mloop L c body n live (body live s1)

/-- The unrolled semantics of a statement under the enable bit `en`. -/
def mexec (L : Layout) : FStmt → Bool → MSt → MSt
  | .skip, _, s => s
  | .assign i e, en, s =>
    let r := e.eval L s
    { s with
      vars := if en then s.vars.set i r.1 else s.vars
      ok := s.ok && (!en || r.2) }
  | .store a v, en, s =>
    let ra := a.eval L s
    let rv := v.eval L s
    { s with
      mem := selStore en s.mem L.base ra.1 rv.1
      ok := s.ok && (!en || (ra.2 && rv.2 && (selLoad s.mem L.base ra.1).2)) }
  | .seq a b, en, s => mexec L b en (mexec L a en s)
  | .ite c t e, en, s =>
    let r := c.eval L s
    let nz := r.1 != 0
    let s0 : MSt := { s with ok := s.ok && (!en || r.2) }
    mexec L e (en && !nz) (mexec L t (en && nz) s0)
  | .while n c b, en, s => mloop L c (mexec L b) n en s

/-! ## The crepLang state of an `MSt` -/

def localsFrom : Nat → List Word → List (Nat × WordLab)
  | _, [] => []
  | i, v :: vs => (i, .Word v) :: localsFrom (i + 1) vs

def addrsFrom : Word → Nat → List Word
  | _, 0 => []
  | b, n + 1 => b :: addrsFrom (b + 8) n

def memFrom : Word → List Word → List (Word × WordLab)
  | _, [] => []
  | b, m :: ms => (b, .Word m) :: memFrom (b + 8) ms

/-- The crepLang state holding `s`: variable `i` is declared with `s.vars[i]`, the memory is the
cells from `base`, and every other field is taken from `amb`. -/
def MSt.toCrep (amb : CrepState) (base : Word) (s : MSt) : CrepState :=
  { amb with
    locals := localsFrom 0 s.vars
    memaddrs := addrsFrom base s.mem.length
    memory := memFrom base s.mem
    clock := s.clock.toNat }

end PanZk.Compile
