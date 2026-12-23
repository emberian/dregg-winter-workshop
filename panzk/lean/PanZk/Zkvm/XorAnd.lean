import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.XorAnd` — circuits of AND constraints with XOR operands over `GF(2)`

A *row* names a committed wire `out` and three XOR forms `A, B, C` over committed wires, each
with a constant bit:

    w(out) = A(w) · B(w) + C(w)        over GF(2)

An assignment `w` of bits to wires satisfies a circuit when every row holds (`Sat`). This is
R1CS over `GF(2)` with one fresh wire per constraint: XOR, rotation, shift and copying cost
nothing (they are forms), and an AND costs one row. The coprocessor that checks it
(`crates/panzk-xorand`) runs one zero-check over the rows and one sumcheck over the table that
reduces the three forms to one claim on the committed bits.

This file is the generic part:

* `Lin`, `Row`, `Sat`: the relation the coprocessor checks.
* `B`: a builder (`StateM`) that allocates wires and appends rows, and `Sound`, a program logic
  for it: `Sound act P` says that on every state, if the rows of the final state hold under `w`
  then `P w` holds of the result. `Sound.bind` composes it.
* Words: `Word = Vector Lin 32` (bit `i` is the coefficient of `2^i`), `Denotes w x v` (the
  forms of `x` evaluate to the bits of `v : UInt32`), and the gadgets with their soundness:
  `xorW`, `rotrW`, `shrW`, `constW` (forms only), `andW` (32 rows), `addW` (32 rows, a carry
  chain in which the carries are not committed: `cin_i = x_i + y_i + z_i`).

The circuits built here are what `panzk-xorand-emit sha256` prints. -/

namespace PanZk.Zkvm.XorAnd

set_option autoImplicit false

/-- An XOR form: a constant bit plus a list of wires. A wire listed twice cancels. -/
structure Lin where
  c : Bool
  ws : List Nat
  deriving DecidableEq, Repr, Inhabited

def Lin.val (w : Nat → Bool) (l : Lin) : Bool := l.ws.foldr (fun i acc => w i ^^ acc) l.c

def Lin.wire (i : Nat) : Lin := ⟨false, [i]⟩
def Lin.const (b : Bool) : Lin := ⟨b, []⟩
def Lin.add (l m : Lin) : Lin := ⟨l.c ^^ m.c, l.ws ++ m.ws⟩

theorem foldr_xor (w : Nat → Bool) (ws : List Nat) (c : Bool) :
    ws.foldr (fun i acc => w i ^^ acc) c = (ws.foldr (fun i acc => w i ^^ acc) false ^^ c) := by
  induction ws with
  | nil => simp
  | cons i ws ih => simp only [List.foldr_cons, ih, Bool.xor_assoc]

@[simp] theorem Lin.val_wire (w : Nat → Bool) (i : Nat) : (Lin.wire i).val w = w i := by
  simp [Lin.wire, Lin.val]

@[simp] theorem Lin.val_const (w : Nat → Bool) (b : Bool) : (Lin.const b).val w = b := by
  simp [Lin.const, Lin.val]

@[simp] theorem Lin.val_add (w : Nat → Bool) (l m : Lin) : (l.add m).val w = (l.val w ^^ m.val w) := by
  simp only [Lin.add, Lin.val, List.foldr_append]
  rw [foldr_xor w l.ws (List.foldr _ _ m.ws), foldr_xor w m.ws (l.c ^^ m.c), foldr_xor w l.ws l.c,
    foldr_xor w m.ws m.c]
  generalize List.foldr (fun i acc => w i ^^ acc) false l.ws = p
  generalize List.foldr (fun i acc => w i ^^ acc) false m.ws = q
  cases p <;> cases q <;> cases l.c <;> cases m.c <;> rfl

/-- One constraint: `w(out) = A(w) · B(w) + C(w)`. -/
structure Row where
  out : Nat
  a : Lin
  b : Lin
  c : Lin
  deriving DecidableEq, Repr

def Row.Holds (w : Nat → Bool) (r : Row) : Prop := w r.out = ((r.a.val w && r.b.val w) ^^ r.c.val w)

/-- A circuit: `inputs` input wires `0 .. inputs - 1`, its rows, and its output forms. -/
structure Circuit where
  inputs : Nat
  rows : List Row
  outputs : List Lin
  deriving Repr

/-- The relation the coprocessor checks: every row holds. -/
def Sat (C : Circuit) (w : Nat → Bool) : Prop := ∀ r ∈ C.rows, r.Holds w

/-! ## The builder

`B α` allocates wires from a counter and appends rows; `bind` concatenates the rows of its two
halves, so a later action can never drop an earlier row. -/

structure Out (α : Type) where
  val : α
  next : Nat
  rows : List Row

structure B (α : Type) where
  run : Nat → Out α

instance : Monad B where
  pure a := ⟨fun n => ⟨a, n, []⟩⟩
  bind m f := ⟨fun n =>
    let o := m.run n
    let o' := (f o.val).run o.next
    ⟨o'.val, o'.next, o.rows ++ o'.rows⟩⟩

@[simp] theorem pure_run {α : Type} (a : α) (n : Nat) : (pure a : B α).run n = ⟨a, n, []⟩ := rfl

theorem bind_run {α β : Type} (m : B α) (f : α → B β) (n : Nat) :
    (m >>= f).run n = ⟨((f (m.run n).val).run (m.run n).next).val, ((f (m.run n).val).run (m.run n).next).next,
      (m.run n).rows ++ ((f (m.run n).val).run (m.run n).next).rows⟩ := rfl

/-- Append the row `out = A B + C` for a fresh wire `out` and return `out` as a form. -/
def emit (a b c : Lin) : B Lin := ⟨fun n => ⟨Lin.wire n, n + 1, [⟨n, a, b, c⟩]⟩⟩

/-- If the rows `act` appends hold under `w`, then `P w` holds of its result. -/
def Sound {α : Type} (act : B α) (P : (Nat → Bool) → α → Prop) : Prop :=
  ∀ n w, (∀ r ∈ (act.run n).rows, r.Holds w) → P w (act.run n).val

theorem Sound.pure {α : Type} (a : α) {P : (Nat → Bool) → α → Prop} (h : ∀ w, P w a) :
    Sound (pure a : B α) P := fun _ w _ => h w

theorem Sound.bind {α β : Type} {m : B α} {f : α → B β} {P : (Nat → Bool) → α → Prop}
    {Q : (Nat → Bool) → β → Prop} (hm : Sound m P)
    (hf : ∀ a, Sound (f a) fun w b => P w a → Q w b) : Sound (m >>= f) Q := by
  intro n w hall
  rw [bind_run] at hall ⊢
  have hP := hm n w fun r hr => hall r (List.mem_append_left _ hr)
  exact hf _ _ w (fun r hr => hall r (List.mem_append_right _ hr)) hP

theorem Sound.mono {α : Type} {m : B α} {P Q : (Nat → Bool) → α → Prop} (hm : Sound m P)
    (h : ∀ w a, P w a → Q w a) : Sound m Q := fun n w hall => h _ _ (hm n w hall)

theorem Sound.emit (a b c : Lin) :
    Sound (emit a b c) fun w o => o.val w = ((a.val w && b.val w) ^^ c.val w) := by
  intro n w hall
  have := hall ⟨n, a, b, c⟩ (List.mem_singleton_self _)
  show (Lin.wire n).val w = _
  simpa [Row.Holds] using this

/-- The circuit of `act` run from `inputs`, with output forms `outs` of its result. -/
def circuit {α : Type} (inputs : Nat) (act : B α) (outs : α → List Lin) : Circuit :=
  let o := act.run inputs
  ⟨inputs, o.rows, outs o.val⟩

/-- A satisfying assignment of the circuit of `act` satisfies the rows `act` appends. -/
theorem Sound.circuit {α : Type} {act : B α} {P : (Nat → Bool) → α → Prop} (h : Sound act P)
    (inputs : Nat) (outs : α → List Lin) (w : Nat → Bool) (hsat : Sat (circuit inputs act outs) w) :
    P w (act.run inputs).val := h inputs w hsat

/-! ## Words -/

/-- A 32-bit word of forms; entry `i` is bit `i` (least significant first). -/
abbrev Word := Vector Lin 32

/-- The forms of `x` evaluate to the bits of `v`. -/
def Denotes (w : Nat → Bool) (x : Word) (v : UInt32) : Prop :=
  ∀ (i : Nat) (h : i < 32), x[i].val w = v.toBitVec.getLsbD i

def xorW (x y : Word) : Word := Vector.ofFn fun i => x[i].add y[i]

theorem Denotes.xor {w : Nat → Bool} {x y : Word} {u v : UInt32} (hx : Denotes w x u)
    (hy : Denotes w y v) : Denotes w (xorW x y) (u ^^^ v) := by
  intro i h
  simp [xorW, hx i h, hy i h]

def constW (k : UInt32) : Word := Vector.ofFn fun i => Lin.const (k.toBitVec.getLsbD i)

theorem Denotes.const (w : Nat → Bool) (k : UInt32) : Denotes w (constW k) k := by
  intro i h
  simp [constW, BitVec.getLsbD_eq_getElem h]

/-- `x` rotated right by `r < 32`: bit `i` is bit `(i + r) % 32` of `x`. -/
def rotrW (x : Word) (r : Nat) : Word :=
  Vector.ofFn fun i => x[(i.val + r) % 32]'(Nat.mod_lt _ (by decide))

/-- `x` shifted right by `r`: bit `i` is bit `i + r`, or zero. -/
def shrW (x : Word) (r : Nat) : Word :=
  Vector.ofFn fun i => if h : i.val + r < 32 then x[i.val + r] else Lin.const false

/-- The word of input wires `base .. base + 31`. -/
def inputW (base : Nat) : Word := Vector.ofFn fun i => Lin.wire (base + i.val)

/-- A list of forms as a word (missing bits are zero). -/
def ofList (l : List Lin) : Word := Vector.ofFn fun i => l.getD i.val (Lin.const false)

@[simp] theorem ofList_get (l : List Lin) (i : Nat) (h : i < 32) :
    (ofList l)[i] = l.getD i (Lin.const false) := by
  simp [ofList]

/-- One AND row per bit `i ∈ is`. -/
def andL (x y : Word) : List (Fin 32) → B (List Lin)
  | [] => pure []
  | i :: is => do
    let o ← emit x[i] y[i] (Lin.const false)
    let os ← andL x y is
    pure (o :: os)

theorem andL_sound (x y : Word) (is : List (Fin 32)) :
    Sound (andL x y is) fun w l => ∀ (k : Nat) (h : k < is.length),
      (l.getD k (Lin.const false)).val w = (x[is[k]].val w && y[is[k]].val w) := by
  induction is with
  | nil => exact Sound.pure _ fun _ k h => absurd h (by simp)
  | cons i is ih =>
    refine Sound.bind (Sound.emit _ _ _) fun o => Sound.bind ih fun os => Sound.pure _ ?_
    intro w hos ho k hk
    cases k with
    | zero => simpa using ho
    | succ k => simpa using hos k (by simpa using hk)

/-- `x AND y`, one row per bit. -/
def andW (x y : Word) : B Word := do
  let l ← andL x y (List.finRange 32)
  pure (ofList l)

theorem Denotes.and {x y : Word} {u v : UInt32} :
    Sound (andW x y) fun w z => Denotes w x u → Denotes w y v → Denotes w z (u &&& v) := by
  refine Sound.bind (andL_sound x y _) fun l => Sound.pure _ ?_
  intro w hl hx hy i hi
  rw [ofList_get _ _ hi, hl i (by simpa using hi)]
  have hx' := hx i hi
  have hy' := hy i hi
  simp only [List.getElem_finRange, Fin.getElem_fin, Fin.val_cast] at hx' hy' ⊢
  rw [hx', hy', UInt32.toBitVec_and, BitVec.getLsbD_and]

/-! ## Rotations and shifts -/

theorem Denotes.rotr {w : Nat → Bool} {x : Word} {u : UInt32} (r : Nat) (hr : r < 32)
    (hx : Denotes w x u) : Denotes w (rotrW x r) (UInt32.ofBitVec (u.toBitVec.rotateRight r)) := by
  intro i hi
  simp only [rotrW, Vector.getElem_ofFn, BitVec.getLsbD_rotateRight]
  rw [hx _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt hr]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem Denotes.shr {w : Nat → Bool} {x : Word} {u : UInt32} (r : Nat)
    (hx : Denotes w x u) : Denotes w (shrW x r) (UInt32.ofBitVec (u.toBitVec >>> r)) := by
  intro i hi
  simp only [shrW, Vector.getElem_ofFn, BitVec.getLsbD_ushiftRight]
  split
  · rw [hx _ (by omega), Nat.add_comm]
  · simp only [Lin.val_const]
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]

theorem Denotes.input (w : Nat → Bool) (base : Nat) :
    Denotes w (inputW base) (UInt32.ofBitVec (BitVec.ofBoolListLE ((List.range 32).map fun i => w (base + i))
      |>.setWidth 32)) := by
  intro i hi
  simp only [inputW, Vector.getElem_ofFn, Lin.val_wire]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi]

/-! ## Addition modulo `2^32`

`z = x + y` is committed as its 32 bits and nothing else. The carry into bit `i` is the form
`cin_i = x_i + y_i + z_i`, and `cin_0 = 0` is the row `z_0 = 0 · 0 + x_0 + y_0`. For
`i = 0 .. 30` the row of `z_{i+1}` is `cout_i = maj(x_i, y_i, cin_i)` written with the identity
`maj(x, y, c) = c + (x + c)(y + c)`:

    z_{i+1} = (y_i + z_i)(x_i + z_i) + x_{i+1} + y_{i+1} + x_i + y_i + z_i

since `x_i + cin_i = y_i + z_i`, `y_i + cin_i = x_i + z_i` and `cout_i = cin_{i+1}`. The carry
out of bit 31 is discarded. -/

/-- The rows of bits `i + 1 .. 31` of `x + y`, given the form `zi` of bit `i`; the result lists
bits `i .. 31`. -/
def addL (x y : Word) (i : Nat) (zi : Lin) : B (List Lin) :=
  if h : i + 1 < 32 then do
    let z ← emit (y[i].add zi) (x[i].add zi) (x[i + 1].add (y[i + 1].add (x[i].add (y[i].add zi))))
    let rest ← addL x y (i + 1) z
    pure (zi :: rest)
  else pure [zi]
termination_by 32 - i

def addW (x y : Word) : B Word := do
  let z0 ← emit (Lin.const false) (Lin.const false) (x[0].add y[0])
  let l ← addL x y 0 z0
  pure (ofList l)

theorem maj_step (a b c a' b' : Bool) :
    (((b ^^ (a ^^ (b ^^ c))) && (a ^^ (a ^^ (b ^^ c)))) ^^ (a' ^^ (b' ^^ (a ^^ (b ^^ (a ^^ (b ^^ c))))))) =
      (a' ^^ (b' ^^ Bool.atLeastTwo a b c)) := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> rfl

theorem addL_sound (x y : Word) (X Y : BitVec 32) (i : Nat) (hi : i < 32) (zi : Lin) :
    Sound (addL x y i zi) fun w l =>
      (∀ (k : Nat) (hk : k < 32), x[k].val w = X.getLsbD k) →
      (∀ (k : Nat) (hk : k < 32), y[k].val w = Y.getLsbD k) →
      zi.val w = (X.getLsbD i ^^ (Y.getLsbD i ^^ BitVec.carry i X Y false)) →
      ∀ k, i ≤ k → k < 32 → (l.getD (k - i) (Lin.const false)).val w = (X + Y).getLsbD k := by
  unfold addL
  split
  · rename_i h
    refine Sound.bind (Sound.emit _ _ _) fun z => Sound.bind (addL_sound x y X Y (i + 1) h z) fun rest =>
      Sound.pure _ ?_
    intro w hrest hz hx hy hzi k hik hk
    by_cases hki : k = i
    · subst hki
      simpa [BitVec.getLsbD_add hk] using hzi
    · have hk' : k - i = (k - (i + 1)) + 1 := by omega
      rw [hk', List.getD_cons_succ]
      refine hrest hx hy ?_ k (by omega) hk
      rw [hz, BitVec.carry_succ]
      simp only [Lin.val_add, hx i hi, hy i hi, hx (i + 1) h, hy (i + 1) h, hzi]
      exact maj_step _ _ _ _ _
  · rename_i h
    refine Sound.pure _ ?_
    intro w hx hy hzi k hik hk
    have : k = i := by omega
    subst this
    simpa [BitVec.getLsbD_add hk] using hzi
termination_by 32 - i

theorem Denotes.add {x y : Word} {u v : UInt32} :
    Sound (addW x y) fun w z => Denotes w x u → Denotes w y v → Denotes w z (u + v) := by
  refine Sound.bind (Sound.emit _ _ _) fun z0 =>
    Sound.bind (addL_sound x y u.toBitVec v.toBitVec 0 (by decide) z0) fun l => Sound.pure _ ?_
  intro w hl hz0 hx hy i hi
  rw [ofList_get _ _ hi, UInt32.toBitVec_add]
  have := hl hx hy (by simp [hz0, hx 0 (by decide), hy 0 (by decide)]) i (Nat.zero_le _) hi
  simpa using this

/-! ## Text

The format `crates/panzk-xorand` parses: a header `xorand inputs I rows R outputs O`, one line
`OUT | C W... | C W... | C W...` per row (each form its constant bit, then its wires), and one
line per output form. -/

def renderLin (l : Lin) : String :=
  String.intercalate " " ((if l.c then "1" else "0") :: l.ws.map toString)

def renderRow (r : Row) : String :=
  s!"{r.out} | {renderLin r.a} | {renderLin r.b} | {renderLin r.c}"

def renderCircuit (C : Circuit) : String :=
  let header := s!"xorand inputs {C.inputs} rows {C.rows.length} outputs {C.outputs.length}"
  String.intercalate "\n" (header :: C.rows.map renderRow ++ C.outputs.map renderLin) ++ "\n"

#assert_std_axioms Sound.bind Sound.emit Sound.circuit Denotes.xor Denotes.const Denotes.and Denotes.rotr
  Denotes.shr Denotes.input Denotes.add

end PanZk.Zkvm.XorAnd
