-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Artifact
import SolanaLift.Surface.Cells
import Dsig.Compiler.SlabWide
import Dsig.Compiler.SlabRun

/-!
# Programs of the surface language as slab circuits

`Program.compileSlab` takes the statement that `Program.compile` takes to an sBPF file, and a layout of the input that
the runtime passes, to a circuit over 64-bit words and the order in which a prover computes them. Its public words are
the instruction data, the accounts' words before and the accounts' words after; it has a witness exactly when the program
accepts and leaves those words (`SolanaLift.Surface.Program.compileSlab_iff_meaning`, in `ToSlabSound`).

A `Layout` says of each word of the input region that it is fixed, an argument (read, and the same afterwards) or part of
the state. A program runs on forms of the circuit's words. What the layout fixes is a constant there, and constants
fold: the checks of an account's header take no row, an address computed from fixed lengths is a place, and a loop whose
count is fixed is unrolled as often as it runs. Any other loop is unrolled `N` times, `N` being the rounds in the
statement's meaning, and what would need more has no witness.

Both arms of a condition that is no constant are compiled, each under a mask form that is all ones where the arm runs.
A test in an arm is one row, `¬test ∧ mask = 0`. Afterwards the words and variables on which the arms differ take a row
each; of the variables only those that are read later (`S.live`), and one that `S.live` leaves out by mistake makes
the compiler refuse, not the circuit wrong.

Not compiled: the runtime's functions, and an address that is no constant under the layout.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets (sr63)

set_option autoImplicit false

/-- A word of the input region. -/
inductive Cell where
  /-- What the runtime or the caller puts there, and it stays. -/
  | fix (c : UInt64)
  /-- A public word that the program reads. It may write only what is there. -/
  | arg
  /-- A word of the state: public before and after. -/
  | state
  deriving Repr, DecidableEq, Inhabited

abbrev Layout := List Cell

def Layout.args : Layout → Nat
  | [] => 0
  | .arg :: l => args l + 1
  | _ :: l => args l

def Layout.states : Layout → Nat
  | [] => 0
  | .state :: l => states l + 1
  | _ :: l => states l

/-- The words of the region, given its arguments and its state, each in order. -/
def Layout.words : Layout → List (BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], _, _ => []
  | .fix c :: l, as, ss => c.toBitVec :: words l as ss
  | .arg :: l, as, ss => as.headD 0#64 :: words l as.tail ss
  | .state :: l, as, ss => ss.headD 0#64 :: words l as ss.tail

/-- An account as the runtime passes it: its key and its owner, four words each, its lamports, its data and its rent
epoch. -/
structure AccountCells where
  signer : Bool := false
  writable : Bool := false
  key : List Cell
  owner : List Cell
  lamports : Cell := .arg
  data : List Cell
  rent : Cell := .fix 0
  deriving Repr, Inhabited

/-- The region for these accounts, all different, this instruction data and this program. -/
def Layout.called (accounts : List AccountCells) (data program : List Cell) : Layout :=
  .fix (.ofNat accounts.length) :: accounts.flatMap (fun a =>
      .fix (0xff + (if a.signer then 0x100 else 0) + (if a.writable then 0x10000 else 0)) :: a.key ++ a.owner ++
        [a.lamports, .fix (.ofNat (8 * a.data.length))] ++ a.data ++ List.replicate (spare / 8) (.fix 0) ++ [a.rent]) ++
    .fix (.ofNat (8 * data.length)) :: data ++ program

namespace ToSlab
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab

/-! ## Memory -/

/-- Bits `start .. start + n - 1` of the result, cyclically, are the bits `rot` further on; the others are 0. -/
def pick (rot start n : Nat) : SlabShiftOp :=
  .rsm ⟨rot % 64, Nat.mod_lt _ (by decide)⟩ 0 ⟨6, ⟨start % 64, Nat.mod_lt _ (by decide)⟩, ⟨(n - 1) % 64, Nat.mod_lt _ (by decide)⟩⟩

/-- The `w` bytes at offset `o` of the words `cs`. -/
def loadF (cs : List SlabLin) (w : MemWidth) (o : Nat) (s : St) : SlabLin × St :=
  let c := o / 8
  let r := 8 * (o % 8)
  let n := 8 * len w
  if r = 0 ∧ n = 64 then (cs.getD c SlabLin.zero, s) else
  let a := shiftF (pick r 0 (min n (64 - r))) (cs.getD c SlabLin.zero) s
  if r + n ≤ 64 then a else
  let b := shiftF (pick r (64 - r) (r + n - 64)) (cs.getD (c + 1) SlabLin.zero) a.2
  tidy (xorF a.1 b.1) b.2

/-- `c` with bits `start .. start + n - 1` those of `v` from `rot` further on. -/
def putF (c v : SlabLin) (rot start n : Nat) (s : St) : SlabLin × St :=
  if n = 64 then (v, s) else
  let a := shiftF (pick 0 ((start + n) % 64) (64 - n)) c s
  let b := shiftF (pick rot start n) v a.2
  tidy (xorF a.1 b.1) b.2

/-- The words after a store of `w` bytes of `v` at offset `o`. -/
def storeF (cs : List SlabLin) (w : MemWidth) (o : Nat) (v : SlabLin) (s : St) : List SlabLin × St :=
  let c := o / 8
  let r := 8 * (o % 8)
  let n := 8 * len w
  let a := putF (cs.getD c SlabLin.zero) v ((64 - r) % 64) r (min n (64 - r)) s
  let cs := cs.set c a.1
  if r + n ≤ 64 then (cs, a.2) else
  let b := putF (cs.getD (c + 1) SlabLin.zero) v (64 - r) 0 (r + n - 64) a.2
  (cs.set (c + 1) b.1, b.2)

/-! ## Expressions -/

/-- What the compiler knows where it stands: the forms of the variables that are needed, and of the region's words. -/
structure Sym where
  env : List (Option SlabLin)
  mem : List SlabLin

def Sym.get (σ : Sym) (x : Var) : Except String SlabLin :=
  match σ.env.getD x none with
  | some v => .ok v
  | none => .error s!"variable {x} is not known"

/-- The offset in the region of `w` bytes at `b + o`. -/
def Sym.place (σ : Sym) (w : MemWidth) (b : Var) (o : Nat) : Except String Nat :=
  (σ.get b).bind fun v => match const? v with
  | none => .error s!"the address in variable {b} is not fixed by the layout"
  | some a =>
    let x := (UInt64.ofBitVec a + UInt64.ofNat o).toNat
    if 0x400000000 ≤ x ∧ x - 0x400000000 + len w ≤ 8 * σ.mem.length then .ok (x - 0x400000000)
    else .error s!"address {x} is not in the region"

/-- The result of an operation that has to be defined where the mask `m` is all ones. -/
def tryF (m : SlabLin) (r : SlabLin × SlabLin × St) : SlabLin × St := (r.1, disjoint r.2.1 m r.2.2)

def valF (r : Val × St) : SlabLin × St := (r.1.form, r.2)

def binF (m : SlabLin) (op : Bin) (x y : SlabLin) (s : St) : SlabLin × St :=
  match op with
  | .add => tryF m (addC x y s)
  | .sub => tryF m (subC x y s)
  | .mul => tryF m (mulC x y s)
  | .wadd => valF (Slab.bin .add (Val.of x) (Val.of y) s)
  | .wsub => valF (Slab.bin .sub (Val.of x) (Val.of y) s)
  | .wmul => valF (Slab.bin .mul (Val.of x) (Val.of y) s)
  | .div => tryF m (quotC false x y s)
  | .mod => tryF m (quotC true x y s)
  | .and => valF (Slab.bin .and (Val.of x) (Val.of y) s)
  | .or => valF (Slab.bin .or (Val.of x) (Val.of y) s)
  | .xor => valF (Slab.bin .xor (Val.of x) (Val.of y) s)
  | .shl => shiftC .lsl x y s
  | .shr => shiftC .lsr x y s
  | .sar => shiftC .asr x y s

/-- The form of an expression, whose tests have to hold where `m` is all ones. -/
def exprF (σ : Sym) (m : SlabLin) : E → St → Except String (SlabLin × St)
  | .lit c, s => .ok (SlabLin.const c.toBitVec, s)
  | .var x, s => (σ.get x).map fun v => (v, s)
  | .ld w b o, s => (σ.place w b o).map fun i => loadF σ.mem w i s
  | .bin op a b, s => (exprF σ m a s).bind fun x => (exprF σ m b x.2).map fun y => binF m op x.1 y.1 y.2
  | .md r a b d, s => (exprF σ m a s).bind fun x => (exprF σ m b x.2).bind fun y => (exprF σ m d y.2).map fun z =>
      tryF m (mulDivC (decide (r = .up)) x.1 y.1 z.1 z.2)
  | .min a b, s => (exprF σ m a s).bind fun x => (exprF σ m b x.2).map fun y =>
      let t := lessF y.1 x.1 y.2
      selF t.1 y.1 x.1 t.2
  | .max a b, s => (exprF σ m a s).bind fun x => (exprF σ m b x.2).map fun y =>
      let t := lessF x.1 y.1 y.2
      selF t.1 y.1 x.1 t.2

/-- A form whose top bit is the comparison. -/
def jccF (op : JmpCond) (x y : SlabLin) (s : St) : SlabLin × St :=
  let c := fun op => cmpF op (Val.of x) (Val.of y) s
  match op with
  | .eq => c .eq | .ne => c .ne | .lt => c .ult | .le => c .ule | .gt => c .ugt | .ge => c .uge
  | .slt => c .slt | .sle => c .sle | .sgt => c .sgt | .sge => c .sge
  | .set => let a := andF x y s; truthOf (Val.of a.1) a.2

/-- The mask of a truth form, and the part of `m` where it holds. -/
def armF (m t : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  let g := shiftF (.sar 63) t s
  let a := andF m g.1 g.2
  (g.1, a.1, a.2)

/-- A form whose top bit is the condition. -/
def condF (σ : Sym) : C → SlabLin → St → Except String (SlabLin × St)
  | .cmp op a b, m, s => (exprF σ m a s).bind fun x => (exprF σ m b x.2).map fun y => jccF op x.1 y.1 y.2
  | .and a b, m, s => (condF σ a m s).bind fun t => match const? t.1 with
    | some c => if Slab.top c then condF σ b m t.2 else .ok (SlabLin.const 0#64, t.2)
    | none =>
      let g := armF m t.1 t.2
      (condF σ b g.2.1 g.2.2).map fun u => andF t.1 u.1 u.2
  | .or a b, m, s => (condF σ a m s).bind fun t => match const? t.1 with
    | some c => if Slab.top c then .ok (SlabLin.const ones, t.2) else condF σ b m t.2
    | none =>
      let g := armF m t.1 t.2
      (condF σ b (xorF m g.2.1) g.2.2).map fun u => orF t.1 u.1 u.2

/-! ## Statements -/

/-- What a piece of code leaves: where it goes on, or ends the program by accepting (the top bit of the second form).
Nothing, when it does neither for any input. -/
abbrev Out := Option (Sym × SlabLin) × St

/-- A piece of code that runs where the mask is all ones. -/
abbrev Step := SlabLin → Sym → St → Except String Out

def skipX : Step := fun _ σ s => .ok (some (σ, SlabLin.const 0#64), s)
def acceptX : Step := fun _ σ s => .ok (some (σ, SlabLin.const ones), s)
/-- The mask is 0. -/
def refuseX : Step := fun m _ s => .ok (none, disjoint m (SlabLin.const ones) s)

def setX (x : Var) (a : E) : Step := fun m σ s =>
  (exprF σ m a s).bind fun v =>
    if x < σ.env.length then .ok (some ({ σ with env := σ.env.set x (some v.1) }, SlabLin.const 0#64), v.2)
    else .error s!"variable {x} is not below the program's bound"

def storeX (w : MemWidth) (b : Var) (o : Nat) (a : E) : Step := fun m σ s =>
  (exprF σ m a s).bind fun v => (σ.place w b o).map fun i =>
    let r := storeF σ.mem w i v.1 v.2
    (some ({ σ with mem := r.1 }, SlabLin.const 0#64), r.2)

def requireX (c : C) : Step := fun m σ s =>
  (condF σ c m s).bind fun t => match const? t.1 with
  | some k => if Slab.top k then skipX m σ t.2 else refuseX m σ t.2
  | none =>
    let b := shiftF (.srl 63) t.1.not t.2
    skipX m σ (disjoint b.1 m b.2)

/-- The words `xs` where the mask `g` is all ones, else `ys`. -/
def muxMem (g : SlabLin) (xs ys : List SlabLin) (s : St) : List SlabLin × St :=
  let r := muxAll g (xs.map Val.of) (ys.map Val.of) s
  (r.1.map Val.form, r.2)

/-- The same for one variable, if it is needed or both arms agree. -/
def muxOne (need : Bool) (g : SlabLin) (x y : Option SlabLin) (s : St) : Option SlabLin × St :=
  match x, y with
  | some x, some y =>
    if x = y then (some x, s) else if need then let r := valF (mux g (Val.of x) (Val.of y) s); (some r.1, r.2) else (none, s)
  | _, _ => (none, s)

/-- The same for all variables, from variable `i` on; those in `L` are needed. -/
def muxEnv (L : Var → Bool) (g : SlabLin) : Var → List (Option SlabLin) → List (Option SlabLin) → St → List (Option SlabLin) × St
  | i, x :: xs, y :: ys, s =>
    let r := muxOne (L i) g x y s
    let q := muxEnv L g (i + 1) xs ys r.2
    (r.1 :: q.1, q.2)
  | _, _, _, s => ([], s)

def seqX (A B : Step) : Step := fun m σ s =>
  (A m σ s).bind fun p => match p.1 with
  | none => .ok p
  | some (σ1, t) => match const? t with
    | some c => if Slab.top c then .ok p else B m σ1 p.2
    | none =>
      -- `B` runs where `A` has not accepted
      let g := armF m t p.2
      (B (xorF m g.2.1) σ1 g.2.2).bind fun q => match q.1 with
      | none => .ok (some (σ1, SlabLin.const ones), q.2)
      | some (σ2, u) =>
        if σ1.mem.length = σ2.mem.length then
          let mm := muxMem g.1 σ1.mem σ2.mem q.2
          let r := orF t u mm.2
          .ok (some (⟨σ2.env, mm.1⟩, r.1), r.2)
        else .error "two memories of different size"

/-- The variables after a condition: an arm that has ended the program has none that are read. -/
def joinEnv (L : Var → Bool) (g t1 t2 : SlabLin) (e1 e2 : List (Option SlabLin)) (s : St) : List (Option SlabLin) × St :=
  if const? t1 = some ones then (e2, s) else if const? t2 = some ones then (e1, s) else muxEnv L g 0 e1 e2 s

def iteX (L : Var → Bool) (c : C) (A B : Step) : Step := fun m σ s =>
  (condF σ c m s).bind fun t => match const? t.1 with
  | some k => if Slab.top k then A m σ t.2 else B m σ t.2
  | none =>
    let g := armF m t.1 t.2
    (A g.2.1 σ g.2.2).bind fun p => (B (xorF m g.2.1) σ p.2).bind fun q => match p.1, q.1 with
    | none, y => .ok (y, q.2)
    | some x, none => .ok (some x, q.2)
    | some (σ1, t1), some (σ2, t2) =>
      if σ1.mem.length = σ2.mem.length then
        let mm := muxMem g.1 σ1.mem σ2.mem q.2
        let ee := joinEnv L g.1 t1 t2 σ1.env σ2.env mm.2
        let tt := andF g.1 (xorF t1 t2) ee.2
        .ok (some (⟨ee.1, mm.1⟩, xorF t2 tt.1), tt.2)
      else .error "two memories of different size"

def whileX (L : Var → Bool) (c : C) (B : Step) : Nat → Step
  | 0 => refuseX
  | n + 1 => iteX L c (seqX B (whileX L c B n)) skipX

def repeatX (L : Var → Bool) (B : Step) (c : C) : Nat → Step
  | 0 => refuseX
  | n + 1 => seqX B (iteX L c (repeatX L B c n) skipX)

end ToSlab

/-! ## Which variables are read later -/

def E.reads : E → Nat
  | .lit _ => 0
  | .var x => 1 <<< x
  | .ld _ b _ => 1 <<< b
  | .bin _ a b | .min a b | .max a b => a.reads ||| b.reads
  | .md _ a b d => a.reads ||| b.reads ||| d.reads

def C.reads : C → Nat
  | .cmp _ a b => a.reads ||| b.reads
  | .and a b | .or a b => a.reads ||| b.reads

/-- The variables that `s` and what follows it read, as bits, when what follows reads `out`. -/
def S.live : S → Nat → Nat
  | .skip, out => out
  | .set x a, out => (if out.testBit x then out ^^^ (1 <<< x) else out) ||| a.reads
  | .st _ b _ a, out => out ||| 1 <<< b ||| a.reads
  | .req c _, out => out ||| c.reads
  | .seq a b, out => a.live (b.live out)
  | .ite c t e, out => c.reads ||| t.live out ||| e.live out
  | .while c b, out =>
    let x := out ||| c.reads
    let x := x ||| b.live x
    x ||| b.live x
  | .repeat b c, out =>
    let x := out ||| c.reads
    let x := x ||| b.live x
    b.live (x ||| b.live x)
  | .sys _ _ as, out => as.foldl (fun n a => n ||| a.reads) out
  | .accept, _ | .reject _, _ => 0

namespace ToSlab
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab

/-- The code of a statement whose loops run `N` rounds at most, when what follows it reads `out`. -/
def stepOf (N : Nat) : S → Nat → Step
  | .skip, _ => skipX
  | .set x a, _ => setX x a
  | .st w b o a, _ => storeX w b o a
  | .req c _, _ => requireX c
  | .seq a b, out => seqX (stepOf N a (b.live out)) (stepOf N b out)
  | .ite c t e, out => iteX out.testBit c (stepOf N t out) (stepOf N e out)
  | .while c b, out => whileX out.testBit c (stepOf N b ((S.while c b).live out)) N
  | .repeat b c, out => repeatX out.testBit (stepOf N b (out ||| c.reads ||| (S.repeat b c).live out)) c N
  | .sys _ f _, _ => fun _ _ _ => .error s!"function {f} of the runtime"
  | .accept, _ => acceptX
  | .reject _, _ => refuseX

/-! ## The circuit -/

/-- The region's words before: argument `i` and what follows it from word `i` on, the state from word `j` on. -/
def cellsOf : Layout → Nat → Nat → List SlabLin
  | [], _, _ => []
  | .fix c :: l, i, j => SlabLin.const c.toBitVec :: cellsOf l i j
  | .arg :: l, i, j => SlabLin.word i :: cellsOf l (i + 1) j
  | .state :: l, i, j => SlabLin.word j :: cellsOf l i (j + 1)

/-- The two forms are equal. -/
def sameF (x y : SlabLin) (s : St) : St := if x = y then s else s.require (SlabAndRow.eqLin x y)

/-- The words of the state afterwards; what is fixed and the arguments, from word `i` on, are as they were. -/
def closeF : Layout → Nat → List SlabLin → St → List Nat × St
  | .fix c :: l, i, v :: vs, s => closeF l i vs (sameF v (SlabLin.const c.toBitVec) s)
  | .arg :: l, i, v :: vs, s => closeF l (i + 1) vs (sameF v (SlabLin.word i) s)
  | .state :: l, i, v :: vs, s =>
    let a := commit v s
    let b := closeF l i vs a.2
    (a.1 :: b.1, b.2)
  | _, _, _, s => ([], s)

/-- Public words: the arguments, the state before, the state after. -/
def circuitOf (N : Nat) (L : Layout) (p : Program) : Except String SlabCircuit :=
  let n := L.args + L.states
  let σ : Sym := ⟨(List.range p.vars).map fun x => some (SlabLin.const (start x).toBitVec), cellsOf L 0 L.args⟩
  (stepOf N p.body 0 (SlabLin.const ones) σ { next := n }).bind fun o => match o.1 with
  | none => .error "the program refuses every input of this layout"
  | some (σ1, t) =>
    if σ1.mem.length = L.length then
      -- a program that comes to its end without accepting refuses
      let b := shiftF (.srl 63) t.not o.2
      let r := closeF L 0 σ1.mem (disjoint b.1 (SlabLin.const ones) b.2)
      .ok (r.2.circuit [] (List.range n ++ r.1))
    else .error "a memory of another size"

end ToSlab

open Dsig.Compiler in
/-- **The compiler**: the circuit of the program on inputs of the layout, its loops at most `N` rounds, and the order in
which `SlabCall.Circuit.run` computes its words from the first public ones. The order is searched and checked here. -/
def Program.compileSlab (p : Program) (N : Nat) (L : Layout) : Except String (SlabCall.Circuit × List SlabCall.Def) :=
  (ToSlab.circuitOf N L p).bind fun c =>
    let c : SlabCall.Circuit := ⟨c, []⟩
    let ins := List.range (L.args + L.states)
    let ds := c.schedule ins
    if c.runOkFast (fun _ => none) ins ds then .ok (c, ds) else .error "a word of the circuit has no definition"

end SolanaLift.Surface
