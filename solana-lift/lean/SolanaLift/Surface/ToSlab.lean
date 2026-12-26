-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std.Data.TreeSet.Lemmas
import SolanaLift.Surface.Artifact
import SolanaLift.Surface.Cells
import Dsig.Compiler.SlabWide
import Dsig.Compiler.SlabSlim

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
A test in an arm is one row, `¬test ∧ mask = 0`, and `SlabSlim.slim` puts sixty-four of them into one. Afterwards the words and variables on which the arms differ take a row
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

/-! ## Memory

The region's words are a list `B` that never changes and the places written since: a program writes few words of the
thousands that an account has. -/

/-- The words written, by place, in order. -/
abbrev Over := List (Nat × SlabLin)

def Over.find : Over → Nat → Option SlabLin
  | [], _ => none
  | (j, c) :: l, i => if j = i then some c else find l i

/-- The word at place `i`. -/
def Over.at (B : List SlabLin) (O : Over) (i : Nat) : SlabLin :=
  match O.find i with
  | some c => c
  | none => B.getD i SlabLin.zero

def Over.put : Over → Nat → SlabLin → Over
  | [], i, c => [(i, c)]
  | (j, d) :: l, i, c => if i < j then (i, c) :: (j, d) :: l else if j = i then (i, c) :: l else (j, d) :: put l i c

/-- All the words. -/
def Over.list (B : List SlabLin) (O : Over) : List SlabLin := (List.range B.length).map (O.at B)

/-- Bits `start .. start + n - 1` of the result, cyclically, are the bits `rot` further on; the others are 0. -/
def pick (rot start n : Nat) : SlabShiftOp :=
  .rsm ⟨rot % 64, Nat.mod_lt _ (by decide)⟩ 0 ⟨6, ⟨start % 64, Nat.mod_lt _ (by decide)⟩, ⟨(n - 1) % 64, Nat.mod_lt _ (by decide)⟩⟩

/-- The `w` bytes at offset `o` of the words. -/
def loadF (B : List SlabLin) (O : Over) (w : MemWidth) (o : Nat) (s : St) : SlabLin × St :=
  let c := o / 8
  let r := 8 * (o % 8)
  let n := 8 * len w
  if r = 0 ∧ n = 64 then (O.at B c, s) else
  let a := shiftF (pick r 0 (min n (64 - r))) (O.at B c) s
  if r + n ≤ 64 then a else
  let b := shiftF (pick r (64 - r) (r + n - 64)) (O.at B (c + 1)) a.2
  tidy (xorF a.1 b.1) b.2

/-- `c` with bits `start .. start + n - 1` those of `v` from `rot` further on. -/
def putF (c v : SlabLin) (rot start n : Nat) (s : St) : SlabLin × St :=
  if n = 64 then (v, s) else
  let a := shiftF (pick 0 ((start + n) % 64) (64 - n)) c s
  let b := shiftF (pick rot start n) v a.2
  tidy (xorF a.1 b.1) b.2

/-- The words after a store of `w` bytes of `v` at offset `o`. -/
def storeF (B : List SlabLin) (O : Over) (w : MemWidth) (o : Nat) (v : SlabLin) (s : St) : Over × St :=
  let c := o / 8
  let r := 8 * (o % 8)
  let n := 8 * len w
  let a := putF (O.at B c) v ((64 - r) % 64) r (min n (64 - r)) s
  let O := O.put c a.1
  if r + n ≤ 64 then (O, a.2) else
  let b := putF (O.at B (c + 1)) v (64 - r) 0 (r + n - 64) a.2
  (O.put (c + 1) b.1, b.2)

/-! ## Expressions -/

/-- What the compiler knows where it stands: the forms of the variables that are needed, and of the region's words, of
which `B` are the first. -/
structure Sym (B : List SlabLin) where
  env : List (Option SlabLin)
  mem : Over

variable {B : List SlabLin}

def Sym.list (σ : Sym B) : List SlabLin := σ.mem.list B

def Sym.get (σ : Sym B) (x : Var) : Except String SlabLin :=
  match σ.env.getD x none with
  | some v => .ok v
  | none => .error s!"variable {x} is not known"

/-- The offset in the region of `w` bytes at `b + o`. -/
def Sym.place (σ : Sym B) (w : MemWidth) (b : Var) (o : Nat) : Except String Nat :=
  (σ.get b).bind fun v => match const? v with
  | none => .error s!"the address in variable {b} is not fixed by the layout"
  | some a =>
    let x := (UInt64.ofBitVec a + UInt64.ofNat o).toNat
    if 0x400000000 ≤ x ∧ x - 0x400000000 + len w ≤ 8 * B.length then .ok (x - 0x400000000)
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
def exprF (σ : Sym B) (m : SlabLin) : E → St → Except String (SlabLin × St)
  | .lit c, s => .ok (SlabLin.const c.toBitVec, s)
  | .var x, s => (σ.get x).map fun v => (v, s)
  | .ld w b o, s => (σ.place w b o).map fun i => loadF B σ.mem w i s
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
def condF (σ : Sym B) : C → SlabLin → St → Except String (SlabLin × St)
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
abbrev Out (B : List SlabLin) := Option (Sym B × SlabLin) × St

/-- A piece of code that runs where the mask is all ones. -/
abbrev Step (B : List SlabLin) := SlabLin → Sym B → St → Except String (Out B)

def skipX : Step B := fun _ σ s => .ok (some (σ, SlabLin.const 0#64), s)
def acceptX : Step B := fun _ σ s => .ok (some (σ, SlabLin.const ones), s)
/-- The mask is 0. -/
def refuseX : Step B := fun m _ s => .ok (none, disjoint m (SlabLin.const ones) s)

def setX (x : Var) (a : E) : Step B := fun m σ s =>
  (exprF σ m a s).bind fun v =>
    if x < σ.env.length then .ok (some ({ σ with env := σ.env.set x (some v.1) }, SlabLin.const 0#64), v.2)
    else .error s!"variable {x} is not below the program's bound"

def storeX (w : MemWidth) (b : Var) (o : Nat) (a : E) : Step B := fun m σ s =>
  (exprF σ m a s).bind fun v => (σ.place w b o).map fun i =>
    let r := storeF B σ.mem w i v.1 v.2
    (some ({ σ with mem := r.1 }, SlabLin.const 0#64), r.2)

def requireX (c : C) : Step B := fun m σ s =>
  (condF σ c m s).bind fun t => match const? t.1 with
  | some k => if Slab.top k then skipX m σ t.2 else refuseX m σ t.2
  | none =>
    let b := shiftF (.srl 63) t.1.not t.2
    skipX m σ (disjoint b.1 m b.2)

/-- The word at each of the places `is`: that of `P` where the mask `g` is all ones, else that of `Q`. -/
def muxAt (B : List SlabLin) (g : SlabLin) (P Q : Over) : List Nat → St → Over × St
  | [], s => ([], s)
  | i :: is, s =>
    let r := valF (mux g (Val.of (P.at B i)) (Val.of (Q.at B i)) s)
    let q := muxAt B g P Q is r.2
    ((i, r.1) :: q.1, q.2)

def insertPlace : Nat → List Nat → List Nat
  | i, [] => [i]
  | i, j :: l => if i < j then i :: j :: l else if i = j then j :: l else j :: insertPlace i l

/-- The words of `P` where the mask `g` is all ones, else those of `Q`: they differ at most where one was written. -/
def muxMem (B : List SlabLin) (g : SlabLin) (P Q : Over) (s : St) : Over × St :=
  muxAt B g P Q (Q.foldl (fun is c => insertPlace c.1 is) (P.map (·.1))) s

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

def seqX (X Y : Step B) : Step B := fun m σ s =>
  (X m σ s).bind fun p => match p.1 with
  | none => .ok p
  | some (σ1, t) => match const? t with
    | some c => if Slab.top c then .ok p else Y m σ1 p.2
    | none =>
      -- `Y` runs where `X` has not accepted
      let g := armF m t p.2
      (Y (xorF m g.2.1) σ1 g.2.2).bind fun q => match q.1 with
      | none => .ok (some (σ1, SlabLin.const ones), q.2)
      | some (σ2, u) =>
        let mm := muxMem B g.1 σ1.mem σ2.mem q.2
        let r := orF t u mm.2
        .ok (some (⟨σ2.env, mm.1⟩, r.1), r.2)

/-- The variables after a condition: an arm that has ended the program has none that are read. -/
def joinEnv (L : Var → Bool) (g t1 t2 : SlabLin) (e1 e2 : List (Option SlabLin)) (s : St) : List (Option SlabLin) × St :=
  if const? t1 = some ones then (e2, s) else if const? t2 = some ones then (e1, s) else muxEnv L g 0 e1 e2 s

def iteX (L : Var → Bool) (c : C) (X Y : Step B) : Step B := fun m σ s =>
  (condF σ c m s).bind fun t => match const? t.1 with
  | some k => if Slab.top k then X m σ t.2 else Y m σ t.2
  | none =>
    let g := armF m t.1 t.2
    (X g.2.1 σ g.2.2).bind fun p => (Y (xorF m g.2.1) σ p.2).bind fun q => match p.1, q.1 with
    | none, y => .ok (y, q.2)
    | some x, none => .ok (some x, q.2)
    | some (σ1, t1), some (σ2, t2) =>
      let mm := muxMem B g.1 σ1.mem σ2.mem q.2
      let ee := joinEnv L g.1 t1 t2 σ1.env σ2.env mm.2
      let tt := andF g.1 (xorF t1 t2) ee.2
      .ok (some (⟨ee.1, mm.1⟩, xorF t2 tt.1), tt.2)

def whileX (L : Var → Bool) (c : C) (X : Step B) : Nat → Step B
  | 0 => refuseX
  | n + 1 => iteX L c (seqX X (whileX L c X n)) skipX

def repeatX (L : Var → Bool) (X : Step B) (c : C) : Nat → Step B
  | 0 => refuseX
  | n + 1 => seqX X (iteX L c (repeatX L X c n) skipX)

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
def stepOf (B : List SlabLin) (N : Nat) : S → Nat → Step B
  | .skip, _ => skipX
  | .set x a, _ => setX x a
  | .st w b o a, _ => storeX w b o a
  | .req c _, _ => requireX c
  | .seq a b, out => seqX (stepOf B N a (b.live out)) (stepOf B N b out)
  | .ite c t e, out => iteX out.testBit c (stepOf B N t out) (stepOf B N e out)
  | .while c b, out => whileX out.testBit c (stepOf B N b ((S.while c b).live out)) N
  | .repeat b c, out => repeatX out.testBit (stepOf B N b (out ||| c.reads ||| (S.repeat b c).live out)) c N
  | .sys _ f _, _ => fun _ _ _ => .error s!"function {f} of the runtime"
  | .accept, _ => acceptX
  | .reject _, _ => refuseX

/-! Plan once from the leaves. A transfer records the variables read before any
assignment, and which later uses an assignment hides. Both sets are sparse:
assigning variable `x` need not allocate a bit vector of length `x + 1`.
The code builder receives the following transfer, so sequence and loop
boundaries do not have to revisit the statements that follow them. -/

private abbrev Vars := Std.TreeSet Nat
private def singletonVar (x : Var) : Vars := (∅ : Vars).insert x

private def exprVars : E → Vars
  | .lit _ => ∅
  | .var x | .ld _ x _ => singletonVar x
  | .bin _ a b | .min a b | .max a b => exprVars a ∪ exprVars b
  | .md _ a b d => exprVars a ∪ exprVars b ∪ exprVars d

private def condVars : C → Vars
  | .cmp _ a b => exprVars a ∪ exprVars b
  | .and a b | .or a b => condVars a ∪ condVars b

private def Represents (xs : Vars) (v : Nat) := ∀ i, xs.contains i = v.testBit i

private theorem one_rep (x : Var) : Represents (singletonVar x) (1 <<< x) := by
  intro i
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.eq_iff_iff]
  simp [singletonVar, Nat.compare_eq_eq]

private theorem expr_rep (e : E) : Represents (exprVars e) e.reads := by
  intro i
  induction e <;> simp only [exprVars, E.reads, Std.TreeSet.contains_emptyc, Nat.zero_testBit,
    Std.TreeSet.contains_union, Nat.testBit_or, one_rep _ i, *]

private theorem cond_rep (c : C) : Represents (condVars c) c.reads := by
  intro i
  induction c <;> simp [condVars, C.reads, expr_rep _ i, *]

private structure Live where
  gen : Vars
  kill : Option Vars  -- none discards all later uses (a terminating statement)

private def Live.need (t : Live) (out : Var → Bool) (i : Var) : Bool :=
  match t.kill with
  | none => t.gen.contains i
  | some k => (out i && !k.contains i) || t.gen.contains i

private def Live.add (xs : Vars) : Live := ⟨xs, some ∅⟩

private def Live.seq (a b : Live) : Live :=
  match a.kill with
  | none => a
  | some k => ⟨(b.gen \ k) ∪ a.gen, b.kill.map (k ∪ ·)⟩

private def Live.join (a b : Live) : Live :=
  ⟨a.gen ∪ b.gen, match a.kill, b.kill with
    | some x, some y => some (x ∩ y)
    | none, k | k, none => k⟩

private def Live.Spec (a : Live) (f : Nat → Nat) :=
  ∀ v : Nat, a.need v.testBit = (f v).testBit

private theorem Live.Spec.seq {a b : Live} {f g : Nat → Nat} (ha : a.Spec f) (hb : b.Spec g) :
    (a.seq b).Spec (fun v => f (g v)) := by
  intro v
  rw [← ha (g v), ← hb v]
  funext i
  obtain ⟨x, _ | k⟩ := a <;> obtain ⟨y, _ | l⟩ := b <;> simp [Live.seq, Live.need]
  cases v.testBit i <;> cases k.contains i <;> cases l.contains i <;> cases y.contains i <;> rfl

private theorem Live.Spec.join {a b : Live} {f g : Nat → Nat} (ha : a.Spec f) (hb : b.Spec g) :
    (a.join b).Spec (fun v => f v ||| g v) := by
  intro v
  funext i
  rw [Nat.testBit_or, ← ha v, ← hb v]
  obtain ⟨x, _ | k⟩ := a <;> obtain ⟨y, _ | l⟩ := b <;> simp [Live.join, Live.need] <;>
    cases v.testBit i <;> cases x.contains i <;> cases y.contains i <;>
    (try cases k.contains i) <;> (try cases l.contains i) <;> rfl

private theorem add_spec {xs : Vars} {x : Nat} (h : Represents xs x) :
    (Live.add xs).Spec (fun v => v ||| x) := by
  intro v
  funext i
  simp [Live.need, Live.add, h i]

private theorem empty_spec : (Live.add ∅).Spec id := by
  intro v
  funext i
  simp [Live.need, Live.add]

private theorem set_spec (x : Var) (e : E) :
    (Live.mk (exprVars e) (some (singletonVar x))).Spec (S.set x e).live := by
  intro v
  funext i
  simp only [Live.need, S.live, expr_rep _ i, one_rep x i, Nat.testBit_or]
  split <;> simp only [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] <;>
    by_cases he : x = i <;> simp_all

private def argsLive : List E → Live
  | [] => .add ∅
  | a :: as => (argsLive as).seq (.add (exprVars a))

private theorem args_spec (as : List E) :
    (argsLive as).Spec (fun v => as.foldl (fun n a => n ||| a.reads) v) := by
  induction as with
  | nil => exact empty_spec
  | cons a as ih => exact ih.seq (add_spec (expr_rep a))

private def planSteps (B : List SlabLin) (N : Nat) : S → Live × (Live → Nat → Step B)
  | .skip => (.add ∅, fun _ _ => skipX)
  | .set x a => (⟨exprVars a, some (singletonVar x)⟩, fun _ _ => setX x a)
  | .st w b o a => ((Live.add (exprVars a)).seq (.add (singletonVar b)), fun _ _ => storeX w b o a)
  | .req c _ => (.add (condVars c), fun _ _ => requireX c)
  | .seq a b =>
    let x := planSteps B N a
    let y := planSteps B N b
    (x.1.seq y.1, fun l v => seqX (x.2 (y.1.seq l) v) (y.2 l v))
  | .ite c t e =>
    let x := planSteps B N t
    let y := planSteps B N e
    (((Live.mk (condVars c) none).join x.1).join y.1, fun l v =>
      iteX (l.need v.testBit) c (x.2 l v) (y.2 l v))
  | .while c b =>
    let y := planSteps B N b
    let x := Live.add (condVars c)
    let x := x.join (y.1.seq x)
    let loop := x.join (y.1.seq x)
    (loop, fun l v => whileX (l.need v.testBit) c (y.2 (loop.seq l) v) N)
  | .repeat b c =>
    let y := planSteps B N b
    let first := Live.add (condVars c)
    let x := first.join (y.1.seq first)
    let loop := y.1.seq (x.join (y.1.seq x))
    (loop, fun l v => repeatX (l.need v.testBit) (y.2 ((first.join loop).seq l) v) c N)
  | .sys _ f as => (argsLive as, fun _ _ _ _ _ => .error s!"function {f} of the runtime")
  | .accept => (⟨∅, none⟩, fun _ _ => acceptX)
  | .reject _ => (⟨∅, none⟩, fun _ _ => refuseX)

/-- Applying a plan to any suffix with the stated liveness produces the original program. -/
private theorem planSteps_eq (B : List SlabLin) (N : Nat) (s : S) :
    (planSteps B N s).1.Spec s.live ∧
    ∀ {l : Live} {f : Nat → Nat}, l.Spec f → ∀ v,
      (planSteps B N s).2 l v = stepOf B N s (f v) := by
  induction s with
  | sys _ _ as => exact ⟨args_spec as, fun _ _ => rfl⟩
  | ite c t e ht he =>
    have hc : (Live.mk (condVars c) none).Spec (fun _ => c.reads) :=
      fun _ => funext (cond_rep c)
    refine ⟨(hc.join ht.1).join he.1, ?_⟩
    intro l f hl v
    simp only [planSteps, stepOf, hl v, ht.2 hl v, he.2 hl v]
  | seq a b ha hb =>
    refine ⟨ha.1.seq hb.1, ?_⟩
    intro l f hl v
    simp only [planSteps, stepOf, ha.2 (hb.1.seq hl) v, hb.2 hl v]
  | «while» c b hb =>
    have x := add_spec (cond_rep c)
    have y := x.join (hb.1.seq x)
    have loop := y.join (hb.1.seq y)
    refine ⟨loop, ?_⟩
    intro l f hl v
    simp only [planSteps, stepOf, S.live, hl v, hb.2 (loop.seq hl) v]
  | «repeat» b c hb =>
    have x := add_spec (cond_rep c)
    have y := x.join (hb.1.seq x)
    have loop := hb.1.seq (y.join (hb.1.seq y))
    refine ⟨loop, ?_⟩
    intro l f hl v
    simp only [planSteps, stepOf, S.live, hl v, hb.2 ((x.join loop).seq hl) v]
  | set x a => exact ⟨set_spec x a, fun _ _ => rfl⟩
  | st w b o a => exact ⟨(add_spec (expr_rep a)).seq (add_spec (one_rep b)), fun _ _ => rfl⟩
  | skip => exact ⟨empty_spec, fun _ _ => rfl⟩
  | req c _ => exact ⟨add_spec (cond_rep c), fun _ _ => rfl⟩
  | accept | reject =>
    refine ⟨?_, fun _ _ => rfl⟩
    intro v
    funext i
    simp [planSteps, Live.need, S.live]

private def plannedSteps (B : List SlabLin) (N : Nat) (s : S) := (planSteps B N s).2 (.add ∅)

@[csimp] private theorem stepOf_eq_planned : stepOf = plannedSteps := by
  funext B N s out
  exact ((planSteps_eq B N s).2 empty_spec out).symm

#assert_std_axioms stepOf_eq_planned

-- A large variable number costs one set entry. The second case combines
-- a read of the overwritten variable with a terminating arm and a loop.
#guard Id.run do
  let p := (planSteps [] 1 (.set 0 (.var 1000000000))).1
  unless p.gen.size == 1 && p.gen.contains 1000000000 do return false
  let c := C.cmp .eq (.var 1) (.lit 0)
  let s := S.seq (.set 4 (.var 4)) (.repeat (.ite c .accept (.set 7 (.var 4))) c)
  let suffix := Live.add (singletonVar 2)
  let plan := (planSteps [] 1 s).1.seq suffix
  return (List.range 256).all fun v =>
    let want := s.live (v ||| (1 <<< 2))
    (List.range 8).all fun i => plan.need v.testBit i == want.testBit i

/-! ## The circuit -/

/-- The region's words before: argument `i` and what follows it from word `i` on, the state from word `j` on. -/
def cellsOf : Layout → Nat → Nat → List SlabLin
  | [], _, _ => []
  | .fix c :: l, i, j => SlabLin.const c.toBitVec :: cellsOf l i j
  | .arg :: l, i, j => SlabLin.word i :: cellsOf l (i + 1) j
  | .state :: l, i, j => SlabLin.word j :: cellsOf l i (j + 1)

/-- The two forms are equal. -/
def sameF (x y : SlabLin) (s : St) : St := if x = y then s else s.require (SlabAndRow.eqLin x y)

/-- Place `k` holds `x`, as it did when nothing wrote to it. -/
def Over.same (O : Over) (k : Nat) (x : SlabLin) (s : St) : St :=
  match O.find k with
  | some v => sameF v x s
  | none => s

/-- The word that holds place `k`, which was word `j`. -/
def Over.word (O : Over) (k j : Nat) (s : St) : Nat × St :=
  match O.find k with
  | some v => commit v s
  | none => (j, s)

/-- The words of the state afterwards, for the layout from place `k` on, its arguments from word `i` on and its state from
word `j` on: what is fixed and the arguments are as they were. A place that nothing wrote asks nothing. -/
def closeF (O : Over) : Layout → Nat → Nat → Nat → St → List Nat × St
  | [], _, _, _, s => ([], s)
  | .fix c :: l, k, i, j, s => closeF O l (k + 1) i j (O.same k (SlabLin.const c.toBitVec) s)
  | .arg :: l, k, i, j, s => closeF O l (k + 1) (i + 1) j (O.same k (SlabLin.word i) s)
  | .state :: l, k, i, j, s =>
    let a := O.word k j s
    let b := closeF O l (k + 1) i (j + 1) a.2
    (a.1 :: b.1, b.2)

/-- Public words: the arguments, the state before, the state after. -/
def circuitOf (N : Nat) (L : Layout) (p : Program) : Except String SlabCircuit :=
  let n := L.args + L.states
  let σ : Sym (cellsOf L 0 L.args) := ⟨(List.range p.vars).map fun x => some (SlabLin.const (start x).toBitVec), []⟩
  (stepOf _ N p.body 0 (SlabLin.const ones) σ { next := n }).bind fun o => match o.1 with
  | none => .error "the program refuses every input of this layout"
  | some (σ1, t) =>
    -- a program that comes to its end without accepting refuses
    let b := shiftF (.srl 63) t.not o.2
    let r := closeF σ1.mem L 0 0 L.args (disjoint b.1 (SlabLin.const ones) b.2)
    .ok (r.2.circuit [] (List.range n ++ r.1))

end ToSlab

open Dsig.Compiler in
/-- **The compiler**: the circuit of the program on inputs of the layout, its loops at most `N` rounds, and the order in
which `SlabCall.Circuit.run` computes its words from the first public ones. The rows are those of `circuitOf` without what
nothing needs, with tests in shared rows; the order is searched and checked here. -/
def Program.compileSlab (p : Program) (N : Nat) (L : Layout) : Except String (SlabCall.Circuit × List SlabCall.Def) :=
  (ToSlab.circuitOf N L p).bind fun c =>
    let n := L.args + L.states
    let r := SlabSlim.slim ⟨c.numWords, c.pubIoWords, c.andRows, c.mulRows⟩
    let ds := r.order n
    if r.pub.take n = List.range n ∧ r.ordered ds n = true then .ok (r.circuit, ds.map (·.1)) else .error "a word of the circuit has no definition"

end SolanaLift.Surface
