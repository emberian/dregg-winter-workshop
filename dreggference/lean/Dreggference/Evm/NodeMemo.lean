-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std.Data.HashMap
import Std.Data.HashSet
import Dreggference.Evm.SymEq

/-!
# Functions of an expression graph, each node visited once

The lifter's expressions are graphs that share subterms (a `DUP` copies a pointer), and as trees
they are exponential. A function computed here keeps the result at each node in a table by the
node's address, so a shared node is entered once.

The address changes nothing but the time. `Calc σ b` is a computation whose value is `b`: it reads
and extends a memo of type `σ` under `Squash`, so any two runs of it are equal
(`Subsingleton (Out σ b)`), which is what `withPtrAddr` asks of a function that is given an address.
A table's entry carries its node, and a hit compares the nodes (`Expr.decEqP`: pointers first), so
no entry is read for another node.

`exprKey` and its siblings hash an expression, and `Keys` is the memo of `exprKey false` that
`postOrder` numbers the nodes of a graph with.
-/

namespace Dreggference.Evm.Sym

/-! ## Memoised computations -/

/-- The value `b` and a memo. -/
abbrev Out (σ : Type) {β : Type} (b : β) : Type := { r : β × Squash σ // r.1 = b }

instance {σ β : Type} (b : β) : Subsingleton (Out σ b) where
  allEq := fun ⟨(_, s), hx⟩ ⟨(_, t), hy⟩ =>
    Subtype.ext (Prod.ext (hx.trans hy.symm) (Subsingleton.elim s t))

/-- A computation of `b` that reads and extends a memo `σ`. -/
abbrev Calc (σ : Type) {β : Type} (b : β) : Type := Squash σ → Out σ b

namespace Calc
variable {σ α β γ δ ε : Type}

@[inline] def pure (v : β) {b : β} (h : v = b := by rfl) : Calc σ b := fun s => ⟨(v, s), h⟩

@[inline] def bind {a : α} {b : β} (c : Calc σ a) (k : (x : α) → x = a → Calc σ b) : Calc σ b := fun s =>
  match c s with
  | ⟨(x, s), hx⟩ => k x hx s

@[inline] def map (f : α → β) {a : α} {b : β} (c : Calc σ a) (h : f a = b := by rfl) : Calc σ b :=
  c.bind fun x hx => pure (f x) (by rw [hx, h])

@[inline] def map2 (f : α → β → γ) {a : α} {b : β} {r : γ} (c : Calc σ a) (d : Calc σ b)
    (h : f a b = r := by rfl) : Calc σ r :=
  c.bind fun x hx => d.map (f x) (by rw [hx, h])

@[inline] def map3 (f : α → β → γ → δ) {a : α} {b : β} {c : γ} {r : δ} (x : Calc σ a) (y : Calc σ b)
    (z : Calc σ c) (h : f a b c = r := by rfl) : Calc σ r :=
  x.bind fun u hu => y.map2 (f u) z (by rw [hu, h])

@[inline] def map4 (f : α → β → γ → δ → ε) {a : α} {b : β} {c : γ} {d : δ} {r : ε} (x : Calc σ a)
    (y : Calc σ b) (z : Calc σ c) (w : Calc σ d) (h : f a b c d = r := by rfl) : Calc σ r :=
  x.bind fun u hu => y.map3 (f u) z w (by rw [hu, h])

/-- A left fold whose step is a computation. -/
def foldl (f : β → α → β) (step : ∀ b a, Calc σ (f b a)) : ∀ (as : List α) (b : β), Calc σ (as.foldl f b)
  | [], b => pure b
  | a :: as, b => (step b a).bind fun x hx => (foldl f step as x).map id (by rw [hx]; rfl)

/-- The values of a computation at `base, base + 1, ..., base + n - 1`, appended to `acc`. -/
def pushFrom (g : Nat → β) (c : ∀ j, Calc σ (g j)) :
    ∀ (n base : Nat) (acc : Array β), Calc σ (acc ++ ((List.range' base n).map g).toArray)
  | 0, _, acc => pure acc (by simp)
  | n + 1, base, acc => (c base).bind fun x hx =>
      (pushFrom g c n (base + 1) (acc.push x)).map id (by simp [hx, List.range'_succ])

/-- The value alone, from an empty memo. -/
@[inline] def run {b : β} (c : Calc σ b) (init : σ) : β := (c (Squash.mk init)).1.1

theorem run_eq {b : β} (c : Calc σ b) (init : σ) : c.run init = b := (c (Squash.mk init)).2
end Calc

/-- Values of `f` by the address of their argument. -/
abbrev AddrTable {α β : Type} (f : α → β) : Type := Std.HashMap USize { e : α × β // e.2 = f e.1 }

/-- `f a` from the table `get` reads, or computed by `c` and kept there. -/
@[inline] def memo {σ α β : Type} [DecidableEq α] (f : α → β) (get : σ → AddrTable f)
    (upd : σ → (AddrTable f → AddrTable f) → σ) (a : α) (c : Calc σ (f a)) : Calc σ (f a) := fun s =>
  withPtrAddr a (fun p =>
    s.lift (fun t =>
      let miss (t : σ) : Out σ (f a) :=
        match c (Squash.mk t) with
        | ⟨(b, s), hb⟩ => ⟨(b, s.lift fun t => Squash.mk (upd t (·.insert p ⟨(a, b), hb⟩))), hb⟩
      match (get t)[p]? with
      | some ⟨(a', b), hb⟩ => if h : a' = a then ⟨(b, Squash.mk t), h ▸ hb⟩ else miss t
      | none => miss t))
    fun _ _ => Subsingleton.elim _ _

/-! ## Hashes of expressions -/

/-- A hash of a copy's source. -/
def srcKey : Src → UInt64
  | .cd => 1
  | .code => 2
  | .rd j => mixHash 3 (hash j)
  | .out j => mixHash 4 (hash j)
  | .mem => 5

/-- A hash of a literal that reads all of it (`hash` of a natural is its low 64 bits, which many
masks share). -/
def litKey (n : Nat) : UInt64 :=
  if n < 2 ^ 64 then hash n else mixHash (litKey (n / 2 ^ 64)) (hash n)
termination_by n
decreasing_by omega

mutual
/-- A hash of an expression; with `erase`, every literal hashes alike. -/
def exprKey (erase : Bool) : Expr → UInt64
  | .lit n => if erase then 11 else mixHash 11 (litKey n)
  | .arg b o => if b == .lit 0 then mixHash 12 (hash o) else mixHash (mixHash 22 (exprKey erase b)) (hash o)
  | .env e => mixHash 13 (hash e.ctorIdx)
  | .obs i => mixHash 14 (hash i)
  | .op1 o a => mixHash (mixHash 15 (hash o.ctorIdx)) (exprKey erase a)
  | .op2 o a b => mixHash (mixHash (mixHash 16 (hash o.ctorIdx)) (exprKey erase a)) (exprKey erase b)
  | .op3 o a b c =>
    mixHash (mixHash (mixHash (mixHash 17 (hash o.ctorIdx)) (exprKey erase a)) (exprKey erase b))
      (exprKey erase c)
  | .keccak ws => mixHash 18 (dataKey erase ws)
  | .load h k => mixHash (mixHash 19 (storeKey erase h)) (exprKey erase k)
  | .word d => mixHash 20 (dataKey erase d)
  | .rdsize j => mixHash 21 (hash j)
  | .keccakR h x l => mixHash (mixHash (mixHash 23 (memKey erase h)) (exprKey erase x)) (exprKey erase l)
/-- A hash of a byte string; with `erase`, literal bytes hash by their number. -/
def dataKey (erase : Bool) : Data → UInt64
  | .nil => 31
  | .cons w ws => mixHash (mixHash 32 (exprKey erase w)) (dataKey erase ws)
  | .part e s l ws => mixHash (mixHash (mixHash 33 (exprKey erase e)) (hash (s, l))) (dataKey erase ws)
  | .cd b o l ws =>
    mixHash (mixHash (if b == .lit 0 then 34 else mixHash 38 (exprKey erase b)) (hash (o, l))) (dataKey erase ws)
  | .lit bs ws => mixHash (mixHash 35 (if erase then hash bs.length else hash bs)) (dataKey erase ws)
  | .rd j o l ws => mixHash (mixHash 36 (hash (j, o, l))) (dataKey erase ws)
  | .zeros l ws => mixHash (mixHash 37 (hash l)) (dataKey erase ws)
  | .mem h c o l ws =>
    mixHash (mixHash (mixHash 39 (memKey erase h)) (mixHash (exprKey erase c) (hash (o, l)))) (dataKey erase ws)
/-- A hash of a store. -/
def storeKey (erase : Bool) : Store → UInt64
  | .init => 41
  | .write h k v => mixHash (mixHash (mixHash 42 (storeKey erase h)) (exprKey erase k)) (exprKey erase v)
/-- A hash of a memory. -/
def memKey (erase : Bool) : Mem → UInt64
  | .zero => 71
  | .entry b => mixHash 72 (hash b)
  | .write h c o d =>
    mixHash (mixHash (mixHash 73 (memKey erase h)) (mixHash (exprKey erase c) (hash o))) (dataKey erase d)
  | .copy h c src o l =>
    mixHash (mixHash (mixHash (mixHash (mixHash 74 (memKey erase h)) (exprKey erase c)) (srcKey src))
      (exprKey erase o)) (exprKey erase l)
end

/-- A hash of a memory size; with `erase`, a literal size hashes alike. -/
def sizeKey (erase : Bool) : Size → UInt64
  | .lit n => if erase then 81 else mixHash 81 (hash n)
  | .entry b => mixHash 82 (hash b)
  | .after s x l => mixHash (mixHash (mixHash 83 (sizeKey erase s)) (exprKey erase x)) (hash l)
  | .afterR s x l => mixHash (mixHash (mixHash 84 (sizeKey erase s)) (exprKey erase x)) (exprKey erase l)

/-- The hashes kept, a table per type. -/
structure KeyMemo (erase : Bool) where
  expr : AddrTable (exprKey erase) := {}
  data : AddrTable (dataKey erase) := {}
  store : AddrTable (storeKey erase) := {}
  mem : AddrTable (memKey erase) := {}
  size : AddrTable (sizeKey erase) := {}

mutual
/-- `exprKey`, each node once. -/
def exprKeyM (er : Bool) (e : Expr) : Calc (KeyMemo er) (exprKey er e) :=
  memo (exprKey er) (·.expr) (fun t f => { t with expr := f t.expr }) e <|
    match e with
    | .lit n => .pure (if er then 11 else mixHash 11 (litKey n)) (by rw [exprKey])
    | .arg b o =>
      if h : (b == .lit 0) = true then .pure (mixHash 12 (hash o)) (by rw [exprKey, ite_eq_left h])
      else (exprKeyM er b).map (fun k => mixHash (mixHash 22 k) (hash o)) (by rw [exprKey, ite_eq_right h])
    | .env e => .pure (mixHash 13 (hash e.ctorIdx)) (by rw [exprKey])
    | .obs i => .pure (mixHash 14 (hash i)) (by rw [exprKey])
    | .op1 o a => (exprKeyM er a).map (mixHash (mixHash 15 (hash o.ctorIdx))) (by rw [exprKey])
    | .op2 o a b =>
      (exprKeyM er a).map2 (fun x y => mixHash (mixHash (mixHash 16 (hash o.ctorIdx)) x) y) (exprKeyM er b)
        (by rw [exprKey])
    | .op3 o a b c =>
      (exprKeyM er a).map3 (fun x y z => mixHash (mixHash (mixHash (mixHash 17 (hash o.ctorIdx)) x) y) z)
        (exprKeyM er b) (exprKeyM er c) (by rw [exprKey])
    | .keccak ws => (dataKeyM er ws).map (mixHash 18) (by rw [exprKey])
    | .load h k => (storeKeyM er h).map2 (fun x y => mixHash (mixHash 19 x) y) (exprKeyM er k) (by rw [exprKey])
    | .word d => (dataKeyM er d).map (mixHash 20) (by rw [exprKey])
    | .rdsize j => .pure (mixHash 21 (hash j)) (by rw [exprKey])
    | .keccakR h x l =>
      (memKeyM er h).map3 (fun a b c => mixHash (mixHash (mixHash 23 a) b) c) (exprKeyM er x) (exprKeyM er l)
        (by rw [exprKey])
/-- `dataKey`, each byte string once. -/
def dataKeyM (er : Bool) (d : Data) : Calc (KeyMemo er) (dataKey er d) :=
  memo (dataKey er) (·.data) (fun t f => { t with data := f t.data }) d <|
    match d with
    | .nil => .pure 31 (by rw [dataKey])
    | .cons w ws => (exprKeyM er w).map2 (fun x y => mixHash (mixHash 32 x) y) (dataKeyM er ws) (by rw [dataKey])
    | .part e s l ws =>
      (exprKeyM er e).map2 (fun x y => mixHash (mixHash (mixHash 33 x) (hash (s, l))) y) (dataKeyM er ws)
        (by rw [dataKey])
    | .cd b o l ws =>
      if h : (b == .lit 0) = true then
        (dataKeyM er ws).map (mixHash (mixHash 34 (hash (o, l)))) (by rw [dataKey, ite_eq_left h])
      else
        (exprKeyM er b).map2 (fun x y => mixHash (mixHash (mixHash 38 x) (hash (o, l))) y) (dataKeyM er ws)
          (by rw [dataKey, ite_eq_right h])
    | .lit bs ws =>
      (dataKeyM er ws).map (mixHash (mixHash 35 (if er then hash bs.length else hash bs))) (by rw [dataKey])
    | .rd j o l ws => (dataKeyM er ws).map (mixHash (mixHash 36 (hash (j, o, l)))) (by rw [dataKey])
    | .zeros l ws => (dataKeyM er ws).map (mixHash (mixHash 37 (hash l))) (by rw [dataKey])
    | .mem h c o l ws =>
      (memKeyM er h).map3 (fun x y z => mixHash (mixHash (mixHash 39 x) (mixHash y (hash (o, l)))) z)
        (exprKeyM er c) (dataKeyM er ws) (by rw [dataKey])
/-- `storeKey`, each store once. -/
def storeKeyM (er : Bool) (s : Store) : Calc (KeyMemo er) (storeKey er s) :=
  memo (storeKey er) (·.store) (fun t f => { t with store := f t.store }) s <|
    match s with
    | .init => .pure 41 (by rw [storeKey])
    | .write h k v =>
      (storeKeyM er h).map3 (fun x y z => mixHash (mixHash (mixHash 42 x) y) z) (exprKeyM er k) (exprKeyM er v)
        (by rw [storeKey])
/-- `memKey`, each memory once. -/
def memKeyM (er : Bool) (m : Mem) : Calc (KeyMemo er) (memKey er m) :=
  memo (memKey er) (·.mem) (fun t f => { t with mem := f t.mem }) m <|
    match m with
    | .zero => .pure 71 (by rw [memKey])
    | .entry b => .pure (mixHash 72 (hash b)) (by rw [memKey])
    | .write h c o d =>
      (memKeyM er h).map3 (fun x y z => mixHash (mixHash (mixHash 73 x) (mixHash y (hash o))) z) (exprKeyM er c)
        (dataKeyM er d) (by rw [memKey])
    | .copy h c src o l =>
      (memKeyM er h).map4 (fun x y z w => mixHash (mixHash (mixHash (mixHash (mixHash 74 x) y) (srcKey src)) z) w)
        (exprKeyM er c) (exprKeyM er o) (exprKeyM er l) (by rw [memKey])
end

/-- `sizeKey`, each size once. -/
def sizeKeyM (er : Bool) (s : Size) : Calc (KeyMemo er) (sizeKey er s) :=
  memo (sizeKey er) (·.size) (fun t f => { t with size := f t.size }) s <|
    match s with
    | .lit n => .pure (if er then 81 else mixHash 81 (hash n)) (by rw [sizeKey])
    | .entry b => .pure (mixHash 82 (hash b)) (by rw [sizeKey])
    | .after s x l =>
      (sizeKeyM er s).map2 (fun a b => mixHash (mixHash (mixHash 83 a) b) (hash l)) (exprKeyM er x) (by rw [sizeKey])
    | .afterR s x l =>
      (sizeKeyM er s).map3 (fun a b c => mixHash (mixHash (mixHash 84 a) b) c) (exprKeyM er x) (exprKeyM er l)
        (by rw [sizeKey])

/-! ## The nodes of a graph -/

/-- A memo of `exprKey false`, the hash that stands for a node where nodes are counted. -/
abbrev Keys := Squash (KeyMemo false)

def Keys.empty : Keys := Squash.mk {}

/-- `exprKey false e`, and the memo extended by the nodes of `e`. -/
def Keys.key (t : Keys) (e : Expr) : UInt64 × Keys := (exprKeyM false e t).1

theorem Keys.key_eq (t : Keys) (e : Expr) : (t.key e).1 = exprKey false e := (exprKeyM false e t).2

/-- `exprKey false e`: one table look-up where the memo has met `e`. -/
def Keys.of (t : Keys) (e : Expr) : UInt64 := (t.key e).1

theorem Keys.of_eq (t : Keys) (e : Expr) : t.of e = exprKey false e := t.key_eq e

/-- The expressions a byte string reads. -/
def Data.exprs : Data → List Expr
  | .nil => []
  | .cons w ws => w :: ws.exprs
  | .part e _ _ ws => e :: ws.exprs
  | .cd b _ _ ws => b :: ws.exprs
  | .mem _ c _ _ ws => c :: ws.exprs
  | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => ws.exprs

/-- The keys and values written in a store, newest first. -/
def Store.kvs : Store → List Expr
  | .init => []
  | .write h k v => k :: v :: h.kvs

/-- The operands of a node: its arguments, a storage read's keys and values written before it,
a byte string's words. -/
def Expr.kids : Expr → List Expr
  | .op1 _ a => [a]
  | .op2 _ a b => [a, b]
  | .op3 _ a b c => [a, b, c]
  | .load h x => h.kvs ++ [x]
  | .keccak d => d.exprs
  | .word d => d.exprs
  | _ => []

/-- The distinct nodes of `roots` (distinct by `exprKey false`), each after its operands and with
its key, and the memo extended by them. -/
def postOrderK (t : Keys) (roots : List Expr) : Array (Expr × UInt64) × Keys := Id.run do
  let mut t := t
  let mut seen : Std.HashSet UInt64 := {}
  let mut out : Array (Expr × UInt64) := #[]
  for r in roots do
    let mut stack : List (Expr × Bool) := [(r, false)]
    for _ in [0:100000000] do
      match stack with
      | [] => break
      | (e, done) :: rest =>
        stack := rest
        let (k, t') := t.key e
        t := t'
        if seen.contains k then continue
        if done then
          seen := seen.insert k
          out := out.push (e, k)
        else
          stack := e.kids.map (·, false) ++ (e, true) :: stack
  return (out, t)

/-- The distinct nodes of `roots`, each after its operands. -/
def postOrder (roots : List Expr) : Array Expr := (postOrderK .empty roots).1.map (·.1)

/- A sum doubled 200 times has 201 nodes, equal nodes built apart are one, and literals that agree in
their low 64 bits are two. -/
#guard
  let dbl : Nat → Expr := fun n => n.repeat (fun e => .op2 .add e e) (.obs 0)
  (postOrder [dbl 200]).size == 201 && (postOrder [dbl 200, dbl 7]).size == 201 &&
    (postOrder [.lit (2 ^ 160 - 1), .lit (2 ^ 256 - 1)]).size == 2 &&
    (Keys.empty.of (dbl 9) == exprKey false (dbl 9))

end Dreggference.Evm.Sym
