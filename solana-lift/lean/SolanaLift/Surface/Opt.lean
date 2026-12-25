-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Ir

/-!
# The optimizer

`T.opt` goes through a term with a list of facts that hold where it is: what a variable was computed as, between which
bounds it is, and that one variable is at most another. It uses them to replace an operand by a constant or by an older
variable with the same value, an operation by a cheaper one or by a value there already is, and a test by its outcome;
and it learns from the tests that remain. A label starts with the facts that hold at every jump to it, and a loop with
those that its body leaves alone.

It changes no variable's value, so what it does to a term is an equation between meanings (`T.opt_run`).
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

inductive Rhs where
  | cp (a : Opd)
  | bin (op : Op) (a b : Opd)
  | ld (w : MemWidth) (b : Var) (o : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Fact where
  | eq (x : Var) (r : Rhs)
  | rng (x : Var) (lo hi : Nat)
  | le (x y : Var)
  deriving Repr, DecidableEq, Inhabited

abbrev Facts := List Fact

def Rhs.vars : Rhs → List Var
  | .cp a => a.vars
  | .bin _ a b => a.vars ++ b.vars
  | .ld _ b _ => [b]

def Fact.vars : Fact → List Var
  | .eq x r => x :: r.vars
  | .rng x _ _ => [x]
  | .le x y => [x, y]

abbrev top : Nat := 2 ^ 64 - 1

def rngStep (x : Var) (p : Nat × Nat) (f : Fact) : Nat × Nat :=
  match f with
  | .rng y lo hi => if y = x then (max p.1 lo, min p.2 hi) else p
  | _ => p

def Facts.rng (F : Facts) : Opd → Nat × Nat
  | .v x => F.foldl (rngStep x) (0, top)
  | .k c => (c.toNat, c.toNat)

/-- `a ≤ b`, by the bounds or by going up at most `n` of the known inequalities. -/
def Facts.leq (F : Facts) : Nat → Opd → Opd → Bool
  | n, a, b => decide (a = b) || decide ((F.rng a).2 ≤ (F.rng b).1) ||
    match n, a with
    | n + 1, .v x => F.any fun f => match f with
        | .le y z => decide (y = x) && Facts.leq F n (.v z) b
        | _ => false
    | _, _ => false

/-- A constant that an instruction can hold. -/
def small (c : UInt64) : Bool := decide (sext32To64 (Int32.ofInt (Int64.ofUInt64 c).toInt) = c)

/-- The operand itself, a constant or an older variable of the same value. -/
def Facts.opd (F : Facts) (a : Opd) : Opd :=
  match a with
  | .k c => .k c
  | .v x =>
    let (lo, hi) := F.rng (.v x)
    if lo = hi ∧ lo < 2 ^ 31 then .k (.ofNat lo)
    else match F.find? (fun f => match f with | .eq y (.cp b) => decide (y = x) && (match b with | .v _ => true | .k c => small c) | _ => false) with
      | some (.eq _ (.cp b)) => b
      | _ => .v x

/-- Bounds of the result. -/
def Facts.bin (F : Facts) (op : Op) (a b : Opd) : Nat × Nat :=
  let (la, ha) := F.rng a
  let (lb, hb) := F.rng b
  match op with
  | .add => if ha + hb ≤ top then (la + lb, ha + hb) else (0, top)
  | .sub => if F.leq 2 b a then (la - hb, ha - lb) else (0, top)
  | .mul => if ha * hb ≤ top then (la * lb, ha * hb) else (0, top)
  | .div => (la / hb, ha / max 1 lb)
  | .mod => (0, if lb = 0 then ha else min ha (hb - 1))
  | .and => (0, min ha hb)
  | .rsh => if lb = hb ∧ lb < 64 then (la / 2 ^ lb, ha / 2 ^ lb) else (0, ha)
  | .lsh => if lb = hb ∧ lb < 64 ∧ ha * 2 ^ lb ≤ top then (la * 2 ^ lb, ha * 2 ^ lb) else (0, top)
  | .lo32 => if ha < 2 ^ 32 then (la, ha) else (0, 2 ^ 32 - 1)
  | _ => (0, top)

def Op.comm : Op → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

/-- The cheapest known way to the result. -/
def Facts.simp (F : Facts) (op : Op) (a b : Opd) : Rhs :=
  let (la, ha) := F.rng a
  let (lb, hb) := F.rng b
  let (l, h) := F.bin op a b
  if l = h ∧ (op = .div ∨ op = .mod → 0 < lb) then .cp (.k (.ofNat l))
  else match op with
    | .add => if ha = 0 then .cp b else if hb = 0 then .cp a else .bin op a b
    | .sub => if hb = 0 then .cp a else .bin op a b
    | .mul => if la = 1 ∧ ha = 1 then .cp b else if lb = 1 ∧ hb = 1 then .cp a else .bin op a b
    | .div => if lb = 1 ∧ hb = 1 then .cp a else .bin op a b
    | .mod => if ha < lb then .cp a else .bin op a b
    | .lo32 => if ha < 2 ^ 32 then .cp a else .bin op a (.k 0)
    | _ => .bin op a b

/-- A variable that holds the value already. -/
def Facts.have? (F : Facts) (r : Rhs) : Option Var :=
  F.findSome? fun f => match f with
    | .eq x r' => if r' == r || (match r with | .bin op a b => op.comm && r' == .bin op b a | _ => false) then some x else none
    | _ => none

/-- The operand to copy: a constant that no instruction holds comes from a variable that has it. -/
def Facts.copy (F : Facts) : Opd → Opd
  | .k c => if small c then .k c else match F.have? (.cp (.k c)) with | some y => .v y | none => .k c
  | .v x => F.opd (.v x)

/-- An older variable with the same address. -/
def Facts.base (F : Facts) (b : Var) : Var := match F.opd (.v b) with | .v b => b | _ => b

/-- What is still known when `x` gets another value. -/
def Facts.kill (F : Facts) (x : Var) : Facts := F.filter fun f => !f.vars.contains x

/-- The list is kept short: of what is old, only what is known of the words of the input stays. -/
def Facts.prune (F : Facts) : Facts :=
  if F.length ≤ 200 then F
  else
    let xs := F.filterMap fun f => match f with | .eq x (.ld ..) => some x | _ => none
    F.take 100 ++ (F.drop 100).filter fun f => match f with
      | .eq _ (.ld ..) => true
      | .rng x _ _ => x < 3 || xs.contains x
      | .le x y => xs.contains x && xs.contains y
      | _ => false

def Facts.def (F : Facts) (x : Var) (r : Rhs) (lo hi : Nat) (les : List Fact) : Facts :=
  let F' := F.kill x
  (if r.vars.contains x then [] else [.eq x r]) ++
    (if lo = 0 ∧ hi ≥ top then [] else [.rng x lo hi]) ++ les ++ F'.prune

/-- `x ≤ y`, for a new `x` and a `y` that keeps its value. -/
def leOf (x : Var) : Opd → List Fact
  | .v y => if y = x then [] else [.le x y]
  | _ => []

def geOf (x : Var) : Opd → List Fact
  | .v y => if y = x then [] else [.le y x]
  | _ => []

/-- The inequalities a result comes with. -/
def Facts.les (F : Facts) (x : Var) (op : Op) (a b : Opd) : List Fact :=
  match op with
  | .add => if (F.rng a).2 + (F.rng b).2 ≤ top then geOf x a ++ geOf x b else []
  | .sub => if F.leq 2 b a then leOf x a else []
  | .div | .mod | .rsh | .lo32 => leOf x a
  | .and => leOf x a ++ leOf x b
  | _ => []

/-! ## Tests -/

def Facts.outcome (F : Facts) (c : Cond) : Option Bool :=
  let (la, ha) := F.rng c.a
  let (lb, hb) := F.rng c.b
  match c.op with
  | .eq => if la = ha ∧ lb = hb ∧ la = lb then some true else if ha < lb ∨ hb < la then some false else none
  | .ne => if la = ha ∧ lb = hb ∧ la = lb then some false else if ha < lb ∨ hb < la then some true else none
  | .lt => if ha < lb then some true else if F.leq 2 c.b c.a then some false else none
  | .ge => if ha < lb then some false else if F.leq 2 c.b c.a then some true else none
  | .gt => if hb < la then some true else if F.leq 2 c.a c.b then some false else none
  | .le => if hb < la then some false else if F.leq 2 c.a c.b then some true else none
  | _ => none

/-- Bounds for a variable, and what they say of the variable it was shifted from. -/
def Facts.bound (F : Facts) (a : Opd) (lo hi : Nat) : List Fact :=
  match a with
  | .k _ => []
  | .v x => .rng x lo hi :: F.filterMap fun f => match f with
      | .eq y (.bin .rsh (.v z) (.k c)) => if y = x ∧ c.toNat < 64 then some (.rng z (lo * 2 ^ c.toNat) (hi * 2 ^ c.toNat + 2 ^ c.toNat - 1)) else none
      | _ => none

/-- What follows from `a + s ≤ b`, where `s` is 0 or 1. -/
def Facts.learnLe (F : Facts) (s : Nat) (a b : Opd) : Facts :=
  F.bound a (F.rng a).1 ((F.rng b).2 - s) ++ F.bound b ((F.rng a).1 + s) (F.rng b).2 ++
    (match a, b with
      | .v x, .v y => .le x y :: F.filterMap fun f => match f with
          | .eq z (.bin .add p q) => if z ≠ y then none else if p = .v x then (match q with | .v w => some (.le w y) | _ => none)
              else if q = .v x then (match p with | .v w => some (.le w y) | _ => none) else none
          | _ => none
      | _, _ => []) ++ F

def Facts.learn (F : Facts) (c : Cond) (t : Bool) : Facts :=
  let eq (a b : Opd) : Facts := F.bound a (F.rng b).1 (F.rng b).2 ++ F.bound b (F.rng a).1 (F.rng a).2 ++
    (match a, b with | .v x, .v y => [.le x y, .le y x] | _, _ => []) ++ F
  let ne (a b : Opd) : Facts :=
    let side (a b : Opd) : List Fact :=
      if (F.rng b).1 = (F.rng b).2 then
        if (F.rng a).1 = (F.rng b).1 then F.bound a ((F.rng a).1 + 1) (F.rng a).2
        else if (F.rng a).2 = (F.rng b).1 then F.bound a (F.rng a).1 ((F.rng a).2 - 1) else []
      else []
    side a b ++ side b a ++ F
  match c.op, t with
  | .eq, true | .ne, false => eq c.a c.b
  | .eq, false | .ne, true => ne c.a c.b
  | .lt, true | .ge, false => F.learnLe 1 c.a c.b
  | .lt, false | .ge, true => F.learnLe 0 c.b c.a
  | .gt, true | .le, false => F.learnLe 1 c.b c.a
  | .gt, false | .le, true => F.learnLe 0 c.a c.b
  | _, _ => F

/-! ## Terms -/

/-- `f` follows from `F`. -/
def Facts.gives (F : Facts) : Fact → Bool
  | .rng x lo hi => decide (lo ≤ (F.rng (.v x)).1 ∧ (F.rng (.v x)).2 ≤ hi)
  | f => F.contains f

/-- What all the lists say. A bound is widened to the widest of them. -/
def Facts.meet : List Facts → Facts
  | [] => []
  | F :: Fs =>
    let vars := (F.filterMap fun f => match f with | .rng x _ _ => some x | _ => none).eraseDups
    let rs := vars.filterMap fun x =>
      let ps := (F :: Fs).map fun G => G.rng (.v x)
      let lo := ps.foldl (fun l p => min l p.1) top
      let hi := ps.foldl (fun h p => max h p.2) 0
      if lo = 0 ∧ hi ≥ top then none else some (.rng x lo hi)
    let es := F.filter fun f => match f with | .rng .. => false | _ => true
    ((rs ++ es).eraseDups).filter fun f => (F :: Fs).all fun G => G.gives f

/-- What memory accesses still say after a store of `w` at `b + o`. -/
def Facts.store (F : Facts) (w : MemWidth) (b : Var) (o : Nat) : Facts :=
  F.filter fun f => match f with
    | .eq _ (.ld w' b' o') => decide (b' = b ∧ (o' + w'.bytes.toNat ≤ o ∨ o + w.bytes.toNat ≤ o') ∧ o < 32768 ∧ o' < 32768)
    | _ => true

def Facts.noLoads (F : Facts) : Facts := F.filter fun f => match f with | .eq _ (.ld ..) => false | _ => true

/-- What is said of the bounds of `y` and of what is above and below it, for `x` with the same value. -/
def Facts.same (F : Facts) (y x : Var) : Facts := F.filterMap fun f => match f with
  | .rng z lo hi => if z = y then some (.rng x lo hi) else none
  | .le z u => if z = y then some (.le x u) else if u = y then some (.le z x) else none
  | _ => none

/-- What the instruction becomes, and what holds after it. `keep x` asks for the load to `x` to be made although a
variable holds the word. -/
def Ins.opt (keep : Var → Bool) (F : Facts) : Ins → Ins × Facts
  | .mov x a =>
    let a := F.copy a
    (.mov x a, F.def x (.cp a) (F.rng a).1 (F.rng a).2 (leOf x a ++ geOf x a))
  | .bin x op a b =>
    let a := F.opd a
    let b := F.opd b
    let (lo, hi) := F.bin op a b
    let ls := F.les x op a b
    match F.simp op a b with
    | .cp c => let c := F.opd c; (.mov x c, F.def x (.cp c) lo hi (ls ++ leOf x c ++ geOf x c))
    | r => match F.have? r with
      | some y => (.mov x (F.opd (.v y)), F.def x (.cp (F.opd (.v y))) lo hi (ls ++ leOf x (F.opd (.v y)) ++ geOf x (F.opd (.v y))))
      | none => (match r with | .bin op a b => .bin x op a b | _ => .bin x op a b, F.def x r lo hi ls)
  | .ld x w b o =>
    let b := F.base b
    let hi := 2 ^ (8 * w.bytes.toNat) - 1
    match F.have? (.ld w b o) with
    | some y =>
      if keep x then
        if x = b ∨ x = y then (.ld x w b o, F.def x (.ld w b o) 0 hi [])
        else (.ld x w b o, .eq x (.ld w b o) :: (F.kill x).same y x ++ F.kill x)
      else (.mov x (F.opd (.v y)), F.def x (.cp (F.opd (.v y))) (F.rng (F.opd (.v y))).1 (F.rng (F.opd (.v y))).2 (leOf x (F.opd (.v y)) ++ geOf x (F.opd (.v y))))
    | none => (.ld x w b o, F.def x (.ld w b o) 0 hi [])
  | .st w b o a =>
    let b := F.base b
    (.st w b o (F.opd a), F.store w b o)
  | .addc x a b => (.addc x a b, F.kill x)
  | .subc x a b => (.subc x a b, F.kill x)
  | .mulc x a b => (.mulc x a b, F.kill x)
  | .md r x a b d => (.md r x a b d, F.kill x)
  | .sys x f as => (.sys x f (as.map F.opd), F.noLoads.kill x)

def Cond.opt (F : Facts) (c : Cond) : Cond :=
  match c with
  | ⟨op, a, b⟩ => match F.opd a, F.opd b with
    | .k p, .v y => ⟨JmpCond.swap op, .v y, .k p⟩
    | a, b => ⟨op, a, b⟩

/-- The jumps of the term with one binder removed. -/
def outer (J : List (Nat × Facts)) : List (Nat × Facts) := J.filterMap fun (j, F) => if j = 0 then none else some (j - 1, F)

def T.dests : T → List Var
  | .ins i k => (match i.dest with | some x => [x] | none => []) ++ k.dests
  | .ite _ t e => t.dests ++ e.dests
  | .join b k => b.dests ++ k.dests
  | .loop b => b.dests
  | .sure _ k => k.dests
  | _ => []

def T.touches : T → Bool
  | .ins (.st ..) _ | .ins (.sys ..) _ => true
  | .ins _ k => k.touches
  | .ite _ t e => t.touches || e.touches
  | .join b k => b.touches || k.touches
  | .loop b => b.touches
  | .sure _ k => k.touches
  | _ => false

/-- The labels a term jumps to, each with no facts. -/
def T.jumps : T → List (Nat × Facts)
  | .ins _ k => k.jumps
  | .ite _ t e => t.jumps ++ e.jumps
  | .jmp j => [(j, [])]
  | .join b k => b.jumps ++ outer k.jumps
  | .loop b => outer b.jumps
  | .sure _ k => k.jumps
  | _ => []

/-- What is said of the variables that the body of a loop leaves alone, and the bounds of the others. -/
def Facts.entry (F : Facts) (b : T) : Facts :=
  let ds := b.dests
  let G : Facts := F.filter fun f => match f with | .rng .. => true | f => !(f.vars.any ds.contains)
  if b.touches then G.noLoads else G

/-- What holds at every jump back. -/
def Facts.kept (F : Facts) (J : List (Nat × Facts)) : Facts := F.filter fun f => J.all fun p => p.1 != 0 || p.2.gives f

/-- The optimized term, and the facts at each of its jumps. -/
def T.opt (keep : Var → Bool) : T → Facts → T × List (Nat × Facts)
  | .ins i k, F => let (i', G) := i.opt keep F; let (k', J) := k.opt keep G; (.ins i' k', J)
  | .ite c t e, F =>
    let c := c.opt F
    match F.outcome c with
    | some true => t.opt keep F
    | some false => e.opt keep F
    | none =>
      let (t', J) := t.opt keep (F.learn c true)
      let (e', K) := e.opt keep (F.learn c false)
      (.ite c t' e', J ++ K)
  | .jmp j, F => (.jmp j, [(j, F)])
  | .join b k, F =>
    let (k', J) := k.opt keep F
    let (b', K) := b.opt keep (Facts.meet ((J.filter fun p => decide (p.1 = 0)).map (·.2)))
    (.join b' k', K ++ outer J)
  | .loop b, F =>
    let F := F.entry b
    let F := F.kept (b.opt keep F).2
    let F := F.kept (b.opt keep F).2
    let (b', J) := b.opt keep F
    if F.kept J = F then (.loop b', outer J) else (.loop b, outer b.jumps)
  | .sure c k, F =>
    let c := c.opt F
    let (k', J) := k.opt keep (F.learn c true)
    match F.outcome c with
    | some true => (k', J)
    | _ => (.sure c k', J)
  | t, _ => (t, [])

/-! ## Reading a word again -/

def Opd.ren (f : Var → Var) : Opd → Opd
  | .v x => .v (f x)
  | .k c => .k c

/-- `i` with other variables read. -/
def Ins.ren (f : Var → Var) : Ins → Ins
  | .mov x a => .mov x (a.ren f)
  | .bin x op a b => .bin x op (a.ren f) (b.ren f)
  | .ld x w b o => .ld x w (f b) o
  | .st w b o a => .st w (f b) o (a.ren f)
  | .addc x a b => .addc x (a.ren f) (b.ren f)
  | .subc x a b => .subc x (a.ren f) (b.ren f)
  | .mulc x a b => .mulc x (a.ren f) (b.ren f)
  | .md r x a b d => .md r x (a.ren f) (b.ren f) (d.ren f)
  | .sys x g as => .sys x g (as.map (Opd.ren f))

/-- The loads that some variables were made by. -/
def Facts.loadOf (F : Facts) (x : Var) : Option (MemWidth × Var × Nat) :=
  F.findSome? fun f => match f with | .eq y (.ld w b o) => if y = x then some (w, b, o) else none | _ => none

/-- New variables from `n` on for those of `xs` that a load made, and the loads. -/
def Facts.reload (F : Facts) : List Var → Nat → List (Var × Var) × List Ins × Nat
  | [], n => ([], [], n)
  | x :: xs, n =>
    let (l, is, m) := F.reload xs (n + 1)
    match F.loadOf x with
    | some (w, b, o) => ((x, n) :: l, .ld n w b o :: is, m)
    | none => (l, is, m)

def renOf (l : List (Var × Var)) (x : Var) : Var := (l.lookup x).getD x

/-- New variables from `n` on for the constants that no instruction can hold. -/
def bigs : List Opd → Nat → List (UInt64 × Var) × List Ins × Nat
  | [], n => ([], [], n)
  | .k c :: as, n =>
    let (l, is, m) := bigs as (n + 1)
    if small c then (l, is, m) else ((c, n) :: l, .mov n (.k c) :: is, m)
  | _ :: as, n => bigs as n

def putOf (l : List (UInt64 × Var)) : Opd → Opd
  | .k c => match l.lookup c with | some x => .v x | none => .k c
  | a => a

/-- The constants that can be replaced by a variable. -/
def Ins.consts : Ins → List Opd
  | .bin _ .lo32 _ _ => []
  | .bin _ _ a b => [a, b]
  | .st _ _ _ a => [a]
  | _ => []

def Ins.put (f : Opd → Opd) : Ins → Ins
  | .bin x op a b => if op = .lo32 then .bin x op a b else .bin x op (f a) (f b)
  | .st w b o a => .st w b o (f a)
  | i => i

/-- Every use of a loaded word loads it again. The optimizer takes the loads out that it is not told to keep, so the
search can choose, for each use, whether a register holds the word until then. -/
def T.again : T → Facts → Nat → T × Nat
  | .ins i k, F, n =>
    let (l, is, n) := F.reload i.uses.eraseDups n
    let (cs, js, n) := bigs i.consts n
    let G : Facts := match i with
      | .ld x w b o => if x = b then F.kill x else .eq x (.ld w b o) :: F.kill x
      | .st w b o _ => F.store w b o
      | .sys .. => []
      | i => match i.dest with | some x => F.kill x | none => F
    let (k', n) := k.again G n
    (.seq (is ++ js) (.ins ((i.ren (renOf l)).put (putOf cs)) k'), n)
  | .ite c t e, F, n =>
    let (l, is, n) := F.reload c.uses.eraseDups n
    let (cs, js, n) := bigs [c.a, c.b] n
    let (t', n) := t.again F n
    let (e', n) := e.again F n
    (.seq (is ++ js) (.ite ⟨c.op, putOf cs (c.a.ren (renOf l)), putOf cs (c.b.ren (renOf l))⟩ t' e'), n)
  | .join b k, F, n =>
    let (b', n) := b.again [] n
    let (k', n) := k.again F n
    (.join b' k', n)
  | .loop b, _, n => let (b', n) := b.again [] n; (.loop b', n)
  | .sure c k, F, n => let (k', n) := k.again F n; (.sure c k', n)
  | t, _, n => (t, n)

/-- The bounds of the operands of each product and quotient, in the order `T.expand` counts them, for the plans. -/
structure Seen where
  a : Nat × Nat
  b : Nat × Nat
  d : Nat × Nat
  /-- `a ≤ d` and `b ≤ d`. -/
  le : Bool × Bool
  deriving Repr, Inhabited

def T.seen (keep : Var → Bool) : T → Facts → List Seen × List (Nat × Facts)
  | .ins i k, F =>
    let G := match i with
      | .addc x a b => let (l, h) := ((F.rng a).1 + (F.rng b).1, min top ((F.rng a).2 + (F.rng b).2)); F.def x (.bin .add a b) l h (geOf x a ++ geOf x b)
      | .subc x a b => F.def x (.bin .sub a b) ((F.rng a).1 - (F.rng b).2) ((F.rng a).2 - (F.rng b).1) (leOf x a)
      | .mulc x a b => F.def x (.bin .mul a b) ((F.rng a).1 * (F.rng b).1) (min top ((F.rng a).2 * (F.rng b).2)) []
      | .md _ x a b d =>
        let h := if F.leq 2 a d then (F.rng b).2 else if F.leq 2 b d then (F.rng a).2 else top
        F.def x (.cp (.k 0)) ((F.rng a).1 * (F.rng b).1 / (F.rng d).2) (min h (min top (((F.rng a).2 * (F.rng b).2 + max 1 (F.rng d).1 - 1) / (max 1 (F.rng d).1))))
          (if F.leq 2 a d then leOf x b else if F.leq 2 b d then leOf x a else [])
          |>.filter fun f => match f with | .eq y _ => y != x | _ => true
      | _ => (i.opt keep F).2
    let (l, J) := k.seen keep G
    (match i with
      | .mulc _ a b => ⟨F.rng a, F.rng b, (1, 1), (false, false)⟩ :: l
      | .md _ _ a b d => ⟨F.rng a, F.rng b, F.rng d, (F.leq 2 a d, F.leq 2 b d)⟩ :: l
      | _ => l, J)
  | .ite c t e, F =>
    let (l, J) := t.seen keep (F.learn c true)
    let (m, K) := e.seen keep (F.learn c false)
    (l ++ m, J ++ K)
  | .jmp j, F => ([], [(j, F)])
  | .join b k, F =>
    let (l, J) := k.seen keep F
    let (m, K) := b.seen keep (Facts.meet ((J.filter fun p => decide (p.1 = 0)).map (·.2)))
    (l ++ m, K ++ outer J)
  | .loop b, F =>
    let F := F.entry b
    let F := F.kept (b.seen keep F).2
    let F := F.kept (b.seen keep F).2
    let (l, J) := b.seen keep F
    (l, outer J)
  | .sure c k, F => k.seen keep (F.learn c true)
  | _, _ => ([], [])

end SolanaLift.Surface
