import Dsig.Infer.IntProg
import Dsig.Compiler.SlabCircuit
import Std.Data.HashMap

/-! # `Dsig.Infer.Words`: an integer program as 64-bit AND rows

`lower p base` writes the program `p` (`Dsig.Infer.IntProg`) as rows of a `SlabCircuit` with
only AND rows (`SlabAndRow`: `(a &&& b) ^^^ c = 0` over XORs of shifted 64-bit words), the only
rows a step program of the recursive cycle may have (`dsig_sheetpan::transition::prefix::work`,
`Program::from_lean_slbc`). Fresh words are numbered from `base`.

A register lives in a word holding its value in two's complement (`bv`), or is a constant
(`Loc.const`) and costs no word. `Prog.ok` keeps every value below `2^59` in absolute value, so
arithmetic modulo `2^64` is integer arithmetic. Every gadget is built from these rows:

| row | meaning | cost |
|---|---|---|
| `addRow x y s` | `s = x + y` modulo `2^64` (the carry word is `x ⊕ y ⊕ s` itself) | 1 |
| `eqLin s l` | `s` is a linear form: a copy, a shift, an arithmetic shift | 1 |
| `mux m x y s` | `s = x ⊕ (m &&& (x ⊕ y))`: `y` where the mask `m` is set | 1 |

* `input lo hi`: a fresh word, range-checked: `x - lo` has no bit at or above the width of
  `hi - lo`, and when `hi - lo + 1` is not a power of two, `(hi - lo) - (x - lo)` is not
  negative. A step's inputs are what the prover chose, so the analysis's premise is checked here.
* `matvec`: each row a sum of the sources shifted by the signed digits of the non-adjacent form
  of its weights, one addition per nonzero digit.
* `mul a b`: `b - lo` decomposed by the sign masks `(b - lo) << (63 - i) >>ₛ 63`; the partial
  products `(a << i) &&& mask` added; then `a · lo` by digits. Three rows per bit of the narrower
  operand.
* `shr a s`: one row, `a >>ₛ s`, which is `⌊a / 2^s⌋`.
* `clamp`: a subtraction and a mux per side the interval can cross.
* `lut t a`: the entries `t[alo..ahi]` the interval admits, minus their least, packed into words
  of `64 / L` lanes of `L` bits; a mux tree over the high index bits picks the word, a shift per
  low index bit moves the lane down, a mask and an addition restore the entry.
* `isqrt`, `divf`: one trial subtraction per result bit, most significant first, kept when it is
  not negative (`(t >>ₛ 63)` is the mask of a negative trial).
* `sel f a b`: the mask `-f` (one per flag, shared) and a mux.

Every row defines one fresh word from earlier ones (a linear form, an AND with the fresh word
only in `c`, or a carry recurrence whose other occurrences are shifted strictly upward), or
defines none and constrains. So the native witness compiler
(`panzk_zkvm::simd_jit::CompiledWordWitness`) solves a whole trace from the input words alone.
-/
namespace Dsig.Infer.Words

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- The word of an integer: its two's complement. -/
def bv (z : Int) : BitVec 64 := BitVec.ofInt 64 z

/-- Where a register lives. -/
inductive Loc where
  | word (i : Nat)
  | const (c : Int)
  deriving Inhabited, Repr, BEq

/-- Shift left by `k`; `0` is the identity. -/
def sllOp (k : Nat) : SlabShiftOp := if k = 0 then .id else .sll (UInt8.ofNat (min k 64))

def lw (i : Nat) : SlabLin := SlabLin.word i
def lsh (i : Nat) (op : SlabShiftOp) : SlabLin := SlabLin.shift i op
def lc (c : BitVec 64) : SlabLin := SlabLin.const c

/-- The linear form of a register. -/
def Loc.lin : Loc → SlabLin
  | .word i => lw i
  | .const c => lc (bv c)

/-- An addend: its value and its value shifted left by one. -/
structure Opd where
  v : SlabLin
  d : SlabLin

/-- A register shifted left by `k`. -/
def Opd.shl (l : Loc) (k : Nat) : Opd :=
  match l with
  | .word i => ⟨lsh i (sllOp k), lsh i (sllOp (k + 1))⟩
  | .const c => ⟨lc (bv (c * 2 ^ k)), lc (bv (c * 2 ^ (k + 1)))⟩

def Opd.of (l : Loc) : Opd := Opd.shl l 0
def Opd.w (i : Nat) : Opd := Opd.of (.word i)
def Opd.k (c : Int) : Opd := Opd.of (.const c)

/-- `x ⊕ c` for a constant `c` none of whose bits `x` can have: then it is `x + c`. -/
def Opd.orConst (x : Opd) (c : Nat) : Opd :=
  ⟨x.v.xor (lc (BitVec.ofNat 64 c)), x.d.xor (lc (BitVec.ofNat 64 (2 * c)))⟩

/-- **The addition row**: `s = x + y` modulo `2^64`. Its carry word is `x ⊕ y ⊕ s`, so the row
is `((y ⊕ s) << 1) &&& ((x ⊕ s) << 1) = (cin << 1) ⊕ cin` with `cin = x ⊕ y ⊕ s`. -/
def addRow (x y s : Opd) : SlabAndRow :=
  ⟨y.d.xor s.d, x.d.xor s.d, ((x.d.xor y.d).xor s.d).xor ((x.v.xor y.v).xor s.v)⟩

/-- All ones where `t` is negative, as a linear form. -/
def negMask (t : Nat) : SlabLin := lsh t (.sar 63)

/-- All ones where `t` is not negative. -/
def keepMask (t : Nat) : SlabLin := (negMask t).not

/-! ## The lowering state -/

structure LS where
  next : Nat
  rows : Array SlabAndRow := #[]
  /-- The location of each register defined so far. -/
  locs : Array Loc := #[]
  /-- The word of each `input`, in order. -/
  ins : Array Nat := #[]
  /-- The mask word `-f` of each flag word `f` used by a `sel`. -/
  masks : Std.HashMap Nat Nat := {}
  err : Option String := none

abbrev LM := StateM LS

def fresh : LM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

def emit (r : SlabAndRow) : LM Unit := modify fun s => { s with rows := s.rows.push r }

def fail (msg : String) : LM Unit :=
  modify fun s => if s.err.isNone then { s with err := some msg } else s

def setLoc (l : Loc) : LM Unit := modify fun s => { s with locs := s.locs.push l }

def getLoc (r : Nat) : LM Loc := do pure ((← get).locs.getD r (.const 0))

/-- A fresh word `s = x + y`. -/
def add (x y : Opd) : LM Nat := do
  let s ← fresh
  emit (addRow x y (Opd.w s))
  pure s

/-- A fresh word `s = x - y`: the row `s + y = x`. -/
def sub (x y : Opd) : LM Nat := do
  let s ← fresh
  emit (addRow (Opd.w s) y x)
  pure s

/-- A fresh word equal to a linear form. -/
def defn (l : SlabLin) : LM Nat := do
  let s ← fresh
  emit (SlabAndRow.eqLin (lw s) l)
  pure s

/-- A fresh word `x ⊕ (m &&& (x ⊕ y))`: `y` where `m` is set, `x` elsewhere. -/
def mux (m x y : SlabLin) : LM Nat := do
  let s ← fresh
  emit ⟨m, x.xor y, (lw s).xor x⟩
  pure s

/-- A fresh word `a &&& b`. -/
def andW (a b : SlabLin) : LM Nat := do
  let s ← fresh
  emit ⟨a, b, lw s⟩
  pure s

/-- The register as a word. -/
def wordOf (l : Loc) : LM Nat :=
  match l with
  | .word i => pure i
  | .const c => defn (lc (bv c))

/-- Bits of a natural number: the least `n` with `x < 2^n`. -/
def bits (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

/-! ## Sums -/

/-- The non-adjacent form of `m`: `(k, negative)` for each nonzero signed digit `±2^k`. -/
def nafGo : Nat → Int → Nat → Array (Nat × Bool) → Array (Nat × Bool)
  | 0, _, _, acc => acc
  | f + 1, m, k, acc =>
    if m = 0 then acc
    else if m % 2 = 0 then nafGo f (m / 2) (k + 1) acc
    else if m % 4 = 1 then nafGo f ((m - 1) / 2) (k + 1) (acc.push (k, false))
    else nafGo f ((m + 1) / 2) (k + 1) (acc.push (k, true))

def naf (m : Int) : Array (Nat × Bool) := nafGo 66 m 0 #[]

/-- An addend of a sum: subtracted or added, the operand, and its word when it is a plain word. -/
structure Term where
  neg : Bool
  x : Opd
  plain : Option Nat

/-- The terms of `m · l`; a constant `l` goes into the constant part. -/
def scaled (m : Int) (l : Loc) : Int × Array Term :=
  match l with
  | .const c => (m * c, #[])
  | .word i => (0, (naf m).map fun (k, n) => ⟨n, Opd.shl (.word i) k, if k = 0 then some i else none⟩)

/-- `c + Σ ±xᵢ`: one row per term after the first added one, one for the constant. -/
def sumOf (c : Int) (terms : Array Term) : LM Loc := do
  let ordered := terms.filter (!·.neg) ++ terms.filter (·.neg)
  let mut acc : Option (Opd × Option Nat) := none
  for t in ordered do
    match acc with
    | none =>
      if t.neg then
        let s ← sub (Opd.k 0) t.x
        acc := some (Opd.w s, some s)
      else acc := some (t.x, t.plain)
    | some (a, _) =>
      let s ← if t.neg then sub a t.x else add a t.x
      acc := some (Opd.w s, some s)
  match acc with
  | none => pure (.const c)
  | some (a, p) =>
    if c ≠ 0 then return .word (← add a (Opd.k c))
    match p with
    | some i => pure (.word i)
    | none => return .word (← defn a.v)

/-- `Σ mⱼ · lⱼ`. -/
def dot (ts : Array (Int × Loc)) : LM Loc := do
  let mut c : Int := 0
  let mut terms : Array Term := #[]
  for (m, l) in ts do
    if m ≠ 0 then
      let (c', ts') := scaled m l
      c := c + c'
      terms := terms ++ ts'
  sumOf c terms

/-! ## Gadgets -/

/-- `x ∈ [lo, hi]` for a word `x`. -/
def rangeCheck (x : Nat) (lo hi : Int) : LM Unit := do
  let n := (hi - lo).toNat
  let u ← if lo = 0 then pure x else sub (Opd.w x) (Opd.k lo)
  if n = 0 then
    emit (SlabAndRow.eqLin (lw u) (lc 0))
  else
    let k := bits n
    emit ⟨lw u, lc (~~~ (BitVec.ofNat 64 (2 ^ k - 1))), lc 0⟩
    if n + 1 ≠ 2 ^ k then
      let v ← sub (Opd.k n) (Opd.w u)
      emit ⟨lw v, lc (BitVec.ofNat 64 (2 ^ 63)), lc 0⟩

/-- The sign mask of bit `i` of the word `t`: all ones when the bit is set. -/
def bitMask (t i : Nat) : LM SlabLin := do
  let u ← defn (lsh t (sllOp (63 - i)))
  pure (negMask u)

/-- `a · b` for registers with intervals `ab`, `bb`. -/
def mulG (a : Loc) (ab : Bnd) (b : Loc) (bb : Bnd) : LM Loc := do
  match a, b with
  | .const x, .const y => pure (.const (x * y))
  | .const x, l => dot #[(x, l)]
  | l, .const y => dot #[(y, l)]
  | .word ia, .word ib =>
    -- Decompose the operand with the narrower interval.
    let (x, y, yb) := if bb.2 - bb.1 ≤ ab.2 - ab.1 then (ia, ib, bb) else (ib, ia, ab)
    let lo := yb.1
    let n := bits (yb.2 - lo).toNat
    let t ← if lo = 0 then pure y else sub (Opd.w y) (Opd.k lo)
    let mut terms : Array Term := #[]
    for i in [0:n] do
      let m ← bitMask t i
      let pp ← andW (Opd.shl (.word x) i).v m
      terms := terms.push ⟨false, Opd.w pp, some pp⟩
    let (c, low) := scaled lo (.word x)
    sumOf c (terms ++ low)

/-- `⌊a / 2^s⌋`. -/
def shrG (a : Loc) (s : Nat) : LM Loc :=
  match a with
  | .const c => pure (.const (c / 2 ^ s))
  | .word i => if s = 0 then pure (.word i) else return .word (← defn (lsh i (.sar (UInt8.ofNat s))))

/-- `a` saturated to `[lo, hi]`, for `a` in `ab`. -/
def clampG (a : Loc) (ab : Bnd) (lo hi : Int) : LM Loc := do
  match a with
  | .const c => pure (.const (clampInt lo hi c))
  | .word i =>
    let mut cur := i
    if ab.1 < lo then
      let d ← sub (Opd.w cur) (Opd.k lo)
      cur ← mux (negMask d) (lw cur) (lc (bv lo))
    if hi < ab.2 then
      let d ← sub (Opd.k hi) (Opd.w cur)
      cur ← mux (negMask d) (lw cur) (lc (bv hi))
    pure (.word cur)

/-- A mux-tree node: a word or a constant word. -/
inductive Node where
  | word (i : Nat)
  | const (c : BitVec 64)
  deriving Inhabited, BEq

def Node.lin : Node → SlabLin
  | .word i => lw i
  | .const c => lc c

def Node.srl (n : Node) (s : Nat) : SlabLin :=
  match n with
  | .word i => lsh i (.srl (UInt8.ofNat s))
  | .const c => lc (c >>> s)

/-- The least power of two `L ≥ v` among the lane widths `1, 2, 4, …, 64`. -/
def laneBits (v : Nat) : Nat :=
  if v ≤ 1 then 1 else if v ≤ 2 then 2 else if v ≤ 4 then 4 else if v ≤ 8 then 8
  else if v ≤ 16 then 16 else if v ≤ 32 then 32 else 64

/-- Entry `a` of the table `tab`, for `a` in `ab`. -/
def lutG (tab : Array Int) (a : Loc) (ab : Bnd) : LM Loc := do
  match a with
  | .const c => pure (.const (tab.getD c.toNat 0))
  | .word ai =>
    let alo := ab.1.toNat
    let r := (ab.2 - ab.1).toNat + 1
    let es := (Array.range r).map fun j => tab.getD (alo + j) 0
    let emin := es.foldl min (es.getD 0 0)
    let emax := es.foldl max (es.getD 0 0)
    if emin = emax then return .const emin
    let L := laneBits (bits (emax - emin).toNat)
    let lb := Nat.log2 (64 / L)
    let per := 64 / L
    let nw := (r + per - 1) / per
    let words := (Array.range nw).map fun q =>
      (Array.range per).foldl (fun (acc : BitVec 64) l =>
        let j := q * per + l
        if j < r then acc ||| (BitVec.ofNat 64 (es.getD j 0 - emin).toNat <<< (l * L)) else acc) 0
    let idx ← if alo = 0 then pure ai else sub (Opd.w ai) (Opd.k alo)
    let nb := bits (r - 1)
    let mut level : Array Node := words.map Node.const
    let mut b := lb
    while 1 < level.size do
      let m ← bitMask idx b
      let mut up : Array Node := Array.mkEmpty ((level.size + 1) / 2)
      for q in [0:(level.size + 1) / 2] do
        let x := level.getD (2 * q) (.const 0)
        match level[2 * q + 1]? with
        | none => up := up.push x
        | some y =>
          if x == y then up := up.push x
          else up := up.push (.word (← mux m x.lin y.lin))
      level := up
      b := b + 1
    let mut cur := level.getD 0 (.const 0)
    for j in [0:min lb nb] do
      let m ← bitMask idx j
      cur := .word (← mux m cur.lin (cur.srl (L * 2 ^ j)))
    let v ← if L = 64 then wordOf (match cur with | .word i => .word i | .const c => .const c.toInt)
      else andW cur.lin (lc (BitVec.ofNat 64 (2 ^ L - 1)))
    if emin = 0 then pure (.word v) else return .word (← add (Opd.w v) (Opd.k emin))

/-- One trial of a long division or square root: `t = rem - q`; where `t` is not negative,
`rem` becomes `t` and `acc` gains `bit`. `last` skips the new remainder. -/
def trial (rem q : Opd) (acc : SlabLin) (bit : Nat) (last : Bool) : LM (Opd × Loc) := do
  let t ← sub rem q
  let rem' ← if last then pure rem else pure (Opd.w (← mux (keepMask t) rem.v (lw t)))
  let acc' ← mux (keepMask t) acc (acc.xor (lc (BitVec.ofNat 64 (2 ^ bit))))
  pure (rem', .word acc')

/-- `⌊√a⌋` for `a` in `ab`, `0 ≤ a`. -/
def isqrtG (a : Loc) (ab : Bnd) : LM Loc := do
  match a with
  | .const c => pure (.const (floorSqrt c.toNat : Nat))
  | .word ai =>
    let nb := bits (floorSqrt ab.2.toNat)
    let mut rem := Opd.w ai
    let mut r : Loc := .const 0
    for j in [0:nb] do
      let b := nb - 1 - j
      let q := (Opd.shl r (b + 1)).orConst (4 ^ b)
      let (rem', r') ← trial rem q r.lin b (j + 1 = nb)
      rem := rem'
      r := r'
    pure r

/-- `⌊a / b⌋` for `a` in `ab`, `0 ≤ a`, and `b` in `bb`, `1 ≤ b`. -/
def divG (a : Loc) (ab : Bnd) (b : Loc) (bb : Bnd) : LM Loc := do
  match a, b with
  | .const x, .const y => pure (.const (x / y))
  | _, _ =>
    let nq := bits (ab.2 / bb.1).toNat
    let mut rem := Opd.of a
    let mut q : Loc := .const 0
    for j in [0:nq] do
      let i := nq - 1 - j
      let (rem', q') ← trial rem (Opd.shl b i) q.lin i (j + 1 = nq)
      rem := rem'
      q := q'
    pure q

/-- `b + f (a - b)` for a flag `f ∈ {0, 1}`. -/
def selG (f a b : Loc) : LM Loc := do
  match f with
  | .const c => pure (if c = 1 then a else b)
  | .word fi =>
    if a == b then return a
    let m ← match (← get).masks[fi]? with
      | some m => pure m
      | none => do
        let m ← sub (Opd.k 0) (Opd.w fi)
        modify fun s => { s with masks := s.masks.insert fi m }
        pure m
    return .word (← mux (lw m) b.lin a.lin)

/-! ## Programs -/

/-- The rows of one instruction, whose registers have the intervals `bnds`. -/
def lowerInstr (tabs : Array (Array Int)) (bnds : Array Bnd) : Instr → LM Unit
  | .input lo hi => do
    let x ← fresh
    modify fun s => { s with ins := s.ins.push x }
    rangeCheck x lo hi
    setLoc (.word x)
  | .const c => setLoc (.const c)
  | .matvec r c m srcs => do
    let src ← srcs.mapM getLoc
    for i in [0:r] do
      let ts := (Array.range c).map fun j => (m.getD (i * c + j) 0, src.getD j (.const 0))
      setLoc (← dot ts)
  | .mul a b => do
    setLoc (← mulG (← getLoc a) (bnds.getD a (0, 0)) (← getLoc b) (bnds.getD b (0, 0)))
  | .shr a s _ => do setLoc (← shrG (← getLoc a) s)
  | .clamp a lo n _ => do setLoc (← clampG (← getLoc a) (bnds.getD a (0, 0)) lo (lo + 2 ^ n - 1))
  | .lut t a => do setLoc (← lutG (tabs.getD t #[]) (← getLoc a) (bnds.getD a (0, 0)))
  | .isqrt a _ => do setLoc (← isqrtG (← getLoc a) (bnds.getD a (0, 0)))
  | .divf a b _ _ => do
    setLoc (← divG (← getLoc a) (bnds.getD a (0, 0)) (← getLoc b) (bnds.getD b (0, 0)))
  | .sel f a b => do setLoc (← selG (← getLoc f) (← getLoc a) (← getLoc b))

/-- **The lowering**: the rows of every instruction of `p`, words from `base`. Refused (`err`)
when the program fails the interval analysis. -/
def lower (p : Prog) (base : Nat) : LS :=
  match p.bounds with
  | none => { next := base, err := some "the program fails the interval analysis" }
  | some bnds =>
    let go : LM Unit := do
      for i in p.code do
        lowerInstr p.tables bnds i
    (go.run { next := base, locs := Array.mkEmpty bnds.size }).2

end Dsig.Infer.Words
