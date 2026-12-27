-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Path.RunDump
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! Word gates for a specialization of a packed run. A wire index refers to
the same column in each SIMD lane. Entry columns have the SBPCFGK1 order.
Column 19 broadcasts the enable, column 20 is zero. -/
namespace SolanaLift.TrjittBatch.Emit
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
set_option autoImplicit false

abbrev Ports := Array (Array Nat)
abbrev Cells := Std.HashMap UInt64 UInt64
abbrev Pair := Nat × Nat
def ones : UInt64 := 0xffffffffffffffff

structure Builder where
  ws : Array UInt64
  rows : List SlabAndRow := []
  muls : List SlabMul64Row := []
  constants : Std.HashMap UInt64 Nat := Std.HashMap.ofList [(0,20),(1,0)]
  regs : Array Nat := (Array.range 11).map (· + 8)
  pinned : Std.HashSet Nat := {}
  fetched : Std.HashSet Nat := {}
  residual : Bool := false
  saved : List (Array Nat) := []
  text : Ports := #[]
  access : Ports := #[]
  call : Ports := #[]
  calls : Array Codec.Call := #[]
  mapped : Ports := #[]
  cells : Cells := {}
  localCells : Std.HashMap UInt64 Nat := {}
  ops : Array (UInt64 × UInt64 × UInt64) := #[]
  guards : List (UInt64 × Nat × Bool) := []
  guarded : Nat := 0
  forwarded : Nat := 0
  cold : Nat := 0
  summaries : Nat := 0

abbrev M := StateT Builder (Except String)
def val (i : Nat) : M UInt64 := do return (← get).ws[i]!
def row (r : SlabAndRow) : M Unit := modify fun s => {s with rows := r :: s.rows}
def wire (x : UInt64) : M Nat := do
  let i := (← get).ws.size
  modify fun s => {s with ws := s.ws.push x}
  return i

def lit (x : UInt64) : M Nat := do
  if let some i := (← get).constants[x]? then return i
  let i ← wire x
  row ⟨.word 19,.const x.toBitVec,.word i⟩
  modify fun s => {s with constants := s.constants.insert x i}
  return i

def gate (a b : SlabLin) : M Nat := do
  let ws := (← get).ws
  let w := fun i => ws[i]!.toBitVec
  let i ← wire (UInt64.ofBitVec (a.eval w &&& b.eval w))
  row ⟨a,b,.word i⟩
  return i

def linear (a : SlabLin) := gate a (.word 19)
def eq (a b : Nat) := row (.eqLin (.word a) (.word b))
def reg (r : Reg) : M Nat := do return (← get).regs[r.toNat]!
def put (r : Reg) (w : Nat) : M Unit := modify fun s => {s with regs := s.regs.set! r.toNat w}
def freeze (a : Nat) : M Unit := do
  unless (← get).pinned.contains a do
    let k ← lit (← val a)
    if k != a then eq a k
    modify fun s => {s with pinned := s.pinned.insert a}

def add (a b : Nat) (bounded := false) : M Nat := do
  let c ← wire ((← val a)+(← val b))
  row (addCarryRow a b c)
  if bounded then row (addTopRow a b c)
  return c

def sub (a b : Nat) (bounded := false) : M Nat := do
  let c ← wire ((← val a)-(← val b))
  row (addCarryRow c b a)
  if bounded then row (addTopRow c b a)
  return c

def ltWire (a b : Nat) : M Nat := do
  let c ← sub a b
  let k ← gate ((sr63 b).xor (sr63 a)) ((sr63 c).xor (sr63 a))
  linear ((((sr63 b).xor (sr63 a)).xor (sr63 c)).xor (.word k))

def isZero (a : Nat) : M Nat := do
  let z ← wire (if (← val a) == 0 then 1 else 0)
  let nz ← sub 0 z true
  let m ← sub 20 z
  row ⟨.word m,.word a,.zero⟩
  let _ ← sub a nz true
  return z

def mul64 (a b : Nat) : M Pair := do
  let p := (← val a).toNat * (← val b).toNat
  let lo ← wire p.toUInt64
  let hi ← wire (p >>> 64).toUInt64
  modify fun s => {s with muls := ⟨.word a,.word b,.word lo,.word hi⟩ :: s.muls}
  return (lo,hi)

def wideVal (a : Pair) : M Nat := do
  return (← val a.1).toNat + 2^64 * (← val a.2).toNat

def splitWire (x : Nat) : M Pair := do return (← wire x.toUInt64,← wire (x >>> 64).toUInt64)

/-- Low 128 bits, or the full product when exact is set. For the latter,
each term above bit 127 and both high-word carries must be zero. -/
def product (a b : Pair) (exactProduct := false) : M Pair := do
  let (l,h) ← mul64 a.1 b.1
  let (x,c) ← mul64 a.1 b.2
  let (y,d) ← mul64 a.2 b.1
  if exactProduct then
    let (z,e) ← mul64 a.2 b.2
    for i in [c,d,z,e] do eq i 20
  return (l,← add (← add h x exactProduct) y exactProduct)

/-- Enforce r < d by lexicographic unsigned comparison. -/
def smaller (r d : Pair) : M Unit := do
  let high ← ltWire r.2 d.2
  let same ← isZero (← linear ((SlabLin.word r.2).xor (.word d.2)))
  let low ← ltWire r.1 d.1
  eq (← add high (← gate (.word same) (.word low)) true) 0

/-- A normal zero-divisor return of the certified divmod helper is
0/0 = (1,0). A nonzero dividend traps and has no success witness. -/
def division (n d : Pair) (zeroCertified : Bool) : M (Pair × Pair) := do
  let a ← wideVal n
  let b ← wideVal d
  if b == 0 then
    unless zeroCertified && a == 0 do throw "no certified normal zero-divisor return"
    for i in [n.1,n.2,d.1,d.2] do eq i 20
    return ((0,20),(20,20))
  let q ← splitWire (a / b)
  let r ← splitWire (a % b)
  let p ← product q d true
  let lo ← add p.1 r.1
  let carry ← ltWire lo r.1
  eq lo n.1
  eq (← add (← add p.2 r.2 true) carry true) n.2
  smaller r d
  return (q,r)

def circuit (s : Builder) : SlabCircuit :=
  {numWords := s.ws.size, pubIoWords := [], mulRows := s.muls.reverse
   andRows := [⟨.word 0,.const 1,.word 0⟩,.eqLin (.word 20) .zero,addCarryRow 0 19 20] ++ s.rows.reverse}

def bounded (s : Builder) : Bool :=
  let c := circuit s
  let ok := fun (a : SlabLin) => a.terms.all fun t => decide (t.1 < c.numWords)
  (c.allAndRows.all fun r => ok r.a && ok r.b && ok r.c) &&
    (c.mulRows.all fun r => ok r.lhs && ok r.rhs && ok r.lo && ok r.hi)

theorem bounded_sound {s : Builder} (h : bounded s = true) : (circuit s).WF := by
  simp only [bounded, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨by simp [circuit],?_,?_,by simp [circuit],by simp [circuit,SlabCircuit.allShoutReads]⟩
  · intro r hr
    obtain ⟨⟨a,b⟩,c⟩ := h.1 r hr
    exact ⟨a,b,c⟩
  · intro r hr
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h.2 r hr
    exact ⟨a,b,c,d⟩

def valid (s : Builder) : Bool :=
  let w := fun i => (s.ws.getD i 0).toBitVec
  bounded s && (((circuit s).allAndRows.all fun r => (r.a.eval w &&& r.b.eval w) == r.c.eval w) &&
    s.muls.all fun r => decide ((r.lhs.eval w).toNat * (r.rhs.eval w).toNat =
      (r.lo.eval w).toNat + 2^64 * (r.hi.eval w).toNat))

theorem valid_sound {s : Builder} (h : valid s = true) :
    (circuit s).Sat [] (fun i => (s.ws.getD i 0).toBitVec) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h := h.2
  refine ⟨rfl,(fun _ hk => by cases hk),?_,?_,?_⟩
  · intro r hr
    rw [SlabAndRow.Sat, h.1 r hr, BitVec.xor_self]
  · intro r hr
    exact h.2 r (List.mem_reverse.mp hr)
  · simp [circuit,SlabCircuit.allShoutReads]

theorem quotient_unique {n d q r : Nat} (eqn : n = q*d + r) (lt : r < d) :
    q = n/d ∧ r = n%d := by
  have pos : 0 < d := by omega
  rw [eqn,Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Arithmetic interpretation of the four Mul64 rows and two high limb
adds, when their high overflow and high-high product are constrained zero. -/
theorem full_product {a b c d lo hi x y top : Nat}
    (ll : a*c = lo + 2^64*hi) (lh : a*d = x) (hl : b*c = y)
    (hh : b*d = 0) (sum : hi+x+y = top) :
    (a+2^64*b)*(c+2^64*d) = lo + 2^64*top := by
  rw [Nat.add_mul, Nat.mul_add a, Nat.mul_add (2^64*b),
    Nat.mul_left_comm a (2^64) d, Nat.mul_assoc (2^64) b c,
    Nat.mul_assoc (2^64) b (2^64*d), Nat.mul_left_comm b (2^64) d,
    hh, ll, lh, hl]
  omega

/-- The wrap of the low limb contributes one carry to the high limb.
The two high-limb adds use addTopRow and therefore have no wrap. -/
theorem quotient_limbs {n0 n1 d0 d1 q0 q1 r0 r1 l h carry : Nat}
    (prod : (q0+2^64*q1)*(d0+2^64*d1) = l+2^64*h)
    (low : l+r0 = n0+2^64*carry) (high : h+r1+carry = n1)
    (lt : r0+2^64*r1 < d0+2^64*d1) :
    q0+2^64*q1 = (n0+2^64*n1)/(d0+2^64*d1) ∧
    r0+2^64*r1 = (n0+2^64*n1)%(d0+2^64*d1) := by
  refine quotient_unique ?_ lt
  rw [prod]
  omega

#tooth wrong_quotient :
    ∀ {n d q r : Nat}, q ≠ n/d → r < d → n ≠ q*d + r := by
  intro n d q r bad lt h
  exact bad (quotient_unique h lt).1

#tooth wrong_product :
    ∀ {a b lo hi : Nat}, a*b = lo + 2^64*hi → a*b ≠ lo + 2^64*(hi+1) := by
  intro a b lo hi h
  omega

theorem valid_wf {s : Builder} (h : valid s = true) : (circuit s).WF :=
  by
    simp only [valid, Bool.and_eq_true] at h
    exact bounded_sound h.1

#assert_std_axioms valid_wf valid_sound full_product quotient_limbs quotient_unique wrong_quotient wrong_product

/-- Exercise the actual word rows and reject a one-bit mutation of a
product and quotient. The dividend and divisor both use their high limb. -/
def mutantTests : Except String Unit := do
  let initial : Builder := {ws := #[1] ++ Array.replicate 18 0 ++ #[ones,0]}
  if valid {ws := #[]} then throw "accepted an invalid wire"
  let build : M (List Nat) := do
    let a ← splitWire (2^127 + 11111111)
    let b ← splitWire (2^68 + 19)
    let p ← product a b
    let (q,_) ← division a b false
    let _ ← division (20,20) (20,20) true
    let m ← lit ones
    let (q1,r1) ← division (20,0) (m,20) false
    unless (← wideVal q1) == 1 && (← wideVal r1) == 1 do throw "low carry"
    return [p.1,p.2,q.1,q.2,q1.1,q1.2,r1.1,r1.2]
  let (outputs,s) ← build.run initial
  unless valid s do throw "positive wide rows failed"
  for j in outputs do
    if valid {s with ws := s.ws.set! j (s.ws[j]! ^^^ 1)} then throw "accepted changed wide result"
  if let .ok _ := (division (0,20) (20,20) true).run initial then throw "accepted division trap"

end SolanaLift.TrjittBatch.Emit
