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
  -- Templates emit constraints even when dummy operands would trap.
  template : Bool := false
  roPorts : Ports := #[]
  stackPorts : Ports := #[]
  heapPorts : Ports := #[]
  cursor : Nat := 2
  rows : List SlabAndRow := []
  muls : List SlabMul64Row := []
  constants : Std.HashMap UInt64 Nat := Std.HashMap.ofList [(0,20),(1,0)]
  regs : Array Nat := (Array.range 11).map (· + 8)
  clobberedRegs : Std.HashSet Reg := {}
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
  clobberedCells : Std.HashSet UInt64 := {}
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

def reg (r : Reg) : M Nat := do
  if (← get).clobberedRegs.contains r then
    throw s!"read of helper-clobbered r{r}"
  return (← get).regs[r.toNat]!

def put (r : Reg) (w : Nat) : M Unit :=
  modify fun s => {s with
    regs := s.regs.set! r.toNat w
    clobberedRegs := s.clobberedRegs.erase r}

def clobberReg (r : Reg) : M Unit :=
  modify fun s => {s with
    regs := s.regs.set! r.toNat 20
    clobberedRegs := s.clobberedRegs.insert r}

def clobberCell (a : UInt64) : M Unit :=
  modify fun s => {s with
    localCells := s.localCells.erase a
    clobberedCells := s.clobberedCells.insert a}

/-- Pin a control-flow target or fixed direct-map base address to the
registration's path schedule. Dynamic data operands must never call `freeze`. -/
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

/-- Select `tVal` when `bit = 1` and `fVal` when `bit = 0` (`bit ∈ {0, 1}`). -/
def selectWire (bit tVal fVal : Nat) : M Nat := do
  let m ← sub 20 bit
  let bv ← val bit
  let tv ← val tVal
  let fv ← val fVal
  let res ← wire (if bv == 1 then tv else fv)
  row ⟨.word m, (SlabLin.word fVal).xor (.word tVal), (SlabLin.word res).xor (.word fVal)⟩
  return res

/-- Broadcast bit `i` of a 64-bit word to all 64 bits (`ones` if set, `0` if clear). -/
def bitMask (i : Fin 64) : SlabShiftOp :=
  .rsm ⟨(i.val + 1) % 64, Nat.mod_lt _ (by omega)⟩ ⟨63, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨63, by decide⟩⟩

/-- Dynamic barrel shifter over the low `bits` (`≤ 6`) bits of `y`, using
one `SlabAndRow` per bit and zero operand freezing. -/
def barrelShift (x y : Nat) (bits : Nat) (mkOp : UInt8 → SlabShiftOp) : M Nat := do
  let mut acc := x
  let yv ← val y
  for i in [:bits] do
    let d : UInt8 := (1 <<< i).toUInt8
    let op := mkOp d
    let cv ← val acc
    let nv := if ((yv >>> i.toUInt64) &&& 1) == 1 then UInt64.ofBitVec (op.eval cv.toBitVec) else cv
    let next ← wire nv
    let bi : Fin 64 := ⟨i % 64, Nat.mod_lt _ (by omega)⟩
    row ⟨.shift y (bitMask bi), (SlabLin.word acc).xor (.shift acc op),
         (SlabLin.word next).xor (.word acc)⟩
    acc := next
  return acc

/-- Dynamic byte-swap / zero-extend linear form for all 6 `EndianKind`s:
zero `mulRows`, zero `freeze`. -/
def endianLin (k : EndianKind) (x : Nat) : SlabLin :=
  match k with
  | .le16 => SlabLin.shift x (.rsm ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨15, by decide⟩⟩)
  | .le32 => SlabLin.shift x (.rsm ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨31, by decide⟩⟩)
  | .le64 => SlabLin.word x
  | .be16 =>
    (SlabLin.shift x (.rsm ⟨56, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨8, by decide⟩, ⟨7, by decide⟩⟩)).xor
    (SlabLin.shift x (.rsm ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨7, by decide⟩⟩))
  | .be32 =>
    ((SlabLin.shift x (.rsm ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨7, by decide⟩⟩)).xor
     (SlabLin.shift x (.rsm ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨8, by decide⟩, ⟨7, by decide⟩⟩))).xor
    ((SlabLin.shift x (.rsm ⟨56, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨16, by decide⟩, ⟨7, by decide⟩⟩)).xor
     (SlabLin.shift x (.rsm ⟨40, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨24, by decide⟩, ⟨7, by decide⟩⟩)))
  | .be64 =>
    ((SlabLin.shift x (.rsm ⟨56, by decide⟩ ⟨0, by decide⟩ ⟨5, ⟨0, by decide⟩, ⟨7, by decide⟩⟩)).xor
     (SlabLin.shift x (.rsm ⟨40, by decide⟩ ⟨0, by decide⟩ ⟨5, ⟨8, by decide⟩, ⟨7, by decide⟩⟩))).xor
    ((SlabLin.shift x (.rsm ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨5, ⟨16, by decide⟩, ⟨7, by decide⟩⟩)).xor
     (SlabLin.shift x (.rsm ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨5, ⟨24, by decide⟩, ⟨7, by decide⟩⟩)))

def endian (k : EndianKind) (x : Nat) : M Nat := do
  if k == .le64 then return x
  linear (endianLin k x)

def mul64 (a b : Nat) : M Pair := do
  let p := (← val a).toNat * (← val b).toNat
  let lo ← wire p.toUInt64
  let hi ← wire (p >>> 64).toUInt64
  modify fun s => {s with muls := ⟨.word a,.word b,.word lo,.word hi⟩ :: s.muls}
  return (lo,hi)

/-- Signed 64×64 -> high 64-bit product `⌊sext(a) * sext(b) / 2^64⌋ mod 2^64`. -/
def shmul64 (a b : Nat) : M Nat := do
  let (_, hi) ← mul64 a b
  let corrA ← gate (.shift a (.sar 63)) (.word b)
  let corrB ← gate (.shift b (.sar 63)) (.word a)
  sub (← sub hi corrA) corrB

/-- Unsigned 64-bit Euclidean division `(q, r)` with `q * d + r = n` and
`r < d` (which forces `d ≠ 0`). Uses 1 `SlabMul64Row` and zero freezing. -/
def div64 (n d : Nat) : M Pair := do
  let a ← val n
  let b ← val d
  if b == 0 && !(← get).template then throw "division by zero"
  let q ← wire (a / b)
  let r ← wire (a % b)
  let (lo, hi) ← mul64 q d
  eq hi 20
  eq (← add lo r true) n
  eq (← ltWire r d) 0
  return (q, r)

/-- Signed truncating division `(q, r)` (64-bit when `!small`, 32-bit
sign-extended in `n, d` when `small`), trapping on `d = 0` or `INT_MIN / -1`. -/
def sdiv64 (small : Bool) (n d : Nat) : M Pair := do
  let a ← val n
  let b ← val d
  if b == 0 && !(← get).template then throw "signed division by zero"
  let minVal : UInt64 := if small then 0xffffffff80000000 else 0x8000000000000000
  if a == minVal && b == ones && !(← get).template then throw "signed division overflow"
  let mx ← linear (.shift n (.sar 63))
  let my ← linear (.shift d (.sar 63))
  let ax ← sub (← linear ((SlabLin.word n).xor (.word mx))) mx
  let ay ← sub (← linear ((SlabLin.word d).xor (.word my))) my
  let (uq, ur) ← div64 ax ay
  let mq ← linear ((SlabLin.word mx).xor (.word my))
  let q ← sub (← linear ((SlabLin.word uq).xor (.word mq))) mq
  let r ← sub (← linear ((SlabLin.word ur).xor (.word mx))) mx
  let qSign : SlabLin :=
    if small then .shift q (.rsm ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    else .shift q (.srl 63)
  row ⟨qSign, (SlabLin.word 19).xor (.shift mq (.srl 63)), .zero⟩
  return (q, r)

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

private theorem allOnes64_getLsbD : ∀ b : Fin 64, (BitVec.allOnes 64).getLsbD b.val = true := by decide

/-- `bitMask i` broadcasts bit `i` of `x` to every bit of the word. -/
theorem bitMask_eval (i : Fin 64) (x : BitVec 64) :
    (bitMask i).eval x = if x.getLsbD i.val then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [SlabShiftOp.getLsbD_eval _ _ b hb]
  simp only [bitMask, SlabShiftOp.src, MaskCode.bit, MaskCode.period,
    show ((6 : Fin 7) : Nat) = 6 from rfl]
  have hmod : (b + 64 - 0) % 2 ^ 6 ≤ 63 := by omega
  have hmin : min (b + 63) 63 = 63 := by omega
  have hidx : (63 + (i.val + 1) % 64) % 64 = i.val := by
    have := i.isLt; omega
  simp only [hmod, decide_true, ↓reduceIte, Option.elim, hmin, hidx]
  cases x.getLsbD i.val
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
  · simp only [↓reduceIte]; exact (allOnes64_getLsbD ⟨b, hb⟩).symm

/-- One stage of `barrelShift` applies `op` to `w acc` iff bit `i` of `w y` is set. -/
theorem barrelStep_sound {w : Nat → BitVec 64} {y acc next : Nat} {i : Fin 64} {op : SlabShiftOp}
    (h : (⟨.shift y (bitMask i), (SlabLin.word acc).xor (.shift acc op),
          (SlabLin.word next).xor (.word acc)⟩ : SlabAndRow).Sat w) :
    w next = if (w y).getLsbD i.val then op.eval (w acc) else w acc := by
  simp only [SlabAndRow.Sat, eval_shift, eval_xor, eval_word, bitMask_eval] at h
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hbit := congrArg (fun v => v.getLsbD b) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
  cases hy : (w y).getLsbD i.val <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
  · rw [BitVec.getLsbD_zero] at hbit
    simp only [Bool.false_and, Bool.false_xor] at hbit
    revert hbit
    cases (w next).getLsbD b <;> cases (w acc).getLsbD b <;> decide
  · rw [allOnes64_getLsbD ⟨b, hb⟩] at hbit
    revert hbit
    cases (w next).getLsbD b <;> cases (w acc).getLsbD b <;> cases (op.eval (w acc)).getLsbD b <;> decide

#tooth wrong_quotient :
    ∀ {n d q r : Nat}, q ≠ n/d → r < d → n ≠ q*d + r := by
  intro n d q r bad lt h
  exact bad (quotient_unique h lt).1

#tooth wrong_product :
    ∀ {a b lo hi : Nat}, a*b = lo + 2^64*hi → a*b ≠ lo + 2^64*(hi+1) := by
  intro a b lo hi h
  omega

#tooth wrong_barrel_step :
    ∀ {w : Nat → BitVec 64} {y acc next : Nat} {i : Fin 64} {op : SlabShiftOp},
      w next ≠ (if (w y).getLsbD i.val then op.eval (w acc) else w acc) →
      ¬ (⟨.shift y (bitMask i), (SlabLin.word acc).xor (.shift acc op),
          (SlabLin.word next).xor (.word acc)⟩ : SlabAndRow).Sat w := by
  intro w y acc next i op bad sat
  exact bad (barrelStep_sound sat)

theorem valid_wf {s : Builder} (h : valid s = true) : (circuit s).WF :=
  by
    simp only [valid, Bool.and_eq_true] at h
    exact bounded_sound h.1

#assert_std_axioms valid_wf valid_sound full_product quotient_limbs quotient_unique
  bitMask_eval barrelStep_sound wrong_quotient wrong_product wrong_barrel_step

/-- Exercise the actual word rows (128-bit mul/div, 64-bit unsigned & signed
div/mod, signed high mul, all 6 endianness ops, and dynamic barrel shifts)
and reject one-bit mutations of every output wire as well as traps. -/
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
    -- Dynamic 64-bit unsigned division and remainder
    let dn ← wire 0xfedcba9876543210
    let dd ← wire 0x0000123456789abc
    let (dq, dr) ← div64 dn dd
    unless (← val dq) == 0xfedcba9876543210 / 0x0000123456789abc &&
           (← val dr) == 0xfedcba9876543210 % 0x0000123456789abc do throw "div64 mismatch"
    -- Dynamic 64-bit signed division and remainder (negative dividend & divisor)
    let sn ← wire (Int64.toUInt64 (-123456789012345))
    let sd ← wire (Int64.toUInt64 9876543)
    let (sq, sr) ← sdiv64 false sn sd
    unless some (← val sq) == evalAlu64 .v2 .sdiv false (← val sn) (← val sd) &&
           some (← val sr) == evalAlu64 .v2 .smod false (← val sn) (← val sd) do throw "sdiv64 mismatch"
    -- Signed high multiply on negative operands
    let sh ← shmul64 sn sd
    unless some (← val sh) == evalAlu64 .v2 .shmul false (← val sn) (← val sd) do throw "shmul64 mismatch"
    -- Dynamic endianness (all 6 variants, zero freeze)
    let ev ← wire 0x0123456789abcdef
    let mut eOuts : List Nat := []
    for k in [EndianKind.le16, .le32, .be16, .be32, .be64] do
      let ew ← endian k ev
      unless (← val ew) == evalEndian k 0x0123456789abcdef do throw s!"endian mismatch {repr k}"
      eOuts := ew :: eOuts
    -- Dynamic barrel shifts (lsh, rsh, arsh)
    let sv ← wire 0x8123456789abcdef
    let sa ← wire 19
    let bl ← barrelShift sv sa 6 .sll
    let br ← barrelShift sv sa 6 .srl
    let ba ← barrelShift sv sa 6 .sar
    unless (← val bl) == ((0x8123456789abcdef : UInt64) <<< 19) &&
           (← val br) == ((0x8123456789abcdef : UInt64) >>> 19) &&
           (← val ba) == arsh64 0x8123456789abcdef 19 do throw "barrelShift mismatch"
    return [p.1,p.2,q.1,q.2,q1.1,q1.2,r1.1,r1.2,dq,dr,sq,sr,sh,bl,br,ba] ++ eOuts
  let (outputs,s) ← build.run initial
  unless valid s do throw "positive wide/dynamic rows failed"
  -- Verify all-zero padding lane satisfies every circuit constraint
  let zeros : Builder := {s with ws := Array.replicate s.ws.size 0}
  unless valid zeros do throw "all-zero padding lane rejected"
  for j in outputs do
    if valid {s with ws := s.ws.set! j (s.ws[j]! ^^^ 1)} then
      throw s!"accepted changed output wire {j}"
  if let .ok _ := (division (0,20) (20,20) true).run initial then throw "accepted division trap"
  if let .ok _ := (div64 0 20).run initial then throw "accepted div64 by zero"
  let minCheck : M Unit := do
    let mn ← wire 0x8000000000000000
    let neg1 ← wire ones
    let _ ← sdiv64 false mn neg1
  if let .ok _ := minCheck.run initial then throw "accepted INT64_MIN / -1"

end SolanaLift.TrjittBatch.Emit
