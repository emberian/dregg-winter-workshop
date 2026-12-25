-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Syntax

/-!
# Writing programs

A program is written in `Build`, with `do`: `let x ← val e` names a value, `let r ← var e` a variable that `r.set`
changes, `require c n` refuses with the code `n`, and `when`, `cond`, `loop` and `choose` are the control flow. What comes
out is an `S`, so none of this is part of what is trusted or proved.

`accounts` checks what the program was called with against an `AccountSpec` for each account and the length of the
instruction data, and gives the places of the accounts and of the data. The runtime lays its input out one account after
another; where the length of every account before a place is fixed, the place is a fixed offset, and where one is not,
its address is computed.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

structure Builder where
  next : Nat := 3
  code : List S := []

abbrev Build := StateM Builder

def emit (s : S) : Build Unit := modify fun b => { b with code := s :: b.code }

structure Ref where
  x : Var

instance : Coe Ref E := ⟨fun r => .var r.x⟩
instance (n : Nat) : OfNat E n := ⟨.lit (.ofNat n)⟩
instance : Add E := ⟨.bin .add⟩
instance : Sub E := ⟨.bin .sub⟩
instance : Mul E := ⟨.bin .mul⟩
instance : Div E := ⟨.bin .div⟩
instance : Mod E := ⟨.bin .mod⟩
instance : AndOp E := ⟨.bin .and⟩
instance : OrOp E := ⟨.bin .or⟩
instance : XorOp E := ⟨.bin .xor⟩
instance : ShiftLeft E := ⟨.bin .shl⟩
instance : ShiftRight E := ⟨.bin .shr⟩
instance : Min E := ⟨.min⟩
instance : Max E := ⟨.max⟩

infixl:65 " +% " => E.bin Bin.wadd
infixl:65 " -% " => E.bin Bin.wsub
infixl:70 " *% " => E.bin Bin.wmul
infix:50 " =. " => C.cmp JmpCond.eq
infix:50 " ≠. " => C.cmp JmpCond.ne
infix:50 " <. " => C.cmp JmpCond.lt
infix:50 " ≤. " => C.cmp JmpCond.le
infix:50 " >. " => C.cmp JmpCond.gt
infix:50 " ≥. " => C.cmp JmpCond.ge
infixr:35 " &&. " => C.and
infixr:30 " ||. " => C.or

/-- `a * b / d` over the integers, rounded down, rounded up, and the largest integer below it. -/
def muldiv (a b d : E) : E := .md .down a b d
def muldivUp (a b d : E) : E := .md .up a b d
def muldivStrict (a b d : E) : E := .md .up a b d - 1

def var (e : E) : Build Ref := do
  let x := (← get).next
  set { (← get) with next := x + 1 }
  emit (.set x e)
  return ⟨x⟩

def val (e : E) : Build E := do let r ← var e; return r

def Ref.set (r : Ref) (e : E) : Build Unit := emit (.set r.x e)

def require (c : C) (code : Nat := 1) : Build Unit := emit (.req c code)
def reject (code : Nat := 1) : Build Unit := emit (.reject code)
def accept : Build Unit := emit .accept

/-- The statements of `b`, apart. -/
def block (b : Build Unit) : Build S := do
  let s ← get
  set { s with code := [] }
  b
  let t ← get
  set { t with code := s.code }
  return .all t.code.reverse

def cond (c : C) (t f : Build Unit) : Build Unit := do
  let t ← block t
  let f ← block f
  emit (.ite c t f)

def when (c : C) (t : Build Unit) : Build Unit := cond c t (pure ())

def loop (c : C) (b : Build Unit) : Build Unit := do emit (.while c (← block b))

/-- The body, and again as long as the condition holds after it. -/
def again (b : Build Unit) (c : C) : Build Unit := do emit (.repeat (← block b) c)

/-- The arm with the value's number. -/
def choose (e : E) (l : List (Nat × Build Unit)) (other : Build Unit := reject) : Build Unit := do
  let x ← var e
  let arms ← l.mapM fun (n, b) => return (n, ← block b)
  let d ← block other
  emit (arms.foldr (fun (n, a) r => .ite (.cmp .eq (.var x.x) (.lit (.ofNat n))) a r) d)

/-- A function of the runtime. -/
def syscall (name : UInt32) (args : List E) : Build E := do
  let x := (← get).next
  set { (← get) with next := x + 1 }
  emit (.sys x name args)
  return .var x

/-! ## Accounts -/

/-- A place in memory: an address in a variable, and an offset. -/
structure Place where
  base : Var
  off : Nat

def Place.at_ (p : Place) (n : Nat) : Place := { p with off := p.off + n }
def Place.u8 (p : Place) (n : Nat := 0) : E := .ld .b1 p.base (p.off + n)
def Place.u16 (p : Place) (n : Nat := 0) : E := .ld .b2 p.base (p.off + n)
def Place.u32 (p : Place) (n : Nat := 0) : E := .ld .b4 p.base (p.off + n)
def Place.u64 (p : Place) (n : Nat := 0) : E := .ld .b8 p.base (p.off + n)
def Place.put (p : Place) (n : Nat) (e : E) (w : MemWidth := .b8) : Build Unit := emit (.st w p.base (p.off + n) e)
/-- The address, for the runtime's functions or an element that is computed. -/
def Place.addr (p : Place) (n : Nat := 0) : E := .bin .wadd (.var p.base) (.lit (.ofNat (p.off + n)))

/-- The 32 bytes at the two places are the same. -/
def sameKey (p q : Place) (code : Nat) : Build Unit := for i in [0, 8, 16, 24] do require (p.u64 i =. q.u64 i) code

/-- Element `i`, of `size` bytes, of a list of `n` at `p`; refuses where there is none. -/
def Place.item (p : Place) (size : Nat) (i n : E) (code : Nat := 1) : Build Place := do
  require (i <. n) code
  let r ← var (p.addr +% i *% .lit (.ofNat size))
  return ⟨r.x, 0⟩

structure AccountSpec where
  /-- The length of the data; `none` for any. -/
  size : Option Nat := none
  signer : Bool := false
  writable : Bool := false
  /-- The program owns it. -/
  owned : Bool := false
  deriving Repr, Inhabited

structure Account where
  key : Place
  owner : Place
  lamports : Place
  len : E
  data : Place

/-- The room the runtime leaves after an account's data. -/
abbrev spare : Nat := 10240

/-- The next place where `n` more bytes can be reached with an instruction's offset. -/
def Place.near (p : Place) (n : Nat) : Build Place := do
  if p.off + n < 32768 then return p
  let r ← var p.addr
  return ⟨r.x, 0⟩

/-- One account at `p`, and the place after it. The first can be no repetition of an earlier one. -/
def account (s : AccountSpec) (first : Bool) (p : Place) (code : Nat) : Build (Account × Place) := do
  let p ← p.near (88 + s.size.getD 0)
  unless first do require (p.u8 =. 0xff) code
  if s.signer then require (p.u8 1 ≠. 0) code
  if s.writable then require (p.u8 2 ≠. 0) code
  let a (len : E) : Account := ⟨p.at_ 8, p.at_ 40, p.at_ 72, len, p.at_ 88⟩
  match s.size with
  | some n =>
    require (p.u64 80 =. .lit (.ofNat n)) code
    return (a (.lit (.ofNat n)), p.at_ (88 + (n + 7) / 8 * 8 + spare + 8))
  | none =>
    let n ← val (p.u64 80)
    -- What the runtime admits, so that the sum below is no other address.
    require (n ≤. 10485760) code
    let r ← var ((p.addr (88 + spare + 8 + 7) +% n) &&& .lit 0xfffffffffffffff8)
    return (a n, ⟨r.x, 0⟩)

structure Called where
  accounts : Array Account
  /-- The instruction data and its length. -/
  data : Place
  len : E
  program : Place

/-- The accounts and the instruction data, checked. Code `c + i` is for account `i`, and `c + 100` for the rest. -/
def accounts (specs : List AccountSpec) (size : Option Nat) (c : Nat := 1) : Build Called := do
  require (Place.u64 ⟨vIn, 0⟩ =. .lit (.ofNat specs.length)) (c + 100)
  let mut p : Place := ⟨vIn, 8⟩
  let mut as := #[]
  for (s, i) in specs.zipIdx do
    let (a, q) ← account s (i == 0) p (c + i)
    p := q
    as := as.push a
  p ← p.near (8 + size.getD 0 + 32)
  let len ← match size with
    | some n => do require (p.u64 =. .lit (.ofNat n)) (c + 100); pure (E.lit (.ofNat n))
    | none => do let n ← val p.u64; require (n ≤. 10240) (c + 100); pure n
  let data := p.at_ 8
  let program ← match size with
    | some n => pure (data.at_ n)
    | none => do let r ← var (data.addr +% len); pure ⟨r.x, 0⟩
  for (s, i) in specs.zipIdx do
    if s.owned then if let some a := as[i]? then sameKey a.owner program (c + i)
  return ⟨as, data, len, program⟩

structure Program where
  /-- The variables are below this. -/
  vars : Nat
  body : S

def program (b : Build Unit) : Program :=
  let (_, s) := b.run {}
  ⟨s.next, .all s.code.reverse⟩

end SolanaLift.Surface
