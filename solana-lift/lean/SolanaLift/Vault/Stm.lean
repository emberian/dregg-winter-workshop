-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Code

/-!
# Statements over memory, compiled to sBPF

A handler of the vault program reads words of memory, compares them, writes words and calls the runtime. `Stm` says that and no more: its
state is the memory, and the registers are the compiler's scratch, so that nothing of a statement's meaning is in one. An expression is evaluated into a register
with the registers above it free (`E.code`), a statement leaves every register as it likes (`Stm.code`).

A statement that refuses ends the program with an access of an address where nothing is, `refuseAt + n`, and `n` says which check it was: the runtime logs the
address. Were something there, the division by zero after it ends the program. Nothing that a refused transaction wrote stands, so where in a handler a check comes is a matter of taste.
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- What two words make. -/
inductive Bop where
  | add | sub | mul | and | or | xor | lsh | rsh
  deriving Repr, DecidableEq, Inhabited

def Bop.alu : Bop → AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .and => .and | .or => .or | .xor => .xor | .lsh => .lsh | .rsh => .rsh

/-- A word: a constant, `w` bytes at an address and an offset, or two words' sum, product and so on. -/
inductive E where
  | lit (v : UInt64)
  | ld (w : MemWidth) (a : E) (o : Nat)
  | bin (op : Bop) (a b : E)
  deriving Repr, DecidableEq, Inhabited

instance : Coe UInt64 E := ⟨.lit⟩
instance (n : Nat) : OfNat E n := ⟨.lit (.ofNat n)⟩
instance : Add E := ⟨.bin .add⟩
instance : Sub E := ⟨.bin .sub⟩
instance : Mul E := ⟨.bin .mul⟩

/-- Registers above the first that an expression takes. -/
def E.need : E → Nat
  | .lit _ => 0
  | .ld _ a _ => a.need
  | .bin _ a b => max a.need (b.need + 1)

/-- The low half of a word as an immediate, and whether the machine, which extends its sign, reads the word from it. -/
def half (v : UInt64) : Int32 := v.toUInt32.toInt32
def isShort (v : UInt64) : Bool := sext32To64 (half v) == v

/-- A constant into a register: one slot where it is short, two where it is not. -/
def litCode (r : Reg) (v : UInt64) : Insn := if isShort v then movi r (half v) else const r v

/-- A short constant, as an immediate. -/
def E.imm? : E → Option Int32
  | .lit v => if isShort v then some (half v) else none
  | _ => none

/-- The operation with a short constant for its second word. The machine's own subtraction of an immediate is the other way round. -/
def Bop.imm? (op : Bop) (b : E) : Option (AluOp × Int32) :=
  match op, b with
  | .sub, .lit v => (E.lit (0 - v)).imm?.map (.add, ·)
  | .sub, _ => none
  | op, b => b.imm?.map (op.alu, ·)

/-- `e` into register `k`; those above `k` are free. -/
def E.code (k : Nat) : E → List Insn
  | .lit v => [litCode (.ofNat k) v]
  | .ld w a o => a.code k ++ [.ldx w (.ofNat k) (.ofNat k) (.ofNat o)]
  | .bin op a b => a.code k ++ match op.imm? b with
    | some (o, i) => [.alu64Imm o (.ofNat k) i]
    | none => b.code (k + 1) ++ [.alu64Reg op.alu (.ofNat k) (.ofNat (k + 1))]

/-- A comparison of two words. -/
structure Test where
  op : JmpCond
  a : E
  b : E
  deriving Repr, DecidableEq, Inhabited

def refuseAt : UInt64 := 0xdead00000000

inductive Stm where
  | skip
  /-- The low bytes of `v` at `a + o`. -/
  | st (w : MemWidth) (a : E) (o : Nat) (v : E)
  /-- The runtime's function of this name, of at most five words. A result other than zero ends the program. -/
  | sys (name : UInt32) (args : List E)
  | refuse (n : Nat)
  | seq (a b : Stm)
  /-- `s`, unless the test holds. -/
  | unless (t : Test) (s : Stm)
  /-- `s`, and again as long as the test holds after it. -/
  | loop (s : Stm) (t : Test)
  /-- The function of this number. What it takes and gives is in memory. -/
  | call (f : Nat)
  /-- Instructions one after another that read no register before they write it. -/
  | raw (is : List Insn)
  deriving Repr, Inhabited, DecidableEq

instance : Append Stm := ⟨.seq⟩

def Stm.all : List Stm → Stm
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (.all ss)

def Test.code (t : Test) : List Insn := t.a.code 1 ++ match t.b.imm? with
  | some _ => []
  | none => t.b.code 2
def Test.cond (t : Test) : Cond := ⟨t.op, r1, match t.b.imm? with
  | some i => .imm i
  | none => .reg r2⟩

/-- The arguments, each into its register. -/
def argsCode (k : Nat) : List E → List Insn
  | [] => []
  | e :: es => e.code k ++ argsCode (k + 1) es

def refuseCode (n : Nat) : Code := .ops [const r1 (refuseAt + .ofNat n), ld64 r1 r1 0, movi r2 0, .alu64Reg .div r1 r2]

def Stm.code : Stm → Code
  | .skip => .ops []
  | .st w a o v => .ops (a.code 1 ++ v.code 2 ++ [.stx w r1 r2 (.ofNat o)])
  | .sys name args => .seq (.ops (argsCode 1 args ++ [.callSyscall name])) (.unless ⟨.eq, r0, .imm 0⟩ (refuseCode 0))
  | .refuse n => refuseCode n
  | .seq a b => .seq a.code b.code
  | .unless t s => .seq (.ops t.code) (.unless t.cond s.code)
  | .loop s t => .loop (.seq s.code (.ops t.code)) t.cond
  | .call f => .call f
  | .raw is => .ops is

/-- The register `r` is one of the eleven, and written before. -/
def known (d : List Reg) (r : Reg) : Bool := r < 11 && d.contains r

/-- The instructions are of the few kinds that go on at the next one, and read what is in `d` or was written since. -/
def closed : List Reg → List Insn → Bool
  | _, [] => true
  | d, .alu64Imm op r _ :: is => r < 11 && op != .div && op != .mod && (op == .mov || known d r) && closed (r :: d) is
  | d, .alu64Reg op r s :: is => r < 11 && known d s && op != .div && op != .mod && (op == .mov || known d r) && closed (r :: d) is
  | d, .lddw r _ :: is => r < 11 && closed (r :: d) is
  | d, .ldx _ r s _ :: is => r < 11 && known d s && closed (r :: d) is
  | d, .stx _ r s _ :: is => known d r && known d s && closed d is
  | _, _ => false

/-- Offsets fit their field and expressions their registers. -/
def E.ok (k : Nat) (e : E) : Bool := k + e.need < 10 && go e
where go : E → Bool
  | .lit _ => true
  | .ld _ a o => go a && o < 32768
  | .bin _ a b => go a && go b

def Stm.ok : Stm → Bool
  | .skip | .refuse _ | .call _ => true
  | .st _ a o v => a.ok 1 && v.ok 2 && o < 32768
  | .sys _ args => args.length ≤ 5 && (args.zipIdx 1).all fun (e, k) => e.ok k
  | .seq a b => a.ok && b.ok
  | .unless t s | .loop s t => t.a.ok 1 && t.b.ok 2 && s.ok
  | .raw is => closed [] is

/-! ## How they are written -/

namespace Kit

def w8 (a : E) (o : Nat := 0) : E := .ld .b8 a o
def w4 (a : E) (o : Nat := 0) : E := .ld .b4 a o
def w2 (a : E) (o : Nat := 0) : E := .ld .b2 a o
def w1 (a : E) (o : Nat := 0) : E := .ld .b1 a o
def eq (a b : E) : Test := ⟨.eq, a, b⟩
def ne (a b : E) : Test := ⟨.ne, a, b⟩
def lt (a b : E) : Test := ⟨.lt, a, b⟩
def le (a b : E) : Test := ⟨.le, a, b⟩

/-- The other way. -/
def _root_.SolanaLift.Vault.Test.not (t : Test) : Test :=
  { t with op := match t.op with
    | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le
    | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle | .set => .set }

/-- Go on only where one of the tests holds. -/
def need (n : Nat) (ts : List Test) : Stm := ts.foldr .unless (.refuse n)
/-- Go on only where the test holds. -/
def must (n : Nat) (t : Test) : Stm := .unless t (.refuse n)
def when (t : Test) (s : Stm) : Stm := .unless t.not s

/-- `n` bytes at `a` as words and what is left of one: width and place of each. -/
def pieces (n : Nat) : List (MemWidth × Nat) :=
  let m := n / 8 * 8
  (List.range (n / 8)).map (fun i => (.b8, 8 * i)) ++
  (if n % 8 ≥ 4 then [(.b4, m)] else []) ++
  (if n % 4 ≥ 2 then [(.b2, m + n % 8 / 4 * 4)] else []) ++
  (if n % 2 = 1 then [(.b1, n - 1)] else [])

/-- The `n` bytes at `b` go to `a`. The two do not overlap. -/
def copy (n : Nat) (a b : E) (oa ob : Nat := 0) : Stm := .all <| (pieces n).map fun (w, o) => .st w a (oa + o) (.ld w b (ob + o))
def zero (n : Nat) (a : E) (oa : Nat := 0) : Stm := .all <| (pieces n).map fun (w, o) => .st w a (oa + o) 0
/-- The `n` bytes at `a` are those at `b`. -/
def same (r n : Nat) (a b : E) (oa ob : Nat := 0) : Stm := .all <| (pieces n).map fun (w, o) => must r (eq (.ld w a (oa + o)) (.ld w b (ob + o)))
/-- The `n` bytes at `a` are not all zero, for few enough words. -/
def nonzero (r n : Nat) (a : E) (oa : Nat := 0) : Stm := need r <| (pieces n).map fun (w, o) => ne (.ld w a (oa + o)) 0
/-- The `n` bytes at `a` are not all those at `b`. -/
def differ (r n : Nat) (a b : E) (oa ob : Nat := 0) : Stm := need r <| (pieces n).map fun (w, o) => ne (.ld w a (oa + o)) (.ld w b (ob + o))
def allZero (r n : Nat) (a : E) (oa : Nat := 0) : Stm := .all <| (pieces n).map fun (w, o) => must r (eq (.ld w a (oa + o)) 0)

/-- The word at `a` with its most significant byte first. -/
def be64 (a : E) (o : Nat := 0) : E := (List.range 7).foldl (fun e i => .bin .or (.bin .lsh e 8) (w1 a (o + i + 1))) (w1 a o)
def putBe64 (a : E) (o : Nat) (v : E) : Stm := .all <| (List.range 8).map fun i => .st .b1 a (o + i) (.bin .rsh v (.lit (.ofNat (56 - 8 * i))))

/-- The bytes of a string as a word. -/
def word (s : String) : UInt64 := s.toUTF8.data.toList.zipIdx.foldl (fun w (b, i) => w ||| b.toUInt64 <<< (.ofNat (8 * i))) 0

end Kit
end SolanaLift.Vault
