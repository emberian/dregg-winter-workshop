-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Exec

/-!
# Statements over memory, compiled to sBPF

A handler of the vault program reads words of memory, compares them, writes words and calls the runtime. `Stm` says that and no more: its
state is the memory, and the registers are the compiler's scratch, so that nothing of a statement's meaning is in one. An expression is evaluated into a register
with the registers above it free (`E.code`), a statement leaves every register as it likes (`Stm.code`).

A statement that refuses returns from its function with a number in `r0` that says which check it was (`refusal`), and whoever called it returns with the same number: it is the
transaction's error. Nothing that a refused transaction wrote stands, so where in a handler a check comes is a matter of taste.
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- What two words make. -/
inductive Bop where
  | add | sub | mul | and | or | xor | lsh | rsh
  /-- To the right, with the sign. -/
  | arsh
  /-- There is none by zero: the program ends. -/
  | div | mod
  deriving Repr, DecidableEq, Inhabited

def Bop.alu : Bop → AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .and => .and | .or => .or | .xor => .xor | .lsh => .lsh | .rsh => .rsh
  | .arsh => .arsh | .div => .div | .mod => .mod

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

/-- A short constant, as an immediate. -/
def E.imm? : E → Option Int32
  | .lit v => if isShort v then some (half v) else none
  | _ => none

/-- An addition of a constant to an address, as an offset with the one that is there. -/
def Bop.shift (op : Bop) (b : E) (o : Nat) : Option Nat :=
  match op, b with
  | .add, .lit n => if n.toNat + o < 32768 then some (n.toNat + o) else none
  | _, _ => none

/-- The operation with a short constant for its second word. The machine's own subtraction of an immediate is the other way round. -/
def Bop.imm? (op : Bop) (b : E) : Option (AluOp × Int32) :=
  match op, b with
  | .sub, .lit v => (E.lit (0 - v)).imm?.map (.add, ·)
  | .sub, _ => none
  | .div, b | .mod, b => (b.imm?.filter (· != 0)).map (op.alu, ·)
  | op, b => b.imm?.map (op.alu, ·)

/-! ## What the registers have

The compiler keeps account of words that registers have already: `r9` has the start of the heap, `r6`, `r7` and `r8` have addresses that were read from memory, and the others what was
last written to them, if it is a constant. A field of the heap is then one instruction, and so is one of an account whose address was read a moment ago. A store that may change what an
address was read from ends that (`Cache.after`), and so does whatever the runtime or another function writes. -/

/-- Registers, each with an expression whose word it has. -/
abbrev Cache := List (Reg × E)

/-- Where the heap starts, and what `r9` has whenever a function starts. -/
def heapStart : UInt64 := 0x300000000
def Cache.start : Cache := [(r9, .lit heapStart)]

/-- The register that has the word of `e`. -/
def Cache.find (C : Cache) (e : E) : Option Reg := (C.find? fun x => x.2 == e).map (·.1)
def Cache.drop (C : Cache) (r : Reg) : Cache := C.filter fun x => x.1 != r

/-- A constant into a register: one slot where it is short, or a short way from the one that is there, and two where it is not. -/
def Cache.lit (C : Cache) (r : Reg) (v : UInt64) : Insn :=
  if isShort v then movi r (half v) else
  match C.findSome? fun
    | (q, .lit h) => if q == r && isShort (v - h) then some (half (v - h)) else none
    | _ => none with
  | some i => addi r i
  | none => const r v

/-- The register for the next address: one that has none, or the one that has had its own for longest. -/
def Cache.next (C : Cache) : Reg :=
  if !C.any (·.1 == r6) then r6 else if !C.any (·.1 == r7) then r7 else if !C.any (·.1 == r8) then r8
  else ((C.reverse.find? fun x => 6 ≤ x.1 && x.1 < r9).map (·.1)).getD r6

/-- A field at a constant address, from the register that has one a little below it. -/
def Cache.near (C : Cache) (a : E) (o : Nat) : Option (Reg × Nat) :=
  match a with
  | .lit v => C.findSome? fun
    | (r, .lit h) => let d := (v - h).toNat + o; if d < 32768 then some (r, d) else none
    | _ => none
  | _ => none

/-- What evaluating an expression comes to: the instructions, what the registers have after them, and the register that has the word, or an address that far below it. -/
structure Got where
  is : List Insn
  C : Cache
  r : Reg
  d : Nat := 0

/-- The word of `r` into `k`, after `is`. -/
def intoReg (k : Nat) (is : List Insn) (r : Reg) : List Insn := if r == .ofNat k then is else is ++ [mov (.ofNat k) r]

/-- `e` is evaluated into `k`, with the registers above it free up to `r5`, or is where the `Cache` has it. With `at_ = some o` what is wanted is the address `e + o`: a constant of it goes
to the offset of the instruction that uses it, and an address that is read from memory stays in a register. -/
def E.comp (at_ : Option Nat) (C : Cache) (k : Nat) (e : E) : Got :=
  match at_.bind (C.near e) with
  | some (r, d) => ⟨[], C, r, d⟩
  | none => match C.find e with
    | some r => ⟨[], C, r, at_.getD 0⟩
    | none => match e with
      | .lit v => ⟨[C.lit (.ofNat k) v], (.ofNat k, e) :: C.drop (.ofNat k), .ofNat k, at_.getD 0⟩
      | .ld w a o =>
        let g := a.comp (some o) C k
        if at_.isSome && w == .b8 then
          let r := g.C.next
          ⟨g.is ++ [.ldx w r g.r (.ofNat g.d)], (r, e) :: g.C.drop r, r, at_.getD 0⟩
        else ⟨g.is ++ [.ldx w (.ofNat k) g.r (.ofNat g.d)], g.C.drop (.ofNat k), .ofNat k, at_.getD 0⟩
      | .bin op a b =>
        let g := a.comp none C k
        match op.imm? b with
        | some (o, i) => match at_.bind (Bop.shift op b) with
          | some d => a.comp (some d) C k
          | none => ⟨intoReg k g.is g.r ++ [.alu64Imm o (.ofNat k) i], g.C.drop (.ofNat k), .ofNat k, at_.getD 0⟩
        | none =>
          let h := b.comp none (g.C.drop (.ofNat k)) (k + 1)
          ⟨intoReg k g.is g.r ++ h.is ++ [.alu64Reg op.alu (.ofNat k) h.r], h.C.drop (.ofNat k), .ofNat k, at_.getD 0⟩

/-- The bytes from `a` on, `n` of them, and those from `b` on, `m`, have none in common, and neither goes past the last address. -/
def Cache.apart (a n b m : Nat) : Bool := (a + n ≤ b || b + m ≤ a) && a + n < 2 ^ 64 && b + m < 2 ^ 64

def widthOf : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- The word of the expression is the same after a store of width `w` at `a + o`. -/
def E.stays (e : E) (w : MemWidth) (a : E) (o : Nat) : Bool :=
  match e, a with
  | .lit _, _ => true
  | .ld v (.lit p) q, .lit x => Cache.apart (x + off (.ofNat o)).toNat (widthOf w) (p + off (.ofNat q)).toNat (widthOf v)
  | _, _ => false

/-- What the registers still have after a store. -/
def Cache.after (C : Cache) (w : MemWidth) (a : E) (o : Nat) : Cache := C.filter fun x => x.2.stays w a o
/-- And after the memory changed in some other way, for the registers of which `p` holds. -/
def Cache.consts (C : Cache) (p : Reg → Bool) : Cache := C.filter fun x => p x.1 && match x.2 with | .lit _ => true | _ => false
/-- What they have either way. -/
def Cache.both (C D : Cache) : Cache := C.filter D.contains

/-- A comparison of two words. -/
structure Test where
  op : JmpCond
  a : E
  b : E
  deriving Repr, DecidableEq, Inhabited

inductive Stm where
  | skip
  /-- The low bytes of `v` at `a + o`. -/
  | st (w : MemWidth) (a : E) (o : Nat) (v : E)
  /-- The runtime's function of this name, of at most five words. A result other than zero ends the program. -/
  | sys (name : UInt32) (args : List E)
  /-- The same, with its result stored at this place, whatever it is: a question that may be answered with no. -/
  | ask (name : UInt32) (args : List E) (out : Nat)
  | refuse (n : Nat)
  | seq (a b : Stm)
  /-- `s`, unless the test holds. -/
  | unless (t : Test) (s : Stm)
  /-- `s`, and again as long as the test holds after it. -/
  | loop (s : Stm) (t : Test)
  /-- `a` where the test holds, else `b`. -/
  | ite (t : Test) (a b : Stm)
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

/-- A word into `r1`, then what comes after it: `f` has `r2` and those above it free. The word stays where it was, if `f` leaves it there. -/
def E.first (C : Cache) (a : E) (f : Cache → Got) : List Insn × Reg × Got :=
  let g := a.comp none C 1
  let h := f g.C
  if g.r == r1 || h.C.contains (g.r, a) then (g.is ++ h.is, g.r, h) else (g.is ++ [mov r1 g.r] ++ (f (g.C.drop r1)).is, r1, f (g.C.drop r1))

/-- A comparison, up to its jump, and the jump's condition. -/
def Test.comp (C : Cache) (t : Test) : List Insn × Cache × Cond :=
  match t.b.imm? with
  | some i => let g := t.a.comp none C 1; (g.is, g.C, ⟨t.op, g.r, .imm i⟩)
  | none => let x := t.a.first C fun C => t.b.comp none C 2; (x.1, x.2.2.C, ⟨t.op, x.2.1, .reg x.2.2.r⟩)

/-- A store. -/
def store (C : Cache) (w : MemWidth) (a : E) (o : Nat) (v : E) : List Insn × Cache :=
  match v.imm? with
  | some i => let g := a.comp (some o) C 1; (g.is ++ [.stImm w g.r (.ofNat g.d) i], g.C.after w a o)
  | none => let x := v.first C fun C => a.comp (some o) C 2; (x.1 ++ [.stx w x.2.2.r x.2.1 (.ofNat x.2.2.d)], x.2.2.C.after w a o)

/-- The condition that holds where this one does not. -/
def _root_.SolanaLift.Asm.Cond.not? (c : Cond) : Option Cond :=
  (match c.op with
    | .eq => some .ne | .ne => some .eq | .lt => some .ge | .ge => some .lt | .le => some .gt | .gt => some .le
    | .slt => some .sge | .sge => some .slt | .sle => some .sgt | .sgt => some .sle | .set => none : Option JmpCond).map fun o => { c with op := o }

/-- The arguments, each into its register. -/
def argsComp (C : Cache) (k : Nat) : List E → List Insn × Cache
  | [] => ([], C)
  | e :: es => let g := e.comp none C k; let x := argsComp (g.C.drop (.ofNat k)) (k + 1) es; (intoReg k g.is g.r ++ x.1, x.2)

/-- A function's result, which is in `r0`, to a place. -/
def storeResult (C : Cache) (out : Nat) : List Insn :=
  match C.near (.lit (.ofNat out)) 0 with
  | some (r, d) => [st64 r (.ofNat d) r0]
  | none => [const r1 (.ofNat out), st64 r1 0 r0]

/-- The number a refusal returns: 1 more than its own, for zero is success. -/
def refusal (n : Nat) : Int32 := .ofNat (n % 0x7fffffff + 1)

/-- Whether an instruction of `Stm.raw` writes the register. -/
def _root_.Trjitt.Sbpf.Insn.writes (r : Reg) : Insn → Bool
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .lddw d _ | .ldx _ d _ _ => d == r
  | _ => false

/-- What a function starts with is in its registers again. -/
def Cache.renew (C : Cache) : List Insn := if C.contains (r9, .lit heapStart) then [] else [const r9 heapStart]

/-- `b`, unless `c` holds. Where `b` only refuses it is the jump itself. -/
def Code.orElse (c : Cond) (b : Code) : Code :=
  match b, c.not? with
  | .ret v, some d => .guard d v
  | _, _ => .unless c b

/-- Whether the statement never goes on to the next. -/
def Stm.stops : Stm → Bool
  | .refuse _ => true
  | _ => false

/-- The code of a statement where the registers have `C`, and what they have after it. -/
def Stm.comp (C : Cache) : Stm → Code × Cache
  | .skip => (.ops [], C)
  | .st w a o v => let x := store C w a o v; (.ops x.1, x.2)
  | .sys name es => let x := argsComp C 1 es; (.seq (.ops (x.1 ++ [.callSyscall name])) (.guard ⟨.ne, r0, .imm 0⟩ none), x.2.consts (6 ≤ ·))
  | .ask name es out => let x := argsComp C 1 es; let C := x.2.consts (6 ≤ ·); (.ops (x.1 ++ .callSyscall name :: storeResult C out), C)
  | .refuse n => (.ret (some (refusal n)), C)
  | .seq a b => let x := a.comp C; let y := b.comp x.2; (.seq x.1 y.1, y.2)
  | .unless t s =>
    let x := t.comp C
    let y := s.comp x.2.1
    (.seq (.ops x.1) (Code.orElse x.2.2 y.1), if s.stops then x.2.1 else x.2.1.both y.2)
  | .loop s t =>
    -- What a round starts with, it leaves.
    let round (L : Cache) := let x := s.comp L; let y := t.comp x.2; (Code.loop (.seq x.1 (.ops y.1)) y.2.2, y.2.1)
    let L := C.both .start
    if L.all (round L).2.contains then round L else round []
  | .call f => (.seq (.ops C.renew) (.seq (.call f) (.guard ⟨.ne, r0, .imm 0⟩ none)), .start)
  | .ite t a b =>
    let x := t.comp C
    let y := a.comp x.2.1
    let z := b.comp x.2.1
    (.seq (.ops x.1) (.ite x.2.2 y.1 z.1), if a.stops then z.2 else if b.stops then y.2 else y.2.both z.2)
  | .raw is => (.ops is, C.consts fun r => !is.any (·.writes r))

/-- The register `r` is one of the eleven, and written before. -/
def known (d : List Reg) (r : Reg) : Bool := r < 11 && d.contains r

/-- The instructions are of the few kinds that go on at the next one, and read what is in `d` or was written since. -/
def closed : List Reg → List Insn → Bool
  | _, [] => true
  | d, .alu64Imm op r _ :: is => r < 11 && (op == .mov || known d r) && closed (r :: d) is
  | d, .alu64Reg op r s :: is => r < 11 && known d s && (op == .mov || known d r) && closed (r :: d) is
  | d, .lddw r _ :: is => r < 11 && closed (r :: d) is
  | d, .ldx _ r s _ :: is => r < 11 && known d s && closed (r :: d) is
  | d, .stx _ r s _ :: is => known d r && known d s && closed d is
  | d, .stImm _ r _ _ :: is => known d r && closed d is
  | _, _ => false

/-- Offsets fit their field. -/
def E.fits : E → Bool
  | .lit _ => true
  | .ld _ a o => a.fits && o < 32768
  | .bin _ a b => a.fits && b.fits

/-- And the registers from `k` up to `r5` are enough. -/
def E.ok (k : Nat) (e : E) : Bool := k + e.need < 6 && e.fits

/-- How many registers each function of the runtime reads, from `r1` on (`syscalls/src/lib.rs`; a hash of the name is what a call has). None is asked for a function that is not here. -/
def arity : UInt32 → Option Nat
  | 0x48504a38 | 0xa22b9c85 => some 5 -- `sol_try_find_program_address`, `sol_invoke_signed_c`
  | 0x9377323c | 0x5fdcde31 => some 4 -- `sol_create_program_address`, `sol_memcmp_`
  | 0xd7793abb | 0x11f49d86 | 0xaa2607ca | 0x5d2245e4 => some 3 -- `sol_keccak256`, `sol_sha256`, `sol_curve_validate_point`, `sol_get_return_data`
  | 0x717cc4a3 | 0x434371f8 | 0x3770fb22 => some 3 -- `sol_memcpy_`, `sol_memmove_`, `sol_memset_`
  | 0xa226d3eb => some 2 -- `sol_set_return_data`
  | 0xd56b5fe9 | 0xbf7188f6 => some 1 -- `sol_get_clock_sysvar`, `sol_get_rent_sysvar`
  | _ => none

theorem arity_few {name : UInt32} {n : Nat} (h : arity name = some n) : n ≤ 5 := by
  unfold arity at h
  split at h <;> cases h <;> decide

/-- What the compiler can write: expressions that fit the registers, offsets that fit their field, and each function of the runtime asked with as many words as it reads. -/
def Stm.ok : Stm → Bool
  | .skip | .refuse _ | .call _ => true
  | .st _ a o v => v.ok 1 && a.ok 2 && o < 32768
  | .sys name args | .ask name args _ => arity name = some args.length && (args.zipIdx 1).all fun (e, k) => e.ok k
  | .seq a b => a.ok && b.ok
  | .unless t s | .loop s t => t.a.ok 1 && t.b.ok 2 && s.ok
  | .ite t a b => t.a.ok 1 && t.b.ok 2 && a.ok && b.ok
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
