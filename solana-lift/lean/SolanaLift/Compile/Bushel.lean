import PanZk.Bushel.Compiler
import Trjitt.Lcnf.LowerToSbpf

/-!
# `BushelProg` to `LcnfFun`: a cell operation as a Solana program

`PanZk.Bushel.BushelProg` is the language the cell classes of the runtime are written in
(`PanZk.Bushel.Kit`: a class is a table of operations, `Kit.dispatch`). `cellFun` translates
any `BushelProg` to an `LcnfFun` of trjitt's embedded language, which
`Trjitt.Lcnf.compileLcnfToSbpf` compiles to sBPF v3 with `compileLcnfToSbpf_sound_outcome`. So
a class becomes a Solana program by a function on the deep embedding, with one theorem for
every program.

Where the words live. A `BushelProg` runs on an environment of slots: `nargs` argument words,
`ncells` cells, the accept flag (it reads `0`), then one slot per `letE` in scope. The
translation keeps every slot in memory and no slot in a register (`loc`):

* an argument word at `inp + argOff + 8 i`, a cell at `inp + cellOff + 8 j`, where `inp` is the
  function's argument (the runtime passes the address of the serialized input in `r1`): the
  instruction data and the data of the cell's account;
* the accept flag is the literal `0`;
* a `letE` slot at `scratch + 8 i`, an address in the stack region.

So a `set` writes the account's bytes at once. `accept` returns `0`; `reject` aborts with code
`1`, and the runtime discards the writes of a failed instruction. Registers hold the two base
addresses and the temporaries of the expression being evaluated: operand `r` of an expression
is in variable `vTmp r`, so an expression of right-nesting depth `n` uses `n + 1` of them, and
`compileLcnfToSbpf` refuses a program that needs more than five.

Before the program: `Pre` checks on the serialized input (the shape of the call and who signed
it), each an abort with its own code before anything is written, and the result cells (cells
`k ..`) are zeroed, as `Kit.Class.env_eq` has them at the start of every call.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt.Lcnf Trjitt.Sbpf

set_option autoImplicit false

/-! ## Variables and layout -/

/-- The address of the serialized input (`r1` at entry). -/
def vInp : Nat := 0
/-- The memory token. Every load and store rebinds it. -/
def vTok : Nat := 1
/-- The address of scratch slot `0`. -/
def vStk : Nat := 2
/-- Temporary `r` of the expression being evaluated. -/
def vTmp (r : Nat) : Nat := 3 + r

def tokP : LcnfParam := ⟨vTok, .one⟩
def tok : LcnfArg := .var vTok
def tmpP (r : Nat) : LcnfParam := ⟨vTmp r, .many⟩
def tmp (r : Nat) : LcnfArg := .var (vTmp r)

/-- Where an operation's words are: the byte offsets, from the input address, of argument word
    `0` and of cell `0`, and the address of scratch slot `0`. -/
structure Layout where
  argOff : Nat
  cellOff : Nat
  scratch : UInt64
  deriving Repr

/-- Where a slot is. -/
inductive Loc where
  /-- The accept flag: it reads `0` and is never written. -/
  | zero
  /-- The 8-byte word at the address in variable `base`, plus `off` bytes. -/
  | at (base : Nat) (off : Nat)
  deriving Repr, DecidableEq

def loc (sg : ProgSig) (L : Layout) (i : Nat) : Loc :=
  if i < sg.nargs then .at vInp (L.argOff + 8 * i)
  else if i < sg.nargs + sg.ncells then .at vInp (L.cellOff + 8 * (i - sg.nargs))
  else if i = sg.nargs + sg.ncells then .zero
  else .at vStk (8 * (i - (sg.nargs + sg.ncells + 1)))

/-- A word as the machine holds it. -/
def lit (w : Word) : LcnfArg := .litU64 (UInt64.ofBitVec w)

/-! ## Expressions -/

/-- An operand that is an immediate: a constant, or the accept flag. -/
def atom? (sg : ProgSig) : BExp → Option LcnfArg
  | .const w => some (lit w)
  | .var i => if i = sg.nargs + sg.ncells then some (.litU64 0) else none
  | _ => none

def binPrim : Binop → LcnfPrimOp
  | .Add => .add64
  | .Sub => .sub64
  | .And => .and64
  | .Or => .or64
  | .Xor => .xor64

/-- The conditional jump of a comparison, and whether its two branches are exchanged. -/
def jccOf : Cmp → JmpCond × Bool
  | .Equal => (.eq, false)
  | .NotEqual => (.ne, false)
  | .Lower => (.lt, false)
  | .NotLower => (.ge, false)
  | .Less => (.slt, false)
  | .NotLess => (.sge, false)
  | .Test => (.set, true)
  | .NotTest => (.set, false)

/-- Bind temporary `r` to the word in slot `i`. -/
def loadSlot (sg : ProgSig) (L : Layout) (i r : Nat) (k : LcnfCode) : LcnfCode :=
  match loc sg L i with
  | .zero => .letVal (tmpP r) (.arg (.litU64 0)) k
  | .at b off => .letMemLoad (tmpP r) tokP .b8 (.var b) (Int16.ofNat off) tok k

/-- Write `v` to slot `i`. -/
def storeSlot (sg : ProgSig) (L : Layout) (i : Nat) (v : LcnfArg) (k : LcnfCode) : LcnfCode :=
  match loc sg L i with
  | .zero => k
  | .at b off => .letMemStore tokP .b8 (.var b) (Int16.ofNat off) v tok k

/-- Bind temporary `r` to `tmp r op y`, where `y` is the value of `b`: an immediate, or
    computed into temporary `r + 1` by `rec`. -/
def withRhs (sg : ProgSig) (b : BExp) (r : Nat) (rec : LcnfCode → LcnfCode)
    (use : LcnfArg → LcnfCode) : LcnfCode :=
  match atom? sg b with
  | some y => use y
  | none => rec (use (tmp (r + 1)))

/-- Bind temporary `r` to the value of the expression, then continue with `k`. Temporaries
    below `r` are kept; those above it are scratch. -/
def trExp (sg : ProgSig) (L : Layout) : BExp → Nat → LcnfCode → LcnfCode
  | .const w, r, k => .letVal (tmpP r) (.arg (lit w)) k
  | .var i, r, k => loadSlot sg L i r k
  | .op o a b, r, k =>
    trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) fun y =>
      .letVal (tmpP r) (.primOp (binPrim o) (tmp r) y) k)
  | .mul a b, r, k =>
    trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) fun y =>
      .letVal (tmpP r) (.primOp .mul64 (tmp r) y) k)
  | .cmp c a b, r, k =>
    trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) fun y =>
      match c with
      | .Equal => .letVal (tmpP r) (.primOp .cmpEq (tmp r) y) k
      | .NotEqual => .letVal (tmpP r) (.primOp .cmpNe (tmp r) y) k
      | .Lower => .letVal (tmpP r) (.primOp .cmpUlt (tmp r) y) k
      | .NotLower => .letVal (tmpP r) (.primOp .cmpUge (tmp r) y) k
      | .Less => .letVal (tmpP r) (.primOp .cmpLt (tmp r) y) k
      | .NotLess => .letVal (tmpP r) (.primOp .cmpGe (tmp r) y) k
      | .Test => .letVal (tmpP r) (.primOp .and64 (tmp r) y)
          (.letVal (tmpP r) (.primOp .cmpEq (tmp r) (.litU64 0)) k)
      | .NotTest => .letVal (tmpP r) (.primOp .and64 (tmp r) y)
          (.letVal (tmpP r) (.primOp .cmpNe (tmp r) (.litU64 0)) k))
  | .shift s a n, r, k =>
    trExp sg L a r <|
      match s with
      | .Lsl => .letVal (tmpP r) (.primOp .shl64 (tmp r) (.litU64 (UInt64.ofNat n))) k
      | .Lsr => .letVal (tmpP r) (.primOp .shr64 (tmp r) (.litU64 (UInt64.ofNat n))) k
      | .Asr => .letVal (tmpP r) (.primOp .arsh64 (tmp r) (.litU64 (UInt64.ofNat n))) k
      | .Ror =>
        .letVal (tmpP (r + 1)) (.primOp .shr64 (tmp r) (.litU64 (UInt64.ofNat n)))
          (.letVal (tmpP r) (.primOp .shl64 (tmp r) (.litU64 (UInt64.ofNat ((64 - n) % 64))))
            (.letVal (tmpP r) (.primOp .or64 (tmp r) (tmp (r + 1))) k))

/-- Branch on an expression: `t` when its value is not `0`, else `e`. A comparison is one
    conditional jump on its operands. -/
def trCond (sg : ProgSig) (L : Layout) (c : BExp) (r : Nat) (t e : LcnfCode) : LcnfCode :=
  match c with
  | .cmp cm a b =>
    trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) fun y =>
      if (jccOf cm).2 then .ifCond (jccOf cm).1 (tmp r) y e t
      else .ifCond (jccOf cm).1 (tmp r) y t e)
  | c => trExp sg L c r (.ifCond .ne (tmp r) (.litU64 0) t e)

/-! ## Bodies and programs -/

/-- A body at depth `d` (the number of slots in scope), then `K`. Join points declared here
    have ids from `j` up. -/
def trBody (sg : ProgSig) (L : Layout) : BBody → Nat → Nat → LcnfCode → LcnfCode
  | .skip, _, _, K => K
  | .seq a b, d, j, K => trBody sg L a d j (trBody sg L b d j K)
  | .set v e, _, _, K => trExp sg L e 0 (storeSlot sg L v (tmp 0) K)
  | .letE e b, d, j, K =>
    trExp sg L e 0 (storeSlot sg L d (tmp 0) (trBody sg L b (d + 1) j K))
  | .ite c t e, d, j, K =>
    .jpDecl j [tokP] K
      (trCond sg L c 0 (trBody sg L t d (j + 1) (.jmp j [tok]))
        (trBody sg L e d (j + 1) (.jmp j [tok])))
  | .forRange n b, d, j, K =>
    .jpDecl j [tokP] K
      (.jpLoop (j + 1) [tmpP 0, tokP] [.litU64 0, tok]
        (.ifCond .lt (tmp 0) (.litU64 (UInt64.ofNat n))
          (storeSlot sg L d (tmp 0)
            (trBody sg L b (d + 1) (j + 2)
              (loadSlot sg L d 0
                (.letVal (tmpP 0) (.primOp .add64 (tmp 0) (.litU64 1))
                  (.jmp (j + 1) [tmp 0, tok])))))
          (.jmp j [tok])))
  | .tick, _, _, K => K

/-- The code of `reject`. -/
def rejectCode : UInt64 := 1

/-- An operation at depth `d`: `accept` returns `0`, `reject` aborts with `rejectCode`. -/
def trProg (sg : ProgSig) (L : Layout) : BushelProg → Nat → LcnfCode
  | .letE e k, d => trExp sg L e 0 (storeSlot sg L d (tmp 0) (trProg sg L k (d + 1)))
  | .block b k, d => trBody sg L b d 0 (trProg sg L k d)
  | .ite c t e, d => trCond sg L c 0 (trProg sg L t d) (trProg sg L e d)
  | .reject, _ => .abortWith rejectCode tok
  | .accept, _ => .ret (.litU64 0) tok

/-! ## The function -/

/-- A check on the serialized input before the operation runs. -/
inductive Pre where
  /-- The value of width `w` at byte offset `off` is `v`; else abort with `code`. -/
  | is (w : MemWidth) (off : Nat) (v : UInt64) (code : UInt64)
  /-- The 8-byte words at byte offsets `off₁` and `off₂` are equal; else abort with `code`. -/
  | same (off₁ off₂ : Nat) (code : UInt64)
  deriving Repr

def trPre : List Pre → LcnfCode → LcnfCode
  | [], k => k
  | .is w off v code :: ps, k =>
    .letMemLoad (tmpP 0) tokP w (.var vInp) (Int16.ofNat off) tok
      (.assertGuard .eq (tmp 0) (.litU64 v) code tok (trPre ps k))
  | .same o₁ o₂ code :: ps, k =>
    .letMemLoad (tmpP 0) tokP .b8 (.var vInp) (Int16.ofNat o₁) tok
      (.letMemLoad (tmpP 1) tokP .b8 (.var vInp) (Int16.ofNat o₂) tok
        (.assertGuard .eq (tmp 0) (tmp 1) code tok (trPre ps k)))

/-- Store temporary `0` in cells `j .. j + n - 1`. -/
def fillCells (sg : ProgSig) (L : Layout) : Nat → Nat → LcnfCode → LcnfCode
  | _, 0, K => K
  | j, n + 1, K => storeSlot sg L (sg.nargs + j) (tmp 0) (fillCells sg L (j + 1) n K)

/-- **A cell operation as an `LcnfFun`**: the checks `pre`, the result cells (cells `k ..`)
    zeroed, then the operation. Its one scalar parameter is the address of the serialized
    input. -/
def cellFun (sg : ProgSig) (L : Layout) (pre : List Pre) (k : Nat) (p : BushelProg) : LcnfFun where
  name := "cell"
  params := [⟨vInp, .many⟩, tokP]
  body :=
    trPre pre
      (.letVal ⟨vStk, .many⟩ (.arg (.litU64 L.scratch))
        (.letVal (tmpP 0) (.arg (.litU64 0))
          (fillCells sg L k (sg.ncells - k) (trProg sg L p (sg.nargs + sg.ncells + 1)))))

/-! ## The accounts of a cell

An instruction on a cell names two accounts. Account `0` is the cell's authority: it signs, and
its data is empty. Account `1` is the cell: its data is a 32-byte header, the authority's key,
then the `ncells` words of the class (the state words, then the result words), little-endian.
The instruction data is the `nargs` words of the call. The offsets below are those of the
runtime's serialization of such an instruction (an account's 88 bytes of fields precede its
data, and 10240 spare bytes and the 8-byte rent epoch follow it). -/

/-- Byte offset of the cell account's data in the serialized input. -/
def cellDataOff : Nat := 10432

/-- Bytes of a cell account's data: the header and the words. -/
def cellDataLen (sg : ProgSig) : Nat := 32 + 8 * sg.ncells

/-- Byte offset of the instruction data's length; the data follows it. -/
def ixLenOff (sg : ProgSig) : Nat := cellDataOff + cellDataLen sg + 10240 + 8

/-- The layout of a cell's program: cells after the header, arguments in the instruction data,
    scratch at the start of the stack region. -/
def cellLayout (sg : ProgSig) : Layout := ⟨ixLenOff sg + 8, cellDataOff + 32, 0x200000000⟩

/-- The checks of a cell's program, each with its own code: two accounts; account `0` signed and
    has no data; account `1` is not a duplicate of it and has the data length of the class; the
    instruction data is `nargs` words; account `0`'s key is the cell's header. -/
def cellPre (sg : ProgSig) : List Pre :=
  [.is .b8 0 2 2, .is .b1 9 1 3, .is .b8 88 0 4, .is .b1 10344 0xff 5,
   .is .b8 10424 (UInt64.ofNat (cellDataLen sg)) 6,
   .is .b8 (ixLenOff sg) (UInt64.ofNat (8 * sg.nargs)) 7,
   .same 16 cellDataOff 8, .same 24 (cellDataOff + 8) 8, .same 32 (cellDataOff + 16) 8,
   .same 40 (cellDataOff + 24) 8]

/-- **The Solana program of a cell class's operation table.** -/
def cellProgram (sg : ProgSig) (k : Nat) (p : BushelProg) : LcnfFun :=
  cellFun sg (cellLayout sg) (cellPre sg) k p

/-! ## What the translation needs of memory -/

/-- The address of slot `i` when the serialized input is at `inp`. The accept flag has none. -/
def slotAddr (sg : ProgSig) (L : Layout) (inp : UInt64) (i : Nat) : Option UInt64 :=
  match loc sg L i with
  | .zero => none
  | .at b off => some ((if b = vInp then inp else L.scratch) + UInt64.ofNat off)

/-- Every slot offset of a program with `n` slots is an instruction's 16-bit offset. -/
def Layout.fits (L : Layout) (sg : ProgSig) (n : Nat) : Prop :=
  L.argOff + 8 * sg.nargs ≤ 32768 ∧ L.cellOff + 8 * sg.ncells ≤ 32768 ∧
    8 * (n - (sg.nargs + sg.ncells + 1)) ≤ 32768

/-- Memories in which the first `n` slots are words of their own: each can be read, and a cell
    or scratch slot can be written without changing what any other slot reads. `R` holds of the
    memories a run passes through and is kept by those writes. -/
structure Frame (sg : ProgSig) (L : Layout) (inp : UInt64) (n : Nat) (R : GuestMem → Prop) :
    Prop where
  read : ∀ mem, R mem → ∀ i a, i < n → slotAddr sg L inp i = some a →
    ∃ w, mem.load .b8 a = some w
  write : ∀ mem, R mem → ∀ i a v, i < n → sg.nargs ≤ i → slotAddr sg L inp i = some a →
    ∃ mem', mem.store .b8 a v = some mem' ∧ R mem' ∧ mem'.load .b8 a = some v ∧
      ∀ j b, j < n → j ≠ i → slotAddr sg L inp j = some b → mem'.load .b8 b = mem.load .b8 b

/-- Whether a check holds in a memory with the input at `inp`; `none` when a byte it reads is
    not mapped. -/
def Pre.holds? (mem : GuestMem) (inp : UInt64) : Pre → Option Bool
  | .is w off v _ => (mem.load w (inp + UInt64.ofNat off)).map (· == v)
  | .same o₁ o₂ _ =>
    match mem.load .b8 (inp + UInt64.ofNat o₁), mem.load .b8 (inp + UInt64.ofNat o₂) with
    | some a, some b => some (a == b)
    | _, _ => none

def Pre.code : Pre → UInt64
  | .is _ _ _ code => code
  | .same _ _ code => code

/-- Every offset a check reads at is an instruction's 16-bit offset. -/
def Pre.fits : Pre → Prop
  | .is _ off _ _ => off < 32768
  | .same o₁ o₂ _ => o₁ < 32768 ∧ o₂ < 32768

/-- The code of the first check that does not hold, or `none` when all hold. -/
def preFail (mem : GuestMem) (inp : UInt64) : List Pre → Option UInt64
  | [] => none
  | q :: qs => if q.holds? mem inp = some true then preFail mem inp qs else some q.code

end SolanaLift.Compile.Bushel
