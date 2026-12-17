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

* an argument word at byte offset `L.argOff i` of the serialized input and a cell at
  `L.cellOff j`: wherever the layout says, in the instruction data or in the fields and data of
  any account. The runtime passes the input's address in `r1`; the program keeps
  `r1 + L.mid` in a register and reaches the 64 KiB around it with an instruction's signed
  16-bit offset;
* the accept flag is the literal `0`;
* a `letE` slot at `L.scratch + 8 i`, an address in the stack region.

So a `set` writes the account's bytes at once. `reject` aborts with code `1`, and the runtime
discards the writes of a failed instruction. Registers hold the two base addresses and the
temporaries of the expression being evaluated: operand `r` of an expression is in variable
`vTmp r`, so an expression of right-nesting depth `n` uses `n + 1` of them, and
`compileLcnfToSbpf` refuses a program that needs more than five.

Around the program (`cellFun`): the checks `pre` on the serialized input, each an abort with its
own code before anything is written; the result cells (cells `k ..`) zeroed, as
`Kit.Class.env_eq` has them at the start of every call; the program; and on `accept` the checks
`post` on the memory the program left, then the return of `0`. A check is a comparison of a
value in the input with a literal or of two words of the input (`Chk`), alone or in a group that
is skipped when a stated word is zero (`Pre.unlessZero`).

`cellProgram` is the instance for a cell class of the kit: who may call it and what its context
words are (`cellPre`), and that an open cell is named by its account's address (`cellPost`).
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
/-- The input's address plus `Layout.mid`: the base every load and store of the input uses. -/
def vBase : Nat := 3
/-- Temporary `r` of the expression being evaluated. -/
def vTmp (r : Nat) : Nat := 4 + r

def tokP : LcnfParam := ⟨vTok, .one⟩
def tok : LcnfArg := .var vTok
def tmpP (r : Nat) : LcnfParam := ⟨vTmp r, .many⟩
def tmp (r : Nat) : LcnfArg := .var (vTmp r)

/-- Where an operation's words are: the byte offset, from the input's address, of each argument
    word and of each cell; the offset `mid` of the base register; and the address of scratch
    slot `0`. -/
structure Layout where
  mid : Nat
  argOff : Nat → Nat
  cellOff : Nat → Nat
  scratch : UInt64

/-- The instruction offset, from the base register, of byte offset `off` of the input. -/
def Layout.rel (L : Layout) (off : Nat) : Int16 := Int16.ofInt ((off : Int) - (L.mid : Int))

/-- Byte offset `off` of the input is within an instruction's signed 16-bit offset of the base
    register. -/
def Layout.reach (L : Layout) (off : Nat) : Prop := L.mid ≤ off + 32768 ∧ off < L.mid + 32768

instance (L : Layout) (off : Nat) : Decidable (L.reach off) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Where a slot is. -/
inductive Loc where
  /-- The accept flag: it reads `0` and is never written. -/
  | zero
  /-- The 8-byte word at byte offset `off` of the serialized input. -/
  | input (off : Nat)
  /-- The 8-byte word at byte offset `off` of the scratch area. -/
  | scratch (off : Nat)
  deriving Repr, DecidableEq

def loc (sg : ProgSig) (L : Layout) (i : Nat) : Loc :=
  if i < sg.nargs then .input (L.argOff i)
  else if i < sg.nargs + sg.ncells then .input (L.cellOff (i - sg.nargs))
  else if i = sg.nargs + sg.ncells then .zero
  else .scratch (8 * (i - (sg.nargs + sg.ncells + 1)))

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
  | .input off => .letMemLoad (tmpP r) tokP .b8 (.var vBase) (L.rel off) tok k
  | .scratch off => .letMemLoad (tmpP r) tokP .b8 (.var vStk) (Int16.ofNat off) tok k

/-- Write `v` to slot `i`. -/
def storeSlot (sg : ProgSig) (L : Layout) (i : Nat) (v : LcnfArg) (k : LcnfCode) : LcnfCode :=
  match loc sg L i with
  | .zero => k
  | .input off => .letMemStore tokP .b8 (.var vBase) (L.rel off) v tok k
  | .scratch off => .letMemStore tokP .b8 (.var vStk) (Int16.ofNat off) v tok k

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

/-- The join point of the exit of an accepted operation, when there are checks after it. -/
def accJp : Nat := 0
/-- The join point after a group of checks that a zero word skips. -/
def preJp : Nat := 1
/-- The first join point of a body. -/
def bodyJp : Nat := 2

/-- An operation at depth `d`: `accept` is the code `acc`, `reject` aborts with `rejectCode`. -/
def trProg (sg : ProgSig) (L : Layout) (acc : LcnfCode) : BushelProg → Nat → LcnfCode
  | .letE e k, d => trExp sg L e 0 (storeSlot sg L d (tmp 0) (trProg sg L acc k (d + 1)))
  | .block b k, d => trBody sg L b d bodyJp (trProg sg L acc k d)
  | .ite c t e, d => trCond sg L c 0 (trProg sg L acc t d) (trProg sg L acc e d)
  | .reject, _ => .abortWith rejectCode tok
  | .accept, _ => acc

/-! ## Checks on the input -/

/-- A comparison on the serialized input. -/
inductive Chk where
  /-- The value of width `w` at byte offset `off` is `v`; else abort with `code`. -/
  | is (w : MemWidth) (off : Nat) (v : UInt64) (code : UInt64)
  /-- The 8-byte words at byte offsets `off₁` and `off₂` are equal; else abort with `code`. -/
  | same (off₁ off₂ : Nat) (code : UInt64)
  deriving Repr

/-- A check: one comparison, or a group of comparisons made unless the 8-byte word at byte
    offset `off` is zero. -/
inductive Pre where
  | chk (c : Chk)
  | unlessZero (off : Nat) (cs : List Chk)
  deriving Repr

def trChk (L : Layout) : Chk → LcnfCode → LcnfCode
  | .is w off v code, k =>
    .letMemLoad (tmpP 0) tokP w (.var vBase) (L.rel off) tok
      (.assertGuard .eq (tmp 0) (.litU64 v) code tok k)
  | .same o₁ o₂ code, k =>
    .letMemLoad (tmpP 0) tokP .b8 (.var vBase) (L.rel o₁) tok
      (.letMemLoad (tmpP 1) tokP .b8 (.var vBase) (L.rel o₂) tok
        (.assertGuard .eq (tmp 0) (tmp 1) code tok k))

def trChks (L : Layout) : List Chk → LcnfCode → LcnfCode
  | [], k => k
  | c :: cs, k => trChk L c (trChks L cs k)

/-- The checks, then `k`. A group that a zero word skips is a join point whose body is the rest:
    its comparisons are the `then` branch, which the compiler lays out last so that they fall
    into the join point's body, and the `else` branch is the one jump over them. -/
def trPre (L : Layout) : List Pre → LcnfCode → LcnfCode
  | [], k => k
  | .chk c :: ps, k => trChk L c (trPre L ps k)
  | .unlessZero off cs :: ps, k =>
    .jpDecl preJp [tokP] (trPre L ps k)
      (.letMemLoad (tmpP 0) tokP .b8 (.var vBase) (L.rel off) tok
        (.ifCond .ne (tmp 0) (.litU64 0) (trChks L cs (.jmp preJp [tok])) (.jmp preJp [tok])))

/-! ## The function -/

/-- Store temporary `0` in cells `j .. j + n - 1`. -/
def fillCells (sg : ProgSig) (L : Layout) : Nat → Nat → LcnfCode → LcnfCode
  | _, 0, K => K
  | j, n + 1, K => storeSlot sg L (sg.nargs + j) (tmp 0) (fillCells sg L (j + 1) n K)

/-- The program with its exit: with no checks after it, `accept` returns `0`; otherwise
    `accept` jumps to the one exit, which makes the checks `post` and returns `0`. -/
def withExit (sg : ProgSig) (L : Layout) (post : List Pre) (p : BushelProg) : LcnfCode :=
  match post with
  | [] => trProg sg L (.ret (.litU64 0) tok) p (sg.nargs + sg.ncells + 1)
  | _ :: _ =>
    .jpDecl accJp [tokP] (trPre L post (.ret (.litU64 0) tok))
      (trProg sg L (.jmp accJp [tok]) p (sg.nargs + sg.ncells + 1))

/-- **A cell operation as an `LcnfFun`**: the checks `pre`, the result cells (cells `k ..`)
    zeroed, the operation, and on `accept` the checks `post`. Its one scalar parameter is the
    address of the serialized input. -/
def cellFun (sg : ProgSig) (L : Layout) (pre post : List Pre) (k : Nat) (p : BushelProg) :
    LcnfFun where
  name := "cell"
  params := [⟨vInp, .many⟩, tokP]
  body :=
    .letVal ⟨vBase, .many⟩ (.primOp .add64 (.var vInp) (.litU64 (UInt64.ofNat L.mid)))
      (trPre L pre
        (.letVal ⟨vStk, .many⟩ (.arg (.litU64 L.scratch))
          (.letVal (tmpP 0) (.arg (.litU64 0))
            (fillCells sg L k (sg.ncells - k) (withExit sg L post p)))))

/-! ## What the translation needs of memory -/

/-- The address of slot `i` when the serialized input is at `inp`. The accept flag has none. -/
def slotAddr (sg : ProgSig) (L : Layout) (inp : UInt64) (i : Nat) : Option UInt64 :=
  match loc sg L i with
  | .zero => none
  | .input off => some (inp + UInt64.ofNat off)
  | .scratch off => some (L.scratch + UInt64.ofNat off)

/-- Every slot of a program with `n` slots is within reach: its input words of the base
    register, its scratch words of the scratch address. -/
def Layout.fits (L : Layout) (sg : ProgSig) (n : Nat) : Prop :=
  (∀ i, i < sg.nargs → L.reach (L.argOff i)) ∧ (∀ j, j < sg.ncells → L.reach (L.cellOff j)) ∧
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

/-- Whether a comparison holds in a memory with the input at `inp`; `none` when a byte it reads
    is not mapped. -/
def Chk.holds? (mem : GuestMem) (inp : UInt64) : Chk → Option Bool
  | .is w off v _ => (mem.load w (inp + UInt64.ofNat off)).map (· == v)
  | .same o₁ o₂ _ =>
    match mem.load .b8 (inp + UInt64.ofNat o₁), mem.load .b8 (inp + UInt64.ofNat o₂) with
    | some a, some b => some (a == b)
    | _, _ => none

def Chk.code : Chk → UInt64
  | .is _ _ _ code => code
  | .same _ _ code => code

/-- Every offset a comparison reads at is within reach of the base register. -/
def Chk.fits (L : Layout) : Chk → Prop
  | .is _ off _ _ => L.reach off
  | .same o₁ o₂ _ => L.reach o₁ ∧ L.reach o₂

/-- The code of the first comparison that does not hold, or `none` when all hold. -/
def chkFail (mem : GuestMem) (inp : UInt64) : List Chk → Option UInt64
  | [] => none
  | c :: cs => if c.holds? mem inp = some true then chkFail mem inp cs else some c.code

/-- The code a check aborts with, or `none` when it passes. -/
def Pre.fail (mem : GuestMem) (inp : UInt64) : Pre → Option UInt64
  | .chk c => chkFail mem inp [c]
  | .unlessZero off cs =>
    if mem.load .b8 (inp + UInt64.ofNat off) = some 0 then none else chkFail mem inp cs

/-- Every byte a check may read is mapped. -/
def Pre.mapped (mem : GuestMem) (inp : UInt64) : Pre → Prop
  | .chk c => (c.holds? mem inp).isSome
  | .unlessZero off cs =>
    (mem.load .b8 (inp + UInt64.ofNat off)).isSome ∧ ∀ c ∈ cs, (c.holds? mem inp).isSome

def Pre.fits (L : Layout) : Pre → Prop
  | .chk c => c.fits L
  | .unlessZero off cs => L.reach off ∧ ∀ c ∈ cs, c.fits L

/-- The code of the first check that fails, or `none` when all pass. -/
def preFail (mem : GuestMem) (inp : UInt64) : List Pre → Option UInt64
  | [] => none
  | q :: qs =>
    match q.fail mem inp with
    | some code => some code
    | none => preFail mem inp qs

/-! ## The accounts of a cell call

A call on a cell names four accounts.

* Account `0` signs. It has no data.
* Account `1` is the signer's principal account: an account of the principal registry
  (`SolanaLift.Compile.Principal`) whose data is the signer's key, then the principal's word.
  The registry issues each word once, so the word names that key and no other.
* Account `2` is the cell: its data is the `ncells` words of the class (the state words, then
  the result words), little-endian. A cell has no key of its own to obey: a class names its
  principals by role in its state, and a vacant cell is an account of zeros that any principal
  may open.
* Account `3` is the Clock sysvar.

The instruction data is the `nargs` words of the call. Every class of the kit lays a call out
as `tag caller actor floor ceil era seq co` and its operands (`PanZk.Bushel.Escrow`, "What the
words of a call are"). The program is the receiver of those context words: before the class
runs it checks (`cellPre`) that `caller` is the word of the signer's principal account, that
`actor`, `floor`, `ceil` are those of the grant every principal holds on itself
(`PanZk.Bushel.AuthCtx.self`: itself, `0`, `2^64 - 1`), that `co` is `0`, and that `era` is the
Clock's slot. After an accepted call it checks (`cellPost`) that an open cell (its sequence
word is not zero) is named by its account's address: the first four of its seven name words
are the address and the other three are zero.

Not yet expressible, and so refused by these checks: a call done for another principal under a
grant (a capability cell presented with the call), and a second signer (`co`).

The offsets are those of the runtime's aligned serialization: the account count; per account a
record of 88 bytes of fields (the duplicate marker, the signer, writable and executable bytes,
four bytes of padding, the key, the owner, the lamports, the data length), the data, 10240
spare bytes and the 8-byte rent epoch; the instruction data's length and the data. -/

/-- A 32-byte address as four little-endian words. -/
structure Addr where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving Repr, DecidableEq

def Addr.words (x : Addr) : List UInt64 := [x.a, x.b, x.c, x.d]

/-- The address of the Clock sysvar, `SysvarC1ock11111111111111111111111111111111`. -/
def clockAddr : Addr :=
  ⟨0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x00000000215b5573⟩

/-- Where a class keeps the sequence word and the seven name words of a cell, as indices of
    its state words. -/
structure CellShape where
  seqAt : Nat
  nameAt : Nat
  deriving Repr

/-- Byte offset of the signer's key. -/
def signerKeyOff : Nat := 16
/-- Byte offset of the principal account's record; its data is 40 bytes. -/
def prRecOff : Nat := 10344
/-- Byte offset of the principal account's data: the key, then the principal's word. -/
def prDataOff : Nat := prRecOff + 88
/-- Byte offset of the cell account's record. -/
def cellRecOff : Nat := prRecOff + 88 + 40 + 10240 + 8
/-- Byte offset of the cell account's data. -/
def cellDataOff : Nat := cellRecOff + 88
/-- Bytes of a cell account's data. -/
def cellDataLen (sg : ProgSig) : Nat := 8 * sg.ncells
/-- Byte offset of the Clock account's record; its data is 40 bytes. -/
def clockRecOff (sg : ProgSig) : Nat := cellDataOff + cellDataLen sg + 10240 + 8
/-- Byte offset of the instruction data's length; the data follows it. -/
def ixLenOff (sg : ProgSig) : Nat := clockRecOff sg + 88 + 40 + 10240 + 8
/-- Byte offset of argument word `0`. -/
def argsOff (sg : ProgSig) : Nat := ixLenOff sg + 8

/-- The layout of a cell's program: arguments in the instruction data, cells in the cell
    account's data, scratch at the start of the stack region. -/
def cellLayout (sg : ProgSig) : Layout :=
  ⟨32768, fun i => argsOff sg + 8 * i, fun j => cellDataOff + 8 * j, 0x200000000⟩

/-- The four words at byte offset `off` are the address `x`; else abort with `code`. -/
def isAddr (off : Nat) (x : Addr) (code : UInt64) : List Pre :=
  [.chk (.is .b8 off x.a code), .chk (.is .b8 (off + 8) x.b code),
   .chk (.is .b8 (off + 16) x.c code), .chk (.is .b8 (off + 24) x.d code)]

/-- The four words at byte offsets `o₁` and `o₂` are equal; else abort with `code`. -/
def sameAddr (o₁ o₂ : Nat) (code : UInt64) : List Pre :=
  [.chk (.same o₁ o₂ code), .chk (.same (o₁ + 8) (o₂ + 8) code),
   .chk (.same (o₁ + 16) (o₂ + 16) code), .chk (.same (o₁ + 24) (o₂ + 24) code)]

/-- The checks of a cell's program before the class runs, each with its own code. `reg` is the
    address of the principal registry's program.

    `2`: four accounts. `3`: account `0` signed. `4`: it has no data. `5`, `6`: account `1` is
    not a duplicate and has 40 bytes of data. `7`: the registry owns it. `8`: its key is the
    signer's. `9`, `10`: account `2` is not a duplicate and has the data length of the class.
    `11`, `12`: account `3` is not a duplicate and has 40 bytes of data. `13`: it is the Clock.
    `14`: the instruction data is `nargs` words. `15`: `caller` is the principal's word. `16`:
    `actor` is `caller`, `floor` is `0`, `ceil` is `2^64 - 1` and `co` is `0`. `17`: `era` is
    the Clock's slot. -/
def cellPre (reg : Addr) (sg : ProgSig) : List Pre :=
  [.chk (.is .b8 0 4 2), .chk (.is .b1 9 1 3), .chk (.is .b8 88 0 4),
   .chk (.is .b1 prRecOff 0xff 5), .chk (.is .b8 (prRecOff + 80) 40 6)] ++
  isAddr (prRecOff + 40) reg 7 ++ sameAddr signerKeyOff prDataOff 8 ++
  [.chk (.is .b1 cellRecOff 0xff 9),
   .chk (.is .b8 (cellRecOff + 80) (UInt64.ofNat (cellDataLen sg)) 10),
   .chk (.is .b1 (clockRecOff sg) 0xff 11), .chk (.is .b8 (clockRecOff sg + 80) 40 12)] ++
  isAddr (clockRecOff sg + 8) clockAddr 13 ++
  [.chk (.is .b8 (ixLenOff sg) (UInt64.ofNat (8 * sg.nargs)) 14),
   .chk (.same (argsOff sg + 8) (prDataOff + 32) 15),
   .chk (.same (argsOff sg + 16) (argsOff sg + 8) 16),
   .chk (.is .b8 (argsOff sg + 24) 0 16),
   .chk (.is .b8 (argsOff sg + 32) 0xffffffffffffffff 16),
   .chk (.is .b8 (argsOff sg + 56) 0 16),
   .chk (.same (argsOff sg + 40) (clockRecOff sg + 88) 17)]

/-- The check after an accepted call, code `18`: unless the cell's sequence word is zero, the
    first four of its name words are the cell account's address and the other three are
    zero. -/
def cellPost (sh : CellShape) : List Pre :=
  [.unlessZero (cellDataOff + 8 * sh.seqAt)
    [.same (cellDataOff + 8 * sh.nameAt) (cellRecOff + 8) 18,
     .same (cellDataOff + 8 * (sh.nameAt + 1)) (cellRecOff + 16) 18,
     .same (cellDataOff + 8 * (sh.nameAt + 2)) (cellRecOff + 24) 18,
     .same (cellDataOff + 8 * (sh.nameAt + 3)) (cellRecOff + 32) 18,
     .is .b8 (cellDataOff + 8 * (sh.nameAt + 4)) 0 18,
     .is .b8 (cellDataOff + 8 * (sh.nameAt + 5)) 0 18,
     .is .b8 (cellDataOff + 8 * (sh.nameAt + 6)) 0 18]]

/-- **The Solana program of a cell class's operation table**: `reg` the registry's program,
    `sh` where the class keeps a cell's sequence word and name, `k` its state words. -/
def cellProgram (reg : Addr) (sh : CellShape) (sg : ProgSig) (k : Nat) (p : BushelProg) :
    LcnfFun :=
  cellFun sg (cellLayout sg) (cellPre reg sg) (cellPost sh) k p

end SolanaLift.Compile.Bushel
