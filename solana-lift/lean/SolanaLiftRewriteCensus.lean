import SolanaLift.Path.CheckedLane
import SolanaLift.Path.RunDump
import SolanaLift.Path.Prune
import SolanaLift.Path.Shape

/-!
`solana-lift-rewrite-census`: how often candidate circuit rewritings apply to the runs of a real
block, and what they would save, priced with the lowering's own gadgets.

`solana-lift-rewrite-census replay <block dir>` replays every run `svm-test dump-tx` recorded
(`SolanaLift.Path.RunDump`: the same records, the same machine, each syscall's recorded effect)
and follows, beside the concrete machine, what the path lifter would know of each value along
the run's path: a constant of the path (the shape's registers, immediates, read-only bytes,
stack and heap bytes never written, the input bytes the layout fixes, `Path.Shape.known`), or a
symbolic value numbered as `shareE` shares it (one number per distinct operation on distinct
operands), with an upper bound on its bit width from its form alone (narrow loads, 32-bit
results, masks, shifts). Each operation on a symbolic value is priced by running the lowering's
own gadget (`aluW`, `jcc64W` after `liftW`, `Path.Lower`) on word operands and counting the rows,
words and multiplication rows it emits; a load or store at a symbolic address is one read/write
table access; the conditions of a run are pruned as `pruneConds` prunes them (64-bit ranges
against constants, equalities, repeats) before they are priced. Function activations are cut and
keyed as `RunDump`'s `fn` cut keys them (program, entry pc, hash of segment starts): those are
the templates. Rewritten forms are priced the same way (`divConstCost`); a multiplication by a
constant is priced as the lowering lowers it (`mulOpW`: shifts and additions), and its saving
against the multiplication row the lowering emitted before (`aluW` with no constant operand).
-/

open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open SolanaLift.Path SolanaLift.Path.RunDump
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl

namespace RwCensus

/-! ## Prices (one core, the census brief) -/

def pRow : Float := 0.3
def pWord : Float := 0.4
def pMul : Float := 19.6
def pTable : Float := 2.0
def pSha : Float := 77.0
def pKeccak : Float := 100.0

structure Cost where
  rows : Int := 0
  words : Int := 0
  muls : Int := 0
  tables : Int := 0
  /-- coprocessor microseconds -/
  cop : Float := 0
  deriving Inhabited

instance : Add Cost := ⟨fun a b => ⟨a.rows + b.rows, a.words + b.words, a.muls + b.muls,
  a.tables + b.tables, a.cop + b.cop⟩⟩
instance : Sub Cost := ⟨fun a b => ⟨a.rows - b.rows, a.words - b.words, a.muls - b.muls,
  a.tables - b.tables, a.cop - b.cop⟩⟩

def Cost.us (c : Cost) : Float :=
  Float.ofInt c.rows * pRow + Float.ofInt c.words * pWord + Float.ofInt c.muls * pMul +
    Float.ofInt c.tables * pTable + c.cop

def Cost.pos (c : Cost) : Cost :=
  ⟨max c.rows 0, max c.words 0, max c.muls 0, max c.tables 0, max c.cop 0⟩

def fmt (x : Float) : String :=
  let r := (x * 10).round / 10
  if r == r.floor then s!"{r.toUInt64}" else toString r

def Cost.str (c : Cost) : String :=
  s!"rows {c.rows} words {c.words} mul {c.muls} table {c.tables} cop {fmt c.cop}us = {fmt c.us}us"

/-- Rows, words and multiplication rows a gadget emits on top of `n0` words. -/
def slabCost {α : Type} (m : SlabM α) (n0 : Nat := 4) : Cost :=
  let s : SlabSt := { nextWord := n0 }
  let s' := (m.run s).2
  { rows := (s'.rowsRev.length : Int), words := (s'.nextWord : Int) - n0,
    muls := (s'.mulRowsRev.length : Int) }

def opIdx : AluOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .or => 4 | .and => 5 | .lsh => 6 | .rsh => 7
  | .neg => 8 | .mod => 9 | .xor => 10 | .mov => 11 | .arsh => 12 | .sdiv => 13 | .smod => 14
  | .uhmul => 15 | .shmul => 16 | .hor64 => 17

def verIdx : Version → Nat
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3

def opnd (cst : Option UInt64) (i : Nat) : SlabLin :=
  match cst with
  | some c => SlabLin.const c.toBitVec
  | none => SlabLin.word i

/-- The lowering's cost of one ALU operation on word or constant operands. Operations the
lowering refuses (shifts by a register, `arsh`, signed division, `shmul`) get the price of the
nearest lowered form: a shift by a register as six masked shift stages (`6` AND rows and words),
`arsh` by a constant as free wiring, signed division as unsigned, `shmul` as `uhmul`. -/
def aluCost (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Option UInt64) : Cost :=
  let x := opnd a 0
  let y := opnd b 1
  match op with
  | .lsh | .rsh | .arsh =>
    if b.isSome then (if op == .arsh then {} else slabCost (aluW ver w32 imm op x y a b))
    else { rows := 6, words := 6 }
  | .sdiv => slabCost (aluW ver w32 imm .div x y a b)
  | .smod => slabCost (aluW ver w32 imm .mod x y a b)
  | .shmul => slabCost (aluW ver w32 imm .uhmul x y a b)
  | _ => slabCost (aluW ver w32 imm op x y a b)

/-- A multiplication as one multiplication row (the lowering's form when no operand is a
constant), the price `mulOpW`'s shifts and additions are compared with. -/
def mulRowCost (ver : Version) (w32 imm : Bool) (a b : Option UInt64) : Cost :=
  slabCost (aluW ver w32 imm .mul (opnd a 0) (opnd b 1) none none)

/-- The lowering's cost of asserting one condition. -/
def jccCost (w32 : Bool) (c : JmpCond) (t : Bool) (a b : Option UInt64) : Cost :=
  slabCost (do
    let x' ← liftW w32 (opnd a 0)
    let y' ← liftW w32 (opnd b 1)
    jcc64W c x' y' t)

/-! ## Rewritten forms, priced with the same gadgets -/

def popc (c : UInt64) : Nat := Id.run do
  let mut n := 0
  for i in [0:64] do
    if (c >>> i.toUInt64) &&& 1 == 1 then n := n + 1
  return n

def bitLen (c : UInt64) : Nat := Id.run do
  let mut n := 0
  for i in [0:64] do
    if (c >>> i.toUInt64) &&& 1 == 1 then n := i + 1
  return n

/-- Division (`isMod = false`) or remainder by a constant that is not a power of two, as a
multiplication by the reciprocal: one multiplication row by the magic constant, a correction
addition and a shift of the high word; the remainder subtracts the strength-reduced product of
the quotient and the divisor. -/
def divConstCost (d : UInt64) (isMod : Bool) : Cost :=
  slabCost (do
    let p ← mulL (SlabLin.word 0) (SlabLin.const 0x5555555555555556#64)
    let q0 ← add64 p.2 (SlabLin.word 0)
    let q ← shiftW (.srl 1) q0
    if isMod then
      let qd ← mulDigitsW q (mulDigits 64 d)
      sub64 (SlabLin.word 0) qd
    else pure q)

/-! ## Values along a path -/

/-- A value of the path: a constant, or symbolic value `id` of the run. -/
inductive V where
  | c (v : UInt64)
  | s (id : Nat)
  deriving BEq, Hashable, Inhabited, Repr

def V.const? : V → Option UInt64
  | .c v => some v
  | _ => none

structure VKey where
  op : Nat
  a : V
  b : V
  deriving BEq, Hashable

/-- How a symbolic value was made: its operation code and operands. -/
structure Def where
  op : Nat := 1000
  a : V := .c 0
  b : V := .c 0
  /-- the stored values a reassembled load reads -/
  parts : Array Nat := #[]
  deriving Inhabited

/-- What a symbolic value costs and shows, charged only if the path needs the value. -/
structure PendV where
  act : Nat := 0
  costs : List (Nat × Cost) := []
  tags : List (Nat × Nat × Cost × Cost) := []
  deriving Inhabited

/-! ## Tags -/

def tagNames : Array String := #[
  "1 mul by constant as shifts and adds (lowered: saved vs one mul row)", -- 0
  "1 div/mod by constant 2^k -> shift / mask",              -- 1
  "1 div/mod by other constant -> multiply-high and shift", -- 2
  "2 mul, both operands < 2^32 by form",                    -- 3
  "2 mul (low word only used; high word dead)",             -- 4
  "+ 32-bit op extension rows (zext/sext as wiring)",       -- 5
  "+ AND with a constant / narrow reload mask as wiring",   -- 6
  "+ identity op (x+0, x*1, x|0, x&~0, x<<0 ...)",          -- 7
  "10 common subexpression modulo commutativity",           -- 8
  "6 overflow check reuses the add's carry",                -- 9
  "6 range conditions of one value merged to <= 2 bounds",  -- 10
  "6 32-bit condition implied by another (pruneConds skips w32)", -- 11
  "6 two-value condition implied by another on the same pair", -- 12
  "5 instructions in loop iterations (2nd and later)",      -- 13
  "5 kept conditions inside loop iterations",               -- 14
  "7 load at a symbolic address (table read now)",          -- 15
  "7 store at a symbolic address (table write now)",        -- 16
  "7 store-to-load forwarding (same address form, no store between)", -- 17
  "7 repeated load (same address form, no store between)",  -- 18
  "7 symbolic-address load of read-only data (fixed table)", -- 19
  "8 duplicate sha256/keccak syscall input, same transaction", -- 20
  "8 duplicate PDA derivation, same transaction",           -- 21
  "+ sol_memcmp byte conditions -> word conditions",        -- 22
  "3 bigint-like activations (mul-dense)",                  -- 23
  "4 inlined hash constants (SHA-2/Keccak) in guest code",  -- 24
  "8 duplicate sha256/keccak input, same slot (any tx)",    -- 25
  "8 duplicate PDA derivation, same slot (any tx)",         -- 26
  "1 ...of which <= 2 signed digits (0, 2^a, 2^a+-2^b, 2^a-1)", -- 27
  "2 uhmul/shmul (high word used)",                         -- 28
  "6 division-by-register nonzero conditions"               -- 29
]

def NT : Nat := tagNames.size

def kindNames : Array String := #["add/sub/neg", "and/or", "xor/shift/mov (free)", "mul", "uhmul/shmul",
  "div/mod", "conditions", "table accesses", "leaf words (inputs, syscall/table outputs)",
  "reload masks", "memcmp byte conditions", "endian", "hash/PDA coprocessor"]

def NK : Nat := kindNames.size

def opKind : AluOp → Nat
  | .add | .sub | .neg => 0
  | .or | .and => 1
  | .mul => 3
  | .uhmul | .shmul => 4
  | .div | .mod | .sdiv | .smod => 5
  | _ => 2

structure TagAcc where
  n : Nat := 0
  now : Cost := {}
  save : Cost := {}
  deriving Inhabited

/-! ## Global accumulators -/

structure Tmpl where
  prog : UInt64
  entry : Nat
  count : Nat := 0
  insns : Nat := 0
  kinds : Array Cost := #[]
  segs : Array Nat := #[]
  deriving Inhabited

structure G where
  steps : Nat := 0
  runs : Nat := 0
  bad : Nat := 0
  tags : Array TagAcc := Array.replicate NT {}
  kinds : Array Cost := Array.replicate NK {}
  sites : Std.HashSet (Nat × UInt64 × Nat) := {}
  tmplTags : Std.HashSet (Nat × UInt64) := {}
  tmpls : Std.HashMap UInt64 Tmpl := {}
  hashSeen : Std.HashMap UInt64 Nat := {}
  pdaSeen : Std.HashMap UInt64 Nat := {}
  costCache : Std.HashMap Nat Cost := {}
  /-- what the replay priced but no condition or output needs (not charged) -/
  dead : Cost := {}
  /-- executed multiplications by a constant, by constant (live or not) -/
  mulConsts : Std.HashMap UInt64 Nat := {}
  /-- executed AND/OR with a constant, narrow reloads and 32-bit zero extensions, by the mask a
  linear-form term would carry (`x AND m`; `x OR c` is `(x AND NOT c) XOR c`) -/
  maskConsts : Std.HashMap UInt64 Nat := {}
  /-- executed 32-bit results extended (zero, sign) -/
  exts : Nat × Nat := (0, 0)
  /-- per run: (tx, run) and the modelled cost, for the comparison with the lowered circuits -/
  perRun : Array (String × Cost) := #[]
  /-- per (program, segment start): instructions, pure (no memory, call or syscall), written registers -/
  segInfo : Std.HashMap (UInt64 × Nat) (Nat × Bool × UInt32) := {}
  deriving Inhabited

/-! ## One run -/

/-- One recorded condition. -/
structure CondRec where
  w32 : Bool
  c : JmpCond
  a : V
  b : V
  t : Bool
  pc : Nat
  act : Nat
  inLoop : Bool
  /-- division-by-register guard -/
  divGuard : Bool := false
  deriving Inhabited

/-- A function activation while it runs. -/
structure Act where
  serial : Nat
  entry : Nat
  hash : UInt64 := 0xcbf29ce484222325
  insns : Nat := 0
  muls : Nat := 0
  idiom : Bool := false
  tagMask : UInt64 := 0
  kinds : Array Cost := Array.replicate NK {}
  seen : Std.HashSet Nat := {}
  segs : Array Nat := #[]
  inLoop : Bool := false
  deriving Inhabited

/-- A closed activation of the run: its key and what it cost. -/
structure Closed where
  key : UInt64
  entry : Nat
  insns : Nat
  tagMask : UInt64
  kinds : Array Cost
  segs : Array Nat
  bigint : Bool
  idiom : Bool
  deriving Inhabited

structure RS where
  regs : Array V
  /-- written bytes: a constant byte (`.c b`, 0) or byte `i` of a symbolic value -/
  mem : Std.HashMap UInt64 (V × Nat) := {}
  vn : Std.HashMap VKey Nat := {}
  bits : Array Nat := #[]
  defs : Array Def := #[]
  conds : Array CondRec := #[]
  acts : List Act := []
  closed : Array (Option Closed) := #[]
  nextSerial : Nat := 0
  storeSeq : Nat := 0
  symStores : Std.HashMap (Nat × Int × Nat) Nat := {}
  symLoads : Std.HashMap (Nat × Int × Nat) Nat := {}
  segStart : Bool := true
  pend : Array PendV := #[]
  /-- while `some id`, charges and tags wait on value `id` (`finishLive`) -/
  cur : Option Nat := none
  roots : Array V := #[]
  deriving Inhabited

def hashConsts : List UInt64 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x6a09e667, 0xbb67ae85, 0x3c6ef372,
   0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x428a2f98d728ae22, 0x7137449123ef65cd,
   0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009]
  |>.filter (· > 1)

@[inline] def mixH (h x : UInt64) : UInt64 := (h ^^^ x) * 0x100000001b3

def fnv (b : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for x in b.data do h := mixH h x.toUInt64
  return h

def readBytes (cfg : AgaveConfig) (m : GuestMem) (va : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push ((m.loadWithCfg cfg .b1 (va + i.toUInt64)).getD 0).toUInt8
  return out

def u64At (b : ByteArray) (o : Nat) : Nat :=
  (List.range 8).foldl (fun x i => x + (b.get! (o + i)).toNat <<< (8 * i)) 0

/-- The layout shape of a run's input space (as `solana-lift-mixed lift` reads it). -/
def layoutOf (space : ByteArray) : Except String SolanaLift.Path.Shape := do
  let n := u64At space 0
  let mut pos := 8
  let mut accts : Array Pos := #[]
  for _ in [0:n] do
    let m := space.get! pos
    let p : Pos := if m == 255 then
        .acct (space.get! (pos + 1) != 0) (space.get! (pos + 2) != 0) (space.get! (pos + 3) != 0)
          (u64At space (pos + 80))
      else .dup m.toNat
    accts := accts.push p
    pos := pos + p.size
  let base : SolanaLift.Path.Shape := { accounts := accts.toList, ixLen := u64At space pos, pointers := false }
  let ptrs := { base with pointers := true }
  if space.size == ptrs.size then return ptrs
  if space.size == base.size then return base
  throw "layout"

/-- Read a slice list `(ptr, len)` x `n` at `va` and hash the bytes. -/
def sliceBytes (cfg : AgaveConfig) (m : GuestMem) (va : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:min n 64] do
    let p := (m.loadWithCfg cfg .b8 (va + (16 * i).toUInt64)).getD 0
    let l := (m.loadWithCfg cfg .b8 (va + (16 * i + 8).toUInt64)).getD 0
    out := out ++ readBytes cfg m p (min l.toNat 4096)
  return out

def sysKey (n : Nat) : UInt32 := n.toUInt32

def kSha : UInt32 := sysKey 301243782
def kKeccak : UInt32 := sysKey 3615046331
def kFindPda : UInt32 := sysKey 1213221432
def kCreatePda : UInt32 := sysKey 2474062396
def kMemcpy : UInt32 := sysKey 1903019171
def kMemmove : UInt32 := sysKey 1128493560
def kMemset : UInt32 := sysKey 930151202
def kMemcmp : UInt32 := sysKey 1608310321

/-- What one run adds to the census. -/
structure Ctx2 where
  ver : Version
  cfg : AgaveConfig
  prog : VerifiedProgram
  ph : UInt64
  known : Std.HashMap Nat UInt8
  roBase : UInt64
  roSize : Nat

/-! ### Small helpers on the run state -/

def RS.bitsOf (rs : RS) : V → Nat
  | .c v => bitLen v
  | .s i => rs.bits.getD i 64

def RS.fresh (rs : RS) (bits : Nat) (d : Def := {}) : RS × V :=
  ({ rs with bits := rs.bits.push (min bits 64), defs := rs.defs.push d }, .s rs.bits.size)

def addKind (ks : Array Cost) (k : Nat) (c : Cost) : Array Cost :=
  ks.modify k (· + c)

/-- Record a tag event at `pc`: instance count, its cost now, its saving. -/
def topSerial (rs : RS) : Nat := match rs.acts with | a :: _ => a.serial | [] => 0

def RS.pendAt (rs : RS) (id : Nat) (f : PendV → PendV) : RS :=
  let p := if id < rs.pend.size then rs.pend else rs.pend ++ Array.replicate (id + 1 - rs.pend.size) ({} : PendV)
  { rs with pend := p.modify id fun x => f { x with act := topSerial rs } }

def tagEv (g : G) (rs : RS) (tag : Nat) (pc : Nat) (ph : UInt64) (now save : Cost) (k : Nat := 1) :
    G × RS :=
  if let some id := rs.cur then (g, rs.pendAt id fun (p : PendV) => { p with tags := (tag, pc, now, save) :: p.tags }) else
  let g := { g with tags := g.tags.modify tag (fun t =>
                    { t with n := t.n + k, now := t.now + now, save := t.save + save }),
                    sites := g.sites.insert (tag, ph, pc) }
  let rs := match rs.acts with
    | a :: rest => { rs with acts := { a with tagMask := a.tagMask ||| ((1 : UInt64) <<< tag.toUInt64) } :: rest }
    | [] => rs
  (g, rs)

/-- Charge `c` of kind `k` to the workload and to the running activation. -/
def charge (g : G) (rs : RS) (k : Nat) (c : Cost) : G × RS :=
  if let some id := rs.cur then (g, rs.pendAt id fun (p : PendV) => { p with costs := (k, c) :: p.costs }) else
  let g := { g with kinds := addKind g.kinds k c }
  let rs := match rs.acts with
    | a :: rest => { rs with acts := { a with kinds := addKind a.kinds k c } :: rest }
    | [] => rs
  (g, rs)

def cachedAlu (g : G) (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : Option UInt64) : G × Cost :=
  let key := (((((verIdx ver * 2 + w32.toNat) * 2 + imm.toNat) * 32 + opIdx op) * 2 +
    a.isSome.toNat) * 2 + b.isSome.toNat) * 2
  -- a multiplication's price depends on its constant (`mulOpW`)
  let key := if op == .mul then
      key + ((a.getD 0).toNat * 2 ^ 64 + (b.getD 0).toNat + 1) * 2 ^ 20 else key
  match g.costCache.get? key with
  | some c => (g, c)
  | none => let c := aluCost ver w32 imm op a b; ({ g with costCache := g.costCache.insert key c }, c)

def cachedJcc (g : G) (w32 : Bool) (c : JmpCond) (t : Bool) (a b : Option UInt64) : G × Cost :=
  let ci : Nat := match c with
    | .eq => 0 | .gt => 1 | .ge => 2 | .set => 3 | .ne => 4 | .sgt => 5 | .sge => 6 | .lt => 7
    | .le => 8 | .slt => 9 | .sle => 10
  let key := 1000000 + ((((w32.toNat * 16 + ci) * 2 + t.toNat) * 2 + a.isSome.toNat) * 2 + b.isSome.toNat)
  match g.costCache.get? key with
  | some x => (g, x)
  | none => let x := jccCost w32 c t a b; ({ g with costCache := g.costCache.insert key x }, x)

/-- The value the path holds for the byte at `va` before any write: a constant (stack, heap,
read-only data, an input byte the layout fixes) or the input byte, symbolic. -/
def entryByte (cx : Ctx2) (st : VmState) (va : UInt64) : Option UInt8 :=
  if va ≥ inputBase then
    cx.known.get? (va - inputBase).toNat
  else some (((st.mem.loadWithCfg cx.cfg .b1 va).getD 0).toUInt8)

/-! ### Loads and stores -/

def vId : V → Nat
  | .s i => i
  | .c _ => 0

/-- Load `w` bytes at the concrete address `va` as the path sees them. -/
def loadVal (g : G) (rs : RS) (cx : Ctx2) (st : VmState) (va : UInt64) (w : Nat) (concrete : UInt64)
    (pc : Nat) : G × RS × V := Id.run do
  let mut allConst := true
  let mut allInput := true
  let mut oneVal : Option Nat := none
  let mut same := true
  let mut h : UInt64 := mixH 0xcbf29ce484222325 va
  let mut pids : Array Nat := #[]
  for i in [0:w] do
    let x := va + i.toUInt64
    match rs.mem.get? x with
    | some (.c _, _) => allInput := false; same := false
    | some (.s id, j) =>
      allConst := false; allInput := false
      pids := pids.push id
      h := mixH (mixH h id.toUInt64) j.toUInt64
      if j != i then same := false
      match oneVal with
      | none => if i == 0 then oneVal := some id else same := false
      | some id0 => if id0 != id then same := false
    | none =>
      match entryByte cx st x with
      | some _ => allInput := false; same := false
      | none => allConst := false; same := false; h := mixH h (x + 0x5555)
  if allConst then return (g, rs, .c concrete)
  if allInput then
    let key : VKey := ⟨2000 + w, .c va, .c 0⟩
    match rs.vn.get? key with
    | some id => return (g, rs, .s id)
    | none =>
      let (rs, v) := rs.fresh (8 * w) { op := 2000 + w, a := .c va }
      let rs := { rs with vn := rs.vn.insert key (vId v) }
      let rs := { rs with cur := some (vId v) }
      let (g, rs) := charge g rs 8 { words := 1 }
      let rs := { rs with cur := none }
      return (g, rs, v)
  if same then
    if let some id := oneVal then
      if w == 8 || rs.bits.getD id 64 ≤ 8 * w then return (g, rs, .s id)
      let key : VKey := ⟨4000 + w, .s id, .c 0⟩
      match rs.vn.get? key with
      | some j => return (g, rs, .s j)
      | none =>
        let (rs, v) := rs.fresh (8 * w) { op := 4000 + w, a := .s id }
        let rs := { rs with vn := rs.vn.insert key (vId v) }
        let rs := { rs with cur := some (vId v) }
        -- a narrower reload of one stored value is `mkCat`'s mask, priced with the lowering's
        -- `andL` on one word (a masked term, no row, when the mask is a run)
        let m : UInt64 := (1 <<< (8 * w).toUInt64) - 1
        let c : Cost := slabCost (SolanaLift.Path.andL (SlabLin.word 0) (SlabLin.const (BitVec.ofNat 64 m.toNat)))
        let g := { g with maskConsts := g.maskConsts.insert m (g.maskConsts.getD m 0 + 1) }
        let (g, rs) := charge g rs 9 c
        let (g, rs) := tagEv g rs 6 pc cx.ph c c
        let rs := { rs with cur := none }
        return (g, rs, v)
  let key : VKey := ⟨3000 + w, .c h, .c 0⟩
  match rs.vn.get? key with
  | some id => return (g, rs, .s id)
  | none =>
    let (rs, v) := rs.fresh (8 * w) { op := 3000 + w, parts := pids }
    return (g, { rs with vn := rs.vn.insert key (vId v) }, v)

def storeVal (rs : RS) (va : UInt64) (w : Nat) (v : V) : RS := Id.run do
  let mut mem := rs.mem
  for i in [0:w] do
    let e : V × Nat := match v with
      | .c x => (.c ((x >>> (8 * i).toUInt64) &&& 255), 0)
      | .s id => (.s id, i)
    mem := mem.insert (va + i.toUInt64) e
  return { rs with mem }

/-- Symbolic bytes of a region a syscall wrote: one fresh value per eight bytes. -/
def freshBytes (g : G) (rs : RS) (va : UInt64) (n : Nat) : G × RS := Id.run do
  let mut g := g
  let mut rs := rs
  let mut i := 0
  while i < n do
    let k := min 8 (n - i)
    let (rs', v) := rs.fresh (8 * k)
    rs := storeVal rs' (va + i.toUInt64) k v
    rs := { rs with cur := some (vId v) }
    let (g', rs'') := charge g rs 8 { words := 1 }
    g := g'; rs := rs''
    rs := { rs with cur := none }
    i := i + 8
  return (g, rs)

/-! ### Bit-width bounds by form -/

def resBits (op : AluOp) (w32 : Bool) (ba bb : Nat) (bc : Option UInt64) : Nat :=
  let r := match op with
    | .add => max ba bb + 1
    | .sub | .neg => 64
    | .mul => ba + bb
    | .div => ba
    | .mod => match bc with | some c => min ba (bitLen (c - 1)) | none => min ba bb
    | .and => min ba bb
    | .or | .xor => max ba bb
    | .lsh => match bc with | some c => ba + (c &&& 63).toNat | none => 64
    | .rsh => match bc with | some c => ba - min ba (c &&& 63).toNat | none => ba
    | .mov => bb
    | .uhmul => 64
    | .hor64 => 64
    | _ => 64
  min (if w32 then min r 32 else r) 64

/-! ### Activations -/

def segInfo (prog : VerifiedProgram) (pc : Nat) : Nat × Bool × UInt32 := Id.run do
  let mut p := pc
  let mut n := 0
  let mut pure := true
  let mut wr : UInt32 := 0
  for _ in [0:64] do
    match prog.insns[p]? with
    | some (some i) =>
      n := n + 1
      wr := wr ||| (regUse i).2
      match i with
      | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .lddw .. | .endian .. => pure := pure
      | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. => pure := pure
      | _ => pure := false
      if endsSegment i then return (n, pure, wr)
      p := p + i.slots
    | _ => return (n, false, wr)
  return (n, false, wr)

def closeAct (rs : RS) (ph : UInt64) (a : Act) : RS :=
  let key := mixH (mixH (mixH a.hash ph) a.entry.toUInt64) 0x9e3779b97f4a7c15
  let c : Closed := { key := key, entry := a.entry, insns := a.insns, tagMask := a.tagMask,
                      kinds := a.kinds, segs := a.segs, bigint := a.muls ≥ 4 && a.muls * 20 ≥ a.insns, idiom := a.idiom }
  let closed := if a.serial < rs.closed.size then rs.closed.set! a.serial (some c)
    else (rs.closed ++ Array.replicate (a.serial + 1 - rs.closed.size) none).set! a.serial (some c)
  { rs with closed }

/-! ### Conditions at the end of a run -/

def outcomes (c : JmpCond) (t : Bool) : Option (Bool × Nat) :=
  -- (signed, allowed subset of {lt = 1, eq = 2, gt = 4})
  let m : Option (Bool × Nat) := match c with
    | .eq => some (false, 2) | .ne => some (false, 5)
    | .lt => some (false, 1) | .le => some (false, 3) | .gt => some (false, 4) | .ge => some (false, 6)
    | .slt => some (true, 1) | .sle => some (true, 3) | .sgt => some (true, 4) | .sge => some (true, 6)
    | .set => none
  m.map fun (s, x) => (s, if t then x else 7 - x)

def swapSet (x : Nat) : Nat := (if x &&& 1 != 0 then 4 else 0) ||| (x &&& 2) ||| (if x &&& 4 != 0 then 1 else 0)

/-- Unsigned interval of a condition on one symbolic value against a constant, as `condRange`
(64-bit) or on the low 32 bits (`w32`). -/
def condIv (cr : CondRec) : Option (Nat × Nat × Nat × Nat) :=
  -- (value id, lo, hi, max)
  let mx := if cr.w32 then 2 ^ 32 - 1 else maxU
  let clip (r : Nat × Nat) : Nat × Nat := (min r.1 mx, min r.2 mx)
  match cr.a, cr.b with
  | .s i, .c v =>
    let v := if cr.w32 then v &&& 0xFFFFFFFF else v
    (rangeOf cr.c cr.t v).map fun r => let r := clip r; (i, r.1, r.2, mx)
  | .c v, .s i =>
    if cr.c == .eq || cr.c == .lt || cr.c == .gt || cr.c == .le || cr.c == .ge then
      let v := if cr.w32 then v &&& 0xFFFFFFFF else v
      (rangeOf (swapOp cr.c) cr.t v).map fun r => let r := clip r; (i, r.1, r.2, mx)
    else none
  | _, _ => none

/-- The number of minimal intervals of a group (none strictly inside another), and their
intersection. -/
def minimal (ivs : Array (Nat × Nat × Nat)) : Array Nat × Nat × Nat := Id.run do
  -- (lo, hi, index); dedupe equal intervals, keep the first index
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut u : Array (Nat × Nat × Nat) := #[]
  for x in ivs do
    unless seen.contains (x.1, x.2.1) do seen := seen.insert (x.1, x.2.1); u := u.push x
  let s := u.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  let mut minH : Nat := 2 ^ 65
  let mut keep : Array Nat := #[]
  let mut L := 0
  let mut H := 2 ^ 65
  for x in s do
    if minH > x.2.1 then keep := keep.push x.2.2
    minH := min minH x.2.1
    L := max L x.1
    H := min H x.2.1
  return (keep, L, H)

/-- Price and tag the run's conditions, as `pruneConds` keeps them, and the rewritings. -/
def finishConds (g : G) (rs : RS) (cx : Ctx2) : G × RS := Id.run do
  let mut g := g
  let mut rs := rs
  let cs := rs.conds
  -- groups
  let mut r64 : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  let mut r32 : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  let mut other : Std.HashMap (Bool × Nat × V × V × Bool) Nat := {}
  for h : k in [0:cs.size] do
    let cr := cs[k]
    match condIv cr with
    | some (i, lo, hi, _) =>
      if cr.w32 then r32 := r32.insert i ((r32.getD i #[]).push (lo, hi, k))
      else r64 := r64.insert i ((r64.getD i #[]).push (lo, hi, k))
    | none =>
      let ci : Nat := match cr.c with
        | .eq => 0 | .gt => 1 | .ge => 2 | .set => 3 | .ne => 4 | .sgt => 5 | .sge => 6 | .lt => 7
        | .le => 8 | .slt => 9 | .sle => 10
      -- `condEq` writes `ne t` as `eq !t`
      let key := if !cr.w32 && cr.c == .ne then (false, 0, cr.a, cr.b, !cr.t)
        else (cr.w32, ci, cr.a, cr.b, cr.t)
      unless other.contains key do other := other.insert key k
  -- the kept conditions, priced
  let mut kept : Array Nat := #[]
  let price (g : G) (cr : CondRec) : G × Cost :=
    cachedJcc g cr.w32 cr.c cr.t cr.a.const? cr.b.const?
  let mut mergeSave : Array (Nat × Cost) := #[]
  for (_, ivs) in r64.toList do
    let (ks, L, H) := minimal ivs
    kept := kept ++ ks
    let need := if L == H then 1 else (if L > 0 then 1 else 0) + (if H < maxU then 1 else 0)
    if ks.size > need then
      let mut now : Cost := {}
      for k in ks do
        let (g', c) := price g cs[k]!; g := g'; now := now + c
      let after : Cost := if L == H then { rows := 1 } else
        { rows := 2 * (need : Int), words := need }
      mergeSave := mergeSave.push (ks[0]!, (now - after).pos)
  -- 32-bit: `pruneConds` keeps every distinct one; minimal intervals and merging are new
  let mut w32Save : Array (Nat × Cost) := #[]
  for (_, ivs) in r32.toList do
    let mut seen : Std.HashSet (Nat × Nat) := {}
    let mut distinct : Array Nat := #[]
    for x in ivs do
      unless seen.contains (x.1, x.2.1) do seen := seen.insert (x.1, x.2.1); distinct := distinct.push x.2.2
    kept := kept ++ distinct
    let (ks, L, H) := minimal ivs
    let mx := 2 ^ 32 - 1
    let need := if L == H then 1 else (if L > 0 then 1 else 0) + (if H < mx then 1 else 0)
    if distinct.size > min ks.size need then
      let mut now : Cost := {}
      for k in distinct do
        let (g', c) := price g cs[k]!; g := g'; now := now + c
      let after : Cost := if L == H then { rows := 1 } else { rows := 2 * (need : Int), words := need }
      w32Save := w32Save.push (distinct[0]!, (now - after).pos)
  -- two values (and everything else): repeats dropped; relations on one pair merged
  let mut pairs : Std.HashMap (Bool × Bool × V × V) (Array Nat) := {}
  for (_, k) in other.toList do
    kept := kept.push k
    let cr := cs[k]!
    match cr.a, cr.b, outcomes cr.c cr.t with
    | .s _, .s _, some (sg, _) =>
      let key := if hash cr.a ≤ hash cr.b then (cr.w32, sg, cr.a, cr.b) else (cr.w32, sg, cr.b, cr.a)
      pairs := pairs.insert key ((pairs.getD key #[]).push k)
    | _, _, _ => pure ()
  let mut relSave : Array (Nat × Cost) := #[]
  for ((_, _, a0, _), ks) in pairs.toList do
    if ks.size > 1 then
      let mut allowed := 7
      let mut now : Cost := {}
      for k in ks do
        let cr := cs[k]!
        let (_, m) := (outcomes cr.c cr.t).getD (false, 7)
        allowed := allowed &&& (if cr.a == a0 then m else swapSet m)
        let (g', c) := price g cr; g := g'; now := now + c
      let after : Cost := if allowed == 2 then { rows := 1 }
        else if allowed == 5 then { rows := 2, words := 1 }
        else if allowed == 7 then {} else { rows := 2, words := 1 }
      relSave := relSave.push (ks[0]!, (now - after).pos)
  -- charge the kept conditions; tag loops, division guards and carries
  for k in kept do
    let cr := cs[k]!
    let (g', c) := price g cr; g := g'
    g := { g with kinds := addKind g.kinds 6 c }
    if let some (some cl) := rs.closed[cr.act]? then
      rs := { rs with closed := rs.closed.set! cr.act (some { cl with kinds := addKind cl.kinds 6 c }) }
    let tagAt (g : G) (rs : RS) (tag : Nat) (now save : Cost) : G × RS :=
      let g := { g with tags := g.tags.modify tag (fun t =>
                        { t with n := t.n + 1, now := t.now + now, save := t.save + save }),
                        sites := g.sites.insert (tag, cx.ph, cr.pc) }
      let rs := match rs.closed[cr.act]? with
        | some (some cl) =>
          let cl2 := { cl with tagMask := cl.tagMask ||| ((1 : UInt64) <<< tag.toUInt64) }
          { rs with closed := rs.closed.set! cr.act (some cl2) }
        | _ => rs
      (g, rs)
    if cr.inLoop then (g, rs) := tagAt g rs 14 c {}
    if cr.divGuard then (g, rs) := tagAt g rs 29 c {}
    -- an unsigned comparison of an addition's result with one of its operands, or of a
    -- subtraction's operands: the carry word of that addition already holds it
    let isUns := cr.c == .lt || cr.c == .ge || cr.c == .gt || cr.c == .le
    if isUns && !cr.w32 then
      let defOf (v : V) : Def := match v with | .s i => rs.defs.getD i {} | _ => {}
      let addOf (r x : V) : Bool :=
        let d := defOf r
        (d.op / 4 == opIdx .add && d.op % 4 / 2 == 0) && (d.a == x || d.b == x)
      let subOf (x y : V) : Bool :=
        rs.vn.contains ⟨opIdx .sub * 4, x, y⟩ || rs.vn.contains ⟨opIdx .sub * 4 + 1, x, y⟩ ||
        rs.vn.contains ⟨opIdx .sub * 4, y, x⟩ || rs.vn.contains ⟨opIdx .sub * 4 + 1, y, x⟩
      if addOf cr.a cr.b || addOf cr.b cr.a || subOf cr.a cr.b then
        (g, rs) := tagAt g rs 9 c (c - { rows := 1 }).pos
  for (k, s) in mergeSave do
    let cr := cs[k]!
    g := { g with tags := g.tags.modify 10 fun t => { t with n := t.n + 1, save := t.save + s },
                  sites := g.sites.insert (10, cx.ph, cr.pc) }
    if let some (some cl) := rs.closed[cr.act]? then
      rs := { rs with closed := rs.closed.set! cr.act (some { cl with tagMask := cl.tagMask ||| ((1 : UInt64) <<< 10) }) }
  for (k, s) in w32Save do
    let cr := cs[k]!
    g := { g with tags := g.tags.modify 11 fun t => { t with n := t.n + 1, save := t.save + s },
                  sites := g.sites.insert (11, cx.ph, cr.pc) }
    if let some (some cl) := rs.closed[cr.act]? then
      rs := { rs with closed := rs.closed.set! cr.act (some { cl with tagMask := cl.tagMask ||| ((1 : UInt64) <<< 11) }) }
  for (k, s) in relSave do
    let cr := cs[k]!
    g := { g with tags := g.tags.modify 12 fun t => { t with n := t.n + 1, save := t.save + s },
                  sites := g.sites.insert (12, cx.ph, cr.pc) }
    if let some (some cl) := rs.closed[cr.act]? then
      rs := { rs with closed := rs.closed.set! cr.act (some { cl with tagMask := cl.tagMask ||| ((1 : UInt64) <<< 12) }) }
  return (g, rs)

/-- Charge what the path needs: the values the conditions, the outputs (register 0, the bytes
left in the input regions), syscall arguments and table accesses read, and everything they
are made of. A value nothing reads is no expression of the lifted path (`shareE` lowers what
the conditions and outputs reach). -/
def finishLive (g : G) (rs : RS) (cx : Ctx2) : G × RS := Id.run do
  let mut g := g
  let mut rs := rs
  let n := rs.bits.size
  let mut live : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let push (st : Array Nat) (v : V) : Array Nat := match v with | .s i => st.push i | _ => st
  for v in rs.roots do stack := push stack v
  for cr in rs.conds do stack := push (push stack cr.a) cr.b
  for (va, (v, _)) in rs.mem.toList do
    if va ≥ inputBase then stack := push stack v
  while h : stack.size > 0 do
    let i := stack[stack.size - 1]!
    stack := stack.pop
    if i < n && !live[i]! then
      live := live.set! i true
      let d := rs.defs.getD i {}
      stack := push (push stack d.a) d.b
      for p in d.parts do stack := stack.push p
  for h : i in [0:rs.pend.size] do
    if !(live.getD i false) then continue
    let p := rs.pend[i]!
    for (k, c) in p.costs do
      g := { g with kinds := addKind g.kinds k c }
      if let some (some cl) := rs.closed[p.act]? then
        rs := { rs with closed := rs.closed.set! p.act (some { cl with kinds := addKind cl.kinds k c }) }
    for (tag, pc, now, save) in p.tags do
      g := { g with tags := g.tags.modify tag (fun t =>
                    { t with n := t.n + 1, now := t.now + now, save := t.save + save }),
                    sites := g.sites.insert (tag, cx.ph, pc) }
      if let some (some cl) := rs.closed[p.act]? then
        let cl2 := { cl with tagMask := cl.tagMask ||| ((1 : UInt64) <<< tag.toUInt64) }
        rs := { rs with closed := rs.closed.set! p.act (some cl2) }
  let deadOps := (List.range (min n rs.pend.size)).foldl (fun s i =>
    if live.getD i false then s else s + (rs.pend[i]!.costs.foldl (fun t (_, c) => t + c) ({} : Cost))) ({} : Cost)
  g := { g with dead := g.dead + deadOps }
  return (g, rs)

/-- Merge the run's closed activations into the templates. -/
def finishActs (g : G) (rs : RS) (cx : Ctx2) : G := Id.run do
  let mut g := g
  for o in rs.closed do
    let some cl := o | continue
    let us := cl.kinds.foldl (fun s c => s + c) ({} : Cost)
    if cl.bigint then
      g := { g with tags := g.tags.modify 23 fun t => { t with n := t.n + 1, now := t.now + us } }
    if cl.idiom then
      g := { g with tags := g.tags.modify 24 fun t => { t with n := t.n + 1, now := t.now + us } }
    let mask := cl.tagMask ||| (if cl.bigint then (1 : UInt64) <<< 23 else 0) |||
      (if cl.idiom then (1 : UInt64) <<< 24 else 0)
    for t in [0:NT] do
      if (mask >>> t.toUInt64) &&& 1 == 1 then g := { g with tmplTags := g.tmplTags.insert (t, cl.key) }
    match g.tmpls.get? cl.key with
    | some t => g := { g with tmpls := g.tmpls.insert cl.key { t with count := t.count + 1 } }
    | none =>
      let t0 : Tmpl := { prog := cx.ph, entry := cl.entry, count := 1, insns := cl.insns, kinds := cl.kinds, segs := cl.segs }
      g := { g with tmpls := g.tmpls.insert cl.key t0 }
  return g

/-! ### One run -/

/-- Extra state kept across the runs of one transaction. -/
structure TxS where
  hashes : Std.HashSet UInt64 := {}
  pdas : Std.HashSet UInt64 := {}
  deriving Inhabited

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def runOne (g0 : G) (tx0 : TxS) (d : RunDump.Run) : Except String (G × TxS) := do
  let (image, prog) ← RunDump.program d
  let st0 := entryVm image prog d
  let known : Std.HashMap Nat UInt8 := match layoutOf d.space with
    | .ok sh => Std.HashMap.ofList sh.known
    | .error _ => {}
  let cx : Ctx2 := { ver := prog.version, cfg := prog.cfg, prog := prog, ph := d.textHash, known := known,
                     roBase := st0.mem.rodata.vaddr, roSize := st0.mem.rodata.data.size }
  let ver := prog.version
  let mut g := { g0 with runs := g0.runs + 1 }
  let mut tx := tx0
  let regs0 : Array V := (List.range 11).toArray.map fun r => V.c (d.regs.getD r 0)
  let mut rs : RS := { regs := regs0, acts := [{ serial := 0, entry := d.entryPc }], nextSerial := 1 }
  let mut st := st0
  let mut si := 0
  let mut done := false
  for _ in [0:d.steps + 16] do
    if done then break
    let some (some i) := prog.insns[st.pc]? | throw s!"no instruction at pc {st.pc}"
    let pc := st.pc
    g := { g with steps := g.steps + 1 }
    -- a segment starts: key it into the activation, and notice a loop iteration
    if rs.segStart then
      let (a :: rest) := rs.acts | throw "no activation"
      let again := a.seen.contains pc
      unless g.segInfo.contains (cx.ph, pc) do
        g := { g with segInfo := g.segInfo.insert (cx.ph, pc) (segInfo prog pc) }
      rs := { rs with segStart := false, acts := { a with hash := mixH a.hash pc.toUInt64,
                                                          seen := a.seen.insert pc, inLoop := again, segs := a.segs.push pc } :: rest }
    let inLoop := match rs.acts with | a :: _ => a.inLoop | [] => false
    rs := match rs.acts with
      | a :: rest => { rs with acts := { a with insns := a.insns + 1 } :: rest }
      | [] => rs
    if inLoop then (g, rs) := tagEv g rs 13 pc cx.ph {} {}
    if endsSegment i then rs := { rs with segStart := true }
    match i with
    | .callSyscall key =>
      let some e := d.sys[si]? | throw s!"syscall {key} at pc {pc} was not recorded"
      rs := { rs with roots := rs.roots ++ (rs.regs.extract 1 6) }
      -- the path's view of what the syscall reads and writes
      let r1 := st.getReg 1; let r2 := st.getReg 2; let r3 := st.getReg 3
      let mut r0V : V := .c 0
      if key == kMemcpy || key == kMemmove then
        let n := min r3.toNat (1 <<< 20)
        let mut srcs : Array (V × Nat) := #[]
        for j in [0:n] do
          let x := r2 + j.toUInt64
          match rs.mem.get? x with
          | some e => srcs := srcs.push e
          | none =>
            match entryByte cx st x with
            | some b => srcs := srcs.push (.c b.toUInt64, 0)
            | none =>
              let key : VKey := ⟨2001, .c x, .c 0⟩
              match rs.vn.get? key with
              | some id => srcs := srcs.push (.s id, 0)
              | none =>
                let (rs', v) := rs.fresh 8 { op := 2001, a := .c x }
                rs := { rs' with vn := rs'.vn.insert key (vId v) }
                rs := { rs with cur := some (vId v) }
                let (g', rs'') := charge g rs 8 { words := 1 }
                g := g'; rs := rs''
                rs := { rs with cur := none }
                srcs := srcs.push (v, 0)
        let mut mem := rs.mem
        for h : j in [0:srcs.size] do mem := mem.insert (r1 + j.toUInt64) srcs[j]
        rs := { rs with mem }
      else if key == kMemset then
        let n := min r3.toNat (1 <<< 20)
        let bv : V × Nat := match rs.regs[2]! with
          | .c v => (.c (v &&& 255), 0)
          | v => (v, 0)
        let mut mem := rs.mem
        for j in [0:n] do mem := mem.insert (r1 + j.toUInt64) bv
        rs := { rs with mem }
      else if key == kMemcmp then
        let n := min r3.toNat 4096
        let ba := readBytes cx.cfg st.mem r1 n
        let bb := readBytes cx.cfg st.mem r2 n
        let k := ((List.range n).find? fun j => ba.get! j != bb.get! j).getD n
        let symAt (x : UInt64) : Bool := match rs.mem.get? x with
          | some (.s _, _) => true
          | some _ => false
          | none => (entryByte cx st x).isNone
        let mut nb := 0
        for j in [0:min (k + 1) n] do
          if symAt (r1 + j.toUInt64) || symAt (r2 + j.toUInt64) then nb := nb + 1
        if nb > 0 then
          let now : Cost := { rows := (nb : Int) + (if k < n then 1 else 0), words := if k < n then 1 else 0 }
          let nw := ceilDiv (min (k + 1) n) 8
          let after : Cost := { rows := (nw : Int) + (if k < n then 1 else 0), words := if k < n then 1 else 0 }
          (g, rs) := charge g rs 10 now
          (g, rs) := tagEv g rs 22 pc cx.ph now (now - after).pos
          (g, rs) := freshBytes g rs (st.getReg 4) 4
      else if key == kSha || key == kKeccak then
        let content := sliceBytes cx.cfg st.mem r1 r2.toNat
        let blocks := if key == kSha then ceilDiv (content.size + 9) 64 else ceilDiv (content.size + 1) 136
        let cop := Float.ofNat blocks * (if key == kSha then pSha else pKeccak)
        let c : Cost := { cop }
        (g, rs) := charge g rs 12 c
        let hk := mixH (fnv content) key.toUInt64
        if tx.hashes.contains hk then (g, rs) := tagEv g rs 20 pc cx.ph c c
        if g.hashSeen.contains hk then (g, rs) := tagEv g rs 25 pc cx.ph c c
        tx := { tx with hashes := tx.hashes.insert hk }
        g := { g with hashSeen := g.hashSeen.insert hk 1 }
      else if key == kFindPda || key == kCreatePda then
        let seeds := sliceBytes cx.cfg st.mem r1 r2.toNat
        let pid := readBytes cx.cfg st.mem r3 32
        let content := seeds ++ pid
        let iters := if key == kFindPda then
            -- the bump the runtime found, after the recorded writes
            let bumpVa := st.getReg 5
            let bump := (e.changes.foldl (fun acc (va, b) =>
              if va ≤ bumpVa && bumpVa < va + b.size.toUInt64 then some (b.get! (bumpVa - va).toNat) else acc)
              none).getD 255
            256 - bump.toNat
          else 1
        let blocks := ceilDiv (seeds.size + (if key == kFindPda then 1 else 0) + 32 + 21 + 9) 64
        let c : Cost := { cop := Float.ofNat (iters * blocks) * pSha }
        (g, rs) := charge g rs 12 c
        let hk := mixH (fnv content) key.toUInt64
        if tx.pdas.contains hk then (g, rs) := tagEv g rs 21 pc cx.ph c c
        if g.pdaSeen.contains hk then (g, rs) := tagEv g rs 26 pc cx.ph c c
        tx := { tx with pdas := tx.pdas.insert hk }
        g := { g with pdaSeen := g.pdaSeen.insert hk 1 }
      if !(key == kMemcpy || key == kMemmove || key == kMemset) then
        for (va, b) in e.changes do
          (g, rs) := freshBytes g rs va b.size
        let (rs', v) := rs.fresh 64
        rs := rs'; r0V := v
      rs := { rs with regs := rs.regs.set! 0 r0V }
      -- the machine, as `RunDump.replay` does it
      let mut m ← resize st.mem e.sizes
      for (va, b) in e.changes do
        m ← applyChange m va b
      st := { (st.setReg 0 e.r0) with mem := m, cu := Int64.ofNat e.cuAfter, pc := st.pc + 1 }
      si := si + 1
      if e.status != 0 then done := true
    | _ =>
      match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
      | .halt _ _ =>
        rs := { rs with roots := rs.roots.push rs.regs[0]! }
        done := true
      | .cont st' =>
        -- the path's view of the instruction
        let doAlu (g : G) (rs : RS) (w32 imm : Bool) (op : AluOp) (dr : Reg) (aV bV : V) : G × RS := Id.run do
          let mut g := g
          let mut rs := rs
          let r := st'.getReg dr
          for x in [aV, bV] do
            if let .c v := x then
              if hashConsts.contains v then
                rs := match rs.acts with
                  | a :: rest => { rs with acts := { a with idiom := true } :: rest }
                  | [] => rs
          if op == .mov && !w32 then return (g, { rs with regs := rs.regs.set! dr.toNat bV })
          let aC := if op == .mov then some (0 : UInt64) else aV.const?
          if aC.isSome && bV.const?.isSome then
            return (g, { rs with regs := rs.regs.set! dr.toNat (.c r) })
          let code := opIdx op * 4 + w32.toNat * 2 + imm.toNat
          let key : VKey := ⟨code, aV, bV⟩
          if let some id := rs.vn.get? key then
            return (g, { rs with regs := rs.regs.set! dr.toNat (.s id) })
          rs := { rs with cur := some rs.bits.size }
          let bC := bV.const?
          let (g1, cost) := cachedAlu g ver w32 imm op aC bC
          g := g1
          -- the second operand's constant as the lowering reads it
          let cOf (c : UInt64) : UInt64 :=
            if w32 then c &&& 0xFFFFFFFF
            else if imm && ver.enablePqr && (op == .div || op == .mod || op == .uhmul) then c &&& 0xFFFFFFFF
            else c
          let comm := op == .add || op == .mul || op == .and || op == .or || op == .xor
          if comm && rs.vn.contains ⟨code, bV, aV⟩ then
            (g, rs) := tagEv g rs 8 pc cx.ph cost cost
          let k := opKind op
          let k := if (op == .lsh || op == .rsh || op == .arsh) && bC.isNone then 1 else k
          (g, rs) := charge g rs k cost
          let ba := rs.bitsOf aV
          let bb := rs.bitsOf bV
          -- 32-bit results the lowering sign-extends (`ext32L`) are not bounded by 2^32
          let sx := !ver.explicitSignExt
          let signExt := w32 && ((sx && (op == .add || op == .sub)) || (sx && op == .mul && !ver.enablePqr) ||
            (op == .mov && !imm && ver.explicitSignExt))
          let rb := if signExt then 64 else resBits op w32 ba bb (bC.map cOf)
          let (rs1, v) := rs.fresh rb { op := code, a := aV, b := bV }
          rs := { rs1 with vn := rs1.vn.insert key (vId v), regs := rs1.regs.set! dr.toNat v }
          -- multiplication bookkeeping for the activation
          if op == .mul || op == .uhmul || op == .shmul || op == .div || op == .mod then
            rs := match rs.acts with
              | a :: rest => { rs with acts := { a with muls := a.muls + 1 } :: rest }
              | [] => rs
          -- the patterns
          let oneConst : Option UInt64 := match aV, bV with
            | .c x, .s _ => some x
            | .s _, .c y => some (cOf y)
            | _, _ => none
          if op == .mul then
            match oneConst with
            | some c =>
              let row := mulRowCost ver w32 imm aC bC
              let cc0 := if w32 then c &&& 0xFFFFFFFF else c
              g := { g with mulConsts := g.mulConsts.insert cc0 (g.mulConsts.getD cc0 0 + 1) }
              (g, rs) := tagEv g rs 0 pc cx.ph cost (row - cost)
              if (mulDigits (if w32 then 32 else 64) c).length ≤ 2 then
                (g, rs) := tagEv g rs 27 pc cx.ph cost (row - cost)
            | none =>
              (g, rs) := tagEv g rs 4 pc cx.ph cost {}
              if ba ≤ 32 && bb ≤ 32 then (g, rs) := tagEv g rs 3 pc cx.ph cost {}
          if (op == .div || op == .mod) then
            if let .c y := bV then
              let c := cOf y
              if c != 0 && c &&& (c - 1) == 0 then
                (g, rs) := tagEv g rs 1 pc cx.ph cost cost
              else
                (g, rs) := tagEv g rs 2 pc cx.ph cost (cost - divConstCost c (op == .mod))
          if op == .uhmul || op == .shmul then (g, rs) := tagEv g rs 28 pc cx.ph cost {}
          if w32 then
            let (g2, c64) := cachedAlu g ver false imm op aC bC
            g := g2
            let ext := if op == .mov then cost else (cost - c64).pos
            if ext.rows > 0 || ext.words > 0 then
              (g, rs) := tagEv g rs 5 pc cx.ph ext ext
              g := { g with exts := if signExt then (g.exts.1, g.exts.2 + 1) else (g.exts.1 + 1, g.exts.2) }
          if (op == .and || op == .or) && oneConst.isSome then
            let (g2, c64) := cachedAlu g ver false imm op aC bC
            g := g2
            (g, rs) := tagEv g rs 6 pc cx.ph c64 c64
            if let some c := oneConst then
              let m := (if op == .and then c else ~~~c) &&& (if w32 then 0xFFFFFFFF else 0xFFFFFFFFFFFFFFFF)
              g := { g with maskConsts := g.maskConsts.insert m (g.maskConsts.getD m 0 + 1) }
          let ident := match oneConst with
            | some c => ((op == .add || op == .sub || op == .or || op == .xor || op == .lsh ||
                op == .rsh || op == .arsh) && c == 0) || ((op == .mul || op == .div) && c == 1) ||
                (op == .and && (c == 0xFFFFFFFFFFFFFFFF || (w32 && c == 0xFFFFFFFF)))
            | none => false
          if ident && !w32 then (g, rs) := tagEv g rs 7 pc cx.ph cost cost
          rs := { rs with cur := none }
          return (g, rs)
        match i with
        | .alu64Imm op dr imm => (g, rs) := doAlu g rs false true op dr rs.regs[dr.toNat]! (.c (sext32To64 imm))
        | .alu32Imm op dr imm => (g, rs) := doAlu g rs true true op dr rs.regs[dr.toNat]! (.c (sext32To64 imm))
        | .alu64Reg op dr sr =>
          let bV := rs.regs[sr.toNat]!
          if (op == .div || op == .mod) && bV.const?.isNone then
            let act := match rs.acts with | a :: _ => a.serial | [] => 0
            rs := { rs with conds := rs.conds.push { w32 := false, c := .ne, a := bV, b := .c 0, t := true,
                                                     pc, act, inLoop, divGuard := true } }
          (g, rs) := doAlu g rs false false op dr rs.regs[dr.toNat]! bV
        | .alu32Reg op dr sr =>
          let bV := rs.regs[sr.toNat]!
          if (op == .div || op == .mod) && bV.const?.isNone then
            let act := match rs.acts with | a :: _ => a.serial | [] => 0
            rs := { rs with conds := rs.conds.push { w32 := true, c := .ne, a := bV, b := .c 0, t := true,
                                                     pc, act, inLoop, divGuard := true } }
          (g, rs) := doAlu g rs true false op dr rs.regs[dr.toNat]! bV
        | .endian k dr =>
          match rs.regs[dr.toNat]! with
          | .c _ => rs := { rs with regs := rs.regs.set! dr.toNat (.c (st'.getReg dr)) }
          | aV =>
            let key : VKey := ⟨5000 + (match k with | .le16 => 0 | .le32 => 1 | .le64 => 2 | .be16 => 3 | .be32 => 4 | .be64 => 5), aV, .c 0⟩
            match rs.vn.get? key with
            | some id => rs := { rs with regs := rs.regs.set! dr.toNat (.s id) }
            | none =>
              let c := if endianLowered k then slabCost (endianW k (SlabLin.word 0)) else {}
              rs := { rs with cur := some rs.bits.size }
              (g, rs) := charge g rs 11 c
              rs := { rs with cur := none }
              let (rs1, v) := rs.fresh 64 { op := key.op, a := aV }
              rs := { rs1 with vn := rs1.vn.insert key (vId v), regs := rs1.regs.set! dr.toNat v }
        | .lddw dr imm =>
          if hashConsts.contains imm then
            rs := match rs.acts with
              | a :: rest => { rs with acts := { a with idiom := true } :: rest }
              | [] => rs
          rs := { rs with regs := rs.regs.set! dr.toNat (.c imm) }
        | .ldx w dr sr off =>
          let va := st.getReg sr + sext16 off
          let n := w.bytes.toNat
          match rs.regs[sr.toNat]! with
          | .c _ =>
            let (g', rs', v) := loadVal g rs cx st va n (st'.getReg dr) pc
            g := g'; rs := { rs' with regs := rs'.regs.set! dr.toNat v }
          | .s aid =>
            let c : Cost := { tables := 1 }
            (g, rs) := charge g rs 7 c
            (g, rs) := tagEv g rs 15 pc cx.ph c {}
            rs := { rs with roots := rs.roots.push (.s aid) }
            let akey := (aid, off.toInt, n)
            let mut fwd : Option V := none
            match rs.symStores.get? akey with
            | some seq =>
              if seq == rs.storeSeq then
                (g, rs) := tagEv g rs 17 pc cx.ph c c
                fwd := (rs.mem.get? va).map (·.1)
            | none =>
              match rs.symLoads.get? akey with
              | some seq => if seq == rs.storeSeq then (g, rs) := tagEv g rs 18 pc cx.ph c c
              | none => pure ()
            if cx.roBase ≤ va && va < cx.roBase + cx.roSize.toUInt64 then
              (g, rs) := tagEv g rs 19 pc cx.ph c {}
            rs := { rs with symLoads := rs.symLoads.insert akey rs.storeSeq }
            match fwd with
            | some v => rs := { rs with regs := rs.regs.set! dr.toNat v }
            | none =>
              let (rs1, v) := rs.fresh (8 * n)
              rs := { rs1 with regs := rs1.regs.set! dr.toNat v }
              rs := { rs with cur := some (vId v) }
              (g, rs) := charge g rs 8 { words := 1 }
              rs := { rs with cur := none }
        | .stx w dr sr off =>
          let va := st.getReg dr + sext16 off
          let n := w.bytes.toNat
          let vV := rs.regs[sr.toNat]!
          rs := { rs with storeSeq := rs.storeSeq + 1 }
          match rs.regs[dr.toNat]! with
          | .c _ => rs := storeVal rs va n vV
          | .s aid =>
            let c : Cost := { tables := 1 }
            (g, rs) := charge g rs 7 c
            (g, rs) := tagEv g rs 16 pc cx.ph c {}
            rs := { rs with roots := (rs.roots.push (.s aid)).push vV }
            rs := storeVal { rs with symStores := rs.symStores.insert (aid, off.toInt, n) rs.storeSeq } va n vV
        | .stImm w dr off imm =>
          let va := st.getReg dr + sext16 off
          let n := w.bytes.toNat
          let vV : V := .c (sext32To64 imm)
          rs := { rs with storeSeq := rs.storeSeq + 1 }
          match rs.regs[dr.toNat]! with
          | .c _ => rs := storeVal rs va n vV
          | .s aid =>
            let c : Cost := { tables := 1 }
            (g, rs) := charge g rs 7 c
            (g, rs) := tagEv g rs 16 pc cx.ph c {}
            rs := { rs with roots := (rs.roots.push (.s aid)).push vV }
            rs := storeVal { rs with symStores := rs.symStores.insert (aid, off.toInt, n) rs.storeSeq } va n vV
        | .jcc64Imm c dr _ _ | .jcc32Imm c dr _ _ | .jcc64Reg c dr _ _ | .jcc32Reg c dr _ _ =>
          let w32 := match i with | .jcc32Imm .. | .jcc32Reg .. => true | _ => false
          let (bV, bv) : V × UInt64 := match i with
            | .jcc64Reg _ _ s _ | .jcc32Reg _ _ s _ => (rs.regs[s.toNat]!, st.getReg s)
            | .jcc64Imm _ _ _ imm | .jcc32Imm _ _ _ imm => (.c (sext32To64 imm), sext32To64 imm)
            | _ => (.c 0, 0)
          let aV := rs.regs[dr.toNat]!
          if aV.const?.isNone || bV.const?.isNone then
            let t := if w32 then evalJcc32 c (st.getReg dr) bv else evalJcc64 c (st.getReg dr) bv
            let act := match rs.acts with | a :: _ => a.serial | [] => 0
            rs := { rs with conds := rs.conds.push { w32, c, a := aV, b := bV, t, pc, act, inLoop } }
        | .callReg r =>
          if let .s _ := rs.regs[r.toNat]! then
            let act := match rs.acts with | a :: _ => a.serial | [] => 0
            rs := { rs with conds := rs.conds.push { w32 := false, c := .eq, a := rs.regs[r.toNat]!,
                                                     b := .c (st.getReg r), t := true, pc, act, inLoop } }
        | _ => pure ()
        -- calls and returns
        match i with
        | .callImm _ | .callReg _ =>
          if st'.frames.size > st.frames.size then
            rs := { rs with acts := { serial := rs.nextSerial, entry := st'.pc } :: rs.acts,
                            nextSerial := rs.nextSerial + 1 }
        | .exit =>
          match rs.acts with
          | a :: rest => if rest.isEmpty then pure () else rs := closeAct { rs with acts := rest } cx.ph a
          | [] => pure ()
        | _ => pure ()
        st := st'
  -- the run ended: close what is open, price the conditions, keep the templates
  for a in rs.acts do rs := closeAct rs cx.ph a
  rs := { rs with acts := [] }
  let before := g0.kinds.foldl (· + ·) ({} : Cost)
  let (g1, rs1) := finishConds g rs cx
  let (g2, rs2) := finishLive g1 rs1 cx
  g := finishActs g2 rs2 cx
  let after := g.kinds.foldl (· + ·) ({} : Cost)
  g := { g with perRun := g.perRun.push (s!"tx{d.tx}/run-{d.index}.bin", after - before) }
  return (g, tx)

/-! ## Report -/

def pct (a b : Float) : String := if b == 0 then "-" else fmt (100 * a / b) ++ "%"

/-- Pairs of templates of one function that differ in one short pure branch arm (at most two
segments of at most eight instructions on each side, no memory, call or syscall): the
templates a select would save and the select rows it would add (one AND row and word per
register an arm writes, per execution). -/
def selectCensus (g : G) : Nat × Nat × Nat × Cost := Id.run do
  let mut groups : Std.HashMap (UInt64 × Nat) (Array UInt64) := {}
  for (k, t) in g.tmpls.toList do
    groups := groups.insert (t.prog, t.entry) ((groups.getD (t.prog, t.entry) #[]).push k)
  let mut saved := 0
  let mut fams := 0
  let mut execs := 0
  let mut added : Cost := {}
  for ((ph, _), ks) in groups.toList do
    if ks.size < 2 then continue
    let ks := ks.extract 0 300
    let ts := ks.map fun k => (g.tmpls.get? k).getD default
    let mut parent : Array Nat := (List.range ts.size).toArray
    let find (p : Array Nat) (i : Nat) : Nat := Id.run do
      let mut x := i
      for _ in [0:ts.size] do
        if p[x]! == x then break
        x := p[x]!
      return x
    let mut wrOf : Array UInt32 := Array.replicate ts.size 0
    for hi : i in [0:ts.size] do
      for j in [i+1:ts.size] do
        let A := ts[i].segs
        let B := ts[j]!.segs
        let mut p := 0
        while p < A.size && p < B.size && A[p]! == B[p]! do p := p + 1
        let mut q := 0
        while q < A.size - p && q < B.size - p && A[A.size - 1 - q]! == B[B.size - 1 - q]! do q := q + 1
        let X := A.extract p (A.size - q)
        let Y := B.extract p (B.size - q)
        if X.size ≤ 2 && Y.size ≤ 2 && X.size + Y.size ≥ 1 && p > 0 then
          let ok := (X ++ Y).all fun s => match g.segInfo.get? (ph, s) with
            | some (n, pure, _) => pure && n ≤ 8
            | none => false
          if ok then
            let wr := (X ++ Y).foldl (fun w s => w ||| (match g.segInfo.get? (ph, s) with
              | some (_, _, x) => x | none => 0)) (0 : UInt32)
            let ri := find parent i
            let rj := find parent j
            if ri != rj then
              parent := parent.set! rj ri
              wrOf := wrOf.set! j (wrOf[j]! ||| wr)
    let mut roots : Std.HashSet Nat := {}
    for i in [0:ts.size] do
      let r := find parent i
      if r != i then
        saved := saved + 1
        execs := execs + ts[i]!.count
        let n := popCount wrOf[i]!
        added := added + { rows := (n * ts[i]!.count : Nat), words := (n * ts[i]!.count : Nat) }
        roots := roots.insert r
    fams := fams + roots.size
  return (saved, fams, execs, added)

def report (g : G) : IO Unit := do
  let total := g.kinds.foldl (· + ·) ({} : Cost)
  let tus := total.us
  IO.println s!"runs {g.runs} (stopped early or refused: {g.bad}), instructions {g.steps}, function templates {g.tmpls.size}"
  IO.println s!"prices: AND row {pRow} us, word {pWord} us, 64x64 multiplication row {pMul} us, table access {pTable} us, SHA-256 compression {pSha} us, Keccak-f {pKeccak} us"
  IO.println s!"WORKLOAD (modelled circuit of every run, priced with the lowering's gadgets): {total.str}; {fmt (tus / Float.ofNat (max g.steps 1))} us per instruction"
  for h : k in [0:g.kinds.size] do
    let c := g.kinds[k]
    IO.println s!"  kind {kindNames[k]!}: {c.str} ({pct c.us tus})"
  IO.println "TAGS: tag | distinct sites | distinct fn templates | executed | now | saved | share of workload"
  let tmplCount (t : Nat) : Nat := g.tmplTags.fold (fun n (x, _) => if x == t then n + 1 else n) 0
  let siteCount (t : Nat) : Nat := g.sites.fold (fun n (x, _, _) => if x == t then n + 1 else n) 0
  for h : t in [0:g.tags.size] do
    let a := g.tags[t]
    IO.println s!"  {tagNames[t]!} | {siteCount t} | {tmplCount t} | {a.n} | {a.now.str} | {a.save.str} | {pct a.save.us tus}"
  let (saved, fams, execs, added) := selectCensus g
  IO.println s!"SELECT (9): {saved} function templates fold into {fams} families by selects; {execs} executions of the folded templates; select rows added {added.str}"
  -- the hottest templates
  let scored := (g.tmpls.toList.map fun (k, t) =>
    (Float.ofNat t.count * (t.kinds.foldl (· + ·) ({} : Cost)).us, k, t)).toArray.qsort (fun a b => a.1 > b.1)
  IO.println "HOT (10): rank | program | entry pc | executions | instructions | us per execution | total us | split by kind (us per execution)"
  for h : r in [0:min 20 scored.size] do
    let (tot, _, t) := scored[r]!
    let per := (t.kinds.foldl (· + ·) ({} : Cost)).us
    let split := (List.range NK).filterMap fun k =>
      let u := (t.kinds.getD k {}).us
      if u > 0 then some s!"{kindNames[k]!} {fmt u}" else none
    IO.println s!"  {r + 1} | {t.prog} | {t.entry} | {t.count} | {t.insns} | {fmt per} | {fmt tot} ({pct tot tus}) | {", ".intercalate split}"

def hist (a : Array Nat) : String :=
  ", ".intercalate ((List.range a.size).filterMap fun w => if a[w]! > 0 then some (toString w ++ ": " ++ toString a[w]!) else none)

def constStr (p : UInt64 × Nat) : String :=
  "0x" ++ String.mk (Nat.toDigits 16 p.1.toNat) ++ " x" ++ toString p.2 ++ " (bits " ++ toString (popc p.1) ++ ", naf " ++ toString (mulDigits 64 p.1).length ++ ")"

/-- How a mask is described in fewest bits: `range` (one run of ones, `(low, width)`), `lanes p`
(a run of ones repeated every `p` bits, `p` 8, 16 or 32), else `other`. -/
def maskClass (m : UInt64) : String := Id.run do
  let isRun (x : UInt64) : Bool :=
    x != 0 && (let y := x >>> (x &&& (0 - x)).log2; y &&& (y + 1) == 0)
  if m == 0 || isRun m then return "range"
  for p in [8, 16, 32] do
    let chunk := m &&& ((1 <<< p.toUInt64) - 1)
    let mut rep : UInt64 := 0
    for k in [0:64 / p] do rep := rep ||| (chunk <<< (k * p).toUInt64)
    if rep == m && isRun chunk then return s!"lanes {p}"
  return "other"

/-- Numbers after `key` in `s`: "circuit: 8 words, 2 public, 14 AND rows, 0 multiplication rows". -/
def numsAfter (s key : String) : List Nat :=
  match s.splitOn key with
  | _ :: rest :: _ =>
    let seg := (rest.splitOn "|").head!
    ((seg.replace "," " ").replace ";" " " |>.splitOn " ").filterMap (fun w => w.toNat?)
  | _ => []

/-- The modelled cost of each run beside the circuit and lane form the lowering built for it
(`solana-lift-mixed lift`, one line a run). -/
def checkLifted (g : G) (tsv : System.FilePath) : IO Unit := do
  let mut m : Std.HashMap String (List Nat × List Nat) := {}
  for l in (← IO.FS.lines tsv) do
    let p := (l.splitOn "\t").head!
    let parts := p.splitOn "/"
    let key := s!"{parts.getD (parts.length - 2) ""}/{parts.getD (parts.length - 1) ""}"
    let c := numsAfter l "circuit: "
    let f := numsAfter l "lane form: "
    if c.length ≥ 4 then m := m.insert key (c, f)
  let mut n := 0
  let mut mod : Cost := {}
  let mut cw := 0
  let mut cr := 0
  let mut cm := 0
  let mut fw := 0
  let mut fr := 0
  let mut fm := 0
  for (k, c) in g.perRun do
    if let some (cc, ff) := m.get? k then
      n := n + 1
      mod := mod + c
      cw := cw + cc.getD 0 0; cr := cr + cc.getD 2 0; cm := cm + cc.getD 3 0
      fw := fw + ff.getD 0 0; fr := fr + ff.getD 1 0; fm := fm + ff.getD 2 0
  let real : Cost := { rows := cr, words := cw, muls := cm }
  let lane : Cost := { rows := fr, words := fw, muls := fm }
  IO.println s!"CHECK against the lowered circuits of the {n} runs the lifter lowered: model {mod.str}; lowered circuit {real.str}; lane form {lane.str}"

def replayMain (dir : System.FilePath) (tsv : Option System.FilePath := none) : IO UInt32 := do
  let lines := (← IO.FS.lines (dir / "txns.tsv")).toList.drop 1
  let mut g : G := {}
  let mut ntx := 0
  for l in lines do
    let k := (l.splitOn "\t").head!
    let tdir := dir / s!"tx{k}"
    let mut tx : TxS := {}
    let mut i := 0
    while ← (tdir / s!"run-{i}.bin").pathExists do
      let f := tdir / s!"run-{i}.bin"
      i := i + 1
      let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
      match runOne g tx d with
      | .ok (g', tx') => g := g'; tx := tx'
      | .error e =>
        g := { g with bad := g.bad + 1 }
        IO.eprintln s!"{f}: {e}"
    ntx := ntx + 1
    if ntx % 50 == 0 then
      IO.eprintln s!"{ntx} transactions, {g.steps} instructions"
      (← IO.getStderr).flush
  report g
  IO.println s!"not charged (values no condition or output needs): {g.dead.str}"
  let mc := g.mulConsts.toArray.qsort (fun a b => a.2 > b.2)
  let mut byW : Array Nat := Array.replicate 66 0
  for (c, n) in mc do byW := byW.modify (mulDigits 64 c).length (· + n)
  IO.println s!"MUL BY CONSTANT by nonzero digits of the constant (NAF weight w costs w-1 carry rows): {hist byW}"
  let mut byP : Array Nat := Array.replicate 66 0
  for (c, n) in mc do byP := byP.modify (popc c) (· + n)
  IO.println s!"MUL BY CONSTANT by set bits: {hist byP}"
  IO.println s!"MUL BY CONSTANT top constants (value, executions, set bits, NAF weight): {(mc.extract 0 20).toList.map constStr}"
  let mk := g.maskConsts.toArray.qsort (fun a b => a.2 > b.2)
  let mut byClass : Std.HashMap String (Nat × Nat) := {}
  for (m, n) in mk do
    let k := maskClass m
    let (d, e) := byClass.getD k (0, 0)
    byClass := byClass.insert k (d + 1, e + n)
  IO.println s!"MASKS (AND/OR with a constant, narrow reloads) by class: class: distinct masks, executions: {byClass.toList}"
  IO.println s!"MASKS 32-bit extensions executed: zero {g.exts.1}, sign {g.exts.2}"
  IO.println s!"MASKS top masks (value, executions, class): {(mk.extract 0 30).toList.map fun p => constStr p ++ " " ++ maskClass p.1}"
  IO.println s!"MASKS other-class masks: {(mk.filter fun p => maskClass p.1 == "other").toList.map constStr}"
  if let some t := tsv then checkLifted g t
  return 0

end RwCensus

def main (args : List String) : IO UInt32 := do
  match args with
  | ["replay", dir] => RwCensus.replayMain dir
  | ["replay", dir, tsv] => RwCensus.replayMain dir (some tsv)
  | _ => IO.println "usage: solana-lift-rewrite-census replay <block dir>"; return 2
