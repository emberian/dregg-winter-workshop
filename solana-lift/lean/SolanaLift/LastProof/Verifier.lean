-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Field

/-!
# `SolanaLift.LastProof.Verifier` — the functions and the common parts of the program that checks a last proof

The transcript, the trees, the rounds of a sum-check, the cells' check and the opening, as sBPF. `SolanaLift.LastProof.Wired` puts the
whole check together from them.

The instruction's first account holds, from byte `64` of its data, the statement and after it the proof, laid out as `Plan` says. The
program returns when the proof is good and ends with a fault otherwise. It keeps its work in the heap and writes nothing to that account.
Where a plan has cuts, the check is made in several calls with a state account between them, which then holds the statement that was checked
and is closed by one more (`inCalls`); otherwise in one, of one account.

**The transcript** is one digest `s`. It starts as the name of the plan and the circuit. Taking in bytes makes it `sha256(s ‖ bytes)`, and a challenge drawn with
nothing taken in between makes it `sha256(s)`. The trees are of SHA-256 too: Solana charges it as it charges Keccak, and a prover's
processor has instructions for it. A challenge in `E` is six fields of 40 bits of `s`, each modulo `p`: no value of
a coordinate is likelier than `(1 + 2^-9) / p`.

**The rows of a round** are opened together, as `Dsig.LastProof.Multiproof.opened` says: `fQueries + i` draws the places, reads the rows in
the order of their places, takes each `own` levels up by its own siblings (`fPath`), and `fMerge` takes them the last `m` levels as one row
of nodes, reading the siblings it lacks from `pool`, which starts where the plan's part of the proof ends. The program ends with a fault
unless the last sibling read is the last bytes of the account.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## The functions of the program -/

def fMain := 0
def fMul := 1
def fAdd := 2
def fSub := 3
def fDotBase := 4
def fDotExt := 5
def fCanon := 6
def fEqTable := 7
def fMonomials := 8
def fHornerBase := 9
def fEqPowers := 10
def fTake := 11
def fNext := 12
def fChallenge := 13
def fPath := 14
def fRound3 := 15
def fRound2 := 16
def fWord := 17
def fRootPower := 18
def fMulAdd := 19
def fRound6 := 20
def fMerge := 21
def fRound4 := 22
/-- The queries of round `i` are function `fQueries + i`. -/
def fQueries := 23
/-- After the queries' functions: the round of the wires' check, the round of degree five, `shiftF`, and the parts of the check that are
functions of their own (`inFunction`). -/
def fRoundW (p : Plan) : Nat := fQueries + p.rounds.length
def fRound5 (p : Plan) : Nat := fRoundW p + 1
def fShift (p : Plan) : Nat := fRoundW p + 2
def fParts (p : Plan) : Nat := fRoundW p + 3

def heap : Nat := 0x300000000
/-- The transcript's digest, and eight bytes more that a read of the last field may touch. -/
def state : Nat := heap
def slices : Nat := heap + 64
/-- Where the next sibling of those read together lies. -/
def pool : Nat := heap + 96

def ld8 (d s : Reg) (o : Int16) : Insn := .ldx .b1 d s o

/-- `sol_sha256`: the digest of the `r2` slices at `r1`, to `r3`. -/
def callHash : Code := .ops [.callSyscall 0x11f49d86]

/-- `fTake`: the transcript takes in the `r2` bytes at `r1`. -/
def takeF : Code := .seq (.ops
  [const r4 (.ofNat slices), const r3 (.ofNat state), st64 r4 0 r3, movi r5 32, st64 r4 8 r5, st64 r4 16 r1, st64 r4 24 r2,
   mov r1 r4, movi r2 2]) callHash

/-- `fNext`: the transcript steps. -/
def nextF : Code := .seq (.ops
  [const r1 (.ofNat slices), const r3 (.ofNat state), st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1]) callHash

/-- `fChallenge`: the element the digest gives, at `r1`. -/
def challengeF : Code := .ops <|
  [const r2 (.ofNat state), const r3 0xffffffffff] ++
  (List.range 6).flatMap fun i => [ld64 r0 r2 (i16 (5 * i)), and r0 r3, modp r0, st32 r1 (i16 (4 * i)) r0]

/-- `fPath`: the node at `r4`, at place `r1`, becomes the node `r3` levels above it, by the `r3` siblings at `r2`. -/
def pathF : Code :=
  .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4, const r1 (.ofNat slices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]) <|
  .unless ⟨.eq, r8, .imm 0⟩ <| .loop
    (.seq [const r1 (.ofNat slices), mov r4 r9, mov r5 r7, mov r0 r6, andi r0 1] <|
     .seq (.unless ⟨.eq, r0, .imm 0⟩ [mov r4 r7, mov r5 r9]) <|
     .seq [st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r9] <| .seq callHash
      [rsh r6 1, addi r7 32, addi r8 (-1)])
    ⟨.ne, r8, .imm 0⟩

/-- `fMerge`: the nodes from `r1` up to `r2`, each 40 bytes, its place and its digest, with room for one more, climb `r3` levels together
(`Dsig.LastProof.Multiproof.levels`) by the siblings at `pool`, and each node they come to is the node of its place among those at `r4`.

In a level `r6` is the node read and `r7` where the node above it is written, which is never past the node read; a digest is written once
both digests under it are hashed. A node at an even place whose successor is at the next place is hashed with it. The node after the last
is given a place that follows none. -/
def mergeF : Code :=
  -- the frame: the nodes' end, the commitment, the first node
  let node : Code :=
    -- `r0` the place, `r4` and `r5` the left and the right digest, `r3` the bytes of `pool` read
    .seq [ld64 r0 r6 0, mov r4 r6, addi r4 8, mov r5 r9, movi r3 32, mov r2 r0, andi r2 1] <|
    .seq (.unless ⟨.eq, r2, .imm 0⟩ [mov r5 r4, mov r4 r9]) <|
    .seq (.unless ⟨.ne, r2, .imm 0⟩ <| .seq [ld64 r1 r6 40, addi r1 (-1)] <|
      .unless ⟨.ne, r1, .reg r0⟩ [mov r5 r6, addi r5 48, movi r3 0, addi r6 40]) <|
    .seq [add r9 r3, rsh r0 1, st64 r7 0 r0, const r1 (.ofNat slices), st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r7, addi r3 8] <|
    .seq callHash [addi r6 40, addi r7 40, ld64 r0 fp (-8)]
  .seq (.ops [st64 fp (-8) r2, st64 fp (-16) r4, st64 fp (-24) r1, mov r8 r3, const r0 (.ofNat pool), ld64 r9 r0 0,
    const r1 (.ofNat slices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]) <|
  .seq (.unless ⟨.eq, r8, .imm 0⟩ <| .loop
    (.seq [ld64 r1 fp (-8), movi r0 (-1), st64 r1 0 r0, ld64 r6 fp (-24), mov r7 r6, mov r0 r1] <|
     .seq (.loop node ⟨.lt, r6, .reg r0⟩) [st64 fp (-8) r7, addi r8 (-1)])
    ⟨.ne, r8, .imm 0⟩) <|
  .seq [const r0 (.ofNat pool), st64 r0 0 r9, ld64 r6 fp (-24), ld64 r7 fp (-8), ld64 r8 fp (-16)] <|
  .loop
    (.seq [ld64 r1 r6 0, lsh r1 5, add r1 r8] <|
     .seq (.all <| (List.range 4).map fun i => .seq [ld64 r0 r6 (i16 (8 + 8 * i)), ld64 r4 r1 (i16 (8 * i))] (require ⟨.eq, r0, .reg r4⟩))
      [addi r6 40])
    ⟨.lt, r6, .reg r7⟩

/-- A temporary element of a function's frame. -/
def frame (i : Nat) : List Insn := [mov r1 fp, addi r1 (-(24 * Int32.ofNat (i + 1)))]

/-- Call `f` on three addresses, each a register and an offset; `r6` to `r9` and `r10` only. -/
def call3 (f : Nat) (d a b : Reg × Int32) : Code :=
  .seq (.ops ([mov r1 d.1, addi r1 d.2, mov r2 a.1, addi r2 a.2, mov r3 b.1, addi r3 b.2])) (.call f)

/-- `fRound2`, `fRound3`, `fRound4`, `fRound6`: the claim at `r1` against the round polynomial `c0 + c1 x + … + cd x^d`, sent as `(c0, c2, …, cd)` at `r2`:
`c1` is what makes the sum over `0` and `1` the claim. The claim becomes the value at the element at `r3`. -/
def roundF (d : Nat) : Code :=
  let claim : Reg × Int32 := (r6, 0)
  -- the `i`-th element sent: `c0`, then `c2` and on
  let c (i : Nat) : Reg × Int32 := (r7, 24 * Int32.ofNat i)
  let r : Reg × Int32 := (r8, 0)
  let t : Reg × Int32 := (fp, -24)
  .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3]) <| .all <|
    [call3 fSub t claim (c 0), call3 fSub t t (c 0)] ++ ((List.range (d - 1)).map fun i => call3 fSub t t (c (i + 1))) ++
    [call3 fMul claim (c (d - 1)) r] ++
    ((List.range (d - 2)).reverse.flatMap fun i => [call3 fAdd claim claim (c (i + 1)), call3 fMul claim claim r]) ++
    [call3 fAdd claim claim t, call3 fMul claim claim r, call3 fAdd claim claim (c 0)]

/-- `fShift`: for two points `a` and `b` of `r4` coordinates and the number `r3`, what `Σ_v eq(a, v) eq(b, v + r3)` is over the `v` whose
sum has no carry out of the coordinates, and over those whose sum has one: from `(1, 0)` at `r1`, the two sums. The table at `r2` has for
each coordinate, the lowest first, three elements: `eq(a_i, b_i)`, `(1 - a_i) b_i` and `a_i (1 - b_i)`. A coordinate takes the pair
`(f0, f1)` of the sums without and with a carry into it to `(f0 S + f1 U, f1 D)` where the number's bit is clear and to `(f0 U, f0 D + f1 S)`
where it is set. -/
def shiftF : Code :=
  let f0 : Reg × Int32 := (r6, 0)
  let f1 : Reg × Int32 := (r6, 24)
  let s : Reg × Int32 := (r7, 0)
  let u : Reg × Int32 := (r7, 24)
  let d : Reg × Int32 := (r7, 48)
  let t : Reg × Int32 := (fp, -24)
  let keep (off : Int16) : Code := .ops ((List.range 3).flatMap fun i => [ld64 r0 fp (-24 + 8 * i16 i), st64 r6 (off + 8 * i16 i) r0])
  let bit : Code := .ops [mov r0 r8, andi r0 1]
  .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4]) <|
  .loop (.all
    [ bit, .unless ⟨.ne, r0, .imm 0⟩ (.all [call3 fMul t f0 s, call3 fMulAdd t f1 u, call3 fMul f1 f1 d, keep 0]),
      bit, .unless ⟨.eq, r0, .imm 0⟩ (.all [call3 fMul t f1 s, call3 fMulAdd t f0 d, call3 fMul f0 f0 u, keep 24]),
      .ops [rsh r8 1, addi r7 72, addi r9 (-1)] ])
    ⟨.ne, r9, .imm 0⟩

def powMod (b e : Nat) : Nat := Id.run do
  let mut (r, b, e) := (1, b % prime, e)
  while e > 0 do
    if e % 2 == 1 then r := r * b % prime
    b := b * b % prime
    e := e / 2
  return r

/-- A root of unity of order `2^i`; each is the square of the next. `31` generates the residues' group. -/
def root (i : Nat) : Nat := powMod (powMod 31 15) (2 ^ (27 - i))

/-- The program's read-only data, at address 0: the roots, as words. -/
def rootTable : ByteArray := ⟨((List.range 28).flatMap fun i => (List.range 8).map fun b => UInt8.ofNat (root i >>> (8 * b))).toArray⟩

/-- `fRootPower`: `r0 := w^r1` for the root `w` of order `2^r2`, `r1 < 2^r2`. -/
def rootPowerF : Code :=
  .seq [movi r0 1, lsh r2 3] <|
  .loop
    (.seq [mov r3 r1, andi r3 1] <|
     .seq (.unless ⟨.eq, r3, .imm 0⟩ [ld64 r4 r2 0, mul r0 r4, modp r0])
      [rsh r1 1, addi r2 (-8)])
    ⟨.ne, r1, .imm 0⟩

/-! ## The program -/

/-- The four functions of the field, by the program's numbers. -/
inductive FOp where
  | mul
  | mulAdd
  | add
  | sub
  deriving DecidableEq, Repr

def FOp.fn : FOp → Nat
  | .mul => fMul
  | .mulAdd => fMulAdd
  | .add => fAdd
  | .sub => fSub

/-- The program's input: the number of accounts, then the first account, whose data starts `96` bytes in. -/
def input : Nat := 0x400000000
def accountData : Nat := input + 96
def statementAt : Nat := accountData + 64

/-- What `fQueries + i` finds and leaves in the heap. -/
structure Places where
  /-- The table `eq(α, ·)` of the round. -/
  table : Nat
  /-- The rows' values, an element each. -/
  values : Nat
  /-- The rows' points of the code, a word each. -/
  points : Nat
  /-- The drawn places, a word each: `place · 2^8 + number + 1`. -/
  drawn : Nat
  /-- The rows' nodes, for `fMerge`. -/
  nodes : Nat
  deriving Repr

/-- The tree of the circuit's words: its commitment in the program, and room for the rows' nodes in it. -/
structure Second where
  cap : Nat
  nodes : Nat
  deriving Repr

/-- One piece of the main program, by what it does: `Step.code` is its code. The main program is these pieces one after another, so what is
proved of each step's code is proved of the program in that order (`SolanaLift.LastProof.Steps`). -/
inductive Step where
  /-- The element at `d` becomes `o` of those at `d`, `a` and `b`. -/
  | op (o : FOp) (d a b : Nat)
  /-- `roundF deg`, function `f`: the claim at `claim` against the round's `deg` elements at `cs`, at the challenge at `z`. -/
  | round (f deg claim cs z : Nat)
  /-- `fWord`: the word at `a` at the powers of `β` at `powers`, to `d`. -/
  | word (d a powers : Nat)
  /-- The element `v` (a number below `p`), to `d`. -/
  | number (d v : Nat)
  | copy (d a : Nat)
  /-- End the program unless the elements at `a` and `b` are equal. -/
  | same (a b : Nat)
  /-- The transcript takes in the `len` bytes at `a`. -/
  | take (a len : Nat)
  /-- End the program unless the `count` elements at `a` are canonical. -/
  | canon (a count : Nat)
  /-- The challenge the transcript's digest gives, to `d`. -/
  | challenge (d : Nat)
  /-- The transcript steps. -/
  | next
  /-- The table `eq(x, ·)` of the `count` elements at `x`, to `t`. -/
  | eqTable (t x count : Nat)
  /-- The monomials of the `count` elements at `x`, to `t`. -/
  | monomials (t x count : Nat)
  /-- `Σ_i a_i b_i` of `count` elements, to `d`. -/
  | dot (d a b count : Nat)
  /-- `shiftF`, function `f`, on the pair at `d` and the table at `t`. -/
  | shift (f d t amount count : Nat)
  /-- `eqPowersF` at the point whose word is at `at_`, to `d`. -/
  | eqPowers (d at_ rem xb cubes : Nat)
  /-- Where the siblings read together start. -/
  | setPool (v : Nat)
  /-- The transcript starts as the words `ws`. -/
  | name (ws : List UInt64)
  /-- End the program unless the transcript's first word has its `g` low bits zero. -/
  | grind (g : Nat)
  /-- `queriesF p i cap at_ final w second`, function `f`. -/
  | queries (f i cap at_ final : Nat) (w : Places) (second : Option Second)
  /-- Function `f`, whose code is `body`'s one after another. -/
  | part (f : Nat) (body : List Step)
  /-- End the program unless the last sibling read is the end of the account's data. -/
  | poolEnd
  /-- `sol_log_compute_units_`, in a program for measuring. -/
  | mark
  deriving Repr, Inhabited

/-- The code of a step. -/
def Step.code : Step → Code
  | .op o d a b => .seq [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] (.call o.fn)
  | .round f _ claim cs z => .seq [const r1 (.ofNat claim), const r2 (.ofNat cs), const r3 (.ofNat z)] (.call f)
  | .word d a powers => .seq [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat powers)] (.call fWord)
  | .number d v => .ops [const r1 (.ofNat d), const r0 (.ofNat v), st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0]
  | .copy d a => .ops ([const r1 (.ofNat d), const r2 (.ofNat a)] ++ (List.range 3).flatMap fun i => [ld64 r0 r2 (i16 (8 * i)), st64 r1 (i16 (8 * i)) r0])
  | .same a b => .seq [const r1 (.ofNat a), const r2 (.ofNat b)] <|
      .all <| (List.range 3).map fun i => .seq [ld64 r0 r1 (i16 (8 * i)), ld64 r3 r2 (i16 (8 * i))] (require ⟨.eq, r0, .reg r3⟩)
  | .take a len => .seq [const r1 (.ofNat a), const r2 (.ofNat len)] (.call fTake)
  | .canon a count => .seq [const r2 (.ofNat a), const r3 (.ofNat count)] (.call fCanon)
  | .challenge d => .seq [const r1 (.ofNat d)] (.call fChallenge)
  | .next => .call fNext
  | .eqTable t x count => .seq [const r1 (.ofNat t), const r2 (.ofNat x), movi r3 (Int32.ofNat count)] (.call fEqTable)
  | .monomials t x count => .seq [const r1 (.ofNat t), const r2 (.ofNat x), movi r3 (Int32.ofNat count)] (.call fMonomials)
  | .dot d a b count => .seq [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b), movi r4 (Int32.ofNat count)] (.call fDotExt)
  | .shift f d t amount count => .seq [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] (.call f)
  | .eqPowers d at_ rem xb cubes => .seq [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem),
      const r4 (.ofNat xb), const r5 (.ofNat cubes)] (.call fEqPowers)
  | .setPool v => .ops [const r1 (.ofNat pool), const r0 (.ofNat v), st64 r1 0 r0]
  | .name ws => .ops (const r1 (.ofNat state) :: (ws.zipIdx.flatMap fun (v, i) => [const r0 v, st64 r1 (i16 (8 * i)) r0]))
  | .grind g => .seq [const r1 (.ofNat state), ld64 r0 r1 0, const r2 (.ofNat (2 ^ g - 1)), and r0 r2] (require ⟨.eq, r0, .imm 0⟩)
  | .queries f .. => .call f
  | .part f _ => .call f
  | .poolEnd => .seq [const r1 (.ofNat pool), ld64 r0 r1 0, const r1 (.ofNat accountData), ld64 r2 r1 (-8), add r2 r1] (require ⟨.eq, r0, .reg r2⟩)
  | .mark => .ops [.callSyscall 0x52ba5096]

/-- What the main program is made with: its steps so far, the heap in use, and the account's part it has read to. -/
structure Build where
  steps : Array Step := #[]
  next : Nat := heap + 128
  /-- Log the units left at each `mark`, which a program for measuring does. -/
  marks : Bool := false
  /-- Where the check is cut: at each cut the steps before it, and the heap in use there. -/
  cuts : Array (Nat × Nat) := #[]
  /-- The most of the heap that was ever in use. -/
  top : Nat := heap + 128
  /-- The parts of the check that are functions of their own, the first of them function `partsAt`. -/
  parts : Array Code := #[]
  partsAt : Nat := 0

abbrev Gen := StateM Build

def put (s : Step) : Gen Unit := modify fun b => { b with steps := b.steps.push s }

/-- The end of a part of the check: `sol_log_compute_units_` in a program for measuring, nothing in any other. -/
def mark : Gen Unit := do if (← get).marks then put .mark

/-- The check is cut here, if the plan says so. -/
def cutAt (p : Plan) (c : Cut) : Gen Unit := do
  if p.cuts.contains c then modify fun b => { b with cuts := b.cuts.push (b.steps.size, b.next) }

/-- Room for `n` elements of `E`. -/
def room (n : Nat) : Gen Nat := modifyGet fun b => (b.next, { b with next := b.next + 24 * n, top := max b.top (b.next + 24 * n) })

/-- `g`, whose rooms are free again after it: what it leaves there is read by nothing that follows. -/
def withRooms {α : Type} (g : Gen α) : Gen α := do
  let next := (← get).next
  let a ← g
  modify fun b => { b with next }
  return a

/-- `g` with its rooms in the `count` elements at `at_`, which nothing after it reads, if they are enough; else as `withRooms`. -/
def withRoomsAt {α : Type} (at_ count : Nat) (g : Gen α) : Gen α := do
  let b ← get
  let (a, b') := g.run { b with next := at_ }
  if b'.next ≤ at_ + 24 * count then
    set { b' with next := b.next, top := max b.top b'.top }
    return a
  else withRooms g

/-- `g` as a function of its own, called here: its code is of calls with addresses, so it is the same there as here. -/
def inFunction {α : Type} (g : Gen α) : Gen α := do
  let before := (← get).steps
  modify fun b => { b with steps := #[] }
  let a ← g
  modify fun b =>
    { b with steps := before.push (.part (b.partsAt + b.parts.size) b.steps.toList), parts := b.parts.push (.all (b.steps.toList.map Step.code)) }
  return a

/-- `a · b`, at `d`. `d` may be either factor's place but not both's. -/
def mulTo (d a b : Nat) : Gen Unit := if d = b then put (.op .mul d b a) else put (.op .mul d a b)
def addTo (d a b : Nat) : Gen Unit := put (.op .add d a b)
def subTo (d a b : Nat) : Gen Unit := put (.op .sub d a b)

def fMulNew (a b : Nat) : Gen Nat := do let d ← room 1; mulTo d a b; return d
def fAddNew (a b : Nat) : Gen Nat := do let d ← room 1; addTo d a b; return d
def fSubNew (a b : Nat) : Gen Nat := do let d ← room 1; subTo d a b; return d

def constant (v : Nat) : Gen Nat := do
  let d ← room 1
  put (.number d v)
  return d

def copyTo (d a : Nat) : Gen Unit := put (.copy d a)

/-- End the program unless the two elements are equal. -/
def same (a b : Nat) : Gen Unit := put (.same a b)

/-- The transcript takes in the bytes at `a`. -/
def take (a len : Nat) : Gen Unit := put (.take a len)
/-- Every word of the elements at `a` is below `p`. -/
def canonical (a count : Nat) : Gen Unit := put (.canon a count)
/-- The challenge the digest gives as it is. -/
def challengeTo (d : Nat) : Gen Unit := put (.challenge d)
/-- A challenge after another. -/
def drawTo (d : Nat) : Gen Unit := do put .next; challengeTo d

/-- `Π (1 - a_i - b_i + 2 a_i b_i)`, over the elements at `a` and at `b`. -/
def eqOf (one a b count : Nat) : Gen Nat := do
  let d ← room 1
  copyTo d one
  let t ← room 1; let u ← room 1
  for i in [0:count] do
    mulTo t (a + 24 * i) (b + 24 * i)
    addTo t t t
    subTo u one (a + 24 * i)
    subTo u u (b + 24 * i)
    addTo t t u
    mulTo d d t
  return d

/-- `Π ((1 - x_i) + z^(2^i) (2 x_i - 1))` over `count` pairs `(1 - x_i, 2 x_i - 1)` at `xb`. -/
def eqPowersExt (one z xb count : Nat) : Gen Nat := do
  let d ← room 1
  copyTo d one
  let y ← room 1; let t ← room 1; let y' ← room 1
  copyTo y z
  for i in [0:count] do
    mulTo t y (xb + 48 * i + 24)
    addTo t t (xb + 48 * i)
    mulTo d d t
    copyTo y' y
    mulTo y y y'
  return d

/-- The rows of round `i`, whose part of the proof is at `at_`: a byte a row, the number of the draw it answers, then the rows, each with
its own siblings. The places are drawn first, eight to a digest. A row's place with its number is more than that of the row before, so
the rows are the drawn ones, in the one order that has their places increasing. Each row: its digest, to its node; its own path; its
combination; its point. In the last round the combination is compared with the polynomial that was sent, at `final`. Then the nodes
climb together to the commitment at `cap`.

The first round reads two trees at the same places. Symbols `27 .. 31` and `59 .. 63` of a row are the circuit's words', a leaf of the
tree `second`, and the others are a leaf of the prover's; the row's siblings in the one are followed by those in the other, and the
nodes of the one climb before those of the other. -/
def queriesF (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) : Code :=
  let r := p.rounds[i]!
  let len := p.rowBytes i
  let own := Plan.own r
  let last := i + 1 = p.rounds.length
  -- the row's node among those at `nodes`, at `d`
  let nodeOf (nodes : Nat) (d : Reg) : List Insn := [mov d r7, muli d 40, const r0 (.ofNat nodes), add d r0]
  let node := nodeOf w.nodes
  -- the digest of two pieces of the row, `count` bytes each, to the row's node among those at `nodes`
  let halves (nodes first second count : Nat) : Code := .seq (.ops (nodeOf nodes r3 ++
    [addi r3 8, const r1 (.ofNat slices), mov r0 r6, addi r0 (Int32.ofNat first), st64 r1 0 r0, mov r0 r6, addi r0 (Int32.ofNat second),
      st64 r1 16 r0, movi r0 (Int32.ofNat count), st64 r1 8 r0, st64 r1 24 r0, movi r2 2])) callHash
  -- the node among those at `nodes` climbs `levels` by the siblings `from_` bytes into the row's part of the proof, and is given its place
  let climb (nodes levels from_ : Nat) : Code := .all
    [ .seq ([mov r1 r8, mov r2 r6, addi r2 (Int32.ofNat from_), movi r3 (Int32.ofNat levels)] ++ nodeOf nodes r4 ++ [addi r4 8]) (.call fPath),
      .ops (nodeOf nodes r1 ++ [mov r0 r8, rsh r0 (Int32.ofNat levels), st64 r1 0 r0]) ]
  .seq [movi r7 0] <|
  .seq (.loop (.all
    [ .ops [mov r0 r7, andi r0 7], .unless ⟨.ne, r0, .imm 0⟩ (.call fNext),
      .ops [mov r0 r7, andi r0 7, lsh r0 2, const r1 (.ofNat state), add r1 r0, ld32 r8 r1 0, andi r8 (Int32.ofNat (2 ^ r.D - 1)), lsh r8 8,
        mov r1 r7, lsh r1 3, const r0 (.ofNat w.drawn), add r1 r0, addi r7 1, add r8 r7, st64 r1 0 r8] ])
    ⟨.ne, r7, .imm (Int32.ofNat r.t)⟩) <|
  -- `r6` the row, `r7` its number in the proof, `r8` its place, `r9` the place and number of the row before
  .seq [const r6 (.ofNat (at_ + r.t)), movi r7 0, movi r9 0] <|
  .seq (.loop (.all
    [ .ops [const r1 (.ofNat at_), add r1 r7, ld8 r1 r1 0], require ⟨.lt, r1, .imm (Int32.ofNat r.t)⟩,
      .ops [lsh r1 3, const r0 (.ofNat w.drawn), add r1 r0, ld64 r8 r1 0], require ⟨.gt, r8, .reg r9⟩,
      .ops [mov r9 r8, rsh r8 8],
      (match second with
      | none => .seq (.ops (node r3 ++
          [addi r3 8, const r1 (.ofNat slices), st64 r1 0 r6, const r0 (.ofNat len), st64 r1 8 r0, movi r2 1])) callHash
      | some _ => halves w.nodes 0 128 108),
      climb w.nodes own len,
      (match second with
      | none => .ops []
      | some f => .seq (halves f.nodes 108 236 20) (climb f.nodes p.ownFixed (len + 32 * own))),
      .ops [mov r1 r7, muli r1 24, const r0 (.ofNat w.values), add r1 r0, mov r2 r6, const r3 (.ofNat w.table)],
      if i = 0 then .seq [movi r4 (Int32.ofNat (2 ^ r.k / 4))] (.call fDotBase)
      else .seq [st64 fp (-8) r1, mov r2 r6, movi r3 (Int32.ofNat (2 ^ r.k))] <| .seq (.call fCanon)
        (.seq [ld64 r1 fp (-8), mov r2 r6, const r3 (.ofNat w.table), movi r4 (Int32.ofNat (2 ^ r.k))] (.call fDotExt)),
      .seq [mov r1 r8, movi r2 (Int32.ofNat r.D)] (.call fRootPower),
      .ops [mov r1 r7, lsh r1 3, const r2 (.ofNat w.points), add r1 r2, st64 r1 0 r0],
      if last then
        .seq [mov r3 r0, mov r1 fp, addi r1 (-40), const r2 (.ofNat final), movi r4 (Int32.ofNat (2 ^ p.fin))] <| .seq (.call fHornerBase) <|
        .seq [mov r1 r7, muli r1 24, const r0 (.ofNat w.values), add r1 r0] <|
        .all <| (List.range 3).map fun j => .seq [ld64 r0 r1 (i16 (8 * j)), ld64 r3 fp (-40 + 8 * i16 j)] (require ⟨.eq, r0, .reg r3⟩)
      else .ops [],
      .ops [addi r6 (Int32.ofNat (len + p.pathBytes i)), addi r7 1] ])
    ⟨.ne, r7, .imm (Int32.ofNat r.t)⟩) <|
  let merge (nodes levels cap : Nat) : Code :=
    .seq [const r1 (.ofNat nodes), const r2 (.ofNat (nodes + 40 * r.t)), movi r3 (Int32.ofNat levels), const r4 (.ofNat cap)] (.call fMerge)
  match second with
  | none => merge w.nodes r.m cap
  | some f => .seq (merge w.nodes r.m cap) (merge f.nodes p.fixed.m f.cap)

/-- What the parts of the check share: `1` and `0`, the point drawn on the commitment, the table's value sent for it, and `β`. -/
structure Begun where
  one : Nat
  naught : Nat
  zeta : Nat
  ood : Nat
  beta : Nat

/-- The transcript from the name `name`, the `len` bytes of the statement and the commitment, to `β`. The proof is at `pr`. -/
def startG (p : Plan) (name : List UInt64) (len pr : Nat) : Gen Begun := do
  let one ← constant 1
  let naught ← constant 0
  put (.setPool (pr + p.bytes))
  put (.name name)
  take statementAt len
  let cap := 32 <<< (p.rounds[0]!).cap
  take pr cap
  let zeta ← room 1
  challengeTo zeta
  canonical (pr + cap) 1
  take (pr + cap) 24
  let beta ← room 1
  challengeTo beta
  return ⟨one, naught, zeta, pr + cap, beta⟩

/-- `Σ γ^i v_i`, at `d`: Horner, the last first. -/
def combineTo (d gamma : Nat) (values : List Nat) : Gen Unit := do
  let last :: rest := values.reverse | return
  copyTo d last
  for v in rest do
    mulTo d d gamma
    addTo d d v

/-- The rounds of a sum-check at `at_`, `count` elements each, whose polynomials the function `f` reads: the challenges, to `z`, and the
claim at `claim` as it ends. -/
def roundsG (f at_ rounds count claim z : Nat) : Gen Unit := do
  for i in [0:rounds] do
    take (at_ + 24 * count * i) (24 * count)
    challengeTo (z + 24 * i)
    put (.round f count claim (at_ + 24 * count * i) (z + 24 * i))

/-- The cells' check, from the claim zero at `claim`: its point, and where the table's value there lies. -/
def cellsG (p : Plan) (s : Begun) (pr claim : Nat) : Gen (Nat × Nat) := do
  let n := p.n
  let tau ← room n
  for i in [0:n] do drawTo (tau + 24 * i)
  copyTo claim s.naught
  let z ← room n
  let cells := pr + p.cellsAt
  canonical cells (6 * n + 1)
  roundsG fRound6 cells n 6 claim z
  let t1 := cells + 144 * n
  take t1 24
  -- `eq(τ, z) t (t - 1) (t - 2) (t - 3) (t - 4)`
  let v ← room 1
  copyTo v t1
  let u ← room 1
  for j in [1:5] do
    subTo u t1 (← constant j)
    mulTo v v u
  let eqz ← eqOf s.one tau z n
  mulTo v v eqz
  same v claim
  return (z, t1)

/-- A round of the opening whose rows were read: its challenge, the point drawn on its new commitment, the rows' points and how many, and
the variables bound before its new table. -/
structure Batch where
  g : Nat
  ood : Nat
  points : Nat
  count : Nat
  start : Nat

/-- What the opening leaves: its last point, the claim's other side there without the weight, its batches, and the functions of its queries. -/
structure Opened where
  x : Nat
  sent : Nat
  batches : List Batch
  queries : List Code
  /-- Rooms that only the opening used, and how many elements they are: the round's table, the rows' values, places and nodes. -/
  spare : Nat × Nat

/-- The opening of the claim at `claim`. The commitment to the table is at `cap0`, that to the circuit's words at `capAt`. -/
def openingG (p : Plan) (pr cap0 capAt claim : Nat) : Gen Opened := do
  let n := p.n
  let x ← room n
  let mut fs : List Code := []
  let mut cap := cap0
  let mut batches : List Batch := []
  let table ← room (2 ^ ((p.rounds.map (·.k)).foldl max p.fin))
  let most := (p.rounds.map (·.t)).foldl max 0
  let wvalues ← room most
  let drawn ← room ((most + 2) / 3)
  let nodes ← room ((5 * (most + 1) + 2) / 3)
  let second : Second := ⟨capAt, ← room ((5 * ((p.rounds[0]!).t + 1) + 2) / 3)⟩
  let spare := (table, ((← get).next - table) / 24)
  let mut final := 0
  for i in [0:p.rounds.length] do
    let rd := p.rounds[i]!
    let start := p.bound i
    let mut a := pr + p.roundAt i
    canonical a (2 * rd.k)
    for j in [0:rd.k] do
      take a 48
      challengeTo (x + 24 * (start + j))
      put (.round fRound2 2 claim a (x + 24 * (start + j)))
      a := a + 48
    put (.eqTable table (x + 24 * start) rd.k)
    let points ← room ((rd.t + 2) / 3)
    let next := a
    let ood ← room 1
    let mut value := 0
    if let some s := p.rounds[i + 1]? then
      take next (32 <<< s.cap)
      challengeTo ood
      value := next + (32 <<< s.cap)
      canonical value 1
      take value 24
      a := value + 24
    else
      final := next
      canonical final (2 ^ p.fin)
      take final (24 <<< p.fin)
      a := final + (24 <<< p.fin)
    take a 8
    put (.grind p.grind)
    a := a + 8
    let w : Places := ⟨table, wvalues, points, drawn, nodes⟩
    let sec := if i = 0 then some second else none
    fs := fs ++ [queriesF p i cap a final w sec]
    mark
    put (.queries (fQueries + i) i cap a final w sec)
    mark
    if (p.rounds[i + 1]?).isSome then
      let g ← room 1
      drawTo g
      let acc ← room 1
      copyTo acc (wvalues + 24 * (rd.t - 1))
      for q in (List.range (rd.t - 1)).reverse do
        mulTo acc acc g
        addTo acc acc (wvalues + 24 * q)
      mulTo acc acc g
      addTo acc acc value
      mulTo acc acc g
      addTo claim claim acc
      batches := batches ++ [⟨g, ood, points, rd.t, p.bound (i + 1)⟩]
      cap := next
    cutAt p (.rows i)
  -- The table that was sent, bound at the last point.
  let finals := pr + p.roundAt p.rounds.length
  let start := p.bound p.rounds.length
  canonical finals (2 * p.fin)
  for j in [0:p.fin] do
    if j = 0 then put .next
    take (finals + 48 * j) 48
    challengeTo (x + 24 * (start + j))
    put (.round fRound2 2 claim (finals + 48 * j) (x + 24 * (start + j)))
  put (.monomials table (x + 24 * start) p.fin)
  let sent ← room 1
  put (.dot sent final table (2 ^ p.fin))
  return ⟨x, sent, batches, fs, spare⟩

/-- The pairs `(1 - x_i, 2 x_i - 1)`. -/
def pairsG (one x n : Nat) : Gen Nat := do
  let xb ← room (2 * n)
  for i in [0:n] do
    subTo (xb + 48 * i) one (x + 24 * i)
    subTo (xb + 48 * i + 24) (x + 24 * i) (xb + 48 * i)
  return xb

/-- The end: to the weight at `weight` of the claim the opening began with, those of its rounds; the claim at `claim` against it. `xb` is the
pairs of the last point. Returns where the products of three end. -/
def closingG (p : Plan) (s : Begun) (o : Opened) (xb weight claim : Nat) : Gen Nat := do
  let n := p.n
  let one := s.one
  -- The variables by threes, the last three last: the eight products of one of each pair.
  let threes := (n - p.bound 1) / 3
  let cubes ← room (8 * threes)
  for j in [0:threes] do
    let at_ := xb + 48 * (n - 3 * (threes - j))
    let two (a b : Nat) : Gen Nat := fMulNew (at_ + 24 * a) (at_ + 48 + 24 * b)
    let pairs := [← two 0 0, ← two 1 0, ← two 0 1, ← two 1 1]
    for (q, i) in pairs.zipIdx do
      mulTo (cubes + 192 * j + 24 * i) q (at_ + 96)
      mulTo (cubes + 192 * j + 24 * (i + 4)) q (at_ + 120)
  for ⟨g, ood, points, count, start⟩ in o.batches do
    let acc ← room 1
    copyTo acc s.naught
    let e ← room 1
    let by3 := (n - start) / 3
    for q in (List.range count).reverse do
      put (.eqPowers e (points + 8 * q) ((n - start) % 3) (xb + 48 * start) (cubes + 192 * (threes - by3)))
      addTo acc acc e
      mulTo acc acc g
    let o ← eqPowersExt one ood (xb + 48 * start) (n - start)
    addTo acc acc o
    mulTo acc acc g
    addTo weight weight acc
  mulTo o.sent o.sent weight
  same o.sent claim
  -- The last sibling read is the end of the account's data, whose length is the word before it.
  put .poolEnd
  return cubes + 192 * threes

/-! ## The check in several calls

The input of an instruction, as the runtime lays it out: the number of accounts, 8 bytes; each account; the length of the instruction's data,
8 bytes; the data; the program's address. An account is a byte `255` (another value says it is an earlier account again), a byte each for
signer, writable and executable, 4 bytes, its address at `8`, its owner at `40`, its lamports at `72`, the length of its data at `80`, the data at
`88`, 10,240 bytes of room, up to 7 bytes to a multiple of 8, and 8 bytes more. -/

/-- Where the statement is in the state account's data. -/
def saidAt : Nat := 136
/-- Where the saved heap is in it, after a statement of `said` bytes. -/
def savedAt (said : Nat) : Nat := saidAt + said
/-- The state account's data, for a heap of `used` bytes at the cut. -/
def stateBytes (said used : Nat) : Nat := savedAt said + used

/-- `sol_memcpy_`: the `r3` bytes at `r2`, to `r1`. -/
def callCopy : Code := .ops [.callSyscall 0x717cc4a3]
/-- `sol_memset_`: the `r3` bytes at `r1` are the byte `r2`. -/
def callFill : Code := .ops [.callSyscall 0x3770fb22]

/-- The byte of data that calls part `i` of the check: `0`, `1`, `3`, `4`, … -/
def callByte (i : Nat) : Nat := if i < 2 then i else i + 1

/-- Tag written to word 0 of a verifier-owned proof staging buffer (`"STAGEBUF"` LE).
Outside `0..255`, so a staging buffer is never a fresh state (`0`), an in-flight crank
(`1, 3, 4, ...`), or a checked receipt (`2`). -/
def stageMagic : UInt64 := 0x5354414745425546
/-- Direct verifier-owned proof staging opcodes (`250..252`), disjoint from check/close opcodes (`0..249`). -/
def opStageOpen : Nat := 250
def opStageWrite : Nat := 251
def opStageClose : Nat := 252

/-- `STAGE_OPEN` (`250`): 2 accounts `[opener (signer), buffer (writable, verifier-owned)]`, 1-byte ix data.
Requires `buffer.data_len > 64` and `buffer[0..8) == 0`; writes `stageMagic` at `[0..8)` and `opener` at `[8..40)`. -/
def stageOpenCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  .all [
    require ⟨.eq, r6, .imm 2⟩,
    require ⟨.eq, r3, .imm 1⟩,
    .ops [ld64 r0 r9 (-8)], require ⟨.gt, r0, .imm 64⟩,
    .ops [ld64 r0 r9 0], require ⟨.eq, r0, .imm 0⟩,
    .ops [const r0 stageMagic, st64 r9 0 r0],
    four fun i => .ops [ld64 r0 r2 (i16 (8 + 8 * i)), st64 r9 (i16 (8 + 8 * i)) r0],
    .ops [movi r0 0, st64 r9 40 r0, st64 r9 48 r0, st64 r9 56 r0] ]

/-- `STAGE_WRITE` (`251`): 2 accounts `[opener (signer), buffer (writable, verifier-owned)]`,
ix data `[251, off_u32_le (4B), chunk...]` (`5 < ix_len < 65536`).
Requires `buffer[0..8) == stageMagic`, `buffer[8..40) == opener`, and unsigned `64 + off + chunk.len ≤ buffer.data_len`;
copies `chunk` into `buffer[64 + off .. 64 + off + chunk.len)` without touching header `[0..64)`. -/
def stageWriteCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let is (at_ i : Nat) : Code := .seq [ld64 r1 r9 (i16 (at_ + 8 * i))] (require ⟨.eq, r0, .reg r1⟩)
  .all [
    require ⟨.eq, r6, .imm 2⟩,
    require ⟨.gt, r3, .imm 5⟩,
    .ops [ld64 r0 r9 0, const r1 stageMagic], require ⟨.eq, r0, .reg r1⟩,
    four fun i => .seq [ld64 r0 r2 (i16 (8 + 8 * i))] (is 8 i),
    .ops [ld32 r4 r8 9, mov r5 r3, addi r5 (-5), mov r1 r4, addi r1 64, add r1 r5, ld64 r0 r9 (-8)],
    require ⟨.le, r1, .reg r0⟩,
    .ops [mov r1 r9, addi r1 64, add r1 r4, mov r2 r8, addi r2 13, mov r3 r5],
    callCopy ]

/-- `STAGE_CLOSE` (`252`): 3 accounts `[opener (signer), buffer (writable, verifier-owned), recipient (writable)]`,
1-byte ix data. Requires `buffer[0..8) == stageMagic`, `buffer[8..40) == opener`, `recipient ≠ buffer`;
drains lamports to `recipient` and zeroes the entire buffer data. -/
def stageCloseCode (acct2Off : Int16) : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let is (at_ i : Nat) : Code := .seq [ld64 r1 r9 (i16 (at_ + 8 * i))] (require ⟨.eq, r0, .reg r1⟩)
  let writable (a : Reg) : Code := .seq [ld8 r0 a 2] (require ⟨.eq, r0, .imm 1⟩)
  .all [
    require ⟨.eq, r6, .imm 3⟩,
    require ⟨.eq, r3, .imm 1⟩,
    .ops [ld64 r0 r9 0, const r1 stageMagic], require ⟨.eq, r0, .reg r1⟩,
    four fun i => .seq [ld64 r0 r2 (i16 (8 + 8 * i))] (is 8 i),
    .ops [ld64 r3 fp acct2Off, mov r0 r9, addi r0 (-88)], require ⟨.ne, r3, .reg r0⟩, writable r3,
    .ops [ld64 r0 r3 72, ld64 r1 r9 (-16), add r0 r1, st64 r3 72 r0, movi r0 0, st64 r9 (-16) r0,
      mov r1 r9, movi r2 0, ld64 r3 r9 (-8)],
    callFill ]

/-- Staging dispatcher for `r7 ∈ {250, 251, 252}`. Always finishes with `r7 := 2` so verification is skipped. -/
def stageDispatch (acct0Off acct2Off : Int16) : Code :=
  let signer (a : Reg) : Code := .seq [ld8 r0 a 1] (require ⟨.eq, r0, .imm 1⟩)
  .unless ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ <| .all [
    .ops [ld64 r2 fp acct0Off], signer r2,
    .ops [ld64 r0 r9 (-8)], require ⟨.ge, r0, .imm 64⟩,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageOpen)⟩ stageOpenCode,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageWrite)⟩ stageWriteCode,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageClose)⟩ (stageCloseCode acct2Off),
    .ops [movi r7 2] ]

/-- The check in parts, each a call of the program, and the call that closes the account between them. `parts` is every part but the last, each with
the bytes of the heap in use at its end, and `last` the last one: a part keeps nothing for the next but those bytes. The statement is `said`
bytes, a multiple of 8, and `used` is the most of the heap that is kept.

**The instruction** has one byte of data, which says what the call is, and these accounts:

| byte | call | accounts |
|---|---|---|
| `0` | the first part of the check | the statement and proof; the state account; the opener, who signs |
| `1`, `3`, `4`, … | the second part, the third, … | the statement and proof; the state account |
| `2` | closing | the opener, who signs; the state account; the recipient, writable, who may be the opener |

The state account is the program's own, writable, another account than the first, and has `stateBytes said used` bytes of data:

| at | bytes | |
|---|---|---|
| 0 | 8 | `0` as the account is made, `2` when the last part has run, and between them the byte of the call that is next |
| 8 | 32 | `name`, the digest of the plan and the circuit |
| 40 | 32 | the first account's address |
| 72 | 32 | SHA-256 of the first account's data from byte `64` on: the statement and the whole proof |
| 104 | 32 | the opener's address |
| 136 | `said` | the statement, when the last part has run; zero before |
| 136 + `said` | `used` | the heap at the last cut that was reached |

**The first part** takes a state account whose first word is `0` and fills it. An account made in the transaction of its first part has been
used by nobody before. **A later part** takes one whose first word is its own byte, whose name is this program's, whose address is the first account's,
and whose digest is that of what the first account holds now. It puts the heap back and goes on. The last part writes the statement and sets
the word to `2`, any other saves the heap and sets it to the next part's byte, so each succeeds once for each first part. Anyone may call it. **Closing**
takes a state account whose first word is not `0`, at any time after its first part, from the opener alone. It gives all its lamports to the
recipient and makes its data zero. The runtime removes an
account without lamports as the transaction ends; one that is given lamports again before that is as it was first made, with word `0`.

**What a last part that succeeds says**: one run of the whole check, on the statement and the proof the first account holds now, succeeded,
or two byte strings with one SHA-256 are known. A program's account gets data that is not zero from that program only: the runtime
gives an account to a program with its data zero. So a state account whose word is a part's byte was filled by the part before, which returned, on a
statement and proof of that digest. The heap is zero as a call starts, a part writes nothing past the bytes it says are in use, and everything a part
reads is the heap, the program and the first account, which lies at the same address in every call. So each part does what it would have
done after those before it in one call.

**What a reader of a state account may conclude.** Where the owner is this program, the word is `2`, and the name is that of the circuit the reader
expects, one run of the whole check of that circuit on the statement at byte `136` succeeded, with the same exception. The reader has to check those three
things itself, and that the program at the owner's address is this one and stays it: whoever may replace the program may write any state. With
any other word the account says nothing. It does not say that nobody has acted on the statement before, and the opener may close it at any time.

**The bytes the digest is needed for.** After a cut that follows a round's rows, a part reads again one thing that the part before has read: the
commitment to the table after that round, which was given to the transcript and to which the next rows climb. The sum-checks' values and
what the check needs of the statement are in the heap by then, as points, claims and the public rows' value; the rows read before the cut are there as their
places. With that commitment alone kept, a last part would say that some proof is good. The digest says that this one is, and of which
statement, and so the statement the last part writes is the one that was checked. -/
def inCalls (name : List UInt64) (said used : Nat) (parts : List (Code × Nat)) (last : Code) (marked : Bool) : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  -- the frame: which call, the state account's data, the digest, its slice, where the accounts are
  let called : Int16 := -8
  let stateData : Int16 := -16
  let digest : Int16 := -48
  let account (i : Nat) : Int16 := -88 + 8 * i16 i
  let mark : Code := .ops (if marked then [.callSyscall 0x52ba5096] else [])
  let accounts (n : Int32) : Code := require ⟨.eq, r6, .imm n⟩
  -- the word at `r9 + at_ + 8 i` against `r0`
  let is (at_ i : Nat) : Code := .seq [ld64 r1 r9 (i16 (at_ + 8 * i))] (require ⟨.eq, r0, .reg r1⟩)
  let signer (a : Reg) : Code := .seq [ld8 r0 a 1] (require ⟨.eq, r0, .imm 1⟩)
  let writable (a : Reg) : Code := .seq [ld8 r0 a 2] (require ⟨.eq, r0, .imm 1⟩)
  -- `r6` how many accounts, `r9` the next one, `r8` where its address goes, `r7` how many are left; one named again is where it was first
  .seq (.all
    [ .ops [const r9 (.ofNat input), ld64 r6 r9 0], require ⟨.gt, r6, .imm 1⟩, require ⟨.lt, r6, .imm 4⟩,
      .ops [mov r7 r6, addi r9 8, mov r8 fp, addi r8 (-88)],
      .loop (.all
        [ .ops [ld8 r0 r9 0, mov r1 r9],
          .unless ⟨.ne, r0, .imm 255⟩ [ld64 r2 r9 80, addi r2 7, andi r2 (-8), add r9 r2, addi r9 (88 + 10240 + 8)],
          .unless ⟨.eq, r0, .imm 255⟩ [addi r9 8, lsh r0 3, mov r1 fp, add r1 r0, ld64 r1 r1 (account 0)],
          .ops [st64 r8 0 r1, addi r8 8, addi r7 (-1)] ])
        ⟨.ne, r7, .imm 0⟩,
      -- `r8` the length of the instruction's data, `r3` that length, `r7` which call, `r9` the state/buffer account, then its data
      .ops [mov r8 r9, ld64 r3 r8 0], require ⟨.gt, r3, .imm 0⟩, require ⟨.lt, r3, .imm 65536⟩,
      .ops [ld8 r7 r8 8],
      .ops [ld64 r9 fp (account 1), ld64 r1 fp (account 0)], require ⟨.ne, r9, .reg r1⟩, writable r9,
      .ops [mov r4 r8, addi r4 8, add r4 r3, addi r9 88],
      four fun i => .seq [ld64 r0 r9 (i16 (8 * i) - 48), ld64 r1 r4 (i16 (8 * i))] (require ⟨.eq, r0, .reg r1⟩),
      .unless ⟨.ge, r7, .imm (Int32.ofNat opStageOpen)⟩ (.all [
        require ⟨.eq, r3, .imm 1⟩,
        require ⟨.lt, r7, .imm (Int32.ofNat (max 3 (callByte parts.length + 1)))⟩,
        .ops [ld64 r0 r9 (-8)], require ⟨.eq, r0, .imm (Int32.ofNat (stateBytes said used))⟩,
        .unless ⟨.eq, r7, .imm 2⟩ (.seq [ld64 r1 fp (account 0), ld64 r0 r1 80] (require ⟨.ge, r0, .imm 64⟩)) ]),
      .unless ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ (require ⟨.lt, r7, .imm (Int32.ofNat (opStageClose + 1))⟩),
      .ops [st64 fp called r7, st64 fp stateData r9] ]) <|
  .seq (.seq
    (.unless ⟨.ne, r7, .imm 2⟩ <| .all
      [ accounts 3, .ops [ld64 r0 r9 0], require ⟨.ne, r0, .imm 0⟩, require ⟨.lt, r0, .imm 256⟩,
        .ops [ld64 r2 fp (account 0)], signer r2, four fun i => .seq [ld64 r0 r2 (i16 (8 + 8 * i))] (is 104 i),
        .ops [ld64 r3 fp (account 2), mov r0 r9, addi r0 (-88)], require ⟨.ne, r3, .reg r0⟩, writable r3,
        .ops [ld64 r0 r3 72, ld64 r1 r9 (-16), add r0 r1, st64 r3 72 r0, movi r0 0, st64 r9 (-16) r0,
          mov r1 r9, movi r2 0, movi r3 (Int32.ofNat (stateBytes said used))], callFill ])
    (stageDispatch (account 0) (account 2))) <|
  .unless ⟨.eq, r7, .imm 2⟩ <|
  .seq (.ops [const r0 (.ofNat statementAt), st64 fp (-64) r0, const r1 (.ofNat accountData), ld64 r0 r1 (-8), addi r0 (-64), st64 fp (-56) r0,
    mov r1 fp, addi r1 (-64), movi r2 1, mov r3 fp, addi r3 (-48)]) <| .seq callHash <|
  let move (toState : Bool) (count : Nat) : Code :=
    let (saved, kept) : List Insn × List Insn :=
      if toState then ([mov r1 r9, addi r1 (Int32.ofNat (savedAt said))], [const r2 (.ofNat heap)])
      else ([const r1 (.ofNat heap)], [mov r2 r9, addi r2 (Int32.ofNat (savedAt said))])
    .seq (.ops (saved ++ kept ++ [movi r3 (Int32.ofNat count)])) callCopy
  -- What a part finds: a new account for the first, what the part before left for any other.
  let found (i : Nat) : Code := match i with
    | 0 => .all [accounts 3, .ops [ld64 r2 fp (account 2)], signer r2, .ops [ld64 r0 r9 0], require ⟨.eq, r0, .imm 0⟩]
    | i + 1 => .all
      [ accounts 2, .ops [ld64 r0 r9 0], require ⟨.eq, r0, .imm (Int32.ofNat (callByte (i + 1)))⟩,
        .all (name.zipIdx.map fun (v, i) => .seq [const r0 v] (is 8 i)),
        .ops [ld64 r2 fp (account 0)],
        four fun i => .seq [ld64 r0 r2 (i16 (8 + 8 * i))] (is 40 i),
        four fun i => .seq [ld64 r0 fp (digest + i16 (8 * i))] (is 72 i),
        move false ((parts[i]?).map (·.2) |>.getD 0) ]
  let word (v : Nat) : List Insn := [ld64 r9 fp stateData, movi r0 (Int32.ofNat v), st64 r9 0 r0]
  let left (i : Nat) : Code := match parts[i]? with
    | some (_, inUse) => .all
      [ .ops (word (callByte (i + 1))),
        if i = 0 then .all
          [ .ops [ld64 r1 fp (account 0), ld64 r2 fp (account 2)],
            .ops (name.zipIdx.flatMap fun (v, i) => [const r0 v, st64 r9 (i16 (8 + 8 * i)) r0]),
            four fun i => .ops [ld64 r0 r1 (i16 (8 + 8 * i)), st64 r9 (i16 (40 + 8 * i)) r0, ld64 r0 fp (digest + i16 (8 * i)), st64 r9 (i16 (72 + 8 * i)) r0,
              ld64 r0 r2 (i16 (8 + 8 * i)), st64 r9 (i16 (104 + 8 * i)) r0] ]
        else .ops [],
        move true inUse, mark ]
    | none => .seq (.ops (word 2 ++ [mov r1 r9, addi r1 (Int32.ofNat saidAt), const r2 (.ofNat statementAt), movi r3 (Int32.ofNat said)])) callCopy
  .all <| (parts.map (·.1) ++ [last]).zipIdx.map fun (part, i) =>
    .seq [ld64 r7 fp called] <| .unless ⟨.ne, r7, .imm (Int32.ofNat (callByte i))⟩ <| .all [found i, mark, part, left i]

end SolanaLift.LastProof
