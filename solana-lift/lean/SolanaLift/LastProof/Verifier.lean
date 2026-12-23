-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Field

/-!
# `SolanaLift.LastProof.Verifier` — the check of a last proof, as one sBPF program for a plan

The one account of the instruction holds, from byte `64` of its data, the statement (four elements of `GF(2^192)`: the run's first value,
its second, the constant, its last) and after it the proof, laid out as `Plan` says. The program returns when the proof is good and
ends with a fault otherwise. It keeps its work in the heap and writes nothing to the account.

**The transcript** is one digest `s`. It starts as the plan's name. Taking in bytes makes it `sha256(s ‖ bytes)`, and a challenge drawn with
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
/-- The queries of round `i` are function `fQueries + i`. -/
def fQueries := 22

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

/-- `fRound3`, `fRound2`, `fRound6`: the claim at `r1` against the round polynomial `c0 + c1 x + … + cd x^d`, sent as `(c0, c2, …, cd)` at `r2`:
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

/-- `fWord`: `r1 := Σ bit_i β^i` over the 192 bits of the element of `GF(2^192)` at `r2`, from the powers of `β` below the 32nd at `r3` and
the 32nd at `r4`. Thirty-two bits at a time, the highest first: each is a sum of at most 32 residues a coordinate, kept in six registers, and
between two of them the sum so far is multiplied by `β^32`. -/
def wordF : Code :=
  let acc : Nat → Reg := fun l => if l < 3 then UInt8.ofNat l else UInt8.ofNat (3 + l)
  -- the frame: where the result goes, the bits, the powers, `β^32`; then the element of the 32 bits in hand
  let temp : Int16 := -56
  .seq (.ops [st64 fp (-8) r1, st64 fp (-16) r2, st64 fp (-24) r3, st64 fp (-32) r4]) <|
  .all <| (List.range 6).reverse.map fun j =>
    .seq (.ops ([ld64 r4 fp (-16), ld32 r4 r4 (i16 (4 * j)), ld64 r3 fp (-24)] ++ (List.range 6).map fun l => movi (acc l) 0)) <|
    .seq (.unless ⟨.eq, r4, .imm 0⟩ <| .loop
      (.seq [mov r9 r4, andi r9 1] <|
       .seq (.unless ⟨.eq, r9, .imm 0⟩ (.ops <| (List.range 6).flatMap fun l => [ld32 r9 r3 (i16 (4 * l)), add (acc l) r9]))
        [rsh r4 1, addi r3 24])
      ⟨.ne, r4, .imm 0⟩) <|
    .seq (.ops <| (List.range 6).flatMap fun l => [modp (acc l), st32 fp (temp + i16 (4 * l)) (acc l)]) <|
    if j = 5 then
      .ops ([ld64 r1 fp (-8)] ++ (List.range 3).flatMap fun i => [ld64 r0 fp (temp + 8 * i16 i), st64 r1 (i16 (8 * i)) r0])
    else
      .seq [ld64 r1 fp (-8), mov r2 r1, ld64 r3 fp (-32)] <| .seq (.call fMul) <|
      .seq [ld64 r1 fp (-8), mov r2 r1, mov r3 fp, addi r3 (-56)] (.call fAdd)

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

/-- What the main program is made with: its code so far, the heap in use, and the account's part it has read to. -/
structure Build where
  code : Array Code := #[]
  next : Nat := heap + 128

abbrev Gen := StateM Build

def put (c : Code) : Gen Unit := modify fun b => { b with code := b.code.push c }

/-- Room for `n` elements of `E`. -/
def room (n : Nat) : Gen Nat := modifyGet fun b => (b.next, { b with next := b.next + 24 * n })

def at3 (f d a b : Nat) : Gen Unit := put (.seq [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b)] (.call f))

/-- `a · b`, at `d`. `d` may be either factor's place but not both's. -/
def mulTo (d a b : Nat) : Gen Unit := if d = b then at3 fMul d b a else at3 fMul d a b
def addTo (d a b : Nat) : Gen Unit := at3 fAdd d a b
def subTo (d a b : Nat) : Gen Unit := at3 fSub d a b

def fMulNew (a b : Nat) : Gen Nat := do let d ← room 1; mulTo d a b; return d
def fAddNew (a b : Nat) : Gen Nat := do let d ← room 1; addTo d a b; return d
def fSubNew (a b : Nat) : Gen Nat := do let d ← room 1; subTo d a b; return d

def constant (v : Nat) : Gen Nat := do
  let d ← room 1
  put (.ops [const r1 (.ofNat d), const r0 (.ofNat v), st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0])
  return d

def copyTo (d a : Nat) : Gen Unit :=
  put (.ops ([const r1 (.ofNat d), const r2 (.ofNat a)] ++ (List.range 3).flatMap fun i => [ld64 r0 r2 (i16 (8 * i)), st64 r1 (i16 (8 * i)) r0]))

/-- End the program unless the two elements are equal. -/
def same (a b : Nat) : Gen Unit := put <| .seq [const r1 (.ofNat a), const r2 (.ofNat b)] <|
  .all <| (List.range 3).map fun i => .seq [ld64 r0 r1 (i16 (8 * i)), ld64 r3 r2 (i16 (8 * i))] (require ⟨.eq, r0, .reg r3⟩)

/-- The transcript takes in the bytes at `a`. -/
def take (a len : Nat) : Gen Unit := put (.seq [const r1 (.ofNat a), const r2 (.ofNat len)] (.call fTake))
/-- Every word of the elements at `a` is below `p`. -/
def canonical (a count : Nat) : Gen Unit := put (.seq [const r2 (.ofNat a), const r3 (.ofNat count)] (.call fCanon))
/-- The challenge the digest gives as it is. -/
def challengeTo (d : Nat) : Gen Unit := put (.seq [const r1 (.ofNat d)] (.call fChallenge))
/-- A challenge after another. -/
def drawTo (d : Nat) : Gen Unit := do put (.call fNext); challengeTo d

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

def accountData : Nat := 0x400000060
def statementAt : Nat := accountData + 64
def proofAt : Nat := statementAt + 96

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

/-- The rows of round `i`, whose part of the proof is at `at_`: a byte a row, the number of the draw it answers, then the rows, each with
its own siblings. The places are drawn first, eight to a digest. A row's place with its number is more than that of the row before, so
the rows are the drawn ones, in the one order that has their places increasing. Each row: its digest, to its node; its own path; its
combination; its point. In the last round the combination is compared with the polynomial that was sent, at `final`. Then the nodes
climb together to the commitment at `cap`. -/
def queriesF (p : Plan) (i cap at_ final : Nat) (w : Places) : Code :=
  let r := p.rounds[i]!
  let len := p.rowBytes i
  let own := Plan.own r
  let last := i + 1 = p.rounds.length
  -- the row's node, at `d`
  let node (d : Reg) : List Insn := [mov d r7, muli d 40, const r0 (.ofNat w.nodes), add d r0]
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
      .ops ([mov r9 r8, rsh r8 8] ++ node r3 ++
        [addi r3 8, const r1 (.ofNat slices), st64 r1 0 r6, const r0 (.ofNat len), st64 r1 8 r0, movi r2 1]), callHash,
      .seq ([mov r1 r8, mov r2 r6, addi r2 (Int32.ofNat len), movi r3 (Int32.ofNat own)] ++ node r4 ++ [addi r4 8]) (.call fPath),
      .ops (node r1 ++ [mov r0 r8, rsh r0 (Int32.ofNat own), st64 r1 0 r0]),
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
      .ops [addi r6 (Int32.ofNat (len + Plan.pathBytes r)), addi r7 1] ])
    ⟨.ne, r7, .imm (Int32.ofNat r.t)⟩) <|
  .seq [const r1 (.ofNat w.nodes), const r2 (.ofNat (w.nodes + 40 * r.t)), movi r3 (Int32.ofNat r.m), const r4 (.ofNat cap)] (.call fMerge)

/-- The whole check. The functions of the queries come out beside it, and where the products of three end. -/
def mainG (p : Plan) (name : List UInt64) : Gen (List Code × Nat) := do
  let n := p.n
  let k := p.k
  let one ← constant 1
  let naught ← constant 0
  put (.ops [const r1 (.ofNat pool), const r0 (.ofNat (proofAt + p.bytes)), st64 r1 0 r0])
  -- The statement and the commitment.
  put (.ops (const r1 (.ofNat state) :: (name.zipIdx.flatMap fun (v, i) => [const r0 v, st64 r1 (i16 (8 * i)) r0])))
  take statementAt 96
  let cap0 := proofAt
  take cap0 (32 <<< (p.rounds[0]!).cap)
  let zeta0 ← room 1
  challengeTo zeta0
  let oodAt := proofAt + (32 <<< (p.rounds[0]!).cap)
  canonical oodAt 1
  take oodAt 24
  let beta ← room 1
  challengeTo beta
  -- The cells.
  let tau ← room n
  for i in [0:n] do drawTo (tau + 24 * i)
  let claim ← room 1
  copyTo claim naught
  let z ← room n
  let cells := proofAt + p.cellsAt
  canonical cells (6 * n + 1)
  for i in [0:n] do
    take (cells + 144 * i) 144
    challengeTo (z + 24 * i)
    at3 fRound6 claim (cells + 144 * i) (z + 24 * i)
  let t1 := cells + 144 * n
  take t1 24
  -- `eq(τ, z) t (t - 1) (t - 2) (t - 3) (t - 4)`
  let v ← room 1
  copyTo v t1
  let u ← room 1
  for j in [1:5] do
    subTo u t1 (← constant j)
    mulTo v v u
  let eqz ← eqOf one tau z n
  mulTo v v eqz
  same v claim
  -- The rows, at `beta`.
  let rho ← room k
  challengeTo rho
  for i in [1:k] do drawTo (rho + 24 * i)
  -- The powers of `beta` below the 32nd, and the 32nd, 64th, 128th and 192nd.
  let powers ← room 32
  copyTo powers one
  for i in [1:32] do mulTo (powers + 24 * i) (powers + 24 * (i - 1)) beta
  let b32 ← fMulNew (powers + 24 * 31) beta
  let b64 ← fMulNew b32 b32
  let b128 ← fMulNew b64 b64
  let b192 ← fMulNew b128 b64
  let power (j : Nat) : Nat := if j < 5 then powers + 24 * 2 ^ j else if j = 5 then b32 else if j = 6 then b64 else b128
  let words ← room 4
  for i in [0:4] do
    put (.seq [const r1 (.ofNat (words + 24 * i)), const r2 (.ofNat (statementAt + 24 * i)), const r3 (.ofNat powers), const r4 (.ofNat b32)]
      (.call fWord))
  let modulus ← fAddNew b192 (powers + 24 * 7)
  addTo modulus modulus (powers + 24 * 2)
  addTo modulus modulus (powers + 24)
  addTo modulus modulus one
  copyTo claim naught
  let r ← room k
  let rows := proofAt + p.rowsAt
  canonical rows (3 * k + 5)
  for i in [0:k] do
    take (rows + 72 * i) 72
    challengeTo (r + 24 * i)
    at3 fRound3 claim (rows + 72 * i) (r + 24 * i)
  let five := rows + 72 * k
  take five 120
  let gamma ← room 1
  challengeTo gamma
  -- `eq(ρ, r)` less its part at the last two rows
  let high ← fMulNew (rho + 24) (r + 24)
  for i in [2:k] do
    mulTo high high (rho + 24 * i)
    mulTo high high (r + 24 * i)
  let low ← eqOf one rho r 1
  mulTo high high low
  let sel ← eqOf one rho r k
  subTo sel sel high
  let s ← fMulNew five (five + 24)
  let mq ← fMulNew modulus (five + 72)
  addTo s s mq
  addTo s s (words + 48)
  subTo s s (five + 48)
  subTo s s (five + 96)
  mulTo s s sel
  same s claim
  -- One claim from the ten: Horner in `gamma`, the last first.
  let values := [oodAt, t1, five + 24, five, five + 48, words, words + 24, words + 72, five + 72, five + 96]
  copyTo claim values[9]!
  for i in (List.range 9).reverse do
    mulTo claim claim gamma
    addTo claim claim values[i]!
  -- The opening.
  let x ← room n
  let mut fs : List Code := []
  let mut cap := cap0
  let mut batches : List (Nat × Nat × Nat × Nat × Nat) := []
  let table ← room (2 ^ ((p.rounds.map (·.k)).foldl max p.fin))
  let most := (p.rounds.map (·.t)).foldl max 0
  let wvalues ← room most
  let drawn ← room ((most + 2) / 3)
  let nodes ← room ((5 * (most + 1) + 2) / 3)
  let mut final := 0
  for i in [0:p.rounds.length] do
    let rd := p.rounds[i]!
    let start := p.bound i
    let mut a := proofAt + p.roundAt i
    canonical a (2 * rd.k)
    for j in [0:rd.k] do
      take a 48
      challengeTo (x + 24 * (start + j))
      at3 fRound2 claim a (x + 24 * (start + j))
      a := a + 48
    put (.seq [const r1 (.ofNat table), const r2 (.ofNat (x + 24 * start)), movi r3 (Int32.ofNat rd.k)] (.call fEqTable))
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
    put (.seq [const r1 (.ofNat state), ld64 r0 r1 0, const r2 (.ofNat (2 ^ p.grind - 1)), and r0 r2] (require ⟨.eq, r0, .imm 0⟩))
    a := a + 8
    fs := fs ++ [queriesF p i cap a final ⟨table, wvalues, points, drawn, nodes⟩]
    put (.call (fQueries + i))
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
      batches := batches ++ [(g, ood, points, rd.t, p.bound (i + 1))]
      cap := next
  -- The table that was sent, bound at the last point.
  let finals := proofAt + p.roundAt p.rounds.length
  let start := p.bound p.rounds.length
  canonical finals (2 * p.fin)
  for j in [0:p.fin] do
    if j = 0 then put (.call fNext)
    take (finals + 48 * j) 48
    challengeTo (x + 24 * (start + j))
    at3 fRound2 claim (finals + 48 * j) (x + 24 * (start + j))
  put (.seq [const r1 (.ofNat table), const r2 (.ofNat (x + 24 * start)), movi r3 (Int32.ofNat p.fin)] (.call fMonomials))
  let sent ← room 1
  put (.seq [const r1 (.ofNat sent), const r2 (.ofNat final), const r3 (.ofNat table), movi r4 (Int32.ofNat (2 ^ p.fin))] (.call fDotExt))
  -- The weight at the last point. `xb`: the pairs `(1 - x_i, 2 x_i - 1)`.
  let xb ← room (2 * n)
  for i in [0:n] do
    subTo (xb + 48 * i) one (x + 24 * i)
    subTo (xb + 48 * i + 24) (x + 24 * i) (xb + 48 * i)
  let mut weights : Array Nat := #[]
  weights := weights.push (← eqPowersExt one zeta0 xb n)
  weights := weights.push (← eqOf one z x n)
  -- Along a row: `P_m = Π_{j < m} ((1 - x_j) + x_j β^(2^j))`, the weight `β^i` of cell `i < 2^m`; kept for `m = 6, 7, 8`.
  let along ← room 1
  copyTo along one
  let t ← room 1
  let kept ← room 2
  for j in [0:8] do
    if j ≥ 6 then copyTo (kept + 24 * (j - 6)) along
    mulTo t (x + 24 * j) (power j)
    addTo t t (xb + 48 * j)
    mulTo along along t
  let p6 := kept
  let p7 := kept + 24
  -- The digits of a value or a quotient, `i < 192`: `(1 - x_7) P_7 + x_7 (1 - x_6) β^128 P_6`, where `x_9 = x_10 = 0`.
  let digits ← fMulNew (xb + 48 * 7) p7
  let high ← fMulNew (x + 24 * 7) (xb + 48 * 6)
  mulTo high high b128
  mulTo high high p6
  addTo digits digits high
  let first ← fMulNew (xb + 48 * 9) (xb + 48 * 10)
  mulTo digits digits first
  let colQ ← fMulNew digits (x + 24 * 8)
  let colV ← fMulNew digits (xb + 48 * 8)
  -- The digits of the carries, `i < 384`: `(1 - x_8) P_8 + x_8 (1 - x_7) β^256 P_7`, by `2, 10, 50` where `(x_9, x_10)` is `(1, 0), (0, 1), (1, 1)`:
  -- `2 x_9 + 10 x_10 + 38 x_9 x_10`.
  let b256 ← fMulNew b128 b128
  let colH ← fMulNew (xb + 48 * 8) along
  mulTo high (x + 24 * 8) (xb + 48 * 7)
  mulTo high high b256
  mulTo high high p7
  addTo colH colH high
  let planes ← fMulNew (x + 24 * 9) (x + 24 * 10)
  mulTo planes planes (← constant 38)
  mulTo t (x + 24 * 9) (← constant 2)
  addTo planes planes t
  mulTo t (x + 24 * 10) (← constant 10)
  addTo planes planes t
  mulTo colH colH planes
  -- Across rows: `eq(r, ·)`, and one and two rows on.
  let xr := x + 24 * 11
  let eqs ← room (k + 1)
  copyTo (eqs + 24 * k) one
  for i in (List.range k).reverse do
    let e ← eqOf one (r + 24 * i) (xr + 24 * i) 1
    mulTo (eqs + 24 * i) (eqs + 24 * (i + 1)) e
  let nr ← room k
  for i in [0:k] do subTo (nr + 24 * i) one (r + 24 * i)
  let nx (i : Nat) : Nat := xb + 48 * (11 + i)
  -- `Σ_i (Π_{l < i} r_l (1 - x_l)) (1 - r_i) x_i Π_{l > i} eq_l`, over the variables from `from` on
  let ahead (start : Nat) : Gen Nat := do
    let d ← room 1
    copyTo d naught
    for i in ((List.range k).drop start).reverse do
      -- d := r_i (1 - x_i) d + (1 - r_i) x_i eqs(i+1)
      mulTo d d (r + 24 * i)
      mulTo d d (nx i)
      mulTo t (nr + 24 * i) (xr + 24 * i)
      mulTo t t (eqs + 24 * (i + 1))
      addTo d d t
    return d
  let one1 ← ahead 0
  let two ← ahead 1
  let lowEq ← eqOf one r xr 1
  mulTo two two lowEq
  let restZero ← room 1
  copyTo restZero (nx 1)
  for i in [2:k] do mulTo restZero restZero (nx i)
  let row0 ← fMulNew restZero (nx 0)
  let row1 ← fMulNew restZero xr
  let rowLast ← fMulNew xr (xr + 24)
  for i in [2:k] do mulTo rowLast rowLast (xr + 24 * i)
  for (c, w) in [(colV, eqs), (colV, one1), (colV, two), (colV, row0), (colV, row1), (colV, rowLast), (colQ, eqs), (colH, eqs)] do
    weights := weights.push (← fMulNew c w)
  let weight ← room 1
  copyTo weight weights[9]!
  for i in (List.range 9).reverse do
    mulTo weight weight gamma
    addTo weight weight weights[i]!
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
  for (g, ood, points, count, start) in batches do
    let acc ← room 1
    copyTo acc naught
    let e ← room 1
    let by3 := (n - start) / 3
    for q in (List.range count).reverse do
      put (.seq [const r1 (.ofNat e), const r2 (.ofNat (points + 8 * q)), ld64 r2 r2 0, movi r3 (Int32.ofNat ((n - start) % 3)),
        const r4 (.ofNat (xb + 48 * start)), const r5 (.ofNat (cubes + 192 * (threes - by3)))] (.call fEqPowers))
      addTo acc acc e
      mulTo acc acc g
    let o ← eqPowersExt one ood (xb + 48 * start) (n - start)
    addTo acc acc o
    mulTo acc acc g
    addTo weight weight acc
  mulTo sent sent weight
  same sent claim
  -- The last sibling read is the end of the account's data, whose length is the word before it.
  put (.seq [const r1 (.ofNat pool), ld64 r0 r1 0, const r1 (.ofNat accountData), ld64 r2 r1 (-8), add r2 r1] (require ⟨.eq, r0, .reg r2⟩))
  return (fs, cubes + 192 * threes)

/-- Eight little-endian words of the plan's name, padded; the digest it starts from is not hashed, being the program's own constant. -/
def nameWords (p : Plan) : List UInt64 :=
  -- FNV-1a in four lanes: a name, not a commitment; the program itself is what fixes the plan.
  (List.range 4).map fun lane => p.describe.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) (0xcbf29ce484222325 + UInt64.ofNat lane)

/-- The functions of the verifier of `p`, and the heap it uses. -/
def verifier (p : Plan) : List Code × Nat :=
  let ((fs, ends), b) := (mainG p (nameWords p)).run {}
  ([.seq (.all b.code.toList) [movi r0 0], productF false, addF, subF, dotBaseF, dotExtF fMulAdd, canonF, tableF true fMul fSub, tableF false fMul fSub,
    hornerBaseF, eqPowersF fMul (.ofNat ends), takeF, nextF, challengeF, pathF, roundF 3, roundF 2, wordF, rootPowerF, productF true, roundF 6, mergeF] ++ fs,
    b.next - heap)

end SolanaLift.LastProof
