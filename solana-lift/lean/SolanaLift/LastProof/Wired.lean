-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Verifier
import Svm.Spec.Crypto.Sha256

/-!
# `SolanaLift.LastProof.Wired` — the check of a wired table, as one sBPF program for a plan and a circuit

The table, its rows and what the check says of them are `Dsig.LastProof.Wired`: `2^k` rows of 32 words of 64 digits, each a gate of
`K192 = GF2_64[Z]/(Z^3 + Z + 1)` that reads four values by address. Words 27 to 31 of the rows are the circuit's and not the prover's. Their
part of the first code is in a tree of its own whose commitment is in the program's read-only data, so a program is of one circuit
(`verifier`). The statement is 39 words, which rows 19 to 31 hold; rows 16, 17, 18 hold `1`, `Z` and `Z^2`.

The parts, in the order of the transcript: the name, statement and commitment, the point `β` and the cells' check (`startG`,
`cellsG`); the **rows'** sum-check at `β`, of the row's equation times one less the cell that switches it off, and the twenty values it ends on; the **reads'**, over the addresses, and its seven; the
**wires'**, over the rows, and its `4 nch`; one opening of all of them by powers of `γ` (`openingG`, `closingG`). The weight of the opened
claim at the last point `x` is made here from closed forms: coordinates `x_0 .. x_4` are the word of a row, `x_5 .. x_10` the place in
the word, `x_11 ..` the row.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- The statement's words, and its bytes. -/
def statementWords : Nat := 39
def statementBytes : Nat := 8 * statementWords

/-- `fWord`: `r1 := Σ bit_i β^i` over the 64 bits of the word at `r2`, from the powers of `β` below the 64th at `r3`. -/
def wordF : Code :=
  let acc : Nat → Reg := fun l => if l < 3 then UInt8.ofNat l else UInt8.ofNat (3 + l)
  .seq (.ops ([st64 fp (-8) r1, ld64 r4 r2 0] ++ (List.range 6).map fun l => movi (acc l) 0)) <|
  .seq (.unless ⟨.eq, r4, .imm 0⟩ <| .loop
    (.seq [mov r9 r4, andi r9 1] <|
     .seq (.unless ⟨.eq, r9, .imm 0⟩ (.ops <| (List.range 6).flatMap fun l => [ld32 r9 r3 (i16 (4 * l)), add (acc l) r9]))
      [rsh r4 1, addi r3 24])
    ⟨.ne, r4, .imm 0⟩) <|
  .ops (ld64 r9 fp (-8) :: (List.range 6).flatMap fun l => [modp (acc l), st32 r9 (i16 (4 * l)) (acc l)])

/-- The function that reads a round of the wires' check is the one after the queries'. -/
def fRoundW (p : Plan) : Nat := fQueries + p.rounds.length

/-- `d := d + a b`. -/
def mulAddTo (d a b : Nat) : Gen Unit := at3 fMulAdd d a b

/-- The table `eq(x, ·)` of the `count` coordinates at `x`. -/
def eqTableNew (x count : Nat) : Gen Nat := do
  let t ← room (2 ^ count)
  put (.seq [const r1 (.ofNat t), const r2 (.ofNat x), movi r3 (Int32.ofNat count)] (.call fEqTable))
  return t

/-- `x_0 + β^128 x_1 + β^256 x_2`. -/
def comb3New (b128 b256 x0 x1 x2 : Nat) : Gen Nat := do
  let d ← room 1
  copyTo d x0
  mulAddTo d b128 x1
  mulAddTo d b256 x2
  return d

/-- The whole check: `Dsig.LastProof.AcceptsW`, the rows' summand times one less the cell that switches a row off (`rowDefectR`), whose value at
the rows' point is the twentieth sent and the last opened. The commitment to the fixed words is at `capAt`. The functions of the queries come out beside
it, and where the products of three end. -/
def mainG (p : Plan) (name : List UInt64) (capAt : Nat) : Gen (List Code × Nat) := do
  let n := p.n
  let k := p.k
  let nch := p.nch
  let pr := statementAt + statementBytes
  let s ← startG p name statementBytes pr
  let one := s.one
  let beta := s.beta
  let claim ← room 1
  mark
  let (z, t1) ← cellsG p s pr claim
  mark
  -- The point of the public rows, and that of the rows' check.
  let xi ← room 4
  challengeTo xi
  for i in [1:4] do drawTo (xi + 24 * i)
  let rho ← room k
  for i in [0:k] do drawTo (rho + 24 * i)
  -- The powers of `β` below the 64th, and the 64th, 128th and 256th; the modulus `X^64 + X^4 + X^3 + X + 1` at `β`.
  let powers ← room 64
  copyTo powers one
  for i in [1:64] do mulTo (powers + 24 * i) (powers + 24 * (i - 1)) beta
  let power (i : Nat) : Nat := powers + 24 * i
  let b64 ← fMulNew (power 63) beta
  let b128 ← fMulNew b64 b64
  let b256 ← fMulNew b128 b128
  let modulus ← fAddNew b64 (power 4)
  addTo modulus modulus (power 3)
  addTo modulus modulus (power 1)
  addTo modulus modulus one
  -- The rows.
  copyTo claim s.naught
  let r ← room k
  let rows := pr + p.rowsAt
  canonical rows (4 * k + Plan.rowValues)
  roundsG fRound4 rows k 4 claim r
  let ends := rows + 96 * k
  take ends (24 * Plan.rowValues)
  let rd (t i : Nat) : Nat := ends + 24 * (3 * t + i)
  let v := ends + 24 * 12
  let q := ends + 24 * 13
  let h := ends + 24 * 14
  let kap := ends + 24 * 15
  let sv := ends + 24 * 16
  let cp := ends + 24 * 17
  let cm := ends + 24 * 18
  let raw := ends + 24 * 19
  let form ← room 1
  -- The product: `a_0 (b_0, b_1, b_2) + a_1 (b_2, b_0 + b_2, b_1) + a_2 (b_1, b_1 + b_2, b_0 + b_2)`.
  let b02 ← fAddNew (rd 1 0) (rd 1 2)
  let b12 ← fAddNew (rd 1 1) (rd 1 2)
  mulTo form (rd 0 0) (← comb3New b128 b256 (rd 1 0) (rd 1 1) (rd 1 2))
  mulAddTo form (rd 0 1) (← comb3New b128 b256 (rd 1 2) b02 (rd 1 1))
  mulAddTo form (rd 0 2) (← comb3New b128 b256 (rd 1 1) b12 b02)
  mulAddTo form modulus q
  addTo form form kap
  -- What is added to it: two values, or three words side by side, or two words.
  let added (i : Nat) : Gen Nat := fAddNew (rd 2 i) (rd 3 i)
  let words ← added 0
  let both ← comb3New b128 b256 words (← added 1) (← added 2)
  let plain ← fSubNew one cp
  subTo plain plain cm
  mulAddTo form plain both
  mulAddTo form cp (← comb3New b128 b256 (rd 1 0) (rd 2 0) (rd 3 0))
  mulAddTo form cm words
  subTo form form (← fMulNew sv v)
  subTo form form h
  mulTo form form (← fSubNew one raw)
  mulTo form form (← eqOf one rho r k)
  same form claim
  mark
  -- The reads: `Σ_j μ^j rd[j / 3][j % 3]`, and at the end the product of the slots' sum and the words'.
  let mu ← room 1
  challengeTo mu
  combineTo claim mu ((List.range 12).map fun j => rd (j / 3) (j % 3))
  let c := k + 5
  let a ← room c
  let reads := pr + p.readsAt
  canonical reads (2 * c + 7)
  roundsG fRound2 reads c 2 claim a
  let w := reads + 48 * c
  let m := w + 24 * 4
  take w (24 * 7)
  let mu3 ← fMulNew mu mu
  mulTo mu3 mu3 mu
  let slots ← room 1
  combineTo slots mu3 ((List.range 4).map fun t => w + 24 * t)
  let word ← room 1
  combineTo word mu ((List.range 3).map fun i => m + 24 * i)
  mulTo slots slots word
  same slots claim
  mark
  -- The wires: `Σ_t ν^t w[t]`, and at the end `eq(r, r') Σ_t ν^t Π_c e[t][c]`.
  let nu ← room 1
  challengeTo nu
  combineTo claim nu ((List.range 4).map fun t => w + 24 * t)
  let r' ← room k
  let wires := pr + p.wiresAt
  canonical wires ((nch + 1) * k + 4 * nch)
  roundsG (fRoundW p) wires k (nch + 1) claim r'
  let e := wires + 24 * (nch + 1) * k
  take e (24 * (4 * nch))
  let prods ← room 4
  for t in [0:4] do
    mulTo (prods + 24 * t) (e + 24 * (nch * t)) (e + 24 * (nch * t + 1))
    for i in [2:nch] do mulTo (prods + 24 * t) (prods + 24 * t) (e + 24 * (nch * t + i))
  let sum ← room 1
  combineTo sum nu ((List.range 4).map fun t => prods + 24 * t)
  mulTo sum sum (← eqOf one r r' k)
  same sum claim
  mark
  -- The public rows at `ξ` and `β`: the three words of the sixteen values apart, the first three values being `1`, `Z`, `Z^2`.
  let gamma ← room 1
  challengeTo gamma
  let eqxi ← eqTableNew xi 4
  let columns ← room 3
  for i in [0:3] do copyTo (columns + 24 * i) (eqxi + 24 * i)
  let bits ← room 1
  for j in [0:statementWords] do
    put (.seq [const r1 (.ofNat bits), const r2 (.ofNat (statementAt + 8 * j)), const r3 (.ofNat powers)] (.call fWord))
    mulAddTo (columns + 24 * (j % 3)) (eqxi + 24 * (3 + j / 3)) bits
  let pub ← comb3New b128 b256 columns (columns + 24) (columns + 48)
  mark
  -- One claim.
  combineTo claim gamma ([s.ood, t1, v, q, h, kap, sv, cp, cm, m, m + 24, m + 48] ++ ((List.range (4 * nch)).map fun i => e + 24 * i) ++ [pub, raw])
  let o ← openingG p pr pr capAt claim
  cutAt p .opened
  mark
  let x := o.x
  let xb ← pairsG one x n
  let xr := x + 24 * 11
  -- `1 - x_i`
  let co (i : Nat) : Nat := xb + 48 * i
  let g ← room 13
  copyTo g one
  for i in [1:13] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gamma
  let gam (i : Nat) : Nat := g + 24 * i
  let weight ← eqPowersExt one s.zeta xb n
  mulAddTo weight gamma (← eqOf one z x n)
  let blocks ← eqTableNew x 5
  let block (b : Nat) : Nat := blocks + 24 * b
  -- `Π_{j < 6} ((1 - x_{5+j}) + x_{5+j} β^(2^j))`, the weight `β^u` of place `u`.
  let along ← room 1
  copyTo along one
  let t ← room 1
  for j in [0:6] do
    mulTo t (x + 24 * (5 + j)) (power (2 ^ j))
    addTo t t (co (5 + j))
    mulTo along along t
  -- The words of a value, of the quotients, and of twice the carries, whose digits weigh `2, 10, 50` and, in the fourth, `250` from place 32 on.
  let value ← comb3New b128 b256 (block 0) (block 1) (block 2)
  let quotient ← comb3New b128 b256 (block 3) (block 4) (block 5)
  let five ← constant 5
  let fourth ← fMulNew (power 32) (← constant 250)
  let carries ← room 1
  copyTo carries s.naught
  let digit ← room 1
  for id in [2, 1, 0] do
    if id < 2 then mulTo carries carries b128
    let part ← room 1
    copyTo part s.naught
    for j in [2, 1, 0] do
      if j < 2 then mulTo part part five
      copyTo digit (block (6 + 6 * id + 2 * j))
      mulAddTo digit b64 (block (7 + 6 * id + 2 * j))
      addTo part part digit
    addTo part part part
    if id ≥ 1 then mulAddTo part fourth (block (23 + id))
    addTo carries carries part
  let ofRow ← fMulNew (gam 2) value
  mulAddTo ofRow (gam 3) quotient
  mulAddTo ofRow (gam 4) carries
  mulAddTo ofRow (gam 5) (block 27)
  mulTo ofRow ofRow along
  -- The selectors, places 0, 1 and 2 of block 31.
  let flags ← fMulNew (gam 6) (co 5)
  mulAddTo flags (gam 7) (x + 24 * 5)
  mulTo flags flags (co 6)
  let third ← fMulNew (gam 8) (co 5)
  mulAddTo flags third (x + 24 * 6)
  for i in [7:11] do mulTo flags flags (co i)
  mulAddTo ofRow flags (block 31)
  let atRow ← eqOf one r xr k
  mulAddTo weight ofRow atRow
  -- The three words from an address: `Σ_b eq(s_0 .. s_4, b) B(b + i)`.
  let low ← eqTableNew a 5
  let ofWords ← room 1
  copyTo ofWords s.naught
  for i in [0:3] do
    put (.seq [const r1 (.ofNat t), const r2 (.ofNat low), const r3 (.ofNat (block i)), movi r4 (Int32.ofNat (32 - i))] (.call fDotExt))
    mulAddTo ofWords (gam (9 + i)) t
  mulTo ofWords ofWords along
  mulAddTo weight ofWords (← eqOf one (a + 24 * 5) xr k)
  -- The one-hot cells: pair `c` of slot `t` is number `12 t + c`, sixteen to a block, four cells each.
  let sixteen ← eqTableNew (x + 24 * 7) 4
  let pairs ← room nch
  let gc ← room 1
  copyTo gc one
  for i in [0:nch] do
    let at_ := pairs + 24 * i
    let e ← eqOf one (a + 48 * i) (x + 24 * 5) (if 2 * i + 1 < c then 2 else 1)
    if 2 * i + 1 ≥ c then mulTo e e (co 6)
    mulTo at_ e gc
    mulTo gc gc gamma
  let hot ← room 1
  copyTo hot s.naught
  for slot in [3, 2, 1, 0] do
    if slot < 3 then mulTo hot hot gc
    for b in [0:3] do
      let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
      if !cs.isEmpty then
        copyTo t s.naught
        for i in cs do mulAddTo t (pairs + 24 * i) (sixteen + 24 * ((12 * slot + i) % 16))
        mulAddTo hot t (block (28 + b))
  mulTo hot hot (gam 12)
  mulAddTo weight hot (← eqOf one r' xr k)
  -- The public rows, 16 to 31.
  let ofPublic ← fMulNew value along
  mulTo ofPublic ofPublic (← eqOf one xi xr 4)
  mulTo ofPublic ofPublic (xr + 24 * 4)
  for i in [16:n] do mulTo ofPublic ofPublic (co i)
  let after ← fMulNew gc gc
  let twice ← room 1
  copyTo twice after
  mulTo after after twice
  mulTo after after (gam 12)
  mulAddTo weight ofPublic after
  -- The cell that switches a row's equation off, place 7 of block 31.
  let off ← fMulNew after gamma
  for i in [5:8] do mulTo off off (x + 24 * i)
  for i in [8:11] do mulTo off off (co i)
  mulTo off off (block 31)
  mulAddTo weight off atRow
  mark
  let last ← closingG p s o xb weight claim
  mark
  return (o.queries, last)

/-- What the transcript of a circuit's proofs starts from: the digest of the plan's description and the commitment to the circuit. -/
def circuitName (p : Plan) (cap : ByteArray) : List UInt64 :=
  let d := Svm.Crypto.Sha256.hash (p.describe.toUTF8 ++ cap)
  (List.range 4).map fun i => (List.range 8).foldr (fun j w => w <<< 8 ||| (d.get! (8 * i + j)).toUInt64) 0

/-- The verifier of a circuit. -/
structure Made where
  functions : List Code
  /-- Its read-only data. -/
  data : ByteArray
  /-- The bytes of heap it uses. -/
  heap : Nat
  /-- The bytes of the state account's data, where the check is in several calls. -/
  state : Option Nat

/-- The verifier of the circuit whose fixed words are committed to by `cap`: `mainG` in one call, or where the plan has cuts in several
(`inCalls`). `marks`: the program logs the units left after each part, and in several calls as each begins and where one has saved its work. -/
def verifier (p : Plan) (cap : ByteArray) (marks : Bool := false) : Made :=
  let name := circuitName p cap
  let ((qs, ends), b) := (mainG p name rootTable.size).run { marks }
  let pieces (from_ to : Nat) : Code := .all (b.code.toList.drop from_ |>.take (to - from_))
  let used := b.cuts.foldl (fun m c => max m (c.2 - heap)) 0
  let starts := 0 :: b.cuts.toList.map (·.1)
  let main : Code := if b.cuts.isEmpty then pieces 0 b.code.size
    else inCalls name statementBytes used ((starts.zip b.cuts.toList).map fun (s, c) => (pieces s c.1, c.2 - heap))
      (pieces (starts.getLast?.getD 0) b.code.size) marks
  ⟨[.seq main [movi r0 0], productF false, addF, subF, dotBaseF, dotExtF fMulAdd, canonF, tableF true fMul fSub, tableF false fMul fSub,
    hornerBaseF, eqPowersF fMul (.ofNat ends), takeF, nextF, challengeF, pathF, roundF 3, roundF 2, wordF, rootPowerF, productF true, roundF 6, mergeF, roundF 4] ++
    qs ++ [roundF (p.nch + 1)], rootTable ++ cap, b.next - heap, if b.cuts.isEmpty then none else some (stateBytes statementBytes used)⟩

end SolanaLift.LastProof
