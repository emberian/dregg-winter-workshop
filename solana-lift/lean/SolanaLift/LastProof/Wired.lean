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
`cellsG`); the **rows'** sum-check at `β`, of the row's equation times one less the cell that switches it off, and the twenty values it
ends on; the **hashing's**, over the cells, of the equations of the rows that hash (`Dsig.LastProof.Hashed`), its 42 values, and the
**columns'** one; the **reads'**, over the addresses, and its seven; the **wires'**, over the rows, and its `4 nch`; one opening of all of
them by powers of `γ` (`openingG`, `closingG`). The weight of the opened claim at the last point `x` is made here from closed forms:
coordinates `x_0 .. x_4` are the word of a row, `x_5 .. x_10` the place in the word, `x_11 ..` the row.

## The transcript

What is sent, and what is drawn after it. An element is 24 bytes; a round of a sum-check sends its polynomial without the coefficient of
`X` and a challenge is drawn after it; "draws" are one challenge from the digest as it is and the others each from the digest stepped.

1. The name (the digest of the plan's description and the circuit's commitment), the statement, the commitment: `ζ`. The table's value at
   `ζ`'s powers: `β`.
2. `τ` (`n = 11 + k` draws). The cells' `n` rounds of six elements; the value `t`.
3. `ξ` (4), `ρ` (`k`). The rows' `k` rounds of four elements; twenty values: the twelve words read, `v q h kap sv cp cm`, `raw`.
4. `λ` (as it is), `τ'` (`n` draws). The hashing's rounds: `k + 5` of six elements, for the rows' variables from a row's top bit down and
   the word's five, then six of five for the place's. Its 42 values, the reads of the table at the rounds' point `zh` in the order of
   `Dsig.LastProof.hashRead`.
5. Where the circuit has columns (`Plan.cols`): `κ` (14: the first as it is). The columns' value.
6. `μ`. The reads' `k + 5` rounds of two elements; seven values.
7. `ν`. The wires' `k` rounds of `nch + 1`; `4 nch` values.
8. `γ`. The opening, of the combination by `γ^i` of: the value at `ζ`, `t`, `v q h kap sv cp cm`, the three words read, the wires'
   `4 nch`, the public rows' value (computed here), `raw`, the hashing's 42, and the columns' value twice (`Dsig.LastProof.valuesH`).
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

/-! ## The hashing's check (`Dsig.LastProof.Hashed`) -/

/-- `x + y - 2 x y`: on bits, their sum modulo two. -/
def xorNew (x y : Nat) : Gen Nat := do
  let d ← fMulNew x y
  addTo d d d
  subTo d x d
  addTo d d y
  return d

/-- Chi on bits: `b0 xor (b2 - b1 b2)`. -/
def chiNew (b0 b1 b2 : Nat) : Gen Nat := do
  let n ← fMulNew b1 b2
  subTo n b2 n
  xorNew b0 n

/-- The eleven public tables (`Dsig.LastProof.pubAt`) at the word's five coordinates at `zw` and the place's six at `zp`: sums of
`eq(zw, ·)` over the words a table has, and for the last two the places below 8 and place 63. -/
def hashPubsG (one zw zp : Nat) : Gen (Nat → Nat) := do
  let e ← eqTableNew zw 5
  let w ← room 11
  let at_ (j : Nat) : Nat := w + 24 * j
  let words (d first last : Nat) : Gen Unit := do
    copyTo d (e + 24 * first)
    for b in [first + 1 : last] do addTo d d (e + 24 * b)
  words (at_ 0) 0 5
  words (at_ 1) 5 10
  copyTo (at_ 2) e
  subTo (at_ 3) (at_ 0) (at_ 2)
  words (at_ 7) 10 17
  addTo (at_ 7) (at_ 7) (at_ 0)
  addTo (at_ 7) (at_ 7) (at_ 1)
  words (at_ 8) 17 25
  addTo (at_ 4) (at_ 7) (at_ 8)
  subTo (at_ 5) (at_ 4) (at_ 2)
  copyTo (at_ 6) (e + 24 * 25)
  let t ← room 1
  copyTo (at_ 9) (at_ 7)
  for i in [3:6] do
    subTo t one (zp + 24 * i)
    mulTo (at_ 9) (at_ 9) t
  copyTo (at_ 10) (e + 24 * 16)
  for i in [0:6] do mulTo (at_ 10) (at_ 10) (zp + 24 * i)
  return at_

/-- `Dsig.LastProof.hashForm`: a cell's two equations as one by the coin at `lam`, from the public tables' values at `w j` and the
reads' at `v j`. -/
def hashFormG (one lam : Nat) (w v : Nat → Nat) : Gen Nat := do
  -- (theta) of an offset, and the pad of a first state
  let theta ← fSubNew (v 0) (← xorNew (v 8) (v 9))
  mulTo theta theta (w 1)
  let pad ← fMulNew (v 33) (v 27)
  mulTo pad pad (w 9)
  mulAddTo pad (w 10) (v 32)
  -- a parity and twice its carry
  let sum ← fAddNew (v 7) (v 7)
  addTo sum sum (v 0)
  let column ← fAddNew (v 1) (v 3)
  for j in [4:7] do addTo column column (v j)
  let theta0 ← fSubNew sum column
  mulTo theta0 theta0 (w 0)
  addTo theta0 theta0 theta
  let sigma0 ← fSubNew (v 0) (← xorNew (v 2) (v 10))
  mulTo sigma0 sigma0 (w 4)
  -- a first state after another call's
  let taken ← fMulNew (v 34) (v 1)
  let xored ← fMulNew (v 2) taken
  addTo xored xored xored
  addTo xored xored (v 0)
  subTo xored xored (v 2)
  subTo xored xored taken
  let absorb ← fMulNew xored (w 7)
  let twice ← fAddNew (v 2) (v 2)
  subTo twice twice one
  mulAddTo absorb twice pad
  mulAddTo absorb (w 8) (← fSubNew (v 0) (v 2))
  -- a chain's first state
  let free ← fSubNew one (v 34)
  let first ← fMulNew (← fMulNew free (v 0)) (w 7)
  subTo first first (← fMulNew free pad)
  mulAddTo first (w 8) (v 0)
  -- a later round's parities, and lane 0 of its input
  let c ← chiNew (v 11) (v 12) (v 13)
  let lanes ← chiNew (v 14) (v 15) (v 16)
  for y in [1:4] do addTo lanes lanes (← chiNew (v (14 + 3 * y)) (v (15 + 3 * y)) (v (16 + 3 * y)))
  let later ← fMulNew sum (w 0)
  subTo later later (← fMulNew (w 2) (v 26))
  subTo later later (← fMulNew (w 3) c)
  subTo later later (← fMulNew (w 0) lanes)
  addTo later later theta
  let iota ← fSubNew (v 0) (← xorNew c (v 27))
  mulAddTo later (w 6) iota
  -- a later round's state after theta, and the state after the twelfth round
  let sigma ← fSubNew (v 0) (← xorNew (← chiNew (v 28) (v 29) (v 30)) (v 10))
  mulTo sigma sigma (w 5)
  mulAddTo sigma (w 2) (← fSubNew (v 0) (← xorNew (v 31) (v 10)))
  let out ← fSubNew (v 0) c
  mulTo out out (w 5)
  mulAddTo out (w 2) iota
  let form ← fMulNew (v 35) theta0
  for (kind, of) in [(36, sigma0), (37, absorb), (38, first), (39, later), (40, sigma), (41, out)] do mulAddTo form (v kind) of
  -- the second equation: a parity and a first state's cell are bits
  let bit ← fSubNew (v 0) one
  mulTo bit bit (v 0)
  let bits ← fMulNew (w 0) bit
  mulTo bits bits (← fAddNew (v 35) (v 39))
  mulAddTo bits (← fMulNew (w 4) bit) (← fAddNew (v 37) (v 38))
  mulAddTo form lam bits
  return form

/-- The table `fShift` reads, for `count` coordinates: `a i` is where the first point's coordinate `i` is, or nothing where it is zero, and
`b i` where the second's is. -/
def shiftTableG (one naught count : Nat) (a : Nat → Option Nat) (b : Nat → Nat) : Gen Nat := do
  let t ← room (3 * count)
  let ab ← room 1
  for i in [0:count] do
    let s := t + 72 * i
    let (u, d) := (s + 24, s + 48)
    match a i with
    | some a =>
      mulTo ab a (b i)
      subTo u (b i) ab
      subTo d a ab
      subTo s one a
      subTo s s u
      addTo s s ab
    | none =>
      subTo s one (b i)
      copyTo u (b i)
      copyTo d naught
  return t

/-- `fShift` on a table, to the two elements at `f`. -/
def shiftTo (p : Plan) (one naught f table amount count : Nat) : Gen Unit := do
  copyTo f one
  copyTo (f + 24) naught
  put (.seq [const r1 (.ofNat f), const r2 (.ofNat table), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] (.call (fShift p)))

/-- `Σ_i a_i b_i` over `count` elements. -/
def dotNew (a b count : Nat) : Gen Nat := do
  let d ← room 1
  put (.seq [const r1 (.ofNat d), const r2 (.ofNat a), const r3 (.ofNat b), movi r4 (Int32.ofNat count)] (.call fDotExt))
  return d

/-- The lane rho and pi bring to lane `i`, and the places rho turns a lane by. -/
def piSource (i : Nat) : Nat := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
def rhoTurns : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The weight, at the opening's point `x`, of the hashing's 42 reads at the check's point `zh` and of the columns' two sides at `kappa`: read
`j` by `γ^j`, the columns by `γ^42` and `γ^43`. `xb` has the pairs `(1 - x_i, 2 x_i - 1)` and `blocks` the table `eq(x_0 .. x_4, ·)`.

A read is the table at the cell `up` rows above, in word `word b` and place `place b u`, of the cell the check's index names
(`Dsig.LastProof.hashRead`), so its weight is a product of three. **The row's**: `Σ_r eq(x_row, r) eq(c, r + up)`, with `c` the point's
first `k` coordinates in the order of a row's bits, which is the reverse of theirs; and for the first row, which stands for the rows above
it, `eq(x_row, 0)` times `eq(c, ·)` at the rows below `up`. **The word's**: `Σ_b eq(z_word, b) eq(x_word, word b)`. **The place's**:
`eq` of the two points' places for a read at its own place, `Σ_u eq(x_place, u) eq(z_place, u + t)` for one turned by `t` places, and for a
fixed cell of word 31 its `eq(x_place, ·)`. The turned reads are chi's cells: lane `l` of the state after rho and pi is word `piSource l`
turned by its `rhoTurns`, so with `G s = eq(x_word, s) · turned(rhoTurns s)` and `H l = G' l + γ G' (l + 1) + γ^2 G' (l + 2)` over a lane's
plane, `G' = G ∘ piSource`, chi's three reads of a lane weigh `H` at it, summed against `eq(z_word, ·)` by the lanes a word reads. -/
def hashWeightsG (p : Plan) (one naught gamma x xb blocks zh kappa : Nat) : Gen Nat := do
  let k := p.k
  let co (i : Nat) : Nat := xb + 48 * i
  let block (b : Nat) : Nat := blocks + 24 * b
  let xp := x + 24 * 5
  let xr := x + 24 * 11
  let zw := zh + 24 * k
  let zp := zh + 24 * (k + 5)
  let g ← room (Plan.hashReads + 2)
  copyTo g one
  for i in [1 : Plan.hashReads + 2] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gamma
  let gam (j : Nat) : Nat := g + 24 * j
  let t ← room 1
  let f ← room 2
  -- The rows: the row itself, the row above, the row two above.
  let rowTable ← shiftTableG one naught k (fun j => some (xr + 24 * j)) (fun j => zh + 24 * (k - 1 - j))
  let row0 ← room 1
  copyTo row0 rowTable
  for j in [1:k] do mulTo row0 row0 (rowTable + 72 * j)
  let row1 ← room 2
  shiftTo p one naught row1 rowTable 1 k
  let row2 ← room 2
  shiftTo p one naught row2 rowTable 2 k
  let first ← room 1
  copyTo first (co 11)
  for j in [1:k] do mulTo first first (co (11 + j))
  -- `eq(c, 0) + eq(c, 1)`, and `eq(c, 0)`
  let below ← fSubNew one zh
  for i in [1 : k - 1] do
    subTo t one (zh + 24 * i)
    mulTo below below t
  subTo t one (zh + 24 * (k - 1))
  mulAddTo row1 first (← fMulNew below t)
  mulAddTo row2 first below
  -- The words.
  let ew ← eqOf one zw x 5
  let ep ← eqOf one zp xp 6
  let ezw ← eqTableNew zw 5
  -- `eq(z_word, ·)` summed over the words of a column, and over the words that read a lane
  let columns ← room 5
  for c in [0:5] do
    copyTo (columns + 24 * c) (ezw + 24 * c)
    for b in [c + 5 : 32 : 5] do addTo (columns + 24 * c) (columns + 24 * c) (ezw + 24 * b)
  let lanes ← room 25
  for l in [0:25] do
    copyTo (lanes + 24 * l) (ezw + 24 * l)
    if l < 7 then addTo (lanes + 24 * l) (lanes + 24 * l) (ezw + 24 * (25 + l))
  -- word `5 y + c` for the words of column `c`; and the columns before and after
  let plane ← room 5
  for y in [1:5] do
    put (.seq [const r1 (.ofNat (plane + 24 * y)), const r2 (.ofNat columns), const r3 (.ofNat (block (5 * y))), movi r4 5] (.call fDotExt))
  let before ← room 1
  let after ← room 1
  copyTo before naught
  copyTo after naught
  for c in [0:5] do
    mulAddTo before (columns + 24 * c) (block ((c + 4) % 5))
    mulAddTo after (columns + 24 * c) (block ((c + 1) % 5))
  -- The places turned: `G`, and the turn by one place.
  let placeTable ← shiftTableG one naught 6 (fun i => some (xp + 24 * i)) (fun i => zp + 24 * i)
  let gs ← room 25
  let one_ ← room 1
  for (turn, s) in rhoTurns.zipIdx do
    if turn = 0 then mulTo (gs + 24 * s) (block s) ep
    else
      shiftTo p one naught f placeTable turn 6
      addTo f f (f + 24)
      if turn = 1 then copyTo one_ f
      mulTo (gs + 24 * s) (block s) f
  let hs ← room 25
  for l in [0:25] do
    let lane (i : Nat) : Nat := gs + 24 * piSource ((l + i) % 5 + 5 * (l / 5))
    copyTo (hs + 24 * l) (lane 0)
    mulAddTo (hs + 24 * l) (gam 1) (lane 1)
    mulAddTo (hs + 24 * l) (gam 2) (lane 2)
  let chi ← dotNew lanes hs 25
  let chis ← room 5
  for y in [1:5] do
    put (.seq [const r1 (.ofNat (chis + 24 * y)), const r2 (.ofNat columns), const r3 (.ofNat (hs + 24 * 5 * y)), movi r4 5] (.call fDotExt))
  -- The fixed cells of word 31: the kinds and the last block's flag, by the low and the high three coordinates of the place.
  let low ← eqTableNew xp 3
  let high ← eqTableNew (xp + 72) 3
  let flags ← room 1
  copyTo flags naught
  for (j, at_) in [(35, 3), (36, 4), (37, 5), (38, 6)] do mulAddTo flags (gam j) (low + 24 * at_)
  mulTo flags flags high
  copyTo t naught
  for (j, at_) in [(32, 1), (39, 2), (40, 3), (41, 4)] do mulAddTo t (gam j) (low + 24 * at_)
  mulAddTo flags t (high + 72)
  -- Cell `8 + b` of it: `Σ_b eq(z_word, b) eq(x_place, b + 8)`; and cell `32 + b`.
  let ends ← shiftTableG one naught 6 (fun i => if i < 5 then some (zw + 24 * i) else none) (fun i => xp + 24 * i)
  shiftTo p one naught f ends 8 6
  mulAddTo flags (gam 33) f
  let taken ← eqOf one zw xp 5
  mulTo taken taken (xp + 24 * 5)
  mulAddTo flags (gam 34) taken
  -- By the row: the reads of the row itself, of the row above, of the row two above.
  let own ← fMulNew (gam 0) ew
  mulAddTo own (gam 7) (plane + 24 * 2)
  mulAddTo own (gam 8) before
  mulAddTo own (gam 26) (block 25)
  mulAddTo own (gam 27) (block 27)
  mulTo own own ep
  mulTo t after one_
  mulAddTo own (gam 9) t
  mulAddTo own flags (block 31)
  let up1 ← fMulNew (gam 1) ew
  addTo t (gam 3) (gam 10)
  mulAddTo up1 t (plane + 24)
  for y in [2:5] do mulAddTo up1 (gam (2 + y)) (plane + 24 * y)
  mulAddTo up1 (gam 31) (block 25)
  mulTo up1 up1 ep
  mulAddTo up1 (gam 11) chi
  for y in [1:5] do mulAddTo up1 (gam (11 + 3 * y)) (chis + 24 * y)
  let up2 ← fMulNew (gam 2) ew
  mulTo up2 up2 ep
  mulAddTo up2 (gam 28) chi
  let total ← fMulNew row0 own
  mulAddTo total row1 up1
  mulAddTo total row2 up2
  -- The columns: rows `left + i` at place `u`, and rows `right + u` at place `i`, of words 0 to 2.
  if let some (left, right) := p.cols then
    let words ← eqTableNew (kappa + 24 * 12) 2
    let word ← room 1
    copyTo word naught
    for e in [0:3] do mulAddTo word (words + 24 * e) (block e)
    let side (first rows places : Nat) : Gen Nat := do
      let d ← fMulNew word (← eqOf one places xp 6)
      mulTo d d (← eqOf one rows xr 6)
      for j in [6:k] do mulTo d d (if (first >>> j) % 2 = 1 then xr + 24 * j else co (11 + j))
      return d
    mulAddTo total (gam Plan.hashReads) (← side left kappa (kappa + 24 * 6))
    mulAddTo total (gam (Plan.hashReads + 1)) (← side right (kappa + 24 * 6) kappa)
  return total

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
  -- The hashing: the coin of a cell's two equations, the point, the rounds, and at the end `eq(τ', zh)` by the form of the 42 values.
  let zh ← room n
  let kappa ← room 14
  let hash := pr + p.hashAt
  let hv := hash + 144 * (k + 5) + 120 * 6
  let col := hv + 24 * Plan.hashReads
  inFunction <| withRooms do
    let lambda ← room 1
    challengeTo lambda
    let tauh ← room n
    for i in [0:n] do drawTo (tauh + 24 * i)
    copyTo claim s.naught
    canonical hash (6 * (k + 5) + 5 * 6 + Plan.hashReads)
    roundsG fRound6 hash (k + 5) 6 claim zh
    roundsG (fRound5 p) (hash + 144 * (k + 5)) 6 5 claim (zh + 24 * (k + 5))
    take hv (24 * Plan.hashReads)
    let w ← hashPubsG one (zh + 24 * k) (zh + 24 * (k + 5))
    let ended ← hashFormG one lambda w (fun j => hv + 24 * j)
    mulTo ended ended (← eqOf one tauh zh n)
    same ended claim
  -- The columns: their point, and the one value of their two sides.
  if p.cols.isSome then
    challengeTo kappa
    for i in [1:14] do drawTo (kappa + 24 * i)
    canonical col 1
    take col 24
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
  combineTo claim gamma ([s.ood, t1, v, q, h, kap, sv, cp, cm, m, m + 24, m + 48] ++ ((List.range (4 * nch)).map fun i => e + 24 * i) ++ [pub, raw] ++
    ((List.range Plan.hashReads).map fun j => hv + 24 * j) ++ (if p.cols.isSome then [col, col] else []))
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
  -- The hashing's reads and the columns' sides, from the next power of `γ` on.
  inFunction <| withRoomsAt o.spare.1 o.spare.2 do
    let reads ← hashWeightsG p one s.naught gamma x xb blocks zh kappa
    mulTo after after gamma
    mulTo after after gamma
    mulAddTo weight reads after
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
  let ((qs, ends), b) := (mainG p name rootTable.size).run { marks, partsAt := fParts p }
  let pieces (from_ to : Nat) : Code := .all (b.code.toList.drop from_ |>.take (to - from_))
  let used := b.cuts.foldl (fun m c => max m (c.2 - heap)) 0
  let starts := 0 :: b.cuts.toList.map (·.1)
  let main : Code := if b.cuts.isEmpty then pieces 0 b.code.size
    else inCalls name statementBytes used ((starts.zip b.cuts.toList).map fun (s, c) => (pieces s c.1, c.2 - heap))
      (pieces (starts.getLast?.getD 0) b.code.size) marks
  ⟨[.seq main [movi r0 0], productF false, addF, subF, dotBaseF, dotExtF fMulAdd, canonF, tableF true fMul fSub, tableF false fMul fSub,
    hornerBaseF, eqPowersF fMul (.ofNat ends), takeF, nextF, challengeF, pathF, roundF 3, roundF 2, wordF, rootPowerF, productF true, roundF 6, mergeF, roundF 4] ++
    qs ++ [roundF (p.nch + 1), roundF 5, shiftF] ++ b.parts.toList, rootTable ++ cap, b.top - heap, if b.cuts.isEmpty then none else some (stateBytes statementBytes used)⟩

end SolanaLift.LastProof
