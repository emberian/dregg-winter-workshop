-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.Plan` — the shape of a last proof: its opening, its transcript's order, where each part lies

The table (`Dsig.LastProof.Wired`) has `2^k` rows of `2^11` cells, so `n = 11 + k` variables. The proof commits to it over `F_p`,
`p = 15 · 2^27 + 1`, and draws its challenges in `E = F_p[X]/(X^6 - 31)`, of `185.4` bits.

**The opening** folds the table `k_i` variables at a time. A table of `m` variables is committed as `2^{k_i}` words of the
Reed–Solomon code of dimension `2^{m - k_i}` on the `2^{D_i}`-th roots of unity, one word for each value of the first `k_i`
variables; a leaf is a row, one symbol of each. A round of it: `k_i` sum-check rounds with challenges `α`; the commitment to the table
at `α`, and its value at a random point; then `t_i` rows are read and their combinations by `eq(α, ·)` are claims on the
new table, which are added to the running claim. The last table is sent, as coefficients. This is WHIR (ePrint 2024/1586) on
interleaved words.

**The rows of a round are opened together** (`Dsig.LastProof.Multiproof.opened`). They are sent in the order of their places, each
with the number of the draw it answers, and each brings the siblings of the levels it climbs alone. The siblings of the `m` levels
the rows climb together are read from the end of the proof, after everything a plan fixes the place of, and the proof ends with the
last of them.

**The circuit's cells.** The circuit fixes ten of the 64 words of the first code. They are in a tree of their own, whose commitment is the
program's: `Plan.fixed` is its shape. The first round reads both trees at the same places.
-/

namespace SolanaLift.LastProof

set_option autoImplicit false

def prime : Nat := 2013265921

structure Round where
  /-- Variables folded. -/
  k : Nat
  /-- The code's points, as a logarithm. -/
  D : Nat
  /-- Rows read. -/
  t : Nat
  /-- The commitment is the tree's `2^cap` nodes at that depth. -/
  cap : Nat
  /-- The levels below the commitment that the rows climb together. -/
  m : Nat
  deriving Repr, Inhabited

/-- The tree of the words of the first code that are not the prover's (`SolanaLift.LastProof.Wired`): the program has its `2^cap` nodes at
that depth, and the rows climb the last `m` levels to them together. -/
structure Fixed where
  cap : Nat
  m : Nat
  deriving Repr, Inhabited

/-- Where a check is cut: after the rows of round `i` of the opening are read, or after the whole opening, before the weight of its claim. -/
inductive Cut where
  | rows (i : Nat)
  | opened
  deriving Repr, Inhabited, BEq

structure Plan where
  /-- `2^k` rows of the table. -/
  k : Nat
  rounds : List Round
  /-- Variables of the table that is sent. -/
  fin : Nat
  /-- Leading zero bits ground before each set of queries. -/
  grind : Nat
  /-- The tree of the circuit's words. -/
  fixed : Fixed
  /-- Where the check is cut into calls of the program (`Verifier.inCalls`), in the order of the check; none for a check in one call. They are
  no part of `describe`: the proof is the same however it is checked. -/
  cuts : List Cut
  /-- The rows of the columns' check (`Dsig.LastProof.Cols`), where the circuit has the opening's lanes by columns: the first of the 64
  rows that hold them by columns, and the first of the 64 that hold them by rows; multiples of 64. A circuit's, as its commitment is: `none` in
  the plans below, and no part of `describe`. -/
  cols : Option (Nat × Nat)
  deriving Repr, Inhabited

namespace Plan

def n (p : Plan) : Nat := 11 + p.k

/-- Bytes of an element of `E`. -/
def fe : Nat := 24

/-- Bytes of a row's symbol in round `i`. -/
def symbol (i : Nat) : Nat := if i = 0 then 4 else fe

def rowBytes (p : Plan) (i : Nat) : Nat := symbol i <<< (p.rounds[i]!).k
/-- The levels a row climbs alone. -/
def own (r : Round) : Nat := r.D - r.cap - r.m
/-- The levels a row of the first round climbs alone in the tree of the fixed words. -/
def ownFixed (p : Plan) : Nat := (p.rounds[0]!).D - p.fixed.cap - p.fixed.m
/-- The siblings that come with a row of round `i`: its own in the prover's tree, then in the fixed one. -/
def pathBytes (p : Plan) (i : Nat) : Nat :=
  32 * (own p.rounds[i]! + if i = 0 then p.ownFixed else 0)

/-- Variables bound before round `i`. -/
def bound (p : Plan) (i : Nat) : Nat := ((p.rounds.take i).map (·.k)).sum

/-- Pairs of bits of an address: the table is `2^(k + 5)` words. -/
def nch (p : Plan) : Nat := (p.k + 6) / 2

def ok (p : Plan) : Bool :=
  p.rounds.length > 0 && p.bound p.rounds.length + p.fin == p.n && p.grind ≤ 32 && 5 < p.k && p.nch ≤ 12 &&
  (p.rounds.all fun r => 1 ≤ r.k && r.cap + r.m ≤ r.D && r.cap < r.D && r.D ≤ 27 && 1 ≤ r.t && r.t < 255) &&
  (p.rounds[0]!).k == 6 && p.fixed.cap + p.fixed.m ≤ (p.rounds[0]!).D && p.fixed.cap < (p.rounds[0]!).D &&
  p.cuts.all fun | .rows i => i < p.rounds.length | .opened => true

/-- Bytes that round `i` of the opening adds to the proof before the siblings read together: a row comes with the number of its draw. -/
def roundBytes (p : Plan) (i : Nat) : Nat :=
  let r := p.rounds[i]!
  2 * fe * r.k + (match p.rounds[i + 1]? with | some s => (32 <<< s.cap) + fe | none => fe <<< p.fin) + 8 +
    r.t * (1 + p.rowBytes i + p.pathBytes i)

/-- Where the parts of the proof start, from its first byte. -/
def cellsAt (p : Plan) : Nat := (32 <<< (p.rounds[0]!).cap) + fe
def rowsAt (p : Plan) : Nat := p.cellsAt + 6 * fe * p.n + fe
/-- Values the rows' check ends on: twelve words read, then the value, the quotients, twice the carries, the constant, the three selectors, and
whether the row's equation is off. -/
def rowValues : Nat := 20
/-- The hashing's check after the rows' and its values: `k + 5` rounds of six elements for the rows' and the words' variables, six of five for the
places', its 42 values (`Dsig.LastProof.hashReads`), and the columns' value where the circuit has columns. -/
def hashAt (p : Plan) : Nat := p.rowsAt + 4 * fe * p.k + rowValues * fe
def hashReads : Nat := 42
def hashBytes (p : Plan) : Nat := fe * (6 * (p.k + 5) + 5 * 6 + hashReads + (if p.cols.isSome then 1 else 0))
/-- The reads' check after the hashing's, the wires' after the reads' and its seven, the opening after the wires'. -/
def readsAt (p : Plan) : Nat := p.hashAt + p.hashBytes
def wiresAt (p : Plan) : Nat := p.readsAt + 2 * fe * (p.k + 5) + 7 * fe
def openAt (p : Plan) : Nat := p.wiresAt + (p.nch + 1) * fe * p.k + 4 * p.nch * fe
def roundAt (p : Plan) (i : Nat) : Nat := p.openAt + ((List.range i).map p.roundBytes).sum
/-- The proof's bytes before the siblings read together, which are as many as the drawn places make them. -/
def bytes (p : Plan) : Nat := p.roundAt p.rounds.length + 2 * fe * p.fin

/-- What names the plan in the transcript, and what the prover reads. -/
def describe (p : Plan) : String :=
  s!"lastproof/v4 k {p.k} fin {p.fin} grind {p.grind} fixed {p.fixed.cap} {p.fixed.m}" ++
    String.join (p.rounds.map fun r => s!" round {r.k} {r.D} {r.t} {r.cap} {r.m}")

end Plan

/-! ## The error of a plan

Round by round, in the Johnson regime, with the proved bounds the tree's WHIR schedules use (`JohnsonLinear`: mutual correlated
agreement of a line, ePrint 2026/2056 Theorem 5.12): for a code of rate `ρ = 2^-e` on `2^D` points and agreement
`√ρ (1 + 1/(2 m))`, `m ≥ 3`, a list has at most `m / ρ` words and a fold errs with probability at most
`(8/3) 2^D (m + 1/2)^3 / (ρ |E|)`. All of it is checked in whole numbers. -/

/-- `⌈√(2^e)⌉`-free form of the query bound: `t` rows that each agree with probability at most `√ρ (1 + 1/(2m))`, after `g` bits of
grinding, are all in agreement with probability at most `2^-128`: `(1 + 1/(2m))^(2t) 2^(2(128 - g)) ≤ 2^(e t)`. -/
def queriesOk (e m t g : Nat) : Bool := (2 * m + 1) ^ (2 * t) * 2 ^ (2 * (128 - g)) ≤ 2 ^ (e * t) * (2 * m) ^ (2 * t)

/-- A fold's error is at most `2^-128`: `(8/3) 2^D (m + 1/2)^3 2^e + 3 m 2^e ≤ |E| 2^-128`, with `|E| = p^6`. -/
def foldOk (D e m : Nat) : Bool := 2 ^ 128 * (2 ^ D * (2 * m + 1) ^ 3 * 2 ^ e + 9 * m * 2 ^ e) ≤ 3 * prime ^ 6

/-- The random value of a new table separates its list, and the claims' combination keeps them apart: `l^2 2^dim + l (t + 2) ≤ |E| 2^-128`. -/
def separateOk (dim e m t : Nat) : Bool := 2 ^ 128 * ((m * 2 ^ e) ^ 2 * 2 ^ dim + m * 2 ^ e * (t + 2)) ≤ prime ^ 6

/-- The level of round `i`, for some `m` of the list. -/
def Plan.roundOk (p : Plan) (i : Nat) : Bool :=
  let r := p.rounds[i]!
  let dim := p.n - p.bound (i + 1)
  dim < r.D && (List.range 60).any fun j => let m := j + 3
    queriesOk (r.D - dim) m r.t p.grind && foldOk r.D (r.D - dim) m && separateOk (dim + r.k) (r.D - dim) m r.t

def Plan.sound (p : Plan) : Bool := p.ok && (List.range p.rounds.length).all p.roundOk

/-- The plans, of circuits of `2^6` to `2^10`, `2^16`, `2^17` and `2^18` rows. The first table of the three large ones is encoded at rate `2^-4` and the second at
`2^-6`: the prover's time is the size of those two codes. The last table has six variables, or seven: sending its coefficients is cheaper to check
than one more round of rows. The three large checks are cut after the second round’s rows. `plan9` and `plan10` exercise two and three calls on small tables. -/
def plan6 : Plan := ⟨6, [⟨6, 17, 37, 6, 5⟩, ⟨3, 18, 22, 5, 5⟩, ⟨2, 17, 20, 5, 5⟩], 6, 20, ⟨6, 5⟩, [], none⟩
def plan7 : Plan := ⟨7, [⟨6, 18, 37, 6, 5⟩, ⟨3, 19, 22, 5, 5⟩, ⟨3, 17, 20, 5, 5⟩], 6, 20, ⟨6, 5⟩, [], none⟩
def plan8 : Plan := ⟨8, [⟨6, 19, 37, 6, 5⟩, ⟨4, 19, 22, 5, 5⟩, ⟨3, 17, 20, 5, 5⟩], 6, 20, ⟨6, 5⟩, [], none⟩
def plan9 : Plan := ⟨9, [⟨6, 20, 37, 6, 5⟩, ⟨4, 20, 22, 5, 5⟩, ⟨4, 17, 20, 5, 5⟩], 6, 20, ⟨6, 5⟩, [.rows 1], none⟩
def plan10 : Plan := ⟨10, [⟨6, 21, 37, 6, 5⟩, ⟨4, 21, 22, 5, 5⟩, ⟨4, 18, 20, 5, 5⟩], 7, 20, ⟨6, 5⟩, [.rows 0, .opened], none⟩
/-- A four-round uncut capacity probe. Of 26 variables, fold six,
then five twice, then four. The final six are sent.
This is outside the deployed list until a circuit fits the transaction budget. -/
def plan15 : Plan :=
  ⟨15, [⟨6, 24, 54, 0, 12⟩, ⟨5, 22, 31, 0, 11⟩, ⟨5, 21, 20, 0, 11⟩, ⟨4, 19, 17, 0, 11⟩], 6, 21, ⟨13, 2⟩, [], none⟩

theorem plan15_sound : plan15.sound = true := by decide +kernel

/-- With 55 draws the top dozen levels usually include the shared siblings.
Transmit only the prover tree's root. The fixed cap is in the program, so it
can keep 256 nodes without adding a single digest to the proof. -/
def plan16 : Plan :=
  ⟨16, [⟨6, 25, 55, 0, 12⟩, ⟨4, 23, 37, 0, 11⟩, ⟨4, 21, 28, 0, 11⟩, ⟨4, 19, 22, 0, 11⟩, ⟨3, 17, 20, 0, 11⟩], 6, 20, ⟨8, 5⟩, [.rows 1], none⟩
/-- The fixed tree lives in the installed program. Its 8,192 digests remove
five levels from every first-round fixed path. Most paths are already distinct
there, so merge just two levels below the cap. The prover trees share their
top 12 or 11 levels. The first three codes keep their rates. One more grinding
bit and wider final codes let the same kernel checks certify fewer draws. -/
def plan17 : Plan :=
  ⟨17, [⟨6, 26, 54, 0, 12⟩, ⟨4, 24, 36, 0, 11⟩, ⟨4, 22, 27, 0, 11⟩, ⟨4, 21, 20, 0, 11⟩, ⟨4, 20, 16, 0, 11⟩], 6, 21, ⟨13, 2⟩, [.rows 1], none⟩
def plan18 : Plan :=
  ⟨18, [⟨6, 27, 54, 0, 12⟩, ⟨4, 25, 36, 0, 11⟩, ⟨4, 23, 27, 0, 11⟩, ⟨4, 22, 20, 0, 11⟩, ⟨4, 21, 16, 0, 11⟩], 7, 21, ⟨13, 2⟩, [.rows 1], none⟩

/-- Sound parameters for a 65,536-row table. The shipped program list below
is also the domain of the cut and dispatcher proofs. -/
theorem plan16_sound : plan16.sound = true := by decide +kernel

def plans : List Plan := [plan6, plan7, plan8, plan9, plan10, plan17, plan18]

/-- Every round of every plan errs with probability at most `2^-128`. -/
theorem plans_sound : plans.all Plan.sound = true := by decide +kernel

#assert_std_axioms plan15_sound plan16_sound plans_sound

end SolanaLift.LastProof
