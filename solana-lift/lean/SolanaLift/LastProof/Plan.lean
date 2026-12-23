-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# `SolanaLift.LastProof.Plan` — the shape of a last proof: its opening, its transcript's order, where each part lies

The statement is a run of `2^k` values of `GF(2^192)` (`Dsig.LastProof.Arith.Run`). Its table has `n = 11 + k` variables
(`Dsig.LastProof.Table`). The proof commits to it over `F_p`, `p = 15 · 2^27 + 1`, and draws its challenges in
`E = F_p[X]/(X^6 - 31)`, of `185.4` bits.

**The opening** folds the table `k_i` variables at a time. A table of `m` variables is committed as `2^{k_i}` words of the
Reed–Solomon code of dimension `2^{m - k_i}` on the `2^{D_i}`-th roots of unity, one word for each value of the first `k_i`
variables; a leaf is a row, one symbol of each. A round of it: `k_i` sum-check rounds with challenges `α`; the commitment to the table
at `α`, and its value at a random point; then `t_i` rows are read and their combinations by `eq(α, ·)` are claims on the
new table, which are added to the running claim. The last table is sent, as coefficients. This is WHIR (ePrint 2024/1586) on
interleaved words.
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
  deriving Repr, Inhabited

structure Plan where
  /-- `2^k` rows of the table. -/
  k : Nat
  rounds : List Round
  /-- Variables of the table that is sent. -/
  fin : Nat
  /-- Leading zero bits ground before each set of queries. -/
  grind : Nat
  deriving Repr, Inhabited

namespace Plan

def n (p : Plan) : Nat := 11 + p.k

/-- Bytes of an element of `E`. -/
def fe : Nat := 24

/-- Bytes of a row's symbol in round `i`. -/
def symbol (i : Nat) : Nat := if i = 0 then 4 else fe

def rowBytes (p : Plan) (i : Nat) : Nat := symbol i <<< (p.rounds[i]!).k
def pathBytes (r : Round) : Nat := 32 * (r.D - r.cap)

/-- Variables bound before round `i`. -/
def bound (p : Plan) (i : Nat) : Nat := ((p.rounds.take i).map (·.k)).sum

def ok (p : Plan) : Bool :=
  p.rounds.length > 0 && p.bound p.rounds.length + p.fin == p.n && p.grind ≤ 32 && 1 < p.k &&
  p.rounds.all fun r => 1 ≤ r.k && r.cap < r.D && r.D ≤ 27

/-- Bytes that round `i` of the opening adds to the proof. -/
def roundBytes (p : Plan) (i : Nat) : Nat :=
  let r := p.rounds[i]!
  2 * fe * r.k + (match p.rounds[i + 1]? with | some s => (32 <<< s.cap) + fe | none => fe <<< p.fin) + 8 +
    r.t * (p.rowBytes i + pathBytes r)

/-- Where the parts of the proof start, from its first byte. -/
def cellsAt (p : Plan) : Nat := (32 <<< (p.rounds[0]!).cap) + fe
def rowsAt (p : Plan) : Nat := p.cellsAt + 6 * fe * p.n + fe
def openAt (p : Plan) : Nat := p.rowsAt + 3 * fe * p.k + 5 * fe
def roundAt (p : Plan) (i : Nat) : Nat := p.openAt + ((List.range i).map p.roundBytes).sum
def bytes (p : Plan) : Nat := p.roundAt p.rounds.length + 2 * fe * p.fin

/-- What names the plan in the transcript, and what the prover reads. -/
def describe (p : Plan) : String :=
  s!"lastproof/v2 k {p.k} fin {p.fin} grind {p.grind}" ++
    String.join (p.rounds.map fun r => s!" round {r.k} {r.D} {r.t} {r.cap}")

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

/-- The plans, of `2^6`, `2^8`, `2^10` and `2^15` values. The check of a SolanaSquared batch over `GF(2^192)` has more than `2^15` products.
The first table of `plan15` is encoded at rate `2^-4` and the second at `2^-6`: the prover's time is the size of those two codes. The last
table has six variables: sending its 64 coefficients is cheaper to check than one more round of rows. -/
def plan6 : Plan := ⟨6, [⟨6, 17, 37, 6⟩, ⟨3, 18, 22, 5⟩, ⟨2, 17, 20, 5⟩], 6, 20⟩
def plan8 : Plan := ⟨8, [⟨6, 19, 37, 6⟩, ⟨4, 19, 22, 5⟩, ⟨3, 17, 20, 5⟩], 6, 20⟩
def plan10 : Plan := ⟨10, [⟨6, 20, 44, 6⟩, ⟨4, 20, 25, 5⟩, ⟨3, 18, 22, 5⟩, ⟨2, 17, 20, 5⟩], 6, 20⟩
def plan15 : Plan := ⟨15, [⟨6, 24, 55, 6⟩, ⟨4, 22, 37, 5⟩, ⟨4, 20, 28, 5⟩, ⟨3, 20, 20, 5⟩, ⟨3, 17, 20, 5⟩], 6, 20⟩

def plans : List Plan := [plan6, plan8, plan10, plan15]

/-- Every round of every plan errs with probability at most `2^-128`. -/
theorem plans_sound : plans.all Plan.sound = true := by decide +kernel

end SolanaLift.LastProof
