-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Cost.OpeningGas

/-!
# The ExitP opening's gas as a formula in its query counts

For the (5, 4) opening over 2^14-word shares (`OpeningGas.exitAt n0 n1 bits0 bits1`), each
module's gas is a sum of loop counts, read off the programs (`P3NativeFold.exitAt`,
`P3ExitConstraints.progAt`, `P3ExitTranscript.profileAt`, `P3ExitPCS.profileAt`), times the gas
of one iteration, read off Jaune runs, plus the EVM's memory charge where the memory grows with
the layout. The per-iteration constants were solved exactly from some runs; every `#guard` below
compares a formula with a Jaune-measured value that `opening-gas exitp n0 n1 bits0 bits1 seed`
prints (each formula has more checked points than constants), and `opening-gas` checks the
formulas again on every ExitP run it makes.

* fold: `192,803 + 24,380 n0 + 26,148 n1`; one first-tree query is 31 products of a 32-symbol base
  row plus its combine and its 10 selector planes; one final-tree query 15 products of a
  16-symbol extension row plus 6 planes. Data-independent.
* constraints: `366,475 + 11,479 n0 + 17,531 n1`; a first-tree query is five paired selector
  products and two batched sums; a final-tree query is one STIR evaluation of the 64-coefficient
  polynomial. Data-independent.
* ring: `217,059` (short entry, inside the transcript's row) `+ 1,587,936` (full entry); no
  query count enters it.
* transcript (own gas, without the ring): `13,301 + 63 hashes + 12 raw + 216 draws + 24 positions
  + 6 shifted + 6 offset + 43 grinding`, the counts of `P3ExitTranscript.squeeze` and `positions`
  (`transcriptCounts`).
* PCS (own gas): `12,780 + 54 n0 + 78 n1 + 3 (⌈4 n0/32⌉ + ⌈4 n1/32⌉ + ⌈(672 + 4 (n0 + n1))/32⌉)
  + 3 K + mem W`, `K` the sibling digests, `W` the words below the end of the Merkle frame
  (`0x1000` plus the frame), `mem w = 3 w + ⌊w²/512⌋`.
* Merkle (`merkle`): `3,939 + 913 n0 + 949 n1 + 91 steps + 349 K + mem W`, with the counts of the
  kernel's loops on the indices it is given (`OpeningGas.treeCounts`): `steps` the entries the
  sorted insertion passes over (each also moved by `MCOPY`), `K` the parents that read a sibling
  digest (a parent count adds nothing: it is the leaves plus `K` less one per tree), and `W` the
  words up to one past the largest frontier (the last parent of a level reads the word after
  it). A leaf is 913 or 949 gas with its row and salt copy and Keccak; repeated indices did not
  occur in these draws.

`Everyday80` (the last section) is the query count the workshop's envelopes ask of the query
terms alone, and the terms no query count or query grinding moves.
-/

namespace Dreggference.Evm.Cost.OpeningFormula
open Dreggference.Evm.Cost.OpeningGas

/-- The EVM's memory charge for `w` words. -/
def mem (w : Nat) : Nat := 3 * w + w * w / 512

def words (bytes : Nat) : Nat := (bytes + 31) / 32

def fold (n0 n1 : Nat) : Nat := 192803 + 24380 * n0 + 26148 * n1

def constraints (n0 n1 : Nat) : Nat := 366475 + 11479 * n0 + 17531 * n1

def ringShort : Nat := 217059
def ringFull : Nat := 1587936

/-- Counts of one query phase of `P3ExitTranscript`: hashes of its squeeze, hashes whose bytes
go to the sample area, hashes that deliver draw bytes, positions, positions read from a shifted
u64 slot, positions offset into a stratum, and whether it grinds. -/
def phaseCounts (count height draws bits : Nat) : List Nat :=
  let first := if bits = 0 then 0 else 1
  let skip := 8 * (first + count)
  let hashes := (skip + 24 * draws + 31) / 32
  let rounds := List.range hashes
  let raw := (rounds.filter fun i => 32 * i < skip).length
  let delivered := (rounds.filter fun i =>
    let dropped := skip - 32 * i
    let copied := 32 * i - skip
    dropped < 32 && 0 < min (32 - dropped) (24 * draws - copied)).length
  let strata := (strata count height).zipIdx
  let shifted := (strata.filter fun (_, k) => (first + k) % 4 != 0).length
  let offset := (strata.filter fun ((_, j), _) => j != 0).length
  [hashes, raw, delivered, count, shifted, offset, if bits = 0 then 0 else 1]

def transcriptCounts (n0 n1 bits0 bits1 : Nat) : List Nat :=
  (phaseCounts n0 18 1 bits0).zipWith (· + ·) (phaseCounts n1 17 0 bits1)

def transcriptOwn (n0 n1 bits0 bits1 : Nat) : Nat :=
  13301 + ((transcriptCounts n0 n1 bits0 bits1).zipWith (· * ·) [63, 12, 216, 24, 6, 6, 43]).sum

def transcript (n0 n1 bits0 bits1 : Nat) : Nat := transcriptOwn n0 n1 bits0 bits1 + ringShort

/-- The Merkle frame the PCS assembles: two roots, the rows, salts and indices. -/
def merkleFrame (n0 n1 : Nat) : Nat := (32 + 256 * n0 + 68 * n0) + (32 + 384 * n1 + 68 * n1)

def pcsOwn (n0 n1 siblings : Nat) : Nat :=
  12780 + 54 * n0 + 78 * n1 + 3 * (words (4 * n0) + words (4 * n1) + words (672 + 4 * (n0 + n1)))
    + 3 * siblings + mem (words (0x1000 + merkleFrame n0 n1 + 32 * siblings))

/-- The PCS's row in `osaka.json`: its own gas and its five modules'. -/
def pcs (n0 n1 bits0 bits1 siblings merkle : Nat) : Nat :=
  pcsOwn n0 n1 siblings + transcript n0 n1 bits0 bits1 + ringFull + merkle + fold n0 n1 +
    constraints n0 n1

/-- The PCS's calldata: header, rows, salts, siblings and the 352-byte request. -/
def pcsCalldata (n0 n1 siblings : Nat) : Nat := 8072 + 256 * n0 + 384 * n1 + 64 * (n0 + n1) + 32 * siblings + 352

-- Jaune runs (`opening-gas exitp n0 n1 bits0 bits1 seed`): fold, constraints, transcript.
#guard [(23, 17), (24, 18), (27, 20), (30, 22), (41, 27), (42, 28), (43, 29)].map (fun (a, b) => fold a b) ==
  [1198059, 1248587, 1374023, 1499459, 1898379, 1948907, 1999435]
#guard [(23, 17), (24, 18), (27, 20), (30, 22), (41, 27), (42, 28), (43, 29)].map (fun (a, b) => constraints a b) ==
  [928519, 957529, 1027028, 1096527, 1310451, 1339461, 1368471]
#guard [(23, 17, 15, 13), (24, 18, 12, 12), (27, 20, 0, 0), (30, 22, 15, 13), (41, 27, 20, 20), (42, 28, 15, 13),
    (43, 29, 0, 0)].map (fun (a, b, c, d) => transcript a b c d) ==
  [232900, 232990, 233339, 233749, 234601, 234748, 234710]
-- The PCS's own gas at (queries, siblings), two index draws at three layouts.
#guard [(23, 17, 517), (23, 17, 518), (23, 17, 516), (24, 18, 543), (24, 18, 544), (27, 20, 593), (27, 20, 594),
    (30, 22, 647), (41, 27, 824), (42, 28, 843), (42, 28, 846), (43, 29, 859)].map (fun (a, b, k) => pcsOwn a b k) ==
  [22805, 22815, 22794, 23399, 23409, 24711, 24722, 26122, 30933, 31549, 31588, 32132]
-- Inclusive, with the measured Merkle gas of the same run.
#guard pcs 23 17 15 13 517 228049 = 4198268 ∧ pcs 42 28 15 13 846 390718 = 5533358
#guard pcsCalldata 23 17 517 = 39944 ∧ pcsCalldata 42 28 843 = 61384

/-- The Merkle kernel at `n0` and `n1` rows on one draw of indices, from its loop counts. -/
def merkle (n0 n1 : Nat) (cs : List TreeCounts) : Nat :=
  let steps := (cs.map (·.steps)).sum
  let siblings := (cs.map (·.siblings)).sum
  let front := (cs.map (·.frontier)).foldl max 0
  3939 + 913 * n0 + 949 * n1 + 91 * steps + 349 * siblings + mem (words (0x800 + 64 * front + 32))

/-- The formula on the indices `Merkle.gas` draws at `seed` (`Merkle.calldata`). -/
def merkleAt (n0 n1 : Nat) (seed : UInt64) : Nat := merkle n0 n1 ((exitMerkleAt n0 n1).counts seed)

-- `opening-gas merkle 2048 18,n0,256 17,n1,384`, seeds 1 to 16 (the Merkle kernel alone, roots
-- computed by the kernel, no check forced).
#guard (List.range 16).map (fun i => merkleAt 23 17 (i + 1).toUInt64) ==
  [230340, 227700, 228747, 228777, 228504, 226319, 229278, 229551, 229733, 226683, 230158, 232494, 229324,
    230629, 229293, 225955]
#guard (List.range 16).map (fun i => merkleAt 27 20 (i + 1).toUInt64) ==
  [268107, 269927, 265436, 264708, 268031, 265876, 270397, 269867, 266817, 265937, 268379, 269669, 262235,
    268076, 262705, 268455]
#guard (List.range 16).map (fun i => merkleAt 42 28 (i + 1).toUInt64) ==
  [387062, 389550, 386273, 388184, 386941, 386302, 385059, 388655, 395528, 391431, 391112, 387684, 388700,
    391447, 386182, 386545]

/-! ## Everyday80 under the workshop's envelopes

`dsig-binfield::accounting` states `Everyday80` as 104 classical ROM bits at `2^64` queries
(`t eps + 4 t^2 / 2^256`) and 80 `[CDHZ25]` QROM bits at `2^40` queries
(`1.016071 (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^256)`), with grinding credited in full
classically and by half against the quantum adversary (`hiding_meets`). Both bound a
round-by-round error `eps`; no Lean or Rust accounting in the workshop states the round-by-round
error of this opening (Plonky3's binary WHIR, Johnson regime, Poly192). The closest stated
accounting is Plonky3 0d80373's own (`p3-security`, `JohnsonBound`, the terms
`p3-whir::pcs::security::prescribed_security` sums): per query at log inverse rate `R`,
`R/2 - log2(21/20)` bits; the line proximity gap (`[DKT26]` Theorem 5.12 at `m = 10`, less the
one-bit reserve), out-of-domain and fold-sumcheck terms over the 191-bit field. Read as
round-by-round terms under the workshop envelopes, these are the numbers below; that reading is
the assumption, labelled as such. -/

/-- The largest round-by-round error, in bits, the QROM envelope at `2^logT` queries and `k`
challenge rounds allows for `target` bits with `digest`-bit digests. -/
def qromNeed (target logT k digest : Nat) : Float :=
  let t := (2 : Float) ^ logT.toFloat
  let room := (2 : Float) ^ (-(target.toFloat)) / 1.016071 - 6380 * t ^ 3 / (2 : Float) ^ digest.toFloat
  0 - Float.log2 (room / (320 * (t + k.toFloat + 1) * (t + k.toFloat)))

/-- The same for the classical envelope at `2^64` queries. -/
def classicalNeed (target digest : Nat) : Float :=
  let t := (2 : Float) ^ 64
  0 - Float.log2 (((2 : Float) ^ (-(target.toFloat)) - 4 * t ^ 2 / (2 : Float) ^ digest.toFloat) / t)

/-- Bits per query at log inverse rate `R` in the Johnson regime (`η = √ρ/20`). -/
def perQuery (R : Nat) : Float := R.toFloat / 2 - Float.log2 (21 / 20)

/-- The least queries whose term meets `Everyday80` with `pow` grinding bits on that phase. -/
def everyday80Queries (R pow : Nat) : Nat :=
  let q := (qromNeed 80 40 0 256 - (pow / 2).toFloat) / perQuery R
  let c := (classicalNeed 104 256 - pow.toFloat) / perQuery R
  (max q c).ceil.toUInt64.toNat

/-- `[DKT26]` line proximity-gap bits of a fold on `2^(vars+R)` points over a 191-bit field, at
`m = 10`, less Plonky3's one-bit reserve. -/
def proxGap (vars R : Nat) : Float :=
  let logRhoMinus := Float.log2 (1 - (2 : Float) ^ (-(vars.toFloat))) - R.toFloat
  191 - (3 + (vars + R).toFloat + 3 * Float.log2 10.5 - Float.log2 3 - logRhoMinus) - 1

/-- Johnson list size bits at `η = √ρ/20`: `log2 (1 / (2 η √ρ)) = R + log2 10`. -/
def listBits (R : Nat) : Float := R.toFloat + Float.log2 10

/-- Out-of-domain bits of `s` samples of a `2^vars`-degree code. -/
def oodBits (vars R s : Nat) : Float := (191 * s).toFloat + 1 - (2 * listBits R + (vars * s).toFloat)

-- What `Everyday80` asks of a round-by-round term (k = 0): 168.35 (QROM) and 168.00 (classical).
#guard (qromNeed 80 40 0 256 - 168.345).abs < 0.01 ∧ (classicalNeed 104 256 - 168.0).abs < 0.01
-- ExitP (5, 4): first phase at rate 8, final phase at rate 12. With the deployed 15 and 13
-- grinding bits: 42 and 28 queries; with 20 and 20: 41 and 27; with none: 43 and 29.
#guard [everyday80Queries 8 15, everyday80Queries 12 13] == [42, 28]
#guard [everyday80Queries 8 20, everyday80Queries 12 20] == [41, 27]
#guard [everyday80Queries 8 0, everyday80Queries 12 0] == [43, 29]
-- S03 (4 / 2 / 4, no grinding): phases at rates 8, 11 and 14: 43, 32 and 25 queries.
#guard [everyday80Queries 8 0, everyday80Queries 11 0, everyday80Queries 14 0] == [43, 32, 25]
-- No query count moves these: ExitP's first fold gap (21 variables, rate 8) is 141.4 bits, the
-- second round's (16 variables, rate 12) 138.4, and one out-of-domain sample 148.4; S03's first
-- fold gap (23 variables) 139.4. Each is below the 168.35 bits Everyday80 asks.
#guard (proxGap 21 8 - 141.41).abs < 0.01 ∧ (proxGap 16 12 - 138.41).abs < 0.01 ∧ (proxGap 23 8 - 139.41).abs < 0.01
#guard (oodBits 21 8 1 - 148.36).abs < 0.01 ∧ oodBits 21 8 2 > 168.35
#guard proxGap 21 8 < qromNeed 80 40 0 256 ∧ proxGap 23 8 < qromNeed 80 40 0 256

/-! ### At a wider challenge field

The proximity-gap and out-of-domain terms grow one bit per bit of the challenge field; the query
terms do not depend on it. `wider` is the field's width beyond Poly192's. With rounds as the
formulas above read them (ExitP: 21 variables at rate 8, then 16 at rate 12; S03: 23, 19 and 15
variables at rates 8, 11 and 14, folding 4), the gap term is `186.4 - vars - 2 R` at Poly192, so
the worst round is the last one, and `leastWider` is how many more field bits every round needs
to meet `Everyday80`: 30 for ExitP and 33 for S03. A 256-bit challenge field (four `GF(2^64)`
limbs) clears both by 31 or more bits, with one out-of-domain sample. -/

def proxGapWider (wider vars R : Nat) : Float := proxGap vars R + wider.toFloat
def oodBitsWider (wider vars R s : Nat) : Float := oodBits vars R s + (wider * s).toFloat

def exitRounds : List (Nat × Nat) := [(21, 8), (16, 12)]
def s03Rounds : List (Nat × Nat) := [(23, 8), (19, 11), (15, 14)]

/-- The least extra field bits at which every round's gap term meets `Everyday80` (QROM, the
larger ask). -/
def leastWider (rounds : List (Nat × Nat)) : Nat :=
  ((List.range 129).find? fun w => rounds.all fun (v, R) => proxGapWider w v R ≥ qromNeed 80 40 0 256).getD 129

#guard leastWider exitRounds = 30 ∧ leastWider s03Rounds = 33
#guard (exitRounds ++ s03Rounds).all fun (v, R) => proxGapWider 64 v R ≥ qromNeed 80 40 0 256 + 31
#guard oodBitsWider 64 21 8 1 > 168.35 ∧ oodBitsWider 64 23 8 1 > 168.35

end Dreggference.Evm.Cost.OpeningFormula
