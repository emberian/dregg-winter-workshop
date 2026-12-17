import Dsig.Compiler.SlabCall
import Dsig.ConcreteSecurity.HidingRows

/-!
# What a circuit costs to prove and to check, and the table it lands in

A slab circuit's prover commits every lane at a power-of-two stride of 64-bit words, so its cost is
a step function of the words and linear in rows, linear terms, links and multiplier rows. This
module states that cost from a small table of calibrated unit prices, each table naming its
calibration run, and the size class a circuit lands in under a plan:

* `Shape`: lanes of one template (one for a flat circuit), committed words, AND rows and linear
  terms per lane (the prover expands every row; the verifier reads a uniform block's or SIMD
  template's terms once), multiplier rows and links per lane. `Shape.ofCircuit` reads it off a
  `Dsig.Compiler.SlabCall.Circuit` (`Circuit.cost` counts the same words and rows).
* `stride words`: the least power of two at least `words`; `Shape.committedBits` is
  `64 * lanes * stride words`.
* `Prices`: picoseconds per unit; `proverPs` and `verifierPs` are the objectives a pass compares
  (`circuit-ir`'s elimination and packing choose by `proverPs`).
* `transparentClass bits` and `hidingClass target bits bank`: the table size a commitment of
  `bits` lands in, transparently (`2^n ≥ bits`) and under the hiding rows
  (`Dsig.ConcreteSecurity.HidingRows`: the first row, by size then try order, whose data words hold
  the bits and the mask bank).
-/

namespace Dsig.Cost.Circuit

open Dsig.Compiler.SlabCall Dsig.Compiler.SlabCircuit Dsig.ConcreteSecurity.BinPcsPlan

/-- The least power of two at least `n` (`1` for `n = 0`). -/
def stride (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

theorem le_stride (n : Nat) : n ≤ stride n := by
  unfold stride
  split
  · omega
  · have h := Nat.lt_log2_self (n := n - 1)
    omega

/-- A circuit's cost drivers. -/
structure Shape where
  lanes : Nat := 1
  words : Nat
  rows : Nat
  terms : Nat
  verifierTerms : Nat
  mulRows : Nat := 0
  /-- Words a lane gives its links (committed in the lane's stride). -/
  linkWords : Nat := 0
  /-- Linked word ports a lane, and links a lane. -/
  linkPorts : Nat := 0
  links : Nat := 0
  deriving Repr, DecidableEq

/-- The words a lane commits: its own and its link words. -/
def Shape.laneWords (s : Shape) : Nat := s.words + s.linkWords

def Shape.committedBits (s : Shape) : Nat := 64 * s.lanes * stride s.laneWords

/-- Linear terms of a row: its three operands' terms. -/
def rowTerms (r : SlabAndRow) : Nat := r.a.terms.length + r.b.terms.length + r.c.terms.length

/-- The shape of a flat slab circuit with its uniform blocks: every block instance's rows and terms
for the prover, each block's template terms once for the verifier. -/
def Shape.ofCircuit (c : Circuit) : Shape :=
  let flat := (c.base.andRows.map rowTerms).sum
  let blockTerms := (c.base.blocks.map fun b => b.count * (b.templateAndRows.map rowTerms).sum).sum
  let blockTemplate := (c.base.blocks.map fun b => (b.templateAndRows.map rowTerms).sum).sum
  { words := c.cost.words, rows := c.cost.andRows, terms := flat + blockTerms,
    verifierTerms := flat + blockTemplate, mulRows := c.cost.mulRows }

/-- Unit prices in picoseconds, with the run that calibrated them. -/
structure Prices where
  commitPerStrideWord : Nat
  openPerStrideWord : Nat
  perRow : Nat
  perTerm : Nat
  perLink : Nat
  perLinkPort : Nat
  perMulRow : Nat
  verifierPerTerm : Nat
  calibration : String

/-- `circuit-ir`'s lane-form measurement and `intmul`'s, 2026-12-17, one persvati Zen 5 core at
4.0 GHz, SIMD lanes of one template (slope from 4,096 to 65,536 lanes), `dsig-slab` at
`56392896f` (`panzk-zkvm` tests `checked_lanes.rs`, `word_and_terms.rs`): commitment 0.133 µs
and opening 0.28 µs per stride word per lane, the stride counting link words; 0.40 µs per
word-AND row with its terms (0.32 µs a row and about 14 ns a linear term); a link about 0.3 µs
plus 0.02 µs per linked word port; the verifier 37 ns per linear term it reads; a 64×64
multiplier row 23 µs in the hiding mode (`intmul`, same core). -/
def circuitIr : Prices :=
  { commitPerStrideWord := 133000, openPerStrideWord := 280000, perRow := 320000,
    perTerm := 14000, perLink := 300000, perLinkPort := 20000, perMulRow := 23000000,
    verifierPerTerm := 37000,
    calibration := "persvati Zen 5 4.0 GHz, one core, dsig-slab 56392896f (circuit-ir, intmul, 2026-12-17)" }

/-- The prover's time: per lane, the stride's commitment and opening, the rows, the terms, the
links and the multiplier rows. -/
def proverPs (p : Prices) (s : Shape) : Nat :=
  s.lanes * (stride s.laneWords * (p.commitPerStrideWord + p.openPerStrideWord)
    + s.rows * p.perRow + s.terms * p.perTerm + s.links * p.perLink + s.linkPorts * p.perLinkPort
    + s.mulRows * p.perMulRow)

/-- The verifier's circuit-side time: the terms it reads. -/
def verifierPs (p : Prices) (s : Shape) : Nat := s.verifierTerms * p.verifierPerTerm

/-- Words a value of `bits` bits needs alone, and packed `64 / bits` to a word. -/
def packedWords (values bits : Nat) : Nat :=
  if bits = 0 then 0 else (values + 64 / bits - 1) / (64 / bits)

/-- The transparent table a commitment of `bits` bits lands in: the least `n` with `2^n ≥ bits`. -/
def transparentClass (bits : Nat) : Nat := Nat.log2 (stride bits)

/-- The hiding row a commitment of `bits` data bits and a mask bank of `bank` words lands in: the
first row of `hidingRows` (by size, then try order) at `target` whose data words hold both. -/
def hidingClass (target : Target) (bits bank : Nat) : Option Row :=
  hidingRows.find? fun r =>
    r.target == target &&
      decide (bits + 64 * bank ≤ 64 * (Dsig.Cost.HidingPlan.dataWords ⟨⟨r, .merged, .full⟩, 16⟩))

/-! ## A multiplier instance's fixed cost

`intmul` (bus, 2026-12-17, protocol v3 at `dfb9b4c09`, `IntMulCo::hidden_shape` in
`crates/dsig-slab/src/intmul.rs`): one `IntMulCo` instance over `2^n` rows of `G` row groups and
`K` products sends `S` padded field elements and checks `P` products of hidden values, whatever
the row count; each of its `S + 3 P` bank slots is 320 committed bits and 40 proof bytes, and each
of the `LB` bits of the `b` operands is a public column of 40 bytes. -/

/-- `⌈log2 x⌉`, at least one. -/
def clog (x : Nat) : Nat := max 1 (Nat.log2 (stride x))

/-- `B(n, D) = Σ_{l < max D} (3 (n + l) + 2 #{d ∈ D : d > l})`. -/
def treeSends (n : Nat) (depths : List Nat) : Nat :=
  ((List.range (depths.foldl max 0)).map fun l => 3 * (n + l) + 2 * (depths.filter (· > l)).length).sum

/-- One multiplier instance: `n` row variables, `m` segment word variables, and per group the
`b`-operand bits and result bits, per product the `a`-operand bits. -/
structure MulInstance where
  n : Nat
  m : Nat
  groups : List (Nat × Nat)
  products : List Nat
  deriving Repr

namespace MulInstance

def lb (i : MulInstance) : Nat := (i.groups.map (·.1)).sum
def kbs (i : MulInstance) : List Nat := i.groups.map fun g => clog g.1
def kcs (i : MulInstance) : List Nat := i.groups.map fun g => clog g.2
def kas (i : MulInstance) : List Nat := i.products.map clog
def mm (i : MulInstance) : Nat := clog (5 * i.lb)

/-- Padded sends. -/
def sends (i : MulInstance) : Nat :=
  i.groups.length + treeSends i.n (i.kbs ++ i.kcs) + 1 + 3 * i.n + 2 * i.products.length
    + treeSends i.n i.kas + 12 + 1 + 2 * i.m + 1 + 2 * i.mm + 1

/-- Products of hidden values. -/
def hiddenProducts (i : MulInstance) : Nat :=
  i.kbs.sum + i.kcs.sum + i.kas.sum + i.products.length

def bankSlots (i : MulInstance) : Nat := i.sends + 3 * i.hiddenProducts

/-- Proof bytes of the instance: its bank slots and its public columns. -/
def proofBytes (i : MulInstance) : Nat := 40 * (i.bankSlots + i.lb)

/-- Committed bits beyond the rows' words: the bank slots and the mask segment. -/
def committedBits (i : MulInstance) : Nat := 320 * i.bankSlots + 2 ^ (i.mm + 6)

end MulInstance

/-- A 64×64 instance (`MulShape::WORD`): one group of 64 `b` bits and 128 result bits. -/
def mulWord (n m : Nat) : MulInstance := ⟨n, m, [(64, 128)], [64]⟩

-- `intmul`: 20 products of hidden values for 64×64 (`6 + 6 + 7 + 1`).
#guard (mulWord 10 12).hiddenProducts = 20

/-! ## Against a measured lane

`svmexec` (2026-12-17, 293619c36): 65,536 lanes of one lifted sBPF path, 180 words and 131 rows a
lane, one link of 83 word ports, 151 µs per lane on one core: commitment 32, rows 46, links 11,
opening 62. `circuit-ir`'s prices, measured on other circuits, predict commitment 34.0, opening
71.7, rows 41.9 plus the terms (not reported; at 14 ns each, 300 terms would be 4.2) and the link
2.0: 149.6 µs before the terms. The links' 11 µs is the older link prover's (9 to 11 µs for 83
ports, against 1.7 µs for 28 ports now). -/

def svmexecLane : Shape :=
  { words := 180, rows := 131, terms := 0, verifierTerms := 0, links := 1, linkPorts := 83 }

#guard stride 180 = 256
#guard proverPs circuitIr svmexecLane = 149608000

-- Units: every price is picoseconds. `evmlift`'s block of 33.1M verifier terms reads in 1.22 s at
-- 37 ns a term (the price once stood at 37 ps, a thousandfold slip `evmlift` found).
#guard verifierPs circuitIr { words := 0, rows := 0, terms := 0, verifierTerms := 33100000 } / 10 ^ 9 = 1224

end Dsig.Cost.Circuit
