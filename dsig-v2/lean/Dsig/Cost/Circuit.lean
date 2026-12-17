import Dsig.Compiler.SlabCall
import Dsig.ConcreteSecurity.HidingRows
import Dsig.Cost.Timing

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

/-- Unit prices in picoseconds, with the runs that calibrated them. The table's opening is not a
price per stride word: it is `Dsig.Cost.Timing.openPs` of the whole committed table (measured at
`2^24 .. 2^30` bits), plus `openPerLane` for each lane's claims; a link adds the link prover per
lane and port and `linkOpenPercent` percent more table opening (its claims on the whole table). -/
structure Prices where
  commitPerStrideWord : Nat
  /-- The rate the table's opening is priced at (`Timing.openPs`). -/
  openRate : Nat
  openPerLane : Nat
  perRow : Nat
  perTerm : Nat
  perLinkLane : Nat
  perLinkPort : Nat
  linkOpenPercent : Nat
  perMulRow : Nat
  verifierPerTerm : Nat
  verifierPerLink : Nat
  verifierPerLinkPort : Nat
  calibration : String

/-- Calibration, one persvati Zen 5 core at 4.0 GHz:
* commitment 0.133 µs per stride word per lane, the stride counting link words (`circuit-ir`,
  `dsig-slab` `56392896f`; held on escrow at 4,096 lanes: 1,124 / 574 µs a lane measured against
  1,090 / 545 for the slab and eliminated forms);
* the table's opening by `Timing.openPs` at rate `1/8`, plus 3 µs a lane. Fitted against
  `circuit-ir`'s slab openings taken before the first stage's change (`ca708129f`), with the
  opening fit of that time: TransferChecked's eliminated form (stride `2^7`, 4,096 lanes, 102.1 ms;
  model then 97.6), its lane form (stride `2^5`, 65,536 lanes, 508.8 ms; 537.5), escrow (`2^30`
  bits, 2.86 s; 2.74) and the slab form (`2^31` bits, 4.91 s; 5.46). At `Timing.runHead`'s opening
  the same tables predict 67.9 ms, 364 ms, 1.07 s and 2.03 s: the slab openings at the current
  first stage are not measured yet. The price per stride word this replaces fell with the stride
  (0.28 µs at `2^5`, 0.17 at `2^12`, 0.125 at `2^13`) because the table's opening is a function of
  the whole table;
* 0.32 µs a word-AND row and 14 ns a linear term (`circuit-ir`; escrow measures 0.87x / 0.79x of
  these);
* a link (`circuit-ir`'s bench at fixed stride `2^7`, 4,096 lanes, 0 / 4 / 28 / 83 ports): 3.2 µs a
  lane of link prover, 0.07 µs a port a lane, and the link's claims add 30% (stride `2^7`) to 51%
  (escrow, stride `2^13`) to the table's opening, priced at 35%; the verifier 0.6 ms a link plus
  4.3 µs a port; the link proof 11,640 bytes at any port count;
* a 64×64 multiplier row 17.2 µs (`intmul`, protocol v3, `dfb9b4c09`);
* the verifier 37 ns per linear term it reads. -/
def circuitIr : Prices :=
  { commitPerStrideWord := 133000, openRate := 3, openPerLane := 3000000, perRow := 320000,
    perTerm := 14000, perLinkLane := 3200000, perLinkPort := 70000, linkOpenPercent := 35,
    perMulRow := 17200000, verifierPerTerm := 37000, verifierPerLink := 600000000,
    verifierPerLinkPort := 4300000,
    calibration := "persvati Zen 5 4.0 GHz, one core: circuit-ir (dsig-slab 56392896f, link bench 2026-12-17), Timing.run20261217, intmul dfb9b4c09" }

/-- The link proof's bytes, at any port count (`circuit-ir`). -/
def linkProofBytes : Nat := 11640

/-- The table's `log2` size: the committed bits rounded up to a power of two. -/
def Shape.tableVars (s : Shape) : Nat := Nat.log2 (stride s.committedBits)

/-- The opening of the whole committed table, without links. -/
def tableOpenPs (p : Prices) (s : Shape) : Nat :=
  Timing.openPs s.tableVars p.openRate 0 + s.lanes * p.openPerLane

/-- The prover's time: per lane, the stride's commitment, the rows, the terms and the multiplier
rows; the table's opening; and, when the lanes are linked, the link prover and the link's share of
the opening. -/
def proverPs (p : Prices) (s : Shape) : Nat :=
  let opening := tableOpenPs p s
  s.lanes * (stride s.laneWords * p.commitPerStrideWord + s.rows * p.perRow + s.terms * p.perTerm
      + s.mulRows * p.perMulRow)
    + opening
    + (if s.links = 0 then 0
       else opening * p.linkOpenPercent / 100
         + s.lanes * (s.links * p.perLinkLane + s.linkPorts * p.perLinkPort))

/-- The verifier's circuit-side time: the terms it reads and the links' checks. -/
def verifierPs (p : Prices) (s : Shape) : Nat :=
  s.verifierTerms * p.verifierPerTerm + s.links * p.verifierPerLink + s.linkPorts * p.verifierPerLinkPort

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

/-! ## Against measured lanes

`svmexec` (2026-12-17, 293619c36): 65,536 lanes of one lifted sBPF path, 180 words and 131 rows a
lane, one link of 83 word ports, 151 µs a lane on one core: commitment 32, rows 46, links 11,
opening 62 (an older link prover and opening). The prices predict 34.0 commitment, 41.9 rows, 19.1
opening (at `Timing.runHead`'s opening) and 15.7 link: 110.8 µs a lane before the terms (not
reported).

`circuit-ir`'s escrow, eliminated form, 4,096 lanes of 3,665 rows and stride `2^12` (no links): the
commitment 2.32 s and the opening 2.86 s measured before `ca708129f`; 2.23 s and 1.07 s here
(`tableOpenPs`, at the current opening). -/

def svmexecLane : Shape :=
  { lanes := 65536, words := 180, rows := 131, terms := 0, verifierTerms := 0, links := 1,
    linkPorts := 83 }

#guard stride 180 = 256
#guard svmexecLane.tableVars = 30
#guard proverPs circuitIr svmexecLane / svmexecLane.lanes / 100000 = 1107

def escrowElim : Shape := { lanes := 4096, words := 3752, rows := 0, terms := 0, verifierTerms := 0 }

#guard escrowElim.tableVars = 30
#guard tableOpenPs circuitIr escrowElim / 10 ^ 10 = 106

-- Units: every price is picoseconds. `evmlift`'s block of 33.1M verifier terms reads in 1.22 s at
-- 37 ns a term (the price once stood at 37 ps, a thousandfold slip `evmlift` found).
#guard verifierPs circuitIr { words := 0, rows := 0, terms := 0, verifierTerms := 33100000 } / 10 ^ 9 = 1224

end Dsig.Cost.Circuit
