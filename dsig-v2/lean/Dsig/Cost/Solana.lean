import Dsig.Cost.Circuit

/-!
# What the Solana slab verifier costs: compute units and transactions

The on-chain verifier (`dsig-solana-wire` `slab.rs`, `dsig-solana-sbf` `program.rs`) runs in
cranks of at most `1.37M` compute units (the SDK's packing under the 1.4M limit) after the proof
is uploaded in 4,096-byte transactions of 3,805 payload bytes. Its cost has a circuit part, which
dominates, and an opening part:

* equality tables over the AND rows and the words: 857 CU an entry;
* wiring weights: about 4,270 CU per AND row (flat bucketed WPRG; a per-term price needs the key's
  term count), and 201 CU per AND row of constant rows;
* per proof: the weight fold 1.19M, ring switch with the opening's sum-check, final polynomial and
  grinding 1.97M, the outer and inner sum-checks and transcript 0.2M, the application 0.22M;
* the opening's queries: about 4,307 CU per query per tree (Merkle path and fiber fold);
* uploads: 3,805 bytes and about 760 CU a transaction.

`SolInputs.cu` is that sum; `SolInputs.txs` counts the uploads (the last also freezes and runs the
first crank), each phase packed at 1.37M CU, and the application. The prices are `solcost`'s
measurement of one run (run16, 2026-12-17: local Agave 4.5.0 with every feature active, the
default of `solana-test-validator`, not Devnet's feature set; Pool5 JoinSplit opcode 103, flat D12
key, 13,081 AND rows, 12,992 words; BaseFold at Everyday80, rate 1/8, 195 queries, 7 trees, 16
grinding bits, 32-byte Keccak digests; proof 258,377 B; 159 transactions, 90,564,307 CU), so the
run itself reproduces in-sample; a second circuit or opening is the test. The compute a program
consumes for the same work does not depend on the feature set here; what Devnet refuses (the
`sol_remaining_compute_units` syscall) is why cranks are counted by `meter` below.

`meter` holds the prices of the verifier's counted crank meter (`dsig-solana-wire` `meter.rs`
`METER`): a counted crank carries a compute budget, charges each unit of work its price before
running it, and stops when the next unit would pass the budget.
-/

namespace Dsig.Cost.Solana

/-- What the verifier's cost depends on. -/
structure SolInputs where
  andRows : Nat
  words : Nat
  queries : Nat
  trees : Nat
  proofBytes : Nat
  deriving Repr

/-- Compute-unit prices (per unit), `solcost` run16. -/
structure SolPrices where
  eqEntry : Nat := 857
  weightRow : Nat := 4270
  constRow : Nat := 201
  weightFold : Nat := 1190000
  opening : Nat := 1970000
  sumchecks : Nat := 200000
  application : Nat := 220000
  perQueryTree : Nat := 4307
  uploadTx : Nat := 760
  uploadPayload : Nat := 3805
  crank : Nat := 1370000

def run16 : SolPrices := {}

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def SolInputs.uploads (i : SolInputs) (p : SolPrices := run16) : Nat := ceilDiv i.proofBytes p.uploadPayload

/-- The phases, each its compute units. -/
def SolInputs.phases (i : SolInputs) (p : SolPrices := run16) : List Nat :=
  [ p.eqEntry * i.andRows,
    p.eqEntry * i.words,
    p.constRow * i.andRows,
    p.weightRow * i.andRows,
    p.weightFold,
    p.opening,
    p.perQueryTree * i.queries * i.trees ]

def SolInputs.cu (i : SolInputs) (p : SolPrices := run16) : Nat :=
  (i.phases p).sum + p.sumchecks + p.application + i.uploads p * p.uploadTx

/-- Uploads, then every phase packed into cranks, then the application. -/
def SolInputs.txs (i : SolInputs) (p : SolPrices := run16) : Nat :=
  i.uploads p + ((i.phases p).map fun c => ceilDiv c p.crank).sum + 1

def run16Inputs : SolInputs :=
  { andRows := 13081, words := 12992, queries := 195, trees := 7, proofBytes := 258377 }

/- In-sample: 90.34M CU against 90,564,307 measured (-0.25 percent); 138 transactions packed,
against 159 under today's looser crank schedule (51 weight cranks of 260 rows where 41 hold). -/
#guard run16Inputs.cu = 90340447
#guard run16Inputs.txs = 138

/-- The verifier's inputs for a circuit shape under an opening, at the opening's expected bytes
plus `overhead` bytes of the proof outside the opening (claims, sum-checks, the statement). -/
def SolInputs.of (s : Dsig.Cost.Circuit.Shape) (o : Dsig.Cost.Opening) (overhead : Nat) : SolInputs :=
  { andRows := s.rows, words := s.words, queries := o.row.queries, trees := o.stages,
    proofBytes := (o.expectedBytes 1).total.ceil.toUInt64.toNat + overhead }

/-- A candidate's costs on the objectives a chooser ranks by. -/
structure Costs where
  bytes : Nat
  proverPs : Nat
  verifierPs : Nat
  solanaCu : Nat
  solanaTxs : Nat
  deriving Repr

/-- Weights per unit of each objective (`0` leaves it out); `score` is the weighted sum. -/
structure Weights where
  perByte : Nat := 0
  perProverPs : Nat := 0
  perVerifierPs : Nat := 0
  perCu : Nat := 0
  perTx : Nat := 0

def Costs.score (c : Costs) (w : Weights) : Nat :=
  c.bytes * w.perByte + c.proverPs * w.perProverPs + c.verifierPs * w.perVerifierPs
    + c.solanaCu * w.perCu + c.solanaTxs * w.perTx

/-- The costs of a circuit under an opening, prover and verifier time from `prices`. -/
def costsOf (prices : Dsig.Cost.Circuit.Prices) (s : Dsig.Cost.Circuit.Shape) (o : Dsig.Cost.Opening)
    (overhead : Nat) : Costs :=
  let i := SolInputs.of s o overhead
  { bytes := i.proofBytes, proverPs := Dsig.Cost.Circuit.proverPs prices s,
    verifierPs := Dsig.Cost.Circuit.verifierPs prices s, solanaCu := i.cu, solanaTxs := i.txs }

/-- Compute-unit prices of the verifier's counted crank meter, in the order of `dsig-solana-wire`
`meter::MeterPrices`. `budget` is what a crank alone in its transaction passes; `crank` is charged
to every crank; each metered sub-step pays its start (`*Setup`) and then its units: an
equality-table parent (and a tiled table's tile factors), a chunk of 400 constant work units, a
weight row and each of its wiring terms (more per term on a factored word table: a banked key
with fewer flat terms than words, in every layout), a five-row Keccak chi cycle and the start of a run of
them, a folded shift bucket, an `SLIR` work unit of a template-row run (`slirUnit`) or of a static
block (`slirStatic`) and each later static block with the same constants it covers
(`slirMember`), a closing `SLIR` sub-step (`slirTail`); a rotation class (blocks with one
template the rotation kernel contracts together, `Dsig.Verifier.WordRowsShared`) pays its
sub-step's start, per template term and per reference once, per member block `rotMember` and
`rotStrip` for each instance of each 16-word strip sum (and each instance-table entry) it
computes, `rotScan` per later block its scan reads, `rotFill` when the template table changes and
`rotKernel` when the sub-step finds the rotation tables stale. An inner
tree pays its start and, per entry it opens, a fiber's fold and a hash per level of the tree's
height. The rest price whole sub-steps.

Calibrated on 2026-12-17 against each sub-step's consumed compute (the verifier's `meter-log`
feature logs both) on a local Agave 4.5.0 validator with Devnet's feature set, cranking the banked
D12 JoinSplit key (640,801 B) and the flat D12 JoinSplit key (2,820,996 B, whose rows include
Keccak chi cycles) with the opening of `4632b1d3b` (98 queries); each price is at or above every
measured sub-step it covers. `slirUnit` and `slirTail` (template-row runs and closing
steps, which those keys do not take) keep the `slbc.rs` estimate of about 350 CU a unit; `shout`
is not measured and equals the budget, so a `ShoutRead` step runs only as a crank's first unit.

`bfWfinal` is not that calibration's `800000` any more: since proof format 3 the step also weighs
the outer mask's coefficients (`slab.rs` `zk_mask_weights_f`: one 64-entry equality table and one
product a coefficient, where the inner mask alone was folded). On the six-row benchmark key in
LiteSVM the step went from 503,170 to 667,946 CU (131 more field products, about 1,260 CU each);
at the largest shapes (21 inner and 24 outer variables) it is at most 223 more products than
before, about 281,000 CU, so the price is the calibrated one plus that, rounded up. It has not been
measured again on the D12 keys. -/
structure MeterPrices where
  budget : Nat := 1250000
  crank : Nat := 6000
  eqSetup : Nat := 8000
  eqParent : Nat := 890
  eqTile : Nat := 110000
  constSetup : Nat := 15000
  constChunk : Nat := 29000
  weightSetup : Nat := 20000
  weightRow : Nat := 2600
  weightTerm : Nat := 220
  weightSparseTerm : Nat := 800
  chiCycle : Nat := 22000
  chiRun : Nat := 40000
  foldSetup : Nat := 85000
  foldOp : Nat := 24000
  slirSetup : Nat := 20000
  slirUnit : Nat := 350
  slirStatic : Nat := 125
  slirMember : Nat := 12000
  slirTail : Nat := 300000
  rotSetup : Nat := 80000
  rotTerm : Nat := 160
  rotRef : Nat := 2000
  rotStrip : Nat := 1000
  rotMember : Nat := 30000
  rotScan : Nat := 1500
  rotFill : Nat := 80000
  rotKernel : Nat := 280000
  outer : Nat := 200000
  shout : Nat := 1250000
  pubInner : Nat := 255000
  innerFinal : Nat := 90000
  ringSwitch : Nat := 480000
  bfSumcheck : Nat := 690000
  bfWfinal : Nat := 1100000
  tree0Leaves : Nat := 800000
  tree0Merkle : Nat := 590000
  finalCheck : Nat := 300000
  treeSetup : Nat := 15000
  treeFiber : Nat := 2450
  treeLevel : Nat := 300
  deriving Repr

def meter : MeterPrices := {}

/-- The transaction compute limit a crank is signed with. -/
def txLimit : Nat := 1400000

/-- The budget leaves at least a tenth of the limit for what the prices do not count. -/
example : meter.budget * 10 ≤ txLimit * 9 := by decide

/-- Every measured whole sub-step fits a crank's budget, so a crank that starts with it can also
continue into it. -/
example : [meter.outer, meter.pubInner, meter.innerFinal, meter.ringSwitch, meter.bfSumcheck,
    meter.bfWfinal, meter.tree0Leaves, meter.tree0Merkle, meter.finalCheck,
    -- the tallest inner tree of the Solana pool's opening: 98 queries, height 17
    meter.treeSetup + 98 * (meter.treeFiber + meter.treeLevel * 17)].all
    (fun p => meter.crank + p ≤ meter.budget) := by decide

def MeterPrices.line (m : MeterPrices) : String :=
  s!"solmeter budget={m.budget} crank={m.crank} eqSetup={m.eqSetup} eqParent={m.eqParent} " ++
  s!"eqTile={m.eqTile} constSetup={m.constSetup} constChunk={m.constChunk} " ++
  s!"weightSetup={m.weightSetup} weightRow={m.weightRow} weightTerm={m.weightTerm} " ++
  s!"weightSparseTerm={m.weightSparseTerm} " ++
  s!"chiCycle={m.chiCycle} chiRun={m.chiRun} foldSetup={m.foldSetup} foldOp={m.foldOp} " ++
  s!"slirSetup={m.slirSetup} slirUnit={m.slirUnit} slirStatic={m.slirStatic} slirMember={m.slirMember} slirTail={m.slirTail} " ++
  s!"rotSetup={m.rotSetup} rotTerm={m.rotTerm} rotRef={m.rotRef} rotStrip={m.rotStrip} " ++
  s!"rotMember={m.rotMember} rotScan={m.rotScan} " ++
  s!"rotFill={m.rotFill} rotKernel={m.rotKernel} " ++
  s!"outer={m.outer} shout={m.shout} pubInner={m.pubInner} innerFinal={m.innerFinal} " ++
  s!"ringSwitch={m.ringSwitch} bfSumcheck={m.bfSumcheck} bfWfinal={m.bfWfinal} " ++
  s!"tree0Leaves={m.tree0Leaves} tree0Merkle={m.tree0Merkle} finalCheck={m.finalCheck} " ++
  s!"treeSetup={m.treeSetup} treeFiber={m.treeFiber} treeLevel={m.treeLevel}"

/--
info: solmeter budget=1250000 crank=6000 eqSetup=8000 eqParent=890 eqTile=110000 constSetup=15000 constChunk=29000 weightSetup=20000 weightRow=2600 weightTerm=220 weightSparseTerm=800 chiCycle=22000 chiRun=40000 foldSetup=85000 foldOp=24000 slirSetup=20000 slirUnit=350 slirStatic=125 slirMember=12000 slirTail=300000 rotSetup=80000 rotTerm=160 rotRef=2000 rotStrip=1000 rotMember=30000 rotScan=1500 rotFill=80000 rotKernel=280000 outer=200000 shout=1250000 pubInner=255000 innerFinal=90000 ringSwitch=480000 bfSumcheck=690000 bfWfinal=1100000 tree0Leaves=800000 tree0Merkle=590000 finalCheck=300000 treeSetup=15000 treeFiber=2450 treeLevel=300
-/
#guard_msgs in
#eval IO.println meter.line

end Dsig.Cost.Solana
