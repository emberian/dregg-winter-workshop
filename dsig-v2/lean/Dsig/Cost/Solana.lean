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
measurement of one run (run16, 2026-12-17: local Agave 4.5.0, Devnet feature set, Pool5 JoinSplit
opcode 103, flat D12 key, 13,081 AND rows, 12,992 words; BaseFold at Everyday80, rate 1/8, 195
queries, 7 trees, 16 grinding bits, 32-byte Keccak digests; proof 258,377 B; 159 transactions,
90,564,307 CU), so the run itself reproduces in-sample; a second circuit or opening is the test.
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

end Dsig.Cost.Solana
