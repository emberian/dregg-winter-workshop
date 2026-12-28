-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningAccepted
import Dsig.Tooth

/-!
# The verifier's value semantics with a byte hash parameter

The same function supplies transcript draws, proof of work and both Merkle
trees. The program still supplies its plan, instruction stream and circuit name.
Specialization lemmas check the definitions against the existing SHA-256
semantics. This file concerns the value interpreter, before machine refinement.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open Dsig.LastProof (CoinsH SentH combine valuesH)
open PanZk.Zkvm.LastProofSteps (pubOf)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

abbrev ByteHash := List UInt8 → List UInt8

def shaNH (H : ByteHash) : Nat → List UInt8 → List UInt8
  | 0, d => d
  | n + 1, d => shaNH H n (H d)

def placeOfH (H : ByteHash) (p : Plan) (i : Nat) (M : Bytes) (q : Nat) : Nat := w32 (shaNH H (q / 8 + 1) (digestAt M)) (4 * (q % 8)) % 2 ^ (p.rounds[i]!).D

def keyOfH (H : ByteHash) (p : Plan) (i at_ : Nat) (M : Bytes) (q : Nat) : Nat := placeOfH H p i M (numOf at_ M q) * 256 + numOf at_ M q + 1

def node2H (H : ByteHash) (x y : List UInt8) : List UInt8 := H (x ++ y)

def leafOfH (H : ByteHash) (p : Plan) (i at_ : Nat) (M : Bytes) (fixed : Bool) (twoTrees : Bool) (q : Nat) : List UInt8 :=
  let row := rowBytesOf p i at_ M q
  if !twoTrees then H row
  else if fixed then H ((row.drop 108).take 20 ++ (row.drop 236).take 20)
  else H (row.take 108 ++ (row.drop 128).take 108)

def rowsOfH (H : ByteHash) (p : Plan) (i at_ : Nat) (M : Bytes) (fixed twoTrees : Bool) : List (Nat × List UInt8 × List (List UInt8)) :=
  let r := p.rounds[i]!
  (List.range r.t).map fun q =>
    (placeOfH H p i M (numOf at_ M q), leafOfH H p i at_ M fixed twoTrees q,
      if fixed then chunks M (rowAt p i at_ q + p.rowBytes i + 32 * Plan.own r) p.ownFixed
      else chunks M (rowAt p i at_ q + p.rowBytes i) (Plan.own r))

def MerkleAtH (H : ByteHash) (p : Plan) (i cap at_ : Nat) (second : Option Second) (V : Bytes) (u : Nat × Nat) : Prop :=
  let r := p.rounds[i]!
  let P0 := (get64 V (adr pool)).toNat
  let places := (List.range r.t).map (placeOfH H p i V)
  Dsig.LastProof.Multiproof.opened (node2H H) (chunks V cap (2 ^ r.cap)) (Plan.own r) r.m places (rowsOfH H p i at_ V false second.isSome)
      (chunks V P0 u.1) = some [] ∧
    match second with
    | none => u.2 = 0
    | some f => Dsig.LastProof.Multiproof.opened (node2H H) (chunks V f.cap (2 ^ p.fixed.cap)) p.ownFixed p.fixed.m places
        (rowsOfH H p i at_ V true true) (chunks V (P0 + 32 * u.1) u.2) = some []

/-- The proof may sort the rows. In an accepted multiproof the places in
that order are a permutation of the original draws, including repetitions. -/
theorem merkle_places (H : ByteHash) {p : Plan} {i cap at_ : Nat}
    {second : Option Second} {V : Bytes} {u : Nat × Nat}
    (h : MerkleAtH H p i cap at_ second V u) :
    ((List.range (p.rounds[i]!).t).map fun q => placeOfH H p i V (numOf at_ V q)).Perm
      ((List.range (p.rounds[i]!).t).map (placeOfH H p i V)) := by
  have perm := (Dsig.LastProof.Multiproof.opened_paths (node2H H) h.1).1
  simpa only [rowsOfH, List.map_map, Function.comp_def] using perm

noncomputable def usedOfH (H : ByteHash) (p : Plan) (i cap at_ : Nat) (second : Option Second) (V : Bytes) : Nat × Nat :=
  open Classical in if h : ∃ u, MerkleAtH H p i cap at_ second V u then Classical.choose h else (0, 0)

noncomputable def queriesValH (H : ByteHash) (p : Plan) (i cap at_ final : Nat) (w : Places) (second : Option Second) (I : Bytes) (σ : VSt) : VSt :=
  let r := p.rounds[i]!
  let V := viewMem I σ
  let value (q : Nat) : Ext := sumTo (fun b => CommRingOps.mul (symOf p i at_ V q b) (σ.val (w.table + 24 * b))) (2 ^ r.k)
  let point (q : Nat) : Nat := rootPowN V r.D (placeOfH H p i V (numOf at_ V q))
  let used := usedOfH H p i cap at_ second V
  let σ1 := (σ.need (QueriesNeed p i cap at_ final w second I σ)).fact
    ((∀ q, q < r.t → numOf at_ V q < r.t) ∧ (∀ q, q + 1 < r.t → keyOfH H p i at_ V q < keyOfH H p i at_ V (q + 1)) ∧
      MerkleAtH H p i cap at_ second V used ∧
      (i = 0 → ∀ q, q < r.t → ∀ b, b < 2 ^ r.k → w32 (rowBytesOf p i at_ V q) (4 * b) < prime) ∧
      (i + 1 = p.rounds.length → ∀ q, q < r.t → value q =
        sumTo (fun j => CommRingOps.mul (σ.val (final + 24 * j)) (ringPow (natToRing (point q)) j)) (2 ^ p.fin)))
  let σ2 := { σ1 with dig := shaNH H ((r.t + 7) / 8) σ.dig, pool := σ.pool + 32 * (used.1 + used.2) }
  let σ3 := (((σ2.clear w.drawn (8 * r.t)).clear w.nodes (40 * (r.t + 1))).clear
    (match second with | some f => f.nodes | none => 0) (match second with | some _ => 40 * (r.t + 1) | none => 0))
  (σ3.putMany w.values r.t value).putWords w.points r.t point

/-- The query instruction checks its Merkle paths on the memory used to
draw the positions. Both trees use the transcript oracle. -/
theorem merkle_of_facts {H : ByteHash} {p : Plan} {i cap at_ final : Nat}
    {w : Places} {second : Option Second} {I : Bytes} {σ : VSt}
    (hf : (queriesValH H p i cap at_ final w second I σ).facts) :
    MerkleAtH H p i cap at_ second (viewMem I σ) (usedOfH H p i cap at_ second (viewMem I σ)) :=
  hf.2.2.2.1

/-- Keep the existing semantics for each instruction that never hashes. -/
noncomputable def Step.val1H (H : ByteHash) (E : Env) (I : Bytes) : Step → VSt → VSt
  | .take a len, σ =>
    { σ.need (input ≤ a ∧ a + len ≤ 2 ^ 64 ∧ len < 2 ^ 32) with dig := H (σ.dig ++ bytesAt I (adr a) len) }
  | .next, σ => { σ with dig := H σ.dig }
  | .queries _ i cap at_ final w second, σ => queriesValH H E.p i cap at_ final w second I σ
  | st, σ => Step.val1 E I st σ

noncomputable def Step.valH (H : ByteHash) (E : Env) (I : Bytes) : Step → VSt → VSt
  | .part _ body, σ => body.foldl (fun σ st => Step.val1H H E I st σ) σ
  | st, σ => Step.val1H H E I st σ

noncomputable def runVH (H : ByteHash) (E : Env) (I : Bytes) (steps : List Step) (σ : VSt) : VSt :=
  steps.foldl (fun σ st => Step.valH H E I st σ) σ

theorem shaNH_sha : shaNH Dsig.Sha256.sha256 = shaN := by
  funext n d
  induction n generalizing d with
  | zero => rfl
  | succ n ih => exact ih (sha d)

theorem placeOfH_sha : placeOfH Dsig.Sha256.sha256 = placeOf := by
  unfold placeOfH
  rw [shaNH_sha]
  rfl

private theorem keyOfH_sha : keyOfH Dsig.Sha256.sha256 = keyOf := by
  unfold keyOfH
  simp only [placeOfH_sha]
  rfl

private theorem node2H_sha : node2H Dsig.Sha256.sha256 = node2 := rfl

private theorem leafOfH_sha : leafOfH Dsig.Sha256.sha256 = leafOf := rfl

private theorem rowsOfH_sha : rowsOfH Dsig.Sha256.sha256 = rowsOf := by
  unfold rowsOfH
  simp only [placeOfH_sha, leafOfH_sha]
  rfl

private theorem MerkleAtH_sha : MerkleAtH Dsig.Sha256.sha256 = MerkleAt := by
  unfold MerkleAtH
  simp only [placeOfH_sha, node2H_sha, rowsOfH_sha]
  rfl

private theorem usedOfH_sha : usedOfH Dsig.Sha256.sha256 = usedOf := by
  funext p i cap at_ second V
  let chooseUsed := fun P : Nat × Nat → Prop =>
    open Classical in if h : ∃ u, P u then Classical.choose h else (0, 0)
  exact congrArg chooseUsed (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun MerkleAtH_sha p) i) cap) at_) second) V)

theorem queriesValH_sha : queriesValH Dsig.Sha256.sha256 = queriesVal := by
  unfold queriesValH
  simp only [shaNH_sha, placeOfH_sha, keyOfH_sha, MerkleAtH_sha, usedOfH_sha]
  rfl

theorem val1H_sha : Step.val1H Dsig.Sha256.sha256 = Step.val1 := by
  funext E I st σ
  cases st <;> simp only [Step.val1H, queriesValH_sha] <;> rfl

theorem valH_sha : Step.valH Dsig.Sha256.sha256 = Step.val := by
  funext E I st σ
  cases st <;> simp only [Step.valH, val1H_sha, Step.val]

theorem runVH_sha : runVH Dsig.Sha256.sha256 = runV := by
  unfold runVH runV
  rw [valH_sha]

namespace Front
open RowsSpec

def rDigH (H : ByteHash) (I : Bytes) (A d : Nat) (dig : List UInt8) : Nat → List UInt8
  | 0 => dig
  | i + 1 => H (rDigH H I A d dig i ++ SolanaLift.Asm.bytesAt I (adr (A + 24 * d * i)) (24 * d))

def digZetaH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  H (H (wordsBytes name ++ SolanaLift.Asm.bytesAt I (adr statementAt) statementBytes) ++ SolanaLift.Asm.bytesAt I (adr proofAt) (capBytes p))

def digBetaH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  H (digZetaH H p name I ++ SolanaLift.Asm.bytesAt I (adr (proofAt + capBytes p)) 24)

def digTauH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 := shaNH H p.n (digBetaH H p name I)

def digRoundsH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : List UInt8 := rDigH H I (cellsAddr p) 6 (digTauH H p name I) i

def digCellsH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  H (digRoundsH H p name I p.n ++ SolanaLift.Asm.bytesAt I (adr (cellsAddr p + 144 * p.n)) 24)

def zetaCH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : Ext := coinOf (digZetaH H p name I)

def betaCH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : Ext := coinOf (digBetaH H p name I)

def tauCH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : Ext := coinOf (shaNH H (i + 1) (digBetaH H p name I))

def zCH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : Ext := coinOf (digRoundsH H p name I (i + 1))

def coinsTauH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List Ext := (List.range p.n).map (tauCH H p name I)

def coinsZH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : List Ext := (List.range p.n).map (zCH H p name I)

def xiCH (H : ByteHash) (dig : List UInt8) (i : Nat) : Ext := coinOf (shaNH H i dig)

def coinsXiH (H : ByteHash) (dig : List UInt8) : List Ext := (List.range 4).map (xiCH H dig)

def rhoCH (H : ByteHash) (dig : List UInt8) (i : Nat) : Ext := coinOf (shaNH H (i + 1) (shaNH H 3 dig))

def coinsRhoH (H : ByteHash) (p : Plan) (dig : List UInt8) : List Ext := (List.range p.k).map (rhoCH H dig)

def digRowsRH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : List UInt8 := rDigH H I (rowsAddr p) 4 (shaNH H p.k (shaNH H 3 dig)) i

def rowsRCH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (digRowsRH H p I dig (i + 1))

def coinsRowsH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.k).map (rowsRCH H p I dig)

def digRowsH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  H (digRowsRH H p I dig p.k ++ SolanaLift.Asm.bytesAt I (adr (rowsEnd p)) 480)

def digHashRounds (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : Nat → List UInt8
  | 0 => shaNH H p.n dig
  | i + 1 => H (digHashRounds H p I dig i ++ SolanaLift.Asm.bytesAt I (adr (hashRoundAt p i)) (24 * Dsig.LastProof.hashDeg p.k i))

def tauhCH (H : ByteHash) (dig : List UInt8) (i : Nat) : Ext := coinOf (shaNH H (i + 1) dig)

def coinsTauhH (H : ByteHash) (p : Plan) (dig : List UInt8) : List Ext := (List.range p.n).map (tauhCH H dig)

def zhCH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (digHashRounds H p I dig (i + 1))

def coinsZhH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.n).map (zhCH H p I dig)

def digHashedH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  H (digHashRounds H p I dig p.n ++ SolanaLift.Asm.bytesAt I (adr (hvAddr p)) (24 * Plan.hashReads))

def kappaCH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (shaNH H i (digHashedH H p I dig))

def coinsKappaH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range 14).map (kappaCH H p I dig)

def digColsH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  H (shaNH H 13 (digHashedH H p I dig) ++ SolanaLift.Asm.bytesAt I (adr (colAddr p)) 24)

def sCH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (rDigH H I (readsAddr p) 2 dig (i + 1))

def coinsSH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range (p.k + 5)).map (sCH H p I dig)

def digReadsH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  H (rDigH H I (readsAddr p) 2 dig (p.k + 5) ++ SolanaLift.Asm.bytesAt I (adr (readsAddr p + 48 * (p.k + 5))) (24 * 7))

def r2CH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (rDigH H I (wiresAddr p) (p.nch + 1) dig (i + 1))

def coinsR2H (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.k).map (r2CH H p I dig)

def digWiresH (H : ByteHash) (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  H (rDigH H I (wiresAddr p) (p.nch + 1) dig p.k ++
    SolanaLift.Asm.bytesAt I (adr (wiresAddr p + 24 * (p.nch + 1) * p.k)) (24 * (4 * p.nch)))

def afterHashH (H : ByteHash) (p : Plan) (I : Bytes) (d : List UInt8) : List UInt8 :=
  if p.cols.isSome then digColsH H p I d else digHashedH H p I d

def coinsH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : CoinsH Ext :=
  let a := digCellsH H p name I
  let b := digRowsH H p I a
  let c := afterHashH H p I b
  let d := digReadsH H p I c
  ⟨⟨Opening.powPt (zetaCH H p name I) p.n, betaCH H p name I, coinsTauH H p name I, coinsZH H p name I, coinsXiH H a,
    coinsRhoH H p a, coinsRowsH H p I a, muC c, coinsSH H p I c, nuC d, coinsR2H H p I d, coinOf (digWiresH H p I d)⟩,
    coinsLambda b, coinsTauhH H p b, coinsZhH H p I b, coinsKappaH H p I b⟩

def sentH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : SentH Ext :=
  let c := afterHashH H p I (digRowsH H p I (digCellsH H p name I))
  ⟨⟨sentCells p I, sentRows p I, sentReads p I c (rdRows p I), sentWires p I (digReadsH H p I c) (wReads p I),
    elt I (proofAt + capBytes p), tCells p I, rdRows p I, vRows p I, qRows p I, hRows p I, kapRows p I,
    svRows p I, cpRows p I, cmRows p I, wReads p I, mReads p I, eWires p I⟩,
    sentHash p I, rawRows p I, sentHv p I, sentCol p I⟩

theorem rDigH_sha : rDigH Dsig.Sha256.sha256 = rDig := by
  funext I a k d n
  induction n with
  | zero => rfl
  | succ n ih => rw [rDigH, ih]; rfl

theorem digHashRounds_sha : digHashRounds Dsig.Sha256.sha256 = digH := by
  funext p I d n
  induction n with
  | zero => rw [digHashRounds, shaNH_sha]; rfl
  | succ n ih => rw [digHashRounds, ih]; rfl

private theorem digZetaH_sha : digZetaH Dsig.Sha256.sha256 = digZeta := rfl

private theorem digBetaH_sha : digBetaH Dsig.Sha256.sha256 = digBeta := by
  unfold digBetaH
  simp only [digZetaH_sha]
  rfl

private theorem digTauH_sha : digTauH Dsig.Sha256.sha256 = digTau := by
  unfold digTauH
  simp only [shaNH_sha, digBetaH_sha]
  rfl

private theorem digRoundsH_sha : digRoundsH Dsig.Sha256.sha256 = digRounds := by
  unfold digRoundsH
  simp only [rDigH_sha, digTauH_sha]
  rfl

private theorem digCellsH_sha : digCellsH Dsig.Sha256.sha256 = digCells := by
  unfold digCellsH
  simp only [digRoundsH_sha]
  rfl

private theorem zetaCH_sha : zetaCH Dsig.Sha256.sha256 = zetaC := by
  unfold zetaCH
  simp only [digZetaH_sha]
  rfl

private theorem betaCH_sha : betaCH Dsig.Sha256.sha256 = betaC := by
  unfold betaCH
  simp only [digBetaH_sha]
  rfl

private theorem tauCH_sha : tauCH Dsig.Sha256.sha256 = tauC := by
  unfold tauCH
  simp only [shaNH_sha, digBetaH_sha]
  rfl

private theorem zCH_sha : zCH Dsig.Sha256.sha256 = zC := by
  unfold zCH
  simp only [digRoundsH_sha]
  rfl

private theorem coinsTauH_sha : coinsTauH Dsig.Sha256.sha256 = coinsTau := by
  unfold coinsTauH
  simp only [tauCH_sha]
  rfl

private theorem coinsZH_sha : coinsZH Dsig.Sha256.sha256 = coinsZ := by
  unfold coinsZH
  simp only [zCH_sha]
  rfl

private theorem xiCH_sha : xiCH Dsig.Sha256.sha256 = xiC := by
  unfold xiCH
  simp only [shaNH_sha]
  rfl

private theorem coinsXiH_sha : coinsXiH Dsig.Sha256.sha256 = coinsXi := by
  unfold coinsXiH
  simp only [xiCH_sha]
  rfl

private theorem rhoCH_sha : rhoCH Dsig.Sha256.sha256 = rhoC := by
  unfold rhoCH
  simp only [shaNH_sha]
  rfl

private theorem coinsRhoH_sha : coinsRhoH Dsig.Sha256.sha256 = coinsRho := by
  unfold coinsRhoH
  simp only [rhoCH_sha]
  rfl

private theorem digRowsRH_sha : digRowsRH Dsig.Sha256.sha256 = digRowsR := by
  unfold digRowsRH
  simp only [shaNH_sha, rDigH_sha]
  rfl

private theorem rowsRCH_sha : rowsRCH Dsig.Sha256.sha256 = rowsRC := by
  unfold rowsRCH
  simp only [digRowsRH_sha]
  rfl

private theorem coinsRowsH_sha : coinsRowsH Dsig.Sha256.sha256 = coinsRows := by
  unfold coinsRowsH
  simp only [rowsRCH_sha]
  rfl

private theorem digRowsH_sha : digRowsH Dsig.Sha256.sha256 = digRows := by
  unfold digRowsH
  simp only [digRowsRH_sha]
  rfl

private theorem tauhCH_sha : tauhCH Dsig.Sha256.sha256 = tauhC := by
  unfold tauhCH
  simp only [shaNH_sha]
  rfl

private theorem coinsTauhH_sha : coinsTauhH Dsig.Sha256.sha256 = coinsTauh := by
  unfold coinsTauhH
  simp only [tauhCH_sha]
  rfl

private theorem zhCH_sha : zhCH Dsig.Sha256.sha256 = zhC := by
  unfold zhCH
  simp only [digHashRounds_sha]
  rfl

private theorem coinsZhH_sha : coinsZhH Dsig.Sha256.sha256 = coinsZh := by
  unfold coinsZhH
  simp only [zhCH_sha]
  rfl

private theorem digHashedH_sha : digHashedH Dsig.Sha256.sha256 = digHashed := by
  unfold digHashedH
  simp only [digHashRounds_sha]
  rfl

private theorem kappaCH_sha : kappaCH Dsig.Sha256.sha256 = kappaC := by
  unfold kappaCH
  simp only [shaNH_sha, digHashedH_sha]
  rfl

private theorem coinsKappaH_sha : coinsKappaH Dsig.Sha256.sha256 = coinsKappa := by
  unfold coinsKappaH
  simp only [kappaCH_sha]
  rfl

private theorem digColsH_sha : digColsH Dsig.Sha256.sha256 = digCols := by
  unfold digColsH
  simp only [shaNH_sha, digHashedH_sha]
  rfl

private theorem sCH_sha : sCH Dsig.Sha256.sha256 = sC := by
  unfold sCH
  simp only [rDigH_sha]
  rfl

private theorem coinsSH_sha : coinsSH Dsig.Sha256.sha256 = coinsS := by
  unfold coinsSH
  simp only [sCH_sha]
  rfl

private theorem digReadsH_sha : digReadsH Dsig.Sha256.sha256 = digReads := by
  unfold digReadsH
  simp only [rDigH_sha]
  rfl

private theorem r2CH_sha : r2CH Dsig.Sha256.sha256 = r2C := by
  unfold r2CH
  simp only [rDigH_sha]
  rfl

private theorem coinsR2H_sha : coinsR2H Dsig.Sha256.sha256 = coinsR2 := by
  unfold coinsR2H
  simp only [r2CH_sha]
  rfl

private theorem digWiresH_sha : digWiresH Dsig.Sha256.sha256 = digWires := by
  unfold digWiresH
  simp only [rDigH_sha]
  rfl

private theorem afterHashH_sha : afterHashH Dsig.Sha256.sha256 = afterHash := by
  unfold afterHashH
  simp only [digHashedH_sha, digColsH_sha]
  rfl

theorem coinsH_sha : coinsH Dsig.Sha256.sha256 = coins := by
  unfold coinsH
  simp only [digCellsH_sha, zetaCH_sha, betaCH_sha, coinsTauH_sha, coinsZH_sha, coinsXiH_sha, coinsRhoH_sha, coinsRowsH_sha, digRowsH_sha, coinsTauhH_sha, coinsZhH_sha, coinsKappaH_sha, coinsSH_sha, digReadsH_sha, coinsR2H_sha, digWiresH_sha, afterHashH_sha]
  rfl

theorem sentH_sha : sentH Dsig.Sha256.sha256 = sent := by
  unfold sentH
  simp only [digCellsH_sha, digRowsH_sha, digReadsH_sha, afterHashH_sha]
  rfl

end Front

namespace OracleView
open Opening (Msg Coin Phase)
open OpenSpec (rNext rNonce rValue)
open Front

def absorbH (H : ByteHash) (I : Bytes) (d : List UInt8) (a n : Nat) : List UInt8 :=
  H (d ++ bytesAt I (adr a) n)

def foldMsgH (H : ByteHash) (I : Bytes) (d : List UInt8) (a : Nat) : Message × List UInt8 :=
  let d' := absorbH H I d a 48
  ((.poly (elt I a) (elt I (a + 24)), .fe (coinOf d')), d')

def drawH (H : ByteHash) (p : Plan) (I : Bytes) (i : Nat) (d : List UInt8) : Coin Ext × List UInt8 :=
  let d' := absorbH H I d (rNonce p proofAt i) 8
  let m := memOfDigest d'
  let work := (get64 m (adr state) &&& adr (2 ^ p.grind - 1)).toNat
  let t := (p.rounds[i]!).t
  let xs := (List.range t).map fun q => placeOfH H p i m (numOf (rNonce p proofAt i + 8) I q)
  (.q work xs, shaNH H ((t + 7) / 8) d')

def readH (H : ByteHash) (p : Plan) (I : Bytes) (words : Words) (d : List UInt8) : Phase → Message × List UInt8
  | .fold i j => foldMsgH H I d (proofAt + p.roundAt i + 48 * j)
  | .ood i =>
    let d' := absorbH H I d (rNext p proofAt i) (32 <<< (p.rounds[i + 1]!).cap)
    ((.word (words (i + 1)), .fe (coinOf d')), d')
  | .query i =>
    let a := rNext p proofAt i
    let (m, d') : Msg Ext × List UInt8 :=
      match p.rounds[i + 1]? with
      | some _ => (.val (elt I (rValue p proofAt i)), absorbH H I d (rValue p proofAt i) 24)
      | none => (.final ((List.range (2 ^ p.fin)).map fun j => elt I (a + 24 * j)), absorbH H I d a (24 <<< p.fin))
    let (coin, after) := drawH H p I i d'
    ((m, coin), after)
  | .gam _ => ((.none, .fe (coinOf (H d))), H d)
  | .fin j => foldMsgH H I (if j = 0 then H d else d) (proofAt + p.roundAt p.rounds.length + 48 * j)

def decodeH (H : ByteHash) (p : Plan) (I : Bytes) (words : Words) : List Phase → List UInt8 → List Message
  | [], _ => []
  | phase :: phases, d =>
    let (x, d') := readH H p I words d phase
    x :: decodeH H p I words phases d'

def transcriptH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) (words : Words) : List Message :=
  let d := Front.afterHashH H p I (digRowsH H p I (digCellsH H p name I))
  decodeH H p I words (Opening.phases p) (digWiresH H p I (digReadsH H p I d))

def weightH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : Nat → Ext :=
  Dsig.LastProof.weightH p.k p.nch p.cols (Front.coinsH H p name I)

def valueH (H : ByteHash) (p : Plan) (name : List UInt64) (I : Bytes) : Ext :=
  let c := Front.coinsH H p name I
  combine c.gamma (valuesH p.nch (pubOf (stmtOf I)) p.cols c (Front.sentH H p name I))

theorem absorbH_sha : absorbH Dsig.Sha256.sha256 = absorb := rfl
theorem drawH_sha : drawH Dsig.Sha256.sha256 = draw := by
  unfold drawH
  rw [shaNH_sha, placeOfH_sha]
  rfl
theorem readH_sha : readH Dsig.Sha256.sha256 = read := by
  funext p I ws d ph
  cases ph <;> simp only [readH, drawH_sha] <;> rfl

theorem decodeH_sha : decodeH Dsig.Sha256.sha256 = decode := by
  funext p I ws ps d
  induction ps generalizing d with
  | nil => rfl
  | cons ph ps ih => simp only [decodeH, readH_sha, ih, decode]

theorem transcriptH_sha : transcriptH Dsig.Sha256.sha256 = transcript := by
  unfold transcriptH afterHashH digColsH digHashedH digRowsH digRowsRH digCellsH digRoundsH digTauH digWiresH digReadsH
  simp only [decodeH_sha, rDigH_sha, digHashRounds_sha, shaNH_sha]
  rfl
theorem weightH_sha : weightH Dsig.Sha256.sha256 = weight := by
  unfold weightH
  rw [coinsH_sha]
  rfl
theorem valueH_sha : valueH Dsig.Sha256.sha256 = value := by
  unfold valueH
  rw [coinsH_sha, sentH_sha]
  rfl

end OracleView

namespace OpeningRun
open Dsig.LastProof.Multiproof (climb)
open OpenSpec (Lay secOf)
open OracleView (Words)

def Tree.checkH (H : ByteHash) (tree : Tree) (x : Nat) (data : Block) (path : List Block) : Prop :=
  path.length = tree.height ∧
    tree.nodes[x / 2 ^ tree.height]? = some (climb (node2H H) x (H data) path)

def parentInputH (H : ByteHash) (x : Nat) (data sibling : Block) : Block :=
  if x % 2 = 0 then H data ++ sibling else sibling ++ H data

def pathInputsH (H : ByteHash) (x : Nat) (data : Block) : List Block → List Block
  | [] => [data]
  | s :: ss => data :: pathInputsH H (x / 2) (parentInputH H x data s) ss

def CollisionH (H : ByteHash) (tree : Tree) (x : Nat) (a b : Block) : Prop :=
  a ≠ b ∧ ∃ left right, Tree.checkH H tree x a left ∧ Tree.checkH H tree x b right ∧
    ∃ u ∈ pathInputsH H x a left, ∃ v ∈ pathInputsH H x b right, u ≠ v ∧ H u = H v

def Caps.validH (H : ByteHash) (C : Caps) (x : Nat) (data : Block) : Prop :=
  data.length = C.width ∧
    match C.second with
    | none => ∃ path, Tree.checkH H C.first x data path
    | some f => data.length = 256 ∧ (∃ path, Tree.checkH H C.first x (prover data) path) ∧
        ∃ path, Tree.checkH H f x (fixed data) path

noncomputable def Caps.rowH (H : ByteHash) (C : Caps) (x : Nat) : Block :=
  open Classical in
  if h : ∃ data, Caps.validH H C x data then Classical.choose h else List.replicate C.width 0

def Caps.conflictH (H : ByteHash) (C : Caps) (x : Nat) (data : Block) : Prop :=
  match C.second with
  | none => CollisionH H C.first x data (Caps.rowH H C x)
  | some f => CollisionH H C.first x (prover data) (prover (Caps.rowH H C x)) ∨
      CollisionH H f x (fixed data) (fixed (Caps.rowH H C x))

def positionH (H : ByteHash) (p : Plan) (i at_ : Nat) (I : Bytes) (d : Block) (q : Nat) : Nat :=
  placeOfH H p i (memOfDigest d) (numOf at_ I q)

noncomputable def wordH (H : ByteHash) (p : Plan) (i cap : Nat) (second : Option Second) (I : Bytes) (x : Nat) : List Ext :=
  symbols p i (Caps.rowH H (capsAt p i cap second I) x)

def RowConflictH (H : ByteHash) (p : Plan) (i cap at_ : Nat) (second : Option Second) (I : Bytes) (σ : VSt) : Prop :=
  ∃ q, q < (p.rounds[i]!).t ∧ Caps.conflictH H (capsAt p i cap second I)
    (positionH H p i at_ I σ.dig q) (rowBytesOf p i at_ (viewMem I σ) q)

noncomputable def stateAtH (H : ByteHash) (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes) (σ : VSt) :=
  runVH H E I (earlier p L claim i ++ throughFolds p L claim i ++ beforeDraw p L i) σ

noncomputable def wordsH (H : ByteHash) (p : Plan) (L : Lay) (I : Bytes) : Words :=
  fun i => wordH H p i (capAddr p L i) (secOf rootTable.size L i) I

def ClashH (H : ByteHash) (p : Plan) (L : Lay) (claim : Nat) (E : Env) (I : Bytes) (σ : VSt) : Prop :=
  ∃ i, i < p.rounds.length ∧ RowConflictH H p i (capAddr p L i) (indexAddr p i) (secOf rootTable.size L i)
    I (stateAtH H p L claim i E I σ)

open Sections (claimSteps)

noncomputable def claimStateH (H : ByteHash) (p : Plan) (cap : ByteArray) (I : Bytes) :=
  let E := envOf p cap false
  let front := (mainSteps p cap false).take (Sections.steps p (circuitName p cap)).length
  runVH H E I (claimSteps p) (runVH H E I front (initV I))

noncomputable def oracleH (H : ByteHash) (p : Plan) (I : Bytes) := wordsH H p (layoutOf p) I

def collisionAtH (H : ByteHash) (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  ClashH H p (layoutOf p) Front.claim (envOf p cap false) I (claimStateH H p cap I)

section Binding
open Dsig.LastProof.Multiproof

private theorem parent_eqH (H : ByteHash) (x : Nat) (data sibling : Block) :
    up (node2H H) x (H data) sibling = H (parentInputH H x data sibling) := by
  unfold parentInputH up node2H
  split <;> rfl

private theorem climb_conflictH {H : ByteHash} (width : ∀ x, (H x).length = 32) (x : Nat) (a b : Block) (left right : List Block)
    (hlen : left.length = right.length) (hne : a ≠ b)
    (he : climb (node2H H) x (H a) left = climb (node2H H) x (H b) right) :
    ∃ u ∈ pathInputsH H x a left, ∃ v ∈ pathInputsH H x b right, u ≠ v ∧ H u = H v := by
  induction left generalizing x a b right with
  | nil =>
    cases right with
    | nil => exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, hne, he⟩
    | cons => simp at hlen
  | cons s ss ih =>
    cases right with
    | nil => simp at hlen
    | cons t ts =>
      by_cases same : H a = H b
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, hne, same⟩
      have next : parentInputH H x a s ≠ parentInputH H x b t := by
        intro eq
        have hl : (H a).length = (H b).length := by rw [width, width]
        unfold parentInputH at eq
        split at eq
        · exact same (List.append_inj_left eq hl)
        · exact same (List.append_inj_right' eq hl)
      rw [climb, climb, parent_eqH, parent_eqH] at he
      obtain ⟨u, hu, v, hv, h⟩ := ih _ _ _ ts (Nat.succ.inj hlen) next he
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, h⟩

/-- A mutation of an authenticated leaf exposes a collision along those paths. -/
theorem collision_of_paths {H : ByteHash} (width : ∀ x, (H x).length = 32) : ∀ {tree : Tree} {x : Nat} {a b : Block} {left right : List Block},
    Tree.checkH H tree x a left → Tree.checkH H tree x b right → a ≠ b → CollisionH H tree x a b := by
  intro tree x a b left right ha hb hne
  refine ⟨hne, left, right, ha, hb, climb_conflictH width x a b left right (ha.1.trans hb.1.symm) hne ?_⟩
  exact Option.some.inj (ha.2.symm.trans hb.2)

theorem Caps.row_validH {H : ByteHash} {C : Caps} {x : Nat} {data : Block} (h : Caps.validH H C x data) :
    Caps.validH H C x (Caps.rowH H C x) := by
  have ex : ∃ data, Caps.validH H C x data := ⟨data, h⟩
  rw [Caps.rowH, dite_eq_left ex]
  exact Classical.choose_spec ex

theorem Caps.bindH {H : ByteHash} (width : ∀ y, (H y).length = 32) {C : Caps} {x : Nat} {data : Block} (h : Caps.validH H C x data) :
    Caps.conflictH H C x data ∨ Caps.rowH H C x = data := by
  by_cases e : Caps.rowH H C x = data
  · exact .inr e
  have hr := Caps.row_validH h
  left
  unfold Caps.validH at h hr
  unfold Caps.conflictH
  cases ec : C.second with
  | none =>
    rw [ec] at h hr
    obtain ⟨u, hu⟩ := h.2
    obtain ⟨v, hv⟩ := hr.2
    exact collision_of_paths width hu hv (Ne.symm e)
  | some f =>
    rw [ec] at h hr
    obtain ⟨ha, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h.2
    obtain ⟨hb, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ := hr.2
    by_cases hp : prover data = prover (Caps.rowH H C x)
    · exact .inr (collision_of_paths width hv hv' (fun hf => e (unsplit ha hb hp hf).symm))
    · exact .inl (collision_of_paths width hu hu' hp)

/-- A single leaf's path, extracted from the successful multiproof.
The node and path length are those of the cap and the two climb stages. -/
theorem Tree.from_openedH {H : ByteHash} {nodes : List Block} {b m : Nat} {drawn : List Nat} {rs : List (Row Block)}
    {aux rest : List Block} (h : opened (node2H H) nodes b m drawn rs aux = some rest)
    (r : Row Block) (hr : r ∈ rs) (data : Block) (e : r.2.1 = H data) :
    Tree.checkH H (Tree.mk nodes (b + m)) r.1 data (Classical.choose ((opened_paths (node2H H) h).2 r hr)) := by
  have path := Classical.choose_spec ((opened_paths (node2H H) h).2 r hr)
  unfold Tree.checkH
  rw [← e]
  exact path

/-- A successful multiproof places every submitted row under the actual cap. -/
theorem valid_of_merkleH {H : ByteHash} {p : Plan} {i cap at_ : Nat} {second : Option Second}
    {V : Bytes} {u : Nat × Nat} (hs : QueryShape p i second) (h : MerkleAtH H p i cap at_ second V u)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    Caps.validH H (capsAt p i cap second V) (placeOfH H p i V (numOf at_ V q)) (rowBytesOf p i at_ V q) := by
  have hmem (f two : Bool) : (placeOfH H p i V (numOf at_ V q), leafOfH H p i at_ V f two q,
      if f then chunks V (rowAt p i at_ q + p.rowBytes i + 32 * Plan.own (p.rounds[i]!)) p.ownFixed
      else chunks V (rowAt p i at_ q + p.rowBytes i) (Plan.own (p.rounds[i]!))) ∈ rowsOfH H p i at_ V f two :=
    List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  have len : (rowBytesOf p i at_ V q).length = p.rowBytes i := bytesAt_length _ _ _
  refine ⟨len, ?_⟩
  cases second with
  | none =>
    exact ⟨_, Tree.from_openedH h.1 _ (hmem false false) _ rfl⟩
  | some f =>
    have first := (hs.fixed f rfl).1
    have width : p.rowBytes i = 256 := by
      rw [Plan.rowBytes, hs.first first, first]
      rfl
    exact ⟨len.trans width, ⟨_, Tree.from_openedH h.1 _ (hmem false true) _ rfl⟩,
      ⟨_, Tree.from_openedH h.2 _ (hmem true true) _ rfl⟩⟩

private theorem view_nodes (I : Bytes) (σ : VSt) (a n : Nat)
    (h : a + 32 * n ≤ 0x200000000 ∨ input ≤ a ∧ a + 32 * n ≤ 2 ^ 64) :
    chunks (viewMem I σ) a n = chunks I a n := by
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  apply bytesAt_congr
  intro k hk
  apply view_out
  rw [adr_add, toNat_adr (by omega)]
  omega

private theorem view_caps {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (hn : QueriesNeed p i cap at_ final w second I σ) :
    capsAt p i cap second (viewMem I σ) = capsAt p i cap second I := by
  obtain ⟨_, _, _, hd, _, _, _, _, _, hc, _, _, hc', _, _, hf, hs⟩ := hn
  have depth := hs.depth
  have size : 2 ^ (p.rounds[i]!).cap ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold capsAt
  dsimp only
  rw [view_nodes I σ cap _ (.inr ⟨hc, by omega⟩)]
  cases second with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    rw [view_nodes I σ f.cap _ (.inl hf)]

private theorem draw_matchesH (H : ByteHash) (p : Plan) (i : Nat) (I : Bytes) (σ : VSt) :
    placeOfH H p i (viewMem I σ) = placeOfH H p i (memOfDigest σ.dig) := by
  have hd : digestAt (viewMem I σ) = digestAt (memOfDigest σ.dig) := by
    apply bytesAt_congr
    intro j hj
    have e : (0x300000000 : UInt64) + UInt64.ofNat j - adr heap = UInt64.ofNat j := by
      rw [heap_lit, UInt64.add_comm, UInt64.add_sub_cancel]
    unfold viewMem memOfDigest
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ite_eq_left hj, ite_eq_left hj]
  funext j
  unfold placeOfH
  rw [hd]

theorem position_eqH {H : ByteHash} {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (hn : QueriesNeed p i cap at_ final w second I σ)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    placeOfH H p i (viewMem I σ) (numOf at_ (viewMem I σ) q) = positionH H p i at_ I σ.dig q := by
  obtain ⟨_, ht, _, _, _, _, _, _, ha, _, _, ha', _⟩ := hn
  rw [draw_matchesH H, positionH, numOf, numOf, view_out I σ _ (.inr ?_)]
  rw [toNat_adr (by omega)]
  omega

/-- Success of the emitted query step binds the symbols used in every dot
product to the selected word under the input and fixed caps. -/
theorem query_rowsH {H : ByteHash} (width : ∀ x, (H x).length = 32) {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt}
    (ok : (queriesValH H p i cap at_ final w second I σ).ok)
    (hf : (queriesValH H p i cap at_ final w second I σ).facts) :
    RowConflictH H p i cap at_ second I σ ∨
      ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k →
        (wordH H p i cap second I (positionH H p i at_ I σ.dig q)).getD b CommRingOps.zero =
          symOf p i at_ (viewMem I σ) q b := by
  have hn : QueriesNeed p i cap at_ final w second I σ := ok.2
  have hm : MerkleAtH H p i cap at_ second (viewMem I σ) (usedOfH H p i cap at_ second (viewMem I σ)) :=
    merkle_of_facts hf
  have eq := view_caps hn
  have pos := position_eqH (H := H) hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs⟩ := hn
  by_cases h : RowConflictH H p i cap at_ second I σ
  · exact .inl h
  right
  intro q hq b hb
  have valid := valid_of_merkleH hs hm q hq
  rw [eq, pos q hq] at valid
  have same := (Caps.bindH width valid).resolve_left (fun c => h ⟨q, hq, c⟩)
  rw [wordH, same]
  exact symbols_get p i at_ _ q b hb

end Binding

theorem checkH_sha : Tree.checkH Dsig.Sha256.sha256 = Tree.check := rfl
theorem oracleH_sha : oracleH Dsig.Sha256.sha256 = oracle := rfl

private theorem paths_sha : pathInputsH Dsig.Sha256.sha256 = pathInputs := by
  funext x data path
  induction path generalizing x data with
  | nil => rfl
  | cons s ss ih =>
    rw [pathInputsH, pathInputs, ih]
    rfl

private theorem collisionH_sha : CollisionH Dsig.Sha256.sha256 = Collision := by
  unfold CollisionH
  rw [paths_sha]
  rfl

private theorem conflictH_sha : Caps.conflictH Dsig.Sha256.sha256 = Caps.conflict := by
  unfold Caps.conflictH
  simp only [collisionH_sha]
  rfl

private theorem rowConflictH_sha : RowConflictH Dsig.Sha256.sha256 = RowConflict := by
  unfold RowConflictH positionH
  simp only [placeOfH_sha, conflictH_sha]
  rfl

private theorem stateAtH_sha : stateAtH Dsig.Sha256.sha256 = stateAt := by
  unfold stateAtH
  rw [runVH_sha]
  rfl

private theorem claimStateH_sha : claimStateH Dsig.Sha256.sha256 = Sections.claimState := by
  funext p cap I
  unfold claimStateH Sections.claimState Sections.publicState
  simp only [runVH_sha]

theorem collisionAtH_sha : collisionAtH Dsig.Sha256.sha256 = collisionAt := by
  unfold collisionAtH ClashH
  simp only [claimStateH_sha, rowConflictH_sha, stateAtH_sha]
  rfl

/-- Distinct hash functions can change both the value interpreter and the
result of a path check, even at height zero. -/
#tooth tooth_hash_matters : ∀ (E : Env) (I : Bytes) (σ : VSt),
    (runVH (fun _ => [0]) E I [.next] σ).dig ≠ (runVH (fun _ => [1]) E I [.next] σ).dig ∧
    ¬ Tree.checkH (fun _ => [1]) ⟨[[0]], 0⟩ 0 [] [] := by
  intro E I σ
  constructor
  · change ([0] : List UInt8) ≠ [1]
    decide
  · intro h
    have e : some ([0] : List UInt8) = some [1] := h.2
    cases e

/-- Fixing the cap alone does not fix the chosen word across oracles.
One oracle places the byte 1 under the cap. A second misses the cap on
every input, so the default byte is selected. -/
#tooth tooth_selection_uses_hash :
    let C : Caps := ⟨⟨[[1]], 0⟩, none, 1⟩
    Caps.rowH id C 0 ≠ Caps.rowH (fun _ => [0]) C 0 := by
  intro C
  have yes : Caps.validH id C 0 [1] := by
    refine ⟨rfl, [], rfl, ?_⟩
    simp [C, climb]
  have no : ¬ ∃ data, Caps.validH (fun _ => [0]) C 0 data := by
    rintro ⟨data, _, path, len, ha⟩
    have e : path = [] := List.eq_nil_of_length_eq_zero len
    subst path
    simp [C, climb, show (1 : UInt8) ≠ 0 by decide] at ha
  have hit := Caps.row_validH yes
  intro eq
  rw [eq, Caps.rowH, dite_eq_right no] at hit
  obtain ⟨_, path, len, ha⟩ := hit
  have e : path = [] := List.eq_nil_of_length_eq_zero len
  subst path
  simp [C, climb, show (1 : UInt8) ≠ 0 by decide] at ha

end OpeningRun

#assert_std_axioms merkle_of_facts merkle_places val1H_sha valH_sha runVH_sha Front.coinsH_sha Front.sentH_sha
  OracleView.absorbH_sha OracleView.drawH_sha OracleView.transcriptH_sha
  OracleView.weightH_sha OracleView.valueH_sha OpeningRun.checkH_sha OpeningRun.query_rowsH
  OpeningRun.oracleH_sha OpeningRun.collisionAtH_sha OpeningRun.tooth_hash_matters
  OpeningRun.tooth_selection_uses_hash

end SolanaLift.LastProof
