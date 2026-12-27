import Dsig.Spine.UniformZkByteCodec
import Dsig.Spine.UniformZkVerifySound
import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.CommonRows
import Dsig.ConcreteSecurity.Destination
import Dsig.ConcreteSecurity.HidingRows
import Dsig.Piop.TwistMleAlgebra
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Verifier.SlabStatement

/-!
# `Dsig.Spine.UniformZkByteVerify` — Executable Byte-Level Lean 4 Verifier for Hiding `ZKU1` `Slab` Proofs

Total, zero-Mathlib executable byte parser and end-to-end verifier matching
`dsig-slab/src/zk.rs` + `dsig-slab/src/slab_circuit.rs` + `dsig-binfield/src/pcs_uniform.rs`
byte-for-byte on real `SLP1` + `ZKU1` hiding `UniformPlan` `SlabCircuitProof` wire bytes:

1. **Header, `planShapeValid` & `planDeployableValid` validation:**
   enforces `"SLP1"` and `"ZKU1"` magic tags, `BinZkProfile` (`Everyday80` -> `Everyday80`, tag 5,
   32-byte digests, its plans the hiding rows of the destination (`everydayHidingRows dest`:
   `everydayHidingChainRows` at `chain`, the default, `everydayHidingOffchainRows` at `offchain`)
   tried in order;
   `Common128` -> `Common128`, tag 4, 32-byte digests, its plans the hiding rows of the destination
   (`commonHidingRows dest`) tried in order;
   `Standard128` -> `Qrom128`, its plans the `qrom128` rows of `hidingRows` (Rust `HIDING_ROWS`),
   `Qrom148` -> wire `targetTag = 3` with elevated QROM-148 query
   schedules modeled at `Target.qrom128` for `bv ∈ {19, 20}`, both at 48 bytes), the stage-0 Merkle
   root at the profile's width, `J = 16` uniform masking rows, `padNull = 2^padBits - queries ≥ 5`
   (`planShapeValid`), and canonical table membership + `Row.meets = true` (`planDeployableValid`,
   rejecting weak `queries = 3` toy rows).
2. **Exact word-duplex Fiat–Shamir transcript replay (`Dsig.Emit.Duplex` over `Dsig.Emit.TurboShake`):**
   absorbs the `SLBC` 50-byte `TurboSHAKE256(..., 0x22)` statement digest, `UniformPlan` + `Layout`
   descriptor words, the commitment root at the profile's digest width, `WordAndCo` degree-3 outer + degree-2 inner sumcheck
   and QuickSilver product check, `Wiring` `pubIo` sumcheck, `ClaimBatch` degree-2 sumcheck, and
   folded bank `WordClaim`.
3. **Delegation to `Dsig.Spine.BinPcsVerify`:**
   decodes the opening via `BinPcsVerify.decodeProof`, replays the bound opening transcript via
   `BinPcsVerify.bindBound`, `foldStages`, `runRounds`, `tailRound`, `sampleQueries`, checks ring-switching
   columns (`BinPcsVerify.colsOk`), sumcheck consistency (`sumcheckOkWithWords` extending
   `BinPcsVerify.sigmaOf`/`claimGo`/`finalEvalOf`/`wEvalOf`), PoW grinding, and delegates the query
   phase directly to `BinPcsVerify.queryPhase` (and identically to `BinPcsVerify.verify` when `wc = none`).
4. **Soundness bridge & negative teeth (`#assert_std_axioms`):**
   proves `verifyBoundWithWords_none_eq_binPcsVerify`, `verifyBoundWithWords_accept_iff`,
   `verifyUniformSlabZkBytes_accept_iff`, and concrete negative teeth (`tooth_bad_zku1_magic_rejected`,
   `tooth_tampered_sumcheck_claim_rejected`, `tooth_short_pad_null_rejected`).
-/

namespace Dsig.Spine.UniformZkByteVerify

set_option autoImplicit false
set_option exponentiation.threshold 8192

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine (laneDot)
open Dsig.Spine.BinPcsVerify Dsig.Spine.UniformZkByteCodec
open Dsig.Spine.UniformZkVerifySound (UniformPlanSpec)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Target shippedRows everydayHidingChainRows
  everydayHidingOffchainRows commonHidingChainRows commonHidingOffchainRows Destination hidingRows)
open Dsig.Compiler.SlabCircuit

/-! ## 1. Security Profiles & `UniformPlan` (`J = 16`) Configuration -/


/-- Certified `ZKU1` `UniformPlan` configuration (`J = 16` uniform masking rows + per-row pad blocks). -/
structure UniformPlanConfig where
  row : Row
  targetTag : Nat
  uniformRows : Nat
  padBits : Nat
  deriving DecidableEq, Repr

namespace UniformPlanConfig

def f0 (u : UniformPlanConfig) : Nat := u.row.folds.headD 0
def rows (u : UniformPlanConfig) : Nat := 2 ^ u.f0
def dataRows (u : UniformPlanConfig) : Nat := u.rows - u.uniformRows
def rowBits (u : UniformPlanConfig) : Nat := u.row.shape.wordVars - u.f0
def padNull (u : UniformPlanConfig) : Nat := 2 ^ u.padBits - u.row.queries

def toUniformPlanSpec (u : UniformPlanConfig) : UniformPlanSpec :=
  ⟨u.row, u.uniformRows, u.padBits⟩

/-- Exact `UniformPlan::check_shape(claims, opened)`. -/
def checkShape (u : UniformPlanConfig) (claims opened : Nat) : Option (Nat × Nat × Nat) :=
  if opened > 2 ^ u.padBits then none else
  let need := 320 * claims + 20 * u.f0
  if u.uniformRows ≤ 5 then none else
  let perCol := u.uniformRows - 5
  let deg := (5 + perCol - 1) / perCol + 1
  let multiples := (need + 24 + perCol - 1) / perCol
  let total := opened + multiples + deg
  let colBits := ceilLog2 (max total 1)
  if colBits ≤ u.rowBits then some (deg, multiples, colBits) else none

/-- Hiding & structural geometry validity (`J ≥ 16`, `padBits < rowBits`, `2^padBits - queries ≥ 5`,
and `checkShape 1 queries = some _`). Does NOT by itself assert `Row.meets` or canonical table membership;
see `planDeployableValid` for full cryptographic soundness & canonical row certification. -/
def planShapeValid (u : UniformPlanConfig) : Bool :=
  !u.row.folds.isEmpty &&
  decide (u.f0 ≤ u.row.shape.wordVars) &&
  decide (16 ≤ u.uniformRows) &&
  decide (u.uniformRows < u.rows) &&
  decide (u.padBits < 64) &&
  decide (u.padBits < u.rowBits) &&
  decide (u.row.queries ≤ 2 ^ u.padBits) &&
  decide (5 ≤ u.padNull) &&
  (u.checkShape 1 u.row.queries).isSome

abbrev planValid (u : UniformPlanConfig) : Bool := u.planShapeValid

/-- Deployable canonical `BinPcsPlan` soundness & hiding predicate: enforces hiding geometry
(`u.planShapeValid`), membership in a canonical table (`shippedRows`, or the Everyday80 hiding rows of
either destination), `u.row.meets = true` (`[CWYZ26]` proximity + the target's
round-by-round level + its envelopes), `uniformRows = 16`, and canonical
`padBits = ceilLog2 (u.row.queries + 2)`. Rejects weak `queries = 3` toy rows. -/
def planDeployableValid (u : UniformPlanConfig) : Bool :=
  u.planShapeValid &&
  decide (u.row ∈ shippedRows ∨ u.row ∈ hidingRows ∨ u.row ∈ everydayHidingChainRows ∨
    u.row ∈ everydayHidingOffchainRows ∨ u.row ∈ commonHidingChainRows ∨
    u.row ∈ commonHidingOffchainRows) &&
  u.row.meets &&
  decide (u.uniformRows = 16) &&
  decide (u.padBits = ceilLog2 (u.row.queries + 2))

def descriptorWords (u : UniformPlanConfig) : List Nat :=
  [descriptorVersion, u.row.bitVars, u.row.logInvRate, u.row.queries, u.targetTag,
   u.row.powBits, u.row.finalVars, 4 * widthCode u.row.target.digestBytes, 2 ^ d0 u.row,
   u.row.folds.length] ++ u.row.folds

def isUniform (u : UniformPlanConfig) (tableIdx : Nat) : Bool :=
  decide (tableIdx / 2 ^ u.rowBits ≥ u.dataRows ∨ tableIdx % 2 ^ u.rowBits < 2 ^ u.padBits)

def codeIndex (u : UniformPlanConfig) (tableIdx : Nat) : Nat :=
  (tableIdx % 2 ^ u.rowBits) * 2 ^ u.f0 + tableIdx / 2 ^ u.rowBits

def codePoint (u : UniformPlanConfig) (z : List E) : List E :=
  let bits := z.take 6
  let words := z.drop 6
  bits ++ words.drop u.rowBits ++ words.take u.rowBits

end UniformPlanConfig

/-- Certified sub-`2^20` micro-shape rows of `UniformPlan::for_slab_128`. -/
def microRow18C : Row := ⟨18, .classical128, 6, [5], 7, 21, 140289, 1278, 48597, 59⟩
def microRow19Q : Row := ⟨19, .qrom128, 5, [5], 8, 8, 194177, 1990, 71671, 108⟩
def microRow19Q148 : Row := ⟨19, .qrom128, 5, [5], 8, 8, 194177, 1990, 71671, 116⟩
def qrom148Row20 : Row := ⟨20, .qrom128, 3, [5], 9, 16, 381697, 876, 19458, 190⟩

def mkPlanFromRow (r : Row) (tTag : Nat) : Option UniformPlanConfig :=
  let padBits := ceilLog2 (r.queries + 2)
  let u : UniformPlanConfig := ⟨r, tTag, 16, padBits⟩
  if u.planShapeValid && r.shape.proximity.isSome && r.levelOk then some u else none

/-- Exact Lean mirror of `UniformPlan::for_slab_128(bit_vars, uniform_target(profile))` (none at
`everyday80`, whose rows go by destination). -/
def uniformPlanForSlab128 (bv : Nat) (p : BinZkProfile) : Option UniformPlanConfig :=
  let shippedOpt : Option UniformPlanConfig :=
    match p with
    | .qrom148 =>
      if bv == 20 then mkPlanFromRow qrom148Row20 3 else none
    | _ =>
      match shippedRows.find? fun r => r.bitVars == bv && r.target == p.planTarget with
      | some r => mkPlanFromRow r p.targetTag
      | none => none
  match shippedOpt with
  | some u => some u
  | none =>
    match bv, p with
    | 19, .standard128 => mkPlanFromRow microRow19Q 1
    | 19, .qrom148 => mkPlanFromRow microRow19Q148 3
    | _, _ => none

/-- The Everyday80 hiding rows at a destination (`hiding_plans(bv, Everyday80, dest)`). -/
def everydayHidingRows : Destination → List Row
  | .chain => everydayHidingChainRows
  | .offchain => everydayHidingOffchainRows

/-- The Common128 hiding rows at a destination (`hiding_plans(bv, Common128, dest)`). -/
def commonHidingRows : Destination → List Row
  | .chain => commonHidingChainRows
  | .offchain => commonHidingOffchainRows

/-- The hiding rows a profile's plans come from at a destination (`hiding_plans(bv, target, dest)`):
`everyday80` and `common128` their own rows of the destination, `standard128` the `qrom128` rows
of `hidingRows` (Rust `HIDING_ROWS`), `qrom148` none. -/
def hidingRowsFor (dest : Destination) : BinZkProfile → List Row
  | .everyday80 => everydayHidingRows dest
  | .standard128 => hidingRows
  | .qrom148 => []
  | .common128 => commonHidingRows dest

/-- The plans `select_uniform_plan` tries at a size for a destination, in order: each hiding row of
the size and the profile's target (`hidingRowsFor`), or, when there is none, the plan of
`uniformPlanForSlab128` (`UniformPlan::for_slab_128`). -/
def uniformPlanCandidates (dest : Destination) (bv : Nat) (p : BinZkProfile) : List UniformPlanConfig :=
  let rows := (hidingRowsFor dest p).filter fun r => r.bitVars == bv && r.target == p.planTarget
  if rows.isEmpty then (uniformPlanForSlab128 bv p).toList
  else rows.filterMap fun r => mkPlanFromRow r p.targetTag

/-- A plan's place in the table (`place_with_reserved`) when its bank index needs at most `22` bits. -/
def placePlan (segVars layoutBitVars copSlots bv : Nat) (u : UniformPlanConfig) : Option ReservedPlacement :=
  (placeWithReserved segVars layoutBitVars bv u.dataRows u.rowBits u.padBits (5 * (copSlots + 2 * bv))).bind
    fun rp => if popcountNat (bankIndexMask rp) ≤ 22 then some rp else none

/-- Exact `select_uniform_plan` search step: the first plan of the size that places, else the next
size. -/
def resolveUniformPlanGo (dest : Destination) (segVars layoutBitVars copSlots : Nat) (p : BinZkProfile) :
    Nat → Nat → Option (UniformPlanConfig × ReservedPlacement)
  | _, 0 => none
  | bv, fuel + 1 =>
    match (uniformPlanCandidates dest bv p).findSome? fun u =>
        (placePlan segVars layoutBitVars copSlots bv u).map (u, ·) with
    | some x => some x
    | none => resolveUniformPlanGo dest segVars layoutBitVars copSlots p (bv + 1) fuel

/-- Exact `select_uniform_plan` search at `PlanChoice::Table(dest)` over
`bv ∈ [max layoutBitVars 16 .. 40]`. -/
def resolveUniformPlan (dest : Destination) (segVars layoutBitVars copSlots : Nat) (p : BinZkProfile) :
    Option (UniformPlanConfig × ReservedPlacement) :=
  let minBits := max layoutBitVars 16
  resolveUniformPlanGo dest segVars layoutBitVars copSlots p minBits (41 - minBits)

/-! ## 2. `WordClaim` & Bound `BinPcs` Opening Delegating to `BinPcsVerify` -/

structure WordClaim where
  terms : List (Nat × E)
  value : E
  deriving DecidableEq

namespace WordClaim

/-- `V~(r) = ∑_j weight_j * eq(r, word_j)`. -/
def mle (wc : WordClaim) (r : List E) : E :=
  wc.terms.foldl (fun acc (idx, w) => add acc (mul w (eqAtIndex r idx))) zero

def indexMask (wc : WordClaim) : Nat :=
  wc.terms.foldl (fun m (idx, _) => m ||| idx) 0

def valid (r : Row) (numClaims : Nat) (wc : WordClaim) : Bool :=
  decide (numClaims < 1024) &&
  wc.terms.all (fun (i, _) => decide (i < 2 ^ wordVars r)) &&
  decide (popcountNat wc.indexMask ≤ 22)

end WordClaim

def sumcheckOkWithWords (r : Row) (claims : List (Claim E)) (wc : Option WordClaim)
    (pf : BinPcsVerify.Proof) (c : Coins) : Bool :=
  let tf := totalFolds r
  let rp := c.rs.map Prod.fst
  let etaPow := (List.range claims.length).foldl (fun p _ => mul p c.eta) one
  let sig0 := sigmaOf pf claims.length c.eta c.alpha
  let sig := match wc with | none => sig0 | some w => add sig0 (mul etaPow w.value)
  let w0 := wEvalOf claims c.eta c.alpha rp
  let wAll := match wc with | none => w0 | some w => add w0 (mul etaPow (w.mle rp))
  decide (claimGo pf tf 0 sig c.rs = mul (finalEvalOf r.finalVars pf.final (rp.drop tf)) wAll)

def wcBad (r : Row) (numClaims : Nat) : Option WordClaim → Bool
  | none => false
  | some w => !w.valid r numClaims

/-- Bound `BinPcs` verifier (`verify_bound_with_words`) delegating every check and the entire query
phase directly to `Dsig.Spine.BinPcsVerify`; its coins are `BinPcsVerify.coinsBound`. -/
def verifyBoundWithWords [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E))
    (wc : Option WordClaim) (pf : BinPcsVerify.Proof) (t : Transcript) : Except Err Unit :=
  if claimsBad r claims then .error .claims else
  if wcBad r claims.length wc then .error .claims else
  if shapeBad r claims pf then .error .shape else
  let c := coinsBound (.turboShake r.target.digestBytes) r pf t
  if !colsOk claims pf then .error .ringSwitch else
  if !sumcheckOkWithWords r claims wc pf c then .error .sumcheck else
  if r.powBits = 0 ∧ pf.nonce ≠ 0 then .error .shape else
  if c.powWord % 2 ^ r.powBits != 0 then .error .pow else
  if !pf.canopies.isEmpty then .error .shape else
  queryPhase (.turboShake r.target.digestBytes) r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx

/-! ## 3. End-to-End Executable `ZKU1` `SlabCircuit` Byte Verifier -/

inductive Zku1Err
  | unsupportedCircuit
  | circuitWf
  | pubIoLen
  | decode
  | profileMismatch
  | planSize
  | wordAndShape
  | wordAndCheck
  | wiringShape
  | wiringCheck
  | batchShape
  | batchCheck
  | maskFold
  | uniformClaim
  | pcs (e : Err)
  deriving DecidableEq, Repr

def drawExts [Permutation] : Nat → Transcript → List E × Transcript
  | 0, t => ([], t)
  | n + 1, t =>
    let (x, t1) := t.challengeExt
    let (xs, t2) := drawExts n t1
    (x :: xs, t2)

def recordZero (h : Hid) (qs : Array SparseQuery) : Option (Array SparseQuery) :=
  if h.isPublic then
    if h.c == zero then some qs else none
  else
    some (qs.push ⟨h.terms, h.c⟩)

def replayOuterDeg3 [Permutation] : List (List E) → Nat → Hid → Transcript → Option (List E × Hid × Nat × Transcript)
  | [], slot, claim, t => some ([], claim, slot, t)
  | m :: ms, slot, claim, t =>
    match m with
    | [m0, m2, m3] =>
      let t1 := t.absorbExts [m0, m2, m3]
      let (r, t2) := t1.challengeExt
      let nextClaim := reduceRoundDeg3 claim (Hid.padded m0 slot) (Hid.padded m2 (slot + 1)) (Hid.padded m3 (slot + 2)) r
      match replayOuterDeg3 ms (slot + 3) nextClaim t2 with
      | none => none
      | some (rs, fin, slot', t3) => some (r :: rs, fin, slot', t3)
    | _ => none

def replayQuad [Permutation] : List (E × E) → Nat → Hid → Transcript → List E × Hid × Nat × Transcript
  | [], slot, claim, t => ([], claim, slot, t)
  | (c0, c2) :: ms, slot, claim, t =>
    let t1 := t.absorbExts [c0, c2]
    let (r, t2) := t1.challengeExt
    let nextClaim := reduceQuadRound claim (Hid.padded c0 slot) (Hid.padded c2 (slot + 1)) r
    let (rs, fin, slot', t3) := replayQuad ms (slot + 2) nextClaim t2
    (r :: rs, fin, slot', t3)

def foldBankQueries [Permutation] (rp : ReservedPlacement) (numMasks : Nat) (qs : Array SparseQuery)
    (t : Transcript) : Option (Option WordClaim × Transcript) :=
  if qs.isEmpty then some (none, t) else
  let (lam, t1) := t.challengeExt
  let init : Array E := Array.replicate numMasks zero
  let res := qs.foldl (fun (st : Option (Array E × E × E)) q =>
    match st with
    | none => none
    | some (coeffs, val, pow) =>
      let coeffsOpt := q.terms.foldl (fun (co : Option (Array E)) (s, c) =>
        match co with
        | none => none
        | some arr =>
          if s < numMasks then some (arr.set! s (add (arr.getD s zero) (mul pow c)))
          else none) (some coeffs)
      match coeffsOpt with
      | none => none
      | some arr' => some (arr', add val (mul pow q.value), mul pow lam)) (some (init, zero, one))
  match res with
  | none => none
  | some (coeffs, val, _) =>
    let termsRev := (List.range numMasks).foldl (fun (acc : List (Nat × E)) s =>
      let c := coeffs.getD s zero
      if c == zero then acc else
      let w0 := c
      let w1 := mulY w0
      let w2 := mulY w1
      let w3 := mulY w2
      let w4 := mulY w3
      (bankWordIndex rp (5 * s + 4), w4) ::
      (bankWordIndex rp (5 * s + 3), w3) ::
      (bankWordIndex rp (5 * s + 2), w2) ::
      (bankWordIndex rp (5 * s + 1), w1) ::
      (bankWordIndex rp (5 * s), w0) :: acc) []
    let terms := termsRev.reverse
    if terms.isEmpty then
      if val == zero then some (none, t1) else none
    else some (some ⟨terms, val⟩, t1)

def linBoundedBool (n : Nat) (lin : SlabLin) : Bool :=
  lin.terms.all fun (idx, _) => decide (idx < n)

def blockWfBool (n : Nat) (b : UniformRowBlock) : Bool :=
  let refsOk := b.refs.all fun
    | .index => true
    | .affine off stride =>
      if b.count == 0 then true else decide (off + (b.count - 1) * stride < n)
  let codes := b.refs.length
  let rowsOk := b.templateAndRows.all fun r =>
    linBoundedBool codes r.a && linBoundedBool codes r.b && linBoundedBool codes r.c
  refsOk && rowsOk

def circuitSupportedBool (c : SlabCircuit) : Bool :=
  c.mulRows.isEmpty && c.shoutTables.isEmpty && c.shoutReads.isEmpty &&
  c.blocks.all fun b => b.templateShoutReads.isEmpty

def circuitWfBool (c : SlabCircuit) : Bool :=
  c.pubIoWords.all (fun i => decide (i < c.numWords)) &&
  c.andRows.all (fun r => linBoundedBool c.numWords r.a && linBoundedBool c.numWords r.b && linBoundedBool c.numWords r.c) &&
  c.blocks.all (blockWfBool c.numWords)

/-- Values read during a successful execution, before collapsing the sparse mask queries.
The wiring residual is the public target plus the received padded sum. The outer target
is the weighted gate value, independent of the running sum-check claim. -/
structure StatementReplay where
  gamma : E
  tau : List E
  rho : List E
  outerTarget : Hid
  wiringResidual : Hid
  queries : Array SparseQuery
  numMasks : Nat
  beforeFold : Transcript

structure Zku1Verified where
  wire : SlabProofWire
  profile : BinZkProfile
  plan : UniformPlanConfig
  reserved : ReservedPlacement
  rBatch : List E
  codeClaim : Claim E
  codeWordClaim : Option WordClaim
  tPcs : Transcript
  replay : StatementReplay

/-- The statement a slab-circuit proof binds (Rust `LoadedSlabCircuit::statement_bytes`): the
bytes of `Dsig.Verifier.SlabStatement.statementWords` at the circuit's 50-byte digest, whole
little-endian words. -/
def statementBytesOf (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray) : Bytes :=
  let slbc := encodeSlabCircuitSlbc c
  let digest50 := turboShake256List slbc.data.toList 0x22 50
  Dsig.Verifier.SlabStatement.wordsBytes
    (Dsig.Verifier.SlabStatement.statementWords digest50 pubIo.toList context.data.toList)

def runWiringCoprocessor [Permutation] (wiring : WiringSpec) (segVars layoutBitVars wordSlots : Nat)
    (wirPf : HiddenProofWire WiringProofWire) (claims1 : List (List E × Hid))
    (qs3 : Array SparseQuery) (t : Transcript) :
    Except Zku1Err (List (List E × Hid) × Array SparseQuery × Transcript × Hid) :=
  if !wirPf.products.isEmpty || !wirPf.cross.isEmpty || !wirPf.opened.isEmpty then
    .error .wiringShape
  else
  let t := (t.absorbWord 1).absorbBytes (wiringHeaderBytes wiring)
  if wiring.isEmpty then
    if !wirPf.inner.parts.isEmpty then .error .wiringShape
    else .ok (claims1, qs3, t, Hid.const zero)
  else
    let (wBlocks, mu) := placeWiringBlocks wiring
    let (rW, t) := drawExts mu t
    match wirPf.inner.parts with
    | [part0] =>
      if part0.rounds.length != segVars then .error .wiringShape else
      let t := t.absorbExt part0.sum
      let hSum := Hid.padded part0.sum wordSlots
      let tgt := wiringTarget wiring wBlocks rW
      match recordZero (Hid.add (Hid.const tgt) hSum) qs3 with
      | none => .error .wiringCheck
      | some qs4 =>
        let (wPt, wClaim, wSlot, t) := replayQuad part0.rounds (wordSlots + 1) hSum t
        let t := t.absorbExt part0.value
        let hWVal := Hid.padded part0.value wSlot
        let fullPt := wPt ++ List.replicate (layoutBitVars - segVars) zero
        let wAt := wiringWeightAtRho wiring wBlocks rW fullPt
        match recordZero (Hid.add wClaim (Hid.scale hWVal wAt)) qs4 with
        | none => .error .wiringCheck
        | some qs5 => .ok (claims1 ++ [(fullPt, hWVal)], qs5, t, Hid.add (Hid.const tgt) hSum)
    | _ => .error .wiringShape

def runCoprocessorsAndBatch [Permutation] (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray)
    (wire : SlabProofWire) (prof : BinZkProfile) (plan : UniformPlanConfig)
    (reserved : ReservedPlacement) (segVars layoutBitVars rowVars wordSlots copSlots : Nat)
    (rl : RowLayoutInfo) (wiring : WiringSpec) :
    Except Zku1Err (List E × Claim E × Option WordClaim × Transcript × StatementReplay) :=
  let wordSends := 3 * (6 + rowVars) + 3 + 2 * segVars + 1
  let wiringSlots := copSlots - wordSlots
  let numMasks := copSlots + 2 * plan.row.bitVars
  let stmt := statementBytesOf c pubIo context
  let t := Transcript.new (lbl "dsig-slab/slab-circuit/transcript/v1")
  let t := t.absorbBytes (lbl "dsig-spine/zk/pcs/uniform/v1")
  let t := t.absorbWords plan.descriptorWords
  let t := t.absorbWords [plan.uniformRows, plan.padBits, numMasks]
  let t := t.absorbWords [2, 1, 1, wordSlots - 1, 1, 1, wiringSlots - 1]
  let t := t.absorbWords [layoutBitVars, 1, 5, leNat (lbl "words"), segVars, 0, 0]
  let t := t.absorbBytes stmt
  let t := t.absorbWord prof.id
  let t := t.absorbDigest prof.digestBytes wire.opening.root
  -- Coprocessor 0: `WordAndCo`
  let andPf := wire.andProof
  if andPf.inner.outer.length != 6 + rowVars || andPf.inner.inner.length != segVars ||
     andPf.products.length != 1 || andPf.cross.length != 1 || andPf.opened.length != 1 then
    .error .wordAndShape
  else
  let t := (t.absorbWord 0).absorbWord 0
  let (tauJ, t) := drawExts 6 t
  let (tauI, t) := drawExts rowVars t
  match replayOuterDeg3 andPf.inner.outer 0 (Hid.const zero) t with
  | none => .error .wordAndShape
  | some (rOuter, fOuter, slot1, t) =>
    let (f0, f1, f2) := andPf.inner.finals
    let t := t.absorbExts [f0, f1, f2]
    let hA := Hid.padded f0 slot1
    let hB := Hid.padded f1 (slot1 + 1)
    let hC := Hid.padded f2 (slot1 + 2)
    let prodWire := Hid.padded (andPf.products.headD zero) wordSends
    let gate := Hid.add prodWire hC
    let (gamma, t) := t.challengeExt
    let rJ := rOuter.take 6
    let rI := rOuter.drop 6
    let eEval := mul (eqEval tauJ rJ) (evalIDot c rl tauI rI)
    match recordZero (Hid.add fOuter (Hid.scale gate eEval)) #[] with
    | none => .error .wordAndCheck
    | some qs1 =>
      let eqRJ := eqTable rJ
      let constSum := computeConstSum c rl eqRJ rI gamma
      let g2 := mul gamma gamma
      let innerStart := Hid.add (Hid.add (Hid.add hA (Hid.scale hB gamma)) (Hid.scale hC g2)) (Hid.const constSum)
      let (rho, fInner, slot2, t) := replayQuad andPf.inner.inner (slot1 + 3) innerStart t
      let t := t.absorbExt andPf.inner.segVal
      let hVal := Hid.padded andPf.inner.segVal slot2
      let eqRhoJ := eqTable (rho.take 6)
      let wRho := evalStepWeight c rl eqRJ rI eqRhoJ (rho.drop 6) gamma
      match recordZero (Hid.add fInner (Hid.scale hVal wRho)) qs1 with
      | none => .error .wordAndCheck
      | some qs2 =>
        let t := (t.absorbExts andPf.products).absorbExts andPf.cross
        let (eProd, t) := t.challengeExt
        let t := t.absorbExts andPf.opened
        let zProd := andPf.opened.headD zero
        let cross0 := andPf.cross.headD zero
        let opens := Hid.add (Hid.add (Hid.scale hA eProd) (Hid.slot (wordSends + 1))) (Hid.const zProd)
        let ties := Hid.add (Hid.add (Hid.scale hB zProd) (Hid.scale prodWire eProd)) (Hid.padded cross0 (wordSends + 2))
        match recordZero opens qs2 >>= recordZero ties with
        | none => .error .wordAndCheck
        | some qs3 =>
          let andPt := rho ++ List.replicate (layoutBitVars - segVars) zero
          let claims1 : List (List E × Hid) := [(andPt, hVal)]
          -- Coprocessor 1: `Wiring` (`pubIoWords`)
          match runWiringCoprocessor wiring segVars layoutBitVars wordSlots wire.wiringProof claims1 qs3 t with
          | .error e => .error e
          | .ok (claimsAll, qsAll, t, publicDiff) =>
            -- Padded Claim Batch
            let batch := wire.opening.batch
            if batch.rounds.length != plan.row.bitVars then .error .batchShape else
            let t := t.absorbWord claimsAll.length
            let t := claimsAll.foldl (fun tr (_, h) => tr.absorbExt h.c) t
            let (gammaB, t) := t.challengeExt
            let gammas := powList claimsAll.length one gammaB
            let bStart := (claimsAll.zip gammas).foldl (fun acc ((_, h), g) => Hid.add acc (Hid.scale h g)) (Hid.const zero)
            let (rBatch, bFin, _, t) := replayQuad batch.rounds copSlots bStart t
            let wAtBatch := (claimsAll.zip gammas).foldl
              (fun acc ((z, _), g) => add acc (mul g (reservedTermsWeightAt reserved z rBatch))) zero
            let t := t.absorbExt batch.value
            match recordZero (Hid.add bFin (Hid.const (mul batch.value wAtBatch))) qsAll with
            | none => .error .batchCheck
            | some qsFinal =>
              match foldBankQueries reserved numMasks qsFinal t with
              | none => .error .maskFold
              | some (wcOpt, tPcs) =>
                let wcOk := match wcOpt with
                  | none => true
                  | some wc => wc.terms.all fun (i, _) =>
                      decide (i < 2 ^ BinPcsVerify.wordVars plan.row) && !plan.isUniform i
                if !wcOk then .error .uniformClaim else
                let codeClaim : Claim E := (plan.codePoint rBatch, batch.value)
                let codeWc := wcOpt.map fun wc =>
                  ⟨wc.terms.map fun (i, w) => (plan.codeIndex i, w), wc.value⟩
                .ok (rBatch, codeClaim, codeWc, tPcs,
                  ⟨gamma, tauJ ++ tauI, rOuter, Hid.scale gate eEval, publicDiff, qsFinal, numMasks, t⟩)

def profileMismatchBool (req : Option BinZkProfile) (prof : BinZkProfile) : Bool :=
  match req with
  | none => false
  | some rp => rp != prof

/-- Replay through the handoff to the opening. The record contains inputs
to the PCS verifier. Success here alone does not certify the opening. -/
def prepareUniformSlabZk [Permutation] (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray)
    (reqProfile : Option BinZkProfile) (dest : Destination) (proofBytes : ByteArray) :
    Except Zku1Err Zku1Verified :=
  if !circuitSupportedBool c then .error .unsupportedCircuit else
  if !circuitWfBool c then .error .circuitWf else
  if pubIo.size != c.pubIoWords.length then .error .pubIoLen else
  match decodeSlabProofWire proofBytes.data.toList with
  | none => .error .decode
  | some wire =>
    match BinZkProfile.ofId? wire.opening.profileId with
    | none => .error .profileMismatch
    | some prof =>
      if profileMismatchBool reqProfile prof then .error .profileMismatch else
      let wordVarsC := ceilLog2 (max c.numWords 1)
      let segVars := 6 + wordVarsC
      let layoutBitVars := max segVars 13
      let rl := rowLayoutOf c
      let rowVars := ceilLog2 (max rl.totalSpan 1)
      let wiring := wiringOfPubIo c.pubIoWords pubIo
      let wordSends := 3 * (6 + rowVars) + 3 + 2 * segVars + 1
      let wordSlots := wordSends + 3
      let wiringSends := if wiring.isEmpty then 0 else 2 * segVars + 2
      let wiringSlots := max wiringSends 1
      let copSlots := wordSlots + wiringSlots
      match resolveUniformPlan dest segVars layoutBitVars copSlots prof with
      | none => .error .planSize
      | some (plan, reserved) =>
        match runCoprocessorsAndBatch c pubIo context wire prof plan reserved
            segVars layoutBitVars rowVars wordSlots copSlots rl wiring with
        | .error e => .error e
        | .ok (rBatch, codeClaim, codeWc, tPcs, replay) =>
          .ok ⟨wire, prof, plan, reserved, rBatch, codeClaim, codeWc, tPcs, replay⟩

/-- Full executable verifier returning either a structured refusal reason or the verified
transcript/PCS witness; `dest` is the destination the protocol fixes on both sides (Rust
`prove_slab_circuit*` / `verify_slab_circuit*` at `PlanChoice::Table(dest)`). -/
def verifyUniformSlabZkWith [Permutation] (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray)
    (reqProfile : Option BinZkProfile) (dest : Destination) (proofBytes : ByteArray) :
    Except Zku1Err Zku1Verified :=
  match prepareUniformSlabZk c pubIo context reqProfile dest proofBytes with
  | .error e => .error e
  | .ok v =>
    match verifyBoundWithWords v.plan.row v.wire.opening.root [v.codeClaim]
        v.codeWordClaim v.wire.opening.pcs v.tPcs with
    | .error e => .error (.pcs e)
    | .ok () => .ok v

theorem verified_iff_prepared [Permutation] {c : SlabCircuit} {pubIo : Array UInt64}
    {ctx : ByteArray} {req : Option BinZkProfile} {dest : Destination} {bs : ByteArray}
    {v : Zku1Verified} :
    verifyUniformSlabZkWith c pubIo ctx req dest bs = .ok v ↔
    prepareUniformSlabZk c pubIo ctx req dest bs = .ok v ∧
    verifyBoundWithWords v.plan.row v.wire.opening.root [v.codeClaim]
      v.codeWordClaim v.wire.opening.pcs v.tPcs = .ok () := by
  constructor
  · intro h
    unfold verifyUniformSlabZkWith at h
    split at h; · cases h
    split at h; · cases h
    cases h
    exact ⟨by assumption, by assumption⟩
  · rintro ⟨pre, pcs⟩
    rw [verifyUniformSlabZkWith, pre]
    simp only [pcs]

/-- **Executable byte-level hiding `ZKU1` `SlabCircuit` verifier (`verifyUniformSlabZkBytes`).** -/
def verifyUniformSlabZkBytes [Permutation] (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (proofBytes : ByteArray) : Bool :=
  (verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes).isOk

/-! ## 4. Soundness Theorems & Negative Teeth (`#assert_std_axioms`) -/

theorem UniformPlanConfig.planShapeValid_iff (u : UniformPlanConfig) :
    u.planShapeValid = true ↔
      u.row.folds ≠ [] ∧
      u.f0 ≤ u.row.shape.wordVars ∧
      16 ≤ u.uniformRows ∧
      u.uniformRows < u.rows ∧
      u.padBits < 64 ∧
      u.padBits < u.rowBits ∧
      u.row.queries ≤ 2 ^ u.padBits ∧
      5 ≤ u.padNull ∧
      (u.checkShape 1 u.row.queries).isSome = true := by
  unfold UniformPlanConfig.planShapeValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    and_assoc]

theorem UniformPlanConfig.planValid_iff (u : UniformPlanConfig) :
    u.planValid = true ↔
      u.row.folds ≠ [] ∧
      u.f0 ≤ u.row.shape.wordVars ∧
      16 ≤ u.uniformRows ∧
      u.uniformRows < u.rows ∧
      u.padBits < 64 ∧
      u.padBits < u.rowBits ∧
      u.row.queries ≤ 2 ^ u.padBits ∧
      5 ≤ u.padNull ∧
      (u.checkShape 1 u.row.queries).isSome = true :=
  UniformPlanConfig.planShapeValid_iff u

theorem UniformPlanConfig.planDeployableValid_iff (u : UniformPlanConfig) :
    u.planDeployableValid = true ↔
      u.planShapeValid = true ∧
      (u.row ∈ shippedRows ∨ u.row ∈ hidingRows ∨ u.row ∈ everydayHidingChainRows ∨
        u.row ∈ everydayHidingOffchainRows ∨ u.row ∈ commonHidingChainRows ∨
        u.row ∈ commonHidingOffchainRows) ∧
      u.row.meets = true ∧
      u.uniformRows = 16 ∧
      u.padBits = ceilLog2 (u.row.queries + 2) := by
  unfold UniformPlanConfig.planDeployableValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem UniformPlanConfig.planDeployableValid_implies_specValid (u : UniformPlanConfig)
    (h : u.planDeployableValid = true) :
    u.toUniformPlanSpec.Valid ∧ u.row.meets = true ∧ u.row.OpeningSound := by
  obtain ⟨hsh, _, hmeets, _, _⟩ := (UniformPlanConfig.planDeployableValid_iff u).mp h
  have hiff := (UniformPlanConfig.planShapeValid_iff u).mp hsh
  have h320 : u.row.target.fieldBits ≤ 320 := u.row.target.fieldBits_le_320
  refine ⟨⟨Row.openingSound_of_meets hmeets, hiff.2.1, hiff.2.2.1, hiff.2.2.2.1, hiff.2.2.2.2.2.1, h320⟩,
    hmeets, Row.openingSound_of_meets hmeets⟩

theorem mkPlanFromRow_valid (r : Row) (tTag : Nat) (u : UniformPlanConfig)
    (h : mkPlanFromRow r tTag = some u) :
    u.planShapeValid = true ∧ u.uniformRows = 16 ∧
      r.shape.proximity.isSome = true ∧ r.levelOk = true := by
  unfold mkPlanFromRow at h
  dsimp only at h
  split at h
  · rename_i hv
    simp only [Bool.and_eq_true] at hv
    injection h with hEq
    subst hEq
    exact ⟨hv.1.1, rfl, hv.1.2, hv.2⟩
  · cases h

theorem uniformPlanForSlab128_valid (bv : Nat) (p : BinZkProfile) (u : UniformPlanConfig)
    (h : uniformPlanForSlab128 bv p = some u) :
    u.planShapeValid = true ∧ u.uniformRows = 16 ∧
      u.row.shape.proximity.isSome = true ∧ u.row.levelOk = true := by
  have wrap (r0 : Row) (t0 : Nat) (h0 : mkPlanFromRow r0 t0 = some u) :
      u.planShapeValid = true ∧ u.uniformRows = 16 ∧
        u.row.shape.proximity.isSome = true ∧ u.row.levelOk = true := by
    have hEqRow : u.row = r0 := by
      unfold mkPlanFromRow at h0; dsimp only at h0; split at h0
      · injection h0 with he; subst he; rfl
      · cases h0
    obtain ⟨h1, h2, h3, h4⟩ := mkPlanFromRow_valid r0 t0 u h0
    rw [hEqRow]; exact ⟨h1, h2, h3, h4⟩
  unfold uniformPlanForSlab128 at h
  dsimp only at h
  split at h
  · rename_i u' hOpt
    injection h with hEq
    subst hEq
    cases p <;> simp only at hOpt
    · split at hOpt
      · exact wrap _ _ hOpt
      · cases hOpt
    · split at hOpt
      · exact wrap _ _ hOpt
      · cases hOpt
    · split at hOpt
      · exact wrap _ _ hOpt
      · cases hOpt
    · split at hOpt
      · exact wrap _ _ hOpt
      · cases hOpt
  · split at h <;> first | exact wrap _ _ h | cases h

theorem uniformPlanCandidates_valid (dest : Destination) (bv : Nat) (p : BinZkProfile)
    (u : UniformPlanConfig) (h : u ∈ uniformPlanCandidates dest bv p) :
    u.planShapeValid = true ∧ u.uniformRows = 16 ∧
      u.row.shape.proximity.isSome = true ∧ u.row.levelOk = true := by
  unfold uniformPlanCandidates at h
  dsimp only at h
  split at h
  · exact uniformPlanForSlab128_valid bv _ u (Option.mem_toList.mp h)
  · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp h
    have hEqRow : u.row = r := by
      unfold mkPlanFromRow at hr; dsimp only at hr; split at hr
      · injection hr with he; subst he; rfl
      · cases hr
    obtain ⟨h1, h2, h3, h4⟩ := mkPlanFromRow_valid r _ u hr
    rw [hEqRow]; exact ⟨h1, h2, h3, h4⟩

theorem placePlan_popcount {segVars layoutBitVars copSlots bv : Nat} {u : UniformPlanConfig}
    {rp : ReservedPlacement} (h : placePlan segVars layoutBitVars copSlots bv u = some rp) :
    popcountNat (bankIndexMask rp) ≤ 22 := by
  obtain ⟨rp', _, hif⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : popcountNat (bankIndexMask rp') ≤ 22
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Option.some_inj] at hif
    subst hif
    exact hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hif
    cases hif

theorem resolveUniformPlanGo_valid (dest : Destination) (segVars layoutBitVars copSlots : Nat)
    (p : BinZkProfile) :
    ∀ (fuel bv : Nat) (u : UniformPlanConfig) (rp : ReservedPlacement),
      resolveUniformPlanGo dest segVars layoutBitVars copSlots p bv fuel = some (u, rp) →
      u.planShapeValid = true ∧ u.uniformRows = 16 ∧
        u.row.shape.proximity.isSome = true ∧ u.row.levelOk = true ∧
        popcountNat (bankIndexMask rp) ≤ 22
  | 0, _, _, _, h => by cases h
  | fuel + 1, bv, u, rp, h => by
    unfold resolveUniformPlanGo at h
    split at h
    · rename_i x hx
      injection h with hEq
      subst hEq
      obtain ⟨u', hu', hmap⟩ := List.exists_of_findSome?_eq_some hx
      obtain ⟨rp', hrp', hpair⟩ := Option.map_eq_some_iff.mp hmap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hv, hj, hprox, hlvl⟩ := uniformPlanCandidates_valid dest bv p _ hu'
      exact ⟨hv, hj, hprox, hlvl, placePlan_popcount hrp'⟩
    · exact resolveUniformPlanGo_valid dest segVars layoutBitVars copSlots p fuel (bv + 1) u rp h

theorem resolveUniformPlan_valid (dest : Destination) (segVars layoutBitVars copSlots : Nat)
    (p : BinZkProfile) (u : UniformPlanConfig) (rp : ReservedPlacement)
    (h : resolveUniformPlan dest segVars layoutBitVars copSlots p = some (u, rp)) :
    u.planShapeValid = true ∧ u.uniformRows = 16 ∧ 5 ≤ u.padNull ∧
      (u.checkShape 1 u.row.queries).isSome = true ∧
      u.row.shape.proximity.isSome = true ∧ u.row.levelOk = true ∧
      popcountNat (bankIndexMask rp) ≤ 22 := by
  obtain ⟨hv, hj, hprox, hlvl, hpc⟩ := resolveUniformPlanGo_valid dest segVars layoutBitVars copSlots p _ _ u rp h
  have hiff := (UniformPlanConfig.planShapeValid_iff u).mp hv
  exact ⟨hv, hj, hiff.2.2.2.2.2.2.2.1, hiff.2.2.2.2.2.2.2.2, hprox, hlvl, hpc⟩

theorem wcBad_eq_false_iff (r : Row) (n : Nat) (wc : Option WordClaim) :
    wcBad r n wc = false ↔ ∀ w, wc = some w → w.valid r n = true := by
  cases wc with
  | none => simp [wcBad]
  | some w => simp [wcBad]

/-- Direct delegation theorem: when `wc = none` and the post-binding transcripts agree,
`verifyBoundWithWords` is identically `Dsig.Spine.BinPcsVerify.verify`. -/
theorem verifyBoundWithWords_none_eq_binPcsVerify [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : BinPcsVerify.Proof) (t tBare : Transcript)
    (hAlign : bindBound t = bindStatement (.turboShake r.target.digestBytes) r root claims tBare) :
    verifyBoundWithWords r root claims none pf t = BinPcsVerify.verify (.turboShake r.target.digestBytes) r root claims pf tBare := by
  unfold verifyBoundWithWords BinPcsVerify.verify BinPcsVerify.verifyAt wcBad
  simp only [Bool.false_eq_true, ↓reduceIte, coinsBound_eq_coins _ r root claims pf t tBare hAlign]
  rfl

/-- Without a word claim, `verifyBoundWithWords` is the bound verifier `BinPcsVerify.verifyBound`. -/
theorem verifyBoundWithWords_none_eq_verifyBound [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : BinPcsVerify.Proof) (t : Transcript) :
    verifyBoundWithWords r root claims none pf t = BinPcsVerify.verifyBound (.turboShake r.target.digestBytes) r root claims pf t := by
  unfold verifyBoundWithWords BinPcsVerify.verifyBound BinPcsVerify.verifyAt wcBad sumcheckOkWithWords BinPcsVerify.sumcheckOk
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Exact acceptance characterization of `verifyBoundWithWords`. -/
theorem verifyBoundWithWords_accept_iff [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E))
    (wc : Option WordClaim) (pf : BinPcsVerify.Proof) (t : Transcript) :
    verifyBoundWithWords r root claims wc pf t = .ok () ↔
      claimsBad r claims = false ∧
      (∀ w, wc = some w → w.valid r claims.length = true) ∧
      shapeBad r claims pf = false ∧
      colsOk claims pf = true ∧
      sumcheckOkWithWords r claims wc pf (coinsBound (.turboShake r.target.digestBytes) r pf t) = true ∧
      (r.powBits = 0 → pf.nonce = 0) ∧
      (coinsBound (.turboShake r.target.digestBytes) r pf t).powWord % 2 ^ r.powBits = 0 ∧
      pf.canopies = [] ∧
      queryPhase (.turboShake r.target.digestBytes) r root pf ((coinsBound (.turboShake r.target.digestBytes) r pf t).rs.take (totalFolds r)) pf.final (coinsBound (.turboShake r.target.digestBytes) r pf t).qIdx = .ok () := by
  unfold verifyBoundWithWords
  dsimp only
  constructor
  · intro h
    split at h; · cases h
    rename_i hcl
    split at h; · cases h
    rename_i hwc
    split at h; · cases h
    rename_i hsh
    split at h; · cases h
    rename_i hcols
    split at h; · cases h
    rename_i hsc
    split at h; · cases h
    rename_i hnz
    split at h; · cases h
    rename_i hpow
    split at h; · cases h
    rename_i hcan
    have hwcF : wcBad r claims.length wc = false := by simpa using hwc
    refine ⟨by simpa using hcl, (wcBad_eq_false_iff r claims.length wc).mp hwcF,
      by simpa using hsh, by simpa using hcols, by simpa using hsc,
      fun h0 => Classical.byContradiction fun hne => hnz ⟨h0, hne⟩,
      by simpa using hpow, by simpa [List.isEmpty_iff] using hcan, h⟩
  · rintro ⟨hcl, hwc, hsh, hcols, hsc, hnz, hpow, hcan, hq⟩
    have hwcF : wcBad r claims.length wc = false := (wcBad_eq_false_iff r claims.length wc).mpr hwc
    have hnzNot : ¬ (r.powBits = 0 ∧ pf.nonce ≠ 0) := fun ⟨h0, hne⟩ => hne (hnz h0)
    simp only [hcl, hwcF, hsh, hcols, hsc, hnzNot, hpow, hcan,
      Bool.false_eq_true, Bool.not_true, bne_self_eq_false, List.isEmpty_nil, ↓reduceIte]
    exact hq

/-- A decoded `ZKU1` opening names a profile, and its root is that profile's digest width. -/
theorem decodeZku1Opening_root_len (bs : Bytes) (op : Zku1OpeningWire)
    (h : decodeZku1Opening bs = some op) :
    ∃ p, BinZkProfile.ofId? op.profileId = some p ∧ op.root.length = p.digestBytes := by
  unfold decodeZku1Opening at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i prof hprof
  split at h; · cases h
  rename_i root s3 htake
  have hlen : root.length = prof.digestBytes := Dec.take_len htake
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with hOp
  subst hOp
  exact ⟨prof, hprof, hlen⟩

theorem decodeSlabProofWire_root_len (bs : Bytes) (w : SlabProofWire)
    (h : decodeSlabProofWire bs = some w) :
    ∃ p, BinZkProfile.ofId? w.opening.profileId = some p ∧ w.opening.root.length = p.digestBytes := by
  unfold decodeSlabProofWire at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h
    · split at h
      · split at h; · cases h
        split at h; · cases h
        split at h
        · split at h; · cases h
          rename_i op hop
          injection h with hw
          subst hw
          exact decodeZku1Opening_root_len _ op hop
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Main executable soundness bridge (`verifyUniformSlabZkBytes_accept_iff`):**
accepting `proofBytes` implies well-formed `SLP1` + `ZKU1` wire header (its root of the named profile's digest width), valid
`UniformPlan` shape (`J = 16`, `padNull ≥ 5`, `checkShape 1 queries = some _`), transcript-derived
challenges, passing `WordAndCo` / `Wiring` / `ClaimBatch` / bank-fold checks, and
`verifyBoundWithWords = .ok ()` (giving `colsOk`, `sumcheckOkWithWords`, grinding, `queryPhase = .ok ()`,
and `BinPcsVerify.verify = .ok ()` directly whenever `codeWordClaim = none`). -/
theorem verifyUniformSlabZkBytes_accept_iff [Permutation] (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (proofBytes : ByteArray) :
    verifyUniformSlabZkBytes c pubIo dest proofBytes = true ↔
      ∃ v : Zku1Verified,
        verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v ∧
        decodeSlabProofWire proofBytes.data.toList = some v.wire ∧
        (∃ p, BinZkProfile.ofId? v.wire.opening.profileId = some p ∧
          v.wire.opening.root.length = p.digestBytes) ∧
        v.plan.planValid = true ∧
        v.plan.uniformRows = 16 ∧
        5 ≤ v.plan.padNull ∧
        (v.plan.checkShape 1 v.plan.row.queries).isSome = true ∧
        verifyBoundWithWords v.plan.row v.wire.opening.root [v.codeClaim] v.codeWordClaim v.wire.opening.pcs v.tPcs = .ok () ∧
        colsOk [v.codeClaim] v.wire.opening.pcs = true ∧
        sumcheckOkWithWords v.plan.row [v.codeClaim] v.codeWordClaim v.wire.opening.pcs
          (coinsBound (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.pcs v.tPcs) = true ∧
        (coinsBound (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.pcs v.tPcs).powWord % 2 ^ v.plan.row.powBits = 0 ∧
        queryPhase (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root v.wire.opening.pcs
          ((coinsBound (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.pcs v.tPcs).rs.take (totalFolds v.plan.row))
          v.wire.opening.pcs.final (coinsBound (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.pcs v.tPcs).qIdx = .ok () ∧
        (∀ tBare, v.codeWordClaim = none →
          bindBound v.tPcs = bindStatement (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] tBare →
          BinPcsVerify.verify (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] v.wire.opening.pcs tBare = .ok ()) := by
  constructor
  · intro hAcc
    unfold verifyUniformSlabZkBytes at hAcc
    cases hRes : verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes with
    | error e => rw [hRes] at hAcc; cases hAcc
    | ok v =>
      refine ⟨v, rfl, ?_⟩
      obtain ⟨hW, hPcs⟩ := verified_iff_prepared.mp hRes
      unfold prepareUniformSlabZk at hW
      split at hW; · cases hW
      split at hW; · cases hW
      split at hW; · cases hW
      split at hW; · cases hW
      rename_i wire hDec
      split at hW; · cases hW
      rename_i prof hProf
      split at hW; · cases hW
      dsimp only at hW
      split at hW; · cases hW
      rename_i plan reserved hPlan
      split at hW; · cases hW
      rename_i rBatch codeClaim codeWc tPcs replay hCop
      injection hW with hvEq
      subst hvEq
      have hRoot := decodeSlabProofWire_root_len _ wire hDec
      obtain ⟨hPv, hJ, hPad, hSh, _, _, _⟩ := resolveUniformPlan_valid _ _ _ _ prof plan reserved hPlan
      obtain ⟨_, _, _, hCols, hSc, _, hPow, _, hQ⟩ :=
        (verifyBoundWithWords_accept_iff _ _ _ _ _ _).mp hPcs
      refine ⟨hDec, hRoot, hPv, hJ, hPad, hSh, hPcs, hCols, hSc, hPow, hQ, ?_⟩
      intro tBare hNone hAl
      dsimp only at hNone hAl ⊢
      rw [hNone] at hPcs
      rwa [verifyBoundWithWords_none_eq_binPcsVerify _ _ _ _ _ tBare hAl] at hPcs
  · rintro ⟨v, hOk, _⟩
    unfold verifyUniformSlabZkBytes
    rw [hOk]
    rfl

/-- Convert the verifier's `Array UInt64` public I/O buffer to `SlabCircuit.Sat`'s `List (BitVec 64)`. -/
def pubIoToBitVecs (pubIo : Array UInt64) : List (BitVec 64) :=
  pubIo.toList.map fun w => BitVec.ofNat 64 w.toNat

theorem verifyUniformSlabZkWith_pubIoLen [Permutation] (c : SlabCircuit) (pubIo : Array UInt64)
    (ctx : ByteArray) (req : Option BinZkProfile) (dest : Destination) (proofBytes : ByteArray)
    (v : Zku1Verified) (h : verifyUniformSlabZkWith c pubIo ctx req dest proofBytes = .ok v) :
    (pubIoToBitVecs pubIo).length = c.pubIoWords.length := by
  replace h := (verified_iff_prepared.mp h).1
  unfold prepareUniformSlabZk at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hLen
    simpa [pubIoToBitVecs] using hLen

/-! ### Reading the sparse mask equations at a single bank -/

open LawfulCommRing
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add ofLimb0_one)
open Dsig.Piop.Twist (scRun evalMle)

def bankDot (bank : Nat → E) : List (Nat × E) → E
  | [] => zero
  | (s, a) :: xs => add (mul a (bank s)) (bankDot bank xs)

def unmask (bank : Nat → E) (x : Hid) : E := add x.c (bankDot bank x.terms)

/-- The opening must cover the sparse queries before batching. A collision of the
random linear combination is a separate failure event. -/
def BankHolds (bank : Nat → E) (qs : Array SparseQuery) : Prop :=
  ∀ q ∈ qs, bankDot bank q.terms = q.value

private theorem bankDot_merge (bank : Nat → E) : ∀ xs ys,
    bankDot bank (Hid.mergeTerms xs ys) = add (bankDot bank xs) (bankDot bank ys)
  | [], ys => by rw [Hid.mergeTerms, bankDot, zero_add]
  | _ :: _, [] => by simp [Hid.mergeTerms, bankDot, add_zero]
  | (i, a) :: xs, (j, b) :: ys => by
    rw [Hid.mergeTerms]
    split
    · rename_i hij
      have : i = j := by simpa using hij
      subst j
      simp only [bankDot]
      rw [add_add_add_comm, ← right_distrib]
      split
      · rename_i hz
        have : add a b = zero := by simpa using hz
        rw [this, zero_mul, zero_add, bankDot_merge bank xs ys]
      · rw [bankDot, bankDot_merge bank xs ys]
    · split
      · rw [bankDot, bankDot_merge bank xs _]
        simp only [bankDot, add_assoc]
      · rw [bankDot, bankDot_merge bank _ ys, ← add_assoc, add_comm (mul b (bank j)), add_assoc]
        simp only [bankDot]
termination_by xs ys => xs.length + ys.length

private theorem unmask_add (bank : Nat → E) (x y : Hid) :
    unmask bank (Hid.add x y) = add (unmask bank x) (unmask bank y) := by
  simp only [unmask, Hid.add, bankDot_merge]
  exact add_add_add_comm _ _ _ _

private theorem unmask_scale (bank : Nat → E) (x : Hid) (k : E) :
    unmask bank (Hid.scale x k) = mul (unmask bank x) k := by
  unfold Hid.scale
  split
  · rename_i hz
    have : k = zero := by simpa using hz
    simp [this, unmask, Hid.const, bankDot, mul_zero, add_zero]
  · simp only [unmask, right_distrib]
    congr 1
    induction x.terms with
    | nil => simp [bankDot, zero_mul]
    | cons p ps ih =>
      obtain ⟨i, a⟩ := p
      simp only [List.filterMap_cons, bankDot, right_distrib]
      have hc : mul (mul a (bank i)) k = mul (mul a k) (bank i) := by
        rw [mul_assoc, mul_comm (bank i), mul_assoc]
      rw [hc]
      simp only [beq_iff_eq] at ih
      by_cases hz : mul a k = zero
      · simp [hz, zero_mul, zero_add, ih]
      · simp [hz, bankDot, ih]

@[simp] private theorem unmask_const (bank : Nat → E) (x : E) :
    unmask bank (Hid.const x) = x := add_zero _

@[simp] private theorem unmask_padded (bank : Nat → E) (x : E) (s : Nat) :
    unmask bank (Hid.padded x s) = add x (bank s) := by
  simp [unmask, Hid.padded, bankDot, one_mul, add_zero]

theorem recordZero_sound {bank : Nat → E} {h : Hid} {qs out : Array SparseQuery}
    (ok : recordZero h qs = some out) (valid : BankHolds bank out) :
    BankHolds bank qs ∧ unmask bank h = zero := by
  unfold recordZero Hid.isPublic at ok
  split at ok
  · rename_i hp
    split at ok
    · rename_i hz
      cases ok
      exact ⟨valid, by simp [unmask, List.isEmpty_iff.mp hp, bankDot, beq_iff_eq.mp hz, add_zero]⟩
    · cases ok
  · cases ok
    have hv := valid ⟨h.terms, h.c⟩ (by simp)
    refine ⟨fun q hq => valid q (by simp [hq]), ?_⟩
    change bankDot bank h.terms = h.c at hv
    rw [unmask, hv, BinPcsVerify.add_self]

/-- A unit error in even one private opening cannot satisfy the recorded equation. -/
#tooth wrong_pad_refused : ∀ (bank : Nat → E) (slot : Nat) (qs out : Array SparseQuery),
    recordZero (Hid.padded (add (bank slot) one) slot) qs = some out → ¬ BankHolds bank out := by
  intro bank slot qs out h hv
  have hz := (recordZero_sound h hv).2
  rw [unmask_padded, add_comm (bank slot), add_assoc, BinPcsVerify.add_self, add_zero] at hz
  exact LawfulIntegralDomain.zero_ne_one hz.symm


/-- For a fixed bank, the scalar combination of the sparse queries ordered as in the
fold. The word layout and a claim on a particular commitment are separate. -/
def sparseTest (bank : Nat → E) (qs : Array SparseQuery) (lam : E) : Bool :=
  decide (Dsig.Spine.rlc lam (qs.toList.map fun q => bankDot bank q.terms) =
    Dsig.Spine.rlc lam (qs.toList.map SparseQuery.value))

/-- A list of distinct successful folds longer than the residual degree certifies
every sparse equation, since the query array is fixed before the challenge. -/
theorem bankHolds_of_count {bank : Nat → E} {qs : Array SparseQuery}
    (S : List E) (nd : S.Nodup)
    (many : qs.size - 1 < (S.filter (sparseTest bank qs)).length) : BankHolds bank qs := by
  have same : qs.toList.map SparseQuery.value =
      qs.toList.map (fun q => bankDot bank q.terms) := by
    refine Classical.byContradiction fun bad => ?_
    have bound := Dsig.Spine.batch_bad_challenges_le _ _ (by simp) bad S nd
    rw [List.length_map, Array.length_toList] at bound
    exact Nat.not_le_of_lt many bound
  intro q hq
  exact (List.map_inj_left.mp same q (by simpa using hq)).symm

/-! ### Recovering the degree-three sum-check strategy from the masked wire -/

/-- A Lagrange numerator with the common denominator of the four binary-field nodes. -/
private def cubicBasis (a b c : E) : UniPoly E :=
  (UniPoly.mul ⟨[a, one]⟩ (UniPoly.mul ⟨[b, one]⟩ ⟨[c, one]⟩)).scale (ofLimb0 inv6GF64)

/-- The three values on the wire are at nodes 0, X, X+1. The previous claim fixes node 1. -/
def outerPoly (claim m0 m2 m3 : E) : UniPoly E :=
  let a : E := ofLimb0 (GF2_64.ofNat 2)
  let b : E := ofLimb0 (GF2_64.ofNat 3)
  ((cubicBasis one a b).scale m0 |>.add ((cubicBasis zero a b).scale (add claim m0))).add
    ((cubicBasis zero one b).scale m2 |>.add ((cubicBasis zero one a).scale m3))

private theorem outerPoly_eval (bank : Nat → E) (claim m0 m2 m3 : Hid) (r : E) :
    (outerPoly (unmask bank claim) (unmask bank m0) (unmask bank m2) (unmask bank m3)).eval r =
      unmask bank (reduceRoundDeg3 claim m0 m2 m3 r) := by
  simp only [outerPoly, cubicBasis, UniPoly.eval_add, UniPoly.eval_scale, UniPoly.eval_mul,
    reduceRoundDeg3, lagrangeDeg3, unmask_add, unmask_scale, mulG_eq]
  simp only [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero, mul_one, zero_add,
    add_comm r]

private theorem outerPoly_ok (claim m0 m2 m3 : E) :
    (outerPoly claim m0 m2 m3).coeffs.length ≤ 3 + 1 ∧
      add ((outerPoly claim m0 m2 m3).eval zero) ((outerPoly claim m0 m2 m3).eval one) = claim := by
  refine ⟨Nat.le_refl 4, ?_⟩
  let a : E := ofLimb0 (GF2_64.ofNat 2)
  let b : E := ofLimb0 (GF2_64.ofNat 3)
  have ab : mul (ofLimb0 inv6GF64) (mul a b) = (one : E) := by
    unfold a b
    rw [← ofLimb0_mul, ← ofLimb0_mul, mul_comm inv6GF64, show
      mul (GF2_64.ofNat 2) (GF2_64.ofNat 3) = GF2_64.ofNat 6 by decide, inv6GF64_spec, ofLimb0_one]
  have ba : mul (ofLimb0 inv6GF64) (mul b a) = (one : E) := by rw [mul_comm b, ab]
  have a1 : add a one = b := by
    unfold a b
    rw [← ofLimb0_one, ← ofLimb0_add, show add (GF2_64.ofNat 2) one = GF2_64.ofNat 3 by decide]
  have b1 : add b one = a := by rw [← a1, add_assoc, BinPcsVerify.add_self, add_zero]
  unfold a b at a1 b1 ab ba
  simp only [outerPoly, cubicBasis, UniPoly.eval_add, UniPoly.eval_scale, UniPoly.eval_mul]
  simp only [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero, mul_one, zero_add,
    one_mul, BinPcsVerify.add_self, zero_mul, a1, b1, ab, ba]
  rw [add_comm claim, ← add_assoc, BinPcsVerify.add_self, zero_add]

/-- A strategy on arbitrary challenge prefixes. Each round uses only its own three masked
entries, the bank and the claims obtained from challenges already drawn. -/
def outerStrategy (bank : Nat → E) : List (List E) → Nat → E → List E → UniPoly E
  | [x, y, z] :: ms, slot, claim, pref =>
    let p := outerPoly claim (add x (bank slot)) (add y (bank (slot + 1))) (add z (bank (slot + 2)))
    match pref with
    | [] => p
    | r :: rs => outerStrategy bank ms (slot + 3) (p.eval r) rs
  | _, _, _, _ => ⟨[]⟩

private theorem replayOuter_sc [Permutation] (bank : Nat → E) (ms : List (List E)) (slot : Nat) (claim : Hid)
    (t : Transcript) (rs : List E) (fin : Hid) (slot' : Nat) (t' : Transcript)
    (ok : replayOuterDeg3 ms slot claim t = some (rs, fin, slot', t'))
    (P : List E → UniPoly E) (pref : List E)
    (matchP : ∀ tail, P (pref ++ tail) = outerStrategy bank ms slot (unmask bank claim) tail) :
    scRun P (fun _ => 3) pref (unmask bank claim) rs = some (unmask bank fin) ∧
      rs.length = ms.length := by
  induction ms generalizing slot claim t rs pref with
  | nil =>
    rw [replayOuterDeg3] at ok
    cases ok
    exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    rcases m with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [replayOuterDeg3, reduceCtorEq] at ok
    split at ok
    · cases ok
    rename_i tail out next tr step
    cases ok
    have hP := matchP []
    rw [List.append_nil, outerStrategy] at hP
    rw [scRun, hP, ite_eq_left (outerPoly_ok _ _ _ _)]
    have heval := outerPoly_eval bank claim (Hid.padded x slot) (Hid.padded y (slot + 1))
      (Hid.padded z (slot + 2)) (t.absorbExts [x,y,z]).challengeExt.1
    simp only [unmask_padded] at heval
    rw [heval]
    have h := ih _ _ _ _ step (pref ++ [(t.absorbExts [x,y,z]).challengeExt.1]) (fun q => by
      rw [List.append_assoc, List.singleton_append, matchP, outerStrategy, ← heval])
    exact ⟨h.1, congrArg Nat.succ h.2⟩

private theorem drawExts_length [Permutation] (n : Nat) (t : Transcript) : (drawExts n t).1.length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [drawExts, List.length_cons, ih]

private theorem wiring_equations [Permutation] {wiring : WiringSpec} {segVars layoutBitVars wordSlots : Nat}
    {wirPf : HiddenProofWire WiringProofWire} {claims claims' : List (List E × Hid)}
    {qs qs' : Array SparseQuery} {t t' : Transcript} {diff : Hid} {bank : Nat → E}
    (h : runWiringCoprocessor wiring segVars layoutBitVars wordSlots wirPf claims qs t =
      .ok (claims', qs', t', diff)) (hv : BankHolds bank qs') :
    BankHolds bank qs ∧ unmask bank diff = zero := by
  unfold runWiringCoprocessor at h
  split at h; · cases h
  split at h
  · split at h; · cases h
    cases h
    exact ⟨hv, unmask_const _ _⟩
  dsimp only at h
  split at h
  case h_2 => cases h
  split at h; · cases h
  split at h; · cases h
  rename_i qs4 s4
  split at h; · cases h
  rename_i qs5 s5
  cases h
  exact recordZero_sound s4 (recordZero_sound s5 hv).1

def circuitRowVars (c : SlabCircuit) : Nat := ceilLog2 (max (rowLayoutOf c).totalSpan 1)

/-- The decoded public residual is zero and the actual masked cubic messages, unmasked at
the bank, pass the coefficient verifier at the Fiat–Shamir challenges with the independently
received weighted gate as terminal value. -/
def ReplayChecks (wire : SlabProofWire) (r : StatementReplay) (rowVars : Nat) (bank : Nat → E) : Prop :=
  unmask bank r.wiringResidual = zero ∧
  scRun (outerStrategy bank wire.andProof.inner.outer 0 zero) (fun _ => 3) [] zero r.rho =
    some (unmask bank r.outerTarget) ∧
  r.rho.length = 6 + rowVars ∧ r.tau.length = 6 + rowVars

/-- The exact sparse queries whose random combination was passed to the PCS verifier. -/
def Folded [Permutation] (r : StatementReplay) (plan : UniformPlanConfig) (rp : ReservedPlacement)
    (wc : Option WordClaim) (t : Transcript) : Prop :=
  ∃ raw, foldBankQueries rp r.numMasks r.queries r.beforeFold = some (raw, t) ∧
    wc = raw.map fun w => ⟨w.terms.map fun (i, a) => (plan.codeIndex i, a), w.value⟩

private theorem uniform_guard {α : Type} {b : Bool} {x y : α}
    (h : (if !b then Except.error Zku1Err.uniformClaim else .ok x) = .ok y) : x = y := by
  split at h
  · cases h
  · exact Except.ok.inj h

private theorem coprocessor_equations [Permutation] {c : SlabCircuit} {pubIo : Array UInt64} {ctx : ByteArray}
    {wire : SlabProofWire} {prof : BinZkProfile} {plan : UniformPlanConfig}
    {reserved : ReservedPlacement} {segVars layoutBitVars rowVars wordSlots copSlots : Nat}
    {rl : RowLayoutInfo} {wiring : WiringSpec} {rBatch : List E} {claim : Claim E}
    {wc : Option WordClaim} {t : Transcript} {r : StatementReplay}
    (h : runCoprocessorsAndBatch c pubIo ctx wire prof plan reserved
      segVars layoutBitVars rowVars wordSlots copSlots rl wiring = .ok (rBatch, claim, wc, t, r))
    : Folded r plan reserved wc t ∧
      ∀ bank, BankHolds bank r.queries → ReplayChecks wire r rowVars bank := by
  unfold runCoprocessorsAndBatch at h
  dsimp only at h
  split at h; · cases h
  rename_i shape
  split at h; · cases h
  rename_i rho fin slot t1 outer
  split at h; · cases h
  rename_i qs1 s1
  split at h; · cases h
  rename_i qs2 s2
  split at h; · cases h
  rename_i qs3 s3
  split at h; · cases h
  rename_i claims qs4 t4 diff wir
  split at h; · cases h
  split at h; · cases h
  rename_i qs5 s5
  split at h; · cases h
  rename_i raw tPcs fold
  have finished := uniform_guard h
  cases finished
  refine ⟨⟨raw, fold, rfl⟩, ?_⟩
  intro bank hv
  have h4 := (recordZero_sound s5 hv).1
  obtain ⟨h3, hpub⟩ := wiring_equations wir h4
  obtain ⟨qs, so, st⟩ := Option.bind_eq_some_iff.mp s3
  have h2 := (recordZero_sound so (recordZero_sound st h3).1).1
  have hz := (recordZero_sound s1 (recordZero_sound s2 h2).1).2
  rw [unmask_add] at hz
  have hclaim := add_right_cancel (hz.trans (BinPcsVerify.add_self _).symm)
  have hsc := replayOuter_sc bank _ _ _ _ _ _ _ _ outer
    (outerStrategy bank wire.andProof.inner.outer 0 zero) [] (by simp)
  rw [unmask_const, hclaim] at hsc
  have hlen : wire.andProof.inner.outer.length = 6 + rowVars := by
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at shape
    exact shape.1.1.1.1
  refine ⟨hpub, hsc.1, hsc.2.trans hlen, ?_⟩
  simp only [List.length_append, drawExts_length]

/-- The byte execution exposes its exact bank fold. There are no multiplication or
lookup rounds on this wire format. -/
theorem verifyUniformSlabZkWith_folded [Permutation] {c : SlabCircuit} {pubIo : Array UInt64}
    {ctx : ByteArray} {req : Option BinZkProfile} {dest : Destination} {proofBytes : ByteArray}
    {v : Zku1Verified}
    (h : verifyUniformSlabZkWith c pubIo ctx req dest proofBytes = .ok v)
    : Folded v.replay v.plan v.reserved v.codeWordClaim v.tPcs ∧
      (∀ bank, BankHolds bank v.replay.queries → ReplayChecks v.wire v.replay (circuitRowVars c) bank) ∧
      c.mulRows = [] ∧ c.allShoutReads = [] := by
  replace h := (verified_iff_prepared.mp h).1
  unfold prepareUniformSlabZk at h
  split at h; · cases h
  rename_i hs
  have supp : circuitSupportedBool c = true := by simpa using hs
  simp only [circuitSupportedBool, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at supp
  obtain ⟨⟨⟨hm, _⟩, hr⟩, hb⟩ := supp
  have noReads : c.allShoutReads = [] := by
    rw [SlabCircuit.allShoutReads, hr, List.append_nil]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨b, hmem, hx⟩ := List.mem_flatMap.mp hx
    simp [UniformRowBlock.unrollReads, hb b hmem] at hx
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  rename_i rBatch codeClaim codeWc tPcs r hCop
  cases h
  obtain ⟨folded, check⟩ := coprocessor_equations hCop
  exact ⟨folded, check, hm, noReads⟩

/-- Byte-level evaluation equations require only the sparse bank-opening contract.
There are no multiplication or lookup rounds on this wire format. -/
theorem verifyUniformSlabZkWith_equations [Permutation] {c : SlabCircuit} {pubIo : Array UInt64}
    {ctx : ByteArray} {req : Option BinZkProfile} {dest : Destination} {proofBytes : ByteArray}
    {v : Zku1Verified} {bank : Nat → E}
    (h : verifyUniformSlabZkWith c pubIo ctx req dest proofBytes = .ok v)
    (hv : BankHolds bank v.replay.queries) :
    ReplayChecks v.wire v.replay (circuitRowVars c) bank ∧
      c.mulRows = [] ∧ c.allShoutReads = [] := by
  obtain ⟨_, checks, hm, hs⟩ := verifyUniformSlabZkWith_folded h
  exact ⟨checks bank hv, hm, hs⟩

/-- With a proposed bank, acceptance gives the verifier equations or a particular failing
query from the very array combined into the accepted opening. -/
theorem verifyUniformSlabZkWith_replay_or_miss [Permutation] {c : SlabCircuit} {pubIo : Array UInt64}
    {ctx : ByteArray} {req : Option BinZkProfile} {dest : Destination} {proofBytes : ByteArray}
    {v : Zku1Verified} (h : verifyUniformSlabZkWith c pubIo ctx req dest proofBytes = .ok v)
    (bank : Nat → E) :
    Folded v.replay v.plan v.reserved v.codeWordClaim v.tPcs ∧
      (ReplayChecks v.wire v.replay (circuitRowVars c) bank ∨
        ∃ q ∈ v.replay.queries, bankDot bank q.terms ≠ q.value) := by
  obtain ⟨folded, check, _⟩ := verifyUniformSlabZkWith_folded h
  refine ⟨folded, ?_⟩
  by_cases hv : BankHolds bank v.replay.queries
  · exact .inl (check bank hv)
  · exact .inr (Classical.byContradiction fun hno => hv fun q hq =>
      Classical.byContradiction fun hne => hno ⟨q, hq, hne⟩)

/-! ### One execution and the separate interactive bound -/

open Dsig.Spine.UniformZkVerifySound (Zku1StmtCoin Zku1OpenCoin zku1CoinSpace
  zku1VerifyAtWords zku1SoundnessBound Zku1MemberBinding extractUniformWitness)
open Dsig.Compiler.SlabPiopSound (SlabPlan)
open Dsig.Spine (WordClaimOn BinPcsMember)

def bankClaim (wc : Option WordClaim) : Option (WordClaimOn E) :=
  wc.map fun w => (w.terms, w.value)

def bankWeight (claims : List (Claim E)) (wc : Option WordClaim) (η α : E) (rs : List E) : E :=
  Dsig.Spine.withWord claims.length η (wEvalOf claims η α rs) (wc.map fun w => w.mle rs)

def openingCoin [Permutation] (r : Row) (pf : BinPcsVerify.Proof) (t : Transcript) : Zku1OpenCoin :=
  let cn := coinsBound (.turboShake r.target.digestBytes) r pf t
  (cn.powWord, ((cn.eta, cn.alpha), (cn.rs, cn.qIdx)))

/-- Use the transcript actually read by the bound verifier, including a nonempty bank opening. -/
theorem opening_at_bound_coins [Permutation] {r : Row} {root : Bytes} {claims : List (Claim E)}
    {wc : Option WordClaim} {pf : BinPcsVerify.Proof} {t : Transcript}
    (h : verifyBoundWithWords r root claims wc pf t = .ok ()) :
    UniformZkVerifySound.binPcsPowAcceptsWords r root claims pf (bankClaim wc)
      (bankWeight claims wc) (openingCoin r pf t) = true := by
  obtain ⟨_, _, sh, cols, sc, _, pow, _, qry⟩ :=
    (verifyBoundWithWords_accept_iff _ _ _ _ _ _).mp h
  apply checks_accept_binPcsVerifyAt (.turboShake r.target.digestBytes) r root claims
    (bankClaim wc) (bankWeight claims wc) pf (coinsBound (.turboShake r.target.digestBytes) r pf t) sh cols _ pow qry
  cases wc <;> exact of_decide_eq_true sc

/-- The interactive family may answer adaptively at every challenge prefix. -/
structure StatementFamily where
  claims : Zku1StmtCoin → List (Claim E)
  wc : Zku1StmtCoin → Option WordClaim
  proof : Zku1StmtCoin → BinPcsVerify.Proof
  andP : List E → List E → UniPoly E
  publicDiff : E → Hid
  gate : List E → List E → Hid

def StatementReplay.coin (r : StatementReplay) : Zku1StmtCoin :=
  (r.gamma, ((r.tau, r.rho), (([], []), ([], []))))

/-- Match messages and handles, including only the reached prefixes of the prover strategy.
The wire has a vector-valued wiring challenge. Using its public residual in the scalar public
polynomial model at the post-outer challenge still requires terminal binding on the list. -/
structure StatementFamily.Follows (F : StatementFamily) (v : Zku1Verified) (bank : Nat → E) : Prop where
  claim : F.claims v.replay.coin = [v.codeClaim]
  word : F.wc v.replay.coin = v.codeWordClaim
  proof : F.proof v.replay.coin = v.wire.opening.pcs
  wiring : F.publicDiff v.replay.gamma = v.replay.wiringResidual
  gate : F.gate v.replay.tau v.replay.rho = v.replay.outerTarget
  rounds : ∀ i < v.replay.rho.length, F.andP v.replay.tau (v.replay.rho.take i) =
    outerStrategy bank v.wire.andProof.inner.outer 0 zero (v.replay.rho.take i)

private theorem scRun_prefix (P Q : List E → UniPoly E) (rs pref : List E) (c : E)
    (h : ∀ i < rs.length, P (pref ++ rs.take i) = Q (pref ++ rs.take i)) :
    scRun P (fun _ => 3) pref c rs = scRun Q (fun _ => 3) pref c rs := by
  induction rs generalizing pref c with
  | nil => rfl
  | cons x xs ih =>
    have first : P pref = Q pref := by simpa using h 0 (by simp)
    simp only [scRun, first]
    split
    · apply ih
      intro i hi
      simpa using h (i + 1) (by simpa using hi)
    · rfl

def StatementFamily.accept [Permutation] (F : StatementFamily) (bank : Nat → E) (v : Zku1Verified) :
    Zku1StmtCoin × Zku1OpenCoin → Bool :=
  zku1VerifyAtWords v.plan.toUniformPlanSpec v.wire.opening.root F.claims F.proof
    F.andP (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩)
    (fun γ => unmask bank (F.publicDiff γ)) (fun τ ρ => unmask bank (F.gate τ ρ))
    (fun _ _ => zero) (fun _ _ => zero) (fun cs => bankClaim (F.wc cs))
    (fun cs => bankWeight (F.claims cs) (F.wc cs))

/-- One byte execution at the actual transcript coins. No statistical premise occurs here. -/
theorem verifyUniformSlabZkWith_accept_at [Permutation] {c : SlabCircuit} {pubIo : Array UInt64}
    {dest : Destination} {proofBytes : ByteArray} {v : Zku1Verified} {bank : Nat → E}
    {F : StatementFamily}
    (h : verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v)
    (hv : BankHolds bank v.replay.queries) (hf : F.Follows v bank) :
    F.accept bank v (v.replay.coin, openingCoin v.plan.row v.wire.opening.pcs v.tPcs) = true := by
  have accepted : verifyUniformSlabZkBytes c pubIo dest proofBytes = true := by
    rw [verifyUniformSlabZkBytes, h]
    rfl
  obtain ⟨w, hw, _, _, _, _, _, _, pcs, _⟩ :=
    (verifyUniformSlabZkBytes_accept_iff c pubIo dest proofBytes).mp accepted
  have heq : w = v := Except.ok.inj (hw.symm.trans h)
  subst w
  obtain ⟨⟨pub, sc, _, _⟩, _, _⟩ := verifyUniformSlabZkWith_equations h hv
  have eq := scRun_prefix (F.andP v.replay.tau) (outerStrategy bank v.wire.andProof.inner.outer 0 zero)
    v.replay.rho [] zero (by simpa using hf.rounds)
  unfold StatementFamily.accept zku1VerifyAtWords UniformZkVerifySound.verifyWithQuery
  simp only [hf.claim, hf.word, hf.proof]
  simp only [StatementReplay.coin, hf.wiring, hf.gate, pub, eq, sc, decide_true, Bool.true_and,
    scRun]
  exact opening_at_bound_coins pcs

/-- Keep the statistical hypothesis on the full product of statement and opening coins
separate from the predicate about one observed transcript. -/
def StatementFamily.AboveBound [Permutation] (F : StatementFamily) (bank : Nat → E) (v : Zku1Verified)
    (N rowVars numMembers pubLen : Nat) : Prop :=
  let coins := zku1CoinSpace v.plan.row N rowVars 0 0
  zku1SoundnessBound v.plan.row numMembers pubLen rowVars 0 0 <
    Dsig.ConcreteSecurity.Frac.ofDiv (coins.filter (F.accept bank v)).length coins.length

private theorem frac_lt_of_certified {α : Type} (space : List α) (good accept : α → Bool)
    (ε : Dsig.ConcreteSecurity.Frac)
    (ok : ∀ x ∈ space, good x = true → accept x = true)
    (many : ε.num * space.length < (space.filter good).length * ε.den) :
    ε < Dsig.ConcreteSecurity.Frac.ofDiv (space.filter accept).length space.length := by
  have pos : 0 < space.length := by
    have bound := List.length_filter_le good space
    refine Nat.pos_of_ne_zero fun h => ?_
    have empty : (space.filter good).length = 0 := by omega
    rw [empty, Nat.zero_mul] at many
    exact Nat.not_lt_zero _ many
  rw [Dsig.ConcreteSecurity.Frac.ofDiv, dite_eq_left pos, Dsig.ConcreteSecurity.Frac.lt_def]
  exact Nat.lt_of_lt_of_le many (Nat.mul_le_mul_right ε.den
    (Dsig.Piop.Twist.length_filter_mono space good accept ok))

/-- It suffices to count any certified subset of the joint experiments. Filtering the
original space preserves its multiplicities, including repetitions of successful coins. -/
theorem StatementFamily.aboveBound_of_count [Permutation] {F : StatementFamily} {bank : Nat → E}
    {v : Zku1Verified} {N rowVars numMembers pubLen : Nat}
    (good : Zku1StmtCoin × Zku1OpenCoin → Bool)
    (ok : ∀ x ∈ zku1CoinSpace v.plan.row N rowVars 0 0,
      good x = true → F.accept bank v x = true)
    (many : let space := zku1CoinSpace v.plan.row N rowVars 0 0
            let ε := zku1SoundnessBound v.plan.row numMembers pubLen rowVars 0 0
            ε.num * space.length < (space.filter good).length * ε.den) :
    F.AboveBound bank v N rowVars numMembers pubLen := by
  exact frac_lt_of_certified (zku1CoinSpace v.plan.row N rowVars 0 0) good (F.accept bank v)
    (zku1SoundnessBound v.plan.row numMembers pubLen rowVars 0 0) ok many

/-- The two nonempty coprocessors' terminal binding obligation, only for members on which
all opened values agree. It does not assert acceptance of any sum-check. -/
def StatementFamily.Binds (F : StatementFamily) (bank : Nat → E) (u : UniformPlanSpec)
    (P : SlabPlan) (c : SlabCircuit) (pubIo : List (BitVec 64))
    (members : List (BinPcsMember bin320)) : Prop :=
  ∀ (cs : Zku1StmtCoin), ∀ m ∈ members,
    (∀ cl ∈ F.claims cs, cl.Holds (Dsig.Spine.committedBitTable m.wTable)) →
    (∀ wc ∈ bankClaim (F.wc cs), wc.2 = Dsig.Spine.wordTrue m.wTable wc.1) →
      let w := extractUniformWitness u P m.wTable
      unmask bank (F.publicDiff cs.1) = UniformZkVerifySound.pubIoPoly c pubIo w cs.1 ∧
      unmask bank (F.gate cs.2.1.1 cs.2.1.2) =
        evalMle (UniformZkVerifySound.andSumcheckTerms c w cs.2.1.1) cs.2.1.2

def maskedHorner (γ : E) : List Hid → Hid
  | [] => Hid.const zero
  | x :: xs => Hid.add x (Hid.scale (maskedHorner γ xs) γ)

theorem unmask_horner (bank : Nat → E) (γ : E) (xs : List Hid) :
    unmask bank (maskedHorner γ xs) = Dsig.Spine.rlc γ (xs.map (unmask bank)) := by
  induction xs with
  | nil => exact unmask_const _ _
  | cons x xs ih =>
    rw [maskedHorner, unmask_add, unmask_scale, ih, mul_comm]
    rfl

open Dsig.Spine.UniformZkVerifySound (andATab andBTab andCTab pubIoDefectList)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Piop.Twist (mle prodMle Factor)

/-- A sufficient opening certificate for the two terminal bindings. Check the public
coefficients individually, the three AND columns, and the product before applying the
equality weight. This leaves both terminal identities to prove. -/
theorem StatementFamily.binds_of_components {F : StatementFamily} {bank : Nat → E}
    {u : UniformPlanSpec} {P : SlabPlan} {c : SlabCircuit} {pubIo : List (BitVec 64)}
    {members : List (BinPcsMember bin320)}
    (components : ∀ cs, ∀ m ∈ members,
      (∀ cl ∈ F.claims cs, cl.Holds (Dsig.Spine.committedBitTable m.wTable)) →
      (∀ wc ∈ bankClaim (F.wc cs), wc.2 = Dsig.Spine.wordTrue m.wTable wc.1) →
        let w := extractUniformWitness u P m.wTable
        let τ := cs.2.1.1
        let ρ := cs.2.1.2
        ∃ (xs : List Hid) (a b d prod : Hid),
          F.publicDiff cs.1 = maskedHorner cs.1 xs ∧
          xs.map (unmask bank) = pubIoDefectList c pubIo w ∧
          F.gate τ ρ = Hid.scale (Hid.add prod d) (mle (eqVec τ) ρ) ∧
          unmask bank prod = mul (unmask bank a) (unmask bank b) ∧
          unmask bank a = mle (andATab c w) ρ ∧
          unmask bank b = mle (andBTab c w) ρ ∧
          unmask bank d = mle (andCTab c w) ρ) :
    F.Binds bank u P c pubIo members := by
  intro cs m mem hb hw
  obtain ⟨xs, a, b, d, prod, pub, coeffs, gate, product, ha, hbb, hd⟩ := components cs m mem hb hw
  constructor
  · rw [pub, unmask_horner, coeffs]
    rfl
  · rw [gate, unmask_scale, unmask_add, product, ha, hbb, hd]
    simp only [UniformZkVerifySound.andSumcheckTerms, evalMle, prodMle, Factor.full,
      BinPcsVerify.neg_eq]
    field_alg

open Dsig.Piop.Twist (mle_const)
open Dsig.Spine.UniformZkVerifySound (mulDefectTab mulSumcheckTerms shoutDefectTab
  shoutDefectList shoutSumcheckTerms)

theorem supported_binding {F : StatementFamily} {bank : Nat → E} {u : UniformPlanSpec}
    {P : SlabPlan} {c : SlabCircuit} {pubIo : List (BitVec 64)} {members : List (BinPcsMember bin320)}
    (hm : c.mulRows = []) (hs : c.allShoutReads = []) (h : F.Binds bank u P c pubIo members) :
    Zku1MemberBinding u c P pubIo F.claims (fun γ => unmask bank (F.publicDiff γ))
      (fun τ ρ => unmask bank (F.gate τ ρ)) (fun _ _ => zero) (fun _ _ => zero)
      (fun cs => bankClaim (F.wc cs)) members := by
  intro cs m hmem hb hw
  obtain ⟨pub, gate⟩ := h cs m hmem hb hw
  have mul_nil : ∀ w, mulDefectTab c w = fun _ => zero := by
    intro w
    funext i
    simp [mulDefectTab, hm]
  have shout_nil : ∀ w, shoutDefectTab c w = fun _ => zero := by
    intro w
    funext i
    simp [shoutDefectTab, shoutDefectList, hs]
  refine ⟨pub, gate, ?_, ?_⟩ <;>
    simp only [mulSumcheckTerms, shoutSumcheckTerms, evalMle, prodMle, Factor.full, mul_nil,
      shout_nil, mle_const, zero_mul, mul_zero, add_zero]

/-- Conditional composition for a byte execution. The first conclusion is the actual family
run at the recorded coins, including the optional bank claim. The strict statistical
hypothesis concerns the whole interactive experiment. One accepted string does not imply it. -/
theorem verifyUniformSlabZkBytes_sound_exists_sat [Permutation]
    (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination) (proofBytes : ByteArray)
    (hAcc : verifyUniformSlabZkBytes c pubIo dest proofBytes = true)
    (P : SlabPlan) (N : Nat) (hN : 0 < N)
    (hRows : c.allAndRows.length ≤ 2 ^ circuitRowVars c)
    (F : StatementFamily) (bank : Nat → E)
    (traceCollision : Prop) (hnocoll : ¬ traceCollision)
    (members : List (BinPcsMember bin320))
    (hCapacity : ∀ cs, (F.claims cs).length + Dsig.Spine.wordCount (bankClaim (F.wc cs)) ≤ Row.maxClaims)
    (hContext : ∀ v : Zku1Verified,
      verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v →
        v.plan.planDeployableValid = true ∧
        UniformZkVerifySound.DataRegionPlan v.plan.toUniformPlanSpec P c.numWords ∧
        F.Follows v bank ∧ BankHolds bank v.replay.queries ∧
        (∀ cs, ∀ cl ∈ F.claims cs, cl.1.length = 6 + v.plan.row.shape.wordVars) ∧
        F.Binds bank v.plan.toUniformPlanSpec P c (pubIoToBitVecs pubIo) members ∧
        (∀ cs, ∀ m ∈ members,
          m.Honest v.plan.row.shape (F.claims cs) (bankClaim (F.wc cs))
            (finalEvalOf v.plan.row.finalVars) (bankWeight (F.claims cs) (F.wc cs))) ∧
        ∀ cs η α, Dsig.Spine.CWYZ26_AffineBaseFoldSound bin320 v.plan.row.shape
          (baseFoldOf (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root (F.proof cs) η α)
          (members.map BinPcsMember.trueFinal) traceCollision)
    (hAbove : ∀ v : Zku1Verified,
      verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v →
      F.AboveBound bank v N (circuitRowVars c) members.length (pubIoToBitVecs pubIo).length) :
    ∃ v : Zku1Verified,
      verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v ∧
      decodeSlabProofWire proofBytes.data.toList = some v.wire ∧
      ReplayChecks v.wire v.replay (circuitRowVars c) bank ∧
      F.accept bank v (v.replay.coin, openingCoin v.plan.row v.wire.opening.pcs v.tPcs) = true ∧
      (∃ m ∈ members,
        SlabCircuit.Sat c (pubIoToBitVecs pubIo)
          (extractUniformWitness v.plan.toUniformPlanSpec P m.wTable) ∧
        ∀ t' : Nat → GF2_64,
          (∀ ti, v.plan.toUniformPlanSpec.isDataWord ti = true →
            t' (v.plan.toUniformPlanSpec.codeIndex ti) = m.wTable (v.plan.toUniformPlanSpec.codeIndex ti)) →
          ∀ i < c.numWords,
            extractUniformWitness v.plan.toUniformPlanSpec P t' i =
              extractUniformWitness v.plan.toUniformPlanSpec P m.wTable i) ∧
      (∃ w : Nat → BitVec 64, SlabCircuit.Sat c (pubIoToBitVecs pubIo) w) := by
  obtain ⟨v, hOk, hDec, _⟩ :=
    (verifyUniformSlabZkBytes_accept_iff c pubIo dest proofBytes).mp hAcc
  obtain ⟨hDeploy, hData, follows, holds, lens, bind, honest, bf⟩ := hContext v hOk
  obtain ⟨checks, hm, hs⟩ := verifyUniformSlabZkWith_equations hOk holds
  have valid := (UniformPlanConfig.planDeployableValid_implies_specValid v.plan hDeploy).1
  have pubLen := verifyUniformSlabZkWith_pubIoLen _ _ _ _ _ _ v hOk
  have hsat : ∃ m ∈ members, c.Sat (pubIoToBitVecs pubIo)
      (extractUniformWitness v.plan.toUniformPlanSpec P m.wTable) := by
    refine Classical.byContradiction fun hno => ?_
    apply Dsig.ConcreteSecurity.Frac.not_le_of_lt (hAbove v hOk)
    exact UniformZkVerifySound.uniformZkVerify_unsat_prob_le_words v.plan.toUniformPlanSpec
      valid c P _ pubLen _ hRows 0 (by simp [hm]) 0
      (by simp [UniformZkVerifySound.shoutCheckCount, hs])
      v.wire.opening.root N hN F.claims F.proof F.andP (fun _ _ => ⟨[]⟩) (fun _ _ => ⟨[]⟩)
      (fun γ => unmask bank (F.publicDiff γ)) (fun τ ρ => unmask bank (F.gate τ ρ))
      (fun _ _ => zero) (fun _ _ => zero) lens traceCollision hnocoll members bf
      (fun cs => bankClaim (F.wc cs)) (fun cs => bankWeight (F.claims cs) (F.wc cs))
      hCapacity (supported_binding hm hs bind) honest (fun m hmem sat => hno ⟨m, hmem, sat⟩)
  obtain ⟨m, mem, sat⟩ := hsat
  refine ⟨v, hOk, hDec, checks, verifyUniformSlabZkWith_accept_at hOk holds follows,
    ⟨m, mem, sat, fun t' same i hi => ?_⟩, ⟨_, sat⟩⟩
  exact UniformZkVerifySound.extractUniformWitness_mask_invariant
    v.plan.toUniformPlanSpec P c.numWords hData t' m.wTable same i hi

/-! ## 5. Negative Security Teeth -/

/-- **Tooth 1 (`tooth_bad_zku1_magic_rejected`):** bad `"ZKU1"` magic is unconditionally refused by
`decodeZku1Opening`, and bad `"SLP1"` magic is unconditionally refused by `verifyUniformSlabZkBytes`. -/
theorem tooth_bad_zku1_magic_rejected (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (badOpenBytes : Bytes) (hBadZku1 : badOpenBytes.take 8 ≠ tagWord "ZKU1")
    (badProofBytes : ByteArray) (hBadSlp : badProofBytes.data.toList.take 8 ≠ tagWord "SLP1") :
    decodeZku1Opening badOpenBytes = none ∧
    verifyUniformSlabZkBytes c pubIo dest badProofBytes = false := by
  refine ⟨decodeZku1Opening_bad_tag badOpenBytes hBadZku1, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v, _, decoded, _⟩ := (verifyUniformSlabZkBytes_accept_iff _ _ _ _).mp accepted
  rw [decodeSlabProofWire_bad_slp_tag _ hBadSlp] at decoded
  cases decoded

/-- **Tooth 2 (`tooth_tampered_sumcheck_claim_rejected`):**
(a) tampering the claimed opening value `v ↦ v + 1` on any accepted single-claim opening triggers
`.error .ringSwitch` unconditionally;
(b) whenever `sumcheckOkWithWords` fails on a well-shaped opening, `verifyBoundWithWords` returns
`.error .sumcheck`;
(c) a tampered public `ClaimBatch` final residual (`x ≠ 0`) is refused by `recordZero`. -/
theorem tooth_tampered_sumcheck_claim_rejected (r : Row) (root : Bytes) (z : List E) (v : E)
    (wc : Option WordClaim) (pf : BinPcsVerify.Proof) (t : Transcript) :
    (verifyBoundWithWords r root [(z, v)] wc pf t = .ok () →
      verifyBoundWithWords r root [(z, add v one)] wc pf t = .error .ringSwitch) ∧
    (claimsBad r [(z, v)] = false →
      (∀ w, wc = some w → w.valid r 1 = true) →
      shapeBad r [(z, v)] pf = false →
      colsOk [(z, v)] pf = true →
      sumcheckOkWithWords r [(z, v)] wc pf (coinsBound (.turboShake r.target.digestBytes) r pf t) = false →
      verifyBoundWithWords r root [(z, v)] wc pf t = .error .sumcheck) ∧
    (∀ qs, recordZero (Hid.const one) qs = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOk
    obtain ⟨hcl, hwc, hsh, hcols, _, _, _, _, _⟩ :=
      (verifyBoundWithWords_accept_iff r root [(z, v)] wc pf t).mp hOk
    have hcl' : claimsBad r [(z, add v one)] = false := hcl
    have hsh' : shapeBad r [(z, add v one)] pf = false := hsh
    have hwcF : wcBad r [(z, add v one)].length wc = false :=
      (wcBad_eq_false_iff r 1 wc).mpr hwc
    have hdot : laneDot (z.take 6) (laneEvalsOf pf 0) = v := by
      simpa [colsOk] using hcols
    have hne : laneDot (z.take 6) (laneEvalsOf pf 0) ≠ add v one := by
      rw [hdot]
      intro heq
      have h0 : add v v = add v (add v one) := congrArg (add v) heq
      rw [Dsig.Spine.BinPcsVerify.add_self, ← LawfulCommRing.add_assoc,
        Dsig.Spine.BinPcsVerify.add_self, LawfulCommRing.zero_add] at h0
      exact LawfulIntegralDomain.zero_ne_one h0
    have hcolsBad : colsOk [(z, add v one)] pf = false := by
      simp [colsOk, hne]
    unfold verifyBoundWithWords
    simp only [hcl', hwcF, hsh', hcolsBad, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  · intro hcl hwc hsh hcols hsc
    have hwcF : wcBad r [(z, v)].length wc = false :=
      (wcBad_eq_false_iff r 1 wc).mpr hwc
    unfold verifyBoundWithWords
    simp only [hcl, hwcF, hsh, hcols, hsc, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte]
  · intro qs
    unfold recordZero Hid.isPublic Hid.const
    simp only [List.isEmpty_nil, ↓reduceIte, beq_iff_eq]
    have hne : (one : E) ≠ zero := LawfulIntegralDomain.zero_ne_one.symm
    simp [hne]

/-- **Tooth 3 (`tooth_short_pad_null_rejected`):** any `UniformPlanConfig` with
`padNull = 2^padBits - queries < 5` fails `planValid = false`; concretely, `microRow18C` (`queries = 59`,
`padNull = 5`) passes `planValid = true`, while bumping to `queries = 60` (`padNull = 4`) is rejected! -/
theorem tooth_short_pad_null_rejected :
    (∀ u : UniformPlanConfig, u.padNull < 5 → u.planValid = false) ∧
    (⟨microRow18C, 0, 16, 6⟩ : UniformPlanConfig).planValid = true ∧
    (⟨⟨18, .classical128, 6, [5], 7, 21, 140289, 1278, 48597, 60⟩, 0, 16, 6⟩ : UniformPlanConfig).padNull = 4 ∧
    (⟨⟨18, .classical128, 6, [5], 7, 21, 140289, 1278, 48597, 60⟩, 0, 16, 6⟩ : UniformPlanConfig).planValid = false := by
  refine ⟨fun u hlt => ?_, by decide, by decide, by decide⟩
  cases hv : u.planValid with
  | false => rfl
  | true =>
    have hge := ((UniformPlanConfig.planValid_iff u).mp hv).2.2.2.2.2.2.2.1
    omega

/-- **Tooth 4 (`tooth_weak_toy_queries3_rejected_by_deployable`):**
modifying `microRow18C` to only `queries = 3` (`padBits = 3`, `padNull = 5`) passes hiding-geometry
`planShapeValid = true`, yet fails `Row.meets = false`, fails `planDeployableValid = false`, and is
refused by `mkPlanFromRow = none`; conversely, canonical `bv = 20` `Qrom128` passes
`planDeployableValid = true`! -/
def weakToyQueries3Row : Row := { microRow18C with queries := 3 }
def shippedRow20Q : Row := ⟨20, .qrom128, 3, [5], 9, 16, 381697, 876, 19458, 176⟩

theorem tooth_weak_toy_queries3_rejected_by_deployable :
    (⟨weakToyQueries3Row, 0, 16, 3⟩ : UniformPlanConfig).planShapeValid = true ∧
    weakToyQueries3Row.meets = false ∧
    (⟨weakToyQueries3Row, 0, 16, 3⟩ : UniformPlanConfig).planDeployableValid = false ∧
    mkPlanFromRow weakToyQueries3Row 0 = none ∧
    (⟨shippedRow20Q, 1, 16, 8⟩ : UniformPlanConfig).planDeployableValid = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#assert_std_axioms verified_iff_prepared UniformPlanConfig.planShapeValid_iff UniformPlanConfig.planValid_iff
  UniformPlanConfig.planDeployableValid_iff UniformPlanConfig.planDeployableValid_implies_specValid
  mkPlanFromRow_valid uniformPlanForSlab128_valid uniformPlanCandidates_valid placePlan_popcount resolveUniformPlan_valid verifyBoundWithWords_none_eq_verifyBound
  verifyBoundWithWords_none_eq_binPcsVerify verifyBoundWithWords_accept_iff
  decodeZku1Opening_root_len decodeSlabProofWire_root_len verifyUniformSlabZkBytes_accept_iff
  verifyUniformSlabZkWith_pubIoLen verifyUniformSlabZkBytes_sound_exists_sat
  recordZero_sound wrong_pad_refused
  replayOuter_sc
  verifyUniformSlabZkWith_equations
  opening_at_bound_coins verifyUniformSlabZkWith_accept_at
  verifyUniformSlabZkWith_folded verifyUniformSlabZkWith_replay_or_miss
  StatementFamily.aboveBound_of_count unmask_horner StatementFamily.binds_of_components
  bankHolds_of_count
  tooth_bad_zku1_magic_rejected tooth_tampered_sumcheck_claim_rejected
  tooth_short_pad_null_rejected tooth_weak_toy_queries3_rejected_by_deployable

end Dsig.Spine.UniformZkByteVerify
