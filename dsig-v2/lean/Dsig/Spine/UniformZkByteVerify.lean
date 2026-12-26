import Dsig.Spine.UniformZkByteCodec
import Dsig.Spine.UniformZkVerifySound
import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.CommonRows
import Dsig.ConcreteSecurity.Destination
import Dsig.ConcreteSecurity.HidingRows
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
def verifyBoundWithWords (r : Row) (root : Bytes) (claims : List (Claim E))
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

def drawExts : Nat → Transcript → List E × Transcript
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

def replayOuterDeg3 : List (List E) → Nat → Hid → Transcript → Option (List E × Hid × Nat × Transcript)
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

def replayQuad : List (E × E) → Nat → Hid → Transcript → List E × Hid × Nat × Transcript
  | [], slot, claim, t => ([], claim, slot, t)
  | (c0, c2) :: ms, slot, claim, t =>
    let t1 := t.absorbExts [c0, c2]
    let (r, t2) := t1.challengeExt
    let nextClaim := reduceQuadRound claim (Hid.padded c0 slot) (Hid.padded c2 (slot + 1)) r
    let (rs, fin, slot', t3) := replayQuad ms (slot + 2) nextClaim t2
    (r :: rs, fin, slot', t3)

def foldBankQueries (rp : ReservedPlacement) (numMasks : Nat) (qs : Array SparseQuery)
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

structure Zku1Verified where
  wire : SlabProofWire
  profile : BinZkProfile
  plan : UniformPlanConfig
  reserved : ReservedPlacement
  rBatch : List E
  codeClaim : Claim E
  codeWordClaim : Option WordClaim
  tPcs : Transcript

/-- The statement a slab-circuit proof binds (Rust `LoadedSlabCircuit::statement_bytes`): the
bytes of `Dsig.Verifier.SlabStatement.statementWords` at the circuit's 50-byte digest, whole
little-endian words. -/
def statementBytesOf (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray) : Bytes :=
  let slbc := encodeSlabCircuitSlbc c
  let digest50 := turboShake256List slbc.data.toList 0x22 50
  Dsig.Verifier.SlabStatement.wordsBytes
    (Dsig.Verifier.SlabStatement.statementWords digest50 pubIo.toList context.data.toList)

def runWiringCoprocessor (wiring : WiringSpec) (segVars layoutBitVars wordSlots : Nat)
    (wirPf : HiddenProofWire WiringProofWire) (claims1 : List (List E × Hid))
    (qs3 : Array SparseQuery) (t : Transcript) :
    Except Zku1Err (List (List E × Hid) × Array SparseQuery × Transcript) :=
  if !wirPf.products.isEmpty || !wirPf.cross.isEmpty || !wirPf.opened.isEmpty then
    .error .wiringShape
  else
  let t := (t.absorbWord 1).absorbBytes (wiringHeaderBytes wiring)
  if wiring.isEmpty then
    if !wirPf.inner.parts.isEmpty then .error .wiringShape
    else .ok (claims1, qs3, t)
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
        | some qs5 => .ok (claims1 ++ [(fullPt, hWVal)], qs5, t)
    | _ => .error .wiringShape

def runCoprocessorsAndBatch (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray)
    (wire : SlabProofWire) (prof : BinZkProfile) (plan : UniformPlanConfig)
    (reserved : ReservedPlacement) (segVars layoutBitVars rowVars wordSlots copSlots : Nat)
    (rl : RowLayoutInfo) (wiring : WiringSpec) :
    Except Zku1Err (List E × Claim E × Option WordClaim × Transcript) :=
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
          | .ok (claimsAll, qsAll, t) =>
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
                .ok (rBatch, codeClaim, codeWc, tPcs)

def profileMismatchBool (req : Option BinZkProfile) (prof : BinZkProfile) : Bool :=
  match req with
  | none => false
  | some rp => rp != prof

/-- Full executable verifier returning either a structured refusal reason or the verified
transcript/PCS witness; `dest` is the destination the protocol fixes on both sides (Rust
`prove_slab_circuit*` / `verify_slab_circuit*` at `PlanChoice::Table(dest)`). -/
def verifyUniformSlabZkWith (c : SlabCircuit) (pubIo : Array UInt64) (context : ByteArray)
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
        | .ok (rBatch, codeClaim, codeWc, tPcs) =>
          match verifyBoundWithWords plan.row wire.opening.root [codeClaim] codeWc wire.opening.pcs tPcs with
          | .error e => .error (.pcs e)
          | .ok () => .ok ⟨wire, prof, plan, reserved, rBatch, codeClaim, codeWc, tPcs⟩

/-- **Executable byte-level hiding `ZKU1` `SlabCircuit` verifier (`verifyUniformSlabZkBytes`).** -/
def verifyUniformSlabZkBytes (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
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
  · rw [ite_cond_eq_true _ _ (eq_true hc), Option.some_inj] at hif
    subst hif
    exact hc
  · rw [ite_cond_eq_false _ _ (eq_false hc)] at hif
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
theorem verifyBoundWithWords_none_eq_binPcsVerify (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : BinPcsVerify.Proof) (t tBare : Transcript)
    (hAlign : bindBound t = bindStatement (.turboShake r.target.digestBytes) r root claims tBare) :
    verifyBoundWithWords r root claims none pf t = BinPcsVerify.verify (.turboShake r.target.digestBytes) r root claims pf tBare := by
  unfold verifyBoundWithWords BinPcsVerify.verify BinPcsVerify.verifyAt wcBad
  simp only [Bool.false_eq_true, ↓reduceIte, coinsBound_eq_coins _ r root claims pf t tBare hAlign]
  rfl

/-- Without a word claim, `verifyBoundWithWords` is the bound verifier `BinPcsVerify.verifyBound`. -/
theorem verifyBoundWithWords_none_eq_verifyBound (r : Row) (root : Bytes) (claims : List (Claim E))
    (pf : BinPcsVerify.Proof) (t : Transcript) :
    verifyBoundWithWords r root claims none pf t = BinPcsVerify.verifyBound (.turboShake r.target.digestBytes) r root claims pf t := by
  unfold verifyBoundWithWords BinPcsVerify.verifyBound BinPcsVerify.verifyAt wcBad sumcheckOkWithWords BinPcsVerify.sumcheckOk
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Exact acceptance characterization of `verifyBoundWithWords`. -/
theorem verifyBoundWithWords_accept_iff (r : Row) (root : Bytes) (claims : List (Claim E))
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
theorem verifyUniformSlabZkBytes_accept_iff (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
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
      have hW := hRes
      unfold verifyUniformSlabZkWith at hW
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
      rename_i rBatch codeClaim codeWc tPcs hCop
      split at hW; · cases hW
      rename_i hPcs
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

theorem verifyUniformSlabZkWith_pubIoLen (c : SlabCircuit) (pubIo : Array UInt64)
    (ctx : ByteArray) (req : Option BinZkProfile) (dest : Destination) (proofBytes : ByteArray)
    (v : Zku1Verified) (h : verifyUniformSlabZkWith c pubIo ctx req dest proofBytes = .ok v) :
    (pubIoToBitVecs pubIo).length = c.pubIoWords.length := by
  unfold verifyUniformSlabZkWith at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hLen
    simpa [pubIoToBitVecs] using hLen

/-- **End-to-End Composed Byte-Verifier → `SlabCircuit.Sat` Soundness Bridge
(`verifyUniformSlabZkBytes_sound_exists_sat`):**
connects executable byte acceptance `verifyUniformSlabZkBytes c pubIo dest proofBytes = true` (at a
deployable `UniformPlanConfig`, `codeWordClaim = none`, `Zku1ClaimBinding`, and `DataRegionPlan`)
directly to `Dsig.Spine.UniformZkVerifySound.verify_ok_implies_binPcsPowAccepts`,
`extractUniformWitness_mask_invariant`, `uniformZkVerify_sound_extracts_sat`, and
`uniformZkVerify_sound_exists_sat` (`∃ w, SlabCircuit.Sat c (pubIoToBitVecs pubIo) w`). -/
theorem verifyUniformSlabZkBytes_sound_exists_sat
    (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination) (proofBytes : ByteArray)
    (hAcc : verifyUniformSlabZkBytes c pubIo dest proofBytes = true)
    (P : Dsig.Compiler.SlabPiopSound.SlabPlan)
    (rowVars mulVars shoutVars N : Nat) (hN : 0 < N)
    (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
    (hMuls : c.mulRows.length ≤ 2 ^ mulVars)
    (hShouts : Dsig.Spine.UniformZkVerifySound.shoutCheckCount c ≤ 2 ^ shoutVars)
    (tBare : Transcript)
    (claimsOf : Dsig.Spine.UniformZkVerifySound.Zku1StmtCoin → List (Claim E))
    (pfOf : Dsig.Spine.UniformZkVerifySound.Zku1StmtCoin → BinPcsVerify.Proof)
    (andP mulP shoutP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E)
    (cStmt₀ : Dsig.Spine.UniformZkVerifySound.Zku1StmtCoin)
    (traceCollision : Prop) (hnocoll : ¬ traceCollision)
    (members : List (Dsig.Spine.BinPcsMember bin320))
    (hSoundCtx : ∀ v : Zku1Verified,
      verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v →
        v.plan.planDeployableValid = true ∧
        v.codeWordClaim = none ∧
        bindBound v.tPcs = bindStatement (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] tBare ∧
        Dsig.Spine.UniformZkVerifySound.DataRegionPlan v.plan.toUniformPlanSpec P c.numWords ∧
        claimsOf cStmt₀ = [v.codeClaim] ∧
        pfOf cStmt₀ = v.wire.opening.pcs ∧
        pubIoEval cStmt₀.1 = zero ∧
        Dsig.Piop.Twist.scRun (andP cStmt₀.2.1.1) (fun _ => 3) [] zero cStmt₀.2.1.2 =
          some (andTermEval cStmt₀.2.1.1 cStmt₀.2.1.2) ∧
        Dsig.Piop.Twist.scRun (mulP cStmt₀.2.2.1.1) (fun _ => 2) [] zero cStmt₀.2.2.1.2 =
          some (mulTermEval cStmt₀.2.2.1.1 cStmt₀.2.2.1.2) ∧
        Dsig.Piop.Twist.scRun (shoutP cStmt₀.2.2.2.1) (fun _ => 2) [] zero cStmt₀.2.2.2.2 =
          some (shoutTermEval cStmt₀.2.2.2.1 cStmt₀.2.2.2.2) ∧
        (∀ cs, (claimsOf cs).length ≤ Row.maxClaims) ∧
        (∀ cs, ∀ cl ∈ claimsOf cs, cl.1.length = 6 + v.plan.row.shape.wordVars) ∧
        Dsig.Spine.UniformZkVerifySound.Zku1ClaimBinding v.plan.toUniformPlanSpec c P
          (pubIoToBitVecs pubIo) claimsOf pubIoEval andTermEval mulTermEval shoutTermEval ∧
        (∀ cs, ∀ m ∈ members,
          m.Honest v.plan.row.shape (claimsOf cs) none (finalEvalOf v.plan.row.finalVars)
            (wEvalOf (claimsOf cs))) ∧
        (∀ cs η α, Dsig.Spine.CWYZ26_AffineBaseFoldSound bin320 v.plan.row.shape
          (baseFoldOf (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root (pfOf cs) η α)
          (members.map Dsig.Spine.BinPcsMember.trueFinal) traceCollision) ∧
        (let AllZku1 := Dsig.Spine.UniformZkVerifySound.zku1CoinSpace v.plan.row N rowVars mulVars shoutVars
         let acc := AllZku1.filter (Dsig.Spine.UniformZkVerifySound.zku1VerifyAt
           v.plan.toUniformPlanSpec v.wire.opening.root claimsOf pfOf andP mulP shoutP
           pubIoEval andTermEval mulTermEval shoutTermEval)
         Dsig.Spine.UniformZkVerifySound.zku1SoundnessBound v.plan.row members.length
           (pubIoToBitVecs pubIo).length rowVars mulVars shoutVars <
           Dsig.ConcreteSecurity.Frac.ofDiv acc.length AllZku1.length)) :
    ∃ v : Zku1Verified,
      verifyUniformSlabZkWith c pubIo ByteArray.empty none dest proofBytes = .ok v ∧
      (let cn := BinPcsVerify.coins (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] v.wire.opening.pcs tBare
       Dsig.Spine.UniformZkVerifySound.zku1VerifyAt v.plan.toUniformPlanSpec v.wire.opening.root
         claimsOf pfOf andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval
         (cStmt₀, (cn.powWord, ((cn.eta, cn.alpha), (cn.rs, cn.qIdx)))) = true) ∧
      (∃ m ∈ members,
        SlabCircuit.Sat c (pubIoToBitVecs pubIo)
          (Dsig.Spine.UniformZkVerifySound.extractUniformWitness v.plan.toUniformPlanSpec P m.wTable) ∧
        ∀ t' : Nat → GF2_64,
          (∀ ti, v.plan.toUniformPlanSpec.isDataWord ti = true →
            t' (v.plan.toUniformPlanSpec.codeIndex ti) = m.wTable (v.plan.toUniformPlanSpec.codeIndex ti)) →
          ∀ i < c.numWords,
            Dsig.Spine.UniformZkVerifySound.extractUniformWitness v.plan.toUniformPlanSpec P t' i =
              Dsig.Spine.UniformZkVerifySound.extractUniformWitness v.plan.toUniformPlanSpec P m.wTable i) ∧
      (∃ w : Nat → BitVec 64, SlabCircuit.Sat c (pubIoToBitVecs pubIo) w) := by
  obtain ⟨v, hOk, _, _, _, _, _, _, _, _, _, _, _, hBinFn⟩ :=
    (verifyUniformSlabZkBytes_accept_iff c pubIo dest proofBytes).mp hAcc
  have hPubLen : (pubIoToBitVecs pubIo).length = c.pubIoWords.length :=
    verifyUniformSlabZkWith_pubIoLen c pubIo ByteArray.empty none dest proofBytes v hOk
  obtain ⟨hDeploy, hNoWc, hAlign, hData, hCl₀, hPf₀, hPub₀, hSc₀, hMul₀, hShout₀,
    hK, hclLen, hBind, hhonest, hbf, hAbove⟩ := hSoundCtx v hOk
  have hValid : v.plan.toUniformPlanSpec.Valid :=
    (UniformPlanConfig.planDeployableValid_implies_specValid v.plan hDeploy).1
  have hBinOk : BinPcsVerify.verify (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] v.wire.opening.pcs tBare = .ok () :=
    hBinFn tBare hNoWc hAlign
  have hPowAcc :=
    Dsig.Spine.UniformZkVerifySound.verify_ok_implies_binPcsPowAccepts v.plan.toUniformPlanSpec
      v.wire.opening.root [v.codeClaim] v.wire.opening.pcs tBare hBinOk
  have hRunAcc :
      (let cn := BinPcsVerify.coins (.turboShake v.plan.row.target.digestBytes) v.plan.row v.wire.opening.root [v.codeClaim] v.wire.opening.pcs tBare
       Dsig.Spine.UniformZkVerifySound.zku1VerifyAt v.plan.toUniformPlanSpec v.wire.opening.root
         claimsOf pfOf andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval
         (cStmt₀, (cn.powWord, ((cn.eta, cn.alpha), (cn.rs, cn.qIdx)))) = true) := by
    dsimp only
    unfold Dsig.Spine.UniformZkVerifySound.zku1VerifyAt
    simp only [hPub₀, hSc₀, hMul₀, hShout₀, hCl₀, hPf₀, decide_true, Bool.true_and]
    exact hPowAcc
  obtain ⟨m, hm, hSatM⟩ :=
    Dsig.Spine.UniformZkVerifySound.uniformZkVerify_sound_extracts_sat
      v.plan.toUniformPlanSpec hValid c P (pubIoToBitVecs pubIo) hPubLen rowVars hRows
      mulVars hMuls shoutVars hShouts v.wire.opening.root N hN claimsOf pfOf andP mulP shoutP
      pubIoEval andTermEval mulTermEval shoutTermEval hK hclLen hBind
      traceCollision hnocoll members hhonest hbf hAbove
  have hExSat : ∃ w : Nat → BitVec 64, SlabCircuit.Sat c (pubIoToBitVecs pubIo) w :=
    Dsig.Spine.UniformZkVerifySound.uniformZkVerify_sound_exists_sat
      v.plan.toUniformPlanSpec hValid c P (pubIoToBitVecs pubIo) hPubLen rowVars hRows
      mulVars hMuls shoutVars hShouts v.wire.opening.root N hN claimsOf pfOf andP mulP shoutP
      pubIoEval andTermEval mulTermEval shoutTermEval hK hclLen hBind
      traceCollision hnocoll members hhonest hbf hAbove
  refine ⟨v, hOk, hRunAcc, ⟨m, hm, hSatM, fun t' hSame i hi => ?_⟩, hExSat⟩
  exact Dsig.Spine.UniformZkVerifySound.extractUniformWitness_mask_invariant
    v.plan.toUniformPlanSpec P c.numWords hData t' m.wTable hSame i hi

/-! ## 5. Negative Security Teeth -/

/-- **Tooth 1 (`tooth_bad_zku1_magic_rejected`):** bad `"ZKU1"` magic is unconditionally refused by
`decodeZku1Opening`, and bad `"SLP1"` magic is unconditionally refused by `verifyUniformSlabZkBytes`. -/
theorem tooth_bad_zku1_magic_rejected (c : SlabCircuit) (pubIo : Array UInt64) (dest : Destination)
    (badOpenBytes : Bytes) (hBadZku1 : badOpenBytes.take 8 ≠ tagWord "ZKU1")
    (badProofBytes : ByteArray) (hBadSlp : badProofBytes.data.toList.take 8 ≠ tagWord "SLP1") :
    decodeZku1Opening badOpenBytes = none ∧
    verifyUniformSlabZkBytes c pubIo dest badProofBytes = false := by
  refine ⟨decodeZku1Opening_bad_tag badOpenBytes hBadZku1, ?_⟩
  unfold verifyUniformSlabZkBytes verifyUniformSlabZkWith
  split; · rfl
  split; · rfl
  split; · rfl
  rw [decodeSlabProofWire_bad_slp_tag _ hBadSlp]
  rfl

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

#assert_std_axioms UniformPlanConfig.planShapeValid_iff UniformPlanConfig.planValid_iff
  UniformPlanConfig.planDeployableValid_iff UniformPlanConfig.planDeployableValid_implies_specValid
  mkPlanFromRow_valid uniformPlanForSlab128_valid uniformPlanCandidates_valid placePlan_popcount resolveUniformPlan_valid verifyBoundWithWords_none_eq_verifyBound
  verifyBoundWithWords_none_eq_binPcsVerify verifyBoundWithWords_accept_iff
  decodeZku1Opening_root_len decodeSlabProofWire_root_len verifyUniformSlabZkBytes_accept_iff
  verifyUniformSlabZkWith_pubIoLen verifyUniformSlabZkBytes_sound_exists_sat
  tooth_bad_zku1_magic_rejected tooth_tampered_sumcheck_claim_rejected
  tooth_short_pad_null_rejected tooth_weak_toy_queries3_rejected_by_deployable

end Dsig.Spine.UniformZkByteVerify
