-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Phi
import Dsig.Emit.Sha256Bytes
import Dsig.Piop.MosaicGbf2Acc

/-!
# SSQBDEC1 verifier for a four-matrix Mosaic commitment

The public table consists of the 32 words of the frame. The low bit of the wire
index selects witness or public value. The two low bits of a matrix index
select the gate. The last two bits of the global table select A, B, C or D.
The verifier absorbs the initial roots before sampling the two equality
coordinates, then absorbs intermediate roots between sumcheck rounds.

A query checks five witness pairs and five structure quads. At rate 1/16
the unique-decoding agreement threshold is 17/32. The arithmetic bound on
132 independent queries is in Sound. This alone does not establish proximity
or a Fiat–Shamir security bound for an arbitrary circuit.
-/

namespace SolanaLift.Decider

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps SolanaLift.Asm
open Dsig.Piop.MosaicGbf2Acc

/-! ## Protocol Dimensions & Wire Constants -/

/-- Number of outer R1CS gate-index variables (`2^2 = 4` full 64-variable inhomogeneous R1CS gates). -/
def gateVars : Nat := 2

/-- Number of witness / public-frame multilinear variables (`2^5 = 32` slots each). -/
def pubWitVars : Nat := 5

/-- Number of combined `Eq. (1)` state variables (`y = (y_0, y') ∈ {0, 1}^6`, `64` state wires). -/
def stateVars : Nat := 6

/-- Per-matrix multilinear arity (`gateVars + stateVars = 8`, `256` entries, inside `2^8..2^22` Mosaic band). -/
def structMatrixVars : Nat := gateVars + stateVars

/-- Global `MosaicPCS` structure table arity (`4` subcubes of `2^8` -> `2^10 = 1,024` entries). -/
def structTotalVars : Nat := 10

/-- Reed–Solomon / Novel-Basis BaseFold log2 inverse rate (`R = 4`, rate `ρ = 1/16`). -/
def logInvRate : Nat := 4

/-- Number of crank transactions completing the full query phase. -/
def numCranks : Nat := 4

/-- Queries verified per crank transaction (`33` full witness + structure BaseFold trajectories). -/
def crankQueries : Nat := 33

/-- The four cranks check 132 trajectories. At agreement at most 17/32,
132 independent samples give an error below 2⁻¹²⁰. -/
def numQueries : Nat := numCranks * crankQueries

/-- Number of BaseFold folding stages for Witness (`5` stages × `1` variable/stage = `5` variables). -/
def numWitStages : Nat := 5

/-- Number of BaseFold folding stages for Structure (`5` stages × `2` variables/stage = `10` variables). -/
def numStructStages : Nat := 5

/-- Byte width of `RootPublicFrame` (`32` LE `u64` words). -/
def frameBytes : Nat := 256

/-- Byte width of `encodeMosaicSubcubeDesc canonicalDeciderMosaicDesc` (`16 + 4 * 16 = 80` bytes). -/
def mosvkDescBytesLen : Nat := 80

/-- Exact byte length of the `SSQBDEC1` state account (`ValidDecidedStateAccount`). -/
def stateAccountBytes : Nat := 448

/-- Byte offset in `acct 0` data where `RootPublicFrame` and the proof payload begin. -/
def proofHeaderSkip : Nat := 64

/-! ## Payload Byte Offsets (Relative to `acct 0` byte `64`) -/

def offFrame        : Nat := 0
def offMosvkDesc    : Nat := 256
def offGbfRoot      : Nat := 336
def offWitRoot0     : Nat := 368
def offOuterRounds  : Nat := 400   -- 2 * 72B = 144B ([400..544))
def offStructRoot1  : Nat := 544   -- 32B ([544..576))
def offGateClaims   : Nat := 576   -- 4 * 24B = 96B: v_A, v_B, v_C, v_K ([576..672))
def offInnerR0      : Nat := 672   -- 48B ([672..720))
def offInnerR1      : Nat := 720   -- 48B ([720..768))
def offWitRoot1     : Nat := 768   -- 32B ([768..800))
def offStructRoot2  : Nat := 800   -- 32B ([800..832))
def offInnerR2      : Nat := 832   -- 48B ([832..880))
def offWitRoot2     : Nat := 880   -- 32B ([880..912))
def offInnerR3      : Nat := 912   -- 48B ([912..960))
def offWitRoot3     : Nat := 960   -- 32B ([960..992))
def offStructRoot3  : Nat := 992   -- 32B ([992..1024))
def offInnerR4      : Nat := 1024  -- 48B ([1024..1072))
def offWitRoot4     : Nat := 1072  -- 32B ([1072..1104))
def offInnerR5      : Nat := 1104  -- 48B ([1104..1152))
def offStructRoot4  : Nat := 1152  -- 32B ([1152..1184))
def offFinals       : Nat := 1184  -- 5 * 24B = 120B: finalWit, mA, mB, mC, mD ([1184..1304))
def offBatchHashes  : Nat := 1304  -- 4 * 32B = 128B ([1304..1432))
def headerPrefixBytes : Nat := 1432

/-- Witness cascade bytes per query: heights `8, 7, 6, 5, 4` (`5 * 48 + 30 * 32 = 1,200` bytes). -/
def witQueryBytes : Nat := 1200

/-- Structure cascade bytes per query: heights `12, 10, 8, 6, 4` (`5 * 96 + 40 * 32 = 1,760` bytes). -/
def structQueryBytes : Nat := 1760

/-- Total bytes per query opening (`1,200 + 1,760 = 2,960` bytes). -/
def queryEntryBytes : Nat := witQueryBytes + structQueryBytes

/-- Byte length of one 33-query crank batch (`33 * 2,960 = 97,680` bytes). -/
def crankBatchBytes : Nat := crankQueries * queryEntryBytes

/-- Total byte length of the `SSQBDEC1` proof payload past `proofHeaderSkip` (`392,152` bytes). -/
def payloadBytes : Nat := headerPrefixBytes + numQueries * queryEntryBytes

/-! ## Canonical `.mosvk` Layout & `decider_key_id` Derivation -/

/-- Canonical 4-slot deployable `MosaicPCS` layout packing `(M_A, M_B, M_C, M_D)` of size `2^8` each
into one `2^10` binary multilinear structure commitment. -/
def canonicalDeciderMosaicDesc : MosaicSubcubeDesc :=
  packMosaicLayout [(0, structMatrixVars), (1, structMatrixVars), (2, structMatrixVars), (3, structMatrixVars)]

/-- Little-endian 8-byte encoding of a `UInt64`. -/
def u64ToLeBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> UInt64.ofNat (8 * i)).toUInt8

/-- Little-endian `UInt64` read from 8 bytes of a `List UInt8` at offset `off`. -/
def leWordAt (bs : List UInt8) (off : Nat) : UInt64 :=
  (bs.getD off 0).toUInt64 |||
  (bs.getD (off + 1) 0).toUInt64 <<< 8 |||
  (bs.getD (off + 2) 0).toUInt64 <<< 16 |||
  (bs.getD (off + 3) 0).toUInt64 <<< 24 |||
  (bs.getD (off + 4) 0).toUInt64 <<< 32 |||
  (bs.getD (off + 5) 0).toUInt64 <<< 40 |||
  (bs.getD (off + 6) 0).toUInt64 <<< 48 |||
  (bs.getD (off + 7) 0).toUInt64 <<< 56

/-- Domain words `"SSQBMOS2"` + `[gateVars = 2, stateVars = 6, numQueries | (logInvRate << 32)]`
framing `.mosvk` `decider_key_id` derivation (`32` bytes). -/
def deciderKeyDomainWords : List UInt64 :=
  [0x32534F4D42515353,
   UInt64.ofNat gateVars,
   UInt64.ofNat stateVars,
   UInt64.ofNat (numQueries + (logInvRate <<< 32))]

def deciderKeyDomainBytes : List UInt8 :=
  deciderKeyDomainWords.flatMap u64ToLeBytes

/-- Canonical 80-byte `"MOSDESC1"` wire encoding of `canonicalDeciderMosaicDesc` as `10` LE `UInt64` words. -/
def expectedMosvkDescBytes : List UInt8 :=
  encodeMosaicSubcubeDesc canonicalDeciderMosaicDesc

def expectedMosvkDescWords : List UInt64 :=
  (List.range 10).map fun i => leWordAt expectedMosvkDescBytes (8 * i)

/-- Derive the circuit-pinned 32-byte `decider_key_id` written to `state[8..40)`:
`SHA-256(deciderKeyDomainBytes || encodeMosaicSubcubeDesc desc || gbfStructureRoot)`. -/
def deriveDeciderKeyId (mosvkDescRaw gbfStructureRoot : List UInt8) : List UInt8 :=
  Dsig.Sha256.sha256 (deciderKeyDomainBytes ++ (mosvkDescRaw ++ gbfStructureRoot))

/-! ## Field Elements, Normalized Wiedemann Subspace Basis & Novel-Basis BaseFold -/

/-- Read a `K192` element in tower basis (`val3`) from `24` bytes of `bs` at `off`. -/
def elemAt (bs : List UInt8) (off : Nat) : K192 :=
  val3 (leWordAt bs off) (leWordAt bs (off + 8)) (leWordAt bs (off + 16))

/-- Extract a `K192` challenge element from the first `24` bytes of a `32`-byte SHA-256 digest. -/
def challengeOfDigest (d : List UInt8) : K192 :=
  elemAt d 0

/-- Embed a single 64-bit Wiedemann tower word `w ∈ T_6` into `K192 = T_6[Y]/(Y^3 + Y + 1)`. -/
def towerWordElem (w : UInt64) : K192 :=
  val3 w 0 0

/-- Exact 10-level normalized Wiedemann subspace twiddle basis words (`twWordsTable[s][b]` = $v^{(s)}_{b+1}$
with $v^{(s)}_0 = 1$ and $a_s \cdot v^{(s+1)}_{b+1} = (v^{(s)}_{b+2})^2 + v^{(s)}_{b+2}$ in `GF(2^64)`).
All 85 entries lie in the 16-bit subfield `T_4 = GF(2^16) ⊂ T_6`. -/
def twWordsTable : List (List UInt64) :=
  [ -- level 0 (13 words)
    [0x0002, 0x0004, 0x0008, 0x0010, 0x0020, 0x0040, 0x0080, 0x0100, 0x0200, 0x0400, 0x0800, 0x1000, 0x2000],
    -- level 1 (12 words)
    [0x000d, 0x000f, 0x0051, 0x00e3, 0x00e9, 0x00d7, 0x1101, 0x3203, 0x9409, 0x7807, 0x9441, 0x6cc3],
    -- level 2 (11 words)
    [0x0002, 0x0064, 0x00b8, 0x00b1, 0x00d2, 0x4fc0, 0x8540, 0x1f30, 0x2510, 0x1fad, 0x25f6],
    -- level 3 (10 words)
    [0x0007, 0x006a, 0x0065, 0x006e, 0x759b, 0xa0b6, 0x5bff, 0xe99a, 0x5b7b, 0xe94b],
    -- level 4 (9 words)
    [0x0002, 0x0004, 0x0008, 0x14e5, 0x287a, 0x49fd, 0x8e56, 0x4953, 0x8ea1],
    -- level 5 (8 words)
    [0x000d, 0x000f, 0x0098, 0x1491, 0xd321, 0xfbee, 0xd316, 0xfb6e],
    -- level 6 (7 words)
    [0x0002, 0x0047, 0x0089, 0x14f9, 0x285e, 0x1490, 0x28e0],
    -- level 7 (6 words)
    [0x00e5, 0x00d8, 0x00cb, 0x147f, 0x00ce, 0x1419],
    -- level 8 (5 words)
    [0x0002, 0x0004, 0x0008, 0x0010, 0x0020],
    -- level 9 (4 words)
    [0x000d, 0x000f, 0x0051, 0x00e3] ]

/-- Lookup twiddle word $v^{(s)}_{b+1}$ (`0` when `b ≥ 13 - s`). -/
def twWord (s b : Nat) : UInt64 :=
  (twWordsTable.getD s []).getD b 0

/-- Even domain point word $x^{(s)}(j) = \bigoplus_{b=0}^{12} \mathrm{bit}_b(j) \cdot v^{(s)}_{b+1} \in T_6$. -/
def evenTwiddleWord (s j : Nat) : UInt64 :=
  (List.range 13).foldl
    (fun acc b => if j.testBit b then acc ^^^ twWord s b else acc)
    0

/-- Even domain point $x^{(s)}(j) \in K192$ at BaseFold level `s` and pair index `j`. -/
def evenDomainPoint (s j : Nat) : K192 :=
  towerWordElem (evenTwiddleWord s j)

/-- 1-variable Novel-Basis BaseFold fiber fold at level `s`, pair index `j`, challenge `alpha`:
`fold1Var(s, j, α, lo, hi) = lo + (x^{(s)}(j) + α) * (lo + hi)`. -/
def fold1Var (s j : Nat) (alpha lo hi : K192) : K192 :=
  add lo (mul (add (evenDomainPoint s j) alpha) (add lo hi))

/-- 2-variable Novel-Basis BaseFold 4-tuple fold at stage `t` (levels `2*t` and `2*t + 1`),
4-tuple index `q`, and challenges `(alpha0, alpha1)`. -/
def fold2Var (t q : Nat) (alpha0 alpha1 e0 e1 e2 e3 : K192) : K192 :=
  let u0 := fold1Var (2 * t) (2 * q) alpha0 e0 e1
  let u1 := fold1Var (2 * t) (2 * q + 1) alpha0 e2 e3
  fold1Var (2 * t + 1) q alpha1 u0 u1

/-! ## Public Frame Embedding, `Eq. (1)`, `eq(τ, r)`, and Sumcheck Transitions -/

/-- Injective 32-element `K192` multilinear table of the 256-byte `RootPublicFrame` (`payload[0..256)`). -/
def framePubTable (payload : List UInt8) : List K192 :=
  (List.range 32).map fun i => towerWordElem (leWordAt payload (8 * i))

/-- Direct verifier evaluation $\tilde{x}_{\mathrm{pub}}(r'_y)$ on `RootPublicFrame` at `r'_y ∈ K192^5`. -/
def evalFramePubAt (payload : List UInt8) (ryTail : List K192) : K192 :=
  mleEvalPoly (framePubTable payload) ryTail

/-- **Equation (1)**: $\tilde{z}(r_{y,0}, r'_y) = (1 + r_{y,0}) \cdot \tilde{w}(r'_y) + r_{y,0} \cdot \tilde{x}_{\mathrm{pub}}(r'_y)$. -/
def evalCombinedStateZ (ry0 finalWit xPubEval : K192) : K192 :=
  add (mul (add one ry0) finalWit) (mul ry0 xPubEval)

/-- Single coordinate multilinear equality weight $\mathrm{eq}_1(a, b) = a \cdot b + (1 + a) \cdot (1 + b)$ in `K192`. -/
def eq1K192 (a b : K192) : K192 :=
  add (mul a b) (mul (add one a) (add one b))

/-- Exact multilinear equality polynomial $\mathrm{eq}(\tau, r) = \prod_j (\tau_j \cdot r_j + (1 + \tau_j) \cdot (1 + r_j))$ in `K192`. -/
def eqPolyEval : List K192 → List K192 → K192
  | a :: as, b :: bs => mul (eq1K192 a b) (eqPolyEval as bs)
  | _, _ => one

/-- Characteristic-2 degree-3 sumcheck round transition ($P(X) = c_0 + c_1 X + c_2 X^2 + c_3 X^3$
with $P(0) + P(1) = c_1 + c_2 + c_3 = \mathrm{claim}$, so $c_1 = \mathrm{claim} + c_2 + c_3$):
$P(r) = c_0 + r \cdot ((\mathrm{claim} + c_2 + c_3) + r \cdot (c_2 + r \cdot c_3))$. -/
def deg3SumcheckStep (claim c0 c2 c3 r : K192) : K192 :=
  let c23 := add c2 (mul r c3)
  let c1 := add claim (add c2 c3)
  add c0 (mul r (add c1 (mul r c23)))

/-- Characteristic-2 degree-2 sumcheck round transition ($P(X) = c_0 + c_1 X + c_2 X^2$
with $c_1 = \mathrm{claim} + c_2$): $P(r) = c_0 + r \cdot ((\mathrm{claim} + c_2) + r \cdot c_2)$. -/
def sumcheckRoundStep (claim c0 c2 r : K192) : K192 :=
  add c0 (mul r (add (add claim c2) (mul r c2)))

/-! ## Binary SHA-256 Merkle Climb & Multi-Stage BaseFold Cascade Verifiers -/

/-- Climb `depth` binary SHA-256 Merkle levels from `cur` at `idx` using `32`-byte siblings
at `sibOff` inside `payload`. -/
def merkleClimbSha256 (payload : List UInt8) :
    Nat → Nat → Nat → List UInt8 → List UInt8
  | 0, _, _, cur => cur
  | rem + 1, idx, sibOff, cur =>
    let sib := (payload.drop sibOff).take 32
    let next :=
      if idx % 2 == 0 then Dsig.Sha256.sha256 (cur ++ sib)
      else Dsig.Sha256.sha256 (sib ++ cur)
    merkleClimbSha256 payload rem (idx / 2) (sibOff + 32) next

/-- Witness stage specification: `(relOffInQuery, treeHeight, rootOffsetInPayload)`. -/
def witStageSpecs : List (Nat × Nat × Nat) :=
  [ (0,    8, offWitRoot0),
    (304,  7, offWitRoot1),
    (576,  6, offWitRoot2),
    (816,  5, offWitRoot3),
    (1024, 4, offWitRoot4) ]

/-- Structure stage specification: `(relOffInQuery, treeHeight, rootOffsetInPayload)`. -/
def structStageSpecs : List (Nat × Nat × Nat) :=
  [ (1200, 12, offGbfRoot),
    (1680, 10, offStructRoot1),
    (2096, 8,  offStructRoot2),
    (2448, 6,  offStructRoot3),
    (2736, 4,  offStructRoot4) ]

/-- Clean recursive 1-variable Witness BaseFold trajectory verifier parameterized by current
stage `s`, current pair index `idx`, and optional `(prevBit, prevFolded)` from stage `s - 1`. -/
def verifyWitStages (payload : List UInt8) (qOff : Nat)
    (witChals : List K192) (finalWit : K192) :
    Nat → List (Nat × Nat × Nat) → Nat → Option (Nat × K192) → Bool
  | _, [], _, some (_, fLast) => decide (fLast = finalWit)
  | _, [], _, none => false
  | s, (relOff, height, rootOff) :: rest, idx, prev =>
    let stOff := qOff + relOff
    let fiberBytes := (payload.drop stOff).take 48
    let lo := elemAt payload stOff
    let hi := elemAt payload (stOff + 24)
    let linkOk :=
      match prev with
      | none => true
      | some (bit, fPrev) => decide ((if bit == 0 then lo else hi) = fPrev)
    let leafHash := Dsig.Sha256.sha256 fiberBytes
    let climbed := merkleClimbSha256 payload height idx (stOff + 48) leafHash
    let wantRoot := (payload.drop rootOff).take 32
    let alpha := witChals.getD s zero
    let folded := fold1Var s idx alpha lo hi
    linkOk && (climbed == wantRoot) &&
      verifyWitStages payload qOff witChals finalWit (s + 1) rest (idx / 2) (some (idx % 2, folded))

/-- Clean recursive 2-variable Structure BaseFold trajectory verifier parameterized by current
stage `t`, current 4-tuple index `idx`, and optional `(prevSub, prevFolded)` from stage `t - 1`. -/
def verifyStructStages (payload : List UInt8) (qOff : Nat)
    (structChals : List K192) (finalStruct : K192) :
    Nat → List (Nat × Nat × Nat) → Nat → Option (Nat × K192) → Bool
  | _, [], _, some (_, gLast) => decide (gLast = finalStruct)
  | _, [], _, none => false
  | t, (relOff, height, rootOff) :: rest, idx, prev =>
    let stOff := qOff + relOff
    let fiberBytes := (payload.drop stOff).take 96
    let e0 := elemAt payload stOff
    let e1 := elemAt payload (stOff + 24)
    let e2 := elemAt payload (stOff + 48)
    let e3 := elemAt payload (stOff + 72)
    let linkOk :=
      match prev with
      | none => true
      | some (sub, gPrev) =>
        let picked := if sub == 0 then e0 else if sub == 1 then e1 else if sub == 2 then e2 else e3
        decide (picked = gPrev)
    let leafHash := Dsig.Sha256.sha256 fiberBytes
    let climbed := merkleClimbSha256 payload height idx (stOff + 96) leafHash
    let wantRoot := (payload.drop rootOff).take 32
    let a0 := structChals.getD (2 * t) zero
    let a1 := structChals.getD (2 * t + 1) zero
    let folded := fold2Var t idx a0 a1 e0 e1 e2 e3
    linkOk && (climbed == wantRoot) &&
      verifyStructStages payload qOff structChals finalStruct (t + 1) rest (idx / 4) (some (idx % 4, folded))

/-- Verify `rem` consecutive queries starting at global query index `q` from running digest `dig`,
returning `(allOk, finalDigest)`. -/
def verifyQueryRange (payload : List UInt8)
    (witChals structChals : List K192) (finalWit finalStruct : K192) :
    Nat → Nat → List UInt8 → Bool × List UInt8
  | 0, _, dig => (true, dig)
  | rem + 1, q, dig =>
    let dig' := Dsig.Sha256.sha256 dig
    let w0 := (leWordAt dig' 0).toNat
    let idxW0 := w0 % 256
    let idxS0 := (w0 / (2 ^ 32)) % 4096
    let qOff := headerPrefixBytes + q * queryEntryBytes
    let okW := verifyWitStages payload qOff witChals finalWit 0 witStageSpecs idxW0 none
    let okS := verifyStructStages payload qOff structChals finalStruct 0 structStageSpecs idxS0 none
    let (restOk, digEnd) :=
      verifyQueryRange payload witChals structChals finalWit finalStruct rem (q + 1) dig'
    (okW && okS && restOk, digEnd)

/-- Verify all 4 crank batch SHA-256 commitments `payload[1304 + 32*b .. 1304 + 32*(b+1))` against
their 97,680-byte query slices. -/
def verifyBatchCommitments (payload : List UInt8) : Bool :=
  (List.range numCranks).all fun b =>
    let want := (payload.drop (offBatchHashes + 32 * b)).take 32
    let slice := (payload.drop (headerPrefixBytes + b * crankBatchBytes)).take crankBatchBytes
    Dsig.Sha256.sha256 slice == want

/-! ## Transcript Replay, Algebraic Checks & Complete `deciderAcceptsPayload` -/

/-- A, B, C and the constant column. -/
structure Projections where
  a : K192
  b : K192
  c : K192
  d : K192
  deriving DecidableEq

def Projections.combine (v : Projections) (g : K192) : K192 :=
  add v.a (mul g (add v.b (mul g (add v.c (mul g v.d)))))

def Projections.gate (v : Projections) : K192 :=
  add (mul v.a v.b) (add v.c v.d)

def Projections.inner (m : Projections) (g z : K192) : K192 :=
  add (mul (add m.a (mul g (add m.b (mul g m.c)))) z) (mul (mul (mul g g) g) m.d)

def Projections.select (m : Projections) (rs : List K192) : K192 :=
  mleEvalPoly [m.a, m.b, m.c, m.d] rs

/-- Retain the actual Fiat–Shamir points and endpoints for the acceptance theorem. -/
structure Replay where
  tau : List K192
  rx : List K192
  ry0 : K192
  tailPoint : List K192
  rs : List K192
  gamma : K192
  outerClaim : K192
  innerClaim : K192
  gates : Projections
  matrices : Projections
  witness : K192
  querySeed : List UInt8

def Replay.matrixPoint (r : Replay) : List K192 := r.rx ++ (r.ry0 :: r.tailPoint)

def Replay.algebra (r : Replay) (frame : List UInt8) : Bool :=
  decide (mul (eqPolyEval r.tau r.rx) r.gates.gate = r.outerClaim) &&
  decide (r.matrices.inner r.gamma
    (evalCombinedStateZ r.ry0 r.witness (evalFramePubAt frame r.tailPoint)) = r.innerClaim)

def Replay.queries (r : Replay) (payload : List UInt8) : Bool :=
  (verifyQueryRange payload r.tailPoint (r.matrixPoint ++ r.rs) r.witness
    (r.matrices.select r.rs) numQueries 0 r.querySeed).1

def payloadDeciderKeyId (payload : List UInt8) : List UInt8 :=
  deriveDeciderKeyId ((payload.drop offMosvkDesc).take mosvkDescBytesLen) ((payload.drop offGbfRoot).take 32)

def replay (payload : List UInt8) : Replay :=
  let deciderKeyId := payloadDeciderKeyId payload
  let dInit := Dsig.Sha256.sha256 (deciderKeyId ++ payload.take 400)
  let dTau0 := Dsig.Sha256.sha256 dInit
  let tau0 := challengeOfDigest dTau0
  let dTau1 := Dsig.Sha256.sha256 dTau0
  let tau1 := challengeOfDigest dTau1

  -- Phase 1: 2-round degree-3 outer gate sumcheck (initial claim = 0)
  let dOut0 := Dsig.Sha256.sha256 (dTau1 ++ (payload.drop 400).take 72)
  let rx0 := challengeOfDigest dOut0
  let outClaim1 := deg3SumcheckStep zero (elemAt payload 400) (elemAt payload 424) (elemAt payload 448) rx0

  let dOut1 := Dsig.Sha256.sha256 (dOut0 ++ (payload.drop 472).take 72)
  let rx1 := challengeOfDigest dOut1
  let outClaim2 := deg3SumcheckStep outClaim1 (elemAt payload 472) (elemAt payload 496) (elemAt payload 520) rx1

  -- Lockstep absorb struct_root_1, then verify outer sumcheck equation with exact eq(tau, r_x)
  let dAfterSR1 := Dsig.Sha256.sha256 (dOut1 ++ (payload.drop offStructRoot1).take 32)
  let vA := elemAt payload 576
  let vB := elemAt payload 600
  let vC := elemAt payload 624
  let vK := elemAt payload 648
  let gates : Projections := ⟨vA, vB, vC, vK⟩
  -- Absorb (v_A, v_B, v_C, v_K) and squeeze combiner gamma
  let dGamma := Dsig.Sha256.sha256 (dAfterSR1 ++ (payload.drop offGateClaims).take 96)
  let gamma := challengeOfDigest dGamma
  let inClaim0 := gates.combine gamma

  -- Phase 2: 6-round degree-2 inner sumcheck interleaved in lockstep with BaseFold roots
  let dIn0 := Dsig.Sha256.sha256 (dGamma ++ (payload.drop offInnerR0).take 48)
  let ry0 := challengeOfDigest dIn0
  let inClaim1 := sumcheckRoundStep inClaim0 (elemAt payload 672) (elemAt payload 696) ry0

  let dIn1 := Dsig.Sha256.sha256 (dIn0 ++ (payload.drop offInnerR1).take 48)
  let ry1 := challengeOfDigest dIn1
  let inClaim2 := sumcheckRoundStep inClaim1 (elemAt payload 720) (elemAt payload 744) ry1
  let dAfterR1 := Dsig.Sha256.sha256 (dIn1 ++ (payload.drop offWitRoot1).take 64)

  let dIn2 := Dsig.Sha256.sha256 (dAfterR1 ++ (payload.drop offInnerR2).take 48)
  let ry2 := challengeOfDigest dIn2
  let inClaim3 := sumcheckRoundStep inClaim2 (elemAt payload 832) (elemAt payload 856) ry2
  let dAfterR2 := Dsig.Sha256.sha256 (dIn2 ++ (payload.drop offWitRoot2).take 32)

  let dIn3 := Dsig.Sha256.sha256 (dAfterR2 ++ (payload.drop offInnerR3).take 48)
  let ry3 := challengeOfDigest dIn3
  let inClaim4 := sumcheckRoundStep inClaim3 (elemAt payload 912) (elemAt payload 936) ry3
  let dAfterR3 := Dsig.Sha256.sha256 (dIn3 ++ (payload.drop offWitRoot3).take 64)

  let dIn4 := Dsig.Sha256.sha256 (dAfterR3 ++ (payload.drop offInnerR4).take 48)
  let ry4 := challengeOfDigest dIn4
  let inClaim5 := sumcheckRoundStep inClaim4 (elemAt payload 1024) (elemAt payload 1048) ry4
  let dAfterR4 := Dsig.Sha256.sha256 (dIn4 ++ (payload.drop offWitRoot4).take 32)

  let dIn5 := Dsig.Sha256.sha256 (dAfterR4 ++ (payload.drop offInnerR5).take 48)
  let ry5 := challengeOfDigest dIn5
  let inClaim6 := sumcheckRoundStep inClaim5 (elemAt payload 1104) (elemAt payload 1128) ry5
  let dAfterR5 := Dsig.Sha256.sha256 (dIn5 ++ (payload.drop offStructRoot4).take 32)

  -- Final evaluations + Eq. (1) public-frame evaluation + structure suffix fold
  let finalWit := elemAt payload 1184
  let finalMA  := elemAt payload 1208
  let finalMB  := elemAt payload 1232
  let finalMC  := elemAt payload 1256
  let finalMD  := elemAt payload 1280

  let dRs0 := Dsig.Sha256.sha256 (dAfterR5 ++ (payload.drop offFinals).take 120)
  let rs0 := challengeOfDigest dRs0
  let dRs1 := Dsig.Sha256.sha256 dRs0
  let rs1 := challengeOfDigest dRs1
  ⟨[tau0,tau1], [rx0,rx1], ry0, [ry1,ry2,ry3,ry4,ry5], [rs0,rs1], gamma,
   outClaim2, inClaim6, gates, ⟨finalMA,finalMB,finalMC,finalMD⟩, finalWit, dRs1⟩

def canonicalDescriptor (payload : List UInt8) : Bool :=
  (payload.drop offMosvkDesc).take mosvkDescBytesLen == expectedMosvkDescBytes

def replayTranscriptAndAlgebra (payload : List UInt8) :
    Bool × List UInt8 × List K192 × List K192 × K192 × K192 × List UInt8 :=
  let r := replay payload
  (canonicalDescriptor payload && r.algebra (payload.take frameBytes), payloadDeciderKeyId payload,
   r.tailPoint, r.matrixPoint ++ r.rs, r.witness, r.matrices.select r.rs, r.querySeed)

/-- **Pure Lean Circuit-Bound Root Binary Decider Predicate (`deciderAcceptsPayload`)**:
Holds iff `payload` has exact length `392,152`, carries canonical `MOSDESC1` subcube descriptor,
passes Phase 1 outer degree-3 gate sumcheck with exact `eq(τ, r_x)`, passes Phase 2 inner degree-2
sumcheck with `Eq. (1)` evaluated directly on `RootPublicFrame` (`payload[0..256)`), matches all 4
`batch_sha256` slice commitments, and passes all `132` 5-stage Witness + 5-stage Structure
BaseFold query trajectories at rate `1/16`. -/
def deciderAcceptsPayload (payload : List UInt8) : Bool :=
  if payload.length != payloadBytes then false
  else
    let r := replay payload
    canonicalDescriptor payload && r.algebra (payload.take frameBytes) &&
      verifyBatchCommitments payload && r.queries payload

/-- Header commitment stored at `state[72..104)` (`SHA-256(payload[0..1432))`, binding `RootPublicFrame`,
`.mosvk`, all BaseFold oracle roots, sumcheck messages, and all 4 query-batch SHA-256 digests). -/
def payloadHeaderSha256 (payload : List UInt8) : List UInt8 :=
  Dsig.Sha256.sha256 (payload.take headerPrefixBytes)

/-- **Pure Lean `SSQBDEC1` 448-Byte State-Account Contract (`ValidDecidedStateAccount`)**:
Preserves the exact 448-byte `SSQBDEC1` state-account layout consumed by `OP_SETTLE (3)`,
`OP_ESCAPE_FROZEN (7)`, and `TAKE_DECIDER (100)`:
- `[0..8)`: `status = 2` (`DECIDER_CHECKED`)
- `[8..40)`: `payloadDeciderKeyId payload` (pins `.mosvk` `MosaicSubcubeDesc` + `gbf_structure_root`!)
- `[40..72)`: `proofPubkey` (`32` bytes)
- `[72..104)`: `payloadHeaderSha256 payload` (`32` bytes, committing to all `4` `batch_sha256` slices!)
- `[104..136)`: `openerPubkey` (`32` bytes)
- `[136..392)`: `payload.take 256` (`RootPublicFrame`, `32` LE `u64` words, `l1_ref_slot` at `[384..392)`)
- `[392..448)`: `56` zero guard bytes
- AND `deciderAcceptsPayload payload = true`! -/
structure ValidDecidedStateAccount (stateBytes : List UInt8)
    (proofPubkey openerPubkey payload : List UInt8) : Prop where
  stateLen     : stateBytes.length = stateAccountBytes
  statusTwo    : leWordAt stateBytes 0 = 2
  keyIdEq      : (stateBytes.drop 8).take 32 = payloadDeciderKeyId payload
  proofAcctEq  : (stateBytes.drop 40).take 32 = proofPubkey
  digestEq     : (stateBytes.drop 72).take 32 = payloadHeaderSha256 payload
  openerEq     : (stateBytes.drop 104).take 32 = openerPubkey
  frameEq      : (stateBytes.drop 136).take 256 = payload.take 256
  guardZeros   : (stateBytes.drop 392).take 56 = List.replicate 56 0
  deciderSound : deciderAcceptsPayload payload = true

end SolanaLift.Decider
