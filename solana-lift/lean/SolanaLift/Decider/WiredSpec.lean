-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Spec

/-!
# `SolanaLift.Decider.WiredSpec` — Sparse-Wired `GF(2^192)` `MosaicPCS` Root Binary Decider (`SSQBWIR1`)

Upgrades `SolanaLift.Decider` from 4 dense R1CS rows (`gateVars = 2`, `2^10` dense matrices) to a
sparse-wired `2^k`-gate (`10 ≤ k ≤ 18`, parameterized in the pinned `.mosvk` header) `GF(2^192)`
circuit with:

1. **8-Subcube Structure `MosaicPCS` Commitment (`canonicalWiredMosaicDesc k`)**:
   - Subcubes `0..3`: fixed wire-copy permutation `σ = (σ_W, σ_A, σ_B, σ_C)` on `{0, ..., 4·2^k - 1}`
     (`S_perm`, length `2^{k+2}`).
   - Subcubes `4..7`: fixed gate selectors & constants `(K, S_out, q_A, q_C)` (`S_gate`, length `2^{k+2}`).
   - Both codewords share the same `m = k + 2` BaseFold domain and are paired into one height-`(m + 2)`
     SHA-256 Merkle tree `structRoot0` (192-byte leaves), pinned inside `decider_key_id`.

2. **Native `GF(2^192)` Trace & Unconditional Quotient-Tree Permutation**:
   - Witness `V = (W, A, B, C)` (length `2^m`) is committed in `witRoot0` BEFORE challenges `(β, γ)`.
   - Quotient product tree `Q` (length `2^m`) is committed in `quotRoot0` AFTER `(β, γ)`.
   - **Phase 1 (`k` rounds, deg 3)**: sparse gate identity
     `A(r)·B(r) + q_A(r)·A(r) + q_C(r)·C(r) + S_out(r)·W(r) + K(r) = 0`
     fused with direct public `RootPublicFrame` binding `W[0..32) = framePubTable(frame)`.
   - **Phase 2 (`m - 1` rounds, deg 4)**: Quark binary quotient-tree identity
     `Q(x, 1)·R(0, x)·R(1, x) = L(0, x)·L(1, x)` and `Q(x, 0) = Q(0, x)·Q(1, x)` over
     `L(p) = V(p) + β·id(p) + γ` and `R(p) = V(p) + β·S_perm(p) + γ`.
   - **Phase 3 (`m` rounds, deg 2)**: batches all 7 evaluation claims (including `Q(1, 0, ..., 0) = 1`)
     across `(S_perm, S_gate, V, Q)` down to one point `z* ∈ K192^m`.
   - **Phase 4 (`m` rounds, deg 2)**: lockstep combined Novel-Basis BaseFold opening of
     `H = S_perm + ρ·S_gate + ρ^2·V + ρ^3·Q` at `z*`, verified by `numQueryCranks * crankQueries ≥ 132`
     rate-`1/16` queries across `1 + numQueryCranks` transactions into the exact 448-byte
     `VerifiedReceipt` (`status = 2`) consumed by `vault_node.so` `OP_SETTLE (3)`.
-/

namespace SolanaLift.Decider.Wired

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps SolanaLift.Asm SolanaLift.Decider
open Dsig.Piop.MosaicGbf2Acc

/-! ## Protocol Constants & `.mosvk`-Pinned Configuration -/

/-- Minimum sparse gate log2 rows (`2^10 = 1,024` gates; excludes forgeable 4-row `k = 2` demos). -/
def minGateVars : Nat := 10

/-- Maximum sparse gate log2 rows (`2^18 = 262,144` gates; `8 * 2^18 = 2^21 ≤ 2^22` Mosaic band). -/
def maxGateVars : Nat := 18

/-- Minimum total BaseFold queries at rate `1/16` (`(17/32)^132 < 2^{-120}`). -/
def minTotalQueries : Nat := 132

/-- Maximum query cranks (`status ∈ [3 .. 2 + numQueryCranks]`, disjoint from `{0, 1, 2}`). -/
def maxQueryCranks : Nat := 16

/-- Maximum queries per crank transaction. -/
def maxCrankQueries : Nat := 64

/-- Fixed log2 inverse Reed–Solomon / BaseFold rate (`R = 4`, rate `ρ = 1/16`). -/
def wiredLogInvRate : Nat := 4

/-- Byte width of the 8-slot `MOSDESC1` descriptor (`16 + 8 * 16 = 144` bytes). -/
def wiredMosvkDescBytesLen : Nat := 144

/-- Byte width of the 4 × `u32` `WiredConfig` wire header (`16` bytes). -/
def wiredCfgBytesLen : Nat := 16

/-- Fixed header prefix offsets relative to `payloadStart` (`acct 0` byte `64`). -/
def offWFrame      : Nat := 0     -- 256B: RootPublicFrame
def offWCfg        : Nat := 256   -- 16B:  [k, numQueryCranks, crankQueries, logInvRate] (LE u32)
def offWMosvkDesc  : Nat := 272   -- 144B: 8-slot MOSDESC1
def offWStructRoot : Nat := 416   -- 32B:  height (m+2) SHA-256 Merkle root of paired 192B leaves
def offWWitRoot    : Nat := 448   -- 32B:  height (m+2) SHA-256 Merkle root of 96B V_cw leaves
def offWQuotRoot   : Nat := 480   -- 32B:  height (m+2) SHA-256 Merkle root of 96B Q_cw leaves
def offWP1Rounds   : Nat := 512   -- 72*k bytes: Phase 1 deg-3 sumcheck rounds

/-- Parameterized `.mosvk` configuration for a sparse-wired `2^k`-gate `GF(2^192)` circuit. -/
structure WiredConfig where
  k              : Nat
  numQueryCranks : Nat
  crankQueries   : Nat
  logInvRate     : Nat := wiredLogInvRate
  deriving DecidableEq, Repr, Inhabited

/-- Multilinear arity of each 4-column table (`S_perm`, `S_gate`, `V`, `Q`): `m = k + 2`. -/
def WiredConfig.m (cfg : WiredConfig) : Nat := cfg.k + 2

/-- Number of sparse-wired rows `N = 2^k`. -/
def WiredConfig.numRows (cfg : WiredConfig) : Nat := 2 ^ cfg.k

/-- Total cells across all 4 witness columns `4N = 2^m`. -/
def WiredConfig.numCells (cfg : WiredConfig) : Nat := 2 ^ cfg.m

/-- Number of 2-variable `fold2Var20` BaseFold stages (`⌊m / 2⌋`). -/
def WiredConfig.numFold2 (cfg : WiredConfig) : Nat := cfg.m / 2

/-- Whether `m` is odd and requires a final 1-variable `fold1Var20` tail stage (height `4`). -/
def WiredConfig.hasTail1 (cfg : WiredConfig) : Bool := cfg.m % 2 == 1

/-- Total BaseFold folding stages (`⌈m / 2⌉`). -/
def WiredConfig.numStages (cfg : WiredConfig) : Nat := (cfg.m + 1) / 2

/-- Number of intermediate combined BaseFold Merkle roots absorbed during Phase 4 (`numStages - 1`). -/
def WiredConfig.numBfRoots (cfg : WiredConfig) : Nat := cfg.numStages - 1

/-- Total BaseFold queries checked across all query cranks. -/
def WiredConfig.totalQueries (cfg : WiredConfig) : Nat := cfg.numQueryCranks * cfg.crankQueries

/-- On-chain & specification validity predicate for `WiredConfig`. -/
def WiredConfig.ok (cfg : WiredConfig) : Bool :=
  decide (minGateVars ≤ cfg.k) &&
  decide (cfg.k ≤ maxGateVars) &&
  decide (1 ≤ cfg.numQueryCranks) &&
  decide (cfg.numQueryCranks ≤ maxQueryCranks) &&
  decide (1 ≤ cfg.crankQueries) &&
  decide (cfg.crankQueries ≤ maxCrankQueries) &&
  decide (minTotalQueries ≤ cfg.totalQueries) &&
  decide (cfg.logInvRate = wiredLogInvRate)

/-- Dynamic header section byte offsets determined solely by `cfg`. -/
def WiredConfig.offP1Evals (cfg : WiredConfig) : Nat :=
  offWP1Rounds + 72 * cfg.k

def WiredConfig.offP2Rounds (cfg : WiredConfig) : Nat :=
  cfg.offP1Evals + 192

def WiredConfig.offP2Evals (cfg : WiredConfig) : Nat :=
  cfg.offP2Rounds + 96 * (cfg.m - 1)

def WiredConfig.offP3Rounds (cfg : WiredConfig) : Nat :=
  cfg.offP2Evals + 192

def WiredConfig.offP3Evals (cfg : WiredConfig) : Nat :=
  cfg.offP3Rounds + 48 * cfg.m

def WiredConfig.offP4Rounds (cfg : WiredConfig) : Nat :=
  cfg.offP3Evals + 96

def WiredConfig.phase4Bytes (cfg : WiredConfig) : Nat :=
  48 * cfg.m + 32 * cfg.numBfRoots

def WiredConfig.offFinalH (cfg : WiredConfig) : Nat :=
  cfg.offP4Rounds + cfg.phase4Bytes

def WiredConfig.offBatchHashes (cfg : WiredConfig) : Nat :=
  cfg.offFinalH + 24

def WiredConfig.headerBytes (cfg : WiredConfig) : Nat :=
  cfg.offBatchHashes + 32 * cfg.numQueryCranks

/-- Stage-0 query bytes: 192B paired structure leaf + 96B witness leaf + 96B quotient leaf +
three Merkle paths of height `m + 2`. -/
def WiredConfig.stage0QueryBytes (cfg : WiredConfig) : Nat :=
  384 + 96 * (cfg.m + 2)

/-- Combined BaseFold stage `t ∈ [1 .. numFold2 - 1]` Merkle height (`m + 2 - 2*t`). -/
def WiredConfig.stageHeight (cfg : WiredConfig) (t : Nat) : Nat :=
  cfg.m + 2 - 2 * t

/-- Bytes for combined BaseFold stages `1 .. numStages - 1` of one query. -/
def WiredConfig.tailStagesQueryBytes (cfg : WiredConfig) : Nat :=
  let fold2Rest := (List.range (cfg.numFold2 - 1)).foldl
    (fun acc i => acc + 96 + 32 * cfg.stageHeight (i + 1)) 0
  fold2Rest + (if cfg.hasTail1 then 48 + 32 * 4 else 0)

/-- Total bytes for one query opening. -/
def WiredConfig.queryEntryBytes (cfg : WiredConfig) : Nat :=
  cfg.stage0QueryBytes + cfg.tailStagesQueryBytes

/-- Total bytes for one query crank batch (`crankQueries * queryEntryBytes`). -/
def WiredConfig.crankBatchBytes (cfg : WiredConfig) : Nat :=
  cfg.crankQueries * cfg.queryEntryBytes

/-- Total byte length of a `SSQBWIR1` proof payload past `proofHeaderSkip` (`64`). -/
def WiredConfig.payloadBytes (cfg : WiredConfig) : Nat :=
  cfg.headerBytes + cfg.numQueryCranks * cfg.crankBatchBytes

/-- Little-endian 4-byte encoding of a `UInt32`. -/
def u32ToLeBytes (w : UInt32) : List UInt8 :=
  (List.range 4).map fun i => (w >>> UInt32.ofNat (8 * i)).toUInt8

/-- Little-endian `UInt32` read from 4 bytes of `bs` at `off`. -/
def leU32At (bs : List UInt8) (off : Nat) : UInt32 :=
  (bs.getD off 0).toUInt32 |||
  (bs.getD (off + 1) 0).toUInt32 <<< 8 |||
  (bs.getD (off + 2) 0).toUInt32 <<< 16 |||
  (bs.getD (off + 3) 0).toUInt32 <<< 24

/-- Encode `WiredConfig` to its canonical 16-byte wire representation. -/
def WiredConfig.toBytes (cfg : WiredConfig) : List UInt8 :=
  u32ToLeBytes (UInt32.ofNat cfg.k) ++
  u32ToLeBytes (UInt32.ofNat cfg.numQueryCranks) ++
  u32ToLeBytes (UInt32.ofNat cfg.crankQueries) ++
  u32ToLeBytes (UInt32.ofNat cfg.logInvRate)

/-- Decode `WiredConfig` from `payload[256..272)`. -/
def parseWiredConfig (payload : List UInt8) : WiredConfig :=
  { k              := (leU32At payload offWCfg).toNat
    numQueryCranks := (leU32At payload (offWCfg + 4)).toNat
    crankQueries   := (leU32At payload (offWCfg + 8)).toNat
    logInvRate     := (leU32At payload (offWCfg + 12)).toNat }

/-! ## Canonical 8-Slot `.mosvk` Layout & `decider_key_id` Derivation (`SSQBWIR1`) -/

/-- Canonical 8-slot deployable `MosaicPCS` layout packing
`(σ_W, σ_A, σ_B, σ_C, K, S_out, q_A, q_C)` of size `2^k` each into `2^{k+3}` total entries. -/
def canonicalWiredMosaicDesc (k : Nat) : MosaicSubcubeDesc :=
  packMosaicLayout
    [(0, k), (1, k), (2, k), (3, k), (4, k), (5, k), (6, k), (7, k)]

def expectedWiredMosvkDescBytes (k : Nat) : List UInt8 :=
  encodeMosaicSubcubeDesc (canonicalWiredMosaicDesc k)

/-- Domain separation prefix for `SSQBWIR1`: `"SSQBWIR1"` (`0x3152495742515353`) + `24` zero bytes (`32` B). -/
def wiredDomainWords : List UInt64 :=
  [0x3152495742515353, 0, 0, 0]

def wiredDomainBytes : List UInt8 :=
  wiredDomainWords.flatMap u64ToLeBytes

/-- Derive the circuit-pinned 32-byte `decider_key_id` written to `state[8..40)`:
`SHA-256(wiredDomainBytes || cfgBytes || mosvkDescBytes || structRoot0)`. -/
def deriveWiredKeyId (cfgBytes mosvkDescBytes structRoot0 : List UInt8) : List UInt8 :=
  Dsig.Sha256.sha256 (wiredDomainBytes ++ (cfgBytes ++ (mosvkDescBytes ++ structRoot0)))

def payloadWiredKeyId (payload : List UInt8) : List UInt8 :=
  deriveWiredKeyId
    ((payload.drop offWCfg).take wiredCfgBytesLen)
    ((payload.drop offWMosvkDesc).take wiredMosvkDescBytesLen)
    ((payload.drop offWStructRoot).take 32)

def canonicalWiredDescriptor (cfg : WiredConfig) (payload : List UInt8) : Bool :=
  (payload.drop offWMosvkDesc).take wiredMosvkDescBytesLen == expectedWiredMosvkDescBytes cfg.k

/-! ## 20-Level Normalized Wiedemann Subspace Basis (`2^{24}` Domain for `k ≤ 18`) -/

/-- Exact 20-level normalized Wiedemann subspace twiddle basis words (`twWordsTable20[s][b]` = $v^{(s)}_{b+1}$
with $v^{(s)}_0 = 1$ and $a_s \cdot v^{(s+1)}_{b+1} = (v^{(s)}_{b+2})^2 + v^{(s)}_{b+2}$ in `GF(2^64)`).
All 270 entries lie in the 32-bit subfield `T_5 = GF(2^32) ⊂ T_6`. -/
def twWordsTable20 : List (List UInt64) :=
  [
    -- level 0 (23 words)
    [0x00000002, 0x00000004, 0x00000008, 0x00000010, 0x00000020, 0x00000040, 0x00000080, 0x00000100, 0x00000200, 0x00000400, 0x00000800, 0x00001000, 0x00002000, 0x00004000, 0x00008000, 0x00010000, 0x00020000, 0x00040000, 0x00080000, 0x00100000, 0x00200000, 0x00400000, 0x00800000],
    -- level 1 (22 words)
    [0x0000000d, 0x0000000f, 0x00000051, 0x000000e3, 0x000000e9, 0x000000d7, 0x00001101, 0x00003203, 0x00009409, 0x00007807, 0x00009441, 0x00006cc3, 0x0000baa9, 0x00002557, 0x01010001, 0x03020003, 0x09040009, 0x07080007, 0x41100041, 0xc32000c3, 0xa94000a9, 0x57800057],
    -- level 2 (21 words)
    [0x00000002, 0x00000064, 0x000000b8, 0x000000b1, 0x000000d2, 0x00004fc0, 0x00008540, 0x00001f30, 0x00002510, 0x00001fad, 0x000025f6, 0x00007e95, 0x000097ea, 0xc0333000, 0x40111000, 0x30dcd000, 0x10646000, 0xada59500, 0xf6faea00, 0x95874700, 0xeac98900],
    -- level 3 (20 words)
    [0x00000007, 0x0000006a, 0x00000065, 0x0000006e, 0x0000759b, 0x0000a0b6, 0x00005bff, 0x0000e99a, 0x00005b7b, 0x0000e94b, 0x00009cad, 0x000006ce, 0x9b6ca7fc, 0xb6eb6ea8, 0xff14c38c, 0x9ae05248, 0x7bbc2d19, 0x4bcd8e37, 0xad26ace0, 0xce9a1f90],
    -- level 4 (19 words)
    [0x00000002, 0x00000004, 0x00000008, 0x000014e5, 0x0000287a, 0x000049fd, 0x00008e56, 0x00004953, 0x00008ea1, 0x00009adc, 0x0000ef64, 0xe5ba37ff, 0x7adf1955, 0xfd26c5bb, 0x563b4add, 0x53ac76f4, 0xa1f49b58, 0xdc6751b9, 0x64b9a2de],
    -- level 5 (18 words)
    [0x0000000d, 0x0000000f, 0x00000098, 0x00001491, 0x0000d321, 0x0000fbee, 0x0000d316, 0x0000fb6e, 0x0000fb7f, 0x00003c36, 0x9829dce2, 0x91ad8f6e, 0x21417d27, 0xeee52ea5, 0x16f2bad0, 0x6e0d1344, 0x7f5c0453, 0x369f5d4b],
    -- level 6 (17 words)
    [0x00000002, 0x00000047, 0x00000089, 0x000014f9, 0x0000285e, 0x00001490, 0x000028e0, 0x00002813, 0x00003c21, 0x47e46d67, 0x8978b6b9, 0xf93b9253, 0x5e1de3a1, 0x90bd6245, 0xe0d6b38a, 0x1359dde3, 0x21ae6671],
    -- level 7 (16 words)
    [0x000000e5, 0x000000d8, 0x000000cb, 0x0000147f, 0x000000ce, 0x00001419, 0x00001494, 0x0000146f, 0xe5ae61f5, 0xd8bdbec8, 0xcbcc7451, 0x7fb37ea0, 0xce9cc541, 0x19c5ed86, 0x94fd52c1, 0x6ff22c60],
    -- level 8 (15 words)
    [0x00000002, 0x00000004, 0x00000008, 0x00000010, 0x00000020, 0x00000040, 0x00000080, 0x0110e926, 0x02207e3b, 0x0440fa81, 0x08805fc2, 0x10416ee2, 0x2082b773, 0x40941ff8, 0x80e8255c],
    -- level 9 (14 words)
    [0x0000000d, 0x0000000f, 0x00000051, 0x000000e3, 0x000000e9, 0x000000d7, 0x00008a94, 0x0110ac5a, 0x0dd0bd0f, 0x0ff0918b, 0x51c58c52, 0xe3ce2613, 0xe96ea178, 0xd74d4c1c],
    -- level 10 (13 words)
    [0x00000002, 0x00000064, 0x000000b8, 0x000000b1, 0x000000d2, 0x0000dab4, 0x00006fd8, 0x0110b0d7, 0x0220d069, 0x64565eaa, 0xb8aba7ff, 0xb13b167b, 0xd21d2b9d],
    -- level 11 (12 words)
    [0x00000007, 0x0000006a, 0x00000065, 0x0000006e, 0x000041d3, 0x00001906, 0x0000cdf6, 0x01103b7a, 0x0770d65e, 0x6ab6e353, 0x65464f4d, 0x6ef6dcb0],
    -- level 12 (11 words)
    [0x00000002, 0x00000004, 0x00000008, 0x0000e51f, 0x00007a25, 0x0000fd4b, 0x0000568d, 0x0110badc, 0x0220df64, 0x04402637, 0x08803b19],
    -- level 13 (10 words)
    [0x0000000d, 0x0000000f, 0x00007667, 0x000008c1, 0x00009a94, 0x00008837, 0x000087fc, 0x0110f474, 0x0dd05ad7, 0x0ff0d389],
    -- level 14 (9 words)
    [0x00000002, 0x00009c1e, 0x0000e427, 0x0000a677, 0x0000fb99, 0x000071b1, 0x000092d2, 0x01107c2a, 0x0220943f],
    -- level 15 (8 words)
    [0x00005d4a, 0x000067db, 0x0000efc9, 0x00003cf0, 0x0000534f, 0x0000837b, 0x0000be88, 0x0110156e],
    -- level 16 (7 words)
    [0x00000002, 0x00000004, 0x00000008, 0x00000010, 0x00000020, 0x00000040, 0x00000080],
    -- level 17 (6 words)
    [0x0000000d, 0x0000000f, 0x00000051, 0x000000e3, 0x000000e9, 0x000000d7],
    -- level 18 (5 words)
    [0x00000002, 0x00000064, 0x000000b8, 0x000000b1, 0x000000d2],
    -- level 19 (4 words)
    [0x00000007, 0x0000006a, 0x00000065, 0x0000006e]
  ]

/-- Lookup twiddle word $v^{(s)}_{b+1}$ (`0` when `b ≥ 23 - s`). -/
def twWord20 (s b : Nat) : UInt64 :=
  (twWordsTable20.getD s []).getD b 0

/-- Even domain point word $x^{(s)}(j) = \bigoplus_{b=0}^{22} \mathrm{bit}_b(j) \cdot v^{(s)}_{b+1} \in T_5 \subset T_6$. -/
def evenTwiddleWord20 (s j : Nat) : UInt64 :=
  (List.range 23).foldl
    (fun acc b => if j.testBit b then acc ^^^ twWord20 s b else acc)
    0

/-- Even domain point $x^{(s)}(j) \in K192$ at BaseFold level `s` and pair index `j`. -/
def evenDomainPoint20 (s j : Nat) : K192 :=
  towerWordElem (evenTwiddleWord20 s j)

/-- 1-variable Novel-Basis BaseFold fiber fold at level `s`, pair index `j`, challenge `alpha`. -/
def fold1Var20 (s j : Nat) (alpha lo hi : K192) : K192 :=
  add lo (mul (add (evenDomainPoint20 s j) alpha) (add lo hi))

/-- 2-variable Novel-Basis BaseFold 4-tuple fold at stage `t` (levels `2*t` and `2*t + 1`). -/
def fold2Var20 (t q : Nat) (alpha0 alpha1 e0 e1 e2 e3 : K192) : K192 :=
  let u0 := fold1Var20 (2 * t) (2 * q) alpha0 e0 e1
  let u1 := fold1Var20 (2 * t) (2 * q + 1) alpha0 e2 e3
  fold1Var20 (2 * t + 1) q alpha1 u0 u1

/-! ## Sumcheck, Identity-Index MLE, Public-Frame Weight & Linear Combiners -/

/-- Characteristic-2 degree-4 sumcheck round transition
($P(X) = c_0 + c_1 X + c_2 X^2 + c_3 X^3 + c_4 X^4$ with
$P(0) + P(1) = c_1 + c_2 + c_3 + c_4 = \mathrm{claim}$, so $c_1 = \mathrm{claim} + c_2 + c_3 + c_4$):
$P(r) = c_0 + r \cdot (c_1 + r \cdot (c_2 + r \cdot (c_3 + r \cdot c_4)))$. -/
def deg4SumcheckStep (claim c0 c2 c3 c4 r : K192) : K192 :=
  let c34 := add c3 (mul r c4)
  let c234 := add c2 (mul r c34)
  let c1 := add claim (add c2 (add c3 c4))
  add c0 (mul r (add c1 (mul r c234)))

/-- Exact multilinear evaluation of `p ↦ towerWordElem p` at `(0, x_0, ..., x_{m-2})`:
in characteristic 2, `towerWordElem (∑ b_j · 2^{j+1}) = ∑ b_j · towerWordElem (2^{j+1})`. -/
def evalIdEvenAt (xp : List K192) : K192 :=
  xp.zipIdx.foldl
    (fun acc (xj, j) => add acc (mul xj (towerWordElem (1 <<< UInt64.ofNat (j + 1)))))
    zero

/-- Public-frame indicator weight `eq((τ_0..τ_4, 0..0), r_g)` over `k ≥ 5` coordinates. -/
def eqPubPointEval (tauGate rg : List K192) : K192 :=
  let low := eqPolyEval (tauGate.take 5) (rg.take 5)
  let high := (rg.drop 5).foldl (fun acc rj => mul acc (add one rj)) one
  mul low high

/-- Unit point `u_3 = (1, 0, ..., 0)` equality weight `eq(u_3, z) = z_0 · ∏_{j≥1} (1 + z_j)`. -/
def eqUnit1Eval : List K192 → K192
  | [] => zero
  | z0 :: zs => zs.foldl (fun acc zj => mul acc (add one zj)) z0

/-- Combine 4 `K192` elements via Horner's rule: `e0 + r*(e1 + r*(e2 + r*e3))`. -/
def horner4 (r e0 e1 e2 e3 : K192) : K192 :=
  add e0 (mul r (add e1 (mul r (add e2 (mul r e3)))))

/-- Squeeze `n` consecutive Fiat–Shamir challenges by stepping `d := sha256 d`. -/
def squeezeChallenges : Nat → List UInt8 → List K192 × List UInt8
  | 0, d => ([], d)
  | n + 1, d =>
    let d' := Dsig.Sha256.sha256 d
    let (rest, dEnd) := squeezeChallenges n d'
    (challengeOfDigest d' :: rest, dEnd)

/-- Run `rem` consecutive degree-3 sumcheck rounds starting at byte offset `off`. -/
def runDeg3Rounds (payload : List UInt8) :
    Nat → Nat → List UInt8 → K192 → List K192 × K192 × List UInt8
  | 0, _, d, claim => ([], claim, d)
  | rem + 1, off, d, claim =>
    let d' := Dsig.Sha256.sha256 (d ++ (payload.drop off).take 72)
    let r := challengeOfDigest d'
    let claim' := deg3SumcheckStep claim (elemAt payload off) (elemAt payload (off + 24)) (elemAt payload (off + 48)) r
    let (rs, cEnd, dEnd) := runDeg3Rounds payload rem (off + 72) d' claim'
    (r :: rs, cEnd, dEnd)

/-- Run `rem` consecutive degree-4 sumcheck rounds starting at byte offset `off`. -/
def runDeg4Rounds (payload : List UInt8) :
    Nat → Nat → List UInt8 → K192 → List K192 × K192 × List UInt8
  | 0, _, d, claim => ([], claim, d)
  | rem + 1, off, d, claim =>
    let d' := Dsig.Sha256.sha256 (d ++ (payload.drop off).take 96)
    let r := challengeOfDigest d'
    let claim' := deg4SumcheckStep claim
      (elemAt payload off) (elemAt payload (off + 24)) (elemAt payload (off + 48)) (elemAt payload (off + 72)) r
    let (rs, cEnd, dEnd) := runDeg4Rounds payload rem (off + 96) d' claim'
    (r :: rs, cEnd, dEnd)

/-- Run `rem` consecutive degree-2 sumcheck rounds starting at byte offset `off`. -/
def runDeg2Rounds (payload : List UInt8) :
    Nat → Nat → List UInt8 → K192 → List K192 × K192 × List UInt8
  | 0, _, d, claim => ([], claim, d)
  | rem + 1, off, d, claim =>
    let d' := Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48)
    let r := challengeOfDigest d'
    let claim' := sumcheckRoundStep claim (elemAt payload off) (elemAt payload (off + 24)) r
    let (rs, cEnd, dEnd) := runDeg2Rounds payload rem (off + 48) d' claim'
    (r :: rs, cEnd, dEnd)

/-- Run Phase 4 lockstep BaseFold sumcheck (`m` degree-2 rounds interleaved with `numBfRoots` 32-byte
combined oracle roots absorbed after every odd round `j` with `j + 1 < m`), returning
`(r_bf, bfRootOffsets, claimEnd, dEnd)`. -/
def runPhase4Rounds (payload : List UInt8) (m j off : Nat) (d : List UInt8) (claim : K192) :
    List K192 × List Nat × K192 × List UInt8 :=
  if j < m then
    let d1 := Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48)
    let r := challengeOfDigest d1
    let claim' := sumcheckRoundStep claim (elemAt payload off) (elemAt payload (off + 24)) r
    let off1 := off + 48
    if j % 2 == 1 && j + 1 < m then
      let d2 := Dsig.Sha256.sha256 (d1 ++ (payload.drop off1).take 32)
      let (rs, roots, cEnd, dEnd) := runPhase4Rounds payload m (j + 1) (off1 + 32) d2 claim'
      (r :: rs, off1 :: roots, cEnd, dEnd)
    else
      let (rs, roots, cEnd, dEnd) := runPhase4Rounds payload m (j + 1) off1 d1 claim'
      (r :: rs, roots, cEnd, dEnd)
  else
    ([], [], claim, d)
termination_by m - j

/-! ## Multi-Stage Combined BaseFold Query Verifier -/

/-- Verify combined BaseFold stages `1 .. numFold2 - 1` (each 2-var `fold2Var20` over 96B leaves)
and optional final 1-var `fold1Var20` tail stage (height 4, 48B leaf) when `m` is odd. -/
def verifyCombinedRest (payload : List UInt8) (cfg : WiredConfig)
    (rBf : List K192) (finalH : K192) :
    Nat → List Nat → Nat → Nat → Nat → K192 → Bool
  | t, rootOff :: restRoots, curOff, idx, sub, prevFold =>
    if t < cfg.numFold2 then
      let e0 := elemAt payload curOff
      let e1 := elemAt payload (curOff + 24)
      let e2 := elemAt payload (curOff + 48)
      let e3 := elemAt payload (curOff + 72)
      let picked := if sub == 0 then e0 else if sub == 1 then e1 else if sub == 2 then e2 else e3
      let linkOk := decide (picked = prevFold)
      let h := cfg.stageHeight t
      let leafHash := Dsig.Sha256.sha256 ((payload.drop curOff).take 96)
      let climbed := merkleClimbSha256 payload h idx (curOff + 96) leafHash
      let wantRoot := (payload.drop rootOff).take 32
      let a0 := rBf.getD (2 * t) zero
      let a1 := rBf.getD (2 * t + 1) zero
      let folded := fold2Var20 t idx a0 a1 e0 e1 e2 e3
      let nextOff := curOff + 96 + 32 * h
      -- Transition to next stage: if next is another fold2Var20 stage, index divides by 4;
      -- if next is the odd-m fold1Var20 tail stage, index divides by 2!
      let nextIdx := if t + 1 < cfg.numFold2 then idx / 4 else idx / 2
      let nextSub := if t + 1 < cfg.numFold2 then idx % 4 else idx % 2
      linkOk && (climbed == wantRoot) &&
        verifyCombinedRest payload cfg rBf finalH (t + 1) restRoots nextOff nextIdx nextSub folded
    else
      -- Tail 1-variable stage for odd `m`: height = 4, 48B leaf
      let lo := elemAt payload curOff
      let hi := elemAt payload (curOff + 24)
      let picked := if sub == 0 then lo else hi
      let linkOk := decide (picked = prevFold)
      let leafHash := Dsig.Sha256.sha256 ((payload.drop curOff).take 48)
      let climbed := merkleClimbSha256 payload 4 idx (curOff + 48) leafHash
      let wantRoot := (payload.drop rootOff).take 32
      let alpha := rBf.getD (cfg.m - 1) zero
      let folded := fold1Var20 (cfg.m - 1) idx alpha lo hi
      linkOk && (climbed == wantRoot) && decide (folded = finalH)
  | _, [], _, _, _, prevFold =>
    decide (prevFold = finalH)

/-- Verify a single BaseFold query at byte offset `qOff` and Stage-0 quad index `idx0 < 2^(m + 2)`:
opens `structRoot0` (192B leaf), `witRoot0` (96B leaf), `quotRoot0` (96B leaf) at `idx0`, linearly
combines with `ρ_pcs`, folds Stage 0 via `fold2Var20`, and checks all remaining combined stages. -/
def verifyWiredOneQuery (payload : List UInt8) (cfg : WiredConfig)
    (rhoPcs : K192) (rBf : List K192) (bfRootOffs : List Nat) (finalH : K192)
    (qOff idx0 : Nat) : Bool :=
  let h0 := cfg.m + 2
  -- 1. Structure leaf (192B = 4 elems of S_perm || 4 elems of S_gate) + h0 siblings
  let sOff := qOff
  let sp0 := elemAt payload sOff
  let sp1 := elemAt payload (sOff + 24)
  let sp2 := elemAt payload (sOff + 48)
  let sp3 := elemAt payload (sOff + 72)
  let sg0 := elemAt payload (sOff + 96)
  let sg1 := elemAt payload (sOff + 120)
  let sg2 := elemAt payload (sOff + 144)
  let sg3 := elemAt payload (sOff + 168)
  let sClimbed := merkleClimbSha256 payload h0 idx0 (sOff + 192)
    (Dsig.Sha256.sha256 ((payload.drop sOff).take 192))
  let sOk := sClimbed == (payload.drop offWStructRoot).take 32
  -- 2. Witness leaf (96B = 4 elems of V) + h0 siblings
  let wOff := sOff + 192 + 32 * h0
  let v0 := elemAt payload wOff
  let v1 := elemAt payload (wOff + 24)
  let v2 := elemAt payload (wOff + 48)
  let v3 := elemAt payload (wOff + 72)
  let wClimbed := merkleClimbSha256 payload h0 idx0 (wOff + 96)
    (Dsig.Sha256.sha256 ((payload.drop wOff).take 96))
  let wOk := wClimbed == (payload.drop offWWitRoot).take 32
  -- 3. Quotient leaf (96B = 4 elems of Q) + h0 siblings
  let rOff := wOff + 96 + 32 * h0
  let q0 := elemAt payload rOff
  let q1 := elemAt payload (rOff + 24)
  let q2 := elemAt payload (rOff + 48)
  let q3 := elemAt payload (rOff + 72)
  let qClimbed := merkleClimbSha256 payload h0 idx0 (rOff + 96)
    (Dsig.Sha256.sha256 ((payload.drop rOff).take 96))
  let qOk := qClimbed == (payload.drop offWQuotRoot).take 32
  -- 4. Linear combine into combined Stage-0 4-tuple and fold 2 vars
  let e0 := horner4 rhoPcs sp0 sg0 v0 q0
  let e1 := horner4 rhoPcs sp1 sg1 v1 q1
  let e2 := horner4 rhoPcs sp2 sg2 v2 q2
  let e3 := horner4 rhoPcs sp3 sg3 v3 q3
  let a0 := rBf.getD 0 zero
  let a1 := rBf.getD 1 zero
  let folded0 := fold2Var20 0 idx0 a0 a1 e0 e1 e2 e3
  let restOff := rOff + 96 + 32 * h0
  let nextIdx := if 1 < cfg.numFold2 then idx0 / 4 else idx0 / 2
  let nextSub := if 1 < cfg.numFold2 then idx0 % 4 else idx0 % 2
  sOk && wOk && qOk &&
    verifyCombinedRest payload cfg rBf finalH 1 bfRootOffs restOff nextIdx nextSub folded0

/-- Verify `rem` consecutive queries starting at global query index `q` from running digest `dig`. -/
def verifyWiredQueryRange (payload : List UInt8) (cfg : WiredConfig)
    (rhoPcs : K192) (rBf : List K192) (bfRootOffs : List Nat) (finalH : K192) :
    Nat → Nat → List UInt8 → Bool × List UInt8
  | 0, _, dig => (true, dig)
  | rem + 1, q, dig =>
    let dig' := Dsig.Sha256.sha256 dig
    let idx0 := (leWordAt dig' 0).toNat % (2 ^ (cfg.m + 2))
    let qOff := cfg.headerBytes + q * cfg.queryEntryBytes
    let okQ := verifyWiredOneQuery payload cfg rhoPcs rBf bfRootOffs finalH qOff idx0
    let (restOk, digEnd) :=
      verifyWiredQueryRange payload cfg rhoPcs rBf bfRootOffs finalH rem (q + 1) dig'
    (okQ && restOk, digEnd)

/-- Verify all `numQueryCranks` batch SHA-256 commitments in the header against their query slices. -/
def verifyWiredBatchCommitments (cfg : WiredConfig) (payload : List UInt8) : Bool :=
  (List.range cfg.numQueryCranks).all fun b =>
    let want := (payload.drop (cfg.offBatchHashes + 32 * b)).take 32
    let slice := (payload.drop (cfg.headerBytes + b * cfg.crankBatchBytes)).take cfg.crankBatchBytes
    Dsig.Sha256.sha256 slice == want

/-! ## Complete Transcript Replay, Algebraic Checks & `wiredAcceptsPayload` -/

/-- Retained Fiat–Shamir challenges, claims, and evaluations of one `SSQBWIR1` transcript. -/
structure WiredReplay where
  cfg          : WiredConfig
  beta         : K192
  gamma        : K192
  tauGate      : List K192
  alphaPub     : K192
  rg           : List K192
  claim1End    : K192
  -- Phase 1 evaluations at r_g
  vW           : K192
  vA           : K192
  vB           : K192
  vC           : K192
  gK           : K192
  gS           : K192
  gQA          : K192
  gQC          : K192
  yg           : List K192
  -- Phase 2
  tauTree      : List K192
  alphaInt     : K192
  xp           : List K192
  claim2End    : K192
  qHi          : K192
  qLo          : K192
  q0           : K192
  q1           : K192
  v0           : K192
  v1           : K192
  sp0          : K192
  sp1          : K192
  bp           : K192
  -- Phase 3
  mu           : K192
  lam          : K192
  zStar        : List K192
  claim3End    : K192
  eSp          : K192
  eSg          : K192
  eV           : K192
  eQ           : K192
  -- Phase 4
  rhoPcs       : K192
  rBf          : List K192
  bfRootOffs   : List Nat
  claim4End    : K192
  finalH       : K192
  querySeed    : List UInt8

def WiredReplay.u0 (r : WiredReplay) : List K192 := r.rg ++ r.yg
def WiredReplay.u1 (r : WiredReplay) : List K192 := r.bp :: r.xp
def WiredReplay.u2 (r : WiredReplay) : List K192 := r.xp ++ [r.bp]
def WiredReplay.u3 (r : WiredReplay) : List K192 := one :: List.replicate (r.cfg.m - 1) zero

def WiredReplay.cV0 (r : WiredReplay) : K192 := mleEvalPoly [r.vW, r.vA, r.vB, r.vC] r.yg
def WiredReplay.cSg0 (r : WiredReplay) : K192 := mleEvalPoly [r.gK, r.gS, r.gQA, r.gQC] r.yg
def WiredReplay.cQ1 (r : WiredReplay) : K192 := add r.q0 (mul r.bp (add r.q0 r.q1))
def WiredReplay.cV1 (r : WiredReplay) : K192 := add r.v0 (mul r.bp (add r.v0 r.v1))
def WiredReplay.cSp1 (r : WiredReplay) : K192 := add r.sp0 (mul r.bp (add r.sp0 r.sp1))
def WiredReplay.cQ2 (r : WiredReplay) : K192 := add r.qLo (mul r.bp (add r.qLo r.qHi))

def WiredReplay.eH (r : WiredReplay) : K192 := horner4 r.rhoPcs r.eSp r.eSg r.eV r.eQ

/-- Check all four algebraic sumcheck terminal equations of `WiredReplay`. -/
def WiredReplay.algebra (r : WiredReplay) : Bool :=
  -- Phase 1 check: gate + public frame binding
  let eqGate := eqPolyEval r.tauGate r.rg
  let eqPub := eqPubPointEval r.tauGate r.rg
  let gateVal := add (mul r.vA r.vB)
    (add (mul r.gQA r.vA) (add (mul r.gQC r.vC) (add (mul r.gS r.vW) r.gK)))
  let ok1 := decide (add (mul eqGate gateVal) (mul (mul r.alphaPub eqPub) r.vW) = r.claim1End)
  -- Phase 2 check: unconditional quotient product tree
  let id0 := evalIdEvenAt r.xp
  let id1 := add id0 one
  let l0 := add r.v0 (add (mul r.beta id0) r.gamma)
  let l1 := add r.v1 (add (mul r.beta id1) r.gamma)
  let r0 := add r.v0 (add (mul r.beta r.sp0) r.gamma)
  let r1 := add r.v1 (add (mul r.beta r.sp1) r.gamma)
  let leafDef := add (mul r.qHi (mul r0 r1)) (mul l0 l1)
  let intDef := add r.qLo (mul r.q0 r.q1)
  let ok2 := decide (mul (eqPolyEval r.tauTree r.xp) (add leafDef (mul r.alphaInt intDef)) = r.claim2End)
  -- Phase 3 check: 7-claim opening batch across (S_perm, S_gate, V, Q)
  let eq0 := eqPolyEval r.u0 r.zStar
  let eq1 := eqPolyEval r.u1 r.zStar
  let eq2 := eqPolyEval r.u2 r.zStar
  let eq3 := eqUnit1Eval r.zStar
  let wSp := eq1
  let wSg := eq0
  let wV := add eq0 (mul r.mu eq1)
  let wQ := add eq1 (mul r.mu (add eq2 (mul r.mu eq3)))
  let lhs3 := horner4 r.lam (mul wSp r.eSp) (mul wSg r.eSg) (mul wV r.eV) (mul wQ r.eQ)
  let ok3 := decide (lhs3 = r.claim3End)
  -- Phase 4 check: lockstep combined BaseFold evaluation at r_bf
  let ok4 := decide (mul (eqPolyEval r.zStar r.rBf) r.finalH = r.claim4End)
  ok1 && ok2 && ok3 && ok4

def WiredReplay.queries (r : WiredReplay) (payload : List UInt8) : Bool :=
  (verifyWiredQueryRange payload r.cfg r.rhoPcs r.rBf r.bfRootOffs r.finalH
    r.cfg.totalQueries 0 r.querySeed).1

/-- Full Fiat–Shamir transcript replay of a `SSQBWIR1` payload. -/
def replayWired (cfg : WiredConfig) (payload : List UInt8) : WiredReplay :=
  let keyId := payloadWiredKeyId payload
  -- Phase 0a: absorb frame + cfg + mosvkDesc + structRoot0 + witRoot0 (`480` B)
  let d0a := Dsig.Sha256.sha256 (keyId ++ payload.take offWQuotRoot)
  let dBeta := Dsig.Sha256.sha256 d0a
  let beta := challengeOfDigest dBeta
  let dGamma := Dsig.Sha256.sha256 dBeta
  let gamma := challengeOfDigest dGamma
  -- Phase 0b: absorb quotRoot0 (`32` B), squeeze tauGate (`k`) and alphaPub
  let d0b := Dsig.Sha256.sha256 (dGamma ++ (payload.drop offWQuotRoot).take 32)
  let (tauGate, dTauG) := squeezeChallenges cfg.k d0b
  let dAlphaPub := Dsig.Sha256.sha256 dTauG
  let alphaPub := challengeOfDigest dAlphaPub
  -- Phase 1: k deg-3 rounds from initial claim alphaPub * evalFramePubAt(frame, tauGate[0..5])
  let initClaim1 := mul alphaPub (evalFramePubAt payload (tauGate.take 5))
  let (rg, claim1End, dP1) := runDeg3Rounds payload cfg.k offWP1Rounds dAlphaPub initClaim1
  let e1 := cfg.offP1Evals
  let vW := elemAt payload e1
  let vA := elemAt payload (e1 + 24)
  let vB := elemAt payload (e1 + 48)
  let vC := elemAt payload (e1 + 72)
  let gK := elemAt payload (e1 + 96)
  let gS := elemAt payload (e1 + 120)
  let gQA := elemAt payload (e1 + 144)
  let gQC := elemAt payload (e1 + 168)
  let dYg0 := Dsig.Sha256.sha256 (dP1 ++ (payload.drop e1).take 192)
  let yg0 := challengeOfDigest dYg0
  let dYg1 := Dsig.Sha256.sha256 dYg0
  let yg1 := challengeOfDigest dYg1
  let yg := [yg0, yg1]
  -- Phase 2: (m - 1) deg-4 rounds from initial claim 0
  let (tauTree, dTauT) := squeezeChallenges (cfg.m - 1) dYg1
  let dAlphaInt := Dsig.Sha256.sha256 dTauT
  let alphaInt := challengeOfDigest dAlphaInt
  let (xp, claim2End, dP2) := runDeg4Rounds payload (cfg.m - 1) cfg.offP2Rounds dAlphaInt zero
  let e2 := cfg.offP2Evals
  let qHi := elemAt payload e2
  let qLo := elemAt payload (e2 + 24)
  let q0  := elemAt payload (e2 + 48)
  let q1  := elemAt payload (e2 + 72)
  let v0  := elemAt payload (e2 + 96)
  let v1  := elemAt payload (e2 + 120)
  let sp0 := elemAt payload (e2 + 144)
  let sp1 := elemAt payload (e2 + 168)
  let dBp := Dsig.Sha256.sha256 (dP2 ++ (payload.drop e2).take 192)
  let bp := challengeOfDigest dBp
  -- Phase 3: m deg-2 rounds batching the 7 evaluation claims
  let dMu := Dsig.Sha256.sha256 dBp
  let mu := challengeOfDigest dMu
  let dLam := Dsig.Sha256.sha256 dMu
  let lam := challengeOfDigest dLam
  let cV0 := mleEvalPoly [vW, vA, vB, vC] yg
  let cSg0 := mleEvalPoly [gK, gS, gQA, gQC] yg
  let cQ1 := add q0 (mul bp (add q0 q1))
  let cV1 := add v0 (mul bp (add v0 v1))
  let cSp1 := add sp0 (mul bp (add sp0 sp1))
  let cQ2 := add qLo (mul bp (add qLo qHi))
  let initClaim3 := horner4 lam cSp1 cSg0 (add cV0 (mul mu cV1))
    (add cQ1 (mul mu (add cQ2 (mul mu one))))
  let (zStar, claim3End, dP3) := runDeg2Rounds payload cfg.m cfg.offP3Rounds dLam initClaim3
  let e3 := cfg.offP3Evals
  let eSp := elemAt payload e3
  let eSg := elemAt payload (e3 + 24)
  let eV  := elemAt payload (e3 + 48)
  let eQ  := elemAt payload (e3 + 72)
  let dRho := Dsig.Sha256.sha256 (dP3 ++ (payload.drop e3).take 96)
  let rhoPcs := challengeOfDigest dRho
  -- Phase 4: m lockstep BaseFold deg-2 rounds
  let initClaim4 := horner4 rhoPcs eSp eSg eV eQ
  let (rBf, bfRootOffs, claim4End, dP4) :=
    runPhase4Rounds payload cfg.m 0 cfg.offP4Rounds dRho initClaim4
  let finalH := elemAt payload cfg.offFinalH
  let querySeed := Dsig.Sha256.sha256 (dP4 ++ (payload.drop cfg.offFinalH).take 24)
  { cfg, beta, gamma, tauGate, alphaPub, rg, claim1End,
    vW, vA, vB, vC, gK, gS, gQA, gQC, yg,
    tauTree, alphaInt, xp, claim2End, qHi, qLo, q0, q1, v0, v1, sp0, sp1, bp,
    mu, lam, zStar, claim3End, eSp, eSg, eV, eQ,
    rhoPcs, rBf, bfRootOffs, claim4End, finalH, querySeed }

/-- Helper: step a SHA-256 digest `n` times. -/
def wiredStepN : Nat → List UInt8 → List UInt8
  | 0, d => d
  | n + 1, d => wiredStepN n (Dsig.Sha256.sha256 d)

/-- Helper: absorb `n` consecutive slices of width `stride` starting at `off`. -/
def wiredTakeN (payload : List UInt8) (stride : Nat) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, d => d
  | n + 1, off, d =>
    wiredTakeN payload stride n (off + stride) (Dsig.Sha256.sha256 (d ++ (payload.drop off).take stride))

/-- Helper: SHA-256-only Phase 4 transcript scan returning `(rBf, bfRootOffs, dEnd)`. -/
def wiredGoP4 (payload : List UInt8) (m j off : Nat) (d : List UInt8) :
    List K192 × List Nat × List UInt8 :=
  if j < m then
    let d1 := Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48)
    let r := challengeOfDigest d1
    let off1 := off + 48
    if j % 2 == 1 && j + 1 < m then
      let d2 := Dsig.Sha256.sha256 (d1 ++ (payload.drop off1).take 32)
      let (rs, roots, dEnd) := wiredGoP4 payload m (j + 1) (off1 + 32) d2
      (r :: rs, off1 :: roots, dEnd)
    else
      let (rs, roots, dEnd) := wiredGoP4 payload m (j + 1) off1 d1
      (r :: rs, roots, dEnd)
  else
    ([], [], d)
termination_by m - j

/-- Fast SHA-256-only transcript replay used by query continuation cranks (`callByte = 3`):
re-derives `(rhoPcs, rBf, bfRootOffs, finalH, querySeed)` with ZERO `K192` multiplications. -/
def replayWiredTranscriptOnly (cfg : WiredConfig) (payload : List UInt8) :
    K192 × List K192 × List Nat × K192 × List UInt8 :=
  let keyId := payloadWiredKeyId payload
  let d0a := Dsig.Sha256.sha256 (keyId ++ payload.take offWQuotRoot)
  let dGamma := wiredStepN 2 d0a
  let d0b := Dsig.Sha256.sha256 (dGamma ++ (payload.drop offWQuotRoot).take 32)
  let dAlphaPub := wiredStepN (cfg.k + 1) d0b
  let dP1 := wiredTakeN payload 72 cfg.k offWP1Rounds dAlphaPub
  let dYg0 := Dsig.Sha256.sha256 (dP1 ++ (payload.drop cfg.offP1Evals).take 192)
  let dYg1 := Dsig.Sha256.sha256 dYg0
  let dAlphaInt := wiredStepN cfg.m dYg1
  let dP2 := wiredTakeN payload 96 (cfg.m - 1) cfg.offP2Rounds dAlphaInt
  let dBp := Dsig.Sha256.sha256 (dP2 ++ (payload.drop cfg.offP2Evals).take 192)
  let dLam := wiredStepN 2 dBp
  let dP3 := wiredTakeN payload 48 cfg.m cfg.offP3Rounds dLam
  let dRho := Dsig.Sha256.sha256 (dP3 ++ (payload.drop cfg.offP3Evals).take 96)
  let rhoPcs := challengeOfDigest dRho
  let (rBf, bfRootOffs, dP4) := wiredGoP4 payload cfg.m 0 cfg.offP4Rounds dRho
  let finalH := elemAt payload cfg.offFinalH
  let querySeed := Dsig.Sha256.sha256 (dP4 ++ (payload.drop cfg.offFinalH).take 24)
  (rhoPcs, rBf, bfRootOffs, finalH, querySeed)

/-- **Pure Lean Sparse-Wired `GF(2^192)` `MosaicPCS` Decider Predicate (`wiredAcceptsPayload`)**:
Holds iff `payload` carries a valid `WiredConfig` (`10 ≤ k ≤ 18`, `totalQueries ≥ 132`, `logInvRate = 4`),
has exact byte length `cfg.payloadBytes`, matches canonical 8-slot `MOSDESC1`, passes all four
algebraic sumcheck phases (including direct `RootPublicFrame` binding and unconditional quotient-tree
wiring consistency), matches all query-batch SHA-256 commitments, and passes all `totalQueries`
rate-`1/16` combined BaseFold trajectories. -/
def wiredAcceptsPayload (payload : List UInt8) : Bool :=
  if payload.length < offWP1Rounds then false
  else
    let cfg := parseWiredConfig payload
    if !cfg.ok || payload.length != cfg.payloadBytes then false
    else
      let r := replayWired cfg payload
      canonicalWiredDescriptor cfg payload &&
        r.algebra &&
        verifyWiredBatchCommitments cfg payload &&
        r.queries payload

/-- Header commitment stored at `state[72..104)`: `SHA-256(payload[0..cfg.headerBytes))`. -/
def payloadWiredHeaderSha256 (cfg : WiredConfig) (payload : List UInt8) : List UInt8 :=
  Dsig.Sha256.sha256 (payload.take cfg.headerBytes)

/-- **Exact 448-Byte `VerifiedReceipt` Contract (`ValidWiredStateAccount`)**:
100% drop-in compatible with `SolanaLift.Vault.Clean` (`OP_SETTLE (3)`, `OP_ESCAPE_FROZEN (7)`):
- `[0..8)`: `status = 2` (`DECIDER_CHECKED`)
- `[8..40)`: `payloadWiredKeyId payload` (pins `SSQBWIR1` + `WiredConfig` + 8-slot `MOSDESC1` + `structRoot0`)
- `[40..72)`: `proofPubkey` (`32` bytes)
- `[72..104)`: `payloadWiredHeaderSha256 (parseWiredConfig payload) payload` (`32` bytes)
- `[104..136)`: `openerPubkey` (`32` bytes)
- `[136..392)`: `payload.take 256` (`RootPublicFrame`, 32 LE `u64` words)
- `[392..448)`: `56` zero guard bytes
- AND `wiredAcceptsPayload payload = true`! -/
structure ValidWiredStateAccount (stateBytes : List UInt8)
    (proofPubkey openerPubkey payload : List UInt8) : Prop where
  stateLen     : stateBytes.length = stateAccountBytes
  statusTwo    : leWordAt stateBytes 0 = 2
  keyIdEq      : (stateBytes.drop 8).take 32 = payloadWiredKeyId payload
  proofAcctEq  : (stateBytes.drop 40).take 32 = proofPubkey
  digestEq     : (stateBytes.drop 72).take 32 = payloadWiredHeaderSha256 (parseWiredConfig payload) payload
  openerEq     : (stateBytes.drop 104).take 32 = openerPubkey
  frameEq      : (stateBytes.drop 136).take 256 = payload.take 256
  guardZeros   : (stateBytes.drop 392).take 56 = List.replicate 56 0
  deciderSound : wiredAcceptsPayload payload = true

end SolanaLift.Decider.Wired
