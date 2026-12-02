-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Single-Column `PTQ1_0` Inner-Product Dispute Court (`PTJ1` / `PTC1`), Exact `i64`/`i128` Bounds & Soundness

Mechanizes the exact shipped `#![no_std]` Solana SBF dispute program in
`crates/dreggference-col-dispute/src/lib.rs` (`PTJ1` `198 B`, 40-tile `PTC1` `1,205 B` cache,
dual SHA-256 row/output trees, TurboSHAKE256 `PTQ1_0` tile tree, `signed_i40`, `strip_dot`,
`group_dot`, `dot` mod `Q5`) together with universal `i128`/`u128` overflow freedom across all
deployed Bonsai 2.5 27B dimensions `K ∈ {5120, 17408, 34816}` and `Everyday80` / `Standard128`
moduli `Q4, Q5, Q6`:

1. **Exact Shipped Wire Layouts (`ptj1_encoded_length`, `complete_cache_size`, `columnGroup_length`)**:
   Proves `PTJ1 = 198 B` (including the 32-byte `sourceJob` escrow PDA binding at `166..198`),
   `PTC1 = 45 + 40 * 29 = 1,205 B`, and `3,712 B` tile-to-`29 B` column slice extraction.
2. **Exact `signed_i40`, `PTQ1_0` Trit & Signed `i8` Scale Semantics
   (`signedI40Int_bounds`, `ptq1Trit_in_ternary`, `decodePtq1Column_entry_bound`)**:
   Proves universally that every 5-byte `signed_i40` word lies in `[-2^39, 2^39 - 1]`, every
   unpacked `PTQ1_0` trit lies in `{-1, 0, +1}`, and every scaled weight satisfies `|W[k,j]| ≤ 128`.
3. **Exact `i64` Overflow Freedom on Shipped `strip_dot` / `group_dot` / `dot` & Universal `i128`/`u128`
   Headroom (`dotQ5_i64_exact_no_overflow`, `col_inner_prod_zero_i128_u128_overflow`)**:
   Directly bounds the shipped 40-group `strip_dot` / `group_dot` / `dot` accumulator over arbitrary
   5-byte `signed_i40` words and arbitrary 29-byte packed column records (`|total| ≤ 5120 * 2^46 < 2^59 < 2^63`),
   proving exact agreement between signed 64-bit SBF execution and exact mathematical `Int` arithmetic,
   plus `< 2^69 << i128::MAX` across all deployed `(K ∈ {5120, 17408, 34816}, Q ∈ {Q4, Q5, Q6})`.
4. **40-Tile `PTC1` Cache Soundness, Honest-Miner Non-Slashing & Forged-Cell Slash Completeness
   (`importGroupSeq_unique_slices`, `honest_miner_never_slashed`, `forged_cell_admits_slash`)**:
   Under collision-free TurboSHAKE256 tile hashing and SHA-256 row/output Merkle trees, proves
   an honest miner matching `dotQ5` can NEVER receive verdict `(2, 3)`, while ANY forged output
   cell `(t, j)` deterministically admits a valid 40-tile cache + dual Merkle opening producing `(2, 3)`.
5. **Adversarial Falsifiers (`unsigned_scale_reinterpretation_frames_honest_miner`,
   `unbound_merkle_index_frames_honest_miner`)**.
-/

namespace Dreggference.ColDispute

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Deployed Compact-MLWE Moduli, Bonsai 27B Configs & Exact `PTJ1` / `PTC1` Layouts -/

def Q4 : Nat := 251 * 241 * 239 * 233
def Q5 : Nat := Q4 * 229
def Q6 : Nat := Q5 * 227

def H4 : Nat := (Q4 - 1) / 2
def H5 : Nat := (Q5 - 1) / 2
def H6 : Nat := (Q6 - 1) / 2

theorem deployed_moduli_exact :
    Q4 = 3368562317 ∧ H4 = 1684281158 ∧
    Q5 = 771400770593 ∧ H5 = 385700385296 ∧
    Q6 = 175107974924611 ∧ H6 = 87553987462305 := by
  decide

def ptq1GroupRows      : Nat := 128
def ptq1GroupsK5120    : Nat := 40
def ptq1TritBlockBytes : Nat := 28
def ptq1ColGroupBytes  : Nat := ptq1TritBlockBytes + 1 -- 29 B
def tileBytes          : Nat := ptq1GroupRows * ptq1ColGroupBytes -- 3,712 B
def cacheHeaderBytes   : Nat := 45
def cacheBytes         : Nat := cacheHeaderBytes + ptq1GroupsK5120 * ptq1ColGroupBytes -- 1,205 B
def ptj1JobBytes       : Nat := 198

theorem complete_cache_size :
    tileBytes = 3712 ∧ cacheBytes = 1205 ∧ ptq1GroupsK5120 * ptq1ColGroupBytes = 1160 := by
  decide

/-- Exact `PTJ1` 198-byte account layout (`dreggference-col-dispute/src/lib.rs:23,164-209,241-264`). -/
structure Ptj1JobAccount where
  magic : Vector UInt8 4
  modelRoot : Digest32
  dimN : UInt32
  dimM : UInt32
  inputRoot : Digest32
  claimant : Digest32
  outputRoot : Digest32
  status : UInt8
  verdict : UInt8
  lastT : UInt32
  lastJ : UInt32
  lastClaimed : UInt64
  lastActual : UInt64
  sourceJob : Digest32

def encodePtj1Job (j : Ptj1JobAccount) : List UInt8 :=
  j.magic.toList ++ j.modelRoot.toList ++ leBytes j.dimN.toNat 4 ++ leBytes j.dimM.toNat 4 ++
  j.inputRoot.toList ++ j.claimant.toList ++ j.outputRoot.toList ++
  [j.status, j.verdict] ++ leBytes j.lastT.toNat 4 ++ leBytes j.lastJ.toNat 4 ++
  leBytes j.lastClaimed.toNat 8 ++ leBytes j.lastActual.toNat 8 ++ j.sourceJob.toList

theorem ptj1_encoded_length (j : Ptj1JobAccount) :
    (encodePtj1Job j).length = ptj1JobBytes := by
  simp [encodePtj1Job, leBytes_length, ptj1JobBytes]

theorem ptj1_trailing_source_job (j : Ptj1JobAccount) :
    (encodePtj1Job j).drop 166 = j.sourceJob.toList := by
  unfold encodePtj1Job
  generalize hp :
    j.magic.toList ++ j.modelRoot.toList ++ leBytes j.dimN.toNat 4 ++ leBytes j.dimM.toNat 4 ++
    j.inputRoot.toList ++ j.claimant.toList ++ j.outputRoot.toList ++
    [j.status, j.verdict] ++ leBytes j.lastT.toNat 4 ++ leBytes j.lastJ.toNat 4 ++
    leBytes j.lastClaimed.toNat 8 ++ leBytes j.lastActual.toNat 8 = pre
  have hLen : pre.length = 166 := by rw [← hp]; simp [leBytes_length]
  rw [← hLen, List.drop_left]

/-- Exact `columnGroup` extraction from a `3,712 B` tile (`dreggference-col-dispute/src/lib.rs:100-103`). -/
def columnGroup (tile : List UInt8) (col : Fin 128) : List UInt8 :=
  (tile.drop (col.val * 28)).take 28 ++ (tile.drop (3584 + col.val)).take 1

theorem columnGroup_length (tile : List UInt8) (col : Fin 128) (hSize : tile.length = tileBytes) :
    (columnGroup tile col).length = ptq1ColGroupBytes := by
  have hLt := col.isLt
  simp only [columnGroup, List.length_append, List.length_take, List.length_drop,
    hSize, tileBytes, ptq1GroupRows, ptq1ColGroupBytes, ptq1TritBlockBytes]
  omega

inductive SecurityProfile where
  | everyday80
  | standard128
  deriving DecidableEq, Repr

structure DeployedColConfig where
  profile : SecurityProfile
  K : Nat
  Q : Nat
  deriving DecidableEq, Repr

def DeployedColConfig.halfQ (c : DeployedColConfig) : Nat := (c.Q - 1) / 2
def DeployedColConfig.numGroups (c : DeployedColConfig) : Nat := c.K / ptq1GroupRows
def DeployedColConfig.colPayloadBytes (c : DeployedColConfig) : Nat :=
  c.numGroups * ptq1ColGroupBytes
def DeployedColConfig.maxAbsInnerProd (c : DeployedColConfig) : Nat :=
  c.K * (c.halfQ * 128)

def ev80_k5120_q4   : DeployedColConfig := ⟨.everyday80,  5120,  Q4⟩
def ev80_k5120_q5   : DeployedColConfig := ⟨.everyday80,  5120,  Q5⟩
def ev80_k17408_q5  : DeployedColConfig := ⟨.everyday80,  17408, Q5⟩
def ev80_k34816_q6  : DeployedColConfig := ⟨.everyday80,  34816, Q6⟩
def std128_k5120_q5 : DeployedColConfig := ⟨.standard128, 5120,  Q5⟩
def std128_k17408_q6 : DeployedColConfig := ⟨.standard128, 17408, Q6⟩
def std128_k34816_q6 : DeployedColConfig := ⟨.standard128, 34816, Q6⟩

def allDeployedColConfigs : List DeployedColConfig :=
  [ev80_k5120_q4, ev80_k5120_q5, ev80_k17408_q5, ev80_k34816_q6,
   std128_k5120_q5, std128_k17408_q6, std128_k34816_q6]

/-! ## 2. Exact `signed_i40`, `PTQ1_0` Trit & Signed `i8` Scale Semantics -/

/-- Exact two's-complement signed `i8` decoding (`b as i8 as i64`, range `[-128, 127]`). -/
def decodeSignedI8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

theorem decodeSignedI8_bounds (b : UInt8) :
    -128 ≤ decodeSignedI8 b ∧ decodeSignedI8 b ≤ 127 := by
  unfold decodeSignedI8
  have hb : b.toNat < 256 := b.toBitVec.isLt
  split <;> omega

theorem decodeSignedI8_natAbs_le_128 (b : UInt8) :
    (decodeSignedI8 b).natAbs ≤ 128 := by
  have hb := decodeSignedI8_bounds b
  omega

/-- Exact mathematical value of `signed_i40(b)` (`dreggference-col-dispute/src/lib.rs:109-115`). -/
def signedI40Int (w : Vector UInt8 5) : Int :=
  (w[0].toNat : Int) + (w[1].toNat : Int) * 256 + (w[2].toNat : Int) * 65536 +
  (w[3].toNat : Int) * 16777216 + decodeSignedI8 w[4] * 4294967296

/-- **Exact `signed_i40` Bounds (`signedI40Int_bounds`)**:
    Every 5-byte word decodes strictly inside `[-2^39, 2^39 - 1]`, hence `|signedI40Int w| ≤ 2^39`. -/
theorem signedI40Int_bounds (w : Vector UInt8 5) :
    -(2 ^ 39 : Int) ≤ signedI40Int w ∧ signedI40Int w ≤ 2 ^ 39 - 1 ∧
    (signedI40Int w).natAbs ≤ 2 ^ 39 := by
  unfold signedI40Int
  have h0 : w[0].toNat < 256 := w[0].toBitVec.isLt
  have h1 : w[1].toNat < 256 := w[1].toBitVec.isLt
  have h2 : w[2].toNat < 256 := w[2].toBitVec.isLt
  have h3 : w[3].toNat < 256 := w[3].toBitVec.isLt
  have h4 := decodeSignedI8_bounds w[4]
  omega

/-- Exact `PTQ1_0` trit decoder (`dreggference-col-dispute/src/lib.rs:124-125`):
    `((b.wrapping_mul(power) as u16 * 3) >> 8) as i64 - 1`. -/
def tritInt (b power : UInt8) : Int :=
  Int.ofNat (((b.toNat * power.toNat) % 256) * 3 / 256) - 1

/-- Every unpacked `PTQ1_0` trit lies strictly in `{-1, 0, +1}` for ALL `(b, power : UInt8)`. -/
theorem ptq1Trit_in_ternary (b power : UInt8) :
    tritInt b power = -1 ∨ tritInt b power = 0 ∨ tritInt b power = 1 := by
  dsimp only [tritInt]
  have hMod : (b.toNat * power.toNat) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hDiv : (((b.toNat * power.toNat) % 256) * 3) / 256 < 3 := by omega
  rcases (by omega : (((b.toNat * power.toNat) % 256) * 3) / 256 = 0 ∨
      (((b.toNat * power.toNat) % 256) * 3) / 256 = 1 ∨
      (((b.toNat * power.toNat) % 256) * 3) / 256 = 2) with h0 | h1 | h2
  · rw [h0]; left; rfl
  · rw [h1]; right; left; rfl
  · rw [h2]; right; right; rfl

theorem tritInt_natAbs_le_one (b power : UInt8) : (tritInt b power).natAbs ≤ 1 := by
  rcases ptq1Trit_in_ternary b power with h | h | h <;> rw [h] <;> decide

/-- Exact `PTQ1_0` trit powers `[1, 3, 9, 27, 81]` (`lib.rs:122`). -/
def ptq1Powers : List UInt8 := [1, 3, 9, 27, 81]

def ptq1PowerFin : Fin 5 → UInt8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 81

/-- Exact `strip_dot` inner-loop sum in `Int` (`dreggference-col-dispute/src/lib.rs:120-130`):
    iterates over `planes` pairs `(power, planeIdx)` and zips `width` packed bytes with `width`
    consecutive `signed_i40` words. -/
def planeDotInt (power : UInt8) : List UInt8 → List (Vector UInt8 5) → Int
  | b :: bs, w :: ws => tritInt b power * signedI40Int w + planeDotInt power bs ws
  | _, _ => 0

def stripDotInt (width : Nat) (row : List (Vector UInt8 5)) (packed : List UInt8) : Int :=
  (ptq1Powers.zipIdx).foldl (fun acc (power, plane) =>
    acc + planeDotInt power (packed.take width) ((row.drop (plane * width)).take width)) 0

/-- Exact `group_dot` in `Int` (`dreggference-col-dispute/src/lib.rs:139-142`):
    `strip_dot::<16>(r[0..80], blk[0..16]) + strip_dot::<8>(r[80..120], blk[16..24])
      + strip_dot::<2>(r[120..128], blk[24..26])`, multiplied by signed `i8` scale `blk[28]`. -/
def groupAccInt (row : List (Vector UInt8 5)) (block : Vector UInt8 29) : Int :=
  stripDotInt 16 (row.take 80) block.toList +
  stripDotInt 8 ((row.drop 80).take 40) (block.toList.drop 16) +
  stripDotInt 2 ((row.drop 120).take 8) (block.toList.drop 24)

def groupDotInt (row : List (Vector UInt8 5)) (block : Vector UInt8 29) : Int :=
  groupAccInt row block * decodeSignedI8 block[28]

/-- Exact 40-group unreduced integer dot product (`K = 5120`, `lib.rs:132-145`). -/
def dotTotalInt (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) : Int :=
  (List.finRange 40).foldl (fun acc i => acc + groupDotInt rows[i].toList column[i]) 0

/-- Exact `Q5` Euclidean residue matching `total.rem_euclid(Q5) as u64` (`lib.rs:144`). -/
def dotQ5 (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) : UInt64 :=
  UInt64.ofNat ((dotTotalInt rows column).emod (Q5 : Int)).toNat

/-! ## 3. Exact `i64` Overflow Freedom on Shipped `strip_dot` / `group_dot` / `dot` -/

theorem planeDotInt_natAbs_le (power : UInt8) :
    ∀ (bs : List UInt8) (ws : List (Vector UInt8 5)),
      (planeDotInt power bs ws).natAbs ≤ ws.length * 2 ^ 39
  | [], _ => by simp [planeDotInt]
  | _ :: _, [] => by simp [planeDotInt]
  | b :: bs, w :: ws => by
    simp only [planeDotInt, List.length_cons]
    have hTri := Int.natAbs_add_le (tritInt b power * signedI40Int w) (planeDotInt power bs ws)
    have hMul : (tritInt b power * signedI40Int w).natAbs ≤ 2 ^ 39 := by
      rw [Int.natAbs_mul]
      have ht := tritInt_natAbs_le_one b power
      have hw := (signedI40Int_bounds w).2.2
      exact Nat.le_trans (Nat.mul_le_mul ht hw) (by omega)
    have ih := planeDotInt_natAbs_le power bs ws
    have hStep : (ws.length + 1) * 2 ^ 39 = 2 ^ 39 + ws.length * 2 ^ 39 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem stripDotInt_natAbs_le (width : Nat) (row : List (Vector UInt8 5)) (packed : List UInt8)
    (hLen : row.length ≤ 5 * width) :
    (stripDotInt width row packed).natAbs ≤ row.length * 2 ^ 39 := by
  unfold stripDotInt ptq1Powers
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Int.zero_add]
  have h0 := planeDotInt_natAbs_le 1 (packed.take width) ((row.drop (0 * width)).take width)
  have h1 := planeDotInt_natAbs_le 3 (packed.take width) ((row.drop (1 * width)).take width)
  have h2 := planeDotInt_natAbs_le 9 (packed.take width) ((row.drop (2 * width)).take width)
  have h3 := planeDotInt_natAbs_le 27 (packed.take width) ((row.drop (3 * width)).take width)
  have h4 := planeDotInt_natAbs_le 81 (packed.take width) ((row.drop (4 * width)).take width)
  simp only [List.length_take, List.length_drop] at h0 h1 h2 h3 h4
  have hSumLen :
      min width (row.length - 0 * width) +
      min width (row.length - 1 * width) +
      min width (row.length - 2 * width) +
      min width (row.length - 3 * width) +
      min width (row.length - 4 * width) ≤ row.length := by
    omega
  change (planeDotInt 1 (packed.take width) ((row.drop (0 * width)).take width) +
      planeDotInt 3 (packed.take width) ((row.drop (1 * width)).take width) +
      planeDotInt 9 (packed.take width) ((row.drop (2 * width)).take width) +
      planeDotInt 27 (packed.take width) ((row.drop (3 * width)).take width) +
      planeDotInt 81 (packed.take width) ((row.drop (4 * width)).take width)).natAbs ≤
      row.length * 2 ^ 39
  generalize ht0 : planeDotInt 1 (packed.take width) ((row.drop (0 * width)).take width) = t0 at h0 ⊢
  generalize ht1 : planeDotInt 3 (packed.take width) ((row.drop (1 * width)).take width) = t1 at h1 ⊢
  generalize ht2 : planeDotInt 9 (packed.take width) ((row.drop (2 * width)).take width) = t2 at h2 ⊢
  generalize ht3 : planeDotInt 27 (packed.take width) ((row.drop (3 * width)).take width) = t3 at h3 ⊢
  generalize ht4 : planeDotInt 81 (packed.take width) ((row.drop (4 * width)).take width) = t4 at h4 ⊢
  have hT1 := Int.natAbs_add_le t0 t1
  have hT2 := Int.natAbs_add_le (t0 + t1) t2
  have hT3 := Int.natAbs_add_le (t0 + t1 + t2) t3
  have hT4 := Int.natAbs_add_le (t0 + t1 + t2 + t3) t4
  have hMulLe :
      (min width (row.length - 0 * width) +
       min width (row.length - 1 * width) +
       min width (row.length - 2 * width) +
       min width (row.length - 3 * width) +
       min width (row.length - 4 * width)) * 2 ^ 39 ≤ row.length * 2 ^ 39 :=
    Nat.mul_le_mul_right (2 ^ 39) hSumLen
  simp only [Nat.add_mul] at hMulLe
  omega

/-- Every 128-row group's unscaled accumulator satisfies `|groupAccInt| ≤ 128 * 2^39 = 2^46`,
    and scaled `|groupDotInt| ≤ 128 * 2^46 = 2^53`. -/
theorem groupDotInt_natAbs_le (row : List (Vector UInt8 5)) (block : Vector UInt8 29) :
    (groupAccInt row block).natAbs ≤ 2 ^ 46 ∧
    (groupDotInt row block).natAbs ≤ 2 ^ 53 := by
  unfold groupDotInt groupAccInt
  have hL0 : (row.take 80).length ≤ 5 * 16 := by simp [List.length_take]; omega
  have hL1 : ((row.drop 80).take 40).length ≤ 5 * 8 := by simp [List.length_take]; omega
  have hL2 : ((row.drop 120).take 8).length ≤ 5 * 2 := by simp [List.length_take]; omega
  have hs0 := stripDotInt_natAbs_le 16 (row.take 80) block.toList hL0
  have hs1 := stripDotInt_natAbs_le 8 ((row.drop 80).take 40) (block.toList.drop 16) hL1
  have hs2 := stripDotInt_natAbs_le 2 ((row.drop 120).take 8) (block.toList.drop 24) hL2
  have hLen0 : (row.take 80).length ≤ 80 := by simp [List.length_take]; omega
  have hLen1 : ((row.drop 80).take 40).length ≤ 40 := by simp [List.length_take]; omega
  have hLen2 : ((row.drop 120).take 8).length ≤ 8 := by simp [List.length_take]; omega
  have h0B : (stripDotInt 16 (row.take 80) block.toList).natAbs ≤ 80 * 2 ^ 39 :=
    Nat.le_trans hs0 (Nat.mul_le_mul_right _ hLen0)
  have h1B : (stripDotInt 8 ((row.drop 80).take 40) (block.toList.drop 16)).natAbs ≤ 40 * 2 ^ 39 :=
    Nat.le_trans hs1 (Nat.mul_le_mul_right _ hLen1)
  have h2B : (stripDotInt 2 ((row.drop 120).take 8) (block.toList.drop 24)).natAbs ≤ 8 * 2 ^ 39 :=
    Nat.le_trans hs2 (Nat.mul_le_mul_right _ hLen2)
  generalize hs0Eq : stripDotInt 16 (row.take 80) block.toList = s0 at h0B ⊢
  generalize hs1Eq : stripDotInt 8 ((row.drop 80).take 40) (block.toList.drop 16) = s1 at h1B ⊢
  generalize hs2Eq : stripDotInt 2 ((row.drop 120).take 8) (block.toList.drop 24) = s2 at h2B ⊢
  have hT1 := Int.natAbs_add_le s0 s1
  have hT2 := Int.natAbs_add_le (s0 + s1) s2
  have hAcc : (s0 + s1 + s2).natAbs ≤ 2 ^ 46 := by omega
  refine ⟨hAcc, ?_⟩
  rw [Int.natAbs_mul]
  have hSc := decodeSignedI8_natAbs_le_128 block[28]
  exact Nat.le_trans (Nat.mul_le_mul hAcc hSc) (by decide)

/-- Every partial sum of the 40-group `Int64` accumulator stays strictly inside `[-2^59, 2^59]`
    (`<< [-2^63, 2^63 - 1]`), guaranteeing ZERO signed `i64` overflow anywhere in `dot`! -/
theorem foldl_groupDotInt_bound (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) :
    ∀ (idxs : List (Fin 40)) (init : Int),
      (idxs.foldl (fun acc i => acc + groupDotInt rows[i].toList column[i]) init).natAbs ≤
        init.natAbs + idxs.length * 2 ^ 53
  | [], init => by simp
  | i :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_groupDotInt_bound rows column rest (init + groupDotInt rows[i].toList column[i])
    have hTri := Int.natAbs_add_le init (groupDotInt rows[i].toList column[i])
    have hGrp := (groupDotInt_natAbs_le rows[i].toList column[i]).2
    have hStep : (rest.length + 1) * 2 ^ 53 = 2 ^ 53 + rest.length * 2 ^ 53 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- Signed `Int64` exactness predicate: an integer `x` fits strictly in signed 64-bit two's
    complement (`[-2^63, 2^63 - 1]`), so `(Int64.ofInt x).toInt = x` with zero wrap! -/
theorem int64_ofInt_exact {x : Int} (hLo : -(2 ^ 63 : Int) ≤ x) (hHi : x ≤ 2 ^ 63 - 1) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  unfold Int.bmod
  have hSz : (Int64.size : Int) = 2 ^ 64 := rfl
  rw [hSz]
  by_cases hNonneg : 0 ≤ x
  · have hMod : x % (2 ^ 64 : Int) = x := Int.emod_eq_of_lt hNonneg (by omega)
    dsimp only []
    rw [hMod]
    split <;> omega
  · have hAdd : x % (2 ^ 64 : Int) = x + 2 ^ 64 := by
      have h1 : (x + 2 ^ 64) % (2 ^ 64 : Int) = x + 2 ^ 64 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at h1
      exact h1
    dsimp only []
    rw [hAdd]
    split <;> omega

/-- **Apex Theorem 2A — Exact `i64` Overflow Freedom of Shipped `dreggference-col-dispute::dot`
    (`dotQ5_i64_exact_no_overflow`)**:
    For EVERY 40×128 input row of 5-byte `signed_i40` words and EVERY 40×29-byte `PTC1` column:
    1. `|dotTotalInt rows column| ≤ 40 * 2^53 = 5120 * 2^46 < 2^59 < 2^63 - 1 = i64::MAX`;
    2. Signed 64-bit conversion is lossless: `(Int64.ofInt (dotTotalInt rows column)).toInt = dotTotalInt rows column`;
    3. Every group accumulator fits in `[-2^53, 2^53]` (10 bits of headroom below `i64::MAX`);
    4. The resulting `Q5` residue fits strictly inside `[0, Q5 - 1]`. -/
theorem dotQ5_i64_exact_no_overflow
    (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) :
    (dotTotalInt rows column).natAbs ≤ 40 * 2 ^ 53 ∧
    -(2 ^ 63 : Int) ≤ dotTotalInt rows column ∧
    dotTotalInt rows column ≤ 2 ^ 63 - 1 ∧
    (Int64.ofInt (dotTotalInt rows column)).toInt = dotTotalInt rows column ∧
    (dotQ5 rows column).toNat < Q5 := by
  have hBnd := foldl_groupDotInt_bound rows column (List.finRange 40) 0
  simp only [List.length_finRange, Int.natAbs_zero, Nat.zero_add] at hBnd
  have hLo : -(2 ^ 63 : Int) ≤ dotTotalInt rows column := by unfold dotTotalInt; omega
  have hHi : dotTotalInt rows column ≤ 2 ^ 63 - 1 := by unfold dotTotalInt; omega
  have hExact := int64_ofInt_exact hLo hHi
  have hModNonneg : 0 ≤ (dotTotalInt rows column).emod (Q5 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hModLt : (dotTotalInt rows column).emod (Q5 : Int) < (Q5 : Int) :=
    Int.emod_lt_of_pos _ (by decide)
  have hQ5Lt : ((dotTotalInt rows column).emod (Q5 : Int)).toNat < 2 ^ 64 := by
    have : Q5 < 2 ^ 64 := by decide
    omega
  have hU64 : (dotQ5 rows column).toNat = ((dotTotalInt rows column).emod (Q5 : Int)).toNat := by
    unfold dotQ5
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hQ5Lt
  refine ⟨hBnd, hLo, hHi, hExact, ?_⟩
  rw [hU64]
  omega

/-! ## 4. Universal `i128` / `u128` Overflow Freedom Across `K ∈ {5120, 17408, 34816}` & `Q4/Q5/Q6` -/

def unpackBlockTrit (blk : List UInt8) (e : Nat) : Int :=
  if e < 80 then
    tritInt (blk.getD (e % 16) 0) (ptq1PowerFin ⟨(e / 16) % 5, Nat.mod_lt _ (by decide)⟩)
  else if e < 120 then
    tritInt (blk.getD (16 + (e - 80) % 8) 0) (ptq1PowerFin ⟨((e - 80) / 8) % 5, Nat.mod_lt _ (by decide)⟩)
  else
    tritInt (blk.getD (24 + (e - 120) % 2) 0) (ptq1PowerFin ⟨((e - 120) / 2) % 5, Nat.mod_lt _ (by decide)⟩)

theorem unpackBlockTrit_natAbs_le_one (blk : List UInt8) (e : Nat) :
    (unpackBlockTrit blk e).natAbs ≤ 1 := by
  unfold unpackBlockTrit
  split
  · exact tritInt_natAbs_le_one _ _
  · split
    · exact tritInt_natAbs_le_one _ _
    · exact tritInt_natAbs_le_one _ _

structure Ptq1ColGroup where
  tritBlock : List UInt8
  scaleByte : UInt8
  deriving DecidableEq, Repr

def Ptq1ColGroup.WellFormed (g : Ptq1ColGroup) : Prop :=
  g.tritBlock.length = ptq1TritBlockBytes

instance (g : Ptq1ColGroup) : Decidable g.WellFormed := by
  unfold Ptq1ColGroup.WellFormed; infer_instance

def decodeGroupWeights (g : Ptq1ColGroup) : List Int :=
  let sc := decodeSignedI8 g.scaleByte
  (List.range ptq1GroupRows).map (fun e => unpackBlockTrit g.tritBlock e * sc)

def decodePtq1Column : List Ptq1ColGroup → List Int
  | [] => []
  | g :: gs => decodeGroupWeights g ++ decodePtq1Column gs

theorem decodeGroupWeights_entry_bound (g : Ptq1ColGroup) :
    ∀ w ∈ decodeGroupWeights g, w.natAbs ≤ 128 := by
  intro w hw
  simp only [decodeGroupWeights, List.mem_map] at hw
  rcases hw with ⟨e, _, rfl⟩
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (unpackBlockTrit_natAbs_le_one g.tritBlock e)
    (decodeSignedI8_natAbs_le_128 g.scaleByte)) (by decide)

theorem decodePtq1Column_entry_bound :
    ∀ (gs : List Ptq1ColGroup) (w : Int), w ∈ decodePtq1Column gs → w.natAbs ≤ 128
  | [], _, hw => by cases hw
  | g :: gs, w, hw => by
    rcases List.mem_append.mp hw with hg | hgs
    · exact decodeGroupWeights_entry_bound g w hg
    · exact decodePtq1Column_entry_bound gs w hgs

def colInnerProd : List Int → List Int → Int
  | bc :: bcs, w :: ws => bc * w + colInnerProd bcs ws
  | _, _ => 0

def colAbsSum : List Int → List Int → Nat
  | bc :: bcs, w :: ws => (bc * w).natAbs + colAbsSum bcs ws
  | _, _ => 0

theorem natAbs_colInnerProd_le_colAbsSum :
    ∀ (bcs ws : List Int), (colInnerProd bcs ws).natAbs ≤ colAbsSum bcs ws
  | [], _ => by simp [colInnerProd, colAbsSum]
  | _ :: _, [] => by simp [colInnerProd, colAbsSum]
  | bc :: bcs, w :: ws => by
    simp only [colInnerProd, colAbsSum]
    have hTri := Int.natAbs_add_le (bc * w) (colInnerProd bcs ws)
    have ih := natAbs_colInnerProd_le_colAbsSum bcs ws
    omega

theorem colAbsSum_bounded_by_entry_caps (bcCap wCap : Nat) :
    ∀ (bcs ws : List Int),
      (∀ b ∈ bcs, b.natAbs ≤ bcCap) →
      (∀ w ∈ ws, w.natAbs ≤ wCap) →
      colAbsSum bcs ws ≤ bcs.length * (bcCap * wCap)
  | [], _, _, _ => by simp [colAbsSum]
  | _ :: _, [], _, _ => by simp [colAbsSum]
  | bc :: bcs, w :: ws, hB, hW => by
    simp only [colAbsSum, List.length_cons]
    have hProd : (bc * w).natAbs ≤ bcCap * wCap := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hB bc (List.mem_cons_self ..)) (hW w (List.mem_cons_self ..))
    have ih := colAbsSum_bounded_by_entry_caps bcCap wCap bcs ws
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    have hStep : (bcs.length + 1) * (bcCap * wCap) = bcCap * wCap + bcs.length * (bcCap * wCap) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

def i128MaxAbs : Nat := 2 ^ 127 - 1
def u128MaxVal : Nat := 2 ^ 128 - 1

theorem all_deployed_configs_fit_in_u69_and_i128 :
    ∀ c ∈ allDeployedColConfigs,
      c.maxAbsInnerProd < 2 ^ 69 ∧
      c.maxAbsInnerProd ≤ i128MaxAbs ∧
      c.maxAbsInnerProd ≤ u128MaxVal := by
  decide

/-- **Apex Theorem 2B — Universal `i128` / `u128` Overflow Freedom Across All Deployed `(K, Q)`
    (`col_inner_prod_zero_i128_u128_overflow`)**:
    Across ALL 7 deployed Bonsai 27B configurations (`K ∈ {5120, 17408, 34816}`, `Q ∈ {Q4, Q5, Q6}`),
    every column inner product stays strictly below `2^69` (leaving 58+ bits of headroom below
    `i128::MAX` and `u128::MAX`). -/
theorem col_inner_prod_zero_i128_u128_overflow
    (c : DeployedColConfig) (hc : c ∈ allDeployedColConfigs)
    (bcRow : List Int) (groups : List Ptq1ColGroup)
    (hRowLen : bcRow.length = c.K)
    (hRowBound : ∀ b ∈ bcRow, b.natAbs ≤ c.halfQ) :
    let wCol := decodePtq1Column groups
    colAbsSum bcRow wCol ≤ c.maxAbsInnerProd ∧
    colAbsSum bcRow wCol < 2 ^ 69 ∧
    (colInnerProd bcRow wCol).natAbs ≤ i128MaxAbs ∧
    colAbsSum bcRow wCol ≤ u128MaxVal := by
  intro wCol
  have hCaps := all_deployed_configs_fit_in_u69_and_i128 c hc
  have hAbsLe : colAbsSum bcRow wCol ≤ c.maxAbsInnerProd := by
    have h1 := colAbsSum_bounded_by_entry_caps c.halfQ 128 bcRow wCol
      hRowBound (decodePtq1Column_entry_bound groups)
    rwa [hRowLen] at h1
  have hInnerLe := natAbs_colInnerProd_le_colAbsSum bcRow wCol
  exact ⟨hAbsLe, Nat.lt_of_le_of_lt hAbsLe hCaps.1,
    Nat.le_trans hInnerLe (Nat.le_trans hAbsLe hCaps.2.1),
    Nat.le_trans hAbsLe hCaps.2.2⟩

/-! ## 5. 40-Tile `PTC1` Cache + Dual SHA-256 Row/Output Tree Soundness (`dreggference-col-dispute`) -/

/-- TurboSHAKE256 `Ptq1WeightTree` hasher (`dreggference-col-dispute/src/lib.rs:80-96`):
    domain `0x10` leaf `("P", bl, bj, tile)` and domain `0x11` node `(left, right)`. -/
structure TileTreeHasher where
  leafHash : Nat → Nat → List UInt8 → Digest32
  nodeHash : Digest32 → Digest32 → Digest32

def TileTreeHasher.CollisionFree (H : TileTreeHasher) : Prop :=
  (∀ bl₁ bj₁ t₁ bl₂ bj₂ t₂, H.leafHash bl₁ bj₁ t₁ = H.leafHash bl₂ bj₂ t₂ →
      bl₁ = bl₂ ∧ bj₁ = bj₂ ∧ t₁ = t₂) ∧
  (∀ l₁ r₁ l₂ r₂, H.nodeHash l₁ r₁ = H.nodeHash l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂)

/-- Dual SHA-256 matrix tree hasher (`dreggference-col-dispute/src/lib.rs:151-161,188-196`):
    - `rowLeaf t row`: `SHA-256("dreggference/Bc-i40/v1" || t_le || row)`
    - `outputLeaf t j claimed`: `SHA-256("dreggference/Yq5/v1" || t_le || j_le || claimed_le)`
    - `nodeHash l r`: `SHA-256("dreggference/matrix-node/v1" || l || r)`. -/
structure ShaMatrixHasher where
  rowLeaf : Nat → Vector (Vector (Vector UInt8 5) 128) 40 → Digest32
  outputLeaf : Nat → Nat → UInt64 → Digest32
  nodeHash : Digest32 → Digest32 → Digest32

def ShaMatrixHasher.CollisionFree (S : ShaMatrixHasher) : Prop :=
  (∀ t₁ r₁ t₂ r₂, S.rowLeaf t₁ r₁ = S.rowLeaf t₂ r₂ → t₁ = t₂ ∧ r₁ = r₂) ∧
  (∀ t₁ j₁ y₁ t₂ j₂ y₂, S.outputLeaf t₁ j₁ y₁ = S.outputLeaf t₂ j₂ y₂ →
      t₁ = t₂ ∧ j₁ = j₂ ∧ y₁ = y₂) ∧
  (∀ l₁ r₁ l₂ r₂, S.nodeHash l₁ r₁ = S.nodeHash l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂)

def extractColumnGroup (tile : List UInt8) (hSize : tile.length = tileBytes)
    (col : Fin 128) : Vector UInt8 29 :=
  ⟨(columnGroup tile col).toArray, by
    simpa [ptq1ColGroupBytes, ptq1TritBlockBytes] using columnGroup_length tile col hSize⟩

/-- Exact model of `authenticate_next` (`dreggference-col-dispute/src/lib.rs:64-106`):
    verifies tile `bl = stored.length`, `bj = j / 128` at index `bl * (n / 128) + bj` with depth
    `tileDepth`, extracts the `29 B` slice for `col = j % 128`, and appends it to the `PTC1` cache. -/
def importGroup (H : TileTreeHasher) (modelRoot : Digest32) (n j tileDepth : Nat)
    (stored : List (Vector UInt8 29)) (tile : List UInt8) (path : List Digest32) :
    Option (List (Vector UInt8 29)) :=
  if hGuard : n > 0 ∧ n % 128 = 0 ∧ j < n ∧ stored.length < 40 ∧
      path.length = tileDepth ∧ tile.length = tileBytes ∧
      merkleFold H.nodeHash (H.leafHash stored.length (j / 128) tile)
        (stored.length * (n / 128) + j / 128) path = modelRoot then
    let col : Fin 128 := ⟨j % 128, Nat.mod_lt _ (by decide)⟩
    some (stored ++ [extractColumnGroup tile hGuard.2.2.2.2.2.1 col])
  else none

/-- Sequential 40-group `PTC1` cache import (`40` calls to `opcode 3`). -/
def importGroupSeq (H : TileTreeHasher) (modelRoot : Digest32) (n j tileDepth : Nat) :
    List (Vector UInt8 29) → List (List UInt8 × List Digest32) → Option (List (Vector UInt8 29))
  | stored, [] => some stored
  | stored, (tile, path) :: rest =>
    match importGroup H modelRoot n j tileDepth stored tile path with
    | none => none
    | some next => importGroupSeq H modelRoot n j tileDepth next rest

/-- **Cache Soundness (`importGroupSeq_binds_every_group`)**:
    Under a collision-free `TileTreeHasher`, if two valid `importGroupSeq` runs of equal length
    authenticate tiles against the SAME `modelRoot` for `(n, j, tileDepth)`, EVERY stored 29-byte
    column slice in the resulting `PTC1` cache MUST be bit-for-bit identical! -/
theorem importGroupSeq_unique_slices (H : TileTreeHasher) (hCF : H.CollisionFree)
    (modelRoot : Digest32) (n j tileDepth : Nat) :
    ∀ (steps₁ steps₂ : List (List UInt8 × List Digest32))
      (acc res₁ res₂ : List (Vector UInt8 29)),
      steps₁.length = steps₂.length →
      importGroupSeq H modelRoot n j tileDepth acc steps₁ = some res₁ →
      importGroupSeq H modelRoot n j tileDepth acc steps₂ = some res₂ →
      res₁ = res₂
  | [], [], acc, res₁, res₂, _, h₁, h₂ => by
    simp only [importGroupSeq, Option.some.injEq] at h₁ h₂
    exact h₁.symm.trans h₂
  | _ :: _, [], _, _, _, hL, _, _ => absurd hL (by simp)
  | [], _ :: _, _, _, _, hL, _, _ => absurd hL (by simp)
  | (t₁, p₁) :: r₁, (t₂, p₂) :: r₂, acc, res₁, res₂, hL, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    dsimp only [importGroupSeq] at h₁ h₂
    cases hg₁ : importGroup H modelRoot n j tileDepth acc t₁ p₁ with
    | none => rw [hg₁] at h₁; cases h₁
    | some nxt₁ =>
      cases hg₂ : importGroup H modelRoot n j tileDepth acc t₂ p₂ with
      | none => rw [hg₂] at h₂; cases h₂
      | some nxt₂ =>
        rw [hg₁] at h₁; rw [hg₂] at h₂
        unfold importGroup at hg₁ hg₂
        split at hg₁
        · rename_i hG₁
          split at hg₂
          · rename_i hG₂
            cases hg₁; cases hg₂
            have hRootEq :
                merkleFold H.nodeHash (H.leafHash acc.length (j / 128) t₁)
                  (acc.length * (n / 128) + j / 128) p₁ =
                merkleFold H.nodeHash (H.leafHash acc.length (j / 128) t₂)
                  (acc.length * (n / 128) + j / 128) p₂ :=
              hG₁.2.2.2.2.2.2.trans hG₂.2.2.2.2.2.2.symm
            have hLeafEq := merkleFold_same_index_unique_leaf H.nodeHash hCF.2 p₁ p₂ _ _
              (acc.length * (n / 128) + j / 128)
              (hG₁.2.2.2.2.1.trans hG₂.2.2.2.2.1.symm) hRootEq
            have hTileEq : t₁ = t₂ := (hCF.1 _ _ _ _ _ _ hLeafEq).2.2
            subst hTileEq
            exact importGroupSeq_unique_slices H hCF modelRoot n j tileDepth r₁ r₂ _ res₁ res₂ hL h₁ h₂
          · cases hg₂
        · cases hg₁

theorem importGroupSeq_length (H : TileTreeHasher) (modelRoot : Digest32) (n j tileDepth : Nat) :
    ∀ (steps : List (List UInt8 × List Digest32)) (acc res : List (Vector UInt8 29)),
      importGroupSeq H modelRoot n j tileDepth acc steps = some res →
      res.length = acc.length + steps.length
  | [], acc, res, h => by
    simp only [importGroupSeq, Option.some.injEq] at h
    subst h; simp
  | (t, p) :: rest, acc, res, h => by
    dsimp only [importGroupSeq] at h
    cases hg : importGroup H modelRoot n j tileDepth acc t p with
    | none => rw [hg] at h; cases h
    | some nxt =>
      rw [hg] at h
      have hNxtLen : nxt.length = acc.length + 1 := by
        unfold importGroup at hg
        split_opt_guard hg
        simp
      have ih := importGroupSeq_length H modelRoot n j tileDepth rest nxt res h
      simp only [List.length_cons]
      omega

/-- Full dispute witness for `opcode 3` (40 tile imports) + `opcode 4` (`resolve`). -/
structure FullDisputeWitness where
  tileOpenings : List (List UInt8 × List Digest32)
  row : Vector (Vector (Vector UInt8 5) 128) 40
  rowPath : List Digest32
  claimed : UInt64
  outputPath : List Digest32

/-- Exact end-to-end model of `dreggference-col-dispute`:
    1. Authenticates all 40 `PTC1` groups against `modelRoot` for `(n, j, tileDepth)`;
    2. Verifies `t < m`, row SHA-256 Merkle opening against `inputRoot` at index `t` (`rowDepth`),
       and output SHA-256 Merkle opening against `outputRoot` at index `t * n + j` (`outputDepth`);
    3. Computes `actual = dotQ5 row column` and returns `some (1, 2)` (honest/dismiss) if
       `actual = claimed`, else `some (2, 3)` (fraud/slash)! -/
def resolveFullDispute (H : TileTreeHasher) (S : ShaMatrixHasher)
    (modelRoot inputRoot outputRoot : Digest32)
    (n m t j tileDepth rowDepth outputDepth : Nat)
    (w : FullDisputeWitness) : Option (UInt8 × UInt8) :=
  if w.tileOpenings.length = 40 ∧ t < m ∧
     w.rowPath.length = rowDepth ∧ w.outputPath.length = outputDepth then
    match hCache : importGroupSeq H modelRoot n j tileDepth [] w.tileOpenings with
    | none => none
    | some slices =>
      if hLen : slices.length = 40 then
        let rowRoot := merkleFold S.nodeHash (S.rowLeaf t w.row) t w.rowPath
        let outRoot := merkleFold S.nodeHash (S.outputLeaf t j w.claimed) (t * n + j) w.outputPath
        if rowRoot = inputRoot ∧ outRoot = outputRoot then
          let colVec : Vector (Vector UInt8 29) 40 := ⟨slices.toArray, by simpa using hLen⟩
          if dotQ5 w.row colVec = w.claimed then some (1, 2) else some (2, 3)
        else none
      else none
  else none

/-- **Apex Theorem 2C — Honest-Miner Non-Slashing (`honest_miner_never_slashed`)**:
    Under collision-free TurboSHAKE256 `H` and SHA-256 `S`, suppose the committed model tiles
    for column `j` import to `honestSlices`, the committed input row `t` is `honestRow`, and
    the committed output cell `(t, j)` equals `honestClaim = dotQ5 honestRow honestCol`.
    Then **NO** challenger witness `w` can EVER make `resolveFullDispute` return `some (2, 3)`! -/
theorem honest_miner_never_slashed (H : TileTreeHasher) (hHCF : H.CollisionFree)
    (S : ShaMatrixHasher) (hSCF : S.CollisionFree)
    (modelRoot inputRoot outputRoot : Digest32)
    (n m t j tileDepth rowDepth outputDepth : Nat)
    (honestTileSteps : List (List UInt8 × List Digest32))
    (honestSlices : List (Vector UInt8 29))
    (hStepsLen : honestTileSteps.length = 40)
    (hHonestCache : importGroupSeq H modelRoot n j tileDepth [] honestTileSteps = some honestSlices)
    (hHonestSlicesLen : honestSlices.length = 40)
    (honestRow : Vector (Vector (Vector UInt8 5) 128) 40)
    (honestRowPath : List Digest32)
    (hRowPathLen : honestRowPath.length = rowDepth)
    (hHonestRowRoot : merkleFold S.nodeHash (S.rowLeaf t honestRow) t honestRowPath = inputRoot)
    (honestClaim : UInt64)
    (honestOutPath : List Digest32)
    (hOutPathLen : honestOutPath.length = outputDepth)
    (hHonestOutRoot : merkleFold S.nodeHash (S.outputLeaf t j honestClaim) (t * n + j) honestOutPath = outputRoot)
    (hHonestEq : honestClaim = dotQ5 honestRow ⟨honestSlices.toArray, by simpa using hHonestSlicesLen⟩) :
    ∀ w : FullDisputeWitness,
      resolveFullDispute H S modelRoot inputRoot outputRoot n m t j tileDepth rowDepth outputDepth w ≠
        some (2, 3) := by
  intro w hSlash
  unfold resolveFullDispute at hSlash
  split at hSlash
  · rename_i hTop
    cases hImp : importGroupSeq H modelRoot n j tileDepth [] w.tileOpenings with
    | none => rw [hImp] at hSlash; cases hSlash
    | some slices =>
      rw [hImp] at hSlash
      dsimp only [] at hSlash
      split at hSlash
      · rename_i hSLen
        split at hSlash
        · rename_i hRoots
          have hSlicesEq : slices = honestSlices :=
            importGroupSeq_unique_slices H hHCF modelRoot n j tileDepth
              w.tileOpenings honestTileSteps [] slices honestSlices
              (hTop.1.trans hStepsLen.symm) hImp hHonestCache
          have hRowLeafEq := merkleFold_same_index_unique_leaf S.nodeHash hSCF.2.2
            w.rowPath honestRowPath _ _ t (hTop.2.2.1.trans hRowPathLen.symm)
            (hRoots.1.trans hHonestRowRoot.symm)
          have hRowEq : w.row = honestRow := (hSCF.1 _ _ _ _ hRowLeafEq).2
          have hOutLeafEq := merkleFold_same_index_unique_leaf S.nodeHash hSCF.2.2
            w.outputPath honestOutPath _ _ (t * n + j) (hTop.2.2.2.trans hOutPathLen.symm)
            (hRoots.2.trans hHonestOutRoot.symm)
          have hClaimEq : w.claimed = honestClaim := (hSCF.2.1 _ _ _ _ _ _ hOutLeafEq).2.2
          have hVecEq : (⟨slices.toArray, by simpa using hSLen⟩ : Vector (Vector UInt8 29) 40) =
              ⟨honestSlices.toArray, by simpa using hHonestSlicesLen⟩ := by
            subst hSlicesEq; rfl
          rw [hRowEq, hClaimEq, hVecEq, ← hHonestEq] at hSlash
          simp at hSlash
        · cases hSlash
      · cases hSlash
  · cases hSlash

/-- **Apex Theorem 2D — Forged-Cell Slash Completeness (`forged_cell_admits_slash`)**:
    Whenever the committed output cell `(t, j)` holds a forged value
    `forgedClaim ≠ dotQ5 honestRow honestCol`, submitting the authentic 40-tile `PTC1` cache
    openings (`1,160 B` column payload / `1,205 B` cache) together with the authentic row `t`
    and cell `(t, j)` SHA-256 Merkle proofs deterministically produces verdict `some (2, 3)` (`slash`)! -/
theorem forged_cell_admits_slash (H : TileTreeHasher) (S : ShaMatrixHasher)
    (modelRoot inputRoot outputRoot : Digest32)
    (n m t j tileDepth rowDepth outputDepth : Nat)
    (ht : t < m)
    (honestTileSteps : List (List UInt8 × List Digest32))
    (honestSlices : List (Vector UInt8 29))
    (hStepsLen : honestTileSteps.length = 40)
    (hHonestCache : importGroupSeq H modelRoot n j tileDepth [] honestTileSteps = some honestSlices)
    (honestRow : Vector (Vector (Vector UInt8 5) 128) 40)
    (honestRowPath : List Digest32)
    (hRowPathLen : honestRowPath.length = rowDepth)
    (hHonestRowRoot : merkleFold S.nodeHash (S.rowLeaf t honestRow) t honestRowPath = inputRoot)
    (forgedClaim : UInt64)
    (forgedOutPath : List Digest32)
    (hOutPathLen : forgedOutPath.length = outputDepth)
    (hForgedOutRoot : merkleFold S.nodeHash (S.outputLeaf t j forgedClaim) (t * n + j) forgedOutPath = outputRoot)
    (hSLen : honestSlices.length = 40)
    (hForged : forgedClaim ≠ dotQ5 honestRow ⟨honestSlices.toArray, by simpa using hSLen⟩) :
    let w : FullDisputeWitness := ⟨honestTileSteps, honestRow, honestRowPath, forgedClaim, forgedOutPath⟩
    resolveFullDispute H S modelRoot inputRoot outputRoot n m t j tileDepth rowDepth outputDepth w =
      some (2, 3) := by
  intro w
  unfold resolveFullDispute
  have hTop : w.tileOpenings.length = 40 ∧ t < m ∧
      w.rowPath.length = rowDepth ∧ w.outputPath.length = outputDepth :=
    ⟨hStepsLen, ht, hRowPathLen, hOutPathLen⟩
  rw [ite_true_branch hTop]
  dsimp only [w]
  rw [hHonestCache]
  dsimp only []
  split
  · have hRoots : merkleFold S.nodeHash (S.rowLeaf t honestRow) t honestRowPath = inputRoot ∧
        merkleFold S.nodeHash (S.outputLeaf t j forgedClaim) (t * n + j) forgedOutPath = outputRoot :=
      ⟨hHonestRowRoot, hForgedOutRoot⟩
    rw [ite_true_branch hRoots]
    have hNe : dotQ5 honestRow ⟨honestSlices.toArray, by simpa using hSLen⟩ ≠ forgedClaim :=
      Ne.symm hForged
    rw [ite_false_branch hNe]
  · rename_i hNot; exact False.elim (hNot hSLen)

/-! ## 6. Concrete Adversarial Falsifiers (Unsigned Scale & Unbound Column Index) -/

theorem colInnerProd_zeros : ∀ (n : Nat) (ws : List Int),
    colInnerProd (List.replicate n 0) ws = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: ws => by
    simp [List.replicate_succ, colInnerProd, colInnerProd_zeros n ws]

theorem colInnerProd_basis0 (n : Nat) (w0 : Int) (ws : List Int) :
    colInnerProd ((1 : Int) :: List.replicate n 0) (w0 :: ws) = w0 := by
  simp [colInnerProd, colInnerProd_zeros]

def buggyUnsignedScale (b : UInt8) : Int := (b.toNat : Int)

def buggyGroupWeights (g : Ptq1ColGroup) : List Int :=
  let sc := buggyUnsignedScale g.scaleByte
  (List.range ptq1GroupRows).map (fun e => unpackBlockTrit g.tritBlock e * sc)

/-- **Apex Falsifier 2E-1 (`unsigned_scale_reinterpretation_frames_honest_miner`)**:
    Decoding `scaleByte = 0xFF` (`-1` in `i8`) as unsigned `255` flips `(-1) mod Q5 = 771,400,770,592`
    to `255`, framing an honest miner! -/
theorem unsigned_scale_reinterpretation_frames_honest_miner :
    let blk : List UInt8 := (255 : UInt8) :: List.replicate 27 (128 : UInt8)
    let grp : Ptq1ColGroup := ⟨blk, 255⟩
    let bc : List Int := (1 : Int) :: List.replicate 127 0
    grp.WellFormed ∧
    (colInnerProd bc (decodeGroupWeights grp)).emod (Q5 : Int) = 771400770592 ∧
    (colInnerProd bc (buggyGroupWeights grp)).emod (Q5 : Int) = 255 ∧
    (colInnerProd bc (decodeGroupWeights grp)).emod (Q5 : Int) ≠
      (colInnerProd bc (buggyGroupWeights grp)).emod (Q5 : Int) := by
  dsimp only []
  have hRange : List.range ptq1GroupRows = 0 :: (List.range 127).map Nat.succ := by decide
  have hDec : decodeGroupWeights ⟨(255 : UInt8) :: List.replicate 27 (128 : UInt8), 255⟩ =
      (-1 : Int) :: ((List.range 127).map Nat.succ).map
        (fun e => unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) e * (-1)) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) 0 = 1 := by decide
    have hs : decodeSignedI8 255 = -1 := by decide
    rw [h0, hs]; rfl
  have hBug : buggyGroupWeights ⟨(255 : UInt8) :: List.replicate 27 (128 : UInt8), 255⟩ =
      (255 : Int) :: ((List.range 127).map Nat.succ).map
        (fun e => unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) e * 255) := by
    unfold buggyGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) 0 = 1 := by decide
    have hs : buggyUnsignedScale 255 = 255 := rfl
    rw [h0, hs]; rfl
  rw [hDec, hBug, colInnerProd_basis0, colInnerProd_basis0]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Buggy column verifier omitting leaf-index binding (`openedCol = targetCol`). -/
def buggyUnboundColVerify (nodeHash : List UInt8 → List UInt8 → List UInt8)
    (leafHash : Nat → List UInt8) (root : List UInt8)
    (bcRow : List Int) (Q : Nat) (claimedY : Int)
    (openedCol : Nat) (openedGroups : List Ptq1ColGroup) (path : List (List UInt8)) : Bool :=
  if merkleFold nodeHash (leafHash openedCol) openedCol path = root then
    decide (claimedY ≠ (colInnerProd bcRow (decodePtq1Column openedGroups)).emod (Q : Int))
  else false

/-- Hardened check binding `openedCol = targetCol`. -/
def boundColVerify (nodeHash : List UInt8 → List UInt8 → List UInt8)
    (leafHash : Nat → List UInt8) (root : List UInt8) (targetCol : Nat)
    (bcRow : List Int) (Q : Nat) (claimedY : Int)
    (openedCol : Nat) (openedGroups : List Ptq1ColGroup) (path : List (List UInt8)) : Bool :=
  if openedCol = targetCol ∧ merkleFold nodeHash (leafHash openedCol) openedCol path = root then
    decide (claimedY ≠ (colInnerProd bcRow (decodePtq1Column openedGroups)).emod (Q : Int))
  else false

/-- **Apex Falsifier 2E-2 (`unbound_merkle_index_frames_honest_miner`)**:
    In a 2-column tree `[col0 (scale +1), col1 (scale +2)]` at `K = 5120`, submitting valid
    column `1` against an honest claim for `targetCol = 0` triggers a false slash (`true`) when
    column-index binding is omitted, whereas `boundColVerify` rejects it (`false`)! -/
theorem unbound_merkle_index_frames_honest_miner :
    let leafH : Nat → List UInt8 := fun idx => [UInt8.ofNat idx]
    let nodeH : List UInt8 → List UInt8 → List UInt8 := fun l r => l ++ r
    let root := nodeH (leafH 0) (leafH 1)
    let blkPos : List UInt8 := (255 : UInt8) :: List.replicate 27 (128 : UInt8)
    let col0 : List Ptq1ColGroup := List.replicate 40 ⟨blkPos, 1⟩
    let col1 : List Ptq1ColGroup := List.replicate 40 ⟨blkPos, 2⟩
    let bc : List Int := (1 : Int) :: List.replicate 5119 0
    let honestY0 : Int := (colInnerProd bc (decodePtq1Column col0)).emod (Q5 : Int)
    merkleFold nodeH (leafH 0) 0 [leafH 1] = root ∧
    merkleFold nodeH (leafH 1) 1 [leafH 0] = root ∧
    buggyUnboundColVerify nodeH leafH root bc Q5 honestY0 1 col1 [leafH 0] = true ∧
    boundColVerify nodeH leafH root 0 bc Q5 honestY0 1 col1 [leafH 0] = false := by
  dsimp only []
  let blkPos : List UInt8 := (255 : UInt8) :: List.replicate 27 (128 : UInt8)
  have hRange : List.range ptq1GroupRows = 0 :: (List.range 127).map Nat.succ := by decide
  have hG0 : decodeGroupWeights ⟨blkPos, 1⟩ =
      (1 : Int) :: ((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 1) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit blkPos 0 = 1 := by decide
    have hs : decodeSignedI8 1 = 1 := by decide
    rw [h0, hs]; rfl
  have hG1 : decodeGroupWeights ⟨blkPos, 2⟩ =
      (2 : Int) :: ((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 2) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit blkPos 0 = 1 := by decide
    have hs : decodeSignedI8 2 = 2 := by decide
    rw [h0, hs]; rfl
  have hCol0 : decodePtq1Column (List.replicate 40 ⟨blkPos, 1⟩) =
      (1 : Int) :: (((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 1)
        ++ decodePtq1Column (List.replicate 39 ⟨blkPos, 1⟩)) := by
    rw [show (40 : Nat) = 39 + 1 from rfl, List.replicate_succ, decodePtq1Column, hG0, List.cons_append]
  have hCol1 : decodePtq1Column (List.replicate 40 ⟨blkPos, 2⟩) =
      (2 : Int) :: (((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 2)
        ++ decodePtq1Column (List.replicate 39 ⟨blkPos, 2⟩)) := by
    rw [show (40 : Nat) = 39 + 1 from rfl, List.replicate_succ, decodePtq1Column, hG1, List.cons_append]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold buggyUnboundColVerify
    have hm1 : merkleFold (fun l r => l ++ r) ([UInt8.ofNat 1]) 1 [[UInt8.ofNat 0]] =
        [UInt8.ofNat 0] ++ [UInt8.ofNat 1] := by decide
    rw [ite_true_branch hm1, hCol0, hCol1, colInnerProd_basis0, colInnerProd_basis0]
    decide
  · unfold boundColVerify
    have hNe : ¬ (1 = 0 ∧ merkleFold (fun l r => l ++ r) ([UInt8.ofNat 1]) 1 [[UInt8.ofNat 0]] =
        [UInt8.ofNat 0] ++ [UInt8.ofNat 1]) := by omega
    rw [ite_false_branch hNe]

/-! ## 7. Compile-Time Pinned Axiom Audit (`#guard_msgs`) -/

/-- info: 'Dreggference.ColDispute.ptj1_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ptj1_encoded_length

/-- info: 'Dreggference.ColDispute.signedI40Int_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signedI40Int_bounds

/-- info: 'Dreggference.ColDispute.ptq1Trit_in_ternary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ptq1Trit_in_ternary

/-- info: 'Dreggference.ColDispute.dotQ5_i64_exact_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dotQ5_i64_exact_no_overflow

/-- info: 'Dreggference.ColDispute.col_inner_prod_zero_i128_u128_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms col_inner_prod_zero_i128_u128_overflow

/-- info: 'Dreggference.ColDispute.importGroupSeq_unique_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms importGroupSeq_unique_slices

/-- info: 'Dreggference.ColDispute.honest_miner_never_slashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honest_miner_never_slashed

/-- info: 'Dreggference.ColDispute.forged_cell_admits_slash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms forged_cell_admits_slash

/-- info: 'Dreggference.ColDispute.unsigned_scale_reinterpretation_frames_honest_miner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unsigned_scale_reinterpretation_frames_honest_miner

/-- info: 'Dreggference.ColDispute.unbound_merkle_index_frames_honest_miner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unbound_merkle_index_frames_honest_miner

end Dreggference.ColDispute
