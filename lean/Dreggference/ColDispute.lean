-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Single-Column `PTQ1_0` Inner-Product Slashing Soundness, Exact `i128`/`u128` Bounds & Falsifiers

Mechanizes the single-column `PTQ1_0` inner-product dispute verifier (`dreggference-col-dispute/src/lib.rs`
and `dreggference-wire/src/pouw.rs`) across all deployed Bonsai 2.5 27B dimensions `K ∈ {5120, 17408, 34816}`
and Compact-MLWE `Everyday80` / `Standard128` moduli `Q4, Q5, Q6`:

1. **Exact `PTQ1_0` Trit & Signed `i8` Scale Unpacking (`ptq1Trit_in_ternary`, `decodePtq1Column_entry_bound`)**:
   Proves universally over all packed bytes `b : UInt8` and digits `d : Fin 5` that `ptq1Trit b d ∈ {-1, 0, +1}`
   and every unpacked weight entry satisfies `|W[k, j]| ≤ 128`.
2. **Honest Completeness (`honest_miner_never_slashed`)**:
   Under a collision-free Merkle tree `H`, if `claimedY = (∑_k B_c[t, k] * W[k, j]) mod Q`, then NO
   challenger witness can ever trigger `.slash`.
3. **Forgery Detection (`forged_entry_admits_slash`)**:
   If `claimedY ≠ (∑_k B_c[t, k] * W[k, j]) mod Q`, the true column `j` opening (`1,160 B = 40 * 29 B`
   at `K = 5120`, `~1.1 KB`) deterministically yields `.slash`.
4. **Zero `i64` / `i128` / `u128` Overflow (`col_inner_prod_zero_i128_u128_overflow`)**:
   Proves exact L1/absolute bounds on `∑_k |B_c[t, k] * W[k, j]|` and `|∑_k B_c[t, k] * W[k, j]|`
   across ALL deployed `(K, Q)` pairs (`< 2^59 < i64::MAX` at `K = 5120, Q5`, and `< 2^69 << i128::MAX`
   even at `K = 34816, Q6`), guaranteeing on-chain SBF arithmetic never wraps before `% Q`.
5. **Adversarial Falsifiers (`unsigned_scale_reinterpretation_frames_honest_miner` &
   `unbound_merkle_index_frames_honest_miner`)**:
   Proves concrete counterexamples showing why skipping signed `i8` scale decoding or Merkle column-index
   binding allows a malicious challenger to frame and slash an honest miner.
-/

namespace Dreggference.ColDispute

set_option autoImplicit false

/-! ## 1. Deployed Compact-MLWE Moduli & Bonsai 27B Dimensions (`Everyday80` & `Standard128`) -/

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

inductive SecurityProfile where
  | everyday80
  | standard128
  deriving DecidableEq, Repr

/-- Exact `PTQ1_0` tile/group geometry (`dreggference-col-dispute/src/lib.rs:16-22`). -/
def ptq1GroupRows : Nat := 128
def ptq1TritBlockBytes : Nat := 28
def ptq1ColGroupBytes : Nat := ptq1TritBlockBytes + 1 -- 28 B trits + 1 B signed i8 scale = 29 B

structure DeployedColConfig where
  profile : SecurityProfile
  K : Nat
  Q : Nat
  deriving DecidableEq, Repr

def DeployedColConfig.halfQ (c : DeployedColConfig) : Nat := (c.Q - 1) / 2
def DeployedColConfig.numGroups (c : DeployedColConfig) : Nat := c.K / ptq1GroupRows
def DeployedColConfig.colPayloadBytes (c : DeployedColConfig) : Nat :=
  c.numGroups * ptq1ColGroupBytes

def DeployedColConfig.Valid (c : DeployedColConfig) : Prop :=
  (c.K = 5120 ∨ c.K = 17408 ∨ c.K = 34816) ∧
  (c.Q = Q4 ∨ c.Q = Q5 ∨ c.Q = Q6) ∧
  c.K % ptq1GroupRows = 0 ∧
  0 < c.Q

instance (c : DeployedColConfig) : Decidable c.Valid := by
  unfold DeployedColConfig.Valid; infer_instance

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

theorem all_deployed_col_configs_valid :
    ∀ c ∈ allDeployedColConfigs, c.Valid := by
  decide

/-- At `K = 5120` (`ev80_k5120_q5` / `std128_k5120_q5`), a single column witness is
    `40 * 29 = 1,160` bytes (`~1.1 KB`, plus 45-byte `PTC1` header = `1,205` bytes in `CACHE_SIZE`). -/
theorem k5120_col_witness_is_1160_bytes :
    ev80_k5120_q5.numGroups = 40 ∧
    ev80_k5120_q5.colPayloadBytes = 1160 ∧
    45 + ev80_k5120_q5.colPayloadBytes = 1205 := by
  decide

/-! ## 2. Exact `PTQ1_0` Trit Unpacking & Signed `i8` Scale Semantics -/

def ptq1Power : Fin 5 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 81

/-- Exact `PTQ1_0` trit decoder matching `pouw.rs:222-233` and `dreggference-col-dispute/src/lib.rs:112-113`:
    `let packed = (b * PW[digit]) & 255; ((packed * 3) >> 8) as i64 - 1`. -/
def ptq1Trit (b : UInt8) (digit : Fin 5) : Int :=
  let packed : Nat := (b.toNat * ptq1Power digit) % 256
  Int.ofNat ((packed * 3) / 256) - 1

/-- Every unpacked `PTQ1_0` trit lies strictly in `{-1, 0, +1}`. -/
theorem ptq1Trit_in_ternary (b : UInt8) (digit : Fin 5) :
    ptq1Trit b digit = -1 ∨ ptq1Trit b digit = 0 ∨ ptq1Trit b digit = 1 := by
  dsimp only [ptq1Trit]
  have hMod : (b.toNat * ptq1Power digit) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hDiv : (((b.toNat * ptq1Power digit) % 256) * 3) / 256 < 3 := by omega
  rcases (by omega : (((b.toNat * ptq1Power digit) % 256) * 3) / 256 = 0 ∨
      (((b.toNat * ptq1Power digit) % 256) * 3) / 256 = 1 ∨
      (((b.toNat * ptq1Power digit) % 256) * 3) / 256 = 2) with h0 | h1 | h2
  · rw [h0]; left; rfl
  · rw [h1]; right; left; rfl
  · rw [h2]; right; right; rfl

theorem ptq1Trit_natAbs_le_one (b : UInt8) (digit : Fin 5) :
    (ptq1Trit b digit).natAbs ≤ 1 := by
  rcases ptq1Trit_in_ternary b digit with h | h | h <;> rw [h] <;> decide

/-- Exact byte/digit addressing within a 28-byte `128`-row `PTQ1_0` column block
    (`dreggference-col-dispute/src/lib.rs:107-111`). -/
def unpackBlockTrit (blk : List UInt8) (e : Nat) : Int :=
  if e < 80 then
    let b := blk.getD (e % 16) 0
    let d : Fin 5 := ⟨(e / 16) % 5, Nat.mod_lt _ (by decide)⟩
    ptq1Trit b d
  else if e < 120 then
    let b := blk.getD (16 + (e - 80) % 8) 0
    let d : Fin 5 := ⟨((e - 80) / 8) % 5, Nat.mod_lt _ (by decide)⟩
    ptq1Trit b d
  else
    let b := blk.getD (24 + (e - 120) % 2) 0
    let d : Fin 5 := ⟨((e - 120) / 2) % 5, Nat.mod_lt _ (by decide)⟩
    ptq1Trit b d

theorem unpackBlockTrit_natAbs_le_one (blk : List UInt8) (e : Nat) :
    (unpackBlockTrit blk e).natAbs ≤ 1 := by
  unfold unpackBlockTrit
  split
  · exact ptq1Trit_natAbs_le_one _ _
  · split
    · exact ptq1Trit_natAbs_le_one _ _
    · exact ptq1Trit_natAbs_le_one _ _

/-- Two's-complement signed `i8` decoding (`b as i8 as i64`, range `[-128, 127]`). -/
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

/-- One `29 B` column group (`28 B` packed trits + `1 B` signed `i8` scale). -/
structure Ptq1ColGroup where
  tritBlock : List UInt8
  scaleByte : UInt8
  deriving DecidableEq, Repr

def Ptq1ColGroup.WellFormed (g : Ptq1ColGroup) : Prop :=
  g.tritBlock.length = ptq1TritBlockBytes

instance (g : Ptq1ColGroup) : Decidable g.WellFormed := by
  unfold Ptq1ColGroup.WellFormed; infer_instance

def Ptq1ColGroup.toBytes (g : Ptq1ColGroup) : List UInt8 :=
  g.tritBlock ++ [g.scaleByte]

/-- Unpack one `Ptq1ColGroup` into its `128` signed integer weights `trit * scale`. -/
def decodeGroupWeights (g : Ptq1ColGroup) : List Int :=
  let sc := decodeSignedI8 g.scaleByte
  (List.range ptq1GroupRows).map (fun e => unpackBlockTrit g.tritBlock e * sc)

theorem decodeGroupWeights_length (g : Ptq1ColGroup) :
    (decodeGroupWeights g).length = ptq1GroupRows := by
  simp [decodeGroupWeights]

theorem decodeGroupWeights_entry_bound (g : Ptq1ColGroup) :
    ∀ w ∈ decodeGroupWeights g, w.natAbs ≤ 128 := by
  intro w hw
  simp only [decodeGroupWeights, List.mem_map] at hw
  rcases hw with ⟨e, _, rfl⟩
  rw [Int.natAbs_mul]
  have ht := unpackBlockTrit_natAbs_le_one g.tritBlock e
  have hs := decodeSignedI8_natAbs_le_128 g.scaleByte
  exact Nat.le_trans (Nat.mul_le_mul ht hs) (by decide)

/-- Unpack a full `K`-row column from `K / 128` `Ptq1ColGroup`s. -/
def decodePtq1Column : List Ptq1ColGroup → List Int
  | [] => []
  | g :: gs => decodeGroupWeights g ++ decodePtq1Column gs

theorem decodePtq1Column_length :
    ∀ gs : List Ptq1ColGroup, (decodePtq1Column gs).length = gs.length * ptq1GroupRows
  | [] => rfl
  | g :: gs => by
    simp [decodePtq1Column, List.length_append, decodeGroupWeights_length,
      decodePtq1Column_length gs, Nat.succ_mul, Nat.add_comm]

theorem decodePtq1Column_entry_bound :
    ∀ (gs : List Ptq1ColGroup) (w : Int), w ∈ decodePtq1Column gs → w.natAbs ≤ 128
  | [], _, hw => by cases hw
  | g :: gs, w, hw => by
    rcases List.mem_append.mp hw with hg | hgs
    · exact decodeGroupWeights_entry_bound g w hg
    · exact decodePtq1Column_entry_bound gs w hgs

/-! ## 3. Exact Column Inner Product & Zero `i64` / `i128` / `u128` Overflow Proofs -/

/-- Exact integer inner product `∑_{k} bc[k] * w[k]`. -/
def colInnerProd : List Int → List Int → Int
  | bc :: bcs, w :: ws => bc * w + colInnerProd bcs ws
  | _, _ => 0

/-- Sum of per-term magnitudes `∑_{k} |bc[k] * w[k]|` (upper-bounds every intermediate partial sum). -/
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
    have hb := hB bc (List.mem_cons_self ..)
    have hw := hW w (List.mem_cons_self ..)
    have hProd : (bc * w).natAbs ≤ bcCap * wCap := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hb hw
    have ih := colAbsSum_bounded_by_entry_caps bcCap wCap bcs ws
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    have hStep : (bcs.length + 1) * (bcCap * wCap) = bcCap * wCap + bcs.length * (bcCap * wCap) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

def i64MaxAbs  : Nat := 2 ^ 63 - 1
def i128MaxAbs : Nat := 2 ^ 127 - 1
def u128MaxVal : Nat := 2 ^ 128 - 1

/-- Worst-case column L1 magnitude `K * (halfQ * 128)` for any deployed configuration `c`. -/
def DeployedColConfig.maxAbsInnerProd (c : DeployedColConfig) : Nat :=
  c.K * (c.halfQ * 128)

/-- Every deployed `(K ∈ {5120, 17408, 34816}, Q ∈ {Q4, Q5, Q6})` configuration stays strictly below
    `2^69`, leaving **58+ bits of headroom** below `i128::MAX` (`2^127 - 1`) and `u128::MAX` (`2^128 - 1`)! -/
theorem all_deployed_configs_fit_in_u69_and_i128 :
    ∀ c ∈ allDeployedColConfigs,
      c.maxAbsInnerProd < 2 ^ 69 ∧
      c.maxAbsInnerProd ≤ i128MaxAbs ∧
      c.maxAbsInnerProd ≤ u128MaxVal := by
  decide

/-- Furthermore, the live `dreggference-col-dispute` configuration (`K = 5120, Q5`, `signed_i40`
    `≤ 2^39`) stays strictly below `2^59 < i64::MAX` (`2^63 - 1`)! -/
theorem k5120_i40_fits_in_i64 :
    5120 * ((2 ^ 39) * 128) < 2 ^ 59 ∧
    5120 * ((2 ^ 39) * 128) ≤ i64MaxAbs := by
  decide

/-- **Apex Theorem 2C — Zero `i128` / `u128` Overflow Across All Deployed Configs**:
    For EVERY deployed `(Everyday80 / Standard128, K ∈ {5120, 17408, 34816}, Q ∈ {Q4, Q5, Q6})`
    config `c`, ANY centered ciphertext row `bcRow` (`|bc_k| ≤ (Q - 1) / 2`) and ANY packed `PTQ1_0`
    column `groups` satisfy:
    `∑_k |bc_k * W_{k,j}| ≤ c.maxAbsInnerProd < 2^69 ≤ i128::MAX ≤ u128::MAX`
    and `|∑_k bc_k * W_{k,j}| ≤ i128::MAX`! -/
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
  have hWBound : ∀ w ∈ wCol, w.natAbs ≤ 128 := decodePtq1Column_entry_bound groups
  have hAbsLe : colAbsSum bcRow wCol ≤ c.maxAbsInnerProd := by
    have h1 := colAbsSum_bounded_by_entry_caps c.halfQ 128 bcRow wCol hRowBound hWBound
    rw [hRowLen] at h1
    exact h1
  have hInnerLe : (colInnerProd bcRow wCol).natAbs ≤ colAbsSum bcRow wCol :=
    natAbs_colInnerProd_le_colAbsSum bcRow wCol
  refine ⟨hAbsLe, Nat.lt_of_le_of_lt hAbsLe hCaps.1,
    Nat.le_trans hInnerLe (Nat.le_trans hAbsLe hCaps.2.1),
    Nat.le_trans hAbsLe hCaps.2.2⟩

/-! ## 4. Merkle Column Binding, Honest Completeness & Forgery Slashing Soundness -/

abbrev Digest := List UInt8

/-- Domain-separated Merklehasher abstraction:
    `leafHash colIdx colBytes` and `nodeHash left right`. -/
structure MerkleHasher where
  leafHash : Nat → List UInt8 → Digest
  nodeHash : Digest → Digest → Digest

def MerkleHasher.CollisionFree (H : MerkleHasher) : Prop :=
  (∀ i₁ b₁ i₂ b₂, H.leafHash i₁ b₁ = H.leafHash i₂ b₂ → i₁ = i₂ ∧ b₁ = b₂) ∧
  (∀ l₁ r₁ l₂ r₂, H.nodeHash l₁ r₁ = H.nodeHash l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂)

/-- Canonical binary Merkle path fold matching `pouw.rs:198-209` and `dreggference-col-dispute/src/lib.rs:76-83`. -/
def merkleFold (H : MerkleHasher) : Digest → Nat → List Digest → Digest × Nat
  | acc, idx, [] => (acc, idx)
  | acc, idx, sib :: rest =>
    let parent := if idx % 2 = 0 then H.nodeHash acc sib else H.nodeHash sib acc
    merkleFold H parent (idx / 2) rest

def merkleVerify (H : MerkleHasher) (root leaf : Digest) (idx : Nat) (path : List Digest) : Bool :=
  let (computed, topIdx) := merkleFold H leaf idx path
  decide (topIdx = 0 ∧ computed = root)

/-- Two Merkle openings of the same tree depth (`path₁.length = path₂.length`) at the SAME leaf index
    `idx` against the SAME `root` under a collision-free `MerkleHasher` MUST have identical `leaf` digests! -/
theorem merkleFold_same_index_unique_leaf (H : MerkleHasher) (hCF : H.CollisionFree) :
    ∀ (p₁ p₂ : List Digest) (leaf₁ leaf₂ : Digest) (idx : Nat),
      p₁.length = p₂.length →
      (merkleFold H leaf₁ idx p₁).1 = (merkleFold H leaf₂ idx p₂).1 →
      leaf₁ = leaf₂
  | [], [], leaf₁, leaf₂, _, _, hEq => hEq
  | _ :: _, [], _, _, _, hLen, _ => absurd hLen (by simp)
  | [], _ :: _, _, _, _, hLen, _ => absurd hLen (by simp)
  | s₁ :: r₁, s₂ :: r₂, leaf₁, leaf₂, idx, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hEq
    have hParentEq :
        (if idx % 2 = 0 then H.nodeHash leaf₁ s₁ else H.nodeHash s₁ leaf₁) =
        (if idx % 2 = 0 then H.nodeHash leaf₂ s₂ else H.nodeHash s₂ leaf₂) :=
      merkleFold_same_index_unique_leaf H hCF r₁ r₂ _ _ (idx / 2) hLen hEq
    by_cases hEven : idx % 2 = 0
    · simp only [hEven, ↓reduceIte] at hParentEq
      exact (hCF.2 _ _ _ _ hParentEq).1
    · simp only [hEven, ↓reduceIte] at hParentEq
      exact (hCF.2 _ _ _ _ hParentEq).2

/-- Canonical serialization of a `K`-row column's `Ptq1ColGroup`s (`29 B` each, fixed width). -/
def serializeColGroups : List Ptq1ColGroup → List UInt8
  | [] => []
  | g :: gs => g.toBytes ++ serializeColGroups gs

theorem append_inj_fixed {α : Type} :
    ∀ {a₁ a₂ b₁ b₂ : List α}, a₁.length = a₂.length → a₁ ++ b₁ = a₂ ++ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | [], _ :: _, _, _, hl, _ => absurd hl (by simp)
  | x :: xs, y :: ys, b₁, b₂, hl, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hl' : xs.length = ys.length := by simp at hl; exact hl
    have ih := append_inj_fixed hl' h.2
    exact ⟨by rw [h.1, ih.1], ih.2⟩

theorem toBytes_injective_of_wf {g₁ g₂ : Ptq1ColGroup}
    (hw₁ : g₁.WellFormed) (hw₂ : g₂.WellFormed)
    (h : g₁.toBytes = g₂.toBytes) : g₁ = g₂ := by
  unfold Ptq1ColGroup.toBytes at h
  have hSplit := append_inj_fixed (hw₁.trans hw₂.symm) h
  have hSc : g₁.scaleByte = g₂.scaleByte := by injection hSplit.2
  cases g₁; cases g₂
  simp only at hSplit hSc
  rw [hSplit.1, hSc]

theorem serializeColGroups_injective :
    ∀ {gs₁ gs₂ : List Ptq1ColGroup},
      gs₁.length = gs₂.length →
      (∀ g ∈ gs₁, g.WellFormed) →
      (∀ g ∈ gs₂, g.WellFormed) →
      serializeColGroups gs₁ = serializeColGroups gs₂ →
      gs₁ = gs₂
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], hL, _, _, _ => absurd hL (by simp)
  | [], _ :: _, hL, _, _, _ => absurd hL (by simp)
  | g₁ :: r₁, g₂ :: r₂, hL, hW₁, hW₂, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    dsimp only [serializeColGroups] at hEq
    have hw₁ : g₁.tritBlock.length = ptq1TritBlockBytes := hW₁ g₁ (List.mem_cons_self ..)
    have hw₂ : g₂.tritBlock.length = ptq1TritBlockBytes := hW₂ g₂ (List.mem_cons_self ..)
    have hLenBytes : g₁.toBytes.length = g₂.toBytes.length := by
      simp [Ptq1ColGroup.toBytes, List.length_append, hw₁, hw₂]
    have hSplit := append_inj_fixed hLenBytes hEq
    have hgEq := toBytes_injective_of_wf hw₁ hw₂ hSplit.1
    have hrEq := serializeColGroups_injective hL
      (fun x hx => hW₁ x (List.mem_cons_of_mem _ hx))
      (fun y hy => hW₂ y (List.mem_cons_of_mem _ hy))
      hSplit.2
    rw [hgEq, hrEq]

/-- Dispute witness submitted to the on-chain single-column court. -/
structure ColDisputeWitness where
  colIdx : Nat
  groups : List Ptq1ColGroup
  merklePath : List Digest
  deriving DecidableEq, Repr

/-- Court verdict matching `dreggference-col-dispute/src/lib.rs:166` (`status = 2` dismiss, `status = 3` slash,
    or rejected invalid witness). -/
inductive DisputeVerdict where
  | invalidWitness
  | dismiss
  | slash
  deriving DecidableEq, Repr

/-- Exact single-column `PTQ1_0` dispute court (`dreggference-col-dispute`):
    1. Verifies `w.colIdx = targetCol`, `w.groups.length = cfg.numGroups`,
       all groups `28 B` well-formed, `w.merklePath.length = treeDepth`,
       and `bcRow.length = cfg.K`;
    2. Verifies `merkleVerify H registeredRoot (H.leafHash w.colIdx (serializeColGroups w.groups)) w.colIdx w.merklePath`;
    3. Computes `actual = (colInnerProd bcRow (decodePtq1Column w.groups)).emod cfg.Q`
       and returns `.dismiss` if `claimedY = actual`, else `.slash`! -/
def adjudicateColDispute (H : MerkleHasher) (cfg : DeployedColConfig)
    (registeredRoot : Digest) (treeDepth targetCol : Nat)
    (bcRow : List Int) (claimedY : Int) (w : ColDisputeWitness) : DisputeVerdict :=
  let structOk : Bool :=
    (w.colIdx == targetCol) &&
    (w.groups.length == cfg.numGroups) &&
    (w.groups.all (fun g => g.tritBlock.length == ptq1TritBlockBytes)) &&
    (w.merklePath.length == treeDepth) &&
    (bcRow.length == cfg.K)
  if structOk then
    let leaf := H.leafHash w.colIdx (serializeColGroups w.groups)
    if merkleVerify H registeredRoot leaf w.colIdx w.merklePath then
      let actual := (colInnerProd bcRow (decodePtq1Column w.groups)).emod (cfg.Q : Int)
      if claimedY = actual then .dismiss else .slash
    else
      .invalidWitness
  else
    .invalidWitness

/-- **Apex Theorem 2A — Honest Completeness (`honest_miner_never_slashed`)**:
    Suppose `honestGroups` is the registered column `targetCol` committed under `registeredRoot`
    at tree depth `treeDepth`. If the miner's claimed output satisfies
    `claimedY = (colInnerProd bcRow (decodePtq1Column honestGroups)).emod cfg.Q`,
    then under a collision-free `MerkleHasher`, **NO** challenger witness `w` can ever cause
    `adjudicateColDispute` to return `.slash`! -/
theorem honest_miner_never_slashed (H : MerkleHasher) (hCF : H.CollisionFree)
    (cfg : DeployedColConfig) (registeredRoot : Digest) (treeDepth targetCol : Nat)
    (bcRow : List Int) (claimedY : Int)
    (honestGroups : List Ptq1ColGroup) (honestPath : List Digest)
    (hHonestLen : honestGroups.length = cfg.numGroups)
    (hHonestWf : ∀ g ∈ honestGroups, g.WellFormed)
    (hHonestDepth : honestPath.length = treeDepth)
    (hHonestMerkle : merkleVerify H registeredRoot
      (H.leafHash targetCol (serializeColGroups honestGroups)) targetCol honestPath = true)
    (hHonestClaim : claimedY = (colInnerProd bcRow (decodePtq1Column honestGroups)).emod (cfg.Q : Int)) :
    ∀ w : ColDisputeWitness,
      adjudicateColDispute H cfg registeredRoot treeDepth targetCol bcRow claimedY w ≠ .slash := by
  intro w
  dsimp only [adjudicateColDispute]
  cases hStruct : ((w.colIdx == targetCol) &&
      (w.groups.length == cfg.numGroups) &&
      (w.groups.all (fun g => g.tritBlock.length == ptq1TritBlockBytes)) &&
      (w.merklePath.length == treeDepth) &&
      (bcRow.length == cfg.K)) with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases hM : merkleVerify H registeredRoot
        (H.leafHash w.colIdx (serializeColGroups w.groups)) w.colIdx w.merklePath with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hStruct
      rcases hStruct with ⟨⟨⟨⟨hIdxEq, hGrpLen⟩, hGrpWf⟩, hPathLen⟩, _⟩
      unfold merkleVerify at hM hHonestMerkle
      simp only [decide_eq_true_eq] at hM hHonestMerkle
      rw [hIdxEq] at hM
      have hRootEq :
          (merkleFold H (H.leafHash targetCol (serializeColGroups w.groups)) targetCol w.merklePath).1 =
          (merkleFold H (H.leafHash targetCol (serializeColGroups honestGroups)) targetCol honestPath).1 :=
        hM.2.trans hHonestMerkle.2.symm
      have hLeafEq := merkleFold_same_index_unique_leaf H hCF w.merklePath honestPath _ _ targetCol
        (hPathLen.trans hHonestDepth.symm) hRootEq
      have hBytesEq := (hCF.1 _ _ _ _ hLeafEq).2
      have hGroupsEq : w.groups = honestGroups :=
        serializeColGroups_injective (hGrpLen.trans hHonestLen.symm)
          (fun g hg => hGrpWf g hg) hHonestWf hBytesEq
      rw [hGroupsEq, hHonestClaim]
      simp

/-- **Apex Theorem 2B — Forgery Detection (`forged_entry_admits_slash`)**:
    Whenever a miner posts a forged entry `claimedY ≠ (colInnerProd bcRow (decodePtq1Column honestGroups)).emod cfg.Q`,
    submitting the true column `targetCol` opening `honestWitness` (`1,160 B` column payload at `K = 5120`)
    is a valid dispute witness that **deterministically returns `.slash`**! -/
theorem forged_entry_admits_slash (H : MerkleHasher)
    (cfg : DeployedColConfig) (registeredRoot : Digest) (treeDepth targetCol : Nat)
    (bcRow : List Int) (claimedY : Int)
    (honestGroups : List Ptq1ColGroup) (honestPath : List Digest)
    (hRowLen : bcRow.length = cfg.K)
    (hHonestLen : honestGroups.length = cfg.numGroups)
    (hHonestWf : ∀ g ∈ honestGroups, g.WellFormed)
    (hHonestDepth : honestPath.length = treeDepth)
    (hHonestMerkle : merkleVerify H registeredRoot
      (H.leafHash targetCol (serializeColGroups honestGroups)) targetCol honestPath = true)
    (hForged : claimedY ≠ (colInnerProd bcRow (decodePtq1Column honestGroups)).emod (cfg.Q : Int)) :
    let witness : ColDisputeWitness := ⟨targetCol, honestGroups, honestPath⟩
    (cfg = ev80_k5120_q5 → (serializeColGroups witness.groups).length = 1160) ∧
    adjudicateColDispute H cfg registeredRoot treeDepth targetCol bcRow claimedY witness = .slash := by
  intro witness
  constructor
  · intro hCfg
    have hFixedLen : ∀ gs : List Ptq1ColGroup, (∀ g ∈ gs, g.WellFormed) →
        (serializeColGroups gs).length = gs.length * ptq1ColGroupBytes := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g rest ih =>
        intro hWf
        have hg : g.tritBlock.length = ptq1TritBlockBytes := hWf g (List.mem_cons_self ..)
        have hTail := ih (fun x hx => hWf x (List.mem_cons_of_mem _ hx))
        simp only [serializeColGroups, Ptq1ColGroup.toBytes, List.length_append,
          hg, hTail, ptq1ColGroupBytes, List.length_cons, List.length_nil]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rw [hFixedLen honestGroups hHonestWf, hHonestLen, hCfg]
    rfl
  · dsimp only [adjudicateColDispute, witness]
    have hAllWf : honestGroups.all (fun g => g.tritBlock.length == ptq1TritBlockBytes) = true := by
      rw [List.all_eq_true]
      intro g hg
      rw [beq_iff_eq]
      exact hHonestWf g hg
    have hStruct : ((targetCol == targetCol) &&
        (honestGroups.length == cfg.numGroups) &&
        (honestGroups.all (fun g => g.tritBlock.length == ptq1TritBlockBytes)) &&
        (honestPath.length == treeDepth) &&
        (bcRow.length == cfg.K)) = true := by
      simp [hHonestLen, hAllWf, hHonestDepth, hRowLen]
    rw [hStruct]
    simp only [↓reduceIte, hHonestMerkle]
    split
    · rename_i hEq; exact False.elim (hForged hEq)
    · rfl

/-! ## 5. Concrete Adversarial Falsifiers (Scale-Sign Bug & Unbound Merkle Column Index) -/

theorem colInnerProd_zeros : ∀ (n : Nat) (ws : List Int),
    colInnerProd (List.replicate n 0) ws = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: ws => by
    simp [List.replicate_succ, colInnerProd, colInnerProd_zeros n ws]

theorem colInnerProd_basis0 (n : Nat) (w0 : Int) (ws : List Int) :
    colInnerProd ((1 : Int) :: List.replicate n 0) (w0 :: ws) = w0 := by
  simp [colInnerProd, colInnerProd_zeros]

/-- Buggy unsigned scale decoder (`block[28] as i64` instead of `block[28] as i8 as i64`),
    which misinterprets negative scale `0xFF` (`-1`) as `+255`! -/
def buggyUnsignedScale (b : UInt8) : Int := (b.toNat : Int)

def buggyGroupWeights (g : Ptq1ColGroup) : List Int :=
  let sc := buggyUnsignedScale g.scaleByte
  (List.range ptq1GroupRows).map (fun e => unpackBlockTrit g.tritBlock e * sc)

/-- **Falsifier 2D-1 (`unsigned_scale_reinterpretation_frames_honest_miner`)**:
    Constructs a concrete well-formed `PTQ1_0` column group (`trit_0 = +1`, `scaleByte = 0xFF` = `-1`
    in `i8`) and ciphertext row `[1, 0, ..., 0]` under `Q5 = 771,400,770,593`:
    1. Honest signed `i8` evaluation yields `(-1) mod Q5 = 771,400,770,592`;
    2. Buggy unsigned scale evaluation yields `255 mod Q5 = 255 ≠ 771,400,770,592`, falsely
       slashing the honest miner! -/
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
  have hRange : List.range ptq1GroupRows = 0 :: (List.range 127).map Nat.succ := by
    decide
  have hDec : decodeGroupWeights ⟨(255 : UInt8) :: List.replicate 27 (128 : UInt8), 255⟩ =
      (-1 : Int) :: ((List.range 127).map Nat.succ).map
        (fun e => unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) e * (-1)) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) 0 = 1 := by decide
    have hs : decodeSignedI8 255 = -1 := by decide
    rw [h0, hs]
    rfl
  have hBug : buggyGroupWeights ⟨(255 : UInt8) :: List.replicate 27 (128 : UInt8), 255⟩ =
      (255 : Int) :: ((List.range 127).map Nat.succ).map
        (fun e => unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) e * 255) := by
    unfold buggyGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit ((255 : UInt8) :: List.replicate 27 (128 : UInt8)) 0 = 1 := by decide
    have hs : buggyUnsignedScale 255 = 255 := rfl
    rw [h0, hs]
    rfl
  rw [hDec, hBug, colInnerProd_basis0, colInnerProd_basis0]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Buggy dispute verifier that checks Merkle inclusion at `w.colIdx` WITHOUT checking
    `w.colIdx = targetCol` (omitting `colIdx` binding to the disputed column `targetCol`). -/
def buggyUnboundIndexDispute (H : MerkleHasher) (registeredRoot : Digest)
    (bcRow : List Int) (Q : Nat) (claimedY : Int) (w : ColDisputeWitness) : DisputeVerdict :=
  let leaf := H.leafHash w.colIdx (serializeColGroups w.groups)
  if merkleVerify H registeredRoot leaf w.colIdx w.merklePath then
    let actual := (colInnerProd bcRow (decodePtq1Column w.groups)).emod (Q : Int)
    if claimedY = actual then .dismiss else .slash
  else
    .invalidWitness

/-- **Falsifier 2D-2 (`unbound_merkle_index_frames_honest_miner`)**:
    In a 2-column committed `PTQ1_0` tree `[col0, col1]` (`col0` has scale `+1`, `col1` has scale `+2`)
    at full `K = 5120` (`40` groups), an honest miner computes `honestY0` for `targetCol = 0`, yet
    a malicious challenger submits the valid Merkle opening of `col1` (`w.colIdx = 1`) and
    `buggyUnboundIndexDispute` returns `.slash` — whereas `adjudicateColDispute` rejects it (`= .invalidWitness`)! -/
theorem unbound_merkle_index_frames_honest_miner :
    let H : MerkleHasher := {
      leafHash := fun idx _ => [UInt8.ofNat idx]
      nodeHash := fun l r => l ++ r
    }
    let blkPos : List UInt8 := (255 : UInt8) :: List.replicate 27 (128 : UInt8)
    let g0 : Ptq1ColGroup := ⟨blkPos, 1⟩
    let g1 : Ptq1ColGroup := ⟨blkPos, 2⟩
    let col0 : List Ptq1ColGroup := List.replicate 40 g0
    let col1 : List Ptq1ColGroup := List.replicate 40 g1
    let leaf0 := H.leafHash 0 (serializeColGroups col0)
    let leaf1 := H.leafHash 1 (serializeColGroups col1)
    let root := H.nodeHash leaf0 leaf1
    let bc : List Int := (1 : Int) :: List.replicate 5119 0
    let honestY0 : Int := (colInnerProd bc (decodePtq1Column col0)).emod (Q5 : Int)
    let framingWitness : ColDisputeWitness := ⟨1, col1, [leaf0]⟩
    merkleVerify H root leaf0 0 [leaf1] = true ∧
    merkleVerify H root leaf1 1 [leaf0] = true ∧
    buggyUnboundIndexDispute H root bc Q5 honestY0 framingWitness = .slash ∧
    adjudicateColDispute H ev80_k5120_q5 root 1 0 bc honestY0 framingWitness = .invalidWitness := by
  dsimp only []
  let blkPos : List UInt8 := (255 : UInt8) :: List.replicate 27 (128 : UInt8)
  let g0 : Ptq1ColGroup := ⟨blkPos, 1⟩
  let g1 : Ptq1ColGroup := ⟨blkPos, 2⟩
  have hRange : List.range ptq1GroupRows = 0 :: (List.range 127).map Nat.succ := by decide
  have hG0 : decodeGroupWeights g0 =
      (1 : Int) :: ((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 1) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit blkPos 0 = 1 := by decide
    have hs : decodeSignedI8 1 = 1 := by decide
    rw [h0, hs]; rfl
  have hG1 : decodeGroupWeights g1 =
      (2 : Int) :: ((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 2) := by
    unfold decodeGroupWeights
    rw [hRange, List.map_cons, List.map_map]
    have h0 : unpackBlockTrit blkPos 0 = 1 := by decide
    have hs : decodeSignedI8 2 = 2 := by decide
    rw [h0, hs]; rfl
  have hCol0 : decodePtq1Column (List.replicate 40 g0) =
      (1 : Int) :: (((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 1)
        ++ decodePtq1Column (List.replicate 39 g0)) := by
    rw [show (40 : Nat) = 39 + 1 from rfl, List.replicate_succ, decodePtq1Column, hG0, List.cons_append]
  have hCol1 : decodePtq1Column (List.replicate 40 g1) =
      (2 : Int) :: (((List.range 127).map Nat.succ).map (fun e => unpackBlockTrit blkPos e * 2)
        ++ decodePtq1Column (List.replicate 39 g1)) := by
    rw [show (40 : Nat) = 39 + 1 from rfl, List.replicate_succ, decodePtq1Column, hG1, List.cons_append]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold buggyUnboundIndexDispute
    have hm1 : merkleVerify
        { leafHash := fun idx _ => [UInt8.ofNat idx], nodeHash := fun l r => l ++ r }
        [0, 1] [1] 1 [[0]] = true := by decide
    change (if merkleVerify
        { leafHash := fun idx _ => [UInt8.ofNat idx], nodeHash := fun l r => l ++ r }
        [0, 1] [1] 1 [[0]] then
      if (colInnerProd ((1 : Int) :: List.replicate 5119 0) (decodePtq1Column (List.replicate 40 g0))).emod (Q5 : Int) =
         (colInnerProd ((1 : Int) :: List.replicate 5119 0) (decodePtq1Column (List.replicate 40 g1))).emod (Q5 : Int)
      then DisputeVerdict.dismiss else DisputeVerdict.slash
    else DisputeVerdict.invalidWitness) = DisputeVerdict.slash
    rw [hm1, hCol0, hCol1, colInnerProd_basis0, colInnerProd_basis0]
    decide
  · dsimp only [adjudicateColDispute]
    have hFalse : ((1 : Nat) == 0) = false := rfl
    rw [hFalse]
    rfl

/-- info: 'Dreggference.ColDispute.ptq1Trit_in_ternary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ptq1Trit_in_ternary

/-- info: 'Dreggference.ColDispute.honest_miner_never_slashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honest_miner_never_slashed

/-- info: 'Dreggference.ColDispute.forged_entry_admits_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forged_entry_admits_slash

/-- info: 'Dreggference.ColDispute.col_inner_prod_zero_i128_u128_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms col_inner_prod_zero_i128_u128_overflow

/-- info: 'Dreggference.ColDispute.unsigned_scale_reinterpretation_frames_honest_miner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unsigned_scale_reinterpretation_frames_honest_miner

/-- info: 'Dreggference.ColDispute.unbound_merkle_index_frames_honest_miner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unbound_merkle_index_frames_honest_miner

end Dreggference.ColDispute
