-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms

/-!
# The column dispute court

What `dreggference-col-dispute`, the `Dispute58` court (`hfhss-wire`, `col_dispute`), the `Ed448`
slasher (`ed448_slash.rs`) and the `dark-pouw/kron-projection/v1` admissibility check compute, and
what their verdicts mean.

1. **Arithmetic.** The `PTJ1` layout; `signed_i40`, trit and `i8` scale decoding; the column inner
   product fits `i64` at the four court widths `K ∈ {5120, 6144, 10240, 17408}`
   (`dotQ5_multiwidth_i64_exact`, `deployed_all_four_widths_fit_i64`) and does not at modulus `Q6`
   (`k34816_q6_exceeds_i64_requires_i128`); `reduce_q58_u128` is reduction modulo `Q_STREAM` below
   `2^116`.
2. **The single-cell court.** A forged cell admits a slash (`forged_cell_admits_slash`). Reading the
   scale byte unsigned, or not binding the opened column, slashes an honest worker.
3. **The two-round court.** A false claim is slashed whatever the worker posts
   (`dispute58_two_round_cheater_always_slashed`), and a worker that posts the true running sums is
   exonerated whatever the challenger picks (`honest_worker_framing_immunity`).
4. **The bisection court** over a committed trace, whose verdict reads only openings and one step
   (`bisect_court_false_claim_slashed_or_collision`, `bisect_court_honest_worker_exonerated`).
5. **`Ed448` slashing.** An accepted submission yields a signature outside the operator's log, two
   conflicting log entries, or a logged fault (`colEd448SoundSlasher_accepted_extracts_break`).
6. **Rank.** Projected Kronecker blocks, also with up to 21 edited columns, have rank below 12 in one
   half (`kron_projection_rejects_rank1_plus_sparse_edits`).

`honest_miner_never_slashed` and `leaf_step_exonerates_or_collision` locate any hash collision
among the finite inputs hashed by the two compared openings (`Dsig.CollisionIn`). The bisection
court's theorem likewise computes the colliding pair from the transcript.

The bond's lock and withdrawal rules are in `VaultInvariants`.
-/

namespace Dreggference.ColDispute

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Layouts -/

/-- The court's five-prime modulus. -/
def Q5 : Nat := 251 * 241 * 239 * 233 * 229
def H5 : Nat := (Q5 - 1) / 2

def ptq1GroupRows      : Nat := 128
def ptq1GroupsK5120    : Nat := 40
def shippedSbfK        : Nat := ptq1GroupsK5120 * ptq1GroupRows -- 5,120
def ptq1TritBlockBytes : Nat := 28
def ptq1ColGroupBytes  : Nat := ptq1TritBlockBytes + 1 -- 29 B
def tileBytes          : Nat := ptq1GroupRows * ptq1ColGroupBytes -- 3,712 B
def cacheHeaderBytes   : Nat := 45
def cacheBytes         : Nat := cacheHeaderBytes + ptq1GroupsK5120 * ptq1ColGroupBytes -- 1,205 B
def ptj1JobBytes       : Nat := 198
def ptj1WideJobBytes   : Nat := 202
def bondDisputeRecordBytes : Nat := 153
def courtWidths        : List Nat := [5120, 6144, 10240, 17408]

def cacheBytesForWidth (k : Nat) : Nat :=
  cacheHeaderBytes + (k / ptq1GroupRows) * ptq1ColGroupBytes

theorem shipped_sbf_court_constants_exact :
    Q5 = 771400770593 ∧ H5 = 385700385296 ∧
    shippedSbfK = 5120 ∧
    tileBytes = 3712 ∧ cacheBytes = 1205 ∧
    ptq1GroupsK5120 * ptq1ColGroupBytes = 1160 ∧
    courtWidths.map cacheBytesForWidth = [1205, 1437, 2365, 3989] ∧
    ptj1WideJobBytes = ptj1JobBytes + 4 ∧
    bondDisputeRecordBytes = 8 + 4 * 32 + 2 * 8 + 1 := by
  decide

/-- The `PTJ1` job account, 198 bytes. -/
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

/-- Column `col` of a 3,712-byte tile: 28 trit bytes and the scale byte. -/
def columnGroup (tile : List UInt8) (col : Fin 128) : List UInt8 :=
  (tile.drop (col.val * 28)).take 28 ++ (tile.drop (3584 + col.val)).take 1

theorem columnGroup_length (tile : List UInt8) (col : Fin 128) (hSize : tile.length = tileBytes) :
    (columnGroup tile col).length = ptq1ColGroupBytes := by
  have hLt := col.isLt
  simp only [columnGroup, List.length_append, List.length_take, List.length_drop,
    hSize, tileBytes, ptq1GroupRows, ptq1ColGroupBytes, ptq1TritBlockBytes]
  omega

/-! ## 2. Decoding -/

/-- `b as i8 as i64`. -/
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

/-- The value of `signed_i40(b)`. -/
def signedI40Int (w : Vector UInt8 5) : Int :=
  (w[0].toNat : Int) + (w[1].toNat : Int) * 256 + (w[2].toNat : Int) * 65536 +
  (w[3].toNat : Int) * 16777216 + decodeSignedI8 w[4] * 4294967296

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

/-- The `PTQ1_0` trit decoder. -/
def tritInt (b power : UInt8) : Int :=
  Int.ofNat (((b.toNat * power.toNat) % 256) * 3 / 256) - 1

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

def ptq1Powers : List UInt8 := [1, 3, 9, 27, 81]

def ptq1PowerFin : Fin 5 → UInt8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 81

def planeDotInt (power : UInt8) : List UInt8 → List (Vector UInt8 5) → Int
  | b :: bs, w :: ws => tritInt b power * signedI40Int w + planeDotInt power bs ws
  | _, _ => 0

def stripDotInt (width : Nat) (row : List (Vector UInt8 5)) (packed : List UInt8) : Int :=
  (ptq1Powers.zipIdx).foldl (fun acc (power, plane) =>
    acc + planeDotInt power (packed.take width) ((row.drop (plane * width)).take width)) 0

def groupAccInt (row : List (Vector UInt8 5)) (block : Vector UInt8 29) : Int :=
  stripDotInt 16 (row.take 80) block.toList +
  stripDotInt 8 ((row.drop 80).take 40) (block.toList.drop 16) +
  stripDotInt 2 ((row.drop 120).take 8) (block.toList.drop 24)

def groupDotInt (row : List (Vector UInt8 5)) (block : Vector UInt8 29) : Int :=
  groupAccInt row block * decodeSignedI8 block[28]

def dotTotalInt (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) : Int :=
  (List.finRange 40).foldl (fun acc i => acc + groupDotInt rows[i].toList column[i]) 0

def dotQ5 (rows : Vector (Vector (Vector UInt8 5) 128) 40)
    (column : Vector (Vector UInt8 29) 40) : UInt64 :=
  UInt64.ofNat ((dotTotalInt rows column).emod (Q5 : Int)).toNat

/-! ## 3. The column inner product fits `i64` -/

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

/-- At `K = 5120` the inner product is at most `40 * 2^53` in absolute value, converts to `Int64`
without loss, and its residue is below `Q5`. -/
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

/-- The sum over `groups` tiles of 128 rows. -/
def dotTotalIntWidth {groups : Nat}
    (rows : Vector (Vector (Vector UInt8 5) 128) groups)
    (column : Vector (Vector UInt8 29) groups) : Int :=
  (List.finRange groups).foldl (fun acc i => acc + groupDotInt rows[i].toList column[i]) 0

theorem foldl_groupDotInt_width_bound {groups : Nat}
    (rows : Vector (Vector (Vector UInt8 5) 128) groups)
    (column : Vector (Vector UInt8 29) groups) :
    ∀ (idxs : List (Fin groups)) (init : Int),
      (idxs.foldl (fun acc i => acc + groupDotInt rows[i].toList column[i]) init).natAbs ≤
        init.natAbs + idxs.length * 2 ^ 53
  | [], init => by simp
  | i :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_groupDotInt_width_bound rows column rest (init + groupDotInt rows[i].toList column[i])
    have hTri := Int.natAbs_add_le init (groupDotInt rows[i].toList column[i])
    have hGrp := (groupDotInt_natAbs_le rows[i].toList column[i]).2
    have hStep : (rest.length + 1) * 2 ^ 53 = 2 ^ 53 + rest.length * 2 ^ 53 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- The same for any width `K = 128 * groups` with `groups * 2^53 < 2^63`. -/
theorem dotQ5_multiwidth_i64_exact {groups : Nat}
    (hFits : groups * 2 ^ 53 < 2 ^ 63)
    (rows : Vector (Vector (Vector UInt8 5) 128) groups)
    (column : Vector (Vector UInt8 29) groups) :
    (dotTotalIntWidth rows column).natAbs ≤ groups * 2 ^ 53 ∧
    (Int64.ofInt (dotTotalIntWidth rows column)).toInt = dotTotalIntWidth rows column := by
  have hBnd := foldl_groupDotInt_width_bound rows column (List.finRange groups) 0
  simp only [List.length_finRange, Int.natAbs_zero, Nat.zero_add] at hBnd
  have hLo : -(2 ^ 63 : Int) ≤ dotTotalIntWidth rows column := by unfold dotTotalIntWidth; omega
  have hHi : dotTotalIntWidth rows column ≤ 2 ^ 63 - 1 := by unfold dotTotalIntWidth; omega
  exact ⟨hBnd, int64_ofInt_exact hLo hHi⟩

theorem deployed_all_four_widths_fit_i64 :
    ∀ K ∈ courtWidths, (K / ptq1GroupRows) * 2 ^ 53 < 2 ^ 63 := by
  decide

/-! ## 4. The single-cell court -/

structure TileTreeHasher where
  leafHash : Nat → Nat → List UInt8 → Digest32
  nodeHash : Digest32 → Digest32 → Digest32

/-- The `(left, right)` digest pairs `merkleFold nodeHash leaf idx path` passes to `nodeHash`. -/
def merkleFoldNodeInputs (nodeHash : Digest32 → Digest32 → Digest32) :
    Digest32 → Nat → List Digest32 → List (Digest32 × Digest32)
  | _, _, [] => []
  | leaf, idx, s :: r =>
    let pair := if idx % 2 = 0 then (leaf, s) else (s, leaf)
    pair :: merkleFoldNodeInputs nodeHash (nodeHash pair.1 pair.2) (idx / 2) r

/-- The tile leaf preimages hashed by `importGroupSeq` starting at stored length `k`. -/
def importGroupSeqLeafInputs (j : Nat) :
    Nat → List (List UInt8 × List Digest32) → List (Nat × Nat × List UInt8)
  | _, [] => []
  | k, (tile, _) :: rest => (k, j / 128, tile) :: importGroupSeqLeafInputs j (k + 1) rest

/-- The tile-tree node pairs hashed by `importGroupSeq` starting at stored length `k`. -/
def importGroupSeqNodeInputs (H : TileTreeHasher) (n j : Nat) :
    Nat → List (List UInt8 × List Digest32) → List (Digest32 × Digest32)
  | _, [] => []
  | k, (tile, path) :: rest =>
    merkleFoldNodeInputs H.nodeHash (H.leafHash k (j / 128) tile) (k * (n / 128) + j / 128) path ++
      importGroupSeqNodeInputs H n j (k + 1) rest

/-- Located tile-tree collision among named leaf inputs `lqs` and node inputs `nqs`. -/
def TileTreeCollisionIn (H : TileTreeHasher)
    (lqs : List (Nat × Nat × List UInt8)) (nqs : List (Digest32 × Digest32)) : Prop :=
  Dsig.CollisionIn (fun p => H.leafHash p.1 p.2.1 p.2.2) lqs ∨
    Dsig.CollisionIn (fun p => H.nodeHash p.1 p.2) nqs

structure ShaMatrixHasher where
  rowLeaf : Nat → Vector (Vector (Vector UInt8 5) 128) 40 → Digest32
  outputLeaf : Nat → Nat → UInt64 → Digest32
  nodeHash : Digest32 → Digest32 → Digest32

/-- Two paths of equal length at one index with the same root start from the same leaf digest, or
two of the digest pairs hashed along those paths collide under `nodeHash`. -/
theorem merkleFold_same_index_eq_or_collision (nodeHash : Digest32 → Digest32 → Digest32) :
    ∀ (p₁ p₂ : List Digest32) (leaf₁ leaf₂ : Digest32) (idx : Nat),
      p₁.length = p₂.length →
      merkleFold nodeHash leaf₁ idx p₁ = merkleFold nodeHash leaf₂ idx p₂ →
      leaf₁ = leaf₂ ∨
        Dsig.CollisionIn (fun p => nodeHash p.1 p.2)
          (merkleFoldNodeInputs nodeHash leaf₁ idx p₁ ++
            merkleFoldNodeInputs nodeHash leaf₂ idx p₂)
  | [], [], leaf₁, leaf₂, _, _, hEq => Or.inl hEq
  | _ :: _, [], _, _, _, hLen, _ => absurd hLen (by simp)
  | [], _ :: _, _, _, _, hLen, _ => absurd hLen (by simp)
  | s₁ :: r₁, s₂ :: r₂, leaf₁, leaf₂, idx, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hEq
    rcases merkleFold_same_index_eq_or_collision nodeHash r₁ r₂ _ _ (idx / 2) hLen hEq with hPar | hColl
    · by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven, ite_eq_left hEven] at hPar
        by_cases hl : leaf₁ = leaf₂
        · exact Or.inl hl
        · exact Or.inr ⟨(leaf₁, s₁),
            List.mem_append_left _ (by simp [merkleFoldNodeInputs, hEven]),
            (leaf₂, s₂),
            List.mem_append_right _ (by simp [merkleFoldNodeInputs, hEven]),
            fun e => hl (Prod.mk.inj e).1, hPar⟩
      · rw [ite_eq_right hEven, ite_eq_right hEven] at hPar
        by_cases hl : leaf₁ = leaf₂
        · exact Or.inl hl
        · exact Or.inr ⟨(s₁, leaf₁),
            List.mem_append_left _ (by simp [merkleFoldNodeInputs, hEven]),
            (s₂, leaf₂),
            List.mem_append_right _ (by simp [merkleFoldNodeInputs, hEven]),
            fun e => hl (Prod.mk.inj e).2, hPar⟩
    · refine Or.inr (hColl.mono fun p hp => ?_)
      by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven, ite_eq_left hEven] at hp
        simp only [merkleFoldNodeInputs, hEven, ↓reduceIte, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with hp | hp
        · exact .inl (.inr hp)
        · exact .inr (.inr hp)
      · rw [ite_eq_right hEven, ite_eq_right hEven] at hp
        simp only [merkleFoldNodeInputs, hEven, ↓reduceIte, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with hp | hp
        · exact .inl (.inr hp)
        · exact .inr (.inr hp)

def extractColumnGroup (tile : List UInt8) (hSize : tile.length = tileBytes)
    (col : Fin 128) : Vector UInt8 29 :=
  ⟨(columnGroup tile col).toArray, by
    simpa [ptq1ColGroupBytes, ptq1TritBlockBytes] using columnGroup_length tile col hSize⟩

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

def importGroupSeq (H : TileTreeHasher) (modelRoot : Digest32) (n j tileDepth : Nat) :
    List (Vector UInt8 29) → List (List UInt8 × List Digest32) → Option (List (Vector UInt8 29))
  | stored, [] => some stored
  | stored, (tile, path) :: rest =>
    match importGroup H modelRoot n j tileDepth stored tile path with
    | none => none
    | some next => importGroupSeq H modelRoot n j tileDepth next rest

theorem importGroupSeq_unique_slices (H : TileTreeHasher)
    (modelRoot : Digest32) (n j tileDepth : Nat) :
    ∀ (steps₁ steps₂ : List (List UInt8 × List Digest32))
      (acc res₁ res₂ : List (Vector UInt8 29)),
      steps₁.length = steps₂.length →
      importGroupSeq H modelRoot n j tileDepth acc steps₁ = some res₁ →
      importGroupSeq H modelRoot n j tileDepth acc steps₂ = some res₂ →
      res₁ = res₂ ∨
        TileTreeCollisionIn H
          (importGroupSeqLeafInputs j acc.length steps₁ ++
            importGroupSeqLeafInputs j acc.length steps₂)
          (importGroupSeqNodeInputs H n j acc.length steps₁ ++
            importGroupSeqNodeInputs H n j acc.length steps₂)
  | [], [], acc, res₁, res₂, _, h₁, h₂ => by
    simp only [importGroupSeq, Option.some.injEq] at h₁ h₂
    exact Or.inl (h₁.symm.trans h₂)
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
            rcases merkleFold_same_index_eq_or_collision H.nodeHash p₁ p₂ _ _
              (acc.length * (n / 128) + j / 128)
              (hG₁.2.2.2.2.1.trans hG₂.2.2.2.2.1.symm) hRootEq with hLeafEq | hNodeColl
            · by_cases hTileEq : t₁ = t₂
              · subst hTileEq
                rcases importGroupSeq_unique_slices H modelRoot n j tileDepth r₁ r₂ _ res₁ res₂ hL h₁ h₂ with
                  hEq | hColl
                · exact Or.inl hEq
                · simp only [List.length_append, List.length_singleton] at hColl
                  refine Or.inr (hColl.imp (fun c => c.mono fun p hp => ?_) (fun c => c.mono fun p hp => ?_))
                  · simp only [importGroupSeqLeafInputs, List.mem_append, List.mem_cons] at hp ⊢
                    rcases hp with hp | hp
                    · exact .inl (.inr hp)
                    · exact .inr (.inr hp)
                  · simp only [importGroupSeqNodeInputs, List.mem_append] at hp ⊢
                    rcases hp with hp | hp
                    · exact .inl (.inr hp)
                    · exact .inr (.inr hp)
              · exact Or.inr (Or.inl ⟨(acc.length, j / 128, t₁),
                  List.mem_append_left _ List.mem_cons_self,
                  (acc.length, j / 128, t₂),
                  List.mem_append_right _ List.mem_cons_self,
                  fun e => hTileEq (Prod.mk.inj (Prod.mk.inj e).2).2, hLeafEq⟩)
            · refine Or.inr (Or.inr (hNodeColl.mono fun p hp => ?_))
              simp only [importGroupSeqNodeInputs, List.mem_append] at hp ⊢
              rcases hp with hp | hp
              · exact .inl (.inl hp)
              · exact .inr (.inl hp)
          · cases hg₂
        · cases hg₁

structure FullDisputeWitness where
  tileOpenings : List (List UInt8 × List Digest32)
  row : Vector (Vector (Vector UInt8 5) 128) 40
  rowPath : List Digest32
  claimed : UInt64
  outputPath : List Digest32

/-- Located hash collision among the finite inputs hashed by `w` and the honest miner's openings
in `resolveFullDispute`. -/
def FullDisputeCollision (H : TileTreeHasher) (S : ShaMatrixHasher)
    (n t j : Nat) (w : FullDisputeWitness)
    (honestTileSteps : List (List UInt8 × List Digest32))
    (honestRow : Vector (Vector (Vector UInt8 5) 128) 40) (honestRowPath : List Digest32)
    (honestClaim : UInt64) (honestOutPath : List Digest32) : Prop :=
  TileTreeCollisionIn H
    (importGroupSeqLeafInputs j 0 w.tileOpenings ++ importGroupSeqLeafInputs j 0 honestTileSteps)
    (importGroupSeqNodeInputs H n j 0 w.tileOpenings ++ importGroupSeqNodeInputs H n j 0 honestTileSteps) ∨
  Dsig.CollisionIn (fun p => S.rowLeaf p.1 p.2) [(t, w.row), (t, honestRow)] ∨
  Dsig.CollisionIn (fun p => S.outputLeaf p.1 p.2.1 p.2.2) [(t, j, w.claimed), (t, j, honestClaim)] ∨
  Dsig.CollisionIn (fun p => S.nodeHash p.1 p.2)
    (merkleFoldNodeInputs S.nodeHash (S.rowLeaf t w.row) t w.rowPath ++
     merkleFoldNodeInputs S.nodeHash (S.rowLeaf t honestRow) t honestRowPath ++
     merkleFoldNodeInputs S.nodeHash (S.outputLeaf t j w.claimed) (t * n + j) w.outputPath ++
     merkleFoldNodeInputs S.nodeHash (S.outputLeaf t j honestClaim) (t * n + j) honestOutPath)

def resolveFullDispute (H : TileTreeHasher) (S : ShaMatrixHasher)
    (modelRoot inputRoot outputRoot : Digest32)
    (n m t j tileDepth rowDepth outputDepth : Nat)
    (w : FullDisputeWitness) : Option (UInt8 × UInt8) :=
  if w.tileOpenings.length = 40 ∧ t < m ∧
     w.rowPath.length = rowDepth ∧ w.outputPath.length = outputDepth then
    match importGroupSeq H modelRoot n j tileDepth [] w.tileOpenings with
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

/-- An honest miner is not slashed, or two of the inputs hashed for the dispute witness and the
honest openings collide (`FullDisputeCollision`). -/
theorem honest_miner_never_slashed (H : TileTreeHasher) (S : ShaMatrixHasher)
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
    (hHonestEq : honestClaim = dotQ5 honestRow ⟨honestSlices.toArray, by simpa using hHonestSlicesLen⟩)
    (w : FullDisputeWitness) :
    resolveFullDispute H S modelRoot inputRoot outputRoot n m t j tileDepth rowDepth outputDepth w ≠
      some (2, 3) ∨
    FullDisputeCollision H S n t j w honestTileSteps honestRow honestRowPath honestClaim honestOutPath := by
  by_cases hSlash :
      resolveFullDispute H S modelRoot inputRoot outputRoot n m t j tileDepth rowDepth outputDepth w =
        some (2, 3)
  · right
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
            rcases importGroupSeq_unique_slices H modelRoot n j tileDepth
                w.tileOpenings honestTileSteps [] slices honestSlices
                (hTop.1.trans hStepsLen.symm) hImp hHonestCache with hSlicesEq | hTileColl
            · rcases merkleFold_same_index_eq_or_collision S.nodeHash
                  w.rowPath honestRowPath _ _ t (hTop.2.2.1.trans hRowPathLen.symm)
                  (hRoots.1.trans hHonestRowRoot.symm) with hRowLeafEq | hRowNodeColl
              · by_cases hRowEq : w.row = honestRow
                · rcases merkleFold_same_index_eq_or_collision S.nodeHash
                      w.outputPath honestOutPath _ _ (t * n + j) (hTop.2.2.2.trans hOutPathLen.symm)
                      (hRoots.2.trans hHonestOutRoot.symm) with hOutLeafEq | hOutNodeColl
                  · by_cases hClaimEq : w.claimed = honestClaim
                    · exfalso
                      have hVecEq : (⟨slices.toArray, by simpa using hSLen⟩ : Vector (Vector UInt8 29) 40) =
                          ⟨honestSlices.toArray, by simpa using hHonestSlicesLen⟩ := by
                        subst hSlicesEq; rfl
                      rw [hRowEq, hClaimEq, hVecEq, ← hHonestEq] at hSlash
                      simp at hSlash
                    · exact Or.inr (Or.inr (Or.inl ⟨(t, j, w.claimed), List.mem_cons_self,
                        (t, j, honestClaim), List.mem_cons_of_mem _ List.mem_cons_self,
                        fun e => hClaimEq (Prod.mk.inj (Prod.mk.inj e).2).2, hOutLeafEq⟩))
                  · exact Or.inr (Or.inr (Or.inr (hOutNodeColl.mono fun p hp => by
                      simp only [List.mem_append] at hp ⊢
                      rcases hp with hp | hp
                      · exact .inl (.inr hp)
                      · exact .inr hp)))
                · exact Or.inr (Or.inl ⟨(t, w.row), List.mem_cons_self,
                    (t, honestRow), List.mem_cons_of_mem _ List.mem_cons_self,
                    fun e => hRowEq (Prod.mk.inj e).2, hRowLeafEq⟩)
              · exact Or.inr (Or.inr (Or.inr (hRowNodeColl.mono fun p hp => by
                  simp only [List.mem_append] at hp ⊢
                  rcases hp with hp | hp
                  · exact .inl (.inl (.inl hp))
                  · exact .inl (.inl (.inr hp)))))
            · exact Or.inl hTileColl
          · cases hSlash
        · cases hSlash
    · cases hSlash
  · exact Or.inl hSlash

/-- A cell that differs from the true inner product can be slashed. -/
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
  rw [ite_eq_left hTop]
  dsimp only [w]
  rw [hHonestCache]
  dsimp only []
  split
  · have hRoots : merkleFold S.nodeHash (S.rowLeaf t honestRow) t honestRowPath = inputRoot ∧
        merkleFold S.nodeHash (S.outputLeaf t j forgedClaim) (t * n + j) forgedOutPath = outputRoot :=
      ⟨hHonestRowRoot, hForgedOutRoot⟩
    rw [ite_eq_left hRoots]
    have hNe : dotQ5 honestRow ⟨honestSlices.toArray, by simpa using hSLen⟩ ≠ forgedClaim :=
      Ne.symm hForged
    rw [ite_eq_right hNe]
  · rename_i hNot; exact False.elim (hNot hSLen)

/-! ## 5. `dark-pouw/kron-projection/v1` -/

/-- The domain string `"dark-pouw/kron-projection/v1"`. -/
def kronProjDomainBytes : List UInt8 :=
  [100, 97, 114, 107, 45, 112, 111, 117, 119, 47, 107, 114, 111, 110, 45,
   112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 47, 118, 49]

/-- The preimage `kronecker_ranks` hashes: domain, `u32_le(r)`, `u32_le(p)`, the `r * r` block. -/
structure KronProjPreimage where
  dimR : UInt32
  primeP : UInt32
  block : List UInt8
  deriving DecidableEq

def encodeKronProjPreimage (k : KronProjPreimage) : List UInt8 :=
  kronProjDomainBytes ++ leBytes k.dimR.toNat 4 ++ leBytes k.primeP.toNat 4 ++ k.block

/-- The preimage determines `r`, `p` and every byte of the block. -/
theorem kronProjPreimage_injective {a b : KronProjPreimage}
    (hEq : encodeKronProjPreimage a = encodeKronProjPreimage b) : a = b := by
  unfold encodeKronProjPreimage at hEq
  simp only [List.append_assoc] at hEq
  have h0 := (append_eq_of_len_eq (rfl : kronProjDomainBytes.length = kronProjDomainBytes.length) hEq).2
  have h1 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h0
  have hR : a.dimR = b.dimR := leBytes_u32_injective h1.1
  have h2 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h1.2
  have hP : a.primeP = b.primeP := leBytes_u32_injective h2.1
  have hB : a.block = b.block := h2.2
  cases a; cases b
  simp only at hR hP hB
  subst hR; subst hP; subst hB
  rfl

/-! ### Rank over `GF(p)` -/

/-- `p ≥ 2` and `Z / pZ` has no zero divisors. -/
structure PrimeModSpec (p : Nat) : Prop where
  ge_two : 2 ≤ p
  integral : ∀ a b : Nat, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0

/-- The sum over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

private theorem foldl_add_mod {α : Type} (p : Nat) (f g : α → Nat)
    (hEq : ∀ x, f x % p = g x % p) :
    ∀ (xs : List α) (i1 i2 : Nat), i1 % p = i2 % p →
      (xs.foldl (fun acc x => acc + f x) i1) % p =
      (xs.foldl (fun acc x => acc + g x) i2) % p
  | [], i1, i2, hi => hi
  | x :: xs, i1, i2, hi => by
    simp only [List.foldl_cons]
    apply foldl_add_mod p f g hEq xs
    rw [Nat.add_mod, hi, hEq x, ← Nat.add_mod]

theorem finSum_congr_mod {n : Nat} (p : Nat) {f g : Fin n → Nat}
    (h : ∀ i : Fin n, f i % p = g i % p) :
    finSum f % p = finSum g % p :=
  foldl_add_mod p f g h (List.finRange n) 0 0 rfl

private theorem foldl_add_distrib {α : Type} (f g : α → Nat) :
    ∀ (xs : List α) (a b : Nat),
      xs.foldl (fun acc x => acc + (f x + g x)) (a + b) =
      xs.foldl (fun acc x => acc + f x) a + xs.foldl (fun acc x => acc + g x) b
  | [], a, b => rfl
  | x :: xs, a, b => by
    simp only [List.foldl_cons]
    have hRe : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
    rw [hRe]
    exact foldl_add_distrib f g xs (a + f x) (b + g x)

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  foldl_add_distrib f g (List.finRange n) 0 0

private theorem foldl_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + c * f x) (c * init) =
      c * xs.foldl (fun acc x => acc + f x) init
  | [], _ => rfl
  | x :: xs, init => by
    simp only [List.foldl_cons, ← Nat.mul_add]
    exact foldl_mul_left c f xs (init + f x)

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  simpa [finSum] using foldl_mul_left c f (List.finRange n) 0

theorem finSum_mul_right {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := funext fun i => Nat.mul_comm _ _
  rw [h1, finSum_mul_left, Nat.mul_comm]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => 0) = 0 := by
  have hAux : ∀ (xs : List (Fin n)) (a : Nat), xs.foldl (fun acc _ => acc + 0) a = a := by
    intro xs; induction xs with
    | nil => intro a; rfl
    | cons _ rest ih => intro a; simpa using ih a
  exact hAux (List.finRange n) 0

private theorem foldl_swap {α β : Type} (f : α → β → Nat) :
    ∀ (xs : List α) (ys : List β) (init : Nat),
      xs.foldl (fun acc x => acc + ys.foldl (fun acc2 y => acc2 + f x y) 0) init =
      ys.foldl (fun acc2 y => acc2 + xs.foldl (fun acc x => acc + f x y) 0) init
  | [], ys, init => by
    simp only [List.foldl_nil]
    have hZ : ∀ (zs : List β) (a : Nat), zs.foldl (fun acc _ => acc + 0) a = a := by
      intro zs; induction zs with
      | nil => intro a; rfl
      | cons _ r ih => intro a; simpa using ih a
    exact (hZ ys init).symm
  | x :: xs, ys, init => by
    simp only [List.foldl_cons]
    rw [foldl_swap f xs ys (init + ys.foldl (fun acc2 y => acc2 + f x y) 0)]
    rw [foldl_add_shift (fun y => xs.foldl (fun acc a => acc + f a y) 0) ys,
        foldl_add_shift (fun y => xs.foldl (fun acc a => acc + f a y) (0 + f x y)) ys]
    have hEq : ys.foldl (fun acc2 y => acc2 + xs.foldl (fun acc a => acc + f a y) (0 + f x y)) 0 =
        ys.foldl (fun acc2 y => acc2 + f x y) 0 +
        ys.foldl (fun acc2 y => acc2 + xs.foldl (fun acc a => acc + f a y) 0) 0 := by
      have hFun : (fun acc2 y => acc2 + xs.foldl (fun acc a => acc + f a y) (0 + f x y)) =
          (fun acc2 y => acc2 + (f x y + xs.foldl (fun acc a => acc + f a y) 0)) :=
        funext fun acc2 => funext fun y => by rw [Nat.zero_add, foldl_add_shift (fun a => f a y) xs (f x y)]
      rw [hFun]
      exact foldl_add_distrib (fun y => f x y) (fun y => xs.foldl (fun acc a => acc + f a y) 0) ys 0 0
    rw [hEq, Nat.add_assoc]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) :=
  foldl_swap f (List.finRange m) (List.finRange n) 0

/-- Matrix product modulo `p`. -/
def matMulMod {m k n : Nat} (p : Nat) (A : Fin m → Fin k → Nat) (B : Fin k → Fin n → Nat) :
    Fin m → Fin n → Nat :=
  fun i j => finSum (fun t => A i t * B t j) % p

/-- Matrix addition modulo `p`. -/
def matAddMod {m n : Nat} (p : Nat) (A B : Fin m → Fin n → Nat) : Fin m → Fin n → Nat :=
  fun i j => (A i j + B i j) % p

/-- `M ≡ L · R (mod p)` with inner dimension `k`. -/
def HasRankLe {m n : Nat} (p k : Nat) (M : Fin m → Fin n → Nat) : Prop :=
  ∃ (L : Fin m → Fin k → Nat) (R : Fin k → Fin n → Nat),
    ∀ i j, M i j % p = finSum (fun t => L i t * R t j) % p

/-- Multiplying on the right keeps a rank bound. -/
theorem hasRankLe_mul_right {m n q : Nat} {p k : Nat} {M : Fin m → Fin n → Nat}
    (hRk : HasRankLe p k M) (G : Fin n → Fin q → Nat) :
    HasRankLe p k (matMulMod p M G) := by
  rcases hRk with ⟨L, R, hFactor⟩
  refine ⟨L, fun t col => finSum (fun j => R t j * G j col) % p, ?_⟩
  intro i col
  dsimp only [matMulMod]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
  have hSub : finSum (fun j => M i j * G j col) % p =
      finSum (fun j => finSum (fun t => L i t * (R t j * G j col))) % p := by
    apply finSum_congr_mod p
    intro j
    rw [Nat.mul_mod, hFactor i j, ← Nat.mul_mod, ← finSum_mul_right]
    have hAssoc : (fun t => L i t * R t j * G j col) = (fun t => L i t * (R t j * G j col)) :=
      funext fun t => Nat.mul_assoc _ _ _
    rw [hAssoc]
  rw [hSub, finSum_comm]
  apply finSum_congr_mod p
  intro t
  rw [finSum_mul_left, Nat.mul_mod, Nat.mul_mod (L i t), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]

/-- Rank bounds add. -/
theorem hasRankLe_add {m n : Nat} {p k₁ k₂ : Nat} {A B : Fin m → Fin n → Nat}
    (hA : HasRankLe p k₁ A) (hB : HasRankLe p k₂ B) :
    HasRankLe p (k₁ + k₂) (matAddMod p A B) := by
  rcases hA with ⟨L₁, R₁, hF₁⟩
  rcases hB with ⟨L₂, R₂, hF₂⟩
  let L : Fin m → Fin (k₁ + k₂) → Nat := fun i t =>
    if h : t.val < k₁ then L₁ i ⟨t.val, h⟩ else L₂ i ⟨t.val - k₁, by omega⟩
  let R : Fin (k₁ + k₂) → Fin n → Nat := fun t j =>
    if h : t.val < k₁ then R₁ ⟨t.val, h⟩ j else R₂ ⟨t.val - k₁, by omega⟩ j
  have hSplitSum : ∀ (f : Fin (k₁ + k₂) → Nat),
      finSum f = finSum (fun t : Fin k₁ => f ⟨t.val, by omega⟩) +
                 finSum (fun t : Fin k₂ => f ⟨k₁ + t.val, by omega⟩) := by
    intro f
    have hRange : List.finRange (k₁ + k₂) =
        (List.finRange k₁).map (fun t : Fin k₁ => (⟨t.val, by omega⟩ : Fin (k₁ + k₂))) ++
        (List.finRange k₂).map (fun t : Fin k₂ => (⟨k₁ + t.val, by omega⟩ : Fin (k₁ + k₂))) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_finRange, List.getElem_append, List.length_map,
          List.length_finRange, List.getElem_map]
        split <;> ext <;> simp <;> omega
    unfold finSum
    rw [hRange, List.foldl_append, foldl_add_shift, List.foldl_map, List.foldl_map]
  refine ⟨L, R, ?_⟩
  intro i j
  dsimp only [matAddMod]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), Nat.add_mod, hF₁ i j, hF₂ i j, ← Nat.add_mod]
  rw [hSplitSum (fun t => L i t * R t j)]
  have hL1 : (fun t : Fin k₁ => L i ⟨t.val, by omega⟩ * R ⟨t.val, by omega⟩ j) =
      (fun t : Fin k₁ => L₁ i t * R₁ t j) := by
    funext t; dsimp only [L, R]; rw [dite_eq_left t.isLt, dite_eq_left t.isLt]
  have hL2 : (fun t : Fin k₂ => L i ⟨k₁ + t.val, by omega⟩ * R ⟨k₁ + t.val, by omega⟩ j) =
      (fun t : Fin k₂ => L₂ i t * R₂ t j) := by
    funext t; dsimp only [L, R]
    have hNot : ¬ (k₁ + t.val < k₁) := by omega
    rw [dite_eq_right hNot, dite_eq_right hNot]
    have hSub : (⟨k₁ + t.val - k₁, by omega⟩ : Fin k₂) = t := by ext; simp
    rw [hSub]
  rw [hL1, hL2]

private theorem finSum_indicator_single {n : Nat} (idx : Fin n) (val : Nat) :
    finSum (fun t : Fin n => if t = idx then val else 0) = val := by
  have hAux : ∀ (xs : List (Fin n)) (init : Nat),
      xs.Nodup →
      xs.foldl (fun acc t => acc + if t = idx then val else 0) init =
      init + if idx ∈ xs then val else 0 := by
    intro xs
    induction xs with
    | nil => intro init _; simp
    | cons x rest ih =>
      intro init hNd
      have hNdCons := List.nodup_cons.mp hNd
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (init + if x = idx then val else 0) hNdCons.2]
      by_cases hx : x = idx
      · subst hx
        have hNotIn : x ∉ rest := hNdCons.1
        simp [hNotIn]
      · have hNe : idx ≠ x := Ne.symm hx
        simp [hx, hNe]
  have hRes := hAux (List.finRange n) 0 (List.nodup_finRange n)
  simpa [finSum, List.mem_finRange] using hRes

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (by simp)
  | x :: rest, hNd, i, j, hi, hj, hEq => by
    rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdR⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hNotMem (hEq ▸ List.getElem_mem (by simp at hj; omega)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hNotMem (hEq.symm ▸ List.getElem_mem (by simp at hi; omega)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at hEq
        exact congrArg Nat.succ (nodup_getElem_inj hNdR (by simp at hi; omega) (by simp at hj; omega) hEq)

/-- A matrix whose nonzero columns are among `cols` has rank at most `cols.length`. -/
theorem hasRankLe_of_col_support {m n : Nat} (p : Nat) (E : Fin m → Fin n → Nat)
    (cols : List (Fin n)) (hNodup : cols.Nodup)
    (hSupp : ∀ i j, j ∉ cols → E i j % p = 0) :
    HasRankLe p cols.length E := by
  let L : Fin m → Fin cols.length → Nat := fun i t => E i cols[t]
  let R : Fin cols.length → Fin n → Nat := fun t j => if cols[t] = j then 1 else 0
  refine ⟨L, R, ?_⟩
  intro i j
  by_cases hMem : j ∈ cols
  · rcases List.getElem_of_mem hMem with ⟨idx, hIdx, rfl⟩
    have hEq : (fun t : Fin cols.length => L i t * R t cols[idx]) =
        (fun t : Fin cols.length => if t = ⟨idx, hIdx⟩ then E i cols[idx] else 0) := by
      funext t
      dsimp only [L, R]
      by_cases ht : t = ⟨idx, hIdx⟩
      · subst ht; simp
      · have hNeVal : cols[t] ≠ cols[idx] := by
          intro hColEq
          have hIdxEq := nodup_getElem_inj hNodup t.isLt hIdx hColEq
          exact ht (Fin.ext hIdxEq)
        rw [ite_eq_right ht, ite_eq_right hNeVal, Nat.mul_zero]
    rw [hEq, finSum_indicator_single ⟨idx, hIdx⟩ (E i cols[idx])]
  · have hZero : (fun t : Fin cols.length => L i t * R t j) = (fun _ => 0) := by
      funext t; dsimp only [L, R]
      have hNe : cols[t] ≠ j := fun hE => hMem (hE ▸ List.getElem_mem t.isLt)
      rw [ite_eq_right hNe, Nat.mul_zero]
    rw [hZero, finSum_zero, hSupp i j hMem, Nat.zero_mod]

/-! ### Independent rows are at most the rank -/

/-- An injective `Fin a → Fin b` gives `a ≤ b`. -/
private theorem fin_inj_le : ∀ {a b : Nat} (f : Fin a → Fin b), Function.Injective f → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, by omega⟩)
  | a + 1, b + 1, f, hInj => by
    let lastA : Fin (a + 1) := ⟨a, by omega⟩
    let lastB : Fin (b + 1) := ⟨b, by omega⟩
    -- Swap `f lastA` with `lastB` in `Fin (b + 1)` so `g lastA = lastB`:
    let swap (y : Fin (b + 1)) : Fin (b + 1) :=
      if y = f lastA then lastB else if y = lastB then f lastA else y
    have hSwapInvol : ∀ y, swap (swap y) = y := by
      intro y; dsimp only [swap]
      by_cases h1 : y = f lastA
      · subst h1
        by_cases hFL : f lastA = lastB
        · simp [hFL]
        · have hNe : lastB ≠ f lastA := Ne.symm hFL
          simp [hNe]
      · by_cases h2 : y = lastB
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hSwapInj : Function.Injective swap := by
      intro x y hxy
      have h := congrArg swap hxy
      rwa [hSwapInvol x, hSwapInvol y] at h
    let g : Fin a → Fin b := fun i =>
      let y := swap (f ⟨i.val, by omega⟩)
      have hNeLast : y ≠ lastB := by
        intro hEq
        have hLast : swap (f lastA) = lastB := by dsimp only [swap]; simp
        have hF : f ⟨i.val, by omega⟩ = f lastA := hSwapInj (hEq.trans hLast.symm)
        have hI : (⟨i.val, by omega⟩ : Fin (a + 1)) = lastA := hInj hF
        have hVal := congrArg Fin.val hI
        dsimp only [lastA] at hVal
        have hLt := i.isLt
        omega
      ⟨y.val, by have := y.isLt; have : y.val ≠ b := fun h => hNeLast (Fin.ext h); omega⟩
    have hGInj : Function.Injective g := by
      intro i j hij
      have hVal : (swap (f ⟨i.val, by omega⟩)).val = (swap (f ⟨j.val, by omega⟩)).val := by
        have hv := congrArg Fin.val hij; dsimp only [g] at hv; exact hv
      have hF : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := hSwapInj (Fin.ext hVal)
      have hIJ : (⟨i.val, by omega⟩ : Fin (a + 1)) = ⟨j.val, by omega⟩ := hInj hF
      have hNat : (⟨i.val, by omega⟩ : Fin (a + 1)).val = (⟨j.val, by omega⟩ : Fin (a + 1)).val :=
        congrArg Fin.val hIJ
      exact Fin.ext hNat
    exact Nat.succ_le_succ (fin_inj_le g hGInj)

/-- Base-`p` bijection `(Fin r → Fin p) → Fin (p ^ r)`. -/
private def vecToNat (p : Nat) : ∀ {r : Nat}, (Fin r → Fin p) → Nat
  | 0, _ => 0
  | r + 1, v => (v ⟨r, by omega⟩).val + p * vecToNat p (fun i : Fin r => v ⟨i.val, by omega⟩)

private theorem vecToNat_lt (p : Nat) : ∀ {r : Nat} (v : Fin r → Fin p), vecToNat p v < p ^ r
  | 0, _ => by simp [vecToNat]
  | r + 1, v => by
    have ih := vecToNat_lt p (fun i : Fin r => v ⟨i.val, by omega⟩)
    have hLast := (v ⟨r, by omega⟩).isLt
    dsimp only [vecToNat]
    rw [Nat.pow_succ']
    have hMul : p * vecToNat p (fun i : Fin r => v ⟨i.val, by omega⟩) + p ≤ p * p ^ r := by
      have h1 : vecToNat p (fun i : Fin r => v ⟨i.val, by omega⟩) + 1 ≤ p ^ r := by omega
      have h2 := Nat.mul_le_mul_left p h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact h2
    omega

private theorem vecToNat_inj (p : Nat) :
    ∀ {r : Nat} {u v : Fin r → Fin p}, vecToNat p u = vecToNat p v → u = v
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | r + 1, u, v, hEq => by
    dsimp only [vecToNat] at hEq
    have hu := (u ⟨r, by omega⟩).isLt
    have hv := (v ⟨r, by omega⟩).isLt
    have hHead : (u ⟨r, by omega⟩).val = (v ⟨r, by omega⟩).val := by
      have hMod := congrArg (· % p) hEq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hMod
      exact hMod
    have hTailEq : vecToNat p (fun i : Fin r => u ⟨i.val, by omega⟩) =
        vecToNat p (fun i : Fin r => v ⟨i.val, by omega⟩) := by
      have hMul : p * vecToNat p (fun i : Fin r => u ⟨i.val, by omega⟩) =
          p * vecToNat p (fun i : Fin r => v ⟨i.val, by omega⟩) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hMul
    have hTail := vecToNat_inj p hTailEq
    funext i
    by_cases hi : i.val < r
    · have hApp := congrFun hTail ⟨i.val, hi⟩
      exact hApp
    · have hiEq : i = ⟨r, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
      rw [hiEq]
      exact Fin.ext hHead

private def natToVec (p : Nat) (hp : 0 < p) : ∀ (r : Nat), Nat → (Fin r → Fin p)
  | 0, _ => fun i => Fin.elim0 i
  | r + 1, x => fun i =>
    if h : i.val < r then natToVec p hp r (x / p) ⟨i.val, h⟩
    else ⟨x % p, Nat.mod_lt x hp⟩

private theorem vecToNat_natToVec (p : Nat) (hp : 0 < p) :
    ∀ (r x : Nat), x < p ^ r → vecToNat p (natToVec p hp r x) = x
  | 0, x, hx => by simp at hx; simp [vecToNat, hx]
  | r + 1, x, hx => by
    dsimp only [vecToNat, natToVec]
    have hNot : ¬ (r < r) := by omega
    rw [dite_eq_right hNot]
    have hSub : (fun i : Fin r => if h : i.val < r then natToVec p hp r (x / p) ⟨i.val, h⟩
        else ⟨x % p, Nat.mod_lt x hp⟩) = natToVec p hp r (x / p) := by
      funext i; rw [dite_eq_left i.isLt]
    rw [hSub]
    have hDivLt : x / p < p ^ r := by
      rw [Nat.pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [vecToNat_natToVec p hp r (x / p) hDivLt]
    dsimp only []
    have hEd := Nat.div_add_mod x p
    omega

private theorem pow_le_pow_imp_le {p r k : Nat} (hp : 2 ≤ p) (h : p ^ r ≤ p ^ k) : r ≤ k := by
  by_cases hGt : k < r
  · have hStrict : p ^ k < p ^ r := by
      have hStep : ∀ d : Nat, p ^ k < p ^ (k + d + 1) := by
        intro d; induction d with
        | zero =>
          rw [Nat.add_zero, Nat.pow_succ]
          have hPos : 0 < p ^ k := Nat.pow_pos (by omega)
          have hMul : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
          omega
        | succ d ih =>
          rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, Nat.pow_succ]
          have hPos : 0 < p ^ (k + d + 1) := Nat.pow_pos (by omega)
          have hMul : p ^ (k + d + 1) * 1 ≤ p ^ (k + d + 1) * p := Nat.mul_le_mul_left _ (by omega)
          omega
      have hEq : r = k + (r - k - 1) + 1 := by omega
      rw [hEq]; exact hStep (r - k - 1)
    omega
  · omega

/-- Different coefficient vectors over `Fin r → Fin p` give different combinations of the `r` rows. -/
def RowsLinearlyIndependent {m n r : Nat} (p : Nat) (M : Fin m → Fin n → Nat)
    (rows : Fin r → Fin m) : Prop :=
  ∀ u v : Fin r → Fin p,
    (∀ j : Fin n, finSum (fun a => (u a).val * M (rows a) j) % p =
                  finSum (fun a => (v a).val * M (rows a) j) % p) →
    u = v

/-- Rows with a nonzero pivot each and zeros below it are linearly independent. -/
theorem echelon_rows_linearly_independent {m n r : Nat} {p : Nat} (hPrime : PrimeModSpec p)
    (M : Fin m → Fin n → Nat) (rows : Fin r → Fin m) (cols : Fin r → Fin n)
    (hPiv : ∀ a : Fin r, M (rows a) (cols a) % p ≠ 0)
    (hBelow : ∀ a b : Fin r, a.val < b.val → M (rows b) (cols a) % p = 0) :
    RowsLinearlyIndependent p M rows := by
  have hpPos : 0 < p := by have := hPrime.ge_two; omega
  intro u v hComb
  have hStrong : ∀ (a : Nat) (ha : a < r), u ⟨a, ha⟩ = v ⟨a, ha⟩ := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro ha
      have hCol := hComb (cols ⟨a, ha⟩)
      let prefixSum : Nat := finSum (fun b : Fin r =>
        if b.val < a then (u b).val * M (rows b) (cols ⟨a, ha⟩) else 0)
      have hClean : ∀ (w : Fin r → Fin p), (∀ b : Fin r, b.val < a → w b = u b) →
          finSum (fun b => (w b).val * M (rows b) (cols ⟨a, ha⟩)) % p =
          (prefixSum + (w ⟨a, ha⟩).val * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p := by
        intro w hw
        have hTermEq : ∀ b : Fin r,
            ((w b).val * M (rows b) (cols ⟨a, ha⟩)) % p =
            ((if b.val < a then (u b).val * M (rows b) (cols ⟨a, ha⟩) else 0) +
             (if b = ⟨a, ha⟩ then (w ⟨a, ha⟩).val * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩) else 0)) % p := by
          intro b
          by_cases hLt : b.val < a
          · have hNe : b ≠ ⟨a, ha⟩ := fun h => by have hv : b.val = a := congrArg Fin.val h; omega
            rw [ite_eq_left hLt, ite_eq_right hNe, Nat.add_zero, hw b hLt]
          · by_cases hEq : b = ⟨a, ha⟩
            · subst hEq
              rw [ite_eq_right hLt, ite_eq_left rfl, Nat.zero_add]
            · have hGt : (⟨a, ha⟩ : Fin r).val < b.val := by
                have hNeV : b.val ≠ a := fun h => hEq (Fin.ext h)
                change a < b.val
                omega
              have hBelowB : M (rows b) (cols ⟨a, ha⟩) % p = 0 := hBelow ⟨a, ha⟩ b hGt
              rw [ite_eq_right hLt, ite_eq_right hEq, Nat.add_zero, Nat.zero_mod,
                  Nat.mul_mod, hBelowB, Nat.mul_zero, Nat.zero_mod]
        rw [finSum_congr_mod p hTermEq, finSum_add, finSum_indicator_single ⟨a, ha⟩]
      have hU := hClean u (fun _ _ => rfl)
      have hV := hClean v (fun b hb => (ih b.val hb b.isLt).symm)
      rw [hU, hV] at hCol
      -- Cancel `prefixSum` modulo `p` and apply primality (`hPrime.integral`):
      have hCancel : ∀ x y : Nat, x < p → y < p →
          (prefixSum + x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p =
          (prefixSum + y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p → x = y := by
        intro x y hx hy hEqMod
        -- WLOG check `x ≤ y` vs `y ≤ x`:
        have hModEq : (x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p =
                      (y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p := by
          let pre := prefixSum % p
          let rx := (x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
          let ry := (y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
          have hPreLt : pre < p := Nat.mod_lt _ hpPos
          have hRxLt : rx < p := Nat.mod_lt _ hpPos
          have hRyLt : ry < p := Nat.mod_lt _ hpPos
          have hS : (pre + rx) % p = (pre + ry) % p := by
            dsimp only [pre, rx, ry]
            rw [← Nat.add_mod, ← Nat.add_mod]; exact hEqMod
          by_cases hx1 : pre + rx < p <;> by_cases hy1 : pre + ry < p
          · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hS; omega
          · rw [Nat.mod_eq_of_lt hx1, show pre + ry = (pre + ry - p) + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : pre + ry - p < p)] at hS; omega
          · rw [show pre + rx = (pre + rx - p) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : pre + rx - p < p), Nat.mod_eq_of_lt hy1] at hS; omega
          · rw [show pre + rx = (pre + rx - p) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : pre + rx - p < p),
                show pre + ry = (pre + ry - p) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : pre + ry - p < p)] at hS; omega
        by_cases hLe : x ≤ y
        · have hDiff : ((y - x) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p = 0 := by
            have hAdd : (x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩) +
                (y - x) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) =
                y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩) := by
              rw [← Nat.add_mul, show x + (y - x) = y by omega]
            let r1 := (x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
            let r2 := ((y - x) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
            have hr1 : r1 < p := Nat.mod_lt _ hpPos
            have hr2 : r2 < p := Nat.mod_lt _ hpPos
            have hS : (r1 + r2) % p = r1 := by
              dsimp only [r1, r2]; rw [← Nat.add_mod, hAdd, hModEq]
            by_cases hLt : r1 + r2 < p
            · rw [Nat.mod_eq_of_lt hLt] at hS; omega
            · rw [show r1 + r2 = (r1 + r2 - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : r1 + r2 - p < p)] at hS; omega
          rcases hPrime.integral (y - x) (M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) hDiff with hZ | hPivZ
          · rw [Nat.mod_eq_of_lt (by omega)] at hZ; omega
          · exact False.elim (hPiv ⟨a, ha⟩ hPivZ)
        · have hDiff : ((x - y) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p = 0 := by
            have hAdd : (y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩) +
                (x - y) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) =
                x * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩) := by
              rw [← Nat.add_mul, show y + (x - y) = x by omega]
            let r1 := (y * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
            let r2 := ((x - y) * M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) % p
            have hr1 : r1 < p := Nat.mod_lt _ hpPos
            have hr2 : r2 < p := Nat.mod_lt _ hpPos
            have hS : (r1 + r2) % p = r1 := by
              dsimp only [r1, r2]; rw [← Nat.add_mod, hAdd, hModEq]
            by_cases hLt : r1 + r2 < p
            · rw [Nat.mod_eq_of_lt hLt] at hS; omega
            · rw [show r1 + r2 = (r1 + r2 - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : r1 + r2 - p < p)] at hS; omega
          rcases hPrime.integral (x - y) (M (rows ⟨a, ha⟩) (cols ⟨a, ha⟩)) hDiff with hZ | hPivZ
          · rw [Nat.mod_eq_of_lt (by omega)] at hZ; omega
          · exact False.elim (hPiv ⟨a, ha⟩ hPivZ)
      exact Fin.ext (hCancel (u ⟨a, ha⟩).val (v ⟨a, ha⟩).val (u ⟨a, ha⟩).isLt (v ⟨a, ha⟩).isLt hCol)
  funext a
  exact hStrong a.val a.isLt

/-- `r` linearly independent rows of a matrix of rank at most `k` have `r ≤ k`, by counting
`p^r ≤ p^k`. -/
theorem echelon_pivots_le_factor_rank {m n r k p : Nat} (hPrime : PrimeModSpec p)
    (M : Fin m → Fin n → Nat) (rows : Fin r → Fin m)
    (hRank : HasRankLe p k M)
    (hIndep : RowsLinearlyIndependent p M rows) :
    r ≤ k := by
  have hpPos : 0 < p := by have := hPrime.ge_two; omega
  rcases hRank with ⟨L, R, hFactor⟩
  -- Map `u : Fin r → Fin p` into the `k`-dimensional coefficient space `Fin k → Fin p`:
  let g : (Fin r → Fin p) → (Fin k → Fin p) := fun u t =>
    ⟨finSum (fun a => (u a).val * L (rows a) t) % p, Nat.mod_lt _ hpPos⟩
  have hGInj : Function.Injective g := by
    intro u v hG
    apply hIndep u v
    intro j
    have hSide : ∀ w : Fin r → Fin p,
        finSum (fun a => (w a).val * M (rows a) j) % p =
        finSum (fun t => (g w t).val * R t j) % p := by
      intro w
      have h1 : finSum (fun a => (w a).val * M (rows a) j) % p =
          finSum (fun a => finSum (fun t => (w a).val * L (rows a) t * R t j)) % p := by
        apply finSum_congr_mod p
        intro a
        rw [Nat.mul_mod, hFactor (rows a) j, ← Nat.mul_mod, ← finSum_mul_left]
        have hA : (fun t => (w a).val * (L (rows a) t * R t j)) =
            (fun t => (w a).val * L (rows a) t * R t j) :=
          funext fun t => (Nat.mul_assoc _ _ _).symm
        rw [hA]
      rw [h1, finSum_comm]
      apply finSum_congr_mod p
      intro t
      dsimp only [g]
      rw [finSum_mul_right, Nat.mul_mod, Nat.mul_mod _ (R t j), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
    rw [hSide u, hSide v, hG]
  -- Transport injectivity to `Fin (p ^ r) → Fin (p ^ k)` via base-`p` encoding:
  let f : Fin (p ^ r) → Fin (p ^ k) := fun x =>
    ⟨vecToNat p (g (natToVec p hpPos r x.val)), vecToNat_lt p _⟩
  have hFInj : Function.Injective f := by
    intro x y hxy
    have hNat : vecToNat p (g (natToVec p hpPos r x.val)) =
        vecToNat p (g (natToVec p hpPos r y.val)) := congrArg Fin.val hxy
    have hVecEq : natToVec p hpPos r x.val = natToVec p hpPos r y.val :=
      hGInj (vecToNat_inj p hNat)
    have hBack := congrArg (vecToNat p) hVecEq
    rw [vecToNat_natToVec p hpPos r x.val x.isLt, vecToNat_natToVec p hpPos r y.val y.isLt] at hBack
    exact Fin.ext hBack
  exact pow_le_pow_imp_le hPrime.ge_two (fin_inj_le f hFInj)

/-! ### The projection and what it rejects -/

/-- The `16 × sub²` unfolding: row `4a + b`, column `c * sub + d`. -/
def unfoldFull (sub p : Nat) (W : Nat → Nat → Nat) : Fin 16 → Fin (sub * sub) → Nat :=
  fun i j => W ((i.val / 4) * sub + j.val / sub) ((i.val % 4) * sub + j.val % sub) % p

/-- The unfolding restricted to columns of parity `h`. -/
def unfoldHalf (sub p : Nat) (h : Fin 2) (W : Nat → Nat → Nat) : Fin 16 → Fin (sub * sub) → Nat :=
  fun i j => if j.val % 2 = h.val then unfoldFull sub p W i j else 0

/-- `U_h(W) · G mod p`. -/
def projHalf (sub p : Nat) (h : Fin 2) (W : Nat → Nat → Nat) (G : Fin (sub * sub) → Fin 16 → Nat) :
    Fin 16 → Fin 16 → Nat :=
  matMulMod p (unfoldHalf sub p h W) G

/-- `U(W) · G mod p`. -/
def projFull (sub p : Nat) (W : Nat → Nat → Nat) (G : Fin (sub * sub) → Fin 16 → Nat) :
    Fin 16 → Fin 16 → Nat :=
  matMulMod p (unfoldFull sub p W) G

theorem projFull_eq_add_halves (sub p : Nat) (W : Nat → Nat → Nat)
    (G : Fin (sub * sub) → Fin 16 → Nat) :
    projFull sub p W G = matAddMod p (projHalf sub p 0 W G) (projHalf sub p 1 W G) := by
  funext i col
  dsimp only [projFull, projHalf, matMulMod, matAddMod, unfoldHalf]
  rw [← Nat.add_mod, ← finSum_add]
  apply finSum_congr_mod p
  intro j
  by_cases hEv : j.val % 2 = 0
  · simp [hEv]
  · have hOdd : j.val % 2 = 1 := by omega
    simp [hOdd]

/-- Rust checks the halves only when each has room for the 16-column projection. -/
def supportedProjectionRank (sub full even odd : Nat) : Nat :=
  if sub * sub < 32 then full else min even odd

theorem supported_rank_at_tile_sizes (full even odd : Nat) :
    supportedProjectionRank (16 / 4) full even odd = full ∧
    supportedProjectionRank (128 / 4) full even odd = min even odd := by constructor <;> rfl

/-- The block `A_4 ⊗ B_sub`. -/
def kronBlock4 (sub : Nat) (A B : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun row col => A (row / sub) (col / sub) * B (row % sub) (col % sub)

/-- A Kronecker block `A_4 ⊗ B_sub` has projected rank at most 1, whole and in each half, for every `G`. -/
theorem kron_projection_rejects_pure_kronecker (sub p : Nat) (hSub : 0 < sub)
    (hPrime : PrimeModSpec p) (A B : Nat → Nat → Nat) (G : Fin (sub * sub) → Fin 16 → Nat) :
    HasRankLe p 1 (projFull sub p (kronBlock4 sub A B) G) ∧
    (∀ h : Fin 2, HasRankLe p 1 (projHalf sub p h (kronBlock4 sub A B) G)) ∧
    (∀ (rows : Fin 12 → Fin 16), ¬ RowsLinearlyIndependent p (projFull sub p (kronBlock4 sub A B) G) rows) := by
  have hUnfold : HasRankLe p 1 (unfoldFull sub p (kronBlock4 sub A B)) := by
    refine ⟨fun i _ => A (i.val / 4) (i.val % 4), fun _ j => B (j.val / sub) (j.val % sub), ?_⟩
    intro i j
    have hDivR : ((i.val / 4) * sub + j.val / sub) / sub = i.val / 4 := by
      have hjLt : j.val / sub < sub := Nat.div_lt_of_lt_mul j.isLt
      rw [Nat.mul_comm, Nat.mul_add_div hSub, Nat.div_eq_of_lt hjLt, Nat.add_zero]
    have hModR : ((i.val / 4) * sub + j.val / sub) % sub = j.val / sub := by
      have hjLt : j.val / sub < sub := Nat.div_lt_of_lt_mul j.isLt
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjLt]
    have hDivC : ((i.val % 4) * sub + j.val % sub) / sub = i.val % 4 := by
      have hjLt : j.val % sub < sub := Nat.mod_lt _ hSub
      rw [Nat.mul_comm, Nat.mul_add_div hSub, Nat.div_eq_of_lt hjLt, Nat.add_zero]
    have hModC : ((i.val % 4) * sub + j.val % sub) % sub = j.val % sub := by
      have hjLt : j.val % sub < sub := Nat.mod_lt _ hSub
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjLt]
    dsimp only [unfoldFull, kronBlock4, finSum]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
      List.foldl_nil, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p),
      hDivR, hModR, hDivC, hModC]
  have hHalf : ∀ h : Fin 2, HasRankLe p 1 (unfoldHalf sub p h (kronBlock4 sub A B)) := by
    intro h
    rcases hUnfold with ⟨L, R, hF⟩
    refine ⟨L, fun t j => if j.val % 2 = h.val then R t j else 0, ?_⟩
    intro i j
    dsimp only [unfoldHalf]
    by_cases hP : j.val % 2 = h.val
    · simp only [hP, ↓reduceIte]; exact hF i j
    · simp only [hP, ↓reduceIte, Nat.zero_mod, Nat.mul_zero, finSum_zero]
  have hProjFull := hasRankLe_mul_right hUnfold G
  refine ⟨hProjFull, fun h => hasRankLe_mul_right (hHalf h) G, ?_⟩
  intro rows hInd
  have hLe := echelon_pivots_le_factor_rank hPrime _ rows hProjFull hInd
  omega

/-- The block `A_2 ⊗ B_{2 sub}`. -/
def kronBlock2 (sub : Nat) (A B : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun row col => A (row / (2 * sub)) (col / (2 * sub)) * B (row % (2 * sub)) (col % (2 * sub))

/-- A Kronecker block `A_2 ⊗ B_{2 sub}` has projected rank at most 4, for every `G`. -/
theorem kron_projection_rejects_kron_2x64 (sub p : Nat) (hSub : 0 < sub)
    (hPrime : PrimeModSpec p) (A B : Nat → Nat → Nat) (G : Fin (sub * sub) → Fin 16 → Nat) :
    HasRankLe p 4 (projFull sub p (kronBlock2 sub A B) G) ∧
    (∀ (rows : Fin 12 → Fin 16), ¬ RowsLinearlyIndependent p (projFull sub p (kronBlock2 sub A B) G) rows) := by
  have hUnfold : HasRankLe p 4 (unfoldFull sub p (kronBlock2 sub A B)) := by
    let L : Fin 16 → Fin 4 → Nat := fun i t =>
      if (i.val / 4) % 2 = t.val / 2 ∧ (i.val % 4) % 2 = t.val % 2 then
        A ((i.val / 4) / 2) ((i.val % 4) / 2)
      else 0
    let R : Fin 4 → Fin (sub * sub) → Nat := fun t j =>
      B ((t.val / 2) * sub + j.val / sub) ((t.val % 2) * sub + j.val % sub)
    refine ⟨L, R, ?_⟩
    intro i j
    have h2Sub : 0 < 2 * sub := by omega
    have hjDivLt : j.val / sub < sub := Nat.div_lt_of_lt_mul j.isLt
    have hjModLt : j.val % sub < sub := Nat.mod_lt _ hSub
    let a := i.val / 4
    let b := i.val % 4
    have haLt : a < 4 := by have := i.isLt; omega
    have hbLt : b < 4 := by omega
    have hRowDecomp : a * sub + j.val / sub = (a / 2) * (2 * sub) + ((a % 2) * sub + j.val / sub) := by
      have h1 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have h2 : a * sub = (a / 2) * (2 * sub) + (a % 2) * sub := by
        calc a * sub = (2 * (a / 2) + a % 2) * sub := by rw [← h1]
          _ = 2 * (a / 2) * sub + (a % 2) * sub := Nat.add_mul ..
          _ = (a / 2) * (2 * sub) + (a % 2) * sub := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    have hRowRemLt : (a % 2) * sub + j.val / sub < 2 * sub := by
      have : a % 2 ≤ 1 := by omega
      have : (a % 2) * sub ≤ 1 * sub := Nat.mul_le_mul_right sub this
      omega
    have hColDecomp : b * sub + j.val % sub = (b / 2) * (2 * sub) + ((b % 2) * sub + j.val % sub) := by
      have h1 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have h2 : b * sub = (b / 2) * (2 * sub) + (b % 2) * sub := by
        calc b * sub = (2 * (b / 2) + b % 2) * sub := by rw [← h1]
          _ = 2 * (b / 2) * sub + (b % 2) * sub := Nat.add_mul ..
          _ = (b / 2) * (2 * sub) + (b % 2) * sub := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    have hColRemLt : (b % 2) * sub + j.val % sub < 2 * sub := by
      have : b % 2 ≤ 1 := by omega
      have : (b % 2) * sub ≤ 1 * sub := Nat.mul_le_mul_right sub this
      omega
    have hDivR : (a * sub + j.val / sub) / (2 * sub) = a / 2 := by
      rw [hRowDecomp, Nat.mul_comm (a / 2), Nat.mul_add_div h2Sub, Nat.div_eq_of_lt hRowRemLt, Nat.add_zero]
    have hModR : (a * sub + j.val / sub) % (2 * sub) = (a % 2) * sub + j.val / sub := by
      rw [hRowDecomp, Nat.mul_comm (a / 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hRowRemLt]
    have hDivC : (b * sub + j.val % sub) / (2 * sub) = b / 2 := by
      rw [hColDecomp, Nat.mul_comm (b / 2), Nat.mul_add_div h2Sub, Nat.div_eq_of_lt hColRemLt, Nat.add_zero]
    have hModC : (b * sub + j.val % sub) % (2 * sub) = (b % 2) * sub + j.val % sub := by
      rw [hColDecomp, Nat.mul_comm (b / 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hColRemLt]
    let t0 : Fin 4 := ⟨2 * (a % 2) + (b % 2), by omega⟩
    have hSingle : (fun t : Fin 4 => L i t * R t j) =
        (fun t : Fin 4 => if t = t0 then A (a / 2) (b / 2) *
          B ((a % 2) * sub + j.val / sub) ((b % 2) * sub + j.val % sub) else 0) := by
      funext t
      dsimp only [L, R]
      by_cases ht : t = t0
      · subst ht
        have hC1 : t0.val / 2 = a % 2 := by dsimp only [t0]; omega
        have hC2 : t0.val % 2 = b % 2 := by dsimp only [t0]; omega
        rw [ite_eq_left rfl, hC1, hC2]
        have hCond : i.val / 4 % 2 = a % 2 ∧ i.val % 4 % 2 = b % 2 := ⟨rfl, rfl⟩
        rw [ite_eq_left hCond]
      · have hNotC : ¬ (i.val / 4 % 2 = t.val / 2 ∧ i.val % 4 % 2 = t.val % 2) := by
          rintro ⟨h1, h2⟩
          apply ht; ext; dsimp only [t0, a, b] at h1 h2 ⊢; omega
        rw [ite_eq_right ht, ite_eq_right hNotC, Nat.zero_mul]
    rw [hSingle, finSum_indicator_single t0]
    dsimp only [unfoldFull, kronBlock2]
    change (A ((a * sub + j.val / sub) / (2 * sub)) ((b * sub + j.val % sub) / (2 * sub)) *
      B ((a * sub + j.val / sub) % (2 * sub)) ((b * sub + j.val % sub) % (2 * sub))) % p % p = _
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), hDivR, hModR, hDivC, hModC]
  have hProj := hasRankLe_mul_right hUnfold G
  refine ⟨hProj, ?_⟩
  intro rows hInd
  have hLe := echelon_pivots_le_factor_rank hPrime _ rows hProj hInd
  omega

/-- A Kronecker block plus an edit `E` whose nonzero unfolding columns are among `s` columns: for every
`G`, one half has rank at most `1 + s / 2`, since one parity holds at most half of the edited columns.
That is at most 7 for `s ≤ 13` and at most 11 for `s ≤ 21`, so 12 independent rows do not exist. -/
theorem kron_projection_rejects_rank1_plus_sparse_edits (sub p s : Nat) (hSub : 0 < sub)
    (hPrime : PrimeModSpec p)
    (A B E : Nat → Nat → Nat)
    (editCols : List (Fin (sub * sub))) (hNodup : editCols.Nodup) (hSize : editCols.length ≤ s)
    (hSupp : ∀ (i : Fin 16) (j : Fin (sub * sub)), j ∉ editCols → unfoldFull sub p E i j % p = 0)
    (G : Fin (sub * sub) → Fin 16 → Nat) :
    let W := fun row col => (kronBlock4 sub A B row col + E row col) % p
    (∃ h : Fin 2, HasRankLe p (1 + s / 2) (projHalf sub p h W G)) ∧
    (s ≤ 21 → ∃ h : Fin 2, ∀ rows : Fin 12 → Fin 16,
      ¬ RowsLinearlyIndependent p (projHalf sub p h W G) rows) := by
  intro W
  -- Partition `editCols` into even and odd disjoint halves:
  let evenCols := editCols.filter (fun j => decide (j.val % 2 = 0))
  let oddCols  := editCols.filter (fun j => decide (j.val % 2 = 1))
  have hPartSum : evenCols.length + oddCols.length = editCols.length := by
    have hAux : ∀ xs : List (Fin (sub * sub)),
        (xs.filter (fun j => decide (j.val % 2 = 0))).length +
        (xs.filter (fun j => decide (j.val % 2 = 1))).length = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih =>
        by_cases hEv : x.val % 2 = 0
        · simp [hEv]; omega
        · have hOdd : x.val % 2 = 1 := by omega
          simp [hOdd]; omega
    exact hAux editCols
  have hUnfoldAdd : ∀ h : Fin 2,
      unfoldHalf sub p h W =
      matAddMod p (unfoldHalf sub p h (kronBlock4 sub A B)) (unfoldHalf sub p h E) := by
    intro h; funext i j
    dsimp only [unfoldHalf, unfoldFull, matAddMod, W]
    by_cases hP : j.val % 2 = h.val
    · simp only [hP, ↓reduceIte, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), Nat.add_mod]
    · simp only [hP, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
  have hKronHalf : ∀ h : Fin 2, HasRankLe p 1 (unfoldHalf sub p h (kronBlock4 sub A B)) := by
    intro h
    -- Direct rank-1 witness on `unfoldHalf`:
    refine ⟨fun i _ => A (i.val / 4) (i.val % 4),
            fun _ j => if j.val % 2 = h.val then B (j.val / sub) (j.val % sub) else 0, ?_⟩
    intro i j
    dsimp only [unfoldHalf, unfoldFull, kronBlock4, finSum]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
      List.foldl_nil, Nat.zero_add]
    by_cases hP : j.val % 2 = h.val
    · simp only [hP, ↓reduceIte, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
      have hjDivLt : j.val / sub < sub := Nat.div_lt_of_lt_mul j.isLt
      have hjModLt : j.val % sub < sub := Nat.mod_lt _ hSub
      have hDR : ((i.val / 4) * sub + j.val / sub) / sub = i.val / 4 := by
        rw [Nat.mul_comm, Nat.mul_add_div hSub, Nat.div_eq_of_lt hjDivLt, Nat.add_zero]
      have hMR : ((i.val / 4) * sub + j.val / sub) % sub = j.val / sub := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjDivLt]
      have hDC : ((i.val % 4) * sub + j.val % sub) / sub = i.val % 4 := by
        rw [Nat.mul_comm, Nat.mul_add_div hSub, Nat.div_eq_of_lt hjModLt, Nat.add_zero]
      have hMC : ((i.val % 4) * sub + j.val % sub) % sub = j.val % sub := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjModLt]
      rw [hDR, hMR, hDC, hMC]
    · simp [hP]
  have hLift : ∀ {m n k₁ k₂ : Nat} {M : Fin m → Fin n → Nat},
      k₁ ≤ k₂ → HasRankLe p k₁ M → HasRankLe p k₂ M := by
    intro m n k₁ k₂ M hLe hRk
    rcases hRk with ⟨L, R, hF⟩
    refine ⟨fun i t => if h : t.val < k₁ then L i ⟨t.val, h⟩ else 0,
            fun t j => if h : t.val < k₁ then R ⟨t.val, h⟩ j else 0, ?_⟩
    intro i j
    rw [hF i j]
    have hEqLen : k₂ = k₁ + (k₂ - k₁) := by omega
    have hRange : List.finRange k₂ =
        (List.finRange k₁).map (fun t : Fin k₁ => (⟨t.val, by omega⟩ : Fin k₂)) ++
        (List.finRange (k₂ - k₁)).map (fun t : Fin (k₂ - k₁) => (⟨k₁ + t.val, by omega⟩ : Fin k₂)) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.getElem_finRange, List.getElem_append, List.length_map,
          List.length_finRange, List.getElem_map]
        split <;> ext <;> simp <;> omega
    unfold finSum
    rw [hRange, List.foldl_append, List.foldl_map, List.foldl_map]
    rw [foldl_add_shift (fun y : Fin (k₂ - k₁) =>
        (if h : (⟨k₁ + y.val, by omega⟩ : Fin k₂).val < k₁ then L i ⟨(⟨k₁ + y.val, by omega⟩ : Fin k₂).val, h⟩ else 0) *
        (if h : (⟨k₁ + y.val, by omega⟩ : Fin k₂).val < k₁ then R ⟨(⟨k₁ + y.val, by omega⟩ : Fin k₂).val, h⟩ j else 0))
      (List.finRange (k₂ - k₁))]
    have hPart1 : (List.finRange k₁).foldl (fun acc x =>
        acc + (if h : x.val < k₁ then L i ⟨x.val, h⟩ else 0) *
              (if h : x.val < k₁ then R ⟨x.val, h⟩ j else 0)) 0 =
        (List.finRange k₁).foldl (fun acc t => acc + L i t * R t j) 0 := by
      have hFun : (fun acc (x : Fin k₁) =>
          acc + (if h : x.val < k₁ then L i ⟨x.val, h⟩ else 0) *
                (if h : x.val < k₁ then R ⟨x.val, h⟩ j else 0)) =
          (fun acc (t : Fin k₁) => acc + L i t * R t j) := by
        funext acc t; rw [dite_eq_left t.isLt, dite_eq_left t.isLt]
      rw [hFun]
    have hPart2 : (List.finRange (k₂ - k₁)).foldl (fun acc (x : Fin (k₂ - k₁)) =>
        acc + (if h : k₁ + x.val < k₁ then L i ⟨k₁ + x.val, h⟩ else 0) *
              (if h : k₁ + x.val < k₁ then R ⟨k₁ + x.val, h⟩ j else 0)) 0 = 0 := by
      have hFun : (fun acc (x : Fin (k₂ - k₁)) =>
          acc + (if h : k₁ + x.val < k₁ then L i ⟨k₁ + x.val, h⟩ else 0) *
                (if h : k₁ + x.val < k₁ then R ⟨k₁ + x.val, h⟩ j else 0)) =
          (fun acc (_ : Fin (k₂ - k₁)) => acc + 0) := by
        funext acc x; have hNot : ¬ (k₁ + x.val < k₁) := by omega
        rw [dite_eq_right hNot, dite_eq_right hNot, Nat.mul_zero]
      rw [hFun]
      exact finSum_zero
    have hFold1 : (List.finRange k₁).foldl (fun acc (x : Fin k₁) =>
        acc + (if h : (⟨x.val, by omega⟩ : Fin k₂).val < k₁ then L i ⟨(⟨x.val, by omega⟩ : Fin k₂).val, h⟩ else 0) *
              (if h : (⟨x.val, by omega⟩ : Fin k₂).val < k₁ then R ⟨(⟨x.val, by omega⟩ : Fin k₂).val, h⟩ j else 0)) 0 =
        (List.finRange k₁).foldl (fun acc t => acc + L i t * R t j) 0 := hPart1
    have hFold2 : (List.finRange (k₂ - k₁)).foldl (fun acc (x : Fin (k₂ - k₁)) =>
        acc + (if h : (⟨k₁ + x.val, by omega⟩ : Fin k₂).val < k₁ then L i ⟨(⟨k₁ + x.val, by omega⟩ : Fin k₂).val, h⟩ else 0) *
              (if h : (⟨k₁ + x.val, by omega⟩ : Fin k₂).val < k₁ then R ⟨(⟨k₁ + x.val, by omega⟩ : Fin k₂).val, h⟩ j else 0)) 0 = 0 := hPart2
    dsimp only []
    rw [hFold1, hFold2, Nat.add_zero]
  have hMain : ∃ h : Fin 2, HasRankLe p (1 + s / 2) (projHalf sub p h W G) := by
    by_cases hEvSmall : evenCols.length ≤ oddCols.length
    · have hEvLe : evenCols.length ≤ s / 2 := by omega
      have hErr : HasRankLe p evenCols.length (unfoldHalf sub p 0 E) := by
        apply hasRankLe_of_col_support p _ evenCols (hNodup.filter _)
        intro i j hNotIn
        dsimp only [unfoldHalf]
        by_cases hP : j.val % 2 = (0 : Fin 2).val
        · rw [ite_eq_left hP]
          have hP0 : j.val % 2 = 0 := hP
          have hNotOrig : j ∉ editCols := fun hIn => hNotIn (List.mem_filter.mpr ⟨hIn, by simp [hP0]⟩)
          exact hSupp i j hNotOrig
        · rw [ite_eq_right hP, Nat.zero_mod]
      have hComb := hasRankLe_add (hKronHalf 0) hErr
      rw [← hUnfoldAdd 0] at hComb
      exact ⟨0, hasRankLe_mul_right (hLift (by omega) hComb) G⟩
    · have hOddLe : oddCols.length ≤ s / 2 := by omega
      have hErr : HasRankLe p oddCols.length (unfoldHalf sub p 1 E) := by
        apply hasRankLe_of_col_support p _ oddCols (hNodup.filter _)
        intro i j hNotIn
        dsimp only [unfoldHalf]
        by_cases hP : j.val % 2 = (1 : Fin 2).val
        · rw [ite_eq_left hP]
          have hP1 : j.val % 2 = 1 := hP
          have hNotOrig : j ∉ editCols := fun hIn => hNotIn (List.mem_filter.mpr ⟨hIn, by simp [hP1]⟩)
          exact hSupp i j hNotOrig
        · rw [ite_eq_right hP, Nat.zero_mod]
      have hComb := hasRankLe_add (hKronHalf 1) hErr
      rw [← hUnfoldAdd 1] at hComb
      exact ⟨1, hasRankLe_mul_right (hLift (by omega) hComb) G⟩
  refine ⟨hMain, ?_⟩
  intro hs21
  rcases hMain with ⟨h, hRk⟩
  refine ⟨h, fun rows hInd => ?_⟩
  have hLe := echelon_pivots_le_factor_rank hPrime _ rows hRk hInd
  omega

/-- The replaced check's unfolding, which reads only `c, d < 4`. -/
def legacyCornerUnfold (sub p : Nat) (W : Nat → Nat → Nat) : Fin 16 → Fin 16 → Nat :=
  fun i k => W ((i.val / 4) * sub + k.val / 4) ((i.val % 4) * sub + k.val % 4) % p

/-- Twelve edits in the corner gave the replaced check twelve independent rows on a zero Kronecker
block. Under the projection one half of the same block has rank at most 7 for every `G`. An entry with
`c ≥ 4` or `d ≥ 4` did not enter the replaced check at all. -/
theorem corner_4x4_bypass_closed_by_kron_projection (p : Nat) (hPrime : PrimeModSpec p)
    (G : Fin (32 * 32) → Fin 16 → Nat) :
    let E : Nat → Nat → Nat := fun row col =>
      let a := row / 32; let c := row % 32
      let b := col / 32; let d := col % 32
      if a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧ 4 * a + b = 4 * c + d ∧ 4 * a + b < 12 then 1 else 0
    let W := fun row col => (kronBlock4 32 (fun _ _ => 0) (fun _ _ => 0) row col + E row col) % p
    -- (1) Legacy corner unfolding has 12 linearly independent echelon rows (bypasses old `≥ 12` check!):
    RowsLinearlyIndependent p (legacyCornerUnfold 32 p W) (fun k : Fin 12 => ⟨k.val, by omega⟩) ∧
    -- (2) New `dark-pouw/kron-projection/v1` forces at least one disjoint half to rank ≤ 7 < 12:
    (∃ h : Fin 2, HasRankLe p 7 (projHalf 32 p h W G) ∧
      ∀ rows : Fin 12 → Fin 16, ¬ RowsLinearlyIndependent p (projHalf 32 p h W G) rows) ∧
    -- (3) Legacy corner check is 100% blind to any mutation outside `c < 4 ∧ d < 4`:
    (∀ W' : Nat → Nat → Nat,
      (∀ a b c d, a < 4 → b < 4 → c < 4 → d < 4 → W' (a * 32 + c) (b * 32 + d) = W (a * 32 + c) (b * 32 + d)) →
      legacyCornerUnfold 32 p W' = legacyCornerUnfold 32 p W) := by
  intro E W
  have hp2 : 2 ≤ p := hPrime.ge_two
  have h1ModP : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hWCorner : ∀ i k : Fin 16, legacyCornerUnfold 32 p W i k % p =
      if i = k ∧ i.val < 12 then 1 else 0 := by
    intro i k
    dsimp only [legacyCornerUnfold, W, kronBlock4, E]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
    have ha : i.val / 4 < 4 := by have := i.isLt; omega
    have hb : i.val % 4 < 4 := by omega
    have hc : k.val / 4 < 4 := by have := k.isLt; omega
    have hd : k.val % 4 < 4 := by omega
    have hDR : ((i.val / 4) * 32 + k.val / 4) / 32 = i.val / 4 := by omega
    have hMR : ((i.val / 4) * 32 + k.val / 4) % 32 = k.val / 4 := by omega
    have hDC : ((i.val % 4) * 32 + k.val % 4) / 32 = i.val % 4 := by omega
    have hMC : ((i.val % 4) * 32 + k.val % 4) % 32 = k.val % 4 := by omega
    simp only [Nat.zero_mul, Nat.zero_add, hDR, hMR, hDC, hMC]
    have hIVal : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
    have hKVal : 4 * (k.val / 4) + k.val % 4 = k.val := by omega
    rw [hIVal, hKVal]
    by_cases hEq : i = k ∧ i.val < 12
    · have hCond : i.val / 4 < 4 ∧ i.val % 4 < 4 ∧ k.val / 4 < 4 ∧ k.val % 4 < 4 ∧
          i.val = k.val ∧ i.val < 12 := ⟨ha, hb, hc, hd, congrArg Fin.val hEq.1, hEq.2⟩
      rw [ite_eq_left hCond, ite_eq_left hEq, h1ModP]
    · have hNotC : ¬ (i.val / 4 < 4 ∧ i.val % 4 < 4 ∧ k.val / 4 < 4 ∧ k.val % 4 < 4 ∧
          i.val = k.val ∧ i.val < 12) := by
        rintro ⟨_, _, _, _, hV, hLt⟩; exact hEq ⟨Fin.ext hV, hLt⟩
      rw [ite_eq_right hNotC, ite_eq_right hEq, Nat.zero_mod]
  refine ⟨?_, ?_, ?_⟩
  · apply echelon_rows_linearly_independent hPrime _ (fun k : Fin 12 => ⟨k.val, by omega⟩)
      (fun k : Fin 12 => ⟨k.val, by omega⟩)
    · intro a; rw [hWCorner]; simp [a.isLt]
    · intro a b hLt; rw [hWCorner]
      have hNe : (⟨b.val, by omega⟩ : Fin 16) ≠ ⟨a.val, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [] at hv; omega
      simp [hNe]
  · let editCols : List (Fin (32 * 32)) :=
      (List.finRange 12).map (fun k : Fin 12 => ⟨(k.val / 4) * 32 + k.val % 4, by have := k.isLt; omega⟩)
    have hLen : editCols.length ≤ 12 := by simp [editCols]
    have hNodupMap : ∀ {α β : Type} (fn : α → β) (xs : List α),
        Function.Injective fn → xs.Nodup → (xs.map fn).Nodup := by
      intro α β fn xs hInj
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons x rest ih =>
        intro hNd
        rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdR⟩
        refine List.nodup_cons.mpr ⟨?_, ih hNdR⟩
        intro hMem
        rcases List.mem_map.mp hMem with ⟨y, hy, hyEq⟩
        exact hNotMem (hInj hyEq ▸ hy)
    have hNodup : editCols.Nodup := by
      apply hNodupMap _ (List.finRange 12) _ (List.nodup_finRange 12)
      intro x y hEq
      have hV := congrArg Fin.val hEq
      dsimp only [] at hV
      have hx := x.isLt; have hy := y.isLt
      exact Fin.ext (by omega)
    have hSupp : ∀ (i : Fin 16) (j : Fin (32 * 32)), j ∉ editCols → unfoldFull 32 p E i j % p = 0 := by
      intro i j hNotIn
      dsimp only [unfoldFull, E]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
      have hjLt := j.isLt
      have hDR : ((i.val / 4) * 32 + j.val / 32) / 32 = i.val / 4 := by omega
      have hMR : ((i.val / 4) * 32 + j.val / 32) % 32 = j.val / 32 := by omega
      have hDC : ((i.val % 4) * 32 + j.val % 32) / 32 = i.val % 4 := by omega
      have hMC : ((i.val % 4) * 32 + j.val % 32) % 32 = j.val % 32 := by omega
      rw [hDR, hMR, hDC, hMC]
      have hNotC : ¬ (i.val / 4 < 4 ∧ i.val % 4 < 4 ∧ j.val / 32 < 4 ∧ j.val % 32 < 4 ∧
          4 * (i.val / 4) + i.val % 4 = 4 * (j.val / 32) + j.val % 32 ∧
          4 * (i.val / 4) + i.val % 4 < 12) := by
        rintro ⟨_, _, hc, hd, hEq, hLt⟩
        apply hNotIn
        apply List.mem_map.mpr
        let k : Fin 12 := ⟨4 * (j.val / 32) + j.val % 32, by omega⟩
        refine ⟨k, List.mem_finRange k, ?_⟩
        ext; dsimp only [k]; omega
      rw [ite_eq_right hNotC, Nat.zero_mod]
    have hRej := kron_projection_rejects_rank1_plus_sparse_edits 32 p 12 (by decide) hPrime
      (fun _ _ => 0) (fun _ _ => 0) E editCols hNodup hLen hSupp G
    rcases hRej.1 with ⟨h, hRk7⟩
    refine ⟨h, hRk7, fun rows hInd => ?_⟩
    have hLe := echelon_pivots_le_factor_rank hPrime _ rows hRk7 hInd
    omega
  · intro W' hEqCorner
    funext i k
    dsimp only [legacyCornerUnfold]
    have hi := i.isLt; have hk := k.isLt
    rw [hEqCorner (i.val / 4) (i.val % 4) (k.val / 4) (k.val % 4) (by omega) (by omega) (by omega) (by omega)]

/-! ## 6. Moduli that need `i128` -/

namespace FutureI128Extension

def Q4 : Nat := 251 * 241 * 239 * 233
def Q6 : Nat := Q5 * 227

structure FutureColConfig where
  K : Nat
  Q : Nat
  deriving DecidableEq, Repr

def FutureColConfig.halfQ (c : FutureColConfig) : Nat := (c.Q - 1) / 2
def FutureColConfig.maxAbsInnerProd (c : FutureColConfig) : Nat := c.K * (c.halfQ * 128)

def futureI128Configs : List FutureColConfig :=
  [⟨5120, Q4⟩, ⟨5120, Q5⟩, ⟨17408, Q5⟩, ⟨34816, Q6⟩, ⟨17408, Q6⟩]

def i64MaxAbs  : Nat := 2 ^ 63 - 1
def i128MaxAbs : Nat := 2 ^ 127 - 1
def u128MaxVal : Nat := 2 ^ 128 - 1

/-- At modulus `Q6` and width 17408 or 34816 the worst-case sum exceeds `i64`; every listed
configuration stays below `2^69`. -/
theorem k34816_q6_exceeds_i64_requires_i128 :
    i64MaxAbs < (FutureColConfig.mk 17408 Q6).maxAbsInnerProd ∧
    i64MaxAbs < (FutureColConfig.mk 34816 Q6).maxAbsInnerProd ∧
    (FutureColConfig.mk 5120 Q5).maxAbsInnerProd < i64MaxAbs ∧
    (∀ c ∈ futureI128Configs,
      c.maxAbsInnerProd < 2 ^ 69 ∧
      c.maxAbsInnerProd ≤ i128MaxAbs ∧
      c.maxAbsInnerProd ≤ u128MaxVal) := by
  decide

end FutureI128Extension

/-! ## 7. Two mistakes that slash an honest worker -/

def unpackBlockTrit (blk : List UInt8) (e : Nat) : Int :=
  if e < 80 then
    tritInt (blk.getD (e % 16) 0) (ptq1PowerFin ⟨(e / 16) % 5, Nat.mod_lt _ (by decide)⟩)
  else if e < 120 then
    tritInt (blk.getD (16 + (e - 80) % 8) 0) (ptq1PowerFin ⟨((e - 80) / 8) % 5, Nat.mod_lt _ (by decide)⟩)
  else
    tritInt (blk.getD (24 + (e - 120) % 2) 0) (ptq1PowerFin ⟨((e - 120) / 2) % 5, Nat.mod_lt _ (by decide)⟩)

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

def colInnerProd : List Int → List Int → Int
  | bc :: bcs, w :: ws => bc * w + colInnerProd bcs ws
  | _, _ => 0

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

/-- Reading the scale byte 255 as 255 instead of -1 changes the recomputed cell. -/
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

def buggyUnboundColVerify (nodeHash : List UInt8 → List UInt8 → List UInt8)
    (leafHash : Nat → List UInt8) (root : List UInt8)
    (bcRow : List Int) (Q : Nat) (claimedY : Int)
    (openedCol : Nat) (openedGroups : List Ptq1ColGroup) (path : List (List UInt8)) : Bool :=
  if merkleFold nodeHash (leafHash openedCol) openedCol path = root then
    decide (claimedY ≠ (colInnerProd bcRow (decodePtq1Column openedGroups)).emod (Q : Int))
  else false

def boundColVerify (nodeHash : List UInt8 → List UInt8 → List UInt8)
    (leafHash : Nat → List UInt8) (root : List UInt8) (targetCol : Nat)
    (bcRow : List Int) (Q : Nat) (claimedY : Int)
    (openedCol : Nat) (openedGroups : List Ptq1ColGroup) (path : List (List UInt8)) : Bool :=
  if openedCol = targetCol ∧ merkleFold nodeHash (leafHash openedCol) openedCol path = root then
    decide (claimedY ≠ (colInnerProd bcRow (decodePtq1Column openedGroups)).emod (Q : Int))
  else false

/-- A court that does not compare the opened column with the disputed one accepts another column's valid
opening against an honest cell. -/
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
    rw [ite_eq_left hm1, hCol0, hCol1, colInnerProd_basis0, colInnerProd_basis0]
    decide
  · unfold boundColVerify
    have hNe : ¬ (1 = 0 ∧ merkleFold (fun l r => l ++ r) ([UInt8.ofNat 1]) 1 [[UInt8.ofNat 0]] =
        [UInt8.ofNat 0] ++ [UInt8.ofNat 1]) := by omega
    rw [ite_eq_right hNe]

/-! ## 8. The `Dispute58` court and the `Ed448` slasher -/

/-- The stream modulus `2^58 - 9·2^28 + 1`. -/
def Q_STREAM : Nat := (1 <<< 58) - (9 <<< 28) + 1

/-- `2^58 - Q_STREAM`. -/
def STREAM_Q_FOLD : Nat := (9 <<< 28) - 1

/-- `reduce_q58_u128`: two folds of `2^58` and one conditional subtraction. -/
def reduceQ58U128 (x : Nat) : Nat :=
  let B := 1 <<< 58
  let x1 := x / B
  let x0 := x % B
  let y := x1 * STREAM_Q_FOLD
  let y_hi := y / B
  let y_lo := y % B
  let t := y_hi * STREAM_Q_FOLD + y_lo + x0
  let t2 := (t / B) * STREAM_Q_FOLD + (t % B)
  if Q_STREAM ≤ t2 then t2 - Q_STREAM else t2

private theorem fold58_mod_q_stream (z : Nat) :
    ((z / (1 <<< 58)) * STREAM_Q_FOLD + z % (1 <<< 58)) % Q_STREAM = z % Q_STREAM := by
  let B := 1 <<< 58
  let q := z / B
  let r := z % B
  have hdiv : z = B * q + r := (Nat.div_add_mod z B).symm
  have hB : B * q + r = (q * STREAM_Q_FOLD + r) + Q_STREAM * q := by
    have hsplit : B = Q_STREAM + STREAM_Q_FOLD := by decide
    have hmul : B * q = Q_STREAM * q + q * STREAM_Q_FOLD := by
      rw [hsplit, Nat.add_mul, Nat.mul_comm STREAM_Q_FOLD q]
    omega
  change (q * STREAM_Q_FOLD + r) % Q_STREAM = z % Q_STREAM
  rw [hdiv, hB, Nat.add_mul_mod_self_left]

private theorem cond_sub_eq_mod {a q : Nat} (h : a < 2 * q) :
    (if q ≤ a then a - q else a) = a % q ∧ (if q ≤ a then a - q else a) < q := by
  by_cases hge : q ≤ a
  · rw [ite_eq_left hge]
    have hlt : a - q < q := by omega
    have hmod : a % q = a - q := by
      conv => lhs; rw [show a = (a - q) + q by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    exact ⟨hmod.symm, hlt⟩
  · rw [ite_eq_right hge]
    have hlt : a < q := by omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩

/-- Below `2^116`, which covers every product of two residues, the first fold's sum stays below `2^63`,
the second fold below `2 * Q_STREAM`, and the result is `x % Q_STREAM`. -/
theorem reduce_q58_u128_exact_no_overflow (x : Nat) (hx : x < 1 <<< 116) :
    let B := 1 <<< 58
    let x1 := x / B
    let x0 := x % B
    let y := x1 * STREAM_Q_FOLD
    let t := (y / B) * STREAM_Q_FOLD + (y % B) + x0
    let t2 := (t / B) * STREAM_Q_FOLD + (t % B)
    t < 1 <<< 63 ∧
    t2 < 2 * Q_STREAM ∧
    reduceQ58U128 x < Q_STREAM ∧
    reduceQ58U128 x = x % Q_STREAM := by
  intro B x1 x0 y t t2
  have hB_pos : 0 < (1 <<< 58) := by decide
  have hFold_pos : 0 < STREAM_Q_FOLD := by decide
  have hBB : (1 <<< 116) = (1 <<< 58) * (1 <<< 58) := by decide
  have hT_bound :
      (STREAM_Q_FOLD - 1) * STREAM_Q_FOLD + ((1 <<< 58) - 1) + ((1 <<< 58) - 1) < 1 <<< 63 := by
    decide
  have hT_div23 :
      (STREAM_Q_FOLD - 1) * STREAM_Q_FOLD + ((1 <<< 58) - 1) + ((1 <<< 58) - 1) < (1 <<< 58) * 23 := by
    decide
  have hT2_bound : 22 * STREAM_Q_FOLD + ((1 <<< 58) - 1) < 2 * Q_STREAM := by decide
  have hx_mul : x < B * B := Nat.lt_of_lt_of_eq hx hBB
  have hx1 : x1 < B := Nat.div_lt_of_lt_mul hx_mul
  have hx0 : x0 < B := Nat.mod_lt x hB_pos
  have hy_mul : y < B * STREAM_Q_FOLD := Nat.mul_lt_mul_of_pos_right hx1 hFold_pos
  have hy_hi : y / B < STREAM_Q_FOLD := Nat.div_lt_of_lt_mul hy_mul
  have hy_lo : y % B < B := Nat.mod_lt y hB_pos
  have ht_le : t ≤ (STREAM_Q_FOLD - 1) * STREAM_Q_FOLD + (B - 1) + (B - 1) :=
    Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right STREAM_Q_FOLD (Nat.le_sub_one_of_lt hy_hi))
                      (Nat.le_sub_one_of_lt hy_lo))
      (Nat.le_sub_one_of_lt hx0)
  have ht_lt : t < 1 <<< 63 := Nat.lt_of_le_of_lt ht_le hT_bound
  have ht_div_lt : t / B < 23 := Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt ht_le hT_div23)
  have ht_mod_lt : t % B < B := Nat.mod_lt t hB_pos
  have ht2_le : t2 ≤ 22 * STREAM_Q_FOLD + (B - 1) :=
    Nat.add_le_add
      (Nat.mul_le_mul_right STREAM_Q_FOLD (Nat.le_of_lt_succ ht_div_lt))
      (Nat.le_sub_one_of_lt ht_mod_lt)
  have ht2_lt : t2 < 2 * Q_STREAM := Nat.lt_of_le_of_lt ht2_le hT2_bound
  have hModT2 : t2 % Q_STREAM = x % Q_STREAM := calc
    t2 % Q_STREAM = t % Q_STREAM := fold58_mod_q_stream t
    _ = (((y / B) * STREAM_Q_FOLD + (y % B)) % Q_STREAM + x0 % Q_STREAM) % Q_STREAM :=
      Nat.add_mod _ x0 Q_STREAM
    _ = (y % Q_STREAM + x0 % Q_STREAM) % Q_STREAM := by rw [fold58_mod_q_stream y]
    _ = (y + x0) % Q_STREAM := (Nat.add_mod y x0 Q_STREAM).symm
    _ = x % Q_STREAM := fold58_mod_q_stream x
  have ht2_lt_exp : reduceQ58U128 x = t2 % Q_STREAM ∧ reduceQ58U128 x < Q_STREAM := by
    dsimp only [reduceQ58U128, t2, t, y, x1, x0, B] at ht2_lt ⊢
    exact cond_sub_eq_mod ht2_lt
  exact ⟨ht_lt, ht2_lt, ht2_lt_exp.2, ht2_lt_exp.1.trans hModT2⟩

/-- The verdict of a case. -/
inductive Dispute58Verdict where
  | slashWorker
  | exonerateWorker
  deriving DecidableEq, Repr

theorem q58Pos : 0 < Q_STREAM := by decide

private theorem dite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = a h := by
  split
  · rfl
  · next hnp => exact absurd h hnp

private theorem dite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = b h := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  split
  · rfl
  · next hnp => exact absurd h hnp

private theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ### Sums modulo `Q` -/

def zZero (Q : Nat) (hQ : 0 < Q) : Fin Q := ⟨0, hQ⟩

def zAdd (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + y.val) % Q, Nat.mod_lt _ hQ⟩

def zSub (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + Q - y.val) % Q, Nat.mod_lt _ hQ⟩

private theorem mod_add_sub_cancel_nat (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + b) % Q + Q - b) % Q = a := by
  by_cases hlt : a + b < Q
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : a + b + Q - b = a + Q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt2 : a + b - Q < Q := by omega
    have hmod : (a + b) % Q = a + b - Q := by
      have heq : a + b = (a + b - Q) + Q := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have h2 : a + b - Q + Q - b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel_nat (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + Q - b) % Q + b) % Q = a := by
  by_cases hle : b ≤ a
  · have hlt : a - b < Q := by omega
    have heq : a + Q - b = (a - b) + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : a - b + b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]
  · have hlt : a + Q - b < Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : a + Q - b + b = a + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem zAdd_sub_cancel (Q : Nat) (hQ : 0 < Q) (a h : Fin Q) :
    zSub Q hQ (zAdd Q hQ a h) a = h := by
  apply Fin.ext
  simp only [zAdd, zSub]
  rw [Nat.add_comm a.val h.val]
  exact mod_add_sub_cancel_nat Q h.val a.val h.isLt a.isLt

theorem zSub_eq_imp_add (Q : Nat) (hQ : 0 < Q) (b a h : Fin Q)
    (hsub : zSub Q hQ b a = h) :
    b = zAdd Q hQ a h := by
  apply Fin.ext
  have hval : (b.val + Q - a.val) % Q = h.val := congrArg Fin.val hsub
  simp only [zAdd, ← hval]
  rw [Nat.add_comm a.val _]
  exact (mod_sub_add_cancel_nat Q b.val a.val b.isLt a.isLt).symm

theorem zAdd_assoc (Q : Nat) (hQ : 0 < Q) (x y z : Fin Q) :
    zAdd Q hQ (zAdd Q hQ x y) z = zAdd Q hQ x (zAdd Q hQ y z) := by
  apply Fin.ext
  simp only [zAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem zAdd_zero_right (Q : Nat) (hQ : 0 < Q) (x : Fin Q) :
    zAdd Q hQ x (zZero Q hQ) = x := by
  apply Fin.ext
  simp [zAdd, zZero, Nat.mod_eq_of_lt x.isLt]

/-- Prefix sum `∑_{i=0}^{k-1} h_i (mod Q)`. -/
def prefixSumMod (Q : Nat) (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) : Nat → Fin Q
  | 0 => zZero Q hQ
  | k + 1 =>
    if hk : k < L then zAdd Q hQ (prefixSumMod Q hQ h k) (h ⟨k, hk⟩)
    else prefixSumMod Q hQ h k

/-- Full step sum `∑_{s=0}^{L-1} h_s (mod Q)`. -/
def totalSumMod (Q : Nat) (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) : Fin Q :=
  prefixSumMod Q hQ h L

/-! ### The two-round `(coarse, fine)` court

The worker claims `target` for a sum of `M * K` steps. It posts the running sum at each chunk
boundary; the challenger picks a chunk; the worker posts the running sum at each step of that chunk;
the challenger picks a step, and the court checks that one step. The challenger is any function of
what the worker posted. The court reads the step vector `h` at the picked index and nowhere else. -/

section TwoRound
variable {M K : Nat}

theorem chunk_index_lt (c : Fin M) (j : Fin K) : c.val * K + j.val < M * K := by
  have h : (c.val + 1) * K ≤ M * K := Nat.mul_le_mul_right K c.isLt
  rw [Nat.add_mul, Nat.one_mul] at h
  have := j.isLt
  omega

/-- The sum of the first `j` steps of chunk `c`. -/
def chunkSum (Q : Nat) (hQ : 0 < Q) (h : Fin (M * K) → Fin Q) (c : Fin M) : Nat → Fin Q :=
  prefixSumMod Q hQ fun j : Fin K => h ⟨c.val * K + j.val, chunk_index_lt c j⟩

theorem prefixSumMod_succ {Q : Nat} (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) {k : Nat} (hk : k < L) :
    prefixSumMod Q hQ h (k + 1) = zAdd Q hQ (prefixSumMod Q hQ h k) (h ⟨k, hk⟩) := by
  simp only [prefixSumMod, dite_pos hk]

theorem prefixSumMod_chunk {Q : Nat} (hQ : 0 < Q) (h : Fin (M * K) → Fin Q) (c : Fin M) :
    ∀ j ≤ K, prefixSumMod Q hQ h (c.val * K + j) =
      zAdd Q hQ (prefixSumMod Q hQ h (c.val * K)) (chunkSum Q hQ h c j)
  | 0, _ => (zAdd_zero_right Q hQ _).symm
  | j + 1, hj => by
    have hi := chunk_index_lt c ⟨j, hj⟩
    unfold chunkSum
    rw [← Nat.add_assoc, prefixSumMod_succ hQ h hi, prefixSumMod_succ hQ _ hj, ← zAdd_assoc]
    exact congrArg (zAdd Q hQ · _) (prefixSumMod_chunk hQ h c j (Nat.le_of_lt hj))

/-- The worker's first message: `M + 1` chunk boundaries, or silence. -/
inductive Dispute58Round1 (M : Nat) where
  | timeout
  | postCoarse (coarse : Fin (M + 1) → Fin Q_STREAM)

/-- The worker's second message: the `K + 1` running sums of one chunk, or silence. -/
inductive Dispute58Round2 (K : Nat) where
  | timeout
  | postFine (fine : Fin (K + 1) → Fin Q_STREAM)

/-- The challenger's two picks. `none` concedes the case. -/
structure Dispute58Challenger (M K : Nat) where
  chunk : (Fin (M + 1) → Fin Q_STREAM) → Option (Fin M)
  step : (Fin (M + 1) → Fin Q_STREAM) → Fin M → (Fin (K + 1) → Fin Q_STREAM) → Option (Fin K)

/-- The difference the worker's boundaries claim over chunk or step `i`. -/
def claimedStep {n : Nat} (v : Fin (n + 1) → Fin Q_STREAM) (i : Fin n) : Fin Q_STREAM :=
  zSub Q_STREAM q58Pos (v i.succ) (v i.castSucc)

/-- The court. -/
def adjudicateDispute58CoarseFine
    (h : Fin (M * K) → Fin Q_STREAM) (target : Fin Q_STREAM)
    (r1 : Dispute58Round1 M) (r2 : Fin M → Dispute58Round2 K) (C : Dispute58Challenger M K) :
    Dispute58Verdict :=
  match r1 with
  | .timeout => .slashWorker
  | .postCoarse coarse =>
    if coarse 0 = zZero Q_STREAM q58Pos ∧ coarse (Fin.last M) = target then
      match C.chunk coarse with
      | none => .exonerateWorker
      | some c =>
        match r2 c with
        | .timeout => .slashWorker
        | .postFine fine =>
          if fine 0 = coarse c.castSucc ∧ fine (Fin.last K) = coarse c.succ then
            match C.step coarse c fine with
            | none => .exonerateWorker
            | some j =>
              if claimedStep fine j = h ⟨c.val * K + j.val, chunk_index_lt c j⟩ then .exonerateWorker
              else .slashWorker
          else .slashWorker
    else .slashWorker

/-- The challenger that recomputes `h` and picks the first chunk, then the first step, whose claimed
difference is wrong. -/
def recomputingChallenger (h : Fin (M * K) → Fin Q_STREAM) : Dispute58Challenger M K where
  chunk coarse := (List.finRange M).find? fun c =>
    decide (claimedStep coarse c ≠ chunkSum Q_STREAM q58Pos h c K)
  step _ c fine := (List.finRange K).find? fun j =>
    decide (claimedStep fine j ≠ h ⟨c.val * K + j.val, chunk_index_lt c j⟩)

/-- Running sums that start at `a` and whose claimed differences are all `h`'s are `a` plus the
prefix sums of `h`. -/
theorem claimed_eq_prefix {n : Nat} (v : Fin (n + 1) → Fin Q_STREAM) (h : Fin n → Fin Q_STREAM)
    (hs : ∀ i, claimedStep v i = h i) :
    ∀ (k : Nat) (hk : k ≤ n), v ⟨k, Nat.lt_succ_of_le hk⟩ =
      zAdd Q_STREAM q58Pos (v 0) (prefixSumMod Q_STREAM q58Pos h k)
  | 0, _ => (zAdd_zero_right _ _ _).symm
  | k + 1, hk => by
    have h1 := zSub_eq_imp_add _ _ _ _ _ (hs ⟨k, hk⟩)
    have h2 : v ⟨k, Nat.lt_succ_of_lt hk⟩ = _ := claimed_eq_prefix v h hs k (Nat.le_of_lt hk)
    have h3 : v ⟨k + 1, Nat.succ_lt_succ hk⟩ =
        zAdd Q_STREAM q58Pos (v ⟨k, Nat.lt_succ_of_lt hk⟩) (h ⟨k, hk⟩) := h1
    rw [h3, h2, prefixSumMod_succ q58Pos h hk, zAdd_assoc]

/-- The prefix sums at chunk boundaries are the prefix sums of the chunk sums. -/
theorem prefixSumMod_chunks (h : Fin (M * K) → Fin Q_STREAM) :
    ∀ c ≤ M, prefixSumMod Q_STREAM q58Pos (fun c => chunkSum Q_STREAM q58Pos h c K) c =
      prefixSumMod Q_STREAM q58Pos h (c * K)
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | c + 1, hc => by
    rw [prefixSumMod_succ q58Pos _ hc, prefixSumMod_chunks h c (Nat.le_of_lt hc), Nat.add_mul,
      Nat.one_mul, prefixSumMod_chunk q58Pos h ⟨c, hc⟩ K (Nat.le_refl K)]

theorem zero_zAdd (x : Fin Q_STREAM) : zAdd Q_STREAM q58Pos (zZero Q_STREAM q58Pos) x = x := by
  apply Fin.ext
  simp [zAdd, zZero, Nat.mod_eq_of_lt x.isLt]

private theorem find_finRange_none_imp_all {n : Nat} (p : Fin n → Bool)
    (hnone : (List.finRange n).find? p = none) (x : Fin n) : p x = false := by
  cases hpx : p x with
  | false => rfl
  | true => exact False.elim ((List.find?_eq_none.mp hnone) x (List.mem_finRange x) hpx)

private theorem find_finRange_some_imp {n : Nat} (p : Fin n → Bool) {w : Fin n}
    (hsome : (List.finRange n).find? p = some w) : p w = true := by
  generalize List.finRange n = xs at hsome
  induction xs with
  | nil => cases hsome
  | cons a as ih =>
    simp only [List.find?_cons] at hsome
    cases hpa : p a
    · rw [hpa] at hsome; exact ih hsome
    · rw [hpa] at hsome; injection hsome with h; subst h; exact hpa

/-- **A false claim loses.** Against the challenger that recomputes the steps, a worker whose claim is
not the sum is slashed, whatever it posts and wherever it falls silent. -/
theorem dispute58_two_round_cheater_always_slashed
    (h : Fin (M * K) → Fin Q_STREAM) (target : Fin Q_STREAM)
    (hCheat : target ≠ totalSumMod Q_STREAM q58Pos h)
    (r1 : Dispute58Round1 M) (r2 : Fin M → Dispute58Round2 K) :
    adjudicateDispute58CoarseFine h target r1 r2 (recomputingChallenger h) = .slashWorker := by
  cases r1 with
  | timeout => rfl
  | postCoarse coarse =>
    simp only [adjudicateDispute58CoarseFine]
    split
    case isFalse => rfl
    case isTrue hB =>
    cases hc : (recomputingChallenger h).chunk coarse with
    | none =>
      exfalso
      have hAll : ∀ c, claimedStep coarse c = chunkSum Q_STREAM q58Pos h c K := fun c =>
        Decidable.byContradiction fun hne => by
          have := find_finRange_none_imp_all _ hc c
          simp [hne] at this
      have hEnd := claimed_eq_prefix coarse _ hAll M (Nat.le_refl M)
      rw [hB.1, zero_zAdd, prefixSumMod_chunks h M (Nat.le_refl M)] at hEnd
      exact hCheat (hB.2.symm.trans hEnd)
    | some c =>
      have hBad : claimedStep coarse c ≠ chunkSum Q_STREAM q58Pos h c K :=
        of_decide_eq_true (find_finRange_some_imp _ hc)
      dsimp only
      cases r2 c with
      | timeout => rfl
      | postFine fine =>
        dsimp only
        split
        case isFalse => rfl
        case isTrue hF =>
        cases hj : (recomputingChallenger h).step coarse c fine with
        | none =>
          exfalso
          have hAll : ∀ j : Fin K, claimedStep fine j = h ⟨c.val * K + j.val, chunk_index_lt c j⟩ :=
            fun j => Decidable.byContradiction fun hne => by
              have := find_finRange_none_imp_all _ hj j
              simp [hne] at this
          have hEnd := claimed_eq_prefix fine _ hAll K (Nat.le_refl K)
          apply hBad
          unfold claimedStep
          rw [← hF.1, ← hF.2]
          exact (congrArg (zSub Q_STREAM q58Pos · (fine 0)) hEnd).trans (zAdd_sub_cancel _ _ _ _)
        | some j =>
          have hStep : claimedStep fine j ≠ h ⟨c.val * K + j.val, chunk_index_lt c j⟩ :=
            of_decide_eq_true (find_finRange_some_imp _ hj)
          exact ite_eq_right hStep

/-- The chunk boundaries of the true running sum. -/
def honestDispute58Coarse (h : Fin (M * K) → Fin Q_STREAM) : Fin (M + 1) → Fin Q_STREAM :=
  fun c => prefixSumMod Q_STREAM q58Pos h (c.val * K)

/-- The true running sum inside chunk `c`. -/
def honestDispute58Fine (h : Fin (M * K) → Fin Q_STREAM) (c : Fin M) : Fin (K + 1) → Fin Q_STREAM :=
  fun j => prefixSumMod Q_STREAM q58Pos h (c.val * K + j.val)

/-- **A true claim survives every challenger.** A worker that claims the sum and answers with the true
running sums is exonerated whichever chunk and step the challenger picks. -/
theorem honest_worker_framing_immunity (h : Fin (M * K) → Fin Q_STREAM)
    (C : Dispute58Challenger M K) :
    adjudicateDispute58CoarseFine h (totalSumMod Q_STREAM q58Pos h)
      (.postCoarse (honestDispute58Coarse h)) (fun c => .postFine (honestDispute58Fine h c)) C =
      .exonerateWorker := by
  have hB : honestDispute58Coarse h 0 = zZero Q_STREAM q58Pos ∧
      honestDispute58Coarse h (Fin.last M) = totalSumMod Q_STREAM q58Pos h := by
    refine ⟨?_, rfl⟩
    simp [honestDispute58Coarse, prefixSumMod]
  simp only [adjudicateDispute58CoarseFine]
  rw [ite_eq_left hB]
  cases C.chunk (honestDispute58Coarse h) with
  | none => rfl
  | some c =>
    have hF : honestDispute58Fine h c 0 = honestDispute58Coarse h c.castSucc ∧
        honestDispute58Fine h c (Fin.last K) = honestDispute58Coarse h c.succ := by
      refine ⟨rfl, ?_⟩
      simp [honestDispute58Fine, honestDispute58Coarse, Nat.add_mul]
    dsimp only
    rw [ite_eq_left hF]
    cases C.step (honestDispute58Coarse h) c (honestDispute58Fine h c) with
    | none => rfl
    | some j =>
      refine ite_eq_left ?_
      have hs := prefixSumMod_succ q58Pos h (chunk_index_lt c j)
      show zSub Q_STREAM q58Pos (prefixSumMod Q_STREAM q58Pos h (c.val * K + j.val + 1))
        (prefixSumMod Q_STREAM q58Pos h (c.val * K + j.val)) = _
      rw [hs, zAdd_sub_cancel]

end TwoRound

/-- One leaf opening judged against the step value the case expects. An opening that does not reach
`root` changes nothing. -/
def adjudicateDispute58LeafStep {Leaf : Type}
    (leafHash : Leaf → Digest32) (nodeHash : Digest32 → Digest32 → Digest32)
    (stepVal : Leaf → Fin Q_STREAM)
    (root : Digest32) (idx depth : Nat) (expectedH : Fin Q_STREAM)
    (openedLeaf : Leaf) (path : List Digest32) : Dispute58Verdict :=
  if path.length = depth ∧ merkleFold nodeHash (leafHash openedLeaf) idx path = root then
    if stepVal openedLeaf = expectedH then .exonerateWorker else .slashWorker
  else
    .exonerateWorker

/-- An honest leaf's address: any opening there exonerates the worker, or `leafHash` collides on
`[openedLeaf, honestLeaf]`, or `nodeHash` collides among the digest pairs folded along the two
paths. -/
theorem leaf_step_exonerates_or_collision {Leaf : Type} [DecidableEq Leaf]
    (leafHash : Leaf → Digest32) (nodeHash : Digest32 → Digest32 → Digest32)
    (stepVal : Leaf → Fin Q_STREAM)
    (idx depth : Nat) (expectedH : Fin Q_STREAM) (honestLeaf openedLeaf : Leaf)
    (honestPath path : List Digest32)
    (hHonDepth : honestPath.length = depth)
    (hHonVal : stepVal honestLeaf = expectedH) :
    let root := merkleFold nodeHash (leafHash honestLeaf) idx honestPath
    adjudicateDispute58LeafStep leafHash nodeHash stepVal root idx depth expectedH openedLeaf path =
      .exonerateWorker ∨
    Dsig.CollisionIn leafHash [openedLeaf, honestLeaf] ∨
    Dsig.CollisionIn (fun p => nodeHash p.1 p.2)
      (merkleFoldNodeInputs nodeHash (leafHash openedLeaf) idx path ++
        merkleFoldNodeInputs nodeHash (leafHash honestLeaf) idx honestPath) := by
  intro root
  unfold adjudicateDispute58LeafStep
  by_cases hOpen : path.length = depth ∧ merkleFold nodeHash (leafHash openedLeaf) idx path = root
  · rw [ite_eq_left hOpen]
    rcases merkleFold_same_index_eq_or_collision nodeHash path honestPath
        (leafHash openedLeaf) (leafHash honestLeaf) idx
        (hOpen.1.trans hHonDepth.symm) hOpen.2 with hLeafDigestEq | hNodeColl
    · by_cases hLeafEq : openedLeaf = honestLeaf
      · subst hLeafEq
        rw [ite_eq_left hHonVal]; exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨openedLeaf, List.mem_cons_self,
          honestLeaf, List.mem_cons_of_mem _ List.mem_cons_self, hLeafEq, hLeafDigestEq⟩)
    · exact Or.inr (Or.inr hNodeColl)
  · rw [ite_eq_right hOpen]; exact Or.inl rfl

/-- `Ed448` `DRGSLSH1` fraud statement & two-purpose on-chain slasher (`ed448_slash.rs`). -/
structure ColFraudSlot where
  kind : UInt8
  epoch : UInt64
  sessionId : Digest32
  roundOrStep : UInt64
  accusedOperator : Digest32
  deriving DecidableEq

structure ColFraudStatement where
  slot : ColFraudSlot
  payloadDigest : Digest32
  deriving DecidableEq

structure ColEd448Scheme (PrivKey PubKey Sig : Type) where
  pubOf : PrivKey → PubKey
  sign : PrivKey → ColFraudStatement → Sig
  verify : PubKey → ColFraudStatement → Sig → Bool
  sign_correct : ∀ sk m, verify (pubOf sk) m (sign sk m) = true

def colNaiveSingleSigSlasher {PrivKey PubKey Sig : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (pk : PubKey) (pqRoot : Digest32) (stmt : ColFraudStatement) (sig : Sig) : Bool :=
  decide (deriveOpId pk pqRoot = stmt.slot.accusedOperator ∧ stmt.slot.kind ≠ 2) &&
  M.verify pk stmt sig

/-- Whether a `FraudKind` discriminant admits self-proving pair equivocation
    (`identity/crates/dregg-id/src/slash.rs::FraudKind::allows_equivocation`:
    `1 = Equivocation`, `2 = OffCodewordShare`, `3 = ForgedKingRoot`, `6 = CorruptStreamColumn`;
    per-reply RPC kinds `4, 5, 7` are excluded). -/
def colFraudKindAllowsEquivocation (k : UInt8) : Bool :=
  k == 1 || k == 2 || k == 3 || k == 6

inductive ColEd448Submission (Sig Witness : Type) where
  | equivocation (stmtA : ColFraudStatement) (sigA : Sig) (stmtB : ColFraudStatement) (sigB : Sig)
  | computationalFault (stmt : ColFraudStatement) (sig : Sig) (witness : Witness)

def colEd448SoundSlasher {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (pk : PubKey) (pqRoot : Digest32) : ColEd448Submission Sig Witness → Bool
  | .equivocation stmtA sigA stmtB sigB =>
      colFraudKindAllowsEquivocation stmtA.slot.kind &&
      decide (deriveOpId pk pqRoot = stmtA.slot.accusedOperator ∧
              stmtA.slot = stmtB.slot ∧ stmtA.payloadDigest ≠ stmtB.payloadDigest) &&
      M.verify pk stmtA sigA &&
      M.verify pk stmtB sigB
  | .computationalFault stmt sig witness =>
      decide (deriveOpId pk pqRoot = stmt.slot.accusedOperator) &&
      M.verify pk stmt sig &&
      verifyFaultWitness stmt.slot.kind stmt.payloadDigest witness

/-- A slasher that takes one signed statement as proof of fraud convicts an operator on any statement it
signed honestly. -/
theorem single_sig_fraud_statement_slashes_honest_floor {PrivKey PubKey Sig : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (sk : PrivKey) (pqRoot : Digest32) (honestStmt : ColFraudStatement)
    (hId : deriveOpId (M.pubOf sk) pqRoot = honestStmt.slot.accusedOperator)
    (hKind : honestStmt.slot.kind ≠ 2) :
    colNaiveSingleSigSlasher M deriveOpId (M.pubOf sk) pqRoot honestStmt (M.sign sk honestStmt) = true := by
  unfold colNaiveSingleSigSlasher
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨hId, hKind⟩, M.sign_correct sk honestStmt⟩

/-- The log never holds two payloads for one slot of a kind that admits equivocation (1, 2, 3, 6). The
per-reply kinds 4, 5 and 7 may repeat. -/
def ColSigningLogSlotDet (L : List ColFraudStatement) : Prop :=
  ∀ s₁ ∈ L, ∀ s₂ ∈ L,
    colFraudKindAllowsEquivocation s₁.slot.kind = true →
    s₁.slot = s₂.slot →
    s₁.payloadDigest = s₂.payloadDigest

/-- No logged statement admits a fault witness. -/
def ColSigningLogFaultFree {Witness : Type}
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (L : List ColFraudStatement) : Prop :=
  ∀ s ∈ L, ∀ w, verifyFaultWitness s.slot.kind s.payloadDigest w = false

/-- Every statement in `sub` whose signature verifies is in the log. This is about one submission; a
quantifier over all signatures would contradict `sign_correct` (see
`tooth_universal_unforgeable_premise_vacuous_on_real_key`). -/
def ColSubmissionNoOffLogForgery {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig) (pk : PubKey)
    (L : List ColFraudStatement) : ColEd448Submission Sig Witness → Prop
  | .equivocation stmtA sigA stmtB sigB =>
      (M.verify pk stmtA sigA = true → stmtA ∈ L) ∧
      (M.verify pk stmtB sigB = true → stmtB ∈ L)
  | .computationalFault stmt sig _ =>
      M.verify pk stmt sig = true → stmt ∈ L

/-- What an accepted submission shows. -/
inductive ColEd448SlashBreak (Sig Witness : Type) where
  | forgery (stmt : ColFraudStatement) (sig : Sig)
  | loggedEquivocation (stmtA : ColFraudStatement) (stmtB : ColFraudStatement)
  | loggedFault (stmt : ColFraudStatement) (witness : Witness)

/-- Reads the break off a submission and the log. -/
def extractColEd448SlashBreak {Sig Witness : Type}
    (L : List ColFraudStatement) : ColEd448Submission Sig Witness → ColEd448SlashBreak Sig Witness
  | .equivocation stmtA sigA stmtB sigB =>
      if stmtA ∈ L then
        if stmtB ∈ L then .loggedEquivocation stmtA stmtB
        else .forgery stmtB sigB
      else .forgery stmtA sigA
  | .computationalFault stmt sig witness =>
      if stmt ∈ L then .loggedFault stmt witness
      else .forgery stmt sig

/-- When a break is one. -/
def ColEd448SlashBreak.Valid {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (pk : PubKey) (L : List ColFraudStatement) : ColEd448SlashBreak Sig Witness → Prop
  | .forgery m sig => M.verify pk m sig = true ∧ m ∉ L
  | .loggedEquivocation m₁ m₂ =>
      m₁ ∈ L ∧ m₂ ∈ L ∧ colFraudKindAllowsEquivocation m₁.slot.kind = true ∧
      m₁.slot = m₂.slot ∧ m₁.payloadDigest ≠ m₂.payloadDigest
  | .loggedFault m w =>
      m ∈ L ∧ verifyFaultWitness m.slot.kind m.payloadDigest w = true

/-- Every accepted submission yields a valid break, with no assumption on the log. -/
theorem colEd448SoundSlasher_accepted_extracts_break {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (pk : PubKey) (pqRoot : Digest32)
    (L : List ColFraudStatement)
    (sub : ColEd448Submission Sig Witness)
    (hSlash : colEd448SoundSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = true) :
    (extractColEd448SlashBreak L sub).Valid M verifyFaultWitness pk L := by
  cases sub with
  | equivocation stmtA sigA stmtB sigB =>
    simp only [colEd448SoundSlasher, Bool.and_eq_true] at hSlash
    rcases hSlash with ⟨⟨⟨hKind, hDec⟩, hVerA⟩, hVerB⟩
    rcases of_decide_eq_true hDec with ⟨_, hSlotEq, hDigNe⟩
    simp only [extractColEd448SlashBreak]
    by_cases hA : stmtA ∈ L
    · rw [ite_eq_left hA]
      by_cases hB : stmtB ∈ L
      · rw [ite_eq_left hB]
        exact ⟨hA, hB, hKind, hSlotEq, hDigNe⟩
      · rw [ite_eq_right hB]
        exact ⟨hVerB, hB⟩
    · rw [ite_eq_right hA]
      exact ⟨hVerA, hA⟩
  | computationalFault stmt sig witness =>
    simp only [colEd448SoundSlasher, Bool.and_eq_true] at hSlash
    rcases hSlash with ⟨⟨_, hVer⟩, hFault⟩
    simp only [extractColEd448SlashBreak]
    by_cases hIn : stmt ∈ L
    · rw [ite_eq_left hIn]
      exact ⟨hIn, hFault⟩
    · rw [ite_eq_right hIn]
      exact ⟨hVer, hIn⟩

/-- If the log holds one payload per slot, an accepted submission is a signature outside the log or a
logged fault. -/
theorem equivocation_or_fault_witness_never_slashes_honest {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (pk : PubKey) (pqRoot : Digest32)
    (L : List ColFraudStatement)
    (hDetSlot : ColSigningLogSlotDet L)
    (sub : ColEd448Submission Sig Witness)
    (hSlash : colEd448SoundSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = true) :
    (∃ m sig, extractColEd448SlashBreak L sub = .forgery m sig ∧
      M.verify pk m sig = true ∧ m ∉ L) ∨
    (∃ m w, extractColEd448SlashBreak L sub = .loggedFault m w ∧
      m ∈ L ∧ verifyFaultWitness m.slot.kind m.payloadDigest w = true) := by
  have hValid :=
    colEd448SoundSlasher_accepted_extracts_break M deriveOpId verifyFaultWitness pk pqRoot L sub hSlash
  generalize hBreak : extractColEd448SlashBreak L sub = br at hValid
  cases br with
  | forgery m sig =>
    exact Or.inl ⟨m, sig, rfl, hValid.1, hValid.2⟩
  | loggedEquivocation m₁ m₂ =>
    rcases hValid with ⟨hm₁, hm₂, hKind, hSlotEq, hDigNe⟩
    exact absurd (hDetSlot m₁ hm₁ m₂ hm₂ hKind hSlotEq) hDigNe
  | loggedFault m w =>
    exact Or.inr ⟨m, w, rfl, hValid.1, hValid.2⟩

/-- If moreover no logged statement has a fault witness, an accepted submission is a signature outside
the log, and a submission without one is refused. -/
theorem equivocation_or_fault_witness_extracts_euf_cma_forgery {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (pk : PubKey) (pqRoot : Digest32)
    (L : List ColFraudStatement)
    (hDetSlot : ColSigningLogSlotDet L)
    (hNoFault : ColSigningLogFaultFree verifyFaultWitness L)
    (sub : ColEd448Submission Sig Witness) :
    (colEd448SoundSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = true →
      ∃ m sig, extractColEd448SlashBreak L sub = .forgery m sig ∧
        M.verify pk m sig = true ∧ m ∉ L) ∧
    (ColSubmissionNoOffLogForgery M pk L sub →
      colEd448SoundSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = false) := by
  constructor
  · intro hSlash
    rcases equivocation_or_fault_witness_never_slashes_honest
        M deriveOpId verifyFaultWitness pk pqRoot L hDetSlot sub hSlash with
      hForge | ⟨m, w, _, hmIn, hFault⟩
    · exact hForge
    · rw [hNoFault m hmIn w] at hFault
      cases hFault
  · intro hNoForge
    cases hSlash : colEd448SoundSlasher M deriveOpId verifyFaultWitness pk pqRoot sub with
    | false => rfl
    | true =>
      exfalso
      rcases equivocation_or_fault_witness_never_slashes_honest
          M deriveOpId verifyFaultWitness pk pqRoot L hDetSlot sub hSlash with
        ⟨m, sig, hEq, hVer, hNotIn⟩ | ⟨m, w, _, hmIn, hFault⟩
      · cases sub with
        | equivocation stmtA sigA stmtB sigB =>
          simp only [extractColEd448SlashBreak] at hEq
          by_cases hA : stmtA ∈ L
          · rw [ite_eq_left hA] at hEq
            by_cases hB : stmtB ∈ L
            · rw [ite_eq_left hB] at hEq; cases hEq
            · rw [ite_eq_right hB] at hEq
              cases hEq
              exact hNotIn (hNoForge.2 hVer)
          · rw [ite_eq_right hA] at hEq
            cases hEq
            exact hNotIn (hNoForge.1 hVer)
        | computationalFault stmt sig' witness =>
          simp only [extractColEd448SlashBreak] at hEq
          by_cases hIn : stmt ∈ L
          · rw [ite_eq_left hIn] at hEq; cases hEq
          · rw [ite_eq_right hIn] at hEq
            cases hEq
            exact hNotIn (hNoForge hVer)
      · rw [hNoFault m hmIn w] at hFault
        cases hFault

/-! ### The hypotheses are satisfiable, and each is needed -/

def colByteDigest (b : UInt8) : Digest32 := Vector.replicate 32 b

theorem colByteDigest_ne_of_ne {a b : UInt8} (h : a ≠ b) :
    colByteDigest a ≠ colByteDigest b := by
  intro hEq
  have hGet : (colByteDigest a)[0] = (colByteDigest b)[0] := by rw [hEq]
  simp [colByteDigest] at hGet
  exact h hGet

/-- A scheme whose signature is the key and the statement. Every statement has a valid signature. -/
def concreteDetEd448Scheme :
    ColEd448Scheme Digest32 Digest32 (Digest32 × ColFraudStatement) where
  pubOf sk := sk
  sign sk m := (sk, m)
  verify pk m sig := decide (sig = (pk, m))
  sign_correct sk m := by simp

def concreteDeriveOpId (pk _pqRoot : Digest32) : Digest32 := pk

/-- Accepts witness `0xFF` for the payload digest of `0xFF` bytes. -/
def concreteVerifyFaultWitness (_kind : UInt8) (payload : Digest32) (w : UInt8) : Bool :=
  decide (payload = colByteDigest 0xFF ∧ w = 0xFF)

/-- A log with one stream commitment and two replies of kind 5 on one slot satisfies both hypotheses
under a scheme where unlogged statements also verify; the two replies do not slash, and neither does
any submission without a signature outside the log. -/
theorem colEd448_finite_log_reduction_inhabited :
    let M := concreteDetEd448Scheme
    let sk := colByteDigest 0x11
    let pk := M.pubOf sk
    let pqRoot := colByteDigest 0x22
    let streamSlot : ColFraudSlot :=
      { kind := 6, epoch := 1, sessionId := colByteDigest 0x33,
        roundOrStep := 7, accusedOperator := pk }
    let rpcSlot : ColFraudSlot :=
      { kind := 5, epoch := 1, sessionId := colByteDigest 0x33,
        roundOrStep := 7, accusedOperator := pk }
    let honestStream : ColFraudStatement :=
      { slot := streamSlot, payloadDigest := colByteDigest 0xA1 }
    let honestRpc1 : ColFraudStatement :=
      { slot := rpcSlot, payloadDigest := colByteDigest 0xB1 }
    let honestRpc2 : ColFraudStatement :=
      { slot := rpcSlot, payloadDigest := colByteDigest 0xB2 }
    let unloggedConflict : ColFraudStatement :=
      { slot := streamSlot, payloadDigest := colByteDigest 0xA2 }
    let L : List ColFraudStatement := [honestStream, honestRpc1, honestRpc2]
    ColSigningLogSlotDet L ∧
    ColSigningLogFaultFree concreteVerifyFaultWitness L ∧
    (∀ m ∈ L, M.verify pk m (M.sign sk m) = true) ∧
    M.verify pk unloggedConflict (M.sign sk unloggedConflict) = true ∧
    unloggedConflict ∉ L ∧
    colEd448SoundSlasher M concreteDeriveOpId concreteVerifyFaultWitness pk pqRoot
      (.equivocation honestRpc1 (M.sign sk honestRpc1) honestRpc2 (M.sign sk honestRpc2)) = false ∧
    (∀ sub, ColSubmissionNoOffLogForgery M pk L sub →
      colEd448SoundSlasher M concreteDeriveOpId concreteVerifyFaultWitness pk pqRoot sub = false) := by
  dsimp only
  have hA1NeFF : colByteDigest 0xA1 ≠ colByteDigest 0xFF := colByteDigest_ne_of_ne (by decide)
  have hB1NeFF : colByteDigest 0xB1 ≠ colByteDigest 0xFF := colByteDigest_ne_of_ne (by decide)
  have hB2NeFF : colByteDigest 0xB2 ≠ colByteDigest 0xFF := colByteDigest_ne_of_ne (by decide)
  have hA2NeA1 : colByteDigest 0xA2 ≠ colByteDigest 0xA1 := colByteDigest_ne_of_ne (by decide)
  have hDet : ColSigningLogSlotDet
      [{ slot := { kind := 6, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xA1 },
       { slot := { kind := 5, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xB1 },
       { slot := { kind := 5, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xB2 }] := by
    intro s₁ hs₁ s₂ hs₂ hKind hSlot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl
    · rcases hs₂ with rfl | rfl | rfl
      · rfl
      · have hK : (6 : UInt8) = 5 := congrArg ColFraudSlot.kind hSlot; cases hK
      · have hK : (6 : UInt8) = 5 := congrArg ColFraudSlot.kind hSlot; cases hK
    · simp [colFraudKindAllowsEquivocation] at hKind
    · simp [colFraudKindAllowsEquivocation] at hKind
  have hNoFault : ColSigningLogFaultFree concreteVerifyFaultWitness
      [{ slot := { kind := 6, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xA1 },
       { slot := { kind := 5, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xB1 },
       { slot := { kind := 5, epoch := 1, sessionId := colByteDigest 0x33,
                   roundOrStep := 7, accusedOperator := concreteDetEd448Scheme.pubOf (colByteDigest 0x11) },
         payloadDigest := colByteDigest 0xB2 }] := by
    intro s hs w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp [concreteVerifyFaultWitness, hA1NeFF]
    · simp [concreteVerifyFaultWitness, hB1NeFF]
    · simp [concreteVerifyFaultWitness, hB2NeFF]
  refine ⟨hDet, hNoFault, ?_, concreteDetEd448Scheme.sign_correct _ _, ?_, ?_, ?_⟩
  · intro m _; exact concreteDetEd448Scheme.sign_correct _ m
  · intro hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with h1 | h2 | h3
    · exact hA2NeA1 (congrArg ColFraudStatement.payloadDigest h1)
    · have hK : (6 : UInt8) = 5 := congrArg (fun s => s.slot.kind) h2; cases hK
    · have hK : (6 : UInt8) = 5 := congrArg (fun s => s.slot.kind) h3; cases hK
  · simp [colEd448SoundSlasher, colFraudKindAllowsEquivocation]
  · intro sub hNoForge
    exact (equivocation_or_fault_witness_extracts_euf_cma_forgery
      concreteDetEd448Scheme concreteDeriveOpId concreteVerifyFaultWitness
      (concreteDetEd448Scheme.pubOf (colByteDigest 0x11)) (colByteDigest 0x22)
      _ hDet hNoFault sub).2 hNoForge

/-- Assuming that every verifying signature was made by the operator contradicts `sign_correct`. -/
theorem tooth_universal_unforgeable_premise_vacuous_on_real_key {PrivKey PubKey Sig : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (sk : PrivKey)
    (slot : ColFraudSlot)
    (honestSigned : ColFraudStatement → Prop)
    (hUnforgeable : ∀ s sig, M.verify (M.pubOf sk) s sig = true → honestSigned s)
    (hDetSlot : ∀ s₁ s₂, honestSigned s₁ → honestSigned s₂ → s₁.slot = s₂.slot →
      s₁.payloadDigest = s₂.payloadDigest) :
    False := by
  let s₁ : ColFraudStatement := { slot := slot, payloadDigest := colByteDigest 0x00 }
  let s₂ : ColFraudStatement := { slot := slot, payloadDigest := colByteDigest 0x01 }
  have h₁ : honestSigned s₁ := hUnforgeable s₁ (M.sign sk s₁) (M.sign_correct sk s₁)
  have h₂ : honestSigned s₂ := hUnforgeable s₂ (M.sign sk s₂) (M.sign_correct sk s₂)
  have hEq : colByteDigest 0x00 = colByteDigest 0x01 := hDetSlot s₁ s₂ h₁ h₂ rfl
  exact colByteDigest_ne_of_ne (by decide) hEq

/-- Without one payload per slot, two logged statements slash. -/
theorem tooth_rollback_equivocation_in_log_slashes_without_forgery {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (sk : PrivKey) (pqRoot : Digest32)
    (slot : ColFraudSlot)
    (hKind : colFraudKindAllowsEquivocation slot.kind = true)
    (hId : deriveOpId (M.pubOf sk) pqRoot = slot.accusedOperator) :
    let s₁ : ColFraudStatement := { slot := slot, payloadDigest := colByteDigest 0xA1 }
    let s₂ : ColFraudStatement := { slot := slot, payloadDigest := colByteDigest 0xA2 }
    let L : List ColFraudStatement := [s₁, s₂]
    let sub : ColEd448Submission Sig Witness := .equivocation s₁ (M.sign sk s₁) s₂ (M.sign sk s₂)
    ColSubmissionNoOffLogForgery M (M.pubOf sk) L sub ∧
    colEd448SoundSlasher M deriveOpId verifyFaultWitness (M.pubOf sk) pqRoot sub = true := by
  dsimp only
  refine ⟨⟨fun _ => List.mem_cons_self .., fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
  simp only [colEd448SoundSlasher, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hKind, hId, trivial, colByteDigest_ne_of_ne (by decide)⟩,
    M.sign_correct sk _⟩, M.sign_correct sk _⟩

/-- Without fault-freedom, a logged statement with a fault witness slashes. -/
theorem tooth_logged_fault_slashes_without_forgery {PrivKey PubKey Sig Witness : Type}
    (M : ColEd448Scheme PrivKey PubKey Sig)
    (deriveOpId : PubKey → Digest32 → Digest32)
    (verifyFaultWitness : UInt8 → Digest32 → Witness → Bool)
    (sk : PrivKey) (pqRoot : Digest32)
    (stmt : ColFraudStatement) (w : Witness)
    (hId : deriveOpId (M.pubOf sk) pqRoot = stmt.slot.accusedOperator)
    (hFault : verifyFaultWitness stmt.slot.kind stmt.payloadDigest w = true) :
    let L : List ColFraudStatement := [stmt]
    let sub : ColEd448Submission Sig Witness := .computationalFault stmt (M.sign sk stmt) w
    ColSigningLogSlotDet L ∧
    ColSubmissionNoOffLogForgery M (M.pubOf sk) L sub ∧
    colEd448SoundSlasher M deriveOpId verifyFaultWitness (M.pubOf sk) pqRoot sub = true := by
  dsimp only
  refine ⟨?_, fun _ => List.mem_cons_self .., ?_⟩
  · intro s₁ hs₁ s₂ hs₂ _ _
    simp only [List.mem_singleton] at hs₁ hs₂
    rw [hs₁, hs₂]
  · unfold colEd448SoundSlasher
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true hId, M.sign_correct sk stmt⟩, hFault⟩

/-! ## 9. Traces of `(before, after)` pairs -/

/-- `(i)` Boundary fault: `a_0 ≠ 0 ∨ b_{L-1} ≠ target`. -/
def boundaryFault (Q : Nat) (hQ : 0 < Q) {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q × Fin Q) (target : Fin Q) : Prop :=
  (trace ⟨0, hL⟩).1 ≠ zZero Q hQ ∨ (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 ≠ target

/-- `(ii)` Continuity fault: `∃ s < L - 1, b_s ≠ a_{s+1}`. -/
def continuityFault {Q L : Nat} (trace : Fin L → Fin Q × Fin Q) : Prop :=
  ∃ (s : Nat) (hs : s + 1 < L),
    (trace ⟨s, Nat.lt_of_succ_lt hs⟩).2 ≠ (trace ⟨s + 1, hs⟩).1

/-- `(iii)` Single-step arithmetic fault at step `s`: `b_s - a_s ≠ h_s (mod Q)`. -/
def stepFault (Q : Nat) (hQ : 0 < Q) {L : Nat}
    (trace : Fin L → Fin Q × Fin Q) (h : Fin L → Fin Q) (s : Fin L) : Prop :=
  zSub Q hQ (trace s).2 (trace s).1 ≠ h s

/-- Search below `k`, without choice. -/
private theorem dec_forall_lt (k : Nat) (P : (i : Nat) → i < k → Prop)
    [∀ i (hi : i < k), Decidable (P i hi)] :
    (∃ i, ∃ hi : i < k, ¬ P i hi) ∨ (∀ i (hi : i < k), P i hi) := by
  induction k with
  | zero =>
    exact Or.inr (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | succ k ih =>
    rcases ih (fun i hi => P i (Nat.lt_succ_of_lt hi)) with ⟨i, hi, hnot⟩ | hall
    · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hnot⟩
    · by_cases hpk : P k (Nat.lt_succ_self k)
      · refine Or.inr (fun i hi => ?_)
        by_cases hik : i = k
        · subst hik; exact hpk
        · exact hall i (by omega)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, hpk⟩

/-- A trace of `(before, after)` pairs for a claim that is not the sum has a wrong end, a gap between
two neighbours, or a wrong step. -/
theorem leaf_pair_telescoping_completeness
    (Q : Nat) (hQ : 0 < Q) {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q × Fin Q)
    (h : Fin L → Fin Q)
    (target : Fin Q)
    (hTargetNe : target ≠ totalSumMod Q hQ h) :
    boundaryFault Q hQ hL trace target ∨
    continuityFault trace ∨
    (∃ s : Fin L, stepFault Q hQ trace h s) := by
  by_cases ha0 : (trace ⟨0, hL⟩).1 ≠ zZero Q hQ
  · exact Or.inl (Or.inl ha0)
  by_cases hbL : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 ≠ target
  · exact Or.inl (Or.inr hbL)
  have ha0_eq : (trace ⟨0, hL⟩).1 = zZero Q hQ := by
    by_cases h0 : (trace ⟨0, hL⟩).1 = zZero Q hQ; exact h0; exact False.elim (ha0 h0)
  have hbL_eq : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 = target := by
    by_cases h1 : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 = target; exact h1; exact False.elim (hbL h1)
  rcases dec_forall_lt (L - 1)
      (fun s hs => (trace ⟨s, by omega⟩).2 = (trace ⟨s + 1, by omega⟩).1) with
    ⟨s, hs, hne_cont⟩ | hContOk
  · exact Or.inr (Or.inl ⟨s, by omega, hne_cont⟩)
  rcases dec_forall_lt L
      (fun s hs => zSub Q hQ (trace ⟨s, hs⟩).2 (trace ⟨s, hs⟩).1 = h ⟨s, hs⟩) with
    ⟨s, hs, hne_step⟩ | hStepOk
  · exact Or.inr (Or.inr ⟨⟨s, hs⟩, hne_step⟩)
  have hTelescope : ∀ (s : Nat) (hs : s < L),
      (trace ⟨s, hs⟩).1 = prefixSumMod Q hQ h s ∧
      (trace ⟨s, hs⟩).2 = prefixSumMod Q hQ h (s + 1) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have ha : (trace ⟨0, hs⟩).1 = prefixSumMod Q hQ h 0 := ha0_eq
      have hst := hStepOk 0 hs
      have hb := zSub_eq_imp_add Q hQ (trace ⟨0, hs⟩).2 (trace ⟨0, hs⟩).1 (h ⟨0, hs⟩) hst
      rw [ha] at hb
      refine ⟨ha, ?_⟩
      simp only [prefixSumMod, dite_pos hs]
      exact hb
    | succ s ih =>
      intro hs
      have hs_prev : s < L := Nat.lt_of_succ_lt hs
      have hs_sub : s < L - 1 := by omega
      have ih_prev := ih hs_prev
      have hcont_s := hContOk s hs_sub
      have ha_next : (trace ⟨s + 1, hs⟩).1 = prefixSumMod Q hQ h (s + 1) := by
        rw [← hcont_s]
        exact ih_prev.2
      have hst := hStepOk (s + 1) hs
      have hb_next := zSub_eq_imp_add Q hQ (trace ⟨s + 1, hs⟩).2 (trace ⟨s + 1, hs⟩).1 (h ⟨s + 1, hs⟩) hst
      rw [ha_next] at hb_next
      refine ⟨ha_next, ?_⟩
      simp only [prefixSumMod, dite_pos hs]
      exact hb_next
  have hLast := (hTelescope (L - 1) (Nat.sub_lt hL (by decide))).2
  have hL_sub_add : L - 1 + 1 = L := by omega
  rw [hL_sub_add] at hLast
  have hTargetEq : target = totalSumMod Q hQ h := by
    rw [← hbL_eq]
    exact hLast
  exact False.elim (hTargetNe hTargetEq)

/-- The same at `Q_STREAM`. -/
theorem leaf_pair_telescoping_completeness_q_stream
    {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q_STREAM × Fin Q_STREAM)
    (h : Fin L → Fin Q_STREAM)
    (target : Fin Q_STREAM)
    (hTargetNe : target ≠ totalSumMod Q_STREAM (by decide) h) :
    boundaryFault Q_STREAM (by decide) hL trace target ∨
    continuityFault trace ∨
    (∃ s : Fin L, stepFault Q_STREAM (by decide) trace h s) :=
  leaf_pair_telescoping_completeness Q_STREAM (by decide) hL trace h target hTargetNe


/-- A leaf hash and a node hash. -/
structure MerkleHash (Leaf Digest : Type) where
  hashLeaf : Leaf → Digest
  hashNode : Digest → Digest → Digest

/-- Two different inputs, both leaves, both nodes or one of each, with the same digest exist. -/
def HasHashCollision {Leaf Digest : Type} (H : MerkleHash Leaf Digest) : Prop :=
  (∃ x y : Leaf, x ≠ y ∧ H.hashLeaf x = H.hashLeaf y) ∨
  (∃ a₁ b₁ a₂ b₂ : Digest, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ H.hashNode a₁ b₁ = H.hashNode a₂ b₂) ∨
  (∃ (x : Leaf) (a b : Digest), H.hashLeaf x = H.hashNode a b)

/-- Binary Merkle tree over `Leaf`. -/
inductive MerkleTree (Leaf : Type) where
  | leaf (val : Leaf) : MerkleTree Leaf
  | node (left right : MerkleTree Leaf) : MerkleTree Leaf

/-- Single step in a top-down Merkle authentication path. -/
inductive MerkleStep (Digest : Type) where
  | fromLeft (rightSibling : Digest) : MerkleStep Digest
  | fromRight (leftSibling : Digest) : MerkleStep Digest

def treeRoot {Leaf Digest : Type} (H : MerkleHash Leaf Digest) : MerkleTree Leaf → Digest
  | .leaf v => H.hashLeaf v
  | .node l r => H.hashNode (treeRoot H l) (treeRoot H r)

def verifyMerkleTD {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) : List (MerkleStep Digest) → Digest → Prop
  | [], root => H.hashLeaf leafVal = root
  | .fromLeft rightSib :: rest, root =>
      ∃ leftDigest : Digest, H.hashNode leftDigest rightSib = root ∧ verifyMerkleTD H leafVal rest leftDigest
  | .fromRight leftSib :: rest, root =>
      ∃ rightDigest : Digest, H.hashNode leftSib rightDigest = root ∧ verifyMerkleTD H leafVal rest rightDigest

def pathDirections {Digest : Type} : List (MerkleStep Digest) → List Bool
  | [] => []
  | .fromLeft _ :: rest => false :: pathDirections rest
  | .fromRight _ :: rest => true :: pathDirections rest

def treeLookup {Leaf : Type} : MerkleTree Leaf → List Bool → Option Leaf
  | .leaf v, [] => some v
  | .leaf _, _ :: _ => none
  | .node _ _, [] => none
  | .node l _, false :: ds => treeLookup l ds
  | .node _ r, true :: ds => treeLookup r ds


/-- The root a leaf and a path give. -/
def computeMerkleRootTD {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) : List (MerkleStep Digest) → Digest
  | [] => H.hashLeaf leafVal
  | .fromLeft rightSib :: rest => H.hashNode (computeMerkleRootTD H leafVal rest) rightSib
  | .fromRight leftSib :: rest => H.hashNode leftSib (computeMerkleRootTD H leafVal rest)

theorem computeMerkleRootTD_imp_verify {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) :
    ∀ (path : List (MerkleStep Digest)) (root : Digest),
      computeMerkleRootTD H leafVal path = root → verifyMerkleTD H leafVal path root
  | [], _, hEq => hEq
  | .fromLeft _ :: rest, _, hEq => ⟨computeMerkleRootTD H leafVal rest, hEq, computeMerkleRootTD_imp_verify H leafVal rest _ rfl⟩
  | .fromRight _ :: rest, _, hEq => ⟨computeMerkleRootTD H leafVal rest, hEq, computeMerkleRootTD_imp_verify H leafVal rest _ rfl⟩


/-! ## 10. The bisection court

The court's state is `(root, claim, lo, hi)`. It checks openings against the worker's `root` at the
public leaf address `posDirs k`, one execution of `step` at the final interval `hi = lo + 1`, and the
endpoints `init` and `claim`. The challenger is any function of the transcript and the opened value
that answers with a bit; the honest one compares with its own execution. -/

section BisectCourt

/-- Explicit collision witness for the domain-separated Merkle hash. -/
inductive MerkleCollision (Leaf Digest : Type) where
  | leaf (x y : Leaf)
  | node (a₁ b₁ a₂ b₂ : Digest)

/-- The witness really is a collision: distinct inputs, equal outputs. -/
def MerkleCollision.Valid {Leaf Digest : Type} (H : MerkleHash Leaf Digest) :
    MerkleCollision Leaf Digest → Prop
  | .leaf x y => x ≠ y ∧ H.hashLeaf x = H.hashLeaf y
  | .node a₁ b₁ a₂ b₂ => (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ H.hashNode a₁ b₁ = H.hashNode a₂ b₂

theorem MerkleCollision.Valid.hasHashCollision {Leaf Digest : Type} {H : MerkleHash Leaf Digest}
    {c : MerkleCollision Leaf Digest} (hc : c.Valid H) : HasHashCollision H := by
  cases c with
  | leaf x y => exact Or.inl ⟨x, y, hc.1, hc.2⟩
  | node a₁ b₁ a₂ b₂ => exact Or.inr (Or.inl ⟨a₁, b₁, a₂, b₂, hc.1, hc.2⟩)

/-- Computable extractor: walk two openings with equal directions top-down and return the first
    hash call whose inputs differ while its outputs agree. -/
def extractTwoOpeningCollision {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (H : MerkleHash Leaf Digest) (v₁ v₂ : Leaf) :
    List (MerkleStep Digest) → List (MerkleStep Digest) → Option (MerkleCollision Leaf Digest)
  | [], [] => if v₁ = v₂ then none else some (.leaf v₁ v₂)
  | .fromLeft s₁ :: r₁, .fromLeft s₂ :: r₂ =>
      if computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ ∧ s₁ = s₂ then
        extractTwoOpeningCollision H v₁ v₂ r₁ r₂
      else
        some (.node (computeMerkleRootTD H v₁ r₁) s₁ (computeMerkleRootTD H v₂ r₂) s₂)
  | .fromRight s₁ :: r₁, .fromRight s₂ :: r₂ =>
      if s₁ = s₂ ∧ computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ then
        extractTwoOpeningCollision H v₁ v₂ r₁ r₂
      else
        some (.node s₁ (computeMerkleRootTD H v₁ r₁) s₂ (computeMerkleRootTD H v₂ r₂))
  | _, _ => none

/-- Two openings of distinct leaves at the same address against the same root always yield a
    valid collision from `extractTwoOpeningCollision`. -/
theorem extractTwoOpeningCollision_sound {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (H : MerkleHash Leaf Digest) (v₁ v₂ : Leaf) (hne : v₁ ≠ v₂) :
    ∀ (p₁ p₂ : List (MerkleStep Digest)),
      pathDirections p₁ = pathDirections p₂ →
      computeMerkleRootTD H v₁ p₁ = computeMerkleRootTD H v₂ p₂ →
      ∃ c, extractTwoOpeningCollision H v₁ v₂ p₁ p₂ = some c ∧ c.Valid H
  | [], [], _, hRoot => by
      refine ⟨.leaf v₁ v₂, ?_, hne, hRoot⟩
      simp only [extractTwoOpeningCollision]
      rw [ite_neg hne]
  | [], s :: _, hDir, _ => by cases s <;> simp [pathDirections] at hDir
  | s :: _, [], hDir, _ => by cases s <;> simp [pathDirections] at hDir
  | .fromLeft s₁ :: r₁, .fromRight s₂ :: r₂, hDir, _ => by simp [pathDirections] at hDir
  | .fromRight s₁ :: r₁, .fromLeft s₂ :: r₂, hDir, _ => by simp [pathDirections] at hDir
  | .fromLeft s₁ :: r₁, .fromLeft s₂ :: r₂, hDir, hRoot => by
      have hDir' : pathDirections r₁ = pathDirections r₂ := by
        simp only [pathDirections, List.cons.injEq, true_and] at hDir; exact hDir
      simp only [computeMerkleRootTD] at hRoot
      by_cases hc : computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ ∧ s₁ = s₂
      · have ih := extractTwoOpeningCollision_sound H v₁ v₂ hne r₁ r₂ hDir' hc.1
        simp only [extractTwoOpeningCollision]
        rw [ite_pos hc]
        exact ih
      · refine ⟨.node (computeMerkleRootTD H v₁ r₁) s₁ (computeMerkleRootTD H v₂ r₂) s₂, ?_, ?_⟩
        · simp only [extractTwoOpeningCollision]
          rw [ite_neg hc]
        · show (_ ∨ _) ∧ _
          refine And.intro ?_ hRoot
          by_cases ha : computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂
          · exact Or.inr (fun hb => hc ⟨ha, hb⟩)
          · exact Or.inl ha
  | .fromRight s₁ :: r₁, .fromRight s₂ :: r₂, hDir, hRoot => by
      have hDir' : pathDirections r₁ = pathDirections r₂ := by
        simp only [pathDirections, List.cons.injEq, true_and] at hDir; exact hDir
      simp only [computeMerkleRootTD] at hRoot
      by_cases hc : s₁ = s₂ ∧ computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂
      · have ih := extractTwoOpeningCollision_sound H v₁ v₂ hne r₁ r₂ hDir' hc.2
        simp only [extractTwoOpeningCollision]
        rw [ite_pos hc]
        exact ih
      · refine ⟨.node s₁ (computeMerkleRootTD H v₁ r₁) s₂ (computeMerkleRootTD H v₂ r₂), ?_, ?_⟩
        · simp only [extractTwoOpeningCollision]
          rw [ite_neg hc]
        · show (_ ∨ _) ∧ _
          refine And.intro ?_ hRoot
          by_cases ha : s₁ = s₂
          · exact Or.inr (fun hb => hc ⟨ha, hb⟩)
          · exact Or.inl ha

variable {S Digest : Type} [DecidableEq S] [DecidableEq Digest]

/-- The public computation: `runSteps step init k` is the state after `k` steps. The honest
    challenger computes this itself; the court only ever evaluates `step` once. -/
def runSteps (step : S → S) (init : S) : Nat → S
  | 0 => init
  | k + 1 => step (runSteps step init k)

/-- One Merkle opening posted on-chain by the worker for leaf index `idx`. -/
structure CourtOpening (S Digest : Type) where
  idx : Nat
  val : S
  path : List (MerkleStep Digest)

/-- The court's (on-chain) check of an opening: the path is at the public address of `idx` and
    hashes up to the posted `root`. -/
def openingOk (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (o : CourtOpening S Digest) : Bool :=
  decide (pathDirections o.path = posDirs o.idx) && decide (computeMerkleRootTD H o.val o.path = root)

/-- An adaptive worker: answers a queried index given the whole on-chain transcript so far
    (`none` = misses the deadline). -/
abbrev BisectWorker (S Digest : Type) :=
  List (CourtOpening S Digest) → Nat → Option (S × List (MerkleStep Digest))

/-- An arbitrary challenger: `true` = "agree at the midpoint", the court moves `lo` up. -/
abbrev BisectChallenger (S Digest : Type) := List (CourtOpening S Digest) → Nat → S → Bool

/-- The honest challenger decides from its own local re-execution only. -/
def honestChallenger (step : S → S) (init : S) : BisectChallenger S Digest :=
  fun _ k v => decide (v = runSteps step init k)

/-- Query the worker at index `k`; the court accepts only a valid opening. -/
def courtQuery (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (W : BisectWorker S Digest) (tr : List (CourtOpening S Digest)) (k : Nat) :
    Option (CourtOpening S Digest) :=
  match W tr k with
  | none => none
  | some (v, p) => if openingOk H root posDirs ⟨k, v, p⟩ then some ⟨k, v, p⟩ else none

/-- Final one-step proof at `hi = lo + 1`: both endpoints are re-opened against `root`, the
    public endpoints are enforced, and `step` is executed once on the opened `lo` state. -/
def courtOneStep (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (tr : List (CourtOpening S Digest)) (lo hi : Nat) :
    Dispute58Verdict × List (CourtOpening S Digest) :=
  match courtQuery H root posDirs W tr lo with
  | none => (.slashWorker, tr)
  | some oLo =>
    match courtQuery H root posDirs W (tr ++ [oLo]) hi with
    | none => (.slashWorker, tr ++ [oLo])
    | some oHi =>
      if (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = claim) ∧ step oLo.val = oHi.val then
        (.exonerateWorker, tr ++ [oLo] ++ [oHi])
      else
        (.slashWorker, tr ++ [oLo] ++ [oHi])

/-- Bisection on `[lo, hi]`; the court state is only `(lo, hi)` and the transcript. -/
def courtBisect (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (C : BisectChallenger S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest)) :
    Dispute58Verdict × List (CourtOpening S Digest) :=
  if _hgap : lo + 1 < hi then
    match courtQuery H root posDirs W tr ((lo + hi) / 2) with
    | none => (.slashWorker, tr)
    | some o =>
      if C tr ((lo + hi) / 2) o.val then
        courtBisect H root posDirs step init claim L W C ((lo + hi) / 2) hi (tr ++ [o])
      else
        courtBisect H root posDirs step init claim L W C lo ((lo + hi) / 2) (tr ++ [o])
  else
    courtOneStep H root posDirs step init claim L W tr lo hi
termination_by hi - lo
decreasing_by all_goals omega

/-- The whole dispute on a claimed `L`-step result. -/
def courtRun (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (C : BisectChallenger S Digest) : Dispute58Verdict × List (CourtOpening S Digest) :=
  courtBisect H root posDirs step init claim L W C 0 L []

/-- `firstSome f l`: the first `some` among `f a`, `a ∈ l`. -/
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => match f a with
    | some b => some b
    | none => firstSome f as

theorem firstSome_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (b : β), firstSome f l = some b → ∃ a, a ∈ l ∧ f a = some b
  | [], b, h => by simp [firstSome] at h
  | a :: as, b, h => by
    simp only [firstSome] at h
    split at h
    · next b' hfa => cases h; exact ⟨a, by simp, hfa⟩
    · rcases firstSome_some f as b h with ⟨a', ha', hfa'⟩
      exact ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩

theorem firstSome_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (a : α) (b : β), a ∈ l → f a = some b → ∃ b', firstSome f l = some b'
  | [], a, _, ha, _ => by cases ha
  | x :: xs, a, b, ha, hfa => by
    simp only [firstSome]
    split
    · next b' _ => exact ⟨b', rfl⟩
    · next hx =>
      cases ha with
      | head => rw [hfa] at hx; cases hx
      | tail _ ha' => exact firstSome_isSome f xs a b ha' hfa

/-- Pairwise collision candidate between two transcript openings. -/
def pairCollision (H : MerkleHash S Digest) (o o' : CourtOpening S Digest) :
    Option (MerkleCollision S Digest) :=
  if o.idx = o'.idx ∧ o.val ≠ o'.val then extractTwoOpeningCollision H o.val o'.val o.path o'.path
  else none

/-- The first pair of openings in the transcript that give a collision. -/
def extractTranscriptCollision (H : MerkleHash S Digest) (tr : List (CourtOpening S Digest)) :
    Option (MerkleCollision S Digest) :=
  firstSome (fun o => firstSome (pairCollision H o) tr) tr

/-- Every transcript entry passed the court's opening check. -/
def TranscriptOk (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (tr : List (CourtOpening S Digest)) : Prop :=
  ∀ o, o ∈ tr → openingOk H root posDirs o = true

omit [DecidableEq S] in
theorem openingOk_spec {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {o : CourtOpening S Digest} (h : openingOk H root posDirs o = true) :
    pathDirections o.path = posDirs o.idx ∧ computeMerkleRootTD H o.val o.path = root := by
  simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Any extracted witness is a real collision, provided the transcript passed the court. -/
theorem pairCollision_valid (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (o o' : CourtOpening S Digest) (ho : openingOk H root posDirs o = true)
    (ho' : openingOk H root posDirs o' = true) (c : MerkleCollision S Digest)
    (hc : pairCollision H o o' = some c) : c.Valid H := by
  unfold pairCollision at hc
  by_cases hcond : o.idx = o'.idx ∧ o.val ≠ o'.val
  · rw [ite_pos hcond] at hc
    have h1 := openingOk_spec ho
    have h2 := openingOk_spec ho'
    have hDir : pathDirections o.path = pathDirections o'.path := by
      rw [h1.1, h2.1, hcond.1]
    have hRoot : computeMerkleRootTD H o.val o.path = computeMerkleRootTD H o'.val o'.path := by
      rw [h1.2, h2.2]
    rcases extractTwoOpeningCollision_sound H o.val o'.val hcond.2 o.path o'.path hDir hRoot with
      ⟨c', hc', hv⟩
    rw [hc] at hc'
    cases hc'
    exact hv
  · rw [ite_neg hcond] at hc; cases hc

/-- Two valid transcript openings of one address with different values make the extractor
    succeed with a valid collision. -/
theorem extractTranscriptCollision_of_conflict (H : MerkleHash S Digest) (root : Digest)
    (posDirs : Nat → List Bool) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (o₁ o₂ : CourtOpening S Digest)
    (h₁ : o₁ ∈ tr) (h₂ : o₂ ∈ tr) (hIdx : o₁.idx = o₂.idx) (hVal : o₁.val ≠ o₂.val) :
    ∃ c, extractTranscriptCollision H tr = some c ∧ c.Valid H := by
  have hcond : o₁.idx = o₂.idx ∧ o₁.val ≠ o₂.val := ⟨hIdx, hVal⟩
  have hp1 := openingOk_spec (hOk o₁ h₁)
  have hp2 := openingOk_spec (hOk o₂ h₂)
  have hDir : pathDirections o₁.path = pathDirections o₂.path := by rw [hp1.1, hp2.1, hIdx]
  have hRoot : computeMerkleRootTD H o₁.val o₁.path = computeMerkleRootTD H o₂.val o₂.path := by
    rw [hp1.2, hp2.2]
  rcases extractTwoOpeningCollision_sound H o₁.val o₂.val hVal o₁.path o₂.path hDir hRoot with
    ⟨c, hc, _⟩
  have hpair : pairCollision H o₁ o₂ = some c := by
    unfold pairCollision; rw [ite_pos hcond]; exact hc
  rcases firstSome_isSome (pairCollision H o₁) tr o₂ c h₂ hpair with ⟨c₁, hc₁⟩
  rcases firstSome_isSome (fun o => firstSome (pairCollision H o) tr) tr o₁ c₁ h₁ hc₁ with
    ⟨c₂, hc₂⟩
  refine ⟨c₂, hc₂, ?_⟩
  rcases firstSome_some _ tr c₂ hc₂ with ⟨o, ho, hinner⟩
  rcases firstSome_some _ tr c₂ hinner with ⟨o', ho', hpc⟩
  exact pairCollision_valid H root posDirs o o' (hOk o ho) (hOk o' ho') c₂ hpc

omit [DecidableEq S] in
theorem courtQuery_spec {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {W : BisectWorker S Digest} {tr : List (CourtOpening S Digest)} {k : Nat}
    {o : CourtOpening S Digest} (h : courtQuery H root posDirs W tr k = some o) :
    o.idx = k ∧ openingOk H root posDirs o = true := by
  unfold courtQuery at h
  split at h
  · cases h
  · next v p _ =>
    by_cases hok : openingOk H root posDirs ⟨k, v, p⟩ = true
    · rw [ite_pos hok] at h; cases h; exact ⟨rfl, hok⟩
    · rw [ite_neg hok] at h; cases h

omit [DecidableEq S] in
theorem TranscriptOk.append {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {tr : List (CourtOpening S Digest)} {o : CourtOpening S Digest}
    (h : TranscriptOk H root posDirs tr) (ho : openingOk H root posDirs o = true) :
    TranscriptOk H root posDirs (tr ++ [o]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · simp only [List.mem_singleton] at hx; subst hx; exact ho

/-- Bisection invariant against a false claim: `lo` carries an opening that agrees with the
    honest re-execution (or is the public `init`), `hi` one that disagrees (or is `claim`). -/
def CheaterInv (step : S → S) (init : S) (L : Nat) (lo hi : Nat)
    (tr : List (CourtOpening S Digest)) : Prop :=
  lo < hi ∧ hi ≤ L ∧
  (lo = 0 ∨ ∃ o, o ∈ tr ∧ o.idx = lo ∧ o.val = runSteps step init lo) ∧
  (hi = L ∨ ∃ o, o ∈ tr ∧ o.idx = hi ∧ o.val ≠ runSteps step init hi)

/-- The court's possible outcomes against a false claim: slash, or a collision in the
    public transcript. -/
def SlashedOrCollision (H : MerkleHash S Digest)
    (r : Dispute58Verdict × List (CourtOpening S Digest)) : Prop :=
  r.1 = .slashWorker ∨ ∃ c, extractTranscriptCollision H r.2 = some c ∧ c.Valid H

theorem courtOneStep_cheater (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hClaim : claim ≠ runSteps step init L)
    (W : BisectWorker S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (hInv : CheaterInv step init L lo hi tr)
    (hgap : ¬ lo + 1 < hi) :
    SlashedOrCollision H (courtOneStep H root posDirs step init claim L W tr lo hi) := by
  rcases hInv with ⟨hlt, _, hLo, hHi⟩
  have hhi : hi = lo + 1 := by omega
  unfold courtOneStep
  split
  · exact Or.inl rfl
  · next oLo hqLo =>
    have ⟨hLoIdx, hLoOk⟩ := courtQuery_spec hqLo
    have hOk1 := hOk.append hLoOk
    split
    · exact Or.inl rfl
    · next oHi hqHi =>
      have ⟨hHiIdx, hHiOk⟩ := courtQuery_spec hqHi
      have hOk2 := hOk1.append hHiOk
      have hmem := fun (o : CourtOpening S Digest) (ho : o ∈ tr) =>
        List.mem_append_left [oHi] (List.mem_append_left [oLo] ho)
      have hLoMem : oLo ∈ tr ++ [oLo] ++ [oHi] :=
        List.mem_append_left [oHi] (List.mem_append_right tr (by simp))
      have hHiMem : oHi ∈ tr ++ [oLo] ++ [oHi] := List.mem_append_right _ (by simp)
      by_cases hcheck : (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = claim) ∧ step oLo.val = oHi.val
      · rw [ite_pos hcheck]
        right
        -- Either the reopened `lo` value is the honest state, or it conflicts with an earlier opening.
        by_cases hLoTrue : oLo.val = runSteps step init lo
        · by_cases hHiTrue : oHi.val = runSteps step init hi
          · -- one honest step from the true `lo` state lands on the true `hi` state:
            -- impossible at `hi = L` (false claim), conflicting with the earlier opening otherwise
            rcases hHi with hHiL | ⟨o, ho, hoIdx, hoVal⟩
            · rcases hcheck.2.1 with hne | hEq
              · exact absurd hHiL hne
              · exact (hClaim (by rw [← hEq, hHiTrue, hHiL])).elim
            · exact extractTranscriptCollision_of_conflict H root posDirs _ hOk2 o oHi (hmem o ho) hHiMem
                (by rw [hoIdx, hHiIdx]) (by rw [hHiTrue]; exact hoVal)
          · exfalso
            apply hHiTrue
            rw [← hcheck.2.2, hLoTrue, hhi]
            rfl
        · rcases hLo with hLo0 | ⟨o, ho, hoIdx, hoVal⟩
          · rcases hcheck.1 with hne | hEq
            · exact absurd hLo0 hne
            · exfalso; apply hLoTrue; rw [hEq, hLo0]; rfl
          · exact extractTranscriptCollision_of_conflict H root posDirs _ hOk2 o oLo (hmem o ho) hLoMem
              (by rw [hoIdx, hLoIdx]) (by rw [hoVal]; exact fun h => hLoTrue h.symm)
      · rw [ite_neg hcheck]; exact Or.inl rfl

theorem courtBisect_cheater (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hClaim : claim ≠ runSteps step init L)
    (W : BisectWorker S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (hInv : CheaterInv step init L lo hi tr) :
    SlashedOrCollision H
      (courtBisect H root posDirs step init claim L W (honestChallenger step init) lo hi tr) := by
  unfold courtBisect
  by_cases hgap : lo + 1 < hi
  · rw [dite_pos hgap]
    split
    · exact Or.inl rfl
    · next o hq =>
      have ⟨hIdx, hoOk⟩ := courtQuery_spec hq
      have hOk' := hOk.append hoOk
      have hoMem : o ∈ tr ++ [o] := List.mem_append_right tr (by simp)
      have hlift := fun (x : CourtOpening S Digest) (hx : x ∈ tr) => List.mem_append_left [o] hx
      rcases hInv with ⟨hlt, hle, hLo, hHi⟩
      by_cases hc : honestChallenger (Digest := Digest) step init tr ((lo + hi) / 2) o.val = true
      · rw [ite_pos hc]
        have hAgree : o.val = runSteps step init ((lo + hi) / 2) := by
          simpa [honestChallenger] using hc
        apply courtBisect_cheater H root posDirs step init claim L hClaim W
        · exact hOk'
        · refine ⟨by omega, hle, Or.inr ⟨o, hoMem, hIdx, hAgree⟩, ?_⟩
          rcases hHi with h | ⟨x, hx, hxi, hxv⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, hlift x hx, hxi, hxv⟩
      · rw [ite_neg hc]
        have hDis : o.val ≠ runSteps step init ((lo + hi) / 2) := by
          intro h; apply hc; simp [honestChallenger, h]
        apply courtBisect_cheater H root posDirs step init claim L hClaim W
        · exact hOk'
        · refine ⟨by omega, by omega, ?_, Or.inr ⟨o, hoMem, hIdx, hDis⟩⟩
          rcases hLo with h | ⟨x, hx, hxi, hxv⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, hlift x hx, hxi, hxv⟩
  · rw [dite_neg hgap]
    exact courtOneStep_cheater H root posDirs step init claim L hClaim W lo hi tr hOk hInv hgap
termination_by hi - lo
decreasing_by all_goals omega

/-- On a false claim, against the challenger that recomputes the trace, the worker is slashed, or the
transcript holds two openings from which `extractTranscriptCollision` computes a collision. -/
theorem bisect_court_false_claim_slashed_or_collision
    (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hL : 0 < L)
    (hClaim : claim ≠ runSteps step init L) (W : BisectWorker S Digest) :
    let r := courtRun H root posDirs step init claim L W (honestChallenger step init)
    r.1 = .slashWorker ∨ ∃ c, extractTranscriptCollision H r.2 = some c ∧ c.Valid H :=
  courtBisect_cheater H root posDirs step init claim L hClaim W 0 L []
    (fun _ h => by cases h) ⟨hL, Nat.le_refl L, Or.inl rfl, Or.inl rfl⟩

/-- Honest opening of a committed tree at address `ds`. -/
def treeOpen (H : MerkleHash S Digest) :
    MerkleTree S → List Bool → Option (S × List (MerkleStep Digest))
  | .leaf v, [] => some (v, [])
  | .node l r, false :: ds =>
      match treeOpen H l ds with
      | some (v, p) => some (v, .fromLeft (treeRoot H r) :: p)
      | none => none
  | .node l r, true :: ds =>
      match treeOpen H r ds with
      | some (v, p) => some (v, .fromRight (treeRoot H l) :: p)
      | none => none
  | _, _ => none

omit [DecidableEq S] [DecidableEq Digest] in
theorem treeOpen_spec (H : MerkleHash S Digest) :
    ∀ (t : MerkleTree S) (ds : List Bool) (v : S), treeLookup t ds = some v →
      ∃ p, treeOpen H t ds = some (v, p) ∧ pathDirections p = ds ∧
        computeMerkleRootTD H v p = treeRoot H t
  | .leaf w, [], v, h => by
      simp only [treeLookup, Option.some.injEq] at h; subst h
      exact ⟨[], rfl, rfl, rfl⟩
  | .leaf _, _ :: _, _, h => by simp [treeLookup] at h
  | .node _ _, [], _, h => by simp [treeLookup] at h
  | .node l r, false :: ds, v, h => by
      simp only [treeLookup] at h
      rcases treeOpen_spec H l ds v h with ⟨p, hp, hd, hr⟩
      refine ⟨.fromLeft (treeRoot H r) :: p, ?_, ?_, ?_⟩
      · simp only [treeOpen, hp]
      · simp only [pathDirections, hd]
      · simp only [computeMerkleRootTD, hr, treeRoot]
  | .node l r, true :: ds, v, h => by
      simp only [treeLookup] at h
      rcases treeOpen_spec H r ds v h with ⟨p, hp, hd, hr⟩
      refine ⟨.fromRight (treeRoot H l) :: p, ?_, ?_, ?_⟩
      · simp only [treeOpen, hp]
      · simp only [pathDirections, hd]
      · simp only [computeMerkleRootTD, hr, treeRoot]

/-- The honest worker answers every query from its committed tree. -/
def honestBisectWorker (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool) :
    BisectWorker S Digest :=
  fun _ k => treeOpen H tree (posDirs k)

omit [DecidableEq S] in
theorem honest_courtQuery (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (tr : List (CourtOpening S Digest)) (k : Nat) (hk : k ≤ L) :
    ∃ o, courtQuery H (treeRoot H tree) posDirs (honestBisectWorker H tree posDirs) tr k = some o ∧
      o.val = runSteps step init k := by
  rcases treeOpen_spec H tree (posDirs k) _ (hCommit k hk) with ⟨p, hp, hd, hr⟩
  have hok : openingOk H (treeRoot H tree) posDirs ⟨k, runSteps step init k, p⟩ = true := by
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hd, hr⟩
  refine ⟨⟨k, runSteps step init k, p⟩, ?_, rfl⟩
  unfold courtQuery
  simp only [honestBisectWorker, hp]
  rw [ite_pos hok]

theorem honest_courtBisect (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (C : BisectChallenger S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hlt : lo < hi) (hle : hi ≤ L) :
    (courtBisect H (treeRoot H tree) posDirs step init (runSteps step init L) L
      (honestBisectWorker H tree posDirs) C lo hi tr).1 = .exonerateWorker := by
  unfold courtBisect
  by_cases hgap : lo + 1 < hi
  · rw [dite_pos hgap]
    rcases honest_courtQuery H tree posDirs step init L hCommit tr ((lo + hi) / 2) (by omega) with
      ⟨o, hq, _⟩
    simp only [hq]
    split
    · exact honest_courtBisect H tree posDirs step init L hCommit C _ hi _ (by omega) hle
    · exact honest_courtBisect H tree posDirs step init L hCommit C lo _ _ (by omega) (by omega)
  · rw [dite_neg hgap]
    have hhi : hi = lo + 1 := by omega
    unfold courtOneStep
    rcases honest_courtQuery H tree posDirs step init L hCommit tr lo (by omega) with ⟨oLo, hqLo, hvLo⟩
    rcases honest_courtQuery H tree posDirs step init L hCommit (tr ++ [oLo]) hi hle with
      ⟨oHi, hqHi, hvHi⟩
    simp only [hqLo, hqHi]
    have hcheck : (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = runSteps step init L) ∧
        step oLo.val = oHi.val := by
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : lo = 0
        · exact Or.inr (by rw [hvLo, h0]; rfl)
        · exact Or.inl h0
      · by_cases hL : hi = L
        · exact Or.inr (by rw [hvHi, hL])
        · exact Or.inl hL
      · rw [hvLo, hvHi, hhi]; rfl
    rw [ite_pos hcheck]
termination_by hi - lo
decreasing_by all_goals omega

/-- A worker that commits to the true trace and claims its end is exonerated against every challenger. -/
theorem bisect_court_honest_worker_exonerated
    (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat) (hL : 0 < L)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (C : BisectChallenger S Digest) :
    (courtRun H (treeRoot H tree) posDirs step init (runSteps step init L) L
      (honestBisectWorker H tree posDirs) C).1 = .exonerateWorker :=
  honest_courtBisect H tree posDirs step init L hCommit C 0 L [] hL (Nat.le_refl L)

/-- With an injective hash every false claim is slashed. -/
theorem bisect_court_false_claim_slashed_of_injective
    (H : MerkleHash S Digest)
    (hLeafInj : ∀ x y, H.hashLeaf x = H.hashLeaf y → x = y)
    (hNodeInj : ∀ a b a' b', H.hashNode a b = H.hashNode a' b' → a = a' ∧ b = b')
    (root : Digest) (posDirs : Nat → List Bool) (step : S → S) (init claim : S) (L : Nat)
    (hL : 0 < L) (hClaim : claim ≠ runSteps step init L) (W : BisectWorker S Digest) :
    (courtRun H root posDirs step init claim L W (honestChallenger step init)).1 = .slashWorker := by
  rcases bisect_court_false_claim_slashed_or_collision H root posDirs step init claim L hL hClaim W
    with h | ⟨c, _, hv⟩
  · exact h
  · exfalso
    cases c with
    | leaf x y => exact hv.1 (hLeafInj x y hv.2)
    | node a b a' b' =>
      have := hNodeInj a b a' b' hv.2
      rcases hv.1 with h | h
      · exact h this.1
      · exact h this.2

end BisectCourt

/-! ## 11. Axioms -/

#assert_std_axioms shipped_sbf_court_constants_exact

#assert_std_axioms ptj1_encoded_length

#assert_std_axioms signedI40Int_bounds

#assert_std_axioms ptq1Trit_in_ternary

#assert_std_axioms dotQ5_i64_exact_no_overflow

#assert_std_axioms importGroupSeq_unique_slices

#assert_std_axioms honest_miner_never_slashed

#assert_std_axioms forged_cell_admits_slash

#assert_std_axioms kronProjPreimage_injective

#assert_std_axioms echelon_pivots_le_factor_rank

#assert_std_axioms kron_projection_rejects_pure_kronecker

#assert_std_axioms kron_projection_rejects_kron_2x64

#assert_std_axioms kron_projection_rejects_rank1_plus_sparse_edits

#assert_std_axioms corner_4x4_bypass_closed_by_kron_projection

#assert_std_axioms FutureI128Extension.k34816_q6_exceeds_i64_requires_i128

#assert_std_axioms unsigned_scale_reinterpretation_frames_honest_miner

#assert_std_axioms unbound_merkle_index_frames_honest_miner

#assert_std_axioms reduce_q58_u128_exact_no_overflow

#assert_std_axioms dispute58_two_round_cheater_always_slashed

#assert_std_axioms honest_worker_framing_immunity

#assert_std_axioms leaf_step_exonerates_or_collision

#assert_std_axioms single_sig_fraud_statement_slashes_honest_floor

#assert_std_axioms colEd448SoundSlasher_accepted_extracts_break

#assert_std_axioms equivocation_or_fault_witness_never_slashes_honest

#assert_std_axioms equivocation_or_fault_witness_extracts_euf_cma_forgery

#assert_std_axioms colEd448_finite_log_reduction_inhabited

#assert_std_axioms tooth_universal_unforgeable_premise_vacuous_on_real_key

#assert_std_axioms tooth_rollback_equivocation_in_log_slashes_without_forgery

#assert_std_axioms tooth_logged_fault_slashes_without_forgery

#assert_std_axioms leaf_pair_telescoping_completeness

#assert_std_axioms leaf_pair_telescoping_completeness_q_stream

#assert_std_axioms bisect_court_false_claim_slashed_or_collision

#assert_std_axioms bisect_court_honest_worker_exonerated

#assert_std_axioms bisect_court_false_claim_slashed_of_injective

end Dreggference.ColDispute
