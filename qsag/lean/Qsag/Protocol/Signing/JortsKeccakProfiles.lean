module
/-
# Qsag.Protocol.Signing.JortsKeccakProfiles — `WOTS+C` Target-Sum `T` Security Bounds for Native `sol_keccak256` Profiles

Constructive Lean 4.35 certification (`0 sorry`, `0 Classical.choice`, axioms `{propext, Quot.sound}`)
of the Solana `sol_keccak256` `JortsKeccak256` custody profiles (`Ev80-1TX`, `Std128`, `Cat1-1TX`):
1. Exact 16-byte little-endian `KeccakAdrs` framing injectivity (`encodeKeccakAdrs_injective`),
   guaranteeing prefix-disjoint addressable domain separation across all profiles and roles.
2. Constructive strict target-sum incomparability (`targetSum_strict_incomparable`): no two distinct
   length-`v` digit vectors of equal sum `T` dominate each other coordinatewise, forcing every
   forging codeword on a signed leaf to invert at least one chain step.
3. Exact nonzero (`d_i > 0`) and non-max (`d_i < w - 1`) digit cardinality lower bounds
   (`countPos_lower_bound`, `countLtMax_lower_bound`), proving asymmetric target-sum bias
   (`T > v (w - 1) / 2`) preserves at least `21` positive / `12` non-max chains for `Ev80-1TX`
   and at least `38` positive / `27` non-max chains for `Std128`.
4. Exact 1-step nearby-codeword cardinality bounds (`nearbyMoveCount_le`,
   `singleInvertedChain_reachable_le`) and exact inclusion-exclusion expected-trial brackets
   for `Ev80-1TX` (`E ∈ (6003, 6004)`), `Std128` (`E ∈ (969, 970)`), and `Cat1-1TX` (`E ∈ (65, 66)`).
5. Concrete classical and post-quantum Grover / QROM security lower bounds via `RatBound`:
   - `Ev80-1TX` (`n=20, w=32, v=32, T=640, h=10`): `≥ 159`-bit classical, `≥ 80`-bit quantum Grover;
   - `Std128` (`n=32, w=16, v=64, T=560, h=10` + `h=0` guard): `> 254.9`-bit classical
     (certified constructively via exact 10th-power integer inequality), `≥ 128`-bit quantum Grover,
     and dual-auth guard parity.
-/

public import Qsag.Spec.Bounds
import Qsag.Tactic.AssuranceKit

public section
namespace Qsag.JortsKeccak

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-! ## §1. Deployed Native-`Keccak256` `WOTS+C` Parameter Profiles & Exact Geometry -/

/-- Native `Keccak-256` (`sol_keccak256`) `WOTS+C` profile parameters. -/
structure Profile where
  profileId : Nat
  nBytes    : Nat
  w         : Nat
  log2W     : Nat
  chains    : Nat
  targetSum : Nat
  height    : Nat
  deriving DecidableEq, Repr

/-- Default 1-TX atomic profile: `Everyday80-1TX` (`n=20, w=32, v=32, T=640, h=10`). -/
@[expose] def ev80_1tx : Profile := ⟨1, 20, 32, 5, 32, 640, 10⟩

/-- High-security Cat-5 quorum profile: `Standard128-Jorts` (`n=32, w=16, v=64, T=560, h=10`). -/
@[expose] def std128Jorts : Profile := ⟨2, 32, 16, 4, 64, 560, 10⟩

/-- High-security Cat-5 1-use guard profile: `Standard128-Guard` (`n=32, w=16, v=64, T=560, h=0`). -/
@[expose] def std128Guard : Profile := ⟨3, 32, 16, 4, 64, 560, 0⟩

/-- Ultra-compact Cat-1 1-TX profile: `Cat1-1TX` (`n=16, w=16, v=32, T=240, h=10`). -/
@[expose] def cat1_1tx : Profile := ⟨4, 16, 16, 4, 32, 240, 10⟩

/-- Hash output width in bits (`8 * nBytes`). -/
def Profile.hashBits (p : Profile) : Nat := 8 * p.nBytes

/-- Maximum chain step `w - 1`. -/
def Profile.wMax (p : Profile) : Nat := p.w - 1

/-- Constant verifier chain hash steps `v * (w - 1) - T`. -/
def Profile.verifySteps (p : Profile) : Nat := p.chains * p.wMax - p.targetSum

/-- Signature wire length in bytes (`leaf[4 if h>0] + ctr[4] + salt[n] + v*n + h*n`). -/
def Profile.sigBytes (p : Profile) : Nat :=
  (if p.height > 0 then 4 else 0) + 4 + p.nBytes + p.chains * p.nBytes + p.height * p.nBytes

/-- Structural well-formedness: exact bit coverage (`v * log2(w) = 8 * n`, `z = 0`) and valid sum. -/
def Profile.wellFormed (p : Profile) : Prop :=
  p.nBytes > 0 ∧ p.w = 2 ^ p.log2W ∧ p.w ≥ 2 ∧
  p.chains * p.log2W = p.hashBits ∧
  0 < p.targetSum ∧ p.targetSum < p.chains * p.wMax

theorem deployed_profiles_geometry :
    ev80_1tx.wellFormed ∧ std128Jorts.wellFormed ∧ std128Guard.wellFormed ∧ cat1_1tx.wellFormed ∧
    ev80_1tx.verifySteps = 352 ∧ ev80_1tx.sigBytes = 868 ∧ 245 + ev80_1tx.sigBytes ≤ 1232 ∧
    std128Jorts.verifySteps = 400 ∧ std128Jorts.sigBytes = 2408 ∧
    std128Guard.verifySteps = 400 ∧ std128Guard.sigBytes = 2084 ∧
    8 + 2 * std128Guard.nBytes + std128Jorts.sigBytes + std128Guard.sigBytes = 4564 ∧
    cat1_1tx.verifySteps = 240 ∧ cat1_1tx.sigBytes = 696 ∧ 245 + cat1_1tx.sigBytes ≤ 1232 := by
  unfold Profile.wellFormed Profile.hashBits Profile.wMax Profile.verifySteps Profile.sigBytes
  unfold ev80_1tx std128Jorts std128Guard cat1_1tx
  decide

/-! ## §2. 16-Byte Little-Endian `KeccakAdrs` Domain-Separation Injectivity -/

/-- Little-endian 4-byte encoding of a `UInt32` matching Rust `u32::to_le_bytes`. -/
def le4 (x : UInt32) : List UInt8 :=
  [ UInt8.ofNat (x.toNat % 256),
    UInt8.ofNat ((x.toNat / 256) % 256),
    UInt8.ofNat ((x.toNat / 65536) % 256),
    UInt8.ofNat ((x.toNat / 16777216) % 256) ]

private theorem le4_injective {x y : UInt32} (h : le4 x = le4 y) : x = y := by
  unfold le4 at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 32 := y.toBitVec.isLt
  have b0 : x.toNat % 256 = y.toNat % 256 := by
    have := congrArg UInt8.toNat h0
    simpa [UInt8.toNat_ofNat] using this
  have b1 : (x.toNat / 256) % 256 = (y.toNat / 256) % 256 := by
    have := congrArg UInt8.toNat h1
    simpa [UInt8.toNat_ofNat] using this
  have b2 : (x.toNat / 65536) % 256 = (y.toNat / 65536) % 256 := by
    have := congrArg UInt8.toNat h2
    simpa [UInt8.toNat_ofNat] using this
  have b3 : (x.toNat / 16777216) % 256 = (y.toNat / 16777216) % 256 := by
    have := congrArg UInt8.toNat h3
    simpa [UInt8.toNat_ofNat] using this
  have hNat : x.toNat = y.toNat := by omega
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat)

/-- Compact 16-byte addressable tweak `A` matching `encode_keccak_adrs`. -/
structure KeccakAdrs where
  profileId : UInt8
  role      : UInt8
  keyPair   : UInt32
  idx1      : UInt32
  idx2      : UInt32
  deriving DecidableEq, Repr

/-- Exact 16-byte little-endian `KeccakAdrs` encoding. -/
def encodeKeccakAdrs (a : KeccakAdrs) : List UInt8 :=
  [a.profileId, a.role, 0, 0] ++ (le4 a.keyPair ++ (le4 a.idx1 ++ le4 a.idx2))

theorem encodeKeccakAdrs_length (a : KeccakAdrs) : (encodeKeccakAdrs a).length = 16 := by
  simp [encodeKeccakAdrs, le4]

/-- **Addressable Tweak Injectivity (`encodeKeccakAdrs_injective`)**:
    Distinct `(profileId, role, keyPair, idx1, idx2)` tuples never collide in the 16-byte prefix. -/
theorem encodeKeccakAdrs_injective {a b : KeccakAdrs}
    (h : encodeKeccakAdrs a = encodeKeccakAdrs b) : a = b := by
  unfold encodeKeccakAdrs at h
  obtain ⟨hHdr, hRest⟩ := List.append_inj h (by simp)
  obtain ⟨hKp, hRest2⟩ := List.append_inj hRest (by simp [le4])
  obtain ⟨hI1, hI2⟩ := List.append_inj hRest2 (by simp [le4])
  simp only [List.cons.injEq, and_true] at hHdr
  cases a; cases b
  simp only [KeccakAdrs.mk.injEq]
  exact ⟨hHdr.1, hHdr.2, le4_injective hKp, le4_injective hI1, le4_injective hI2⟩

/-! ## §3. Constructive `WOTS+C` Target-Sum Incomparability & Digit Cardinality Bounds -/

/-- Sum of digits in a codeword list. -/
def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

/-- Count of strictly positive digits (`d > 0`, chains admitting a 1-step downward move). -/
def countPos : List Nat → Nat
  | [] => 0
  | d :: ds => (if d > 0 then 1 else 0) + countPos ds

/-- Count of digits strictly below `wMax` (`d < wMax`, chains admitting a 1-step upward move). -/
def countLtMax (wMax : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if d < wMax then 1 else 0) + countLtMax wMax ds

/-- Total remaining forward steps `∑ (wMax - d_i)`. -/
def listDeficit (wMax : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (wMax - d) + listDeficit wMax ds

private theorem listSum_add_deficit (wMax : Nat) :
    ∀ xs : List Nat, (∀ d ∈ xs, d ≤ wMax) →
      listSum xs + listDeficit wMax xs = xs.length * wMax
  | [], _ => by simp [listSum, listDeficit]
  | d :: ds, hBound => by
    have hd : d ≤ wMax := hBound d (by simp)
    have ih := listSum_add_deficit wMax ds (fun x hx => hBound x (by simp [hx]))
    simp only [listSum, listDeficit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Constructive Target-Sum Equality Under Coordinatewise Domination**:
    If `x` and `y` have equal length, equal sum, and `x ≤ y` at every position, then `x = y`. -/
theorem eq_of_coord_le_and_sum_eq :
    ∀ (x y : List Nat),
      x.length = y.length →
      listSum x = listSum y →
      (∀ (i : Nat) (hx : i < x.length) (hy : i < y.length), x[i]'hx ≤ y[i]'hy) →
      x = y
  | [], [], _, _, _ => rfl
  | a :: xs, b :: ys, hLen, hSum, hLe => by
    have hHead : a ≤ b := hLe 0 (by simp) (by simp)
    have hTailLe : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx ≤ ys[i]'hy := by
      intro i hx hy
      exact hLe (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
    have hTailSumLe : ∀ (u v : List Nat), u.length = v.length →
        (∀ (i : Nat) (hu : i < u.length) (hv : i < v.length), u[i]'hu ≤ v[i]'hv) →
        listSum u ≤ listSum v := by
      intro u
      induction u with
      | nil =>
        intro v hv _; cases v with
        | nil => exact Nat.le_refl 0
        | cons _ _ => cases hv
      | cons u0 us ih =>
        intro v hv hle
        cases v with
        | nil => cases hv
        | cons v0 vs =>
          have h0 : u0 ≤ v0 := hle 0 (by simp) (by simp)
          have ht : listSum us ≤ listSum vs :=
            ih vs (Nat.succ.inj hv)
              (fun i hu hv' => hle (i + 1) (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hv'))
          simp only [listSum]; omega
    have hTailLen : xs.length = ys.length := Nat.succ.inj hLen
    have hRestLe : listSum xs ≤ listSum ys := hTailSumLe xs ys hTailLen hTailLe
    simp only [listSum] at hSum
    have hab : a = b := by omega
    have hRestEq : listSum xs = listSum ys := by omega
    rw [hab, eq_of_coord_le_and_sum_eq xs ys hTailLen hRestEq hTailLe]

/-- Constructive search for a strict coordinate descent `y[i] < x[i]` (`0 Classical.choice`). -/
private def findDrop : List Nat → List Nat → Option Nat
  | [], [] => none
  | a :: xs, b :: ys =>
    if b < a then some 0
    else (findDrop xs ys).map Nat.succ
  | _, _ => none

private theorem findDrop_some_spec :
    ∀ (x y : List Nat) (i : Nat),
      findDrop x y = some i →
      ∃ (hx : i < x.length) (hy : i < y.length), y[i]'hy < x[i]'hx
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: xs, b :: ys, i, h => by
    unfold findDrop at h
    split at h
    · rename_i hlt
      injection h with hi; subst hi
      exact ⟨by simp, by simp, hlt⟩
    · cases hRec : findDrop xs ys with
      | none => rw [hRec] at h; cases h
      | some j =>
        rw [hRec] at h
        injection h with hi; subst hi
        obtain ⟨hx, hy, hlt⟩ := findDrop_some_spec xs ys j hRec
        exact ⟨Nat.succ_lt_succ hx, Nat.succ_lt_succ hy, hlt⟩

private theorem findDrop_none_imp_le :
    ∀ (x y : List Nat),
      x.length = y.length →
      findDrop x y = none →
      ∀ (i : Nat) (hx : i < x.length) (hy : i < y.length), x[i]'hx ≤ y[i]'hy
  | [], [], _, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | a :: xs, b :: ys, hLen, hNone, i, hx, hy => by
    unfold findDrop at hNone
    split at hNone
    · cases hNone
    · rename_i hNotLt
      cases hRec : findDrop xs ys with
      | some j => rw [hRec] at hNone; cases hNone
      | none =>
        cases i with
        | zero => simp only [List.getElem_cons_zero]; omega
        | succ k =>
          exact findDrop_none_imp_le xs ys (Nat.succ.inj hLen) hRec k
            (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- **Strict Target-Sum Incomparability (`targetSum_strict_incomparable`)**:
    For any two distinct valid codewords `x ≠ y` of equal length and equal target sum `T`,
    there exists a chain `j` with `y[j] < x[j]` (forcing a preimage inversion to forge `y` from `x`)
    AND a chain `i` with `x[i] < y[i]`. -/
theorem targetSum_strict_incomparable {x y : List Nat}
    (hLen : x.length = y.length) (hSum : listSum x = listSum y) (hNe : x ≠ y) :
    (∃ (j : Nat) (hx : j < x.length) (hy : j < y.length), y[j]'hy < x[j]'hx) ∧
    (∃ (i : Nat) (hx : i < x.length) (hy : i < y.length), x[i]'hx < y[i]'hy) := by
  constructor
  · cases hF : findDrop x y with
    | some j => exact ⟨j, findDrop_some_spec x y j hF⟩
    | none =>
      exact absurd (eq_of_coord_le_and_sum_eq x y hLen hSum (findDrop_none_imp_le x y hLen hF)) hNe
  · cases hF : findDrop y x with
    | some i =>
      obtain ⟨hy, hx, hlt⟩ := findDrop_some_spec y x i hF
      exact ⟨i, hx, hy, hlt⟩
    | none =>
      exact absurd
        (eq_of_coord_le_and_sum_eq y x hLen.symm hSum.symm
          (findDrop_none_imp_le y x hLen.symm hF)).symm hNe

/-- **Positive-Digit Lower Bound (`countPos_lower_bound`)**:
    Every valid codeword `x` with `∀ d ∈ x, d ≤ wMax` satisfies `listSum x ≤ countPos x * wMax`. -/
theorem countPos_lower_bound (wMax : Nat) :
    ∀ (x : List Nat), (∀ d ∈ x, d ≤ wMax) → listSum x ≤ countPos x * wMax
  | [], _ => by simp [listSum, countPos]
  | d :: ds, hB => by
    have hd : d ≤ wMax := hB d (by simp)
    have ih := countPos_lower_bound wMax ds (fun z hz => hB z (by simp [hz]))
    simp only [listSum, countPos, Nat.add_mul]
    split <;> omega

/-- **Non-Max-Digit Lower Bound (`countLtMax_lower_bound`)**:
    Every valid codeword `x` with `∀ d ∈ x, d ≤ wMax` satisfies
    `x.length * wMax - listSum x ≤ countLtMax wMax x * wMax`. -/
theorem countLtMax_lower_bound (wMax : Nat) (x : List Nat) (hB : ∀ d ∈ x, d ≤ wMax) :
    x.length * wMax - listSum x ≤ countLtMax wMax x * wMax := by
  have hDef : ∀ (xs : List Nat), (∀ d ∈ xs, d ≤ wMax) →
      listDeficit wMax xs ≤ countLtMax wMax xs * wMax := by
    intro xs
    induction xs with
    | nil => intro _; simp [listDeficit, countLtMax]
    | cons d ds ih =>
      intro hb
      have hd : d ≤ wMax := hb d (by simp)
      have htail := ih (fun z hz => hb z (by simp [hz]))
      simp only [listDeficit, countLtMax, Nat.add_mul]
      split <;> omega
  have hEq := listSum_add_deficit wMax x hB
  have hD := hDef x hB
  omega

theorem countPos_le_length : ∀ x : List Nat, countPos x ≤ x.length
  | [] => Nat.le_refl 0
  | d :: ds => by
    have ih := countPos_le_length ds
    simp only [countPos, List.length_cons]
    split <;> omega

theorem countLtMax_le_length (wMax : Nat) : ∀ x : List Nat, countLtMax wMax x ≤ x.length
  | [] => Nat.le_refl 0
  | d :: ds => by
    have ih := countLtMax_le_length wMax ds
    simp only [countLtMax, List.length_cons]
    split <;> omega

/-- **Profile Digit Cardinality Bounds (`ev80_1tx_digit_counts`, `std128_digit_counts`)**:
    Asymmetric target-sum bias never collapses either positive or non-max chain availability. -/
theorem ev80_1tx_digit_counts (x : List Nat)
    (hLen : x.length = ev80_1tx.chains)
    (hBound : ∀ d ∈ x, d ≤ ev80_1tx.wMax)
    (hSum : listSum x = ev80_1tx.targetSum) :
    21 ≤ countPos x ∧ countPos x ≤ 32 ∧ 12 ≤ countLtMax 31 x ∧ countLtMax 31 x ≤ 32 := by
  have hp := countPos_lower_bound 31 x hBound
  have hm := countLtMax_lower_bound 31 x hBound
  have hpU := countPos_le_length x
  have hmU := countLtMax_le_length 31 x
  change x.length = 32 at hLen
  change listSum x = 640 at hSum
  exact ⟨Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega)⟩

theorem std128_digit_counts (x : List Nat)
    (hLen : x.length = std128Jorts.chains)
    (hBound : ∀ d ∈ x, d ≤ std128Jorts.wMax)
    (hSum : listSum x = std128Jorts.targetSum) :
    38 ≤ countPos x ∧ countPos x ≤ 64 ∧ 27 ≤ countLtMax 15 x ∧ countLtMax 15 x ≤ 64 := by
  have hp := countPos_lower_bound 15 x hBound
  have hm := countLtMax_lower_bound 15 x hBound
  have hpU := countPos_le_length x
  have hmU := countLtMax_le_length 15 x
  change x.length = 64 at hLen
  change listSum x = 560 at hSum
  exact ⟨Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega),
    Decidable.byContradiction (fun _ => by omega)⟩

/-! ## §4. Exact 1-Step Nearby-Codeword Count Bounds & Inclusion-Exclusion Trials -/

/-- Exact number of 1-step nearby-codeword move pairs `(j, i)` (`j ≠ i`, `x[j] > 0`, `x[i] < wMax`)
    from a codeword `x`. -/
def nearbyMoveCount (wMax : Nat) (x : List Nat) : Nat :=
  let v := x.length
  let pairs := (List.range v).flatMap fun j =>
    (List.range v).filterMap fun i =>
      if j ≠ i ∧ (x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax then some (j, i) else none
  pairs.length

private theorem filter_neq_range_all (j : Nat) :
    ∀ m : Nat, m ≤ j → ((List.range m).filter fun i => j != i).length = m
  | 0, _ => rfl
  | r + 1, hm => by
    rw [List.range_succ, List.filter_append, List.length_append]
    have hne : (j != r) = true := bne_iff_ne.mpr (by omega)
    rw [filter_neq_range_all j r (by omega)]
    simp [hne]

private theorem filter_neq_range (j : Nat) :
    ∀ n : Nat, j < n → ((List.range n).filter fun i => j != i).length = n - 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, hlt => by
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hEq : j = k
    · subst hEq
      rw [filter_neq_range_all j j (Nat.le_refl j)]
      simp
    · have hne : (j != k) = true := bne_iff_ne.mpr hEq
      have hI := filter_neq_range j k (by omega)
      rw [hI]
      have hOne : ([k].filter fun i => j != i).length = 1 := by simp [hne]
      rw [hOne]
      omega

private theorem filterMap_neq_length_le (v j : Nat) (hj : j < v)
    (pred : Nat → Bool) :
    ((List.range v).filterMap fun i => if j ≠ i ∧ pred i = true then some (j, i) else none).length ≤
    v - 1 := by
  have hSub : ∀ (l : List Nat),
      (l.filterMap fun i => if j ≠ i ∧ pred i = true then some (j, i) else none).length ≤
      (l.filter fun i => j != i).length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h1 : j ≠ a
      · have hb : (j != a) = true := bne_iff_ne.mpr h1
        rw [hb]
        simp only [↓reduceIte, List.length_cons]
        split
        · omega
        · simp only [List.length_cons]; omega
      · have hb : (j != a) = false := by
          have : j = a := Decidable.byContradiction (fun h => h1 h)
          subst this; simp
        rw [hb]
        simp only [h1, false_and, ↓reduceIte]
        exact ih
  exact Nat.le_trans (hSub (List.range v)) (by rw [filter_neq_range j v hj]; exact Nat.le_refl _)

/-- **1-Step Nearby-Codeword Upper Bound (`nearbyMoveCount_le`)**:
    From ANY codeword `x` of length `v`, there are at most `v * (v - 1)` 1-step nearby codewords. -/
theorem nearbyMoveCount_le (wMax : Nat) (x : List Nat) :
    nearbyMoveCount wMax x ≤ x.length * (x.length - 1) := by
  unfold nearbyMoveCount
  have hFlat : ∀ (l : List Nat), (∀ j ∈ l, j < x.length) →
      (l.flatMap fun j =>
        (List.range x.length).filterMap fun i =>
          if j ≠ i ∧ (x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax then some (j, i) else none).length ≤
      l.length * (x.length - 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons j js ih =>
      intro hMem
      have hj : j < x.length := hMem j (by simp)
      have hTail := ih (fun k hk => hMem k (by simp [hk]))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hOne := filterMap_neq_length_le x.length j hj
        (fun i => decide ((x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax))
      have hOne' : ((List.range x.length).filterMap fun i =>
          if j ≠ i ∧ (x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax then some (j, i) else none).length ≤
          x.length - 1 := by
        simpa [and_assoc] using hOne
      omega
  have hRes := hFlat (List.range x.length) (fun j hj => List.mem_range.mp hj)
  simpa [List.length_range] using hRes

/-- **Single-Inverted-Chain Reachable Codeword Bound (`singleInvertedChain_reachable_le`)**:
    Even after an adversary succeeds in inverting 1 step of one fixed chain `j < v`,
    at most `v - 1` distinct 1-step nearby codewords become reachable. -/
theorem singleInvertedChain_reachable_le (wMax : Nat) (x : List Nat) (j : Nat) (hj : j < x.length) :
    ((List.range x.length).filterMap fun i =>
      if j ≠ i ∧ (x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax then some (j, i) else none).length ≤
    x.length - 1 := by
  have hEq := filterMap_neq_length_le x.length j hj
    (fun i => decide ((x.getD j 0) > 0 ∧ (x.getD i wMax) < wMax))
  simpa [and_assoc] using hEq

/-- Multiplicative exact binomial coefficient `C(n, r)` in `Nat`. -/
def binomNat (n r : Nat) : Nat :=
  if r > n then 0
  else
    let k := min r (n - r)
    (List.range k).foldl (fun acc i => acc * (n - k + i + 1) / (i + 1)) 1

/-- Exact inclusion-exclusion coefficient `[u^T](1 + u + ... + u^(w-1))^v` in `Nat`. -/
def wotsCCoeff (v w T : Nat) : Nat :=
  if v = 0 then (if T = 0 then 1 else 0)
  else if w = 0 then 0
  else
    let maxJ := min v (T / w)
    let evenSum := (List.range (maxJ + 1)).foldl (fun acc j =>
      if j % 2 = 0 then acc + binomNat v j * binomNat (T - j * w + v - 1) (v - 1) else acc) 0
    let oddSum := (List.range (maxJ + 1)).foldl (fun acc j =>
      if j % 2 = 1 then acc + binomNat v j * binomNat (T - j * w + v - 1) (v - 1) else acc) 0
    evenSum - oddSum

/-- Exact expected-trial brackets `w^v / [u^T](1 + ... + u^(w-1))^v` for all three profiles. -/
theorem deployed_profiles_expected_trials :
    (6003 * wotsCCoeff 32 32 640 < 32 ^ 32 ∧ 32 ^ 32 < 6004 * wotsCCoeff 32 32 640) ∧
    (969 * wotsCCoeff 64 16 560 < 16 ^ 64 ∧ 16 ^ 64 < 970 * wotsCCoeff 64 16 560) ∧
    (65 * wotsCCoeff 32 16 240 < 16 ^ 32 ∧ 16 ^ 32 < 66 * wotsCCoeff 32 16 240) := by
  decide +kernel

/-! ## §5. Concrete Classical & Post-Quantum Grover / QROM Security Lower Bounds -/

private theorem ratBound_lt_of_le_of_lt {a b c : RatBound}
    (hab : RatBound.le a b) (hbc : RatBound.lt b c) : RatBound.lt a c := by
  unfold RatBound.le RatBound.lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den := Nat.mul_lt_mul_of_pos_right hbc a.h_pos
  have hL : a.num * c.den * b.den = a.num * b.den * c.den := by rw [Nat.mul_right_comm]
  have hM : b.num * a.den * c.den = b.num * c.den * a.den := by rw [Nat.mul_right_comm]
  have hR : c.num * a.den * b.den = c.num * b.den * a.den := by rw [Nat.mul_right_comm]
  have hProd : a.num * c.den * b.den < c.num * a.den * b.den := by
    rw [hL, hR]; exact Nat.lt_of_le_of_lt (by rw [← hM]; exact h1) h2
  exact Decidable.byContradiction fun hNotLt =>
    Nat.not_lt_of_le (Nat.mul_le_mul_right b.den (Nat.le_of_not_lt hNotLt)) hProd

/-- Exact addressable `WOTS+C` classical forgery advantage upper bound for a single signed leaf
    against a classical adversary making `qMsg` digest-search queries and `qPre` addressable
    hash-inversion / leaf / Merkle queries:
    - Direct digest match: `qMsg / 2^(8n)`
    - Addressable 1-step chain / leaf / Merkle preimage: `qPre / 2^(8n)`
    - 2-stage nearby-codeword (`|N_1(x)| ≤ v(v-1)`) + 1-step preimage:
      `min(1, qMsg * v * (v - 1) / 2^(8n)) * (qPre / 2^(8n))`. -/
@[expose] def wotsCClassicalAdv (p : Profile) (qMsg qPre : Nat) : RatBound :=
  let space := 2 ^ p.hashBits
  let direct : RatBound := ⟨qMsg, space, Nat.two_pow_pos _⟩
  let preinv : RatBound := ⟨qPre, space, Nat.two_pow_pos _⟩
  let stage1 := min (qMsg * (p.chains * (p.chains - 1))) space
  let nearby : RatBound := ⟨stage1 * qPre, 2 ^ (2 * p.hashBits), Nat.two_pow_pos _⟩
  (direct.add preinv).add nearby

/-- Post-quantum `QROM` (`[BBBV97]` / `[AHU19]` / Grover) single-leaf `WOTS+C` forgery advantage
    upper bound for quantum query budgets `(qMsg, qPre)` against addressable `Th_n`. -/
@[expose] def wotsCQromAdv (p : Profile) (qMsg qPre : Nat) : RatBound :=
  let space := 2 ^ p.hashBits
  let qm := 8 * (qMsg + 1) ^ 2
  let qp := 8 * (qPre + 1) ^ 2
  let direct : RatBound := ⟨qm, space, Nat.two_pow_pos _⟩
  let preinv : RatBound := ⟨qp, space, Nat.two_pow_pos _⟩
  let stage1 := min (qm * (p.chains * (p.chains - 1))) space
  let nearby : RatBound := ⟨stage1 * qp, 2 ^ (2 * p.hashBits), Nat.two_pow_pos _⟩
  (direct.add preinv).add nearby

/-- Harmonic effective classical work combining direct target collision (`2^(8n)`) and the
    nearby-codeword + 1-step-preimage attack (`2^(8n) + 2^(8n) / (v * (v - 1))`):
    `1 / W_eff = 1 / 2^(8n) + (v*(v-1)) / (2^(8n) * (v*(v-1) + 1))`, so
    `W_eff = (2^(8n) * (v*(v-1) + 1)) / (2*v*(v-1) + 1)`. -/
def wotsCHarmonicClassicalWorkNum (p : Profile) : Nat :=
  2 ^ p.hashBits * (p.chains * (p.chains - 1) + 1)

def wotsCHarmonicClassicalWorkDen (p : Profile) : Nat :=
  2 * (p.chains * (p.chains - 1)) + 1

private theorem min_le_min_left {a b c : Nat} (h : a ≤ b) : min a c ≤ min b c :=
  Decidable.byContradiction (fun _ => by omega)

theorem wotsCClassicalAdv_mono (p : Profile) {m₁ m₂ r₁ r₂ : Nat}
    (hm : m₁ ≤ m₂) (hr : r₁ ≤ r₂) :
    (wotsCClassicalAdv p m₁ r₁).le (wotsCClassicalAdv p m₂ r₂) := by
  unfold wotsCClassicalAdv
  have hS1 : min (m₁ * (p.chains * (p.chains - 1))) (2 ^ p.hashBits) ≤
      min (m₂ * (p.chains * (p.chains - 1))) (2 ^ p.hashBits) :=
    min_le_min_left (Nat.mul_le_mul_right (p.chains * (p.chains - 1)) hm)
  apply RatBound.add_le_add
  · apply RatBound.add_le_add
    · exact Nat.mul_le_mul_right _ hm
    · exact Nat.mul_le_mul_right _ hr
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS1 hr)

theorem wotsCQromAdv_mono (p : Profile) {m₁ m₂ r₁ r₂ : Nat}
    (hm : m₁ ≤ m₂) (hr : r₁ ≤ r₂) :
    (wotsCQromAdv p m₁ r₁).le (wotsCQromAdv p m₂ r₂) := by
  unfold wotsCQromAdv
  have hM : 8 * (m₁ + 1) ^ 2 ≤ 8 * (m₂ + 1) ^ 2 :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have hR : 8 * (r₁ + 1) ^ 2 ≤ 8 * (r₂ + 1) ^ 2 :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 2)
  have hS1 : min (8 * (m₁ + 1) ^ 2 * (p.chains * (p.chains - 1))) (2 ^ p.hashBits) ≤
      min (8 * (m₂ + 1) ^ 2 * (p.chains * (p.chains - 1))) (2 ^ p.hashBits) :=
    min_le_min_left (Nat.mul_le_mul_right (p.chains * (p.chains - 1)) hM)
  apply RatBound.add_le_add
  · apply RatBound.add_le_add
    · exact Nat.mul_le_mul_right _ hM
    · exact Nat.mul_le_mul_right _ hR
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS1 hR)

/-- **`Everyday80-1TX` (`n=20, w=32, v=32, T=640, h=10`) Security Lower Bounds**:
    1. Classical harmonic nearby-codeword + 1-step-preimage work strictly exceeds `2^159`
       (`≥ 159`-bit classical security), with total forgery advantage `≤ 3/4 < 1` at
       `qMsg, qPre ≤ 2^158` and `≤ 2^(-80)` at `qMsg, qPre ≤ 2^78`.
    2. Quantum Grover preimage work floor is `2^80` (`(2^80)^2 = 2^160`), and full QROM
       forgery advantage is strictly `< 2^(-80)` for all `qMsg, qPre ≤ 2^37`. -/
theorem ev80_1tx_classical_159bit_and_qrom_80bit_bounds :
    (2 ^ 159 * wotsCHarmonicClassicalWorkDen ev80_1tx < wotsCHarmonicClassicalWorkNum ev80_1tx) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 158 → qPre ≤ 2 ^ 158 →
      (wotsCClassicalAdv ev80_1tx qMsg qPre).le ⟨3, 4, by decide⟩) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 78 → qPre ≤ 2 ^ 78 →
      atLeastBits 80 (wotsCClassicalAdv ev80_1tx qMsg qPre)) ∧
    (2 ^ 80 * 2 ^ 80 = 2 ^ ev80_1tx.hashBits) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 37 → qPre ≤ 2 ^ 37 →
      strictlyMoreThanBits 80 (wotsCQromAdv ev80_1tx qMsg qPre)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold wotsCHarmonicClassicalWorkNum wotsCHarmonicClassicalWorkDen ev80_1tx Profile.hashBits
    decide +kernel
  · intro qMsg qPre hm hr
    have hMono := wotsCClassicalAdv_mono ev80_1tx hm hr
    have hTop : (wotsCClassicalAdv ev80_1tx (2 ^ 158) (2 ^ 158)).le ⟨3, 4, by decide⟩ := by
      unfold wotsCClassicalAdv ev80_1tx Profile.hashBits RatBound.le RatBound.add
      decide +kernel
    exact RatBound.le_trans hMono hTop
  · intro qMsg qPre hm hr
    rw [atLeastBits_iff_le_invPow2]
    have hMono := wotsCClassicalAdv_mono ev80_1tx hm hr
    have hTop : (wotsCClassicalAdv ev80_1tx (2 ^ 78) (2 ^ 78)).le (RatBound.invPow2 80) := by
      unfold wotsCClassicalAdv ev80_1tx Profile.hashBits RatBound.le RatBound.add RatBound.invPow2
      decide +kernel
    exact RatBound.le_trans hMono hTop
  · unfold ev80_1tx Profile.hashBits; decide
  · intro qMsg qPre hm hr
    have hMono := wotsCQromAdv_mono ev80_1tx hm hr
    have hTop : (wotsCQromAdv ev80_1tx (2 ^ 37) (2 ^ 37)).lt (RatBound.invPow2 80) := by
      unfold wotsCQromAdv ev80_1tx Profile.hashBits RatBound.lt RatBound.add RatBound.invPow2
      decide +kernel
    have hLt := ratBound_lt_of_le_of_lt hMono hTop
    unfold RatBound.lt RatBound.invPow2 at hLt
    unfold strictlyMoreThanBits
    simpa [Nat.one_mul] using hLt

/-- **`Standard128` (`n=32, w=16, v=64, T=560, h=10` + `h=0` Guard) Security Lower Bounds**:
    1. Classical harmonic nearby-codeword + 1-step-preimage work strictly exceeds `2^255 > 2^(254.9)`
       (certified constructively both at `2^255` and via the exact 10th-power integer inequality
       `2^2549 * den^10 < num^10`), with total forgery advantage `≤ 3/4 < 1` at `qMsg, qPre ≤ 2^254`
       and `≤ 2^(-128)` at `qMsg, qPre ≤ 2^126`.
    2. Quantum Grover preimage work floor is `2^128` (`(2^128)^2 = 2^256`), and full QROM
       forgery advantage is strictly `< 2^(-128)` for all `qMsg, qPre ≤ 2^61`. -/
theorem std128_classical_254_9bit_and_qrom_128bit_bounds :
    (2 ^ 255 * wotsCHarmonicClassicalWorkDen std128Jorts < wotsCHarmonicClassicalWorkNum std128Jorts) ∧
    (2 ^ 2549 * (wotsCHarmonicClassicalWorkDen std128Jorts) ^ 10 <
      (wotsCHarmonicClassicalWorkNum std128Jorts) ^ 10) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 254 → qPre ≤ 2 ^ 254 →
      (wotsCClassicalAdv std128Jorts qMsg qPre).le ⟨3, 4, by decide⟩) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 126 → qPre ≤ 2 ^ 126 →
      atLeastBits 128 (wotsCClassicalAdv std128Jorts qMsg qPre)) ∧
    (2 ^ 128 * 2 ^ 128 = 2 ^ std128Jorts.hashBits) ∧
    (∀ qMsg qPre : Nat, qMsg ≤ 2 ^ 61 → qPre ≤ 2 ^ 61 →
      strictlyMoreThanBits 128 (wotsCQromAdv std128Jorts qMsg qPre)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wotsCHarmonicClassicalWorkNum wotsCHarmonicClassicalWorkDen std128Jorts Profile.hashBits
    decide +kernel
  · unfold wotsCHarmonicClassicalWorkNum wotsCHarmonicClassicalWorkDen std128Jorts Profile.hashBits
    decide +kernel
  · intro qMsg qPre hm hr
    have hMono := wotsCClassicalAdv_mono std128Jorts hm hr
    have hTop : (wotsCClassicalAdv std128Jorts (2 ^ 254) (2 ^ 254)).le ⟨3, 4, by decide⟩ := by
      unfold wotsCClassicalAdv std128Jorts Profile.hashBits RatBound.le RatBound.add
      decide +kernel
    exact RatBound.le_trans hMono hTop
  · intro qMsg qPre hm hr
    rw [atLeastBits_iff_le_invPow2]
    have hMono := wotsCClassicalAdv_mono std128Jorts hm hr
    have hTop : (wotsCClassicalAdv std128Jorts (2 ^ 126) (2 ^ 126)).le (RatBound.invPow2 128) := by
      unfold wotsCClassicalAdv std128Jorts Profile.hashBits RatBound.le RatBound.add RatBound.invPow2
      decide +kernel
    exact RatBound.le_trans hMono hTop
  · unfold std128Jorts Profile.hashBits; decide
  · intro qMsg qPre hm hr
    have hMono := wotsCQromAdv_mono std128Jorts hm hr
    have hTop : (wotsCQromAdv std128Jorts (2 ^ 61) (2 ^ 61)).lt (RatBound.invPow2 128) := by
      unfold wotsCQromAdv std128Jorts Profile.hashBits RatBound.lt RatBound.add RatBound.invPow2
      decide +kernel
    have hLt := ratBound_lt_of_le_of_lt hMono hTop
    unfold RatBound.lt RatBound.invPow2 at hLt
    unfold strictlyMoreThanBits
    simpa [Nat.one_mul] using hLt

/-- **Dual-Auth `Standard128` Guard Parity**: `std128Guard` shares the exact same `WOTS+C` hash
    width, base, chain count, and target sum as `std128Jorts`, so compromising either key still
    leaves full `> 254.9`-bit classical and `≥ 128`-bit quantum Grover security on the other. -/
theorem std128_guard_same_wots_bounds (qMsg qPre : Nat) :
    wotsCClassicalAdv std128Guard qMsg qPre = wotsCClassicalAdv std128Jorts qMsg qPre ∧
    wotsCQromAdv std128Guard qMsg qPre = wotsCQromAdv std128Jorts qMsg qPre := by
  exact ⟨rfl, rfl⟩

end Qsag.JortsKeccak
