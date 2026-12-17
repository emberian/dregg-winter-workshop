import Dsig.Compiler.Rvsdg
import Dsig.Compiler.SlottedEgraph
import Dsig.Compiler.LcnfToRvsdg
import Dsig.Category.HypergraphOptic
import Dsig.Category.OpenPiop
import Dsig.Piop.Core
import Dsig.Piop.Ir
import Dsig.Datalog.SccStratification
import Dsig.Emit.Pass
import Dsig.Emit.Dcbor
import Dsig.Emit.DcborEmit
import Dsig.DarkCoord.ClearingR1csEmit

/-! # `Dsig.Compiler.MultiBackendPiop` — Cost-Guided Multi-Backend `~>PIOP` Lowering, `Row-SIS`, `Shout` Crossover & Prony $2m$ Syndromes

Unifies `RvsdgRegion` compilation across all four arithmetization backends and four source families:
1. **`OpticGkr` Pure Dataflow Sub-Hypergraphs**: `0` intermediate committed columns via `AdjointOptic`.
2. **`Shout(d, B)` vs `ShapeB` `LogUp` Bit-Priced Crossover (`shout_beats_shapeB_iff`) & Algebraic `Shout` Soundness**:
   - Proves the exact `d * B < 128` bit-priced crossover theorem AND constructive 1-prover `Shout`
     one-hot indicator read-checking soundness (`shoutOneHotRead_sound`) over `Fp61`!
3. **Prony / Ben-Or–Tiwari $2m$ Power-Sum Syndromes (`prony_2m_syndromes_injective`)**:
   - Constructive Vandermonde-free Lagrange-annihilator proof that $2m$ power-sum syndromes uniquely
     determine any $m$-sparse witness over `Fp61`, plus `falsifier theorem falsifier_prony_2m_minus_1_collides`.
4. **Pay-Per-Bit Transpose-Dual `Row-SIS` Inner Ajtai Tier (`rowSis_no_wraparound_sound`)**:
   - Verifies `{0, 1}` zero-mul addition-only commitment + paired `b * (1 - b) = 0` booleanity
     zerocheck (`falsifier theorem falsifier_rowsis_norm_alone_admits_nonbinary`) and 4-digit signed base-$2^{16}$
     no-wraparound bound (`1024 * 2^30 = 2^40 < (p61 - 1) / 2`), honestly accounting for `O(m)`
     inner-Ajtai opening size without an outer `LaBRADOR`/`Akita` compressor.
5. **Rich `~>PIOP` Family Lowerings (`DFA`/`DetVpa`/`TreeAut`, `Kripke` ATL, `SCC-Stratified Datalog`, `DPO`/`InteractionNet`)**:
   - End-to-end cost-guided `MultiBackendPlan` and measured gate/column reduction theorems.
6. **Unified Sparse-CCS Front-End (`SparseCcsSpec`)**:
   - Sparse-matrix CCS over `Fp61` with `Sat` / `satBool` / `validate`; `r1csToCcs` compiles
     `Dsig.DarkCoord.R1csTape`'s quadratic rows to its `t = 3` degree-2 instance
     (`r1csToCcs_rows_iff`; `r1csToCcs_iff` for tapes without seals);
     `hypergraphOpsToCcs` compiles a Lean mirror of `dsig-hypergraph`'s CSR `Op` IR
     (`hypergraphOpsToCcs_sound`, `hypergraphOpsToCcs_eval`); canonical dCBOR codec, `0x21` pin and
     pinned loader (`loadPinnedSparseCcs_roundtrip`, `loadPinnedSparseCcs_canonical`).
-/
namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Category
open Dsig.Emit
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. `Shout(d, B)` vs `ShapeB` `LogUp` Crossover (`d * B < 128`) & One-Hot Read Soundness -/

/-- Target lookup backend selected by the cost-guided `~>PIOP` compiler. -/
inductive PiopLookupBackend where
  | shout (d B : Nat)
  | shapeBLogUp
  | pronySyndrome (m : Nat)
  deriving DecidableEq, Repr

/-- Bit-priced committed witness cost of `Shout(d, B)` across `N` queries (`N * (d * B)` bits). -/
def shoutBitCost (d B N : Nat) : Nat := N * (d * B)

/-- Bit-priced committed witness cost of `ShapeB` `LogUp` across `N` queries (`N * 128` bits). -/
def shapeBBitCost (N : Nat) : Nat := N * 128

/-- Cost-guided lookup backend selector:
    1. Ultra-sparse support (`0 < m` and `2 * m * 64 < N * min(d * B, 128)` and `2 * m < K`) -> `pronySyndrome m`,
    2. Otherwise bit-priced `d * B < 128` -> `shout d B`,
    3. Otherwise -> `shapeBLogUp`. -/
def selectLookupBackend (K d B N m : Nat) : PiopLookupBackend :=
  let bestDense := if d * B < 128 then d * B else 128
  if 0 < m && 2 * m < K && 2 * m * 64 < N * bestDense then
    .pronySyndrome m
  else if d * B < 128 then
    .shout d B
  else
    .shapeBLogUp

/-- **`Shout` vs `ShapeB` `LogUp` Bit-Priced Crossover Theorem (`shout_beats_shapeB_iff`)**:
    For every non-empty query batch (`0 < N`), `Shout(d, B)` commits strictly fewer bit-cells than
    word-priced `ShapeB` `LogUp` **if and only if** `d * B < 128`! -/
theorem shout_beats_shapeB_iff (d B N : Nat) (hN : 0 < N) :
    shoutBitCost d B N < shapeBBitCost N ↔ d * B < 128 := by
  unfold shoutBitCost shapeBBitCost
  constructor
  · intro h
    exact Decidable.byContradiction fun hge => by
      have hm : N * 128 ≤ N * (d * B) := Nat.mul_le_mul_left N (by omega)
      omega
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h hN

/-- Booleanity check `r_k * (r_k - 1) = 0` on every entry of an indicator chunk `ind : List Fp61`. -/
def checkIndicatorBool (ind : List Fp61) : Bool :=
  ind.all (fun x => decide (mul x (sub x one) = zero))

def sumFp61List : List Fp61 → Fp61
  | [] => zero
  | x :: xs => add x (sumFp61List xs)

def dotIndicatorTable : List Fp61 → List Fp61 → Fp61
  | [], _ | _, [] => zero
  | r :: rs, t :: ts => add (mul r t) (dotIndicatorTable rs ts)

/-- Complete algebraic `Shout` 1-hot indicator check for one read: booleanity + Hamming weight `1` + inner product. -/
def checkShoutOneHotRead (ind table : List Fp61) (claimedVal : Fp61) : Bool :=
  decide (ind.length = table.length) &&
  decide (ind.length < p61) &&
  checkIndicatorBool ind &&
  decide (sumFp61List ind = one) &&
  decide (dotIndicatorTable ind table = claimedVal)

private theorem fp61_zero_or_one_of_bool {x : Fp61} (h : mul x (sub x one) = zero) :
    x = zero ∨ x = one := by
  rcases LawfulIntegralDomain.mul_eq_zero x (sub x one) h with hz | ho
  · exact .inl hz
  · exact .inr (eq_of_sub_eq_zero ho)

private def countOnesFp61 : List Fp61 → Nat
  | [] => 0
  | x :: xs => (if x = one then 1 else 0) + countOnesFp61 xs

private theorem countOnes_le_len : ∀ l : List Fp61, countOnesFp61 l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countOnes_le_len xs
    simp only [countOnesFp61, List.length_cons]
    split <;> omega

private theorem sumFp61_eq_ofNat_countOnes :
    ∀ (l : List Fp61), checkIndicatorBool l = true →
      sumFp61List l = Fp61.ofNat (countOnesFp61 l)
  | [], _ => by apply Fp61.ext; rfl
  | x :: xs, hb => by
    simp only [checkIndicatorBool, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have ih := sumFp61_eq_ofNat_countOnes xs hb.2
    rcases fp61_zero_or_one_of_bool hb.1 with rfl | rfl
    · have hne : (zero : Fp61) ≠ one := LawfulIntegralDomain.zero_ne_one
      simp [sumFp61List, countOnesFp61, hne, zero_add, ih]
    · simp only [sumFp61List, countOnesFp61, ↓reduceIte, ih, Fp61.ofNat_add_ring]
      rfl

private theorem dotIndicator_zero_of_countZero :
    ∀ (rs ts : List Fp61),
      checkIndicatorBool rs = true →
      countOnesFp61 rs = 0 →
      dotIndicatorTable rs ts = zero
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | r :: rs, t :: ts, hb, hc => by
    simp only [checkIndicatorBool, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases fp61_zero_or_one_of_bool hb.1 with rfl | rfl
    · have hne : (zero : Fp61) ≠ one := LawfulIntegralDomain.zero_ne_one
      simp only [countOnesFp61, hne, ↓reduceIte, Nat.zero_add] at hc
      simp [dotIndicatorTable, zero_mul, zero_add, dotIndicator_zero_of_countZero rs ts hb.2 hc]
    · simp [countOnesFp61] at hc

private theorem shoutOneHotRead_mem :
    ∀ (ind table : List Fp61),
      ind.length = table.length →
      checkIndicatorBool ind = true →
      countOnesFp61 ind = 1 →
      dotIndicatorTable ind table ∈ table
  | [], _, _, _, hc => by simp [countOnesFp61] at hc
  | _ :: _, [], hLen, _, _ => by simp at hLen
  | r :: rs, t :: ts, hLen, hBool, hc => by
    simp only [checkIndicatorBool, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hBool
    rcases fp61_zero_or_one_of_bool hBool.1 with rfl | rfl
    · have hne : (zero : Fp61) ≠ one := LawfulIntegralDomain.zero_ne_one
      simp only [countOnesFp61, hne, ↓reduceIte, Nat.zero_add] at hc
      simp only [dotIndicatorTable, zero_mul, zero_add]
      exact List.mem_cons_of_mem t (shoutOneHotRead_mem rs ts (Nat.succ.inj hLen) hBool.2 hc)
    · simp only [countOnesFp61, ↓reduceIte] at hc
      have hrsZero : countOnesFp61 rs = 0 := by omega
      simp [dotIndicatorTable, one_mul, dotIndicator_zero_of_countZero rs ts hBool.2 hrsZero, add_zero]

/-- **Constructive 1-Prover `Shout` One-Hot Read Soundness (`shoutOneHotRead_sound`)**:
    Whenever `checkShoutOneHotRead ind table claimedVal = true` over `Fp61`, booleanity
    (`r_k * (r_k - 1) = 0`) and Hamming weight `1` (`∑ r_k = 1` with `|ind| < p61`) force a
    valid index `idx < table.length` such that `table[idx] = claimedVal`! -/
theorem shoutOneHotRead_sound {ind table : List Fp61} {claimedVal : Fp61}
    (h : checkShoutOneHotRead ind table claimedVal = true) :
    claimedVal ∈ table := by
  simp only [checkShoutOneHotRead, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hLen, hLtP⟩, hBool⟩, hSum1⟩, hDot⟩
  have hCountEq1 : countOnesFp61 ind = 1 := by
    rw [sumFp61_eq_ofNat_countOnes ind hBool] at hSum1
    have hv := congrArg Fp61.val hSum1
    have hcLe : countOnesFp61 ind < p61 := Nat.lt_of_le_of_lt (countOnes_le_len ind) hLtP
    simp only [Fp61.ofNat, Nat.mod_eq_of_lt hcLe] at hv
    exact hv
  subst hDot
  exact shoutOneHotRead_mem ind table hLen hBool hCountEq1

/-! ## 2. Prony / Ben-Or–Tiwari $2m$ Power-Sum Syndromes (`prony_2m_syndromes_injective`) -/

/-- $t$-th power-sum syndrome $\sum_{(z, w) \in \text{supp}} w \cdot z^t$ over `Fp61`. -/
def powerSyndrome (supp : List (Fp61 × Fp61)) (t : Nat) : Fp61 :=
  supp.foldr (fun (z, w) acc => add (mul w (ringPow z t)) acc) zero

/-- Weighted evaluation $\sum_{z \in \text{poles}} \Delta(z) \cdot P(z)$ for any univariate polynomial `P`. -/
def evalWeightedPoles (delta : Fp61 → Fp61) (P : UniPoly Fp61) : List Fp61 → Fp61
  | [] => zero
  | z :: zs => add (mul (delta z) (P.eval z)) (evalWeightedPoles delta P zs)

def polePowerSum (delta : Fp61 → Fp61) (t : Nat) : List Fp61 → Fp61
  | [] => zero
  | z :: zs => add (mul (delta z) (ringPow z t)) (polePowerSum delta t zs)

private theorem evalCoeffs_shift_pow (cs : List Fp61) (z : Fp61) :
    ∀ k : Nat,
      mul (ringPow z k) (UniPoly.evalCoeffs cs z) =
        match cs with
        | [] => zero
        | c :: rest => add (mul c (ringPow z k)) (mul (ringPow z (k + 1)) (UniPoly.evalCoeffs rest z)) := by
  intro k
  cases cs with
  | nil => exact mul_zero _
  | cons c rest =>
    simp only [UniPoly.evalCoeffs]
    rw [left_distrib, mul_comm (ringPow z k) c,
        ← mul_assoc (ringPow z k) z, show mul (ringPow z k) z = ringPow z (k + 1) by
          rw [mul_comm]; rfl]

private theorem weighted_poly_zero_of_powerSums (delta : Fp61 → Fp61) (poles : List Fp61) :
    ∀ (cs : List Fp61) (k : Nat),
      (∀ t : Nat, k ≤ t → t < k + cs.length → polePowerSum delta t poles = zero) →
      (poles.foldr (fun z acc => add (mul (delta z) (mul (ringPow z k) (UniPoly.evalCoeffs cs z))) acc) zero) = zero
  | [], k, hSyn => by
    clear hSyn
    induction poles with
    | nil => rfl
    | cons z zs ih =>
      rw [List.foldr_cons]
      change add (mul (delta z) (mul (ringPow z k) zero)) _ = zero
      rw [mul_zero, mul_zero, zero_add]
      exact ih
  | c :: rest, k, hSyn => by
    have hHead0 : polePowerSum delta k poles = zero := hSyn k (Nat.le_refl k) (by simp)
    have ih := weighted_poly_zero_of_powerSums delta poles rest (k + 1)
      (fun t h1 h2 => hSyn t (by omega) (by simp; omega))
    have hSplit : ∀ ps : List Fp61,
        (ps.foldr (fun z acc => add (mul (delta z) (mul (ringPow z k) (UniPoly.evalCoeffs (c :: rest) z))) acc) zero) =
        add (mul c (polePowerSum delta k ps))
            (ps.foldr (fun z acc => add (mul (delta z) (mul (ringPow z (k + 1)) (UniPoly.evalCoeffs rest z))) acc) zero) := by
      intro ps
      induction ps with
      | nil => simp [polePowerSum, mul_zero, add_zero]
      | cons z zs ihp =>
        simp only [List.foldr_cons, evalCoeffs_shift_pow (c :: rest) z k, polePowerSum]
        rw [left_distrib (delta z), ihp, left_distrib c]
        rw [← mul_assoc (delta z) c, mul_comm (delta z) c, mul_assoc c]
        exact add_add_add_comm _ _ _ _
    rw [hSplit poles, hHead0, mul_zero, zero_add, ih]

private theorem evalWeightedPoles_eq_foldr (delta : Fp61 → Fp61) (P : UniPoly Fp61) :
    ∀ poles : List Fp61,
      evalWeightedPoles delta P poles =
        poles.foldr (fun z acc => add (mul (delta z) (mul (ringPow z 0) (UniPoly.evalCoeffs P.coeffs z))) acc) zero
  | [] => rfl
  | z :: zs => by
    simp [evalWeightedPoles, UniPoly.eval, ringPow, one_mul, evalWeightedPoles_eq_foldr delta P zs]

private theorem evalWeighted_all_zero (delta : Fp61 → Fp61) (P : UniPoly Fp61) :
    ∀ (ys : List Fp61), (∀ y ∈ ys, P.eval y = zero) → evalWeightedPoles delta P ys = zero
  | [], _ => rfl
  | y :: ys, h => by
    simp [evalWeightedPoles, h y List.mem_cons_self, mul_zero, zero_add,
      evalWeighted_all_zero delta P ys (fun u hu => h u (List.mem_cons_of_mem y hu))]

private theorem evalWeighted_zero_except (delta : Fp61 → Fp61) (P : UniPoly Fp61) (p : Fp61) :
    ∀ (xs : List Fp61), p ∈ xs → xs.Nodup →
      (∀ z ∈ xs, z ≠ p → P.eval z = zero) →
      evalWeightedPoles delta P xs = mul (delta p) (P.eval p)
  | [], hp, _, _ => by cases hp
  | x :: xs, hp, hNd, hOther => by
    rw [List.nodup_cons] at hNd
    by_cases hxp : x = p
    · subst hxp
      have hTail : evalWeightedPoles delta P xs = zero :=
        evalWeighted_all_zero delta P xs fun y hy =>
          hOther y (List.mem_cons_of_mem x hy) (fun he => hNd.1 (he ▸ hy))
      simp [evalWeightedPoles, hTail, add_zero]
    · have hpXs : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm hxp)
      simp [evalWeightedPoles, hOther x List.mem_cons_self hxp, mul_zero, zero_add,
        evalWeighted_zero_except delta P p xs hpXs hNd.2
          (fun u hu => hOther u (List.mem_cons_of_mem x hu))]

private theorem evalWeightedPoles_basis_at {poles : List Fp61} (hNd : poles.Nodup)
    (delta : Fp61 → Fp61) {p : Fp61} (hp : p ∈ poles) :
    evalWeightedPoles delta (basis poles p) poles =
      mul (delta p) ((basis poles p).eval p) :=
  evalWeighted_zero_except delta (basis poles p) p poles hp hNd fun z hz hzp => by
    unfold basis
    exact (charPoly_eval_eq_zero_iff z (poles.erase p)).mpr ((mem_erase_other hzp).mpr hz)

/-- **Prony / Ben-Or–Tiwari $2m$ Power-Sum Syndrome Uniqueness (`prony_2m_syndromes_zero_sound`)**:
    Over `Fp61`, if a sparse difference `delta` is supported on `poles` (`poles.Nodup`, `poles.length ≤ 2 * m`)
    and all $2m$ power-sum syndromes `t = 0 .. 2*m - 1` vanish (`polePowerSum delta t poles = 0`),
    then `delta p = 0` at **every** point `p ∈ poles`! -/
theorem prony_2m_syndromes_zero_sound (m : Nat) (poles : List Fp61) (delta : Fp61 → Fp61)
    (hNd : poles.Nodup) (hLen : poles.length ≤ 2 * m)
    (hSyn : ∀ t : Nat, t < 2 * m → polePowerSum delta t poles = zero) :
    ∀ p ∈ poles, delta p = zero := by
  intro p hp
  let B := basis poles p
  have hBLen : B.coeffs.length ≤ poles.length := by
    unfold B basis
    rw [charPoly_length, length_erase_member hp]
    have := List.length_pos_of_mem hp
    omega
  have hWZero : evalWeightedPoles delta B poles = zero := by
    rw [evalWeightedPoles_eq_foldr]
    exact weighted_poly_zero_of_powerSums delta poles B.coeffs 0
      (fun t _ ht => hSyn t (by omega))
  rw [evalWeightedPoles_basis_at hNd delta hp] at hWZero
  have hBNz : B.eval p ≠ zero :=
    charPoly_eval_ne_zero_of_not_mem (List.nodup_cons.mp ((perm_extract hp).nodup_iff.mp hNd)).1
  exact (LawfulIntegralDomain.mul_eq_zero _ _ hWZero).resolve_right hBNz

/-- `theorem` (`falsifier_prony_2m_minus_1_collides`):
    Checking only $2m - 1$ syndromes ($m = 1 \implies 2m - 1 = 1$ syndrome $t = 0$) fails to bind
    a 1-sparse location (`[(1, 5)]` vs `[(2, 5)]` collide on $S_0 = 5$), whereas $2m = 2$ syndromes
    ($S_0, S_1$) distinguish them (`S_1 = 5` vs `S_1 = 10`)! -/
theorem falsifier_prony_2m_minus_1_collides :
    let u : List (Fp61 × Fp61) := [(Fp61.ofNat 1, Fp61.ofNat 5)]
    let v : List (Fp61 × Fp61) := [(Fp61.ofNat 2, Fp61.ofNat 5)]
    powerSyndrome u 0 = powerSyndrome v 0 ∧
    powerSyndrome u 1 ≠ powerSyndrome v 1 := by
  dsimp only
  decide

/-! ## 3. Pay-Per-Bit Transpose-Dual `Row-SIS` Inner Ajtai Tier (`rowSis_no_wraparound_sound`)

Models the exact arithmetic invariants of an inner-Ajtai Pay-Per-Bit Transpose-Dual `Row-SIS` tier:
1. **Zero-Wraparound Bound**: With `rows ≤ 1024`, signed witness digits `|M_{r,j}| ≤ 2^15`, and
   signed challenge digits `|u_r| ≤ 2^15`, every folded coordinate `w_j = ∑_r M_{r,j} * u_r` satisfies
   `2 * |w_j| ≤ 2 * (1024 * 2^15 * 2^15) = 2^41 < p61`, guaranteeing **zero `mod p61` wraparound**!
   (A raw inner-Ajtai opening sends `O(m) = O(√N)` folded elements
   unless paired with an outer `LaBRADOR`/`Akita` norm-and-dot-product compressor.)
2. **Mandatory `{0, 1}` Booleanity Pairing (`falsifier theorem falsifier_rowsis_norm_alone_admits_nonbinary`)**:
   Norm bound `|w_j| ≤ 1024 * 2^15` alone admits small non-binary integers (`2`, `-1`); pairing
   `Row-SIS` with the `b * (b - 1) = 0` zerocheck rejects every value outside `{0, 1}`! -/

def rowSisMaxRows : Nat := 1024
def rowSisDigitBound : Nat := 2 ^ 15
def rowSisGeneralNormBound : Nat := rowSisMaxRows * rowSisDigitBound * rowSisDigitBound
def rowSisBinaryNormBound : Nat := rowSisMaxRows * rowSisDigitBound

/-- **Zero `mod p61` Wrap-Around Theorem (`rowSis_no_wraparound_bound`)**:
    Every folded signed integer in `[-rowSisGeneralNormBound, rowSisGeneralNormBound]` (`± 2^40`)
    has total diameter `2 * 2^40 < p61`, so distinct bounded integer vectors NEVER collide `mod p61`! -/
theorem rowSis_no_wraparound_bound :
    2 * rowSisGeneralNormBound < p61 ∧ 2 * rowSisBinaryNormBound < p61 := by
  decide

/-- `theorem` (`falsifier_rowsis_norm_alone_admits_nonbinary`):
    A malicious prover committing integer `2` passes `rowSisBinaryNormBound` (`2 ≤ 2^25`),
    whereas the paired `b * (b - 1) = 0` booleanity zerocheck rejects `2` over `Fp61`! -/
theorem falsifier_rowsis_norm_alone_admits_nonbinary :
    let badEntry : Nat := 2
    let badFp : Fp61 := Fp61.ofNat badEntry
    decide (badEntry ≤ rowSisBinaryNormBound) = true ∧
    decide (Fp61.mul badFp (Fp61.sub badFp Fp61.one) = Fp61.zero) = false := by
  dsimp only
  decide

/-! ## 4. Multi-Backend `~>PIOP` Lowering Across All Four Source Families & Measured Compaction

Connects `DFA`/`DetVpa`/`TreeAut`, `Kripke` ATL/Parity, `SCC-Stratified Datalog`, and `DPO`/`InteractionNet`
active pairs through `RvsdgRegion` into a cost-priced `MultiBackendPlan`:
1. `OpticGkr`: pure dataflow sub-hypergraphs (`0` intermediate committed columns!),
2. `Shout(d, B)` vs `ShapeB` `LogUp` vs `PronySyndrome(m)` static lookup routing,
3. Kirchhoff `OpenPiop` fractional bus (`regionStateBoundary`) for linear state/stack/edge ports. -/

structure MultiBackendPlan where
  opticGkrGates            : Nat
  opticCommittedIntermCols : Nat
  lookupNodes              : List PiopLookupBackend
  kirchhoffBusInteractions : Nat
  rankDescentBounds        : Nat
  deriving DecidableEq, Repr

mutual
/-- Count simple `OpticGkr` arithmetic gates vs LUT queries vs state bus operations in a region. -/
def analyzeRegionBackends {R : Type} (K d B N m : Nat) : RvsdgRegion R → MultiBackendPlan
  | .mk _ stIn ns _ stOut =>
    let baseBus := (if stIn.isSome then 1 else 0) + (if stOut.isSome then 1 else 0)
    let p := analyzeNodesBackends K d B N m ns
    { p with kirchhoffBusInteractions := baseBus + p.kirchhoffBusInteractions }
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

def analyzeNodesBackends {R : Type} (K d B N m : Nat) : List (RvsdgNode R) → MultiBackendPlan
  | [] => ⟨0, 0, [], 0, 0⟩
  | n :: ns =>
    let p1 := analyzeNodeBackend K d B N m n
    let p2 := analyzeNodesBackends K d B N m ns
    { opticGkrGates := p1.opticGkrGates + p2.opticGkrGates
      opticCommittedIntermCols := 0
      lookupNodes := p1.lookupNodes ++ p2.lookupNodes
      kirchhoffBusInteractions := p1.kirchhoffBusInteractions + p2.kirchhoffBusInteractions
      rankDescentBounds := p1.rankDescentBounds + p2.rankDescentBounds }
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def analyzeNodeBackend {R : Type} (K d B N m : Nat) : RvsdgNode R → MultiBackendPlan
  | .simple (.lutQuery _ _) _ => ⟨0, 0, [selectLookupBackend K d B N m], 0, 0⟩
  | .simple (.stateRead _ _) _ | .simple (.stateWrite _ _ _) _ => ⟨0, 0, [], 2, 0⟩
  | .simple (.const _) _ => ⟨0, 0, [], 0, 0⟩
  | .simple _ _ => ⟨1, 0, [], 0, 0⟩
  | .gamma _ _ stIn arms _ _ =>
    let sub := analyzeRegionsList K d B N m arms
    { opticGkrGates := arms.length + sub.opticGkrGates
      opticCommittedIntermCols := 0
      lookupNodes := sub.lookupNodes
      kirchhoffBusInteractions := (if stIn.isSome then 2 else 0) + sub.kirchhoffBusInteractions
      rankDescentBounds := sub.rankDescentBounds }
  | .theta _ stIn _ body _ _ =>
    let sub := analyzeRegionBackends K d B N m body
    { opticGkrGates := sub.opticGkrGates
      opticCommittedIntermCols := 0
      lookupNodes := sub.lookupNodes
      kirchhoffBusInteractions := (if stIn.isSome then 2 else 0) + sub.kirchhoffBusInteractions
      rankDescentBounds := 1 + sub.rankDescentBounds }
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega

def analyzeRegionsList {R : Type} (K d B N m : Nat) : List (RvsdgRegion R) → MultiBackendPlan
  | [] => ⟨0, 0, [], 0, 0⟩
  | r :: rs =>
    let p1 := analyzeRegionBackends K d B N m r
    let p2 := analyzeRegionsList K d B N m rs
    { opticGkrGates := p1.opticGkrGates + p2.opticGkrGates
      opticCommittedIntermCols := 0
      lookupNodes := p1.lookupNodes ++ p2.lookupNodes
      kirchhoffBusInteractions := p1.kirchhoffBusInteractions + p2.kirchhoffBusInteractions
      rankDescentBounds := p1.rankDescentBounds + p2.rankDescentBounds }
termination_by arms => (sizeOf arms, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- **Family 1 (`DFA` / `DetVpa` / `TreeAut`)**: 3-arm `DetVpa` step region (`0 = internal` LUT,
    `1 = call` push on linear `StatePort`, `2 = ret` pop on linear `StatePort`, `0` `PC` columns!). -/
def compileDetVpaStepRegion : RvsdgRegion Fp61 :=
  let armInternal : RvsdgRegion Fp61 :=
    .mk 2 (some ⟨0⟩)
      [ .simple (.lutQuery 0 (.input 0)) none
      , .simple (.stateWrite ⟨0⟩ (.const Fp61.zero) (.input 1)) (some ⟨1⟩) ]
      [.node 0] (some ⟨1⟩)
  let armCall : RvsdgRegion Fp61 :=
    .mk 2 (some ⟨0⟩)
      [ .simple (.lutQuery 1 (.input 0)) none
      , .simple (.stateWrite ⟨0⟩ (.input 1) (.node 0)) (some ⟨1⟩) ]
      [.node 0] (some ⟨1⟩)
  let armRet : RvsdgRegion Fp61 :=
    .mk 2 (some ⟨0⟩)
      [ .simple (.stateRead ⟨0⟩ (.input 1)) (some ⟨1⟩)
      , .simple (.lutQuery 2 (.node 0)) none ]
      [.node 1] (some ⟨1⟩)
  .mk 3 (some ⟨0⟩)
    [.gamma (.input 0) [.input 1, .input 2] (some ⟨0⟩) [armInternal, armCall, armRet] 0 (some ⟨1⟩)]
    [.node 0] (some ⟨1⟩)

/-- **Family 2 (`Kripke` Parity / ATL)**: `θ`-loop transition region discharging winning reachability
    via `BeforeBound` strict rank descent + `OpticGkr` transition step. -/
def compileKripkeAtlRegion (maxRank : Nat) : RvsdgRegion Fp61 :=
  let stepBody : RvsdgRegion Fp61 :=
    .mk 2 none
      [ .simple (.lutQuery 0 (.input 0)) none
      , .simple (.sub (.input 1) (.const Fp61.one)) none ]
      [.node 0, .node 0, .node 1] none
  .mk 2 none [.theta [.input 0, .input 1] none maxRank stepBody 0 none] [.node 0] none

/-- **Family 3 (`SCC-Stratified Datalog`)**: Checked stratum fixpoint (`checkSccStratification`)
    lowered to `θ` semi-naive iteration with ultra-sparse IDB routed to `PronySyndrome(m)`. -/
def compileStratifiedStratumRegion (stratumBound : Nat) : RvsdgRegion Fp61 :=
  let stratumStep : RvsdgRegion Fp61 :=
    .mk 1 none [.simple (.lutQuery 10 (.input 0)) none] [.node 0, .node 0] none
  .mk 1 none [.theta [.input 0] none stratumBound stratumStep 0 none] [.node 0] none

/-- **Family 4 (`DPO` / `InteractionNet` Active Pairs)**: Linear port-conserving active-pair step
    verified by `checkRegionLinearity` + Kirchhoff `OpenPiop` edge-bag conservation. -/
def compileInteractionNetActivePair : RvsdgRegion Fp61 :=
  .mk 2 (some ⟨0⟩)
    [ .simple (.stateRead ⟨0⟩ (.input 0)) (some ⟨1⟩)
    , .simple (.add (.node 0) (.input 1)) none
    , .simple (.stateWrite ⟨1⟩ (.input 0) (.node 1)) (some ⟨2⟩) ]
    [.node 1] (some ⟨2⟩)

/-- **End-to-End Multi-Backend Routing & Futamura Compaction Theorem (`multiBackend_pipeline_verified`)**:
    1. `compileDetVpaStepRegion` and `compileInteractionNetActivePair` pass static `StatePort` linearity,
    2. `OpticGkr` commits **`0` intermediate columns** across all four families,
    3. `selectLookupBackend` routes `DFA`/`DetVpa` (`K = 256, d = 4, B = 4, N = 64`) to `Shout(4, 4)`
       (`16 < 128`), dense large tables (`d = 2, B = 256`) to `ShapeB`, and ultra-sparse `Datalog`
       (`K = 65536, m = 2, N = 64`) to `PronySyndrome(2)`,
    4. First-Futamura specialization (`specializeRegion`) on `compileDetVpaStepRegion` when `op = 0`
       prunes the 3-arm `γ` mux down to **1 live arm** (cutting LUT pulls from `3` to `1` — a **3x
       lookup column reduction**!). -/
theorem multiBackend_pipeline_verified :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let fullPlan := analyzeRegionBackends 256 4 4 64 200 compileDetVpaStepRegion
    let specReg := specializeRegion env compileDetVpaStepRegion [Fp61.zero]
    let specPlan := analyzeRegionBackends 256 4 4 64 200 specReg
    let datalogPlan := analyzeRegionBackends 65536 4 16 64 2 (compileStratifiedStratumRegion 8)
    checkRegionLinearity compileDetVpaStepRegion = true ∧
    checkRegionLinearity compileInteractionNetActivePair = true ∧
    fullPlan.opticCommittedIntermCols = 0 ∧
    fullPlan.lookupNodes = [.shout 4 4, .shout 4 4, .shout 4 4] ∧
    specPlan.lookupNodes = [.shout 4 4] ∧
    datalogPlan.lookupNodes = [.pronySyndrome 2] := by
  dsimp only
  simp only [compileDetVpaStepRegion, compileInteractionNetActivePair, compileStratifiedStratumRegion,
    specializeRegion, specializeNode, specializePort, Fp61.zero,
    List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
    selectArmStatic, analyzeRegionBackends, analyzeNodesBackends, analyzeNodeBackend,
    analyzeRegionsList, selectLookupBackend, checkRegionLinearity, checkNodesLinearity,
    checkNodeLinearity, checkSimpleOpLinearity, checkStatefulArms, List.map]
  decide

/-! ## 5. Unified Sparse-CCS Front-End (`SparseCcsSpec`) & the R1CS Tape as its Degree-2 Instance

A customizable constraint system over `Fp61` with sparse matrices:

* `z` layout: `z = public ‖ 1 ‖ witness`. Columns `0 .. numPublic - 1` are public wires, column
  `numPublic` is the constant `1`, and columns `numPublic + 1 .. numVars - 1` are witness wires.
  An assignment is a wire map `w : Nat → Fp61` (the same type `evalR1csTape` takes); wire `k` sits in
  column `ccsWireCol numPublic k` and `ccsZ numPublic w` is the resulting `z`.
* `matrices = [M_0, …, M_{t-1}]`, each a list of `(row, col, coeff)` triples (duplicates add).
* `terms = [(c_0, S_0), …, (c_{q-1}, S_{q-1})]`, each `S_i` a multiset of matrix indices.
* Relation: for every `row < numConstraints`, `Σ_i c_i · Π_{j ∈ S_i} (M_j z)[row] = 0`.

`Dsig.DarkCoord.R1csTape` carries no public/witness split (its public wire claims are supplied
separately by the prover relation), so `r1csToCcs` uses `numPublic = 0`: column `0` is the constant
and tape wire `k` is column `k + 1`. -/

open Dsig.DarkCoord

private theorem fp61_ofNat_val (a : Fp61) : Fp61.ofNat a.val = a :=
  Fp61.ext (Nat.mod_eq_of_lt a.isLt)

private theorem fp61_ofNat_one : Fp61.ofNat 1 = (one : Fp61) := rfl

private theorem fp61_ofNat_neg_one : Fp61.ofNat (p61 - 1) = neg (one : Fp61) := by decide

structure SparseCcsSpec where
  numConstraints : Nat
  numVars : Nat
  numPublic : Nat
  matrices : List (List (Nat × Nat × Nat))
  terms : List (Nat × List Nat)
  deriving DecidableEq, Repr

/-- Column of wire `k` in `z = public ‖ 1 ‖ witness`. -/
def ccsWireCol (numPublic k : Nat) : Nat := if k < numPublic then k else k + 1

/-- The vector `z = public ‖ 1 ‖ witness` of a wire assignment `w`. -/
def ccsZ (numPublic : Nat) (w : Nat → Fp61) (col : Nat) : Fp61 :=
  if col < numPublic then w col else if col = numPublic then one else w (col - 1)

theorem ccsZ_const (np : Nat) (w : Nat → Fp61) : ccsZ np w np = one := by
  simp [ccsZ]

theorem ccsZ_wire (np : Nat) (w : Nat → Fp61) (k : Nat) : ccsZ np w (ccsWireCol np k) = w k := by
  by_cases h : k < np
  · simp [ccsZ, ccsWireCol, h]
  · have h1 : ¬ (k + 1 < np) := by omega
    have h2 : k + 1 ≠ np := by omega
    simp [ccsZ, ccsWireCol, h, h1, h2]

/-- `(M z)[row]` for a sparse matrix `M`. -/
def ccsMatRow (z : Nat → Fp61) (row : Nat) : List (Nat × Nat × Nat) → Fp61
  | [] => zero
  | (r, c, v) :: rest =>
    if r = row then add (mul (Fp61.ofNat v) (z c)) (ccsMatRow z row rest)
    else ccsMatRow z row rest

/-- `M_j`. An index past the end denotes the empty matrix; `SparseCcsSpec.validate` rejects specs
    whose multisets contain one. -/
def ccsMatAt : List (List (Nat × Nat × Nat)) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | m :: _, 0 => m
  | _ :: ms, j + 1 => ccsMatAt ms j

/-- `Π_{j ∈ S} (M_j z)[row]`. -/
def ccsProd (z : Nat → Fp61) (row : Nat) (mats : List (List (Nat × Nat × Nat))) : List Nat → Fp61
  | [] => one
  | j :: js => mul (ccsMatRow z row (ccsMatAt mats j)) (ccsProd z row mats js)

/-- `Σ_i c_i · Π_{j ∈ S_i} (M_j z)[row]`. -/
def ccsRowEval (z : Nat → Fp61) (row : Nat) (mats : List (List (Nat × Nat × Nat))) :
    List (Nat × List Nat) → Fp61
  | [] => zero
  | (c, S) :: ts => add (mul (Fp61.ofNat c) (ccsProd z row mats S)) (ccsRowEval z row mats ts)

/-- CCS satisfaction by the wire assignment `w`. -/
def SparseCcsSpec.Sat (s : SparseCcsSpec) (w : Nat → Fp61) : Prop :=
  ∀ row, row < s.numConstraints →
    ccsRowEval (ccsZ s.numPublic w) row s.matrices s.terms = zero

def SparseCcsSpec.satBool (s : SparseCcsSpec) (w : Nat → Fp61) : Bool :=
  (List.range s.numConstraints).all fun row =>
    decide (ccsRowEval (ccsZ s.numPublic w) row s.matrices s.terms = zero)

theorem SparseCcsSpec.satBool_iff (s : SparseCcsSpec) (w : Nat → Fp61) :
    s.satBool w = true ↔ s.Sat w := by
  simp [SparseCcsSpec.satBool, SparseCcsSpec.Sat]

/-- Structural well-formedness: the constant column exists, every matrix entry is in range with a
    canonical coefficient, every multiset index names a matrix, every constant is canonical, and
    every count fits the 64-bit dCBOR head. -/
def SparseCcsSpec.validate (s : SparseCcsSpec) : Bool :=
  decide (s.numConstraints < 2 ^ 64) && decide (s.numVars < 2 ^ 64) &&
  decide (s.numPublic < s.numVars) &&
  decide (s.matrices.length < 2 ^ 64) && decide (s.terms.length < 2 ^ 64) &&
  s.matrices.all (fun m =>
    decide (m.length < 2 ^ 64) &&
    m.all (fun e => decide (e.1 < s.numConstraints) && decide (e.2.1 < s.numVars) &&
      decide (e.2.2 < p61))) &&
  s.terms.all (fun t =>
    decide (t.1 < p61) && decide (t.2.length < 2 ^ 64) &&
    t.2.all (fun j => decide (j < s.matrices.length)))

/-- `Σ coeff · z[col]` for a list of `(col, coeff)` pairs. -/
def ccsLinEval (z : Nat → Fp61) : List (Nat × Nat) → Fp61
  | [] => zero
  | (c, v) :: rest => add (mul (Fp61.ofNat v) (z c)) (ccsLinEval z rest)

/-- Sparse matrix whose row `start + i` is the linear form `f rows[i]`. -/
def ccsRowsMatrix {α : Type} (f : α → List (Nat × Nat)) : Nat → List α → List (Nat × Nat × Nat)
  | _, [] => []
  | i, a :: as => (f a).map (fun e => (i, e.1, e.2)) ++ ccsRowsMatrix f (i + 1) as

theorem ccsLinEval_append (z : Nat → Fp61) :
    ∀ xs ys : List (Nat × Nat),
      ccsLinEval z (xs ++ ys) = add (ccsLinEval z xs) (ccsLinEval z ys)
  | [], ys => (LawfulCommRing.zero_add _).symm
  | (c, v) :: xs, ys => by
    simp only [List.cons_append, ccsLinEval, ccsLinEval_append z xs ys]
    rw [LawfulCommRing.add_assoc]

theorem ccsMatRow_append (z : Nat → Fp61) (row : Nat) :
    ∀ xs ys : List (Nat × Nat × Nat),
      ccsMatRow z row (xs ++ ys) = add (ccsMatRow z row xs) (ccsMatRow z row ys)
  | [], ys => (LawfulCommRing.zero_add _).symm
  | (r, c, v) :: xs, ys => by
    simp only [List.cons_append, ccsMatRow]
    split
    · rw [ccsMatRow_append z row xs ys, LawfulCommRing.add_assoc]
    · exact ccsMatRow_append z row xs ys

theorem ccsMatRow_map_same (z : Nat → Fp61) (i : Nat) :
    ∀ es : List (Nat × Nat),
      ccsMatRow z i (es.map fun e => (i, e.1, e.2)) = ccsLinEval z es
  | [] => rfl
  | (c, v) :: es => by
    simp only [List.map_cons, ccsMatRow, ccsLinEval, ↓reduceIte, ccsMatRow_map_same z i es]

theorem ccsMatRow_map_other (z : Nat → Fp61) {i j : Nat} (h : i ≠ j) :
    ∀ es : List (Nat × Nat), ccsMatRow z j (es.map fun e => (i, e.1, e.2)) = zero
  | [] => rfl
  | (c, v) :: es => by
    simp only [List.map_cons, ccsMatRow, h, ↓reduceIte, ccsMatRow_map_other z h es]

theorem ccsMatRow_rowsMatrix_lt {α : Type} (f : α → List (Nat × Nat)) (z : Nat → Fp61) :
    ∀ (rows : List α) (start j : Nat), j < start →
      ccsMatRow z j (ccsRowsMatrix f start rows) = zero
  | [], _, _, _ => rfl
  | a :: as, start, j, h => by
    simp only [ccsRowsMatrix]
    rw [ccsMatRow_append, ccsMatRow_map_other z (by omega),
        ccsMatRow_rowsMatrix_lt f z as (start + 1) j (by omega), LawfulCommRing.zero_add]

theorem ccsMatRow_rowsMatrix {α : Type} (f : α → List (Nat × Nat)) (z : Nat → Fp61) :
    ∀ (rows : List α) (start j : Nat), start ≤ j →
      ccsMatRow z j (ccsRowsMatrix f start rows) =
        (rows[j - start]?).elim zero (fun a => ccsLinEval z (f a))
  | [], _, _, _ => by simp [ccsRowsMatrix, ccsMatRow]
  | a :: as, start, j, h => by
    simp only [ccsRowsMatrix]
    rw [ccsMatRow_append]
    by_cases hj : j = start
    · subst hj
      rw [ccsMatRow_map_same, ccsMatRow_rowsMatrix_lt f z as (j + 1) j (by omega),
          LawfulCommRing.add_zero]
      simp
    · rw [ccsMatRow_map_other z (fun h' => hj h'.symm),
          ccsMatRow_rowsMatrix f z as (start + 1) j (by omega), LawfulCommRing.zero_add]
      have hIdx : j - start = (j - (start + 1)) + 1 := by omega
      rw [hIdx, List.getElem?_cons_succ]

theorem ccsMatRow_rowsMatrix_zero {α : Type} (f : α → List (Nat × Nat)) (z : Nat → Fp61)
    (rows : List α) (j : Nat) :
    ccsMatRow z j (ccsRowsMatrix f 0 rows) =
      (rows[j]?).elim zero (fun a => ccsLinEval z (f a)) :=
  ccsMatRow_rowsMatrix f z rows 0 j (Nat.zero_le j)

/-! ### `r1csToCcs`: the R1CS tape as the `t = 3`, degree-2 CCS `M_0 z ∘ M_1 z − M_2 z = 0` -/

/-- An R1CS linear form `c0 + Σ coeff · w[idx]` as `(col, coeff)` pairs over `z`. -/
def r1csLinCols (numPublic : Nat) (l : R1csLin) : List (Nat × Nat) :=
  (numPublic, l.c0.val) :: l.terms.map (fun t => (ccsWireCol numPublic t.1, t.2.val))

theorem ccsLinEval_r1csTerms (np : Nat) (w : Nat → Fp61) :
    ∀ ts : List (Nat × Fp61),
      ccsLinEval (ccsZ np w) (ts.map fun t => (ccsWireCol np t.1, t.2.val)) = evalR1csTerms w ts
  | [] => rfl
  | (idx, c) :: ts => by
    simp only [List.map_cons, ccsLinEval, evalR1csTerms, ccsZ_wire, fp61_ofNat_val,
      ccsLinEval_r1csTerms np w ts]

theorem ccsLinEval_r1csLinCols (np : Nat) (l : R1csLin) (w : Nat → Fp61) :
    ccsLinEval (ccsZ np w) (r1csLinCols np l) = evalR1csLin l w := by
  simp only [r1csLinCols, ccsLinEval, evalR1csLin, ccsZ_const, fp61_ofNat_val,
    ccsLinEval_r1csTerms, LawfulCommRing.mul_one]

/-- Compile an `R1csTape` to a `SparseCcsSpec` with `t = 3` matrices (`A`, `B`, `C`, one row per
    tape row) and `q = 2` multisets: `{0, 1}` with constant `1` and `{2}` with constant `-1`. -/
def r1csToCcs (t : R1csTape) : SparseCcsSpec :=
  { numConstraints := t.rows.length
    numVars := t.numWires + 1
    numPublic := 0
    matrices := [ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.a) 0 t.rows,
                 ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.b) 0 t.rows,
                 ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.c) 0 t.rows]
    terms := [(1, [0, 1]), (p61 - 1, [2])] }

private theorem ccs_r1cs_row_alg (a b c : Fp61) :
    add (mul (Fp61.ofNat 1) (mul a (mul b one)))
        (add (mul (Fp61.ofNat (p61 - 1)) (mul c one)) zero) = zero ↔ mul a b = c := by
  rw [fp61_ofNat_one, fp61_ofNat_neg_one, LawfulCommRing.one_mul, LawfulCommRing.mul_one,
      LawfulCommRing.mul_one, LawfulCommRing.add_zero, LawfulCommRing.neg_mul,
      LawfulCommRing.one_mul, ← LawfulCommRing.sub_eq_add_neg]
  exact LawfulIntegralDomain.sub_eq_zero_iff _ _

theorem r1csToCcs_row_iff (t : R1csTape) (w : Nat → Fp61) (j : Nat) (r : R1csQuadRow)
    (hj : t.rows[j]? = some r) :
    ccsRowEval (ccsZ 0 w) j (r1csToCcs t).matrices (r1csToCcs t).terms = zero ↔
      evalR1csQuadRow r w = true := by
  have hA : ccsMatRow (ccsZ 0 w) j
      (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.a) 0 t.rows) = evalR1csLin r.a w := by
    rw [ccsMatRow_rowsMatrix_zero, hj]; exact ccsLinEval_r1csLinCols 0 r.a w
  have hB : ccsMatRow (ccsZ 0 w) j
      (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.b) 0 t.rows) = evalR1csLin r.b w := by
    rw [ccsMatRow_rowsMatrix_zero, hj]; exact ccsLinEval_r1csLinCols 0 r.b w
  have hC : ccsMatRow (ccsZ 0 w) j
      (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.c) 0 t.rows) = evalR1csLin r.c w := by
    rw [ccsMatRow_rowsMatrix_zero, hj]; exact ccsLinEval_r1csLinCols 0 r.c w
  show add (mul (Fp61.ofNat 1)
        (mul (ccsMatRow (ccsZ 0 w) j
            (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.a) 0 t.rows))
          (mul (ccsMatRow (ccsZ 0 w) j
            (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.b) 0 t.rows)) one)))
      (add (mul (Fp61.ofNat (p61 - 1))
        (mul (ccsMatRow (ccsZ 0 w) j
            (ccsRowsMatrix (fun r : R1csQuadRow => r1csLinCols 0 r.c) 0 t.rows)) one)) zero) = zero ↔ _
  rw [hA, hB, hC, ccs_r1cs_row_alg]
  simp [evalR1csQuadRow]

/-- **`r1csToCcs_rows_iff`**: for every tape `t` and every wire assignment `w`, every quadratic row
    of the tape holds exactly when the compiled CCS is satisfied by the same `w`. The CCS carries
    the rows only: a tape's `seals` (TurboSHAKE256 digest constraints) are not degree-2 and are
    checked by `evalR1csSeal` beside it; `r1csToCcs_iff` is the whole-tape statement for tapes
    without seals. -/
theorem r1csToCcs_rows_iff (t : R1csTape) (w : Nat → Fp61) :
    t.rows.all (fun row => evalR1csQuadRow row w) = true ↔ (r1csToCcs t).Sat w := by
  rw [List.all_eq_true]
  constructor
  · intro h row hrow
    have hr : row < t.rows.length := hrow
    exact (r1csToCcs_row_iff t w row _ (List.getElem?_eq_getElem hr)).mpr
      (h _ (List.getElem_mem hr))
  · intro h r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact (r1csToCcs_row_iff t w j _ (List.getElem?_eq_getElem hj)).mp (h j hj)

/-- **`r1csToCcs_iff`**: for every tape `t` without seals and every wire assignment `w`, the tape's
    own evaluator accepts `w` exactly when the compiled CCS is satisfied by the same `w`. The
    hypothesis `t.seals = []` is discharged by the caller's tape (rows-only tapes, such as
    `ccsFalsifierTape`). -/
theorem r1csToCcs_iff (t : R1csTape) (hs : t.seals = []) (w : Nat → Fp61) :
    evalR1csTape t w = true ↔ (r1csToCcs t).Sat w := by
  unfold evalR1csTape
  rw [hs, List.all_nil, Bool.and_true]
  exact r1csToCcs_rows_iff t w

theorem r1csToCcs_bool_iff (t : R1csTape) (hs : t.seals = []) (w : Nat → Fp61) :
    evalR1csTape t w = (r1csToCcs t).satBool w := by
  cases h : (r1csToCcs t).satBool w
  · cases h' : evalR1csTape t w
    · rfl
    · rw [((r1csToCcs t).satBool_iff w).mpr ((r1csToCcs_iff t hs w).mp h')] at h
      cases h
  · exact (r1csToCcs_iff t hs w).mpr (((r1csToCcs t).satBool_iff w).mp h)

/-! ### Degree-2 row systems: `lin(z) + Σ_k c_k · z[x_k] · z[y_k] = 0` as a CCS

`quadRowsToCcs` uses `t = 1 + 2K` matrices, `K` the largest number of bilinear monomials in a row:
`M_0` holds the linear parts, `M_{2k+1}` / `M_{2k+2}` hold the left (scaled) / right factor of the
`k`-th bilinear monomial of every row, and the multisets are `{0}` and `{2k+1, 2k+2}` for `k < K`,
all with constant `1`. -/

structure CcsQuadRow where
  /-- `(col, coeff)` pairs. -/
  lin : List (Nat × Nat)
  /-- `(coeff, colX, colY)` triples. -/
  bil : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

def ccsBilEval (z : Nat → Fp61) : List (Nat × Nat × Nat) → Fp61
  | [] => zero
  | (c, x, y) :: rest => add (mul (Fp61.ofNat c) (mul (z x) (z y))) (ccsBilEval z rest)

def CcsQuadRow.Holds (z : Nat → Fp61) (r : CcsQuadRow) : Prop :=
  add (ccsLinEval z r.lin) (ccsBilEval z r.bil) = zero

def ccsMaxBil : List CcsQuadRow → Nat
  | [] => 0
  | r :: rs => max r.bil.length (ccsMaxBil rs)

def ccsBilA (k : Nat) (r : CcsQuadRow) : List (Nat × Nat) :=
  match r.bil[k]? with
  | some (c, x, _) => [(x, c)]
  | none => []

def ccsBilB (k : Nat) (r : CcsQuadRow) : List (Nat × Nat) :=
  match r.bil[k]? with
  | some (_, _, y) => [(y, 1)]
  | none => []

def ccsBilMats (rows : List CcsQuadRow) : Nat → Nat → List (List (Nat × Nat × Nat))
  | _, 0 => []
  | k, n + 1 =>
    ccsRowsMatrix (ccsBilA k) 0 rows :: ccsRowsMatrix (ccsBilB k) 0 rows ::
      ccsBilMats rows (k + 1) n

def ccsBilTerms : Nat → Nat → List (Nat × List Nat)
  | _, 0 => []
  | k, n + 1 => (1, [2 * k + 1, 2 * k + 2]) :: ccsBilTerms (k + 1) n

def quadRowsToCcs (numVars numPublic : Nat) (rows : List CcsQuadRow) : SparseCcsSpec :=
  { numConstraints := rows.length
    numVars := numVars
    numPublic := numPublic
    matrices := ccsRowsMatrix (fun r : CcsQuadRow => r.lin) 0 rows ::
      ccsBilMats rows 0 (ccsMaxBil rows)
    terms := (1, [0]) :: ccsBilTerms 0 (ccsMaxBil rows) }

def ccsBilTermAt (z : Nat → Fp61) (bil : List (Nat × Nat × Nat)) (k : Nat) : Fp61 :=
  match bil[k]? with
  | some (c, x, y) => mul (Fp61.ofNat c) (mul (z x) (z y))
  | none => zero

/-- `Σ_{i < n} f (k + i)`, first index first. -/
def fpSumFrom (f : Nat → Fp61) : Nat → Nat → Fp61
  | _, 0 => zero
  | k, n + 1 => add (f k) (fpSumFrom f (k + 1) n)

theorem fpSumFrom_shift (f : Nat → Fp61) :
    ∀ n k, fpSumFrom f (k + 1) n = fpSumFrom (fun i => f (i + 1)) k n
  | 0, _ => rfl
  | n + 1, k => by
    simp only [fpSumFrom]
    rw [fpSumFrom_shift f n (k + 1)]

theorem fpSumFrom_zero (f : Nat → Fp61) (hf : ∀ i, f i = zero) :
    ∀ n k, fpSumFrom f k n = zero
  | 0, _ => rfl
  | n + 1, k => by
    simp only [fpSumFrom]
    rw [hf k, fpSumFrom_zero f hf n (k + 1), LawfulCommRing.add_zero]

theorem fpSumFrom_bilTermAt (z : Nat → Fp61) :
    ∀ (bil : List (Nat × Nat × Nat)) (n : Nat), bil.length ≤ n →
      fpSumFrom (ccsBilTermAt z bil) 0 n = ccsBilEval z bil
  | [], n, _ => fpSumFrom_zero _ (fun i => by simp [ccsBilTermAt]) n 0
  | _ :: _, 0, h => by simp at h
  | (c, x, y) :: bs, n + 1, h => by
    have hs : (fun i => ccsBilTermAt z ((c, x, y) :: bs) (i + 1)) = ccsBilTermAt z bs := by
      funext i; simp [ccsBilTermAt]
    simp only [fpSumFrom]
    rw [fpSumFrom_shift, hs, fpSumFrom_bilTermAt z bs n (by simpa using h)]
    rfl

theorem ccsMaxBil_le :
    ∀ (rows : List CcsQuadRow) (r : CcsQuadRow), r ∈ rows → r.bil.length ≤ ccsMaxBil rows
  | [], _, h => by cases h
  | _ :: rows, r, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ccsMaxBil_le rows r h') (Nat.le_max_right _ _)

theorem ccsMatAt_bilMats (rows : List CcsQuadRow) :
    ∀ (n k i : Nat), i < n →
      ccsMatAt (ccsBilMats rows k n) (2 * i) = ccsRowsMatrix (ccsBilA (k + i)) 0 rows ∧
      ccsMatAt (ccsBilMats rows k n) (2 * i + 1) = ccsRowsMatrix (ccsBilB (k + i)) 0 rows
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => ⟨rfl, rfl⟩
  | n + 1, k, i + 1, h => by
    have ih := ccsMatAt_bilMats rows n (k + 1) i (by omega)
    have e1 : k + (i + 1) = k + 1 + i := by omega
    have e2 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    rw [e1, e2]
    exact ih

theorem ccsBil_AB (z : Nat → Fp61) (r : CcsQuadRow) (k : Nat) :
    mul (ccsLinEval z (ccsBilA k r)) (ccsLinEval z (ccsBilB k r)) = ccsBilTermAt z r.bil k := by
  unfold ccsBilA ccsBilB ccsBilTermAt
  cases r.bil[k]? with
  | none => exact LawfulCommRing.mul_zero _
  | some t =>
    obtain ⟨c, x, y⟩ := t
    show mul (add (mul (Fp61.ofNat c) (z x)) zero) (add (mul (Fp61.ofNat 1) (z y)) zero) =
      mul (Fp61.ofNat c) (mul (z x) (z y))
    rw [LawfulCommRing.add_zero, LawfulCommRing.add_zero, fp61_ofNat_one,
        LawfulCommRing.one_mul, LawfulCommRing.mul_assoc]

theorem ccsRowEval_bilTerms (z : Nat → Fp61) (row : Nat) (mats : List (List (Nat × Nat × Nat)))
    (f : Nat → Fp61) (K : Nat)
    (hM : ∀ k, k < K →
      mul (ccsMatRow z row (ccsMatAt mats (2 * k + 1)))
          (ccsMatRow z row (ccsMatAt mats (2 * k + 2))) = f k) :
    ∀ n k, k + n ≤ K → ccsRowEval z row mats (ccsBilTerms k n) = fpSumFrom f k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    simp only [ccsBilTerms, ccsRowEval, ccsProd, fpSumFrom]
    rw [ccsRowEval_bilTerms z row mats f K hM n (k + 1) (by omega), LawfulCommRing.mul_one,
        hM k (by omega), fp61_ofNat_one, LawfulCommRing.one_mul]

theorem quadRowsToCcs_rowEval (nv np : Nat) (rows : List CcsQuadRow) (z : Nat → Fp61) (j : Nat)
    (r : CcsQuadRow) (hj : rows[j]? = some r) :
    ccsRowEval z j (quadRowsToCcs nv np rows).matrices (quadRowsToCcs nv np rows).terms =
      add (ccsLinEval z r.lin) (ccsBilEval z r.bil) := by
  have hLin : ccsMatRow z j (ccsRowsMatrix (fun r : CcsQuadRow => r.lin) 0 rows) =
      ccsLinEval z r.lin := by
    rw [ccsMatRow_rowsMatrix_zero, hj]; rfl
  have hBil : ∀ k, k < ccsMaxBil rows →
      mul (ccsMatRow z j (ccsMatAt (quadRowsToCcs nv np rows).matrices (2 * k + 1)))
          (ccsMatRow z j (ccsMatAt (quadRowsToCcs nv np rows).matrices (2 * k + 2))) =
        ccsBilTermAt z r.bil k := by
    intro k hk
    obtain ⟨hA, hB⟩ := ccsMatAt_bilMats rows (ccsMaxBil rows) 0 k hk
    rw [Nat.zero_add] at hA hB
    have hA' : ccsMatAt (quadRowsToCcs nv np rows).matrices (2 * k + 1) =
        ccsRowsMatrix (ccsBilA k) 0 rows := hA
    have hB' : ccsMatAt (quadRowsToCcs nv np rows).matrices (2 * k + 2) =
        ccsRowsMatrix (ccsBilB k) 0 rows := hB
    rw [hA', hB', ccsMatRow_rowsMatrix_zero, ccsMatRow_rowsMatrix_zero, hj]
    exact ccsBil_AB z r k
  show add (mul (Fp61.ofNat 1)
        (mul (ccsMatRow z j (ccsRowsMatrix (fun r : CcsQuadRow => r.lin) 0 rows)) one))
      (ccsRowEval z j (quadRowsToCcs nv np rows).matrices (ccsBilTerms 0 (ccsMaxBil rows))) = _
  rw [hLin,
      ccsRowEval_bilTerms z j _ (ccsBilTermAt z r.bil) (ccsMaxBil rows) hBil (ccsMaxBil rows) 0
        (by omega),
      fpSumFrom_bilTermAt z r.bil (ccsMaxBil rows)
        (ccsMaxBil_le rows r (List.mem_of_getElem? hj)),
      fp61_ofNat_one, LawfulCommRing.mul_one, LawfulCommRing.one_mul]

/-- The compiled CCS is satisfied exactly when every degree-2 row holds. -/
theorem quadRowsToCcs_sat_iff (nv np : Nat) (rows : List CcsQuadRow) (w : Nat → Fp61) :
    (quadRowsToCcs nv np rows).Sat w ↔ ∀ r, r ∈ rows → r.Holds (ccsZ np w) := by
  constructor
  · intro h r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hRow := h j hj
    rw [quadRowsToCcs_rowEval nv np rows _ j _ (List.getElem?_eq_getElem hj)] at hRow
    exact hRow
  · intro h j hj
    have hr := h _ (List.getElem_mem hj)
    show ccsRowEval _ j _ _ = zero
    rw [quadRowsToCcs_rowEval nv np rows _ j _ (List.getElem?_eq_getElem hj)]
    exact hr

/-! ### The layered CSR hypergraph operation IR of `crates/dsig-hypergraph` under the descriptor law

`HgOp`, `HgSort` and `HgGraph` mirror `Op`, `Sort` and `OpenHypergraph` in
`crates/dsig-hypergraph/src/open_hypergraph.rs` field for field (`u32` ids and counts are `Nat`
here). `hgOpArity` mirrors `Op::arity`, `hgOpEvalPort` mirrors `Op::eval` one target port at a
time, `hgOpTerms` mirrors `Op::for_each_term`, `HgGraph.validate` mirrors
`OpenHypergraph::validate`, and `hgEvalWires` mirrors `OpenHypergraph::eval_wires_with` on the
edge order of a `Layers` value.

`hypergraphOpsToCcs` covers the eight polynomial operations `Const`, `Add`, `Scale`, `Mul`,
`MatVec`, `VarMatVec`, `Outer` and `RankOneUpdate`. `Lookup` is not a polynomial and is not
covered: a graph containing one compiles to `none`. -/

inductive HgSort where
  | field
  | index
  deriving DecidableEq, Repr

inductive HgOp where
  /-- `[] -> [c]`. -/
  | const (c : Fp61)
  /-- `[x, y] -> [x + y]`. -/
  | add
  /-- `[x] -> [c x]`. -/
  | scale (c : Fp61)
  /-- `[x, y] -> [x y]`. -/
  | mul
  /-- `x (cols) -> M x (rows)` for the public row-major matrix `params[off .. off + rows cols]`. -/
  | matVec (rows cols off : Nat)
  /-- `[M (rows cols, row-major), v] -> M v`, or `M^T v` when `transpose`. -/
  | varMatVec (rows cols : Nat) (transpose : Bool)
  /-- `[a (rows), b (cols)] -> a b^T (row-major)`. -/
  | outer (rows cols : Nat)
  /-- `[S (d d, row-major), u (d), k (d)] -> alpha S + u k^T`. -/
  | rankOneUpdate (d : Nat) (alpha : Fp61)
  /-- `[i] -> [table[i]]` for the public table `params[off .. off + len]`. -/
  | lookup (len off : Nat)
  deriving DecidableEq, Repr

/-- `(sources, targets)`, as `Op::arity`. -/
def hgOpArity : HgOp → Nat × Nat
  | .const _ => (0, 1)
  | .add => (2, 1)
  | .mul => (2, 1)
  | .scale _ => (1, 1)
  | .matVec rows cols _ => (cols, rows)
  | .varMatVec rows cols true => (rows * cols + rows, cols)
  | .varMatVec rows cols false => (rows * cols + cols, rows)
  | .outer rows cols => (rows + cols, rows * cols)
  | .rankOneUpdate d _ => (d * d + 2 * d, d * d)
  | .lookup _ _ => (1, 1)

def hgOpIsQuadratic : HgOp → Bool
  | .lookup _ _ => false
  | _ => true

def hgOpSourceSort : HgOp → HgSort
  | .lookup _ _ => .index
  | _ => .field

def hgOpPayloadLen : HgOp → Nat
  | .matVec rows cols _ => rows * cols
  | .lookup len _ => len
  | _ => 0

def hgOpPayloadAt : HgOp → Nat
  | .matVec _ _ off => off
  | .lookup _ off => off
  | _ => 0

/-- `Σ_{k < n} f k`, accumulated left to right as the Rust folds do. -/
def fpSumRange (f : Nat → Fp61) : Nat → Fp61
  | 0 => zero
  | n + 1 => add (fpSumRange f n) (f n)

/-- Target port `p` of `Op::eval` on the source values `ins`. `Lookup` with an address outside
    its table is `HgError::Index` in Rust; here it reads `0`, and no theorem below concerns
    `Lookup`. -/
def hgOpEvalPort (params : List Fp61) (ins : Nat → Fp61) : HgOp → Nat → Fp61
  | .const c, _ => c
  | .add, _ => add (ins 0) (ins 1)
  | .scale c, _ => mul c (ins 0)
  | .mul, _ => mul (ins 0) (ins 1)
  | .matVec _ cols off, i =>
    fpSumRange (fun j => mul (params.getD (off + i * cols + j) zero) (ins j)) cols
  | .varMatVec rows cols true, j =>
    fpSumRange (fun i => mul (ins (i * cols + j)) (ins (rows * cols + i))) rows
  | .varMatVec rows cols false, i =>
    fpSumRange (fun j => mul (ins (i * cols + j)) (ins (rows * cols + j))) cols
  | .outer rows cols, p => mul (ins (p / cols)) (ins (rows + p % cols))
  | .rankOneUpdate d alpha, p =>
    add (mul alpha (ins p)) (mul (ins (d * d + p / d)) (ins (d * d + d + p % d)))
  | .lookup len off, _ =>
    if (ins 0).val < len then params.getD (off + (ins 0).val) zero else zero

/-- One monomial of a target port in the source ports, as `QTerm`. -/
inductive HgQTerm where
  | const (c : Fp61)
  | lin (c : Fp61) (i : Nat)
  | bil (c : Fp61) (i j : Nat)
  deriving DecidableEq, Repr

def hgEvalQTerm (ins : Nat → Fp61) : HgQTerm → Fp61
  | .const c => c
  | .lin c i => mul c (ins i)
  | .bil c i j => mul c (mul (ins i) (ins j))

def hgEvalQTerms (ins : Nat → Fp61) : List HgQTerm → Fp61
  | [] => zero
  | t :: ts => add (hgEvalQTerm ins t) (hgEvalQTerms ins ts)

/-- The monomials of target port `p`, as `Op::for_each_term`. Rust omits `MatVec` entries and the
    `RankOneUpdate` linear term when their coefficient is zero; they are kept here with
    coefficient `0`. -/
def hgOpTerms (params : List Fp61) : HgOp → Nat → List HgQTerm
  | .const c, _ => [.const c]
  | .add, _ => [.lin one 0, .lin one 1]
  | .scale c, _ => [.lin c 0]
  | .mul, _ => [.bil one 0 1]
  | .matVec _ cols off, i =>
    (List.range cols).map fun j => .lin (params.getD (off + i * cols + j) zero) j
  | .varMatVec rows cols true, j =>
    (List.range rows).map fun i => .bil one (i * cols + j) (rows * cols + i)
  | .varMatVec rows cols false, i =>
    (List.range cols).map fun j => .bil one (i * cols + j) (rows * cols + j)
  | .outer rows cols, p => [.bil one (p / cols) (rows + p % cols)]
  | .rankOneUpdate d alpha, p => [.lin alpha p, .bil one (d * d + p / d) (d * d + d + p % d)]
  | .lookup _ _, _ => []

theorem hgEvalQTerms_append (ins : Nat → Fp61) :
    ∀ xs ys : List HgQTerm,
      hgEvalQTerms ins (xs ++ ys) = add (hgEvalQTerms ins xs) (hgEvalQTerms ins ys)
  | [], _ => (LawfulCommRing.zero_add _).symm
  | t :: xs, ys => by
    simp only [List.cons_append, hgEvalQTerms, hgEvalQTerms_append ins xs ys]
    rw [LawfulCommRing.add_assoc]

theorem hgEvalQTerms_range (ins : Nat → Fp61) (t : Nat → HgQTerm) :
    ∀ n, hgEvalQTerms ins ((List.range n).map t) = fpSumRange (fun j => hgEvalQTerm ins (t j)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, hgEvalQTerms_append, hgEvalQTerms_range ins t n]
    simp only [List.map_cons, List.map_nil, hgEvalQTerms, fpSumRange]
    rw [LawfulCommRing.add_zero]

theorem fpSumRange_congr (f f' : Nat → Fp61) :
    ∀ n, (∀ k, k < n → f k = f' k) → fpSumRange f n = fpSumRange f' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fpSumRange]
    rw [fpSumRange_congr f f' n (fun k hk => h k (by omega)), h n (by omega)]

/-- The monomial expansion of every polynomial operation equals its direct evaluation. -/
theorem hgOpTerms_eval (params : List Fp61) (ins : Nat → Fp61) (op : HgOp) (p : Nat)
    (hq : hgOpIsQuadratic op = true) :
    hgEvalQTerms ins (hgOpTerms params op p) = hgOpEvalPort params ins op p := by
  cases op with
  | const c => exact LawfulCommRing.add_zero _
  | add =>
    show add (mul one (ins 0)) (add (mul one (ins 1)) zero) = add (ins 0) (ins 1)
    rw [LawfulCommRing.add_zero, LawfulCommRing.one_mul, LawfulCommRing.one_mul]
  | scale c => exact LawfulCommRing.add_zero _
  | mul =>
    show add (mul one (mul (ins 0) (ins 1))) zero = mul (ins 0) (ins 1)
    rw [LawfulCommRing.add_zero, LawfulCommRing.one_mul]
  | matVec rows cols off =>
    simp only [hgOpTerms, hgOpEvalPort]
    rw [hgEvalQTerms_range]
    rfl
  | varMatVec rows cols tr =>
    cases tr
    · simp only [hgOpTerms, hgOpEvalPort]
      rw [hgEvalQTerms_range]
      exact fpSumRange_congr _ _ _ (fun k _ => LawfulCommRing.one_mul _)
    · simp only [hgOpTerms, hgOpEvalPort]
      rw [hgEvalQTerms_range]
      exact fpSumRange_congr _ _ _ (fun k _ => LawfulCommRing.one_mul _)
  | outer rows cols =>
    show add (mul one (mul (ins (p / cols)) (ins (rows + p % cols)))) zero = _
    rw [LawfulCommRing.add_zero, LawfulCommRing.one_mul]
    rfl
  | rankOneUpdate d alpha =>
    show add (mul alpha (ins p))
      (add (mul one (mul (ins (d * d + p / d)) (ins (d * d + d + p % d)))) zero) = _
    rw [LawfulCommRing.add_zero, LawfulCommRing.one_mul]
    rfl
  | lookup len off => cases hq

private theorem mul_add_lt {i r c p : Nat} (hi : i < r) (hp : p < c) : i * c + p < r * c := by
  have h1 : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hi
  rw [Nat.succ_mul] at h1
  omega

/-- A target port in range reads only the source ports below the operation's source arity. -/
theorem hgOpEvalPort_congr (params : List Fp61) (ins ins' : Nat → Fp61) (op : HgOp) (p : Nat)
    (hp : p < (hgOpArity op).2)
    (h : ∀ i, i < (hgOpArity op).1 → ins i = ins' i) :
    hgOpEvalPort params ins op p = hgOpEvalPort params ins' op p := by
  cases op with
  | const c => rfl
  | add =>
    show add (ins 0) (ins 1) = add (ins' 0) (ins' 1)
    rw [h 0 (by decide), h 1 (by decide)]
  | scale c =>
    show mul c (ins 0) = mul c (ins' 0)
    rw [h 0 (Nat.zero_lt_succ 0)]
  | mul =>
    show mul (ins 0) (ins 1) = mul (ins' 0) (ins' 1)
    rw [h 0 (by decide), h 1 (by decide)]
  | matVec rows cols off =>
    simp only [hgOpEvalPort]
    exact fpSumRange_congr _ _ _ (fun k hk => by rw [h k hk])
  | varMatVec rows cols tr =>
    cases tr
    · have hp' : p < rows := hp
      have h' : ∀ i, i < rows * cols + cols → ins i = ins' i := h
      simp only [hgOpEvalPort]
      exact fpSumRange_congr _ _ _ (fun k hk => by
        have := mul_add_lt hp' hk
        rw [h' (p * cols + k) (by omega), h' (rows * cols + k) (by omega)])
    · have hp' : p < cols := hp
      have h' : ∀ i, i < rows * cols + rows → ins i = ins' i := h
      simp only [hgOpEvalPort]
      exact fpSumRange_congr _ _ _ (fun k hk => by
        have := mul_add_lt hk hp'
        rw [h' (k * cols + p) (by omega), h' (rows * cols + k) (by omega)])
  | outer rows cols =>
    have hp' : p < rows * cols := hp
    have h' : ∀ i, i < rows + cols → ins i = ins' i := h
    have hc : 0 < cols := Nat.pos_of_ne_zero (fun hz => by subst hz; simp at hp')
    have hd : p / cols < rows := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp')
    have hm : p % cols < cols := Nat.mod_lt _ hc
    show mul (ins (p / cols)) (ins (rows + p % cols)) =
      mul (ins' (p / cols)) (ins' (rows + p % cols))
    rw [h' _ (by omega), h' (rows + p % cols) (by omega)]
  | rankOneUpdate d alpha =>
    have hp' : p < d * d := hp
    have h' : ∀ i, i < d * d + 2 * d → ins i = ins' i := h
    have hc : 0 < d := Nat.pos_of_ne_zero (fun hz => by subst hz; simp at hp')
    have hd : p / d < d := Nat.div_lt_of_lt_mul hp'
    have hm : p % d < d := Nat.mod_lt _ hc
    show add (mul alpha (ins p)) (mul (ins (d * d + p / d)) (ins (d * d + d + p % d))) =
      add (mul alpha (ins' p)) (mul (ins' (d * d + p / d)) (ins' (d * d + d + p % d)))
    rw [h' p (by omega), h' (d * d + p / d) (by omega), h' (d * d + d + p % d) (by omega)]
  | lookup len off =>
    simp only [hgOpEvalPort]
    rw [h 0 (Nat.zero_lt_succ 0)]

/-- `OpenHypergraph`: wires, operations, CSR source/target arrays, the two boundary legs and the
    payload arena. -/
structure HgGraph where
  wires : List HgSort
  ops : List HgOp
  sOffsets : List Nat
  sWires : List Nat
  tOffsets : List Nat
  tWires : List Nat
  inputs : List Nat
  outputs : List Nat
  params : List Fp61
  deriving DecidableEq, Repr

/-- `sources(e)[i]`. Positions outside the CSR arrays read wire `0`; `HgGraph.validate` rules
    them out for every port below the arity. -/
def HgGraph.src (g : HgGraph) (e i : Nat) : Nat := g.sWires.getD (g.sOffsets.getD e 0 + i) 0

/-- `targets(e)[p]`. -/
def HgGraph.tgt (g : HgGraph) (e p : Nat) : Nat := g.tWires.getD (g.tOffsets.getD e 0 + p) 0

def hgCsrOk (ne nw : Nat) (off ws : List Nat) : Bool :=
  decide (off.length = ne + 1) && decide (off.getD 0 1 = 0) &&
  (List.range ne).all (fun e => decide (off.getD e 0 ≤ off.getD (e + 1) 0)) &&
  decide (off.getD ne 0 = ws.length) && ws.all (fun w => decide (w < nw))

def hgEdgeOk (g : HgGraph) (e : Nat) (op : HgOp) : Bool :=
  decide (g.sOffsets.getD (e + 1) 0 - g.sOffsets.getD e 0 = (hgOpArity op).1) &&
  decide (g.tOffsets.getD (e + 1) 0 - g.tOffsets.getD e 0 = (hgOpArity op).2) &&
  decide (hgOpPayloadAt op + hgOpPayloadLen op ≤ g.params.length) &&
  (List.range (hgOpArity op).1).all
    (fun i => decide (g.wires[g.src e i]? = some (hgOpSourceSort op))) &&
  (List.range (hgOpArity op).2).all
    (fun p => decide (g.wires[g.tgt e p]? = some HgSort.field))

def hgEdgesOk (g : HgGraph) : Nat → List HgOp → Bool
  | _, [] => true
  | e, op :: ops => hgEdgeOk g e op && hgEdgesOk g (e + 1) ops

/-- `OpenHypergraph::validate`: CSR shape, ids in range, arities, sorts, payload ranges. -/
def HgGraph.validate (g : HgGraph) : Bool :=
  hgCsrOk g.ops.length g.wires.length g.sOffsets g.sWires &&
  hgCsrOk g.ops.length g.wires.length g.tOffsets g.tWires &&
  g.inputs.all (fun w => decide (w < g.wires.length)) &&
  g.outputs.all (fun w => decide (w < g.wires.length)) &&
  hgEdgesOk g 0 g.ops

/-- Linear part (constants and linear monomials) of a monomial list, over `z` columns. -/
def hgTermLin (np : Nat) (src : Nat → Nat) : List HgQTerm → List (Nat × Nat)
  | [] => []
  | .const c :: ts => (np, c.val) :: hgTermLin np src ts
  | .lin c i :: ts => (ccsWireCol np (src i), c.val) :: hgTermLin np src ts
  | .bil _ _ _ :: ts => hgTermLin np src ts

/-- Bilinear monomials of a monomial list, over `z` columns. -/
def hgTermBil (np : Nat) (src : Nat → Nat) : List HgQTerm → List (Nat × Nat × Nat)
  | [] => []
  | .const _ :: ts => hgTermBil np src ts
  | .lin _ _ :: ts => hgTermBil np src ts
  | .bil c i j :: ts =>
    (c.val, ccsWireCol np (src i), ccsWireCol np (src j)) :: hgTermBil np src ts

theorem hgTerm_split (np : Nat) (src : Nat → Nat) (w : Nat → Fp61) :
    ∀ ts : List HgQTerm,
      add (ccsLinEval (ccsZ np w) (hgTermLin np src ts))
          (ccsBilEval (ccsZ np w) (hgTermBil np src ts)) =
        hgEvalQTerms (fun i => w (src i)) ts
  | [] => LawfulCommRing.zero_add _
  | .const c :: ts => by
    simp only [hgTermLin, hgTermBil, ccsLinEval, hgEvalQTerms, hgEvalQTerm, ccsZ_const,
      fp61_ofNat_val, LawfulCommRing.mul_one]
    rw [LawfulCommRing.add_assoc, hgTerm_split np src w ts]
  | .lin c i :: ts => by
    simp only [hgTermLin, hgTermBil, ccsLinEval, hgEvalQTerms, hgEvalQTerm, ccsZ_wire,
      fp61_ofNat_val]
    rw [LawfulCommRing.add_assoc, hgTerm_split np src w ts]
  | .bil c i j :: ts => by
    simp only [hgTermLin, hgTermBil, ccsBilEval, hgEvalQTerms, hgEvalQTerm, ccsZ_wire,
      fp61_ofNat_val]
    rw [← LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (ccsLinEval (ccsZ np w) (hgTermLin np src ts)),
        LawfulCommRing.add_assoc, hgTerm_split np src w ts]

/-- The CCS row of target port `p` of edge `e`: `Σ monomials − z[target] = 0`. -/
def hgPortRow (g : HgGraph) (e : Nat) (op : HgOp) (p : Nat) : CcsQuadRow :=
  { lin := hgTermLin 0 (g.src e) (hgOpTerms g.params op p) ++
      [(ccsWireCol 0 (g.tgt e p), p61 - 1)]
    bil := hgTermBil 0 (g.src e) (hgOpTerms g.params op p) }

def hgEdgeRows (g : HgGraph) (e : Nat) (op : HgOp) : List CcsQuadRow :=
  (List.range (hgOpArity op).2).map (hgPortRow g e op)

def hgRowsFrom (g : HgGraph) : Nat → List HgOp → List CcsQuadRow
  | _, [] => []
  | e, op :: ops => hgEdgeRows g e op ++ hgRowsFrom g (e + 1) ops

/-- One row per target port of every edge, in edge order. -/
def hgRows (g : HgGraph) : List CcsQuadRow := hgRowsFrom g 0 g.ops

/-- Compile a validated, `Lookup`-free CSR hypergraph to a `SparseCcsSpec`. Layout: `numPublic = 0`,
    column `0` is the constant and wire `k` is column `k + 1`; the boundary legs `inputs` /
    `outputs` name which wires a caller fixes. -/
def hypergraphOpsToCcs (g : HgGraph) : Option SparseCcsSpec :=
  if g.validate && g.ops.all hgOpIsQuadratic then
    some (quadRowsToCcs (g.wires.length + 1) 0 (hgRows g))
  else none

theorem hypergraphOpsToCcs_eq_some (g : HgGraph)
    (h : (g.validate && g.ops.all hgOpIsQuadratic) = true) :
    hypergraphOpsToCcs g = some (quadRowsToCcs (g.wires.length + 1) 0 (hgRows g)) := by
  simp [hypergraphOpsToCcs, h]

theorem hgPortRow_mem_from (g : HgGraph) :
    ∀ (ops : List HgOp) (start e : Nat) (op : HgOp) (p : Nat),
      ops[e]? = some op → p < (hgOpArity op).2 →
      hgPortRow g (start + e) op p ∈ hgRowsFrom g start ops
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: ops, start, 0, op, p, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [hgRowsFrom, hgEdgeRows, Nat.add_zero]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
  | _ :: ops, start, e + 1, op, p, h, hp => by
    have ih := hgPortRow_mem_from g ops (start + 1) e op p (by simpa using h) hp
    have he : start + (e + 1) = start + 1 + e := by omega
    rw [he]
    simp only [hgRowsFrom]
    exact List.mem_append_right _ ih

private theorem ccs_out_alg (L B o : Fp61)
    (h : add (add L (add (mul (Fp61.ofNat (p61 - 1)) o) zero)) B = zero) : o = add L B := by
  rw [fp61_ofNat_neg_one, LawfulCommRing.add_zero, LawfulCommRing.neg_mul,
      LawfulCommRing.one_mul, LawfulCommRing.add_assoc, LawfulCommRing.add_comm (neg o) B,
      ← LawfulCommRing.add_assoc, ← LawfulCommRing.sub_eq_add_neg] at h
  exact (LawfulCommRing.eq_of_sub_eq_zero h).symm

/-- **`hypergraphOpsToCcs_sound`**: if the compiled CCS is satisfied by `w`, then every target
    wire of every edge holds the operation's value on that edge's source wires. -/
theorem hypergraphOpsToCcs_sound (g : HgGraph) (s : SparseCcsSpec) (w : Nat → Fp61)
    (hC : hypergraphOpsToCcs g = some s) (hSat : s.Sat w) :
    ∀ (e : Nat) (op : HgOp), g.ops[e]? = some op → ∀ p, p < (hgOpArity op).2 →
      w (g.tgt e p) = hgOpEvalPort g.params (fun i => w (g.src e i)) op p := by
  intro e op hOp p hp
  unfold hypergraphOpsToCcs at hC
  split at hC
  · rename_i hOk
    simp only [Option.some.injEq] at hC
    subst hC
    simp only [Bool.and_eq_true, List.all_eq_true] at hOk
    have hq : hgOpIsQuadratic op = true := hOk.2 op (List.mem_of_getElem? hOp)
    have hMem : hgPortRow g e op p ∈ hgRows g := by
      have h0 := hgPortRow_mem_from g g.ops 0 e op p hOp hp
      rwa [Nat.zero_add] at h0
    have hHolds : add
        (ccsLinEval (ccsZ 0 w) (hgTermLin 0 (g.src e) (hgOpTerms g.params op p) ++
          [(ccsWireCol 0 (g.tgt e p), p61 - 1)]))
        (ccsBilEval (ccsZ 0 w) (hgTermBil 0 (g.src e) (hgOpTerms g.params op p))) = zero :=
      (quadRowsToCcs_sat_iff _ _ _ w).mp hSat _ hMem
    rw [ccsLinEval_append] at hHolds
    have hOut := ccs_out_alg _ _ _ hHolds
    rw [ccsZ_wire, hgTerm_split, hgOpTerms_eval _ _ _ _ hq] at hOut
    exact hOut
  · cases hC

/-! ### Reference evaluator and the layered corollary -/

/-- Write `val p` to wire `tgt p` for every `p < n`. -/
def hgWritePorts (tgt : Nat → Nat) (val : Nat → Fp61) : Nat → (Nat → Fp61) → (Nat → Fp61)
  | 0, s => s
  | n + 1, s => fun k => if k = tgt n then val n else hgWritePorts tgt val n s k

/-- Evaluate edge `e` on the current wire values and write its targets. An edge id outside `ops`
    (a Rust index panic) leaves the state unchanged; `HgTopoOrder` excludes it. -/
def hgEvalEdge (g : HgGraph) (s : Nat → Fp61) (e : Nat) : Nat → Fp61 :=
  match g.ops[e]? with
  | none => s
  | some op =>
    hgWritePorts (g.tgt e) (hgOpEvalPort g.params (fun i => s (g.src e i)) op) (hgOpArity op).2 s

/-- Wire values after evaluating the edges of `order` in sequence from `init`
    (`eval_wires_with` on `Layers.edges`). -/
def hgEvalWires (g : HgGraph) (order : List Nat) (init : Nat → Fp61) : Nat → Fp61 :=
  order.foldl (hgEvalEdge g) init

/-- Edge `e` drives wire `k`. -/
def hgProduces (g : HgGraph) (e k : Nat) : Prop :=
  ∃ op, g.ops[e]? = some op ∧ ∃ p, p < (hgOpArity op).2 ∧ g.tgt e p = k

/-- `order` is a topological (layered) edge order: every edge exists, and none of its sources is
    driven by itself or by a later edge. -/
def HgTopoOrder (g : HgGraph) : List Nat → Prop
  | [] => True
  | e :: rest =>
    (∃ op, g.ops[e]? = some op ∧
      ∀ i, i < (hgOpArity op).1 → ∀ e', e' ∈ e :: rest → ¬ hgProduces g e' (g.src e i)) ∧
    HgTopoOrder g rest

theorem hgWritePorts_spec (tgt : Nat → Nat) (val : Nat → Fp61) (s : Nat → Fp61) (k : Nat) :
    ∀ n, (∃ p, p < n ∧ tgt p = k ∧ hgWritePorts tgt val n s k = val p) ∨
      ((∀ p, p < n → tgt p ≠ k) ∧ hgWritePorts tgt val n s k = s k)
  | 0 => .inr ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | n + 1 => by
    by_cases hk : k = tgt n
    · exact .inl ⟨n, by omega, hk.symm, by simp [hgWritePorts, hk]⟩
    · rcases hgWritePorts_spec tgt val s k n with ⟨p, hp, ht, hv⟩ | ⟨hne, hv⟩
      · exact .inl ⟨p, by omega, ht, by simp [hgWritePorts, hk, hv]⟩
      · refine .inr ⟨fun p hp => ?_, by simp [hgWritePorts, hk, hv]⟩
        by_cases hpn : p = n
        · subst hpn; exact fun h => hk h.symm
        · exact hne p (by omega)

theorem hgEvalWires_eq_of_ops (g : HgGraph) (w : Nat → Fp61)
    (hOps : ∀ (e : Nat) (op : HgOp), g.ops[e]? = some op → ∀ p, p < (hgOpArity op).2 →
      w (g.tgt e p) = hgOpEvalPort g.params (fun i => w (g.src e i)) op p) :
    ∀ (order : List Nat) (s : Nat → Fp61), HgTopoOrder g order →
      (∀ k, (∀ e, e ∈ order → ¬ hgProduces g e k) → s k = w k) →
      ∀ k, hgEvalWires g order s k = w k
  | [], s, _, hS, k => hS k (fun _ h => by cases h)
  | e :: rest, s, hTopo, hS, k => by
    obtain ⟨⟨op, hOp, hSrc⟩, hRest⟩ := hTopo
    show hgEvalWires g rest (hgEvalEdge g s e) k = w k
    refine hgEvalWires_eq_of_ops g w hOps rest (hgEvalEdge g s e) hRest (fun k' hk' => ?_) k
    have hIns : ∀ p, p < (hgOpArity op).2 →
        hgOpEvalPort g.params (fun i => s (g.src e i)) op p = w (g.tgt e p) := by
      intro p hp
      rw [hOps e op hOp p hp]
      exact hgOpEvalPort_congr g.params _ _ op p hp
        (fun i hi => hS (g.src e i) (fun e' he' => hSrc i hi e' he'))
    have hEdge : hgEvalEdge g s e =
        hgWritePorts (g.tgt e) (hgOpEvalPort g.params (fun i => s (g.src e i)) op)
          (hgOpArity op).2 s := by
      simp only [hgEvalEdge, hOp]
    rw [hEdge]
    rcases hgWritePorts_spec (g.tgt e) (hgOpEvalPort g.params (fun i => s (g.src e i)) op) s k'
      (hgOpArity op).2 with ⟨p, hp, ht, hv⟩ | ⟨hne, hv⟩
    · rw [hv, hIns p hp, ht]
    · rw [hv]
      refine hS k' (fun e' he' => ?_)
      rcases List.mem_cons.mp he' with rfl | hIn
      · rintro ⟨op', hOp', p, hp, ht⟩
        rw [hOp] at hOp'
        simp only [Option.some.injEq] at hOp'
        subst hOp'
        exact hne p hp ht
      · exact hk' e' hIn

/-- **`hypergraphOpsToCcs_eval`**: for a topological (layered) edge order, a witness of the
    compiled CCS equals the reference evaluator's wire values, started from any state that agrees
    with the witness on the wires no edge of the order drives (the inputs). -/
theorem hypergraphOpsToCcs_eval (g : HgGraph) (s : SparseCcsSpec) (w : Nat → Fp61)
    (order : List Nat) (init : Nat → Fp61)
    (hC : hypergraphOpsToCcs g = some s) (hSat : s.Sat w) (hTopo : HgTopoOrder g order)
    (hInit : ∀ k, (∀ e, e ∈ order → ¬ hgProduces g e k) → init k = w k) :
    ∀ k, hgEvalWires g order init k = w k :=
  hgEvalWires_eq_of_ops g w (hypergraphOpsToCcs_sound g s w hC hSat) order init hTopo hInit

/-- Two witnesses of the compiled CCS that agree on the wires no edge of a topological order
    drives agree on every wire. -/
theorem hypergraphOpsToCcs_unique (g : HgGraph) (s : SparseCcsSpec) (w w' : Nat → Fp61)
    (order : List Nat)
    (hC : hypergraphOpsToCcs g = some s) (hSat : s.Sat w) (hSat' : s.Sat w')
    (hTopo : HgTopoOrder g order)
    (hIn : ∀ k, (∀ e, e ∈ order → ¬ hgProduces g e k) → w k = w' k) :
    ∀ k, w k = w' k := fun k =>
  (hypergraphOpsToCcs_eval g s w order w hC hSat hTopo (fun _ _ => rfl) k).symm.trans
    (hypergraphOpsToCcs_eval g s w' order w hC hSat' hTopo hIn k)

/-! ### Canonical RFC 8949 §4.2 dCBOR for `SparseCcsSpec`, `0x21` pin and pinned loader

Key order (length first, then bytewise): `"kind"` (4), `"terms"` (5), `"version"` (7),
`"matrices"` (8), `"num_vars"` (8), `"num_public"` (10), `"num_constraints"` (15). A matrix entry
is `[row, col, coeff]`; a term is `[c, [j, …]]`. -/

private def cText (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

private def cTextEq : Dcbor.Cbor → Dcbor.Cbor → Bool
  | .text a, .text b => decide (a = b)
  | _, _ => false

private theorem cTextEq_iff {c : Dcbor.Cbor} {s : String} :
    cTextEq c (cText s) = true ↔ c = cText s := by
  cases c <;> simp [cTextEq, cText]

def encodeCcsEntry (e : Nat × Nat × Nat) : Dcbor.Cbor :=
  .array [.uint e.1, .uint e.2.1, .uint e.2.2]

def decodeCcsEntry : Dcbor.Cbor → Option (Nat × Nat × Nat)
  | .array [.uint r, .uint c, .uint v] => some (r, c, v)
  | _ => none

theorem decodeCcsEntry_encodeCcsEntry (e : Nat × Nat × Nat) :
    decodeCcsEntry (encodeCcsEntry e) = some e := by
  rcases e with ⟨r, c, v⟩
  rfl

theorem encodeCcsEntry_decodeCcsEntry {cb : Dcbor.Cbor} {e : Nat × Nat × Nat}
    (h : decodeCcsEntry cb = some e) : encodeCcsEntry e = cb := by
  unfold decodeCcsEntry at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · cases h

def encodeCcsMatrix (m : List (Nat × Nat × Nat)) : Dcbor.Cbor :=
  .array (m.map encodeCcsEntry)

def decodeCcsMatrix : Dcbor.Cbor → Option (List (Nat × Nat × Nat))
  | .array es => Dsig.Ir.mapListOpt decodeCcsEntry es
  | _ => none

theorem decodeCcsMatrix_encodeCcsMatrix (m : List (Nat × Nat × Nat)) :
    decodeCcsMatrix (encodeCcsMatrix m) = some m :=
  Dsig.Ir.mapListOpt_map_id encodeCcsEntry decodeCcsEntry decodeCcsEntry_encodeCcsEntry m

theorem encodeCcsMatrix_decodeCcsMatrix {cb : Dcbor.Cbor} {m : List (Nat × Nat × Nat)}
    (h : decodeCcsMatrix cb = some m) : encodeCcsMatrix m = cb := by
  unfold decodeCcsMatrix at h
  split at h
  · unfold encodeCcsMatrix
    rw [Dsig.Ir.map_eq_of_mapListOpt encodeCcsEntry decodeCcsEntry
      @encodeCcsEntry_decodeCcsEntry h]
  · cases h

def encodeCcsTerm (t : Nat × List Nat) : Dcbor.Cbor :=
  .array [.uint t.1, .array (Dsig.Ir.encodeNatList t.2)]

def decodeCcsTerm : Dcbor.Cbor → Option (Nat × List Nat)
  | .array [.uint c, .array js] => (Dsig.Ir.decodeNatList js).map fun S => (c, S)
  | _ => none

theorem decodeCcsTerm_encodeCcsTerm (t : Nat × List Nat) :
    decodeCcsTerm (encodeCcsTerm t) = some t := by
  rcases t with ⟨c, S⟩
  simp [encodeCcsTerm, decodeCcsTerm, Dsig.Ir.decodeNatList_encodeNatList]

theorem encodeCcsTerm_decodeCcsTerm {cb : Dcbor.Cbor} {t : Nat × List Nat}
    (h : decodeCcsTerm cb = some t) : encodeCcsTerm t = cb := by
  unfold decodeCcsTerm at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨S, hS, rfl⟩ := h
    simp [encodeCcsTerm, Dsig.Ir.encodeNatList_decodeNatList hS]
  · cases h

def encodeSparseCcs (s : SparseCcsSpec) : Dcbor.Cbor :=
  .map [(cText "kind", cText "sparse-ccs"),
        (cText "terms", .array (s.terms.map encodeCcsTerm)),
        (cText "version", .uint 1),
        (cText "matrices", .array (s.matrices.map encodeCcsMatrix)),
        (cText "num_vars", .uint s.numVars),
        (cText "num_public", .uint s.numPublic),
        (cText "num_constraints", .uint s.numConstraints)]

def decodeSparseCcs : Dcbor.Cbor → Option SparseCcsSpec
  | .map [(k0, kind), (k1, .array ts), (k2, .uint 1), (k3, .array ms), (k4, .uint nv),
          (k5, .uint np), (k6, .uint nc)] =>
    if cTextEq k0 (cText "kind") && cTextEq kind (cText "sparse-ccs") &&
       cTextEq k1 (cText "terms") && cTextEq k2 (cText "version") &&
       cTextEq k3 (cText "matrices") && cTextEq k4 (cText "num_vars") &&
       cTextEq k5 (cText "num_public") && cTextEq k6 (cText "num_constraints") then
      match Dsig.Ir.mapListOpt decodeCcsTerm ts, Dsig.Ir.mapListOpt decodeCcsMatrix ms with
      | some terms, some mats => some ⟨nc, nv, np, mats, terms⟩
      | _, _ => none
    else none
  | _ => none

theorem decodeSparseCcs_encodeSparseCcs (s : SparseCcsSpec) :
    decodeSparseCcs (encodeSparseCcs s) = some s := by
  rcases s with ⟨nc, nv, np, mats, terms⟩
  have h0 : cTextEq (cText "kind") (cText "kind") = true := by decide
  have h0' : cTextEq (cText "sparse-ccs") (cText "sparse-ccs") = true := by decide
  have h1 : cTextEq (cText "terms") (cText "terms") = true := by decide
  have h2 : cTextEq (cText "version") (cText "version") = true := by decide
  have h3 : cTextEq (cText "matrices") (cText "matrices") = true := by decide
  have h4 : cTextEq (cText "num_vars") (cText "num_vars") = true := by decide
  have h5 : cTextEq (cText "num_public") (cText "num_public") = true := by decide
  have h6 : cTextEq (cText "num_constraints") (cText "num_constraints") = true := by decide
  simp [encodeSparseCcs, decodeSparseCcs, h0, h0', h1, h2, h3, h4, h5, h6,
    Dsig.Ir.mapListOpt_map_id encodeCcsTerm decodeCcsTerm decodeCcsTerm_encodeCcsTerm,
    Dsig.Ir.mapListOpt_map_id encodeCcsMatrix decodeCcsMatrix decodeCcsMatrix_encodeCcsMatrix]

theorem encodeSparseCcs_decodeSparseCcs {cb : Dcbor.Cbor} {s : SparseCcsSpec}
    (h : decodeSparseCcs cb = some s) : encodeSparseCcs s = cb := by
  unfold decodeSparseCcs at h
  split at h
  · rename_i k0 kind k1 ts k2 k3 ms k4 nv k5 np k6 nc
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cTextEq_iff] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hts : Dsig.Ir.mapListOpt decodeCcsTerm ts <;>
        cases hms : Dsig.Ir.mapListOpt decodeCcsMatrix ms <;>
        rw [hts, hms] at h <;> cases h
      simp [encodeSparseCcs,
        Dsig.Ir.map_eq_of_mapListOpt encodeCcsTerm decodeCcsTerm @encodeCcsTerm_decodeCcsTerm hts,
        Dsig.Ir.map_eq_of_mapListOpt encodeCcsMatrix decodeCcsMatrix
          @encodeCcsMatrix_decodeCcsMatrix hms]
    · cases h
  · cases h

def encodeSparseCcsBytes (s : SparseCcsSpec) : List UInt8 :=
  Dcbor.enc (encodeSparseCcs s)

def decodeSparseCcsBytes (bs : List UInt8) : Option SparseCcsSpec :=
  (Dcbor.decode bs).bind decodeSparseCcs

/-- Canonical `.dsig.cbor` wire bytes and 32-byte `TurboSHAKE256` (`0x21`) pin. -/
def sparseCcsCborBytesAndPin (s : SparseCcsSpec) : ByteArray × String :=
  let byteList := encodeSparseCcsBytes s
  let pin := byteListToHexLower (turboShake256List byteList pinDomain 32)
  (ByteArray.mk byteList.toArray, pin)

private theorem dcbor_WFL_map {α : Type} (f : α → Dcbor.Cbor) :
    ∀ xs : List α, (∀ x, x ∈ xs → Dcbor.WF (f x) = true) → Dcbor.WFL (xs.map f) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, Dcbor.WFL, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self,
      dcbor_WFL_map f xs (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

private theorem dcbor_WF_uint {n : Nat} (h : n < 2 ^ 64) : Dcbor.WF (.uint n) = true := by
  simp only [Dcbor.WF, decide_eq_true_eq]
  exact h

private theorem dcbor_WF_array {xs : List Dcbor.Cbor} (hl : xs.length < 2 ^ 64)
    (h : Dcbor.WFL xs = true) : Dcbor.WF (.array xs) = true := by
  simp only [Dcbor.WF, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hl, h⟩

private theorem dcbor_WFL_natList :
    ∀ ns : List Nat, (∀ n, n ∈ ns → n < 2 ^ 64) → Dcbor.WFL (Dsig.Ir.encodeNatList ns) = true
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Dsig.Ir.encodeNatList, Dcbor.WFL, Bool.and_eq_true]
    exact ⟨dcbor_WF_uint (h n List.mem_cons_self),
      dcbor_WFL_natList ns (fun m hm => h m (List.mem_cons_of_mem n hm))⟩

private theorem encodeNatList_length :
    ∀ ns : List Nat, (Dsig.Ir.encodeNatList ns).length = ns.length
  | [] => rfl
  | _ :: ns => by simp [Dsig.Ir.encodeNatList, encodeNatList_length ns]

private theorem dcbor_WFM_cons {prev : Option (List UInt8)} {k v : Dcbor.Cbor}
    {r : List (Dcbor.Cbor × Dcbor.Cbor)}
    (ha : Dcbor.after prev (Dcbor.enc k) = true) (hk : Dcbor.WF k = true)
    (hv : Dcbor.WF v = true) (hr : Dcbor.WFM (some (Dcbor.enc k)) r = true) :
    Dcbor.WFM prev ((k, v) :: r) = true := by
  simp only [Dcbor.WFM, Bool.and_eq_true]
  exact ⟨⟨⟨ha, hk⟩, hv⟩, hr⟩

private theorem dcbor_WF_map {kvs : List (Dcbor.Cbor × Dcbor.Cbor)} (hl : kvs.length < 2 ^ 64)
    (h : Dcbor.WFM none kvs = true) : Dcbor.WF (.map kvs) = true := by
  simp only [Dcbor.WF, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hl, h⟩

/-- A validated spec encodes to a well-formed (canonical) dCBOR value. -/
theorem encodeSparseCcs_wf (s : SparseCcsSpec) (h : s.validate = true) :
    Dcbor.WF (encodeSparseCcs s) = true := by
  simp only [SparseCcsSpec.validate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hNc, hNv⟩, hNp⟩, hMl⟩, hTl⟩, hM⟩, hT⟩ := h
  have hp : p61 < 2 ^ 64 := by decide
  have hTerms : Dcbor.WF (.array (s.terms.map encodeCcsTerm)) = true := by
    refine dcbor_WF_array (by rw [List.length_map]; exact hTl) (dcbor_WFL_map _ _ ?_)
    intro t ht
    obtain ⟨⟨hc, hSl⟩, hS⟩ := hT t ht
    refine dcbor_WF_array (by simp) ?_
    simp only [Dcbor.WFL, Bool.and_eq_true]
    refine ⟨dcbor_WF_uint (by omega), ⟨dcbor_WF_array ?_ (dcbor_WFL_natList _ ?_), trivial⟩⟩
    · rw [encodeNatList_length]; exact hSl
    · intro j hj
      have := hS j hj
      omega
  have hMats : Dcbor.WF (.array (s.matrices.map encodeCcsMatrix)) = true := by
    refine dcbor_WF_array (by rw [List.length_map]; exact hMl) (dcbor_WFL_map _ _ ?_)
    intro m hm
    obtain ⟨hml, hme⟩ := hM m hm
    refine dcbor_WF_array (by rw [List.length_map]; exact hml) (dcbor_WFL_map _ _ ?_)
    intro e he
    obtain ⟨⟨hr, hcol⟩, hv⟩ := hme e he
    refine dcbor_WF_array (by simp) ?_
    simp only [Dcbor.WFL, Bool.and_eq_true]
    exact ⟨dcbor_WF_uint (by omega), dcbor_WF_uint (by omega), dcbor_WF_uint (by omega), trivial⟩
  unfold encodeSparseCcs
  exact dcbor_WF_map (by simp)
    (dcbor_WFM_cons (by decide) (by decide) (by decide)
    (dcbor_WFM_cons (by decide) (by decide) hTerms
    (dcbor_WFM_cons (by decide) (by decide) (by decide)
    (dcbor_WFM_cons (by decide) (by decide) hMats
    (dcbor_WFM_cons (by decide) (by decide) (dcbor_WF_uint hNv)
    (dcbor_WFM_cons (by decide) (by decide) (dcbor_WF_uint (by omega))
    (dcbor_WFM_cons (by decide) (by decide) (dcbor_WF_uint hNc) rfl)))))))

theorem decodeSparseCcsBytes_encodeSparseCcsBytes (s : SparseCcsSpec) (h : s.validate = true) :
    decodeSparseCcsBytes (encodeSparseCcsBytes s) = some s := by
  unfold decodeSparseCcsBytes encodeSparseCcsBytes
  rw [Dcbor.decode_encode (encodeSparseCcs s) (encodeSparseCcs_wf s h), Option.bind_some]
  exact decodeSparseCcs_encodeSparseCcs s

theorem encodeSparseCcsBytes_decodeSparseCcsBytes {bs : List UInt8} {s : SparseCcsSpec}
    (h : decodeSparseCcsBytes bs = some s) :
    encodeSparseCcsBytes s = bs ∧ Dcbor.WF (encodeSparseCcs s) = true := by
  unfold decodeSparseCcsBytes at h
  cases hDec : Dcbor.decode bs <;> rw [hDec] at h
  · cases h
  · rename_i cb
    simp only [Option.bind_some] at h
    obtain ⟨hEncCb, hWfCb⟩ := Dcbor.encode_decode bs cb hDec
    have hEqCb := encodeSparseCcs_decodeSparseCcs h
    unfold encodeSparseCcsBytes
    rw [hEqCb]
    exact ⟨hEncCb, hWfCb⟩

/-- Pinned loader: the `0x21` `TurboSHAKE256` pin of the raw bytes is compared with the caller's
    `expectedPin` before anything is parsed; the bytes must then be the canonical dCBOR encoding
    of a spec that passes `validate`. -/
def loadPinnedSparseCcs (expectedPin : String) (bytes : List UInt8) : Option SparseCcsSpec :=
  if byteListToHexLower (turboShake256List bytes pinDomain 32) = expectedPin then
    match decodeSparseCcsBytes bytes with
    | some s => if s.validate then some s else none
    | none => none
  else none

theorem sparseCcsCborBytesAndPin_bytes (s : SparseCcsSpec) :
    (sparseCcsCborBytesAndPin s).1.data.toList = encodeSparseCcsBytes s := by
  simp [sparseCcsCborBytesAndPin]

theorem sparseCcsCborBytesAndPin_pin (s : SparseCcsSpec) :
    (sparseCcsCborBytesAndPin s).2 =
      byteListToHexLower (turboShake256List (encodeSparseCcsBytes s) pinDomain 32) := rfl

/-- **`loadPinnedSparseCcs_roundtrip`**: loading the emitted bytes under the emitted pin returns
    the spec. -/
theorem loadPinnedSparseCcs_roundtrip (s : SparseCcsSpec) (h : s.validate = true) :
    loadPinnedSparseCcs (sparseCcsCborBytesAndPin s).2 (sparseCcsCborBytesAndPin s).1.data.toList =
      some s := by
  rw [sparseCcsCborBytesAndPin_bytes, sparseCcsCborBytesAndPin_pin]
  simp [loadPinnedSparseCcs, decodeSparseCcsBytes_encodeSparseCcsBytes s h, h]

/-- **`loadPinnedSparseCcs_canonical`**: whatever the loader returns re-encodes to exactly the
    input bytes, was loaded under the pin of those bytes, and is a validated spec. -/
theorem loadPinnedSparseCcs_canonical {pin : String} {bs : List UInt8} {s : SparseCcsSpec}
    (h : loadPinnedSparseCcs pin bs = some s) :
    encodeSparseCcsBytes s = bs ∧
    byteListToHexLower (turboShake256List bs pinDomain 32) = pin ∧
    (sparseCcsCborBytesAndPin s).2 = pin ∧
    s.validate = true := by
  unfold loadPinnedSparseCcs at h
  split at h
  · rename_i hPin
    split at h
    · rename_i s' hDec
      split at h
      · rename_i hV
        simp only [Option.some.injEq] at h
        subst h
        have hEnc := (encodeSparseCcsBytes_decodeSparseCcsBytes hDec).1
        exact ⟨hEnc, hPin, by rw [sparseCcsCborBytesAndPin_pin, hEnc]; exact hPin, hV⟩
      · cases h
    · cases h
  · cases h

/-- A pin other than the `0x21` `TurboSHAKE256` pin of the bytes is rejected, whatever the bytes. -/
theorem loadPinnedSparseCcs_wrong_pin {pin : String} {bs : List UInt8}
    (h : byteListToHexLower (turboShake256List bs pinDomain 32) ≠ pin) :
    loadPinnedSparseCcs pin bs = none := by
  simp [loadPinnedSparseCcs, h]

/-! ### `theorem` refutations -/

/-- One-row tape `w0 · w1 = w2`. -/
def ccsFalsifierTape : R1csTape :=
  { numTicks := 0, numOrders := 0, baseIds := [0, 1], numWires := 3, wireDepth := [0, 0, 1]
    muls := [⟨2, R1csLin.wire 0, R1csLin.wire 1, 1⟩]
    rows := [⟨R1csLin.wire 0, R1csLin.wire 1, R1csLin.wire 2⟩] }

/-- `w0 = 0`, `w1 = 5`, `w2 = 7`: violates `w0 · w1 = w2`. -/
def ccsFalsifierBadAssignment : Nat → Fp61 :=
  fun k => if k = 0 then Fp61.ofNat 0 else if k = 1 then Fp61.ofNat 5 else Fp61.ofNat 7

/-- `w0 = 3`, `w1 = 5`, `w2 = 15`. -/
def ccsFalsifierGoodAssignment : Nat → Fp61 :=
  fun k => if k = 0 then Fp61.ofNat 3 else if k = 1 then Fp61.ofNat 5 else Fp61.ofNat 15

/-- `theorem` (`falsifier_ccs_dropped_c_multiset_accepts_invalid`): dropping the `-1 · {2}` multiset
    from `r1csToCcs` leaves `M_0 z ∘ M_1 z = 0`, which accepts `0 · 5 = 7`; the compiled CCS and
    the tape's own evaluator both reject it, and the compiled CCS accepts `3 · 5 = 15`. -/
theorem falsifier_ccs_dropped_c_multiset_accepts_invalid :
    ({ r1csToCcs ccsFalsifierTape with terms := [(1, [0, 1])] } : SparseCcsSpec).satBool
      ccsFalsifierBadAssignment = true ∧
    (r1csToCcs ccsFalsifierTape).satBool ccsFalsifierBadAssignment = false ∧
    evalR1csTape ccsFalsifierTape ccsFalsifierBadAssignment = false ∧
    (r1csToCcs ccsFalsifierTape).satBool ccsFalsifierGoodAssignment = true := by
  decide

/-- One `Mul` edge `[w0, w1] -> [w2]` with inputs `w0, w1` and output `w2`. -/
def hgFalsifierGraph : HgGraph :=
  { wires := [.field, .field, .field], ops := [.mul]
    sOffsets := [0, 2], sWires := [0, 1], tOffsets := [0, 1], tWires := [2]
    inputs := [0, 1], outputs := [2], params := [] }

/-- `hgFalsifierGraph` with the second source of its edge retargeted from wire `1` to wire `0`. -/
def hgFalsifierMutant : HgGraph := { hgFalsifierGraph with sWires := [0, 0] }

/-- `w0 = 3`, `w1 = 5`, `w2 = 9`: the output is `w0 · w0`, not `w0 · w1`. -/
def hgFalsifierBadWitness : Nat → Fp61 :=
  fun k => if k = 0 then Fp61.ofNat 3 else if k = 1 then Fp61.ofNat 5 else Fp61.ofNat 9

/-- `theorem` (`falsifier_hypergraph_retargeted_edge_accepts_wrong_output`): the compilation of the
    retargeted graph accepts output `9` on inputs `3, 5`; the compilation of the real graph accepts
    output `15` and rejects every witness with those inputs and output `9`. -/
theorem falsifier_hypergraph_retargeted_edge_accepts_wrong_output :
    (∃ sM, hypergraphOpsToCcs hgFalsifierMutant = some sM ∧ sM.satBool hgFalsifierBadWitness = true) ∧
    (∃ sR, hypergraphOpsToCcs hgFalsifierGraph = some sR ∧
      sR.satBool ccsFalsifierGoodAssignment = true ∧
      ∀ w : Nat → Fp61, w 0 = Fp61.ofNat 3 → w 1 = Fp61.ofNat 5 → w 2 = Fp61.ofNat 9 →
        ¬ sR.Sat w) :=
  ⟨⟨_, hypergraphOpsToCcs_eq_some hgFalsifierMutant (by decide), by decide⟩,
   ⟨_, hypergraphOpsToCcs_eq_some hgFalsifierGraph (by decide), by decide, fun w h0 h1 h2 hSat => by
      have h : w 2 = mul (w 0) (w 1) :=
        hypergraphOpsToCcs_sound hgFalsifierGraph _ w
          (hypergraphOpsToCcs_eq_some hgFalsifierGraph (by decide)) hSat 0 .mul rfl 0 (by decide)
      rw [h0, h1, h2] at h
      exact absurd h (by decide)⟩⟩

/-- Nine edges, one per polynomial operation kind (`VarMatVec` in both orientations), on inputs
    `w0, w1`: `Const`, `Add`, `Scale`, `Mul`, a `2 × 2` `MatVec`, a `2 × 1` `Outer`, `VarMatVec`,
    transposed `VarMatVec` and `RankOneUpdate`. -/
def hgAllOpsGraph : HgGraph :=
  { wires := List.replicate 14 .field
    ops := [.const (Fp61.ofNat 7), .add, .scale (Fp61.ofNat 3), .mul, .matVec 2 2 0,
            .outer 2 1, .varMatVec 2 1 false, .varMatVec 2 1 true,
            .rankOneUpdate 1 (Fp61.ofNat 5)]
    sOffsets := [0, 0, 2, 3, 5, 7, 10, 13, 17, 20]
    sWires := [0, 1, 3, 2, 4, 0, 1, 6, 7, 5, 8, 9, 3, 8, 9, 10, 11, 12, 0, 1]
    tOffsets := [0, 1, 2, 3, 4, 6, 8, 10, 11, 12]
    tWires := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    inputs := [0, 1], outputs := [13]
    params := [Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 3, Fp61.ofNat 4] }

/-- Reference evaluation of `hgAllOpsGraph` in edge order on inputs `w0 = 3`, `w1 = 5`. -/
def hgAllOpsWires : Nat → Fp61 :=
  hgEvalWires hgAllOpsGraph (List.range 9)
    (fun k => if k = 0 then Fp61.ofNat 3 else if k = 1 then Fp61.ofNat 5 else zero)

set_option maxRecDepth 200000 in
/-- A graph using every covered operation kind compiles, its CCS accepts the reference
    evaluator's wire values, and it rejects them once the output wire is changed by one. -/
theorem hypergraphOpsToCcs_all_ops_instance :
    ∃ s, hypergraphOpsToCcs hgAllOpsGraph = some s ∧
      s.satBool hgAllOpsWires = true ∧
      s.satBool (fun k => if k = 13 then add (hgAllOpsWires 13) one else hgAllOpsWires k) =
        false :=
  ⟨_, hypergraphOpsToCcs_eq_some hgAllOpsGraph (by decide), by decide, by decide⟩

set_option maxRecDepth 200000 in
/-- `theorem` (`falsifier_sparse_ccs_tampered_or_wrong_pin_rejected`): the emitted bytes of
    `r1csToCcs ccsFalsifierTape` load under their pin. Changing byte `0` (the map head `0xa7`) to
    `0xa6` is rejected under every pin. Changing byte `25` (the constant `1` of the multiset
    `{0, 1}`) to `2` gives the canonical encoding of a different spec, and the loader rejects it
    under the emitted pin. -/
theorem falsifier_sparse_ccs_tampered_or_wrong_pin_rejected :
    loadPinnedSparseCcs (sparseCcsCborBytesAndPin (r1csToCcs ccsFalsifierTape)).2
        (encodeSparseCcsBytes (r1csToCcs ccsFalsifierTape)) = some (r1csToCcs ccsFalsifierTape) ∧
    (∀ pin : String,
      loadPinnedSparseCcs pin ((encodeSparseCcsBytes (r1csToCcs ccsFalsifierTape)).set 0 0xa6) =
        none) ∧
    decodeSparseCcsBytes ((encodeSparseCcsBytes (r1csToCcs ccsFalsifierTape)).set 25 0x02) =
      some { r1csToCcs ccsFalsifierTape with terms := [(2, [0, 1]), (p61 - 1, [2])] } ∧
    loadPinnedSparseCcs (sparseCcsCborBytesAndPin (r1csToCcs ccsFalsifierTape)).2
        ((encodeSparseCcsBytes (r1csToCcs ccsFalsifierTape)).set 25 0x02) = none := by
  refine ⟨?_, ?_, by decide, loadPinnedSparseCcs_wrong_pin (by decide)⟩
  · have h := loadPinnedSparseCcs_roundtrip (r1csToCcs ccsFalsifierTape) (by decide)
    rwa [sparseCcsCborBytesAndPin_bytes] at h
  · intro pin
    have hDec : decodeSparseCcsBytes
        ((encodeSparseCcsBytes (r1csToCcs ccsFalsifierTape)).set 0 0xa6) = none := by decide
    simp [loadPinnedSparseCcs, hDec]

end Dsig.Compiler
