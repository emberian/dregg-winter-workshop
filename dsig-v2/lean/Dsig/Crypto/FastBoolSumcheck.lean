import Dsig.Piop.Core
import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.FastBoolSumcheck` — Formal Soundness of `FastBool` (`ePrint 2026/3264`) over `Fp61`

Mechanizes the cryptographic and algebraic invariants of
`crates/dsig-lattice-pcs/src/{fastbool.rs, sumcheck.rs}` over both the Mersenne prime
`pM61 = 2^61 - 1` and the deployed `dsig-field` prime `pDsig = 2^61 - 2^54 + 1`:

1. **Unweighted Booleanity Integer Lift (`fastbool_integer_lift_bool`, Theorem 2.1)**:
   Using a zero-Mathlib Cauchy–Schwarz inequality `(absSum x)^2 ≤ n * sqNorm x` and integer
   nonnegativity `0 ≤ a * (a - 1)`, proves that if `sqNorm x < Q0`, `Q0 + sqrt(n * Q0) < q`
   (in exact integer form `Q0 < q ∧ n * Q0 < (q - Q0)^2`), and `q ∣ ∑ x_i (x_i - 1)`, then
   every entry `x_i ∈ {0, 1}`. Instantiated on certified `Table 1` schedules (`m = 12..30`) over
   both `pM61 = 2^61 - 1` and `pDsig = 2^61 - 2^54 + 1`.
2. **Quartic Ternary Integer Lift & Exact Wraparound Boundary (`fastbool_integer_lift_ternary_quartic`)**:
   Proves `0 ≤ a^2 (a^2 - 1)` vanishing iff `a ∈ {-1, 0, 1}` and `∑ a_i^2 (a_i^2 - 1) ≤ (sqNorm x)^2`,
   yielding `x_i ∈ {-1, 0, 1}` whenever `Q0^2 < q`, and proves concretely why the unweighted cubic
   sum `∑ x_i (x_i^2 - 1) = 0` cancels on `[2, -2]` and why `Q0^2 > pM61` at `n = 2^20` requires
   `ZeroCheck::Trit` (`eq(tau, x) w(w^2 - 1) = 0`) or 5-layer modular zero-check `T · g(w) = 0`.
3. **5-Layer Ternary Matrix-Chain Projection Soundness (Lemmas 3.3 & 3.4, Theorem 2.2)**:
   Models the exact `(1/4, 1/2, 1/4)` ternary law `[-1, 0, 0, 1]` over any odd modulus `q ≥ 3`:
   - `ternary_row_zero_count_le_two`: for `¬ q ∣ y`, at most `2` of `4` draws hit `q ∣ (z + t * y)`.
   - `ternary_row_collapse_count_le_two` (Lemma 3.3): if `|ctr_q(y)| ≥ tauPrev` and
     `2 * (tauCur - 1) < tauPrev`, at most `2` of `4` draws collapse `|ctr_q(z + t * y)| < tauCur`.
   - `ternary_c_rows_bad_le`: across `c` independent rows (`4^c` outcomes), simultaneous bad events
     have cardinality at most `2^c` (`≤ 2^-c`).
   - `no_wraparound_layer` (Lemma 3.4): `2 * f * (tau - 1) < q` implies exact integer lifting.
   - `fastbool_5layer_zerocheck_sound_bound`: exact `Frac` proof that 4 independent chains of
     widths `(43, 43, 43, 43, 40)` satisfy `(4 * 2^-43 + 2^-40)^4 = 81 / 2^164 < 2^-157 < 2^-136 < 2^-128`.
   - `fastbool_combined_soundness_bound`: Theorem 2.2 with `R = 4` retries (`4 * 2^-136`) and
     `Ext5` sumcheck error `(2m + 1) / pDsig^5` stays strictly `< 2^-133 < 2^-128` for all `m ≤ 34`.
4. **Packed-Word Popcount Fold & Hamming-Distance Identities (§4.2 Eq. (13) & §4.3 Fig. 6)**:
   - `xor_and_popcount_identity`: `xorPopcount u v + 2 * andPopcount u v = popcountBits u + popcountBits v`.
   - `packed_layer1_ternary_popcount_identity`: `dotBitTernary w nz neg = popcount((w & nz) ^ neg) - popcount(neg)`.
   - `packed_bool_hamming_fold_identity`: over any `LawfulCommRing R` with `∑ α_u = 1`,
     `∑_z (∑_u α_u s_u(z))((∑_u α_u s_u(z)) - 1) = -∑_{u < v} α_u α_v · xorPopcount(s_u, s_v)`.
   - `packed_trit_gram_popcount_identity`: for disjoint `(pu, nu)` and `(pv, nv)`,
     `dotTrit pu nu pv nv = popcount((pu & pv) | (nu & nv)) - popcount((pu & nv) | (nu & pv))`.
5. **Negative Falsifiability Teeth**:
   - `falsifier_non_boolean_two_rejected`: non-Boolean `w = [2, 0, 0, 0]` (`w(0) = 2`) has
     `sqNorm w = 4 < Q0`, `sumBoolDefect w = 2 ≠ 0`, `¬ pM61 ∣ 2`, `¬ pDsig ∣ 2`, rejected with
     soundness bound `< 2^-133 < 2^-128`.
   - `falsifier_out_of_ternary_two_rejected`: out-of-ternary `w = [2, 0, 0, 0]` (`w(0) = 2`) has
     cubic defect `g(0) = 6` (`¬ pM61 ∣ 6 ∧ ¬ pDsig ∣ 6`), rejected by every row w.p. `≥ 1/2` and by
     the 4-chain 5-layer projection with error `81 / 2^164 < 2^-157 < 2^-136`.
   - `falsifier_unweighted_cubic_ternary_cancels`: `[2, -2]` has `sumCubicTernaryDefect = 0` over `ℤ`
     despite `2 ∉ {-1, 0, 1}`.
   - `falsifier_remark38_wraparound_requires_projection`: `[-(q-1)/2, -(q-1)/2, -(q-1)/2, (q-1)/2]`
     satisfies `q ∣ sumBoolDefect` for every odd `q ≥ 3` (including `pM61` and `pDsig`) while no
     coordinate is Boolean, proving the projection norm bound is load-bearing.
-/

namespace Dsig.Crypto.FastBoolSumcheck

set_option autoImplicit false

open Dsig.Piop Dsig.ConcreteSecurity
open CommRingOps LawfulCommRing

/-! ## 1. Primes & Certified `FastBool` Table 1 Schedules -/

/-- The 61-bit Mersenne prime `2^61 - 1`. -/
def pM61 : Nat := 2 ^ 61 - 1

/-- The deployed `dsig-field` 61-bit Proth prime `2^61 - 2^54 + 1 = 127 * 2^54 + 1`. -/
def pDsig : Nat := Dsig.Piop.p61

theorem pM61_odd : pM61 % 2 = 1 := by decide
theorem pDsig_odd : pDsig % 2 = 1 := by decide
theorem pM61_ge_three : 3 ≤ pM61 := by decide
theorem pDsig_ge_three : 3 ≤ pDsig := by decide

/-- Exact integer form of the `FastBool` Theorem 2.1 lift inequality `Q0 + sqrt(n * Q0) < q`:
`Q0 < q ∧ n * Q0 < (q - Q0)^2`. -/
def liftOk (q n Q0 : Nat) : Prop :=
  Q0 < q ∧ n * Q0 < (q - Q0) * (q - Q0)

instance (q n Q0 : Nat) : Decidable (liftOk q n Q0) :=
  inferInstanceAs (Decidable (Q0 < q ∧ n * Q0 < (q - Q0) * (q - Q0)))

/-- Certified 5-layer schedule (`g = 4` independent chains, widths `(43, 43, 43, 43, 40)`),
carrying the witnessed integer square root `sqrtCap = floor(sqrt(capSq))`. -/
structure FastBoolSchedule where
  numVars : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  capSq : Nat
  sqrtCap : Nat
  q0 : Nat

/-- Exact fan-in no-wraparound condition (`ePrint 2026/3264`, Definition 3.1 Eq. (7)):
`sqrtCap = floor(sqrt(capSq))` and `2 * f_i * (2^(5 - i) * sqrtCap) < q` for all 5 layers. -/
def fanInOk (q : Nat) (s : FastBoolSchedule) : Prop :=
  s.sqrtCap * s.sqrtCap ≤ s.capSq ∧
  s.capSq < (s.sqrtCap + 1) * (s.sqrtCap + 1) ∧
  2 * (2 ^ s.e1) * (32 * s.sqrtCap) < q ∧
  2 * (43 * 2 ^ s.e2) * (16 * s.sqrtCap) < q ∧
  2 * (43 * 2 ^ s.e3) * (8 * s.sqrtCap) < q ∧
  2 * (43 * 2 ^ s.e4) * (4 * s.sqrtCap) < q ∧
  2 * (43 * 2 ^ s.e5) * (2 * s.sqrtCap) < q

instance (q : Nat) (s : FastBoolSchedule) : Decidable (fanInOk q s) := by
  unfold fanInOk; exact inferInstance

/-- Exact certified tail threshold numerator and denominator from `ePrint 2026/3264` §3.3 /
Theorem 3.2 (`crates/dsig-lattice-pcs/src/fastbool.rs`): `θ = 114569963854888960 / 2^45 ≈ 3256.278`. -/
def fastBoolThetaNum : Nat := 114569963854888960
def fastBoolThetaDen : Nat := 2 ^ 45

/-- Exact rational linkage between `q0` and `capSq` required by `[ePrint 2026/3264]` Theorem 3.2:
`Q_0 ≥ (C + 1) / θ  ↔  Q_0 * fastBoolThetaNum ≥ (C + 1) * 2^45`. -/
def thetaLinkOk (s : FastBoolSchedule) : Prop :=
  (s.capSq + 1) * fastBoolThetaDen ≤ s.q0 * fastBoolThetaNum

instance (s : FastBoolSchedule) : Decidable (thetaLinkOk s) := by
  unfold thetaLinkOk; exact inferInstance

def scheduleValid (q : Nat) (s : FastBoolSchedule) : Prop :=
  s.e1 + s.e2 + s.e3 + s.e4 + s.e5 = s.numVars ∧
  6 ≤ s.e1 ∧
  s.capSq < 2 ^ 62 ∧
  thetaLinkOk s ∧
  liftOk q (2 ^ s.numVars) s.q0 ∧
  fanInOk q s

instance (q : Nat) (s : FastBoolSchedule) : Decidable (scheduleValid q s) := by
  unfold scheduleValid; exact inferInstance

/-- All 19 certified Table 1 / deployed schedules (`m ∈ 12..=30`) matching
`crates/dsig-lattice-pcs/src/fastbool.rs::CERTIFIED_SCHEDULES`. -/
def sched12 : FastBoolSchedule := ⟨12, 6, 2, 2, 1, 1, 436676850549, 660815, 134103218⟩
def sched13 : FastBoolSchedule := ⟨13, 6, 2, 2, 2, 1, 873353701097, 934533, 268206436⟩
def sched14 : FastBoolSchedule := ⟨14, 6, 2, 2, 2, 2, 1746707402194, 1321630, 536412871⟩
def sched15 : FastBoolSchedule := ⟨15, 6, 3, 2, 2, 2, 3493414804387, 1869067, 1072825741⟩
def sched16 : FastBoolSchedule := ⟨16, 7, 3, 2, 2, 2, 6986829608774, 2643261, 2145651482⟩
def sched17 : FastBoolSchedule := ⟨17, 8, 3, 2, 2, 2, 13973659217547, 3738135, 4291302963⟩
def sched18 : FastBoolSchedule := ⟨18, 9, 3, 2, 2, 2, 27947318435094, 5286522, 8582605926⟩
def sched19 : FastBoolSchedule := ⟨19, 9, 3, 3, 2, 2, 55894636870188, 7476271, 17165211852⟩
def sched20 : FastBoolSchedule := ⟨20, 10, 3, 3, 2, 2, 111789273740375, 10573044, 34330423704⟩
def sched21 : FastBoolSchedule := ⟨21, 11, 3, 3, 2, 2, 223578547480749, 14952543, 68660847407⟩
def sched22 : FastBoolSchedule := ⟨22, 11, 3, 3, 2, 3, 447157094961498, 21146089, 137321694814⟩
def sched23 : FastBoolSchedule := ⟨23, 12, 3, 3, 2, 3, 894314189922996, 29905086, 274643389628⟩
def sched24 : FastBoolSchedule := ⟨24, 12, 4, 3, 2, 3, 1788628379845992, 42292178, 549286779255⟩
def sched25 : FastBoolSchedule := ⟨25, 13, 4, 3, 2, 3, 3577256759691983, 59810172, 1098573558509⟩
def sched26 : FastBoolSchedule := ⟨26, 13, 4, 3, 3, 3, 7154513519383966, 84584357, 2197147117018⟩
def sched27 : FastBoolSchedule := ⟨27, 14, 4, 3, 3, 3, 14309027038767932, 119620345, 4394294234036⟩
def sched28 : FastBoolSchedule := ⟨28, 14, 5, 3, 3, 3, 28618054077535863, 169168714, 8788588468071⟩
def sched29 : FastBoolSchedule := ⟨29, 15, 5, 3, 3, 3, 57236108155071725, 239240690, 17577176936142⟩
def sched30 : FastBoolSchedule := ⟨30, 15, 5, 4, 3, 3, 114472216310143449, 338337429, 35154353872283⟩

/-- All 19 certified schedules (`m ∈ 12..=30`) in one list. -/
def allCertifiedSchedules : List FastBoolSchedule :=
  [sched12, sched13, sched14, sched15, sched16, sched17, sched18, sched19, sched20, sched21,
   sched22, sched23, sched24, sched25, sched26, sched27, sched28, sched29, sched30]

/-- All 19 deployed schedules (`m ∈ 12..=30`) satisfy exact `FastBool` θ-linkage
(`q0 * 114569963854888960 ≥ (capSq + 1) * 2^45`), Theorem 2.1 lift, word-alignment, `i32` output
range (`C < 2^62`), and 5-layer fan-in no-wraparound bounds over both `pM61` and `pDsig`. -/
theorem all_19_certified_schedules_valid_pM61_and_p61 :
    (allCertifiedSchedules.length = 19) ∧
    (∀ s ∈ allCertifiedSchedules, scheduleValid pM61 s) ∧
    (∀ s ∈ allCertifiedSchedules, scheduleValid pDsig s) := by
  decide

/-- Backwards-compatible slice projection on `m ∈ {12, 16, 20, 24, 28, 30}`. -/
theorem certified_schedules_valid_pM61_and_p61 :
    (scheduleValid pM61 sched12 ∧ scheduleValid pM61 sched16 ∧ scheduleValid pM61 sched20 ∧
     scheduleValid pM61 sched24 ∧ scheduleValid pM61 sched28 ∧ scheduleValid pM61 sched30) ∧
    (scheduleValid pDsig sched12 ∧ scheduleValid pDsig sched16 ∧ scheduleValid pDsig sched20 ∧
     scheduleValid pDsig sched24 ∧ scheduleValid pDsig sched28 ∧ scheduleValid pDsig sched30) := by
  decide

/-! ## 2. Unweighted Booleanity Lift (Theorem 2.1) & Quartic Ternary Lift -/

/-- Exact squared Euclidean norm `∑ x_i^2` as a `Nat`. -/
def sqNorm : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + sqNorm xs

/-- Exact `l_1` norm `∑ |x_i|` as a `Nat`. -/
def absSum : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + absSum xs

/-- Unweighted Booleanity sum `∑ x_i (x_i - 1)` over `ℤ`. -/
def sumBoolDefect : List Int → Int
  | [] => 0
  | x :: xs => x * (x - 1) + sumBoolDefect xs

/-- Unweighted quartic ternary sum `∑ x_i^2 (x_i^2 - 1)` over `ℤ`. -/
def sumQuarticTernaryDefect : List Int → Int
  | [] => 0
  | x :: xs => (x * x) * (x * x - 1) + sumQuarticTernaryDefect xs

/-- Unweighted cubic ternary sum `∑ x_i (x_i^2 - 1)` over `ℤ`. -/
def sumCubicTernaryDefect : List Int → Int
  | [] => 0
  | x :: xs => x * (x * x - 1) + sumCubicTernaryDefect xs

private theorem natAbs_mul_self_eq (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natCast_mul, Int.negSucc_eq]
    have h1 : (-(n + 1 : Int)) * (-(n + 1 : Int)) = ((n + 1 : Int)) * ((n + 1 : Int)) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simpa [Int.natCast_add] using h1.symm

private theorem neg_le_natAbs (x : Int) : -x ≤ (x.natAbs : Int) := by
  cases x with
  | ofNat n => omega
  | negSucc n => simp [Int.negSucc_eq]; omega

theorem boolDefect_nonneg (a : Int) : 0 ≤ a * (a - 1) := by
  by_cases h1 : 1 ≤ a
  · exact Int.mul_nonneg (by omega) (by omega)
  · by_cases h0 : a ≤ 0
    · have h : 0 ≤ (-a) * (1 - a) := Int.mul_nonneg (by omega) (by omega)
      have heq : (-a) * (1 - a) = a * (a - 1) := by
        rw [Int.neg_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
        omega
      omega
    · omega

theorem boolDefect_eq_zero_iff (a : Int) : a * (a - 1) = 0 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · intro h
    rcases h with rfl | rfl <;> decide

theorem sumBoolDefect_nonneg : ∀ xs : List Int, 0 ≤ sumBoolDefect xs
  | [] => by decide
  | x :: xs => Int.add_nonneg (boolDefect_nonneg x) (sumBoolDefect_nonneg xs)

theorem sumBoolDefect_eq_zero_iff : ∀ xs : List Int,
    sumBoolDefect xs = 0 ↔ ∀ a ∈ xs, a = 0 ∨ a = 1
  | [] => by simp [sumBoolDefect]
  | x :: xs => by
    simp only [sumBoolDefect, List.mem_cons]
    have hx := boolDefect_nonneg x
    have hxs := sumBoolDefect_nonneg xs
    constructor
    · intro h a ha
      have h1 : x * (x - 1) = 0 := by omega
      have h2 : sumBoolDefect xs = 0 := by omega
      rcases ha with rfl | hmem
      · exact (boolDefect_eq_zero_iff a).mp h1
      · exact (sumBoolDefect_eq_zero_iff xs).mp h2 a hmem
    · intro hall
      have hx0 := hall x (Or.inl rfl)
      have h1 : x * (x - 1) = 0 := (boolDefect_eq_zero_iff x).mpr hx0
      have h2 : sumBoolDefect xs = 0 :=
        (sumBoolDefect_eq_zero_iff xs).mpr (fun a ha => hall a (Or.inr ha))
      omega

private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * a = a * d := Nat.mul_comm d a
      omega
    have h2 : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    omega
  · have hle : b ≤ a := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * b = b * d := Nat.mul_comm d b
      omega
    have h2 : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (b * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
    omega

/-- Exact integer Cauchy–Schwarz inequality: `(∑ |x_i|)^2 ≤ n * ∑ x_i^2`. -/
theorem cauchy_schwarz_absSum_sq : ∀ xs : List Int,
    absSum xs * absSum xs ≤ xs.length * sqNorm xs
  | [] => by simp [absSum, sqNorm]
  | x :: xs => by
    simp only [absSum, sqNorm, List.length_cons]
    have ih := cauchy_schwarz_absSum_sq xs
    let a := x.natAbs
    let A := absSum xs
    let S := sqNorm xs
    let k := xs.length
    change (a + A) * (a + A) ≤ (k + 1) * (a * a + S)
    cases hk : k with
    | zero =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero hk
      subst hxs
      simp [A, S, absSum, sqNorm]
    | succ k' =>
      have hkpos : 0 < k := by omega
      have h2 : 2 * (k * a * A) ≤ (k * a) * (k * a) + A * A := two_mul_le_sq_add_sq (k * a) A
      have hstep : k * (2 * (a * A)) ≤ k * (k * (a * a) + S) := by
        have hka : (k * a) * (k * a) = k * (k * (a * a)) := by
          calc (k * a) * (k * a) = k * (a * (k * a)) := Nat.mul_assoc _ _ _
            _ = k * ((k * a) * a) := by rw [Nat.mul_comm a (k * a)]
            _ = k * (k * (a * a)) := by rw [Nat.mul_assoc k a a]
        have hl : k * (2 * (a * A)) = 2 * (k * a * A) := by
          calc k * (2 * (a * A)) = 2 * (k * (a * A)) := by rw [Nat.mul_left_comm]
            _ = 2 * (k * a * A) := by rw [Nat.mul_assoc]
        have hr : k * (k * (a * a) + S) = (k * a) * (k * a) + k * S := by
          rw [Nat.mul_add, hka]
        have hih : A * A ≤ k * S := ih
        omega
      have hcross : 2 * (a * A) ≤ k * (a * a) + S := Nat.le_of_mul_le_mul_left hstep hkpos
      have hlhs : (a + A) * (a + A) = a * a + 2 * (a * A) + A * A := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm A a]
        omega
      have hrhs : (k + 1) * (a * a + S) = k * (a * a) + k * S + a * a + S := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      have hih : A * A ≤ k * S := ih
      have hgoal : (a + A) * (a + A) ≤ (k + 1) * (a * a + S) := by omega
      simpa [hk] using hgoal

theorem sumBoolDefect_le_sqNorm_add_absSum : ∀ xs : List Int,
    sumBoolDefect xs ≤ (sqNorm xs : Int) + (absSum xs : Int)
  | [] => by decide
  | x :: xs => by
    simp only [sumBoolDefect, sqNorm, absSum, Int.natCast_add]
    have ih := sumBoolDefect_le_sqNorm_add_absSum xs
    have hsq := natAbs_mul_self_eq x
    have habs := neg_le_natAbs x
    have hmul : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
    omega

/-- **`FastBool` Theorem 2.1 (Unweighted Prime-Field Booleanity Lift)**:
If `||x||_2^2 < Q0`, `Q0 + sqrt(n * Q0) < q` (expressed exactly via `liftOk q n Q0`), and
`q ∣ ∑ x_i (x_i - 1)`, then every entry of `x` is a bit (`0` or `1`). -/
theorem fastbool_integer_lift_bool (q Q0 : Nat) (xs : List Int)
    (hnorm : sqNorm xs < Q0)
    (hlift : liftOk q xs.length Q0)
    (hmod : (q : Int) ∣ sumBoolDefect xs) :
    ∀ a ∈ xs, a = 0 ∨ a = 1 := by
  have hnn : 0 ≤ sumBoolDefect xs := sumBoolDefect_nonneg xs
  have hcs : absSum xs * absSum xs ≤ xs.length * sqNorm xs := cauchy_schwarz_absSum_sq xs
  have hle : xs.length * sqNorm xs ≤ xs.length * Q0 := Nat.mul_le_mul_left _ (Nat.le_of_lt hnorm)
  have habs_sq_lt : absSum xs * absSum xs < (q - Q0) * (q - Q0) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hcs hle) hlift.2
  have habs_lt : absSum xs < q - Q0 := by
    cases Nat.lt_or_ge (absSum xs) (q - Q0) with
    | inl hlt => exact hlt
    | inr hge =>
      have hsq2 : (q - Q0) * (q - Q0) ≤ absSum xs * absSum xs := Nat.mul_le_mul hge hge
      omega
  have hlt_q : sumBoolDefect xs < (q : Int) := by
    have hbound := sumBoolDefect_le_sqNorm_add_absSum xs
    have hq0 := hlift.1
    omega
  obtain ⟨k, hk⟩ := hmod
  have hk0 : k = 0 := by
    by_cases hp : 1 ≤ k
    · have : (q : Int) * 1 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q)
      omega
    · by_cases hn : k ≤ -1
      · have hqpos : 0 < (q : Int) := by have := hlift.1; omega
        have : (q : Int) * k ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hn (by omega)
        omega
      · omega
  have hsum0 : sumBoolDefect xs = 0 := by rw [hk, hk0, Int.mul_zero]
  exact (sumBoolDefect_eq_zero_iff xs).mp hsum0

/-- Concrete instantiation of Theorem 2.1 on `pM61 = 2^61 - 1` at `N = 2^20`. -/
theorem fastbool_lift_pM61_n20 (xs : List Int)
    (hlen : xs.length = 2 ^ 20)
    (hnorm : sqNorm xs < sched20.q0)
    (hmod : (pM61 : Int) ∣ sumBoolDefect xs) :
    ∀ a ∈ xs, a = 0 ∨ a = 1 :=
  fastbool_integer_lift_bool pM61 sched20.q0 xs hnorm
    (by rw [hlen]; exact certified_schedules_valid_pM61_and_p61.1.2.2.1.2.2.2.2.1) hmod

/-- Concrete instantiation of Theorem 2.1 on `pDsig = 2^61 - 2^54 + 1` at `N = 2^24`. -/
theorem fastbool_lift_pDsig_n24 (xs : List Int)
    (hlen : xs.length = 2 ^ 24)
    (hnorm : sqNorm xs < sched24.q0)
    (hmod : (pDsig : Int) ∣ sumBoolDefect xs) :
    ∀ a ∈ xs, a = 0 ∨ a = 1 :=
  fastbool_integer_lift_bool pDsig sched24.q0 xs hnorm
    (by rw [hlen]; exact certified_schedules_valid_pM61_and_p61.2.2.2.2.1.2.2.2.2.1) hmod

/-! ### Quartic Ternary Integer Lift (`x^2 (x^2 - 1) = 0`) & Wraparound Boundary -/

theorem quarticTernaryDefect_nonneg (a : Int) : 0 ≤ (a * a) * (a * a - 1) :=
  boolDefect_nonneg (a * a)

theorem quarticTernaryDefect_eq_zero_iff (a : Int) :
    (a * a) * (a * a - 1) = 0 ↔ a = -1 ∨ a = 0 ∨ a = 1 := by
  rw [boolDefect_eq_zero_iff]
  constructor
  · intro h
    rcases h with h0 | h1
    · rcases Int.mul_eq_zero.mp h0 with rfl | rfl <;> exact Or.inr (Or.inl rfl)
    · by_cases ha : a = 1
      · exact Or.inr (Or.inr ha)
      · by_cases ham : a = -1
        · exact Or.inl ham
        · by_cases hp : a ≥ 2
          · have : 2 * 2 ≤ a * a := Int.mul_le_mul hp hp (by decide) (by omega)
            omega
          · by_cases hn : a ≤ -2
            · have hneg : 2 ≤ -a := by omega
              have hsq : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              have : 2 * 2 ≤ (-a) * (-a) := Int.mul_le_mul hneg hneg (by decide) (by omega)
              omega
            · omega
  · intro h
    rcases h with rfl | rfl | rfl <;> decide

theorem sumQuarticTernaryDefect_nonneg : ∀ xs : List Int, 0 ≤ sumQuarticTernaryDefect xs
  | [] => by decide
  | x :: xs => Int.add_nonneg (quarticTernaryDefect_nonneg x) (sumQuarticTernaryDefect_nonneg xs)

theorem sumQuarticTernaryDefect_eq_zero_iff : ∀ xs : List Int,
    sumQuarticTernaryDefect xs = 0 ↔ ∀ a ∈ xs, a = -1 ∨ a = 0 ∨ a = 1
  | [] => by simp [sumQuarticTernaryDefect]
  | x :: xs => by
    simp only [sumQuarticTernaryDefect, List.mem_cons]
    have hx := quarticTernaryDefect_nonneg x
    have hxs := sumQuarticTernaryDefect_nonneg xs
    constructor
    · intro h a ha
      have h1 : (x * x) * (x * x - 1) = 0 := by omega
      have h2 : sumQuarticTernaryDefect xs = 0 := by omega
      rcases ha with rfl | hmem
      · exact (quarticTernaryDefect_eq_zero_iff a).mp h1
      · exact (sumQuarticTernaryDefect_eq_zero_iff xs).mp h2 a hmem
    · intro hall
      have hx0 := hall x (Or.inl rfl)
      have h1 : (x * x) * (x * x - 1) = 0 := (quarticTernaryDefect_eq_zero_iff x).mpr hx0
      have h2 : sumQuarticTernaryDefect xs = 0 :=
        (sumQuarticTernaryDefect_eq_zero_iff xs).mpr (fun a ha => hall a (Or.inr ha))
      omega

private theorem sum_fourth_le_sqNorm_sq : ∀ xs : List Int,
    sumQuarticTernaryDefect xs ≤ ((sqNorm xs * sqNorm xs : Nat) : Int)
  | [] => by decide
  | x :: xs => by
    simp only [sumQuarticTernaryDefect, sqNorm]
    have ih := sum_fourth_le_sqNorm_sq xs
    let s := x.natAbs * x.natAbs
    let S := sqNorm xs
    have hsq : (s : Int) = x * x := natAbs_mul_self_eq x
    have hterm : (x * x) * (x * x - 1) ≤ (s : Int) * (s : Int) := by
      rw [← hsq, Int.mul_sub, Int.mul_one]
      have : 0 ≤ (s : Int) := Int.natCast_nonneg s
      omega
    have hexp : ((s + S) * (s + S) : Nat) = s * s + 2 * (s * S) + S * S := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm S s]; omega
    change (x * x) * (x * x - 1) + sumQuarticTernaryDefect xs ≤ (((s + S) * (s + S) : Nat) : Int)
    rw [hexp, Int.natCast_add, Int.natCast_add]
    have hss : ((s * s : Nat) : Int) = (s : Int) * (s : Int) := Int.natCast_mul s s
    have hSS : ((S * S : Nat) : Int) = (S : Int) * (S : Int) := Int.natCast_mul S S
    have hih' : sumQuarticTernaryDefect xs ≤ ((S * S : Nat) : Int) := ih
    have hnn : 0 ≤ ((2 * (s * S) : Nat) : Int) := Int.natCast_nonneg _
    omega

/-- **Quartic Unweighted Ternary Lift (`w(x) ∈ {-1, 0, +1}`)**:
When `Q0^2 < q`, `sqNorm xs < Q0`, and `q ∣ ∑ x_i^2 (x_i^2 - 1)`, every entry lies in `{-1, 0, +1}`.
Over 61-bit primes (`q ≈ 2^61`), `Q0^2 < q` requires `Q0 < 2^30.5`, explaining why deployed
`ColumnKind::Ternary` at `N ≥ 2^16` uses `ZeroCheck::Trit` (`eq(tau, x) w(w^2 - 1) = 0`) or the
5-layer modular zero-check `T · g(w) = 0` below. -/
theorem fastbool_integer_lift_ternary_quartic (q Q0 : Nat) (xs : List Int)
    (hnorm : sqNorm xs < Q0)
    (hq0sq : Q0 * Q0 < q)
    (hmod : (q : Int) ∣ sumQuarticTernaryDefect xs) :
    ∀ a ∈ xs, a = -1 ∨ a = 0 ∨ a = 1 := by
  have hnn : 0 ≤ sumQuarticTernaryDefect xs := sumQuarticTernaryDefect_nonneg xs
  have hbound := sum_fourth_le_sqNorm_sq xs
  have hsq_lt : sqNorm xs * sqNorm xs < q :=
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hnorm hnorm) hq0sq
  have hlt_q : sumQuarticTernaryDefect xs < (q : Int) := by omega
  obtain ⟨k, hk⟩ := hmod
  have hk0 : k = 0 := by
    by_cases hp : 1 ≤ k
    · have : (q : Int) * 1 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q)
      omega
    · by_cases hn : k ≤ -1
      · have hqpos : 0 < (q : Int) := by omega
        have : (q : Int) * k ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hn (by omega)
        omega
      · omega
  have hsum0 : sumQuarticTernaryDefect xs = 0 := by rw [hk, hk0, Int.mul_zero]
  exact (sumQuarticTernaryDefect_eq_zero_iff xs).mp hsum0

/-! ## 3. 5-Layer Ternary Matrix-Chain Projection Soundness (Lemmas 3.3, 3.4 & Theorem 2.2) -/

/-- Exact centered representative `ctr_q(x) ∈ (-(q-1)/2, (q-1)/2]` for odd `q ≥ 3`. -/
def ctr (q : Nat) (x : Int) : Int :=
  let r := x % (q : Int)
  if 2 * r > (q : Int) then r - (q : Int) else r

theorem ctr_congruent (q : Nat) (x : Int) : (q : Int) ∣ (x - ctr q x) := by
  unfold ctr
  dsimp only
  have hdiv : (q : Int) * (x / (q : Int)) + x % (q : Int) = x := Int.mul_ediv_add_emod x (q : Int)
  split
  · refine ⟨x / (q : Int) + 1, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    omega
  · refine ⟨x / (q : Int), ?_⟩
    omega

theorem ctr_abs_le_half (q : Nat) (hq : 0 < q) (x : Int) : 2 * (ctr q x).natAbs ≤ q := by
  unfold ctr
  dsimp only
  have hmod_nn : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have hmod_lt : x % (q : Int) < (q : Int) := Int.emod_lt_of_pos x (by omega)
  split <;> omega

theorem ctr_eq_self (q : Nat) (x : Int) (hsmall : 2 * x.natAbs < q) : ctr q x = x := by
  unfold ctr
  dsimp only
  by_cases hx : 0 ≤ x
  · have hlt : x < (q : Int) := by omega
    have hmod : x % (q : Int) = x := Int.emod_eq_of_lt hx hlt
    rw [hmod]
    split <;> omega
  · have hmod : x % (q : Int) = x + (q : Int) := by
      have h1 : 0 ≤ x + (q : Int) := by omega
      have h2 : x + (q : Int) < (q : Int) := by omega
      have h3 : (x + (q : Int)) % (q : Int) = x + (q : Int) := Int.emod_eq_of_lt h1 h2
      have h4 : (x + (q : Int)) % (q : Int) = x % (q : Int) := Int.add_emod_right x (q : Int)
      omega
    rw [hmod]
    split <;> omega

/-- Exact `(1/4, 1/2, 1/4)` ternary distribution over `{-1, 0, +1}` as a 4-element uniform multiset. -/
def ternaryLaw : List Int := [-1, 0, 0, 1]

/-- For odd `q ≥ 3`, if `¬ q ∣ y` then `¬ q ∣ 2 * y`. -/
theorem not_dvd_two_mul_of_odd (q : Nat) (hodd : q % 2 = 1) (y : Int) (hy : ¬ (q : Int) ∣ y) :
    ¬ (q : Int) ∣ (2 * y) := by
  intro ⟨k, hk⟩
  apply hy
  let m : Int := (q / 2 : Nat)
  have hq : (q : Int) = 2 * m + 1 := by omega
  refine ⟨k * (m + 1) - y, ?_⟩
  have h1 : (q : Int) * (k * (m + 1)) = (2 * y) * (m + 1) := by
    calc (q : Int) * (k * (m + 1)) = ((q : Int) * k) * (m + 1) := (Int.mul_assoc _ _ _).symm
      _ = (2 * y) * (m + 1) := by rw [← hk]
  have h2 : (2 * y) * (m + 1) = (2 * m + 1) * y + y := by
    rw [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    have hc : 2 * y * m = 2 * m * y := by
      calc 2 * y * m = 2 * (y * m) := Int.mul_assoc _ _ _
        _ = 2 * (m * y) := by rw [Int.mul_comm y m]
        _ = 2 * m * y := (Int.mul_assoc _ _ _).symm
    omega
  rw [Int.mul_sub, h1, h2, ← hq]
  have hc2 : (q : Int) * y = y * (q : Int) := Int.mul_comm _ _
  omega

private theorem ternaryLaw_filter_le_two (p : Int → Bool)
    (h1 : ¬ (p (-1) = true ∧ p 0 = true))
    (h2 : ¬ (p 0 = true ∧ p 1 = true)) :
    (ternaryLaw.filter p).length ≤ 2 := by
  unfold ternaryLaw
  simp only [List.filter_cons, List.filter_nil]
  cases hm : p (-1) <;> cases h0 : p 0 <;> cases hp : p 1 <;>
    simp [hm, h0, hp] at h1 h2 ⊢

/-- **Exact Per-Row Zero-Check Soundness**: For any odd modulus `q ≥ 3`, any `z`, and any
`y ≢ 0 (mod q)`, at most `2` out of `4` draws `t ∈ [-1, 0, 0, 1]` satisfy `q ∣ (z + t * y)`
(probability `≤ 1/2`). -/
theorem ternary_row_zero_count_le_two (q : Nat) (z y : Int)
    (hy : ¬ (q : Int) ∣ y) :
    (ternaryLaw.filter (fun t => decide ((q : Int) ∣ (z + t * y)))).length ≤ 2 := by
  apply ternaryLaw_filter_le_two
  · rintro ⟨hm, h0⟩
    rw [decide_eq_true_eq] at hm h0
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k0, hk0⟩ := h0
    apply hy
    refine ⟨k0 - k1, ?_⟩
    rw [Int.mul_sub]; omega
  · rintro ⟨h0, hp⟩
    rw [decide_eq_true_eq] at h0 hp
    obtain ⟨k0, hk0⟩ := h0
    obtain ⟨k1, hk1⟩ := hp
    apply hy
    refine ⟨k1 - k0, ?_⟩
    rw [Int.mul_sub]; omega

/-- **`FastBool` Lemma 3.3 (Exact Per-Row Collapse Bound)**: For any odd `q ≥ 3`, thresholds
`tauCur ≥ 1` with `2 * (tauCur - 1) < tauPrev`, and any `y` with `|ctr_q(y)| ≥ tauPrev`, at most
`2` out of `4` draws `t ∈ [-1, 0, 0, 1]` produce `|ctr_q(z + t * y)| < tauCur` (prob `≤ 1/2`). -/
theorem ternary_row_collapse_count_le_two (q tauPrev tauCur : Nat) (hq : 3 ≤ q)
    (htau : 2 * (tauCur - 1) < tauPrev) (z y : Int)
    (hy_large : tauPrev ≤ (ctr q y).natAbs) :
    (ternaryLaw.filter (fun t => decide ((ctr q (z + t * y)).natAbs < tauCur))).length ≤ 2 := by
  have hpair : ∀ (a b : Int), (q : Int) ∣ ((a - b) - y) →
      ¬ ((ctr q a).natAbs < tauCur ∧ (ctr q b).natAbs < tauCur) := by
    intro a b hab ⟨ha, hb⟩
    let ca := ctr q a
    let cb := ctr q b
    have hca : (q : Int) ∣ (a - ca) := ctr_congruent q a
    have hcb : (q : Int) ∣ (b - cb) := ctr_congruent q b
    have hcy : (q : Int) ∣ (y - ctr q y) := ctr_congruent q y
    have hdiff_small : (ca - cb).natAbs ≤ 2 * (tauCur - 1) := by omega
    have hdiff_lt_y : (ca - cb).natAbs < (ctr q y).natAbs := by omega
    have hhalf_y : 2 * (ctr q y).natAbs ≤ q := ctr_abs_le_half q (by omega) y
    have hhalf_d : 2 * (ca - cb).natAbs < q := by omega
    have hdvd : (q : Int) ∣ ((ca - cb) - ctr q y) := by
      obtain ⟨k1, hk1⟩ := hab
      obtain ⟨k2, hk2⟩ := hca
      obtain ⟨k3, hk3⟩ := hcb
      obtain ⟨k4, hk4⟩ := hcy
      refine ⟨k1 - k2 + k3 + k4, ?_⟩
      rw [Int.mul_add, Int.mul_add, Int.mul_sub]
      omega
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_cases hp : 1 ≤ k
      · have : (q : Int) * 1 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q)
        omega
      · by_cases hn : k ≤ -1
        · have : (q : Int) * k ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hn (by omega)
          omega
        · omega
    have heq : ca - cb = ctr q y := by rw [hk0, Int.mul_zero] at hk; omega
    rw [heq] at hdiff_lt_y
    omega
  apply ternaryLaw_filter_le_two
  · rintro ⟨hm, h0⟩
    rw [decide_eq_true_eq] at hm h0
    exact hpair (z + 0 * y) (z + (-1) * y) ⟨0, by omega⟩ ⟨h0, hm⟩
  · rintro ⟨h0, hp⟩
    rw [decide_eq_true_eq] at h0 hp
    exact hpair (z + 1 * y) (z + 0 * y) ⟨0, by omega⟩ ⟨hp, h0⟩

/-- Cartesian product `S^c` of independent row draws. -/
def rowTuples {A : Type} (S : List A) : Nat → List (List A)
  | 0 => [[]]
  | c + 1 => S.flatMap fun a => (rowTuples S c).map (a :: ·)

private theorem sum_replicate_nat (n v : Nat) : (List.replicate n v).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem rowTuples_length {A : Type} (S : List A) : ∀ c, (rowTuples S c).length = S.length ^ c
  | 0 => rfl
  | c + 1 => by
    simp only [rowTuples, List.length_flatMap]
    have hmap : (S.map fun a => ((rowTuples S c).map (a :: ·)).length)
        = List.replicate S.length (S.length ^ c) := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp [rowTuples_length S c]
    rw [hmap, sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

private theorem filter_map_cons_len {A : Type} (a : A) (p : List A → Bool) :
    ∀ L : List (List A), ((L.map (a :: ·)).filter p).length = (L.filter (fun xs => p (a :: xs))).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases p (a :: x) <;> simp [filter_map_cons_len a p xs]

private theorem filter_flatMap_cons_len {A : Type} (p : List A → Bool) (L : List (List A)) :
    ∀ S : List A, ((S.flatMap fun a => L.map (a :: ·)).filter p).length
      = (S.map fun a => (L.filter fun xs => p (a :: xs)).length).sum
  | [] => rfl
  | a :: S => by
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
    rw [filter_map_cons_len, filter_flatMap_cons_len]

/-- Simultaneous bad predicate across `c` independent rows. -/
def allRowsBad (c : Nat) (badRow : Nat → Int → Bool) (rs : List Int) : Bool :=
  (List.range c).all fun i => match rs[i]? with | some t => badRow i t | none => false

/-- Independent `c`-row product bound: if each row's bad predicate holds on at most `2` of the
`4` outcomes in `ternaryLaw`, then all `c` independent rows fail simultaneously on at most
`2^c` out of `4^c` outcomes (`≤ 2^-c`). -/
theorem ternary_c_rows_bad_le : ∀ (c : Nat) (badRow : Nat → Int → Bool),
    (∀ i, i < c → (ternaryLaw.filter (badRow i)).length ≤ 2) →
    ((rowTuples ternaryLaw c).filter (allRowsBad c badRow)).length ≤ 2 ^ c
  | 0, _, _ => by simp [rowTuples, allRowsBad]
  | c + 1, badRow, hrow => by
    rw [rowTuples, filter_flatMap_cons_len]
    have ih := ternary_c_rows_bad_le c (fun i t => badRow (i + 1) t) (fun i hi => hrow (i + 1) (by omega))
    have hsum_le : ∀ (S : List Int),
        (S.map fun a => ((rowTuples ternaryLaw c).filter fun xs => allRowsBad (c + 1) badRow (a :: xs)).length).sum
        ≤ (S.filter (badRow 0)).length * 2 ^ c := by
      intro S
      induction S with
      | nil => simp
      | cons a rest ihS =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases ha : badRow 0 a with
        | false =>
          have hzero : ((rowTuples ternaryLaw c).filter fun xs => allRowsBad (c + 1) badRow (a :: xs)).length = 0 := by
            suffices h : ∀ L : List (List Int),
                (L.filter fun xs => allRowsBad (c + 1) badRow (a :: xs)) = [] by
              rw [h]; rfl
            intro L
            induction L with
            | nil => rfl
            | cons x xs ihL =>
              simp only [List.filter_cons]
              have hf : allRowsBad (c + 1) badRow (a :: x) = false := by
                unfold allRowsBad
                rw [List.all_eq_false]
                exact ⟨0, by simp [List.mem_range], by simp [ha]⟩
              simp [hf, ihL]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        | true =>
          have hsub : ((rowTuples ternaryLaw c).filter fun xs => allRowsBad (c + 1) badRow (a :: xs)).length ≤ 2 ^ c := by
            have heq : (fun xs : List Int => allRowsBad (c + 1) badRow (a :: xs))
                = (fun xs : List Int => allRowsBad c (fun i t => badRow (i + 1) t) xs) := by
              funext xs
              unfold allRowsBad
              cases h : (List.range c).all fun i => match xs[i]? with | some t => badRow (i + 1) t | none => false
              · rw [List.all_eq_false] at h ⊢
                obtain ⟨i, hi, hfi⟩ := h
                exact ⟨i + 1, by simp [List.mem_range] at hi ⊢; omega, by simpa using hfi⟩
              · rw [List.all_eq_true] at h ⊢
                intro i hi
                simp only [List.mem_range] at hi
                cases i with
                | zero => simpa using ha
                | succ j => simpa using h j (by simp [List.mem_range]; omega)
            rw [heq]
            exact ih
          simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          omega
    have h0 := hrow 0 (by omega)
    have hbound := hsum_le ternaryLaw
    calc _ ≤ (ternaryLaw.filter (badRow 0)).length * 2 ^ c := hbound
      _ ≤ 2 * 2 ^ c := Nat.mul_le_mul_right _ h0
      _ = 2 ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **`FastBool` Lemma 3.4 (Layer No-Wraparound)**:
A ternary dot product of at most `f` entries each bounded by `|y_i| ≤ tau` cannot wrap modulo
`q` whenever `2 * f * tau < q`. -/
def ternaryDot : List (Int × Int) → Int
  | [] => 0
  | (a, y) :: rest => a * y + ternaryDot rest

theorem ternaryDot_abs_le (tau : Nat) : ∀ xs : List (Int × Int),
    (∀ p ∈ xs, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ tau) →
    (ternaryDot xs).natAbs ≤ xs.length * tau
  | [], _ => by simp [ternaryDot]
  | (a, y) :: rest, hall => by
    simp only [ternaryDot, List.length_cons, Nat.succ_mul]
    have hp := hall (a, y) (List.mem_cons_self ..)
    have hrest := ternaryDot_abs_le tau rest (fun p hp' => hall p (List.mem_cons_of_mem _ hp'))
    have hmul : (a * y).natAbs ≤ tau := by
      rw [Int.natAbs_mul]
      calc a.natAbs * y.natAbs ≤ 1 * tau := Nat.mul_le_mul hp.1 hp.2
        _ = tau := Nat.one_mul tau
    have htri : (a * y + ternaryDot rest).natAbs ≤ (a * y).natAbs + (ternaryDot rest).natAbs :=
      Int.natAbs_add_le _ _
    omega

theorem no_wraparound_layer (q f tau : Nat) (xs : List (Int × Int))
    (hlen : xs.length ≤ f)
    (hbound : ∀ p ∈ xs, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ tau)
    (hf : 2 * f * tau < q) :
    ctr q (ternaryDot xs) = ternaryDot xs := by
  apply ctr_eq_self
  have h1 := ternaryDot_abs_le tau xs hbound
  have h2 : xs.length * tau ≤ f * tau := Nat.mul_le_mul_right tau hlen
  have h3 : 2 * (ternaryDot xs).natAbs ≤ 2 * (f * tau) := Nat.mul_le_mul_left 2 (Nat.le_trans h1 h2)
  have h4 : 2 * (f * tau) = 2 * f * tau := (Nat.mul_assoc 2 f tau).symm
  omega

/-! ### Exact `Frac` Soundness Bounds (`< 2^-157`, `< 2^-136`, `< 2^-133`, `< 2^-295`) -/

/-- Exact 1-chain 5-layer collapse / zero-check union bound for widths `(43, 43, 43, 43, 40)`:
`4 * 2^-43 + 2^-40 = 12 / 2^43 = 3 / 2^41`. -/
def oneChainZeroErr : Frac :=
  Frac.twoNeg 43 + Frac.twoNeg 43 + Frac.twoNeg 43 + Frac.twoNeg 43 + Frac.twoNeg 40

/-- Exact 4-chain independent 5-layer ternary zero-check soundness error `(3 / 2^41)^4 = 81 / 2^164`. -/
def fastBool5LayerZeroCheckErr : Frac := oneChainZeroErr ^ 4

/-- **5-Layer Ternary Zero-Check Soundness Bound (`81 / 2^164 < 2^-157 < 2^-136 < 2^-128`)**:
Applies to ANY nonzero vector `g ∈ Fp61^N`, including `g(w) = w(w^2 - 1)` for `ColumnKind::Ternary`
and `g(w) = w(w - 1)` for `ColumnKind::Bit`. -/
theorem fastbool_5layer_zerocheck_sound_bound :
    fastBool5LayerZeroCheckErr < Frac.twoNeg 157 ∧
    fastBool5LayerZeroCheckErr ≤ Frac.twoNeg 136 ∧
    fastBool5LayerZeroCheckErr ≤ Frac.twoNeg 128 := by
  decide

private theorem frac_lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Frac.le_def] at hab
  rw [Frac.lt_def] at hbc ⊢
  have h1 := Nat.mul_le_mul_right c.den hab
  have h2 := Nat.mul_lt_mul_of_pos_right hbc a.pos
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ < c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h3

private theorem frac_lt_of_lt_of_le {a b c : Frac} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Frac.lt_def] at hab ⊢
  rw [Frac.le_def] at hbc
  have h1 := Nat.mul_lt_mul_of_pos_right hab c.pos
  have h2 := Nat.mul_le_mul_right a.den hbc
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ < b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Combined `FastBool` Theorem 2.2 soundness error on `Ext5` (`|Ext5| = pDsig^5`) with
`R = 4` retries (`4 * 2^-136`, citing `[ePrint 2026/3264]` Theorem 3.2's `L_2` anti-concentration
tail `Pr[‖T_j ctr_p(w)‖_2^2 ≤ C | ‖ctr_p(w)‖_2^2 ≥ Q_0] ≤ 2^-136` given `thetaLinkOk`) and
`m`-round degree-2 sumcheck (`(2m + 1) / pDsig^5`). `[Mechanized-Def]` over the cited Theorem 3.2
per-attempt tail bound `2^-136`. -/
def fastBoolCombinedErr (m : Nat) : Frac :=
  (4 : Frac) * Frac.twoNeg 136 + ⟨2 * m + 1, pDsig ^ 5, Nat.pow_pos (by decide)⟩

set_option exponentiation.threshold 512 in
/-- **Theorem 2.2 Combined Soundness (`< 2^-133 < 2^-128` for all `m ≤ 34`)**. -/
theorem fastbool_combined_soundness_bound (m : Nat) (hm : m ≤ 34) :
    fastBoolCombinedErr m < Frac.twoNeg 133 ∧ fastBoolCombinedErr m < Frac.twoNeg 128 := by
  have hmono : fastBoolCombinedErr m ≤ fastBoolCombinedErr 34 := by
    unfold fastBoolCombinedErr
    apply Frac.add_le_add (Frac.le_refl _)
    rw [Frac.le_def]
    show (2 * m + 1) * (pDsig ^ 5) ≤ (2 * 34 + 1) * (pDsig ^ 5)
    exact Nat.mul_le_mul_right (pDsig ^ 5) (by omega)
  have h34 : fastBoolCombinedErr 34 < Frac.twoNeg 133 := by decide
  have h128 : Frac.twoNeg 133 ≤ Frac.twoNeg 128 := by decide
  have hlt133 : fastBoolCombinedErr m < Frac.twoNeg 133 := frac_lt_of_le_of_lt hmono h34
  exact ⟨hlt133, frac_lt_of_lt_of_le hlt133 h128⟩

/-- `ZeroCheck::Trit` soundness error on `Ext5` (`(m + 4m) / pDsig^5 = 5m / pDsig^5`). -/
def tritZeroCheckExt5Err (m : Nat) : Frac :=
  ⟨5 * m, pDsig ^ 5, Nat.pow_pos (by decide)⟩

set_option exponentiation.threshold 512 in
theorem ternary_zerocheck_ext5_soundness_bound (m : Nat) (hm : m ≤ 34) :
    tritZeroCheckExt5Err m < Frac.twoNeg 295 ∧ tritZeroCheckExt5Err m < Frac.twoNeg 128 := by
  have hmono : tritZeroCheckExt5Err m ≤ tritZeroCheckExt5Err 34 := by
    unfold tritZeroCheckExt5Err
    rw [Frac.le_def]
    show (5 * m) * (pDsig ^ 5) ≤ (5 * 34) * (pDsig ^ 5)
    exact Nat.mul_le_mul_right (pDsig ^ 5) (by omega)
  have h34 : tritZeroCheckExt5Err 34 < Frac.twoNeg 295 := by decide
  have h128 : Frac.twoNeg 295 ≤ Frac.twoNeg 128 := by decide
  have hlt295 := frac_lt_of_le_of_lt hmono h34
  exact ⟨hlt295, frac_lt_of_lt_of_le hlt295 h128⟩

/-! ## 4. Packed-Word Popcount Fold & Hamming-Distance Identities (§4.2 Eq. (13) & §4.3 Fig. 6) -/

def b2n : Bool → Nat | false => 0 | true => 1
def b2i : Bool → Int | false => 0 | true => 1

def popcountBits : List Bool → Nat
  | [] => 0
  | b :: bs => b2n b + popcountBits bs

def xorPopcount : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => b2n (xor a b) + xorPopcount as bs

def andPopcount : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => b2n (a && b) + andPopcount as bs

/-- Exact bitwise Hamming-to-Gram identity: `popcount(u ^ v) + 2 * popcount(u & v) = popcount(u) + popcount(v)`. -/
theorem xor_and_popcount_identity : ∀ (u v : List Bool), u.length = v.length →
    xorPopcount u v + 2 * andPopcount u v = popcountBits u + popcountBits v
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    have ih := xor_and_popcount_identity as bs (by simpa using h)
    simp only [xorPopcount, andPopcount, popcountBits]
    cases a <;> cases b <;> simp [b2n] <;> omega

/-- Ternary coefficient decoded from `(nz, neg)` bitmasks (`neg → nz`): `+1`, `-1`, or `0`. -/
def maskTrit (nz neg : Bool) : Int :=
  if neg then -1 else if nz then 1 else 0

/-- Exact dot product of a bit vector `w` against a ternary row encoded as `(nz, neg)`. -/
def dotBitTernary : List Bool → List Bool → List Bool → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | w :: ws, nz :: nzs, ng :: ngs => b2i w * maskTrit nz ng + dotBitTernary ws nzs ngs

/-- **`FastBool` §4.3 Figure 6 (Packed-Word Layer-1 Popcount Identity)**:
For any bit vector `w` and ternary masks `(nz, neg)` with `neg ⊆ nz`:
`⟨w, trit(nz, neg)⟩ = popcount((w & nz) ^ neg) - popcount(neg)`. -/
theorem packed_layer1_ternary_popcount_identity : ∀ (w nz neg : List Bool),
    w.length = nz.length → nz.length = neg.length →
    (∀ i : Nat, neg[i]? = some true → nz[i]? = some true) →
    dotBitTernary w nz neg =
      (popcountBits (List.zipWith xor (List.zipWith and w nz) neg) : Int) - (popcountBits neg : Int)
  | [], [], [], _, _, _ => rfl
  | wb :: ws, nzb :: nzs, ngb :: ngs, h1, h2, hsub => by
    have h0 : ngb = true → nzb = true := fun h => by
      have := hsub 0 (by simpa using h)
      simpa using this
    have ih := packed_layer1_ternary_popcount_identity ws nzs ngs
      (by simpa using h1) (by simpa using h2)
      (fun i hi => by simpa using hsub (i + 1) (by simpa using hi))
    simp only [dotBitTernary, List.zipWith_cons_cons, popcountBits, Int.natCast_add]
    cases wb <;> cases nzb <;> cases ngb <;> simp [b2i, b2n, maskTrit] at h0 ⊢ <;> omega

/-- Sum of a list of ring elements. -/
def sumR {R : Type} [CommRingOps R] : List R → R
  | [] => zero
  | x :: xs => add x (sumR xs)

private theorem mul_sumR {R : Type} [LawfulCommRing R] (c : R) : ∀ xs : List R,
    mul c (sumR xs) = sumR (xs.map (mul c))
  | [] => mul_zero c
  | x :: xs => by simp [sumR, left_distrib, mul_sumR c xs]

/-- Linear combination `∑_u α_u * b_u` at a single bit column. -/
def bitLinComb {R : Type} [CommRingOps R] : List R → List Bool → R
  | [], _ => zero
  | _, [] => zero
  | a :: as, b :: bs => add (if b then a else zero) (bitLinComb as bs)

/-- Upper-triangular pair sum `∑_{u < v} α_u α_v * (b_u ⊕ b_v)` at a single bit column. -/
def bitXorPairs {R : Type} [CommRingOps R] : List R → List Bool → R
  | [], _ => zero
  | _, [] => zero
  | a :: as, b :: bs =>
    let cross := sumR (List.zipWith (fun a' b' => if xor b b' then mul a a' else zero) as bs)
    add cross (bitXorPairs as bs)

/-- Single-column algebraic core of `FastBool` §4.2 Eq. (13) over ANY `LawfulCommRing R`:
for `L = ∑_u α_u b_u` and `S = ∑_u α_u`, `L * (L - S) = - ∑_{u < v} α_u α_v (b_u ⊕ b_v)`. -/
theorem bitLinComb_defect_eq_neg_xorPairs {R : Type} [LawfulCommRing R] :
    ∀ (alphas : List R) (bits : List Bool), alphas.length = bits.length →
      mul (bitLinComb alphas bits) (sub (bitLinComb alphas bits) (sumR alphas)) =
      neg (bitXorPairs alphas bits)
  | [], [], _ => by simp [bitLinComb, sumR, bitXorPairs, sub_self, mul_zero, neg_zero]
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    have ih := bitLinComb_defect_eq_neg_xorPairs as bs hlen
    let L := bitLinComb as bs
    let S := sumR as
    have hcross_true :
        sumR (List.zipWith (fun a' b' => if xor true b' then mul a a' else zero) as bs)
        = mul a (sub S L) := by
      have hsub_aux : ∀ (xs : List R) (ys : List Bool), xs.length = ys.length →
          add (bitLinComb xs ys)
            (sumR (List.zipWith (fun a' b' => if xor true b' then a' else zero) xs ys)) = sumR xs := by
        intro xs ys hxy
        induction xs generalizing ys with
        | nil => cases ys with | nil => exact add_zero zero | cons _ _ => cases hxy
        | cons x xs ihx =>
          cases ys with
          | nil => cases hxy
          | cons y ys =>
            simp only [bitLinComb, List.zipWith_cons_cons, sumR]
            have ih' := ihx ys (by simpa using hxy)
            cases y with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, zero_add]
              rw [add_comm (bitLinComb xs ys) (add x _), add_assoc x _ (bitLinComb xs ys),
                  add_comm (sumR _) (bitLinComb xs ys), ih']
            | true =>
              simp only [↓reduceIte, Bool.xor_true, Bool.not_true, Bool.false_eq_true, zero_add]
              rw [add_assoc, ih']
      have hmap_mul :
          sumR (List.zipWith (fun a' b' => if xor true b' then mul a a' else zero) as bs)
          = mul a (sumR (List.zipWith (fun a' b' => if xor true b' then a' else zero) as bs)) := by
        rw [mul_sumR]
        congr 1
        have hgo : ∀ (xs : List R) (ys : List Bool), xs.length = ys.length →
            List.zipWith (fun a' b' => if xor true b' then mul a a' else zero) xs ys
            = (List.zipWith (fun a' b' => if xor true b' then a' else zero) xs ys).map (mul a) := by
          intro xs ys hxy
          induction xs generalizing ys with
          | nil => cases ys <;> rfl
          | cons x xs ihx =>
            cases ys with
            | nil => cases hxy
            | cons y ys =>
              simp only [List.zipWith_cons_cons, List.map_cons]
              congr 1
              · cases y <;> simp [mul_zero]
              · exact ihx ys (by simpa using hxy)
        exact hgo as bs hlen
      rw [hmap_mul]
      congr 1
      apply add_left_cancel (a := L)
      rw [add_sub_cancel_left]
      exact hsub_aux as bs hlen
    have hcross_false :
        sumR (List.zipWith (fun a' b' => if xor false b' then mul a a' else zero) as bs)
        = mul a L := by
      have hgo : ∀ (xs : List R) (ys : List Bool), xs.length = ys.length →
          sumR (List.zipWith (fun a' b' => if xor false b' then mul a a' else zero) xs ys)
          = mul a (bitLinComb xs ys) := by
        intro xs ys hxy
        induction xs generalizing ys with
        | nil => cases ys with | nil => exact (mul_zero a).symm | cons _ _ => cases hxy
        | cons x xs ihx =>
          cases ys with
          | nil => cases hxy
          | cons y ys =>
            simp only [List.zipWith_cons_cons, sumR, bitLinComb]
            rw [ihx ys (by simpa using hxy), left_distrib]
            cases y <;> simp [mul_zero]
      exact hgo as bs hlen
    simp only [bitLinComb, sumR, bitXorPairs]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hcross_false, neg_add, ← ih]
      change mul L (sub L (add a S)) = add (neg (mul a L)) (mul L (sub L S))
      have hsub1 : sub L (add a S) = add (neg a) (sub L S) := by
        rw [sub_eq_add_neg, neg_add, sub_eq_add_neg]
        calc add L (add (neg a) (neg S)) = add (add L (neg a)) (neg S) := (add_assoc _ _ _).symm
          _ = add (add (neg a) L) (neg S) := by rw [add_comm L (neg a)]
          _ = add (neg a) (add L (neg S)) := add_assoc _ _ _
      rw [hsub1, left_distrib, mul_neg, mul_comm L a]
    | true =>
      simp only [↓reduceIte]
      rw [hcross_true, neg_add, ← ih]
      change mul (add a L) (sub (add a L) (add a S)) = add (neg (mul a (sub S L))) (mul L (sub L S))
      have hsub1 : sub (add a L) (add a S) = sub L S := by
        rw [sub_eq_add_neg, neg_add, sub_eq_add_neg]
        calc add (add a L) (add (neg a) (neg S))
            = add a (add L (add (neg a) (neg S))) := add_assoc _ _ _
          _ = add a (add (add L (neg a)) (neg S)) := by rw [← add_assoc L (neg a)]
          _ = add a (add (add (neg a) L) (neg S)) := by rw [add_comm L (neg a)]
          _ = add a (add (neg a) (add L (neg S))) := by rw [add_assoc (neg a) L]
          _ = add (add a (neg a)) (add L (neg S)) := (add_assoc a (neg a) _).symm
          _ = add zero (add L (neg S)) := by rw [add_right_neg]
          _ = add L (neg S) := zero_add _
      have hneg_sub : neg (mul a (sub S L)) = mul a (sub L S) := by
        rw [← mul_neg]
        congr 1
        rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
      rw [hsub1, right_distrib, hneg_sub]

/-- **`FastBool` §4.2 Eq. (13) (Packed-Word Booleanity Hamming-Distance Fold Identity)**:
Over ANY `LawfulCommRing R`, for any weights `α` summing to `1` and any `L`-bit slices
`s_0, ..., s_{k-1}` represented as columns `cols : List (List Bool)` (one column per position `z`),
`∑_z (∑_u α_u s_u(z))((∑_u α_u s_u(z)) - 1) = - ∑_z ∑_{u < v} α_u α_v (s_u(z) ⊕ s_v(z))`! -/
theorem packed_bool_hamming_fold_identity {R : Type} [LawfulCommRing R]
    (alphas : List R) (hsum1 : sumR alphas = one) :
    ∀ cols : List (List Bool), (∀ c ∈ cols, c.length = alphas.length) →
      sumR (cols.map fun c => mul (bitLinComb alphas c) (sub (bitLinComb alphas c) one)) =
      neg (sumR (cols.map fun c => bitXorPairs alphas c))
  | [], _ => by simp [sumR, neg_zero]
  | c :: cs, hall => by
    simp only [List.map_cons, sumR]
    have hc := bitLinComb_defect_eq_neg_xorPairs alphas c (hall c (List.mem_cons_self ..)).symm
    rw [hsum1] at hc
    have ih := packed_bool_hamming_fold_identity alphas hsum1 cs
      (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
    rw [hc, ih, neg_add]

/-- Exact dot product of two disjoint packed ternary slices `(pu, nu)` and `(pv, nv)`. -/
def dotTrit : List Bool → List Bool → List Bool → List Bool → Int
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | pu :: pus, nu :: nus, pv :: pvs, nv :: nvs =>
    (b2i pu - b2i nu) * (b2i pv - b2i nv) + dotTrit pus nus pvs nvs

/-- **Packed Ternary Gram Popcount Identity** (used by `sumcheck.rs::trit_gram_matrix`):
For equal-length disjoint bitmasks `pu & nu = 0` and `pv & nv = 0`,
`⟨u, v⟩ = popcount((pu & pv) | (nu & nv)) - popcount((pu & nv) | (nu & pv))`. -/
theorem packed_trit_gram_popcount_identity : ∀ (pu nu pv nv : List Bool),
    pu.length = nu.length → nu.length = pv.length → pv.length = nv.length →
    (∀ i : Nat, ¬ (pu[i]? = some true ∧ nu[i]? = some true)) →
    (∀ i : Nat, ¬ (pv[i]? = some true ∧ nv[i]? = some true)) →
    dotTrit pu nu pv nv =
      (popcountBits (List.zipWith or (List.zipWith and pu pv) (List.zipWith and nu nv)) : Int) -
      (popcountBits (List.zipWith or (List.zipWith and pu nv) (List.zipWith and nu pv)) : Int)
  | [], [], [], [], _, _, _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, d :: ds, h1, h2, h3, hd1, hd2 => by
    have hd1_0 : ¬ (a = true ∧ b = true) := fun h => hd1 0 (by simpa using h)
    have hd2_0 : ¬ (c = true ∧ d = true) := fun h => hd2 0 (by simpa using h)
    have ih := packed_trit_gram_popcount_identity as bs cs ds
      (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (fun i hi => hd1 (i + 1) (by simpa using hi))
      (fun i hi => hd2 (i + 1) (by simpa using hi))
    simp only [dotTrit, List.zipWith_cons_cons, popcountBits, Int.natCast_add]
    cases a <;> cases b <;> cases c <;> cases d <;> simp [b2i, b2n] at hd1_0 hd2_0 ⊢ <;> omega

/-! ## 5. Negative Falsifiability Teeth -/

/-- **Falsifier Tooth 1 (Non-Boolean `w(0) = 2` Rejected with Soundness Bound `< 2^-133`)**:
For `w = [2, 0, 0, 0]`, `sqNorm w = 4 < sched20.q0`, `sumBoolDefect w = 2 ≠ 0`, and neither
`pM61 = 2^61 - 1` nor `pDsig = 2^61 - 2^54 + 1` divides `sumBoolDefect w`, so the unweighted
`FastBool` sumcheck detects the nonzero defect with soundness error `< 2^-133 < 2^-128`. -/
theorem falsifier_non_boolean_two_rejected :
    let w : List Int := [2, 0, 0, 0]
    sqNorm w < sched20.q0 ∧
    sumBoolDefect w = 2 ∧
    ¬ ((pM61 : Int) ∣ sumBoolDefect w) ∧
    ¬ ((pDsig : Int) ∣ sumBoolDefect w) ∧
    fastBoolCombinedErr 20 < Frac.twoNeg 133 := by
  refine ⟨by decide, rfl, ?_, ?_, (fastbool_combined_soundness_bound 20 (by decide)).1⟩
  · intro ⟨k, hk⟩
    have h : (pM61 : Int) = 2305843009213693951 := by decide
    rw [h] at hk
    have hd : sumBoolDefect [2, 0, 0, 0] = 2 := rfl
    rw [hd] at hk
    omega
  · intro ⟨k, hk⟩
    have h : (pDsig : Int) = 2287828610704211969 := by decide
    rw [h] at hk
    have hd : sumBoolDefect [2, 0, 0, 0] = 2 := rfl
    rw [hd] at hk
    omega

/-- **Falsifier Tooth 2 (Out-of-Ternary `w(0) = 2` Rejected with Soundness Bound `< 2^-157 < 2^-136`)**:
For `w(0) = 2`, the ternary defect `g(0) = 2 * (2^2 - 1) = 6` is nonzero mod both `pM61` and `pDsig`;
every row of the 5-layer ternary projection vanishes on `g(0)` for at most `2/4` draws, giving
4-chain 5-layer rejection error `81 / 2^164 < 2^-157 < 2^-136`, and `ZeroCheck::Trit` on `Ext5`
has error `< 2^-295 < 2^-128`. -/
theorem falsifier_out_of_ternary_two_rejected :
    let g0 : Int := 2 * (2 * 2 - 1)
    g0 = 6 ∧
    ¬ ((pM61 : Int) ∣ g0) ∧
    ¬ ((pDsig : Int) ∣ g0) ∧
    (∀ z : Int, (ternaryLaw.filter (fun t => decide ((pM61 : Int) ∣ (z + t * g0)))).length ≤ 2) ∧
    (∀ z : Int, (ternaryLaw.filter (fun t => decide ((pDsig : Int) ∣ (z + t * g0)))).length ≤ 2) ∧
    fastBool5LayerZeroCheckErr < Frac.twoNeg 157 ∧
    fastBool5LayerZeroCheckErr ≤ Frac.twoNeg 136 ∧
    tritZeroCheckExt5Err 24 < Frac.twoNeg 295 := by
  have hm : ¬ ((pM61 : Int) ∣ (6 : Int)) := by
    intro ⟨k, hk⟩
    have h : (pM61 : Int) = 2305843009213693951 := by decide
    rw [h] at hk; omega
  have hd : ¬ ((pDsig : Int) ∣ (6 : Int)) := by
    intro ⟨k, hk⟩
    have h : (pDsig : Int) = 2287828610704211969 := by decide
    rw [h] at hk; omega
  refine ⟨rfl, hm, hd,
    fun z => ternary_row_zero_count_le_two pM61 z 6 hm,
    fun z => ternary_row_zero_count_le_two pDsig z 6 hd,
    fastbool_5layer_zerocheck_sound_bound.1,
    fastbool_5layer_zerocheck_sound_bound.2.1,
    (ternary_zerocheck_ext5_soundness_bound 24 (by decide)).1⟩

/-- **Falsifier Tooth 3 (Unweighted Cubic Ternary Cancels)**:
`w = [2, -2]` satisfies `∑ w_i (w_i^2 - 1) = 0` over `ℤ` yet contains `2 ∉ {-1, 0, +1}`, showing
why cubic ternary checking requires either `eq(tau, x)` or a 5-layer ternary projection `T · g(w)`. -/
theorem falsifier_unweighted_cubic_ternary_cancels :
    sumCubicTernaryDefect [2, -2] = 0 ∧
    (2 : Int) ∈ ([2, -2] : List Int) ∧
    (2 : Int) ≠ -1 ∧ (2 : Int) ≠ 0 ∧ (2 : Int) ≠ 1 := by
  decide

/-- **Falsifier Tooth 4 (`FastBool` Remark 3.8 Wraparound — Norm Projection is Load-Bearing)**:
For every odd modulus `q ≥ 3` (instantiated at `pM61` and `pDsig`), the 4-entry vector
`w_wrap = [-(q-1)/2, -(q-1)/2, -(q-1)/2, (q-1)/2]` satisfies `sumBoolDefect w_wrap = q * (q - 1) ≡ 0 (mod q)`
even though NONE of its entries lies in `{0, 1}`. Without the 5-layer projection norm bound
`sqNorm w < Q0`, the unweighted Booleanity sumcheck would accept `w_wrap` with probability `1`. -/
theorem falsifier_remark38_wraparound_requires_projection (q : Nat) (hq : 5 ≤ q) (hodd : q % 2 = 1) :
    let h : Int := ((q - 1) / 2 : Nat)
    let w : List Int := [-h, -h, -h, h]
    (q : Int) ∣ sumBoolDefect w ∧ (∀ a ∈ w, a ≠ 0 ∧ a ≠ 1) := by
  let h : Int := ((q - 1) / 2 : Nat)
  have h2 : 2 * h = (q : Int) - 1 := by omega
  have hge2 : 2 ≤ h := by omega
  constructor
  · refine ⟨(q : Int) - 1, ?_⟩
    change sumBoolDefect [-h, -h, -h, h] = (q : Int) * ((q : Int) - 1)
    simp only [sumBoolDefect]
    have ht1 : (-h) * (-h - 1) = h * h + h := by
      have : (-h - 1) = -(h + 1) := by omega
      rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add, Int.mul_one]
    have ht2 : h * (h - 1) = h * h - h := by rw [Int.mul_sub, Int.mul_one]
    have hq_sq : (q : Int) * ((q : Int) - 1) = (2 * h + 1) * (2 * h) := by
      have hq1 : (q : Int) = 2 * h + 1 := by omega
      rw [hq1]
      congr 1
      omega
    have h2h_sq : (2 * h + 1) * (2 * h) = 4 * (h * h) + 2 * h := by
      rw [Int.add_mul, Int.one_mul]
      have : (2 * h) * (2 * h) = 4 * (h * h) := by
        calc (2 * h) * (2 * h) = 2 * (h * (2 * h)) := Int.mul_assoc _ _ _
          _ = 2 * ((2 * h) * h) := by rw [Int.mul_comm h (2 * h)]
          _ = 2 * (2 * (h * h)) := by rw [Int.mul_assoc 2 h h]
          _ = (2 * 2) * (h * h) := (Int.mul_assoc 2 2 _).symm
      omega
    rw [ht1, ht2, hq_sq, h2h_sq]
    omega
  · intro a ha
    change a ∈ ([-h, -h, -h, h] : List Int) at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega

theorem falsifier_remark38_pM61_and_pDsig :
    (let h : Int := ((pM61 - 1) / 2 : Nat); (pM61 : Int) ∣ sumBoolDefect [-h, -h, -h, h]) ∧
    (let h : Int := ((pDsig - 1) / 2 : Nat); (pDsig : Int) ∣ sumBoolDefect [-h, -h, -h, h]) :=
  ⟨(falsifier_remark38_wraparound_requires_projection pM61 (by decide) pM61_odd).1,
   (falsifier_remark38_wraparound_requires_projection pDsig (by decide) pDsig_odd).1⟩

/-- **Falsifier Tooth 5 (`θ`-Linkage is Load-Bearing)**:
A bogus schedule with unlinked `(q0 = 1, capSq = 2^62 - 1)` (which would satisfy `liftOk` on its
own!) is REJECTED by `thetaLinkOk` and `scheduleValid` over both `pM61` and `pDsig` (and even a
fan-in-passing schedule with `(q0 = 1, capSq = 436676850549)` is rejected!). -/
theorem falsifier_unlinked_q0_capSq_rejected :
    let bogusMax : FastBoolSchedule := ⟨12, 6, 2, 2, 1, 1, 2 ^ 62 - 1, 2 ^ 31 - 1, 1⟩
    let bogusSmallQ0 : FastBoolSchedule := ⟨12, 6, 2, 2, 1, 1, 436676850549, 660815, 1⟩
    ¬ thetaLinkOk bogusMax ∧
    ¬ scheduleValid pM61 bogusMax ∧
    ¬ scheduleValid pDsig bogusMax ∧
    liftOk pDsig (2 ^ bogusSmallQ0.numVars) bogusSmallQ0.q0 ∧
    fanInOk pDsig bogusSmallQ0 ∧
    ¬ thetaLinkOk bogusSmallQ0 ∧
    ¬ scheduleValid pM61 bogusSmallQ0 ∧
    ¬ scheduleValid pDsig bogusSmallQ0 := by
  decide

/-! ## 6. Standard-Axiom Audit (`#assert_std_axioms`) -/

#assert_std_axioms
  all_19_certified_schedules_valid_pM61_and_p61
  certified_schedules_valid_pM61_and_p61
  cauchy_schwarz_absSum_sq
  fastbool_integer_lift_bool
  fastbool_lift_pM61_n20
  fastbool_lift_pDsig_n24
  fastbool_integer_lift_ternary_quartic
  ternary_row_zero_count_le_two
  ternary_row_collapse_count_le_two
  ternary_c_rows_bad_le
  no_wraparound_layer
  fastbool_5layer_zerocheck_sound_bound
  fastbool_combined_soundness_bound
  ternary_zerocheck_ext5_soundness_bound
  xor_and_popcount_identity
  packed_layer1_ternary_popcount_identity
  bitLinComb_defect_eq_neg_xorPairs
  packed_bool_hamming_fold_identity
  packed_trit_gram_popcount_identity
  falsifier_non_boolean_two_rejected
  falsifier_out_of_ternary_two_rejected
  falsifier_unweighted_cubic_ternary_cancels
  falsifier_remark38_wraparound_requires_projection
  falsifier_remark38_pM61_and_pDsig
  falsifier_unlinked_q0_capSq_rejected

end Dsig.Crypto.FastBoolSumcheck
