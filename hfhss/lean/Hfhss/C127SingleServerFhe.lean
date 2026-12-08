import Hfhss.PartialUplift
import Hfhss.IndCpaDAndVerifyBeforeDecrypt
import Hfhss.ConcreteSecurity.Shipped.SingleServer

/-!
# Single-Server `C_127^(7)` Matrix-FHE and Tropical Noise Coeffects

This module joins the client/server invariants of `single_server_fhe.rs` and
`partial_uplift.rs` to the existing kernel-checked lattice certificates.  All bounds are
exact natural- or integer-arithmetic statements.  In particular, the fixed-point decimal
Core-SVP figures are report data, while production admission additionally requires the
actual `RowBoundAutAtLeast ... 128` certificate for the corresponding cap row.

* `c127_pq_safe_profile_n1024` / `c127_pq_safe_profile_n2048` admit precisely the two
  certified RNS tiers below their 11/21-prime caps, with the Rust data/special-prime
  minima.  `tooth_n1024_13_limbs_below_pq_floor` rejects the historical 13-prime tier.
* `canonical_slot_submultiplicative` is the exact Hadamard error identity and its
  submultiplicative bound.  Scales are folded into the slot amplitudes, so there is no
  coefficient/slot round trip or extra embedding factor.  The scaled corollary is the
  literal `bilinear_gate_limbs` budget.
* `zero_limb_plaintext_weight_gemm_error_linearity` reuses the exact phase relation of
  `gemm_pt32`: a public integer matrix acts linearly on message and error without a ring
  multiplication, key switch, or RNS limb drop.
* `ScaleGraft` carries the divisibility-free exact integer equation that makes a grafted
  down projection return to its target scale.  A rounded ratio alone is not such a
  certificate; `tooth_rounded_scale_graft_can_drift` supplies a concrete counterexample.
* `p12_modRaise_wrap_inside_strip` extends `modRaise_wrap_bound_tight`: Hamming weight at
  most 22 puts every wrap in `[-12,12]`, strictly inside the `P_12` quarter-unit strip
  margin, and makes clipping the identity.  The tooth at wrap 13 fails both properties.
* `joint_vector_indcpad_flooding_bound` treats all `C * 18 * n` coordinates at once.  Its
  first conclusion is the discrete-Gaussian `L2` ratio bound underlying the `2^-s`
  statistical guarantee; its second is the exact cross-multiplied product-uniform `L1`
  union bound.  These are deliberately separate conclusions, not interchangeable claims.
* `tooth_one_unrounded_decryption_recovers_unique_secret_mod_q0` gives the algebraic
  one-query Li--Micciancio recovery at a splitting-prime evaluation point.
* `NoiseGrade` mirrors `WidthGrade`: tropical `join = max`, `seq = +`, addition grading
  `max(ν₁,ν₂)+1`, and multiplication/relinearization grading `ν₁+ν₂+k`.  The lowering
  theorems use strict bit bounds `B < 2^ν`; `tropical_noise_decrypts_without_wrap` then
  proves centered decryption exact whenever `2^ν < Q/2`.
-/

namespace Hfhss.C127SingleServerFhe

open Hfhss.ConcreteSecurity
open Hfhss.ConcreteSecurity.Shipped
open Hfhss.C127LeveledChain30
open Hfhss.C127CoeffGemm
open Hfhss.PartialUplift

/-! ## 1. Certified quantum RNS tier guard -/

/-- The three profile fields inspected by `SingleServerProfile::is_production_secure`. -/
structure C127RnsProfile where
  ringN : Nat
  dataLimbs : Nat
  specialLimbs : Nat
  deriving DecidableEq, Repr

/-- Total primes in the data-plus-special RNS chain. -/
def C127RnsProfile.limbs (p : C127RnsProfile) : Nat := p.dataLimbs + p.specialLimbs

/-- Kernel-checked 128-bit certificate for the largest admitted `n = 1024` row. -/
def c127N1024CapCertificate : Prop :=
  RowBoundAutAtLeast singleServerN1024P11.params validationQuantum 18432
    singleServerN1024P11.weights 128

/-- Kernel-checked 128-bit certificate for the largest admitted `n = 2048` row. -/
def c127N2048CapCertificate : Prop :=
  RowBoundAutAtLeast singleServerN2048P21.params validationQuantum 36864
    singleServerN2048P21.weights 128

theorem c127_n1024_cap_certificate : c127N1024CapCertificate := by
  refine ⟨564, (1449, 10), (1441, 10), singleServerN1024P11.quantum, ?_⟩
  decide

theorem c127_n2048_cap_certificate : c127N2048CapCertificate := by
  refine ⟨605, (777, 5), (1549, 10), singleServerN2048P21.quantum, ?_⟩
  decide

/-- Production guard: at least two data primes and one special prime, and no more primes
than a kernel-certified row at the same ring degree. -/
def c127_pq_safe_profile (p : C127RnsProfile) : Prop :=
  2 ≤ p.dataLimbs ∧ 0 < p.specialLimbs ∧
    ((p.ringN = 1024 ∧ p.limbs ≤ 11 ∧ c127N1024CapCertificate) ∨
     (p.ringN = 2048 ∧ p.limbs ≤ 21 ∧ c127N2048CapCertificate))

/-- Every admitted `n = 1024` prefix below the cap inherits the cap's 128-bit certificate. -/
theorem c127_pq_safe_profile_n1024 (dataLimbs specialLimbs : Nat)
    (hdata : 2 ≤ dataLimbs) (hspecial : 0 < specialLimbs)
    (hlimbs : dataLimbs + specialLimbs ≤ 11) :
    c127_pq_safe_profile ⟨1024, dataLimbs, specialLimbs⟩ := by
  exact ⟨hdata, hspecial, Or.inl ⟨rfl, hlimbs, c127_n1024_cap_certificate⟩⟩

/-- Every admitted `n = 2048` prefix below the cap inherits the cap's 128-bit certificate. -/
theorem c127_pq_safe_profile_n2048 (dataLimbs specialLimbs : Nat)
    (hdata : 2 ≤ dataLimbs) (hspecial : 0 < specialLimbs)
    (hlimbs : dataLimbs + specialLimbs ≤ 21) :
    c127_pq_safe_profile ⟨2048, dataLimbs, specialLimbs⟩ := by
  exact ⟨hdata, hspecial, Or.inr ⟨rfl, hlimbs, c127_n2048_cap_certificate⟩⟩

/-- Admission exposes an actual lattice theorem, not merely a decimal stored in a table. -/
theorem c127_pq_safe_profile_certifies_128 (p : C127RnsProfile)
    (h : c127_pq_safe_profile p) :
    (p.ringN = 1024 ∧ c127N1024CapCertificate) ∨
      (p.ringN = 2048 ∧ c127N2048CapCertificate) := by
  rcases h.2.2 with h1024 | h2048
  · exact Or.inl ⟨h1024.1, h1024.2.2⟩
  · exact Or.inr ⟨h2048.1, h2048.2.2⟩

/-- Documented estimator reports, in tenths of a quantum bit.  These values are kept
separate from the stronger/differently versioned generated row certificates above. -/
def c127DocumentedPqTenths (ringN limbs : Nat) : Nat :=
  match ringN, limbs with
  | 1024, 11 => 1308
  | 2048, 21 => 1398
  | 1024, 13 => 1185
  | _, _ => 0

theorem c127_documented_pq_estimates :
    c127DocumentedPqTenths 1024 11 = 1308 ∧
    c127DocumentedPqTenths 2048 21 = 1398 ∧
    c127DocumentedPqTenths 1024 13 = 1185 ∧
    1280 ≤ c127DocumentedPqTenths 1024 11 ∧
    1280 ≤ c127DocumentedPqTenths 2048 21 ∧
    c127DocumentedPqTenths 1024 13 < 1280 := by
  decide

/-- **`#tooth` 13-prime historical profile.**  Its documented estimate is only `118.5`
bits, and the production guard rejects `12 + 1 = 13` primes at `n = 1024`. -/
theorem tooth_n1024_13_limbs_below_pq_floor :
    c127DocumentedPqTenths 1024 13 < 1280 ∧
      ¬ c127_pq_safe_profile ⟨1024, 12, 1⟩ := by
  refine ⟨by decide, ?_⟩
  intro h
  have hcap : (13 : Nat) ≤ 11 := by
    rcases h.2.2 with h1024 | h2048
    · exact h1024.2.1
    · have : (1024 : Nat) = 2048 := h2048.1
      omega
  omega

/-! ## 2. Canonical-slot norms, plaintext GEMM, and exact scale grafting -/

/-- Exact error of `(u + eu) * (v + ev)`, followed by relinearization error `relin`.
Here `u` and `v` are scaled canonical-slot amplitudes (`scale * message`). -/
def hadamardError (u v eu ev relin : Int) : Int :=
  u * ev + v * eu + eu * ev + relin

/-- The canonical-slot bound matching `hadamardError`, with no coefficient round trip. -/
def hadamardBound (U V Eu Ev R : Nat) : Nat :=
  U * Ev + V * Eu + Eu * Ev + R

/-- The canonical embedding is multiplicative exactly: slot multiplication introduces the
three displayed cross terms and then the independently bounded relinearization error. -/
theorem canonical_slot_mul_exact (u v eu ev relin : Int) :
    (u + eu) * (v + ev) + relin = u * v + hadamardError u v eu ev relin := by
  unfold hadamardError
  grind

/-- **Canonical-slot submultiplicativity.**  If `|u|≤U`, `|v|≤V`, `|eu|≤Eu`,
`|ev|≤Ev`, and `|relin|≤R`, then the Hadamard error is at most
`U*Ev + V*Eu + Eu*Ev + R`. -/
theorem canonical_slot_submultiplicative (u v eu ev relin : Int)
    (U V Eu Ev R : Nat)
    (hu : u.natAbs ≤ U) (hv : v.natAbs ≤ V)
    (heu : eu.natAbs ≤ Eu) (hev : ev.natAbs ≤ Ev) (hr : relin.natAbs ≤ R) :
    (hadamardError u v eu ev relin).natAbs ≤ hadamardBound U V Eu Ev R := by
  have h1 : (u * ev).natAbs ≤ U * Ev := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hu hev
  have h2 : (v * eu).natAbs ≤ V * Eu := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hv heu
  have h3 : (eu * ev).natAbs ≤ Eu * Ev := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul heu hev
  have htri1 := Int.natAbs_add_le (u * ev + v * eu + eu * ev) relin
  have htri2 := Int.natAbs_add_le (u * ev + v * eu) (eu * ev)
  have htri3 := Int.natAbs_add_le (u * ev) (v * eu)
  unfold hadamardError hadamardBound
  omega

/-- Literal scaled-slot form used by `CkksEngine::bilinear_gate_limbs`. -/
theorem canonical_scaled_slot_submultiplicative
    (scaleU scaleV msgU msgV errU errV relin : Int) (MU MV EU EV R : Nat)
    (hmsgU : msgU.natAbs ≤ MU) (hmsgV : msgV.natAbs ≤ MV)
    (herrU : errU.natAbs ≤ EU) (herrV : errV.natAbs ≤ EV) (hr : relin.natAbs ≤ R) :
    (scaleU * msgU * errV + scaleV * msgV * errU + errU * errV + relin).natAbs ≤
      scaleU.natAbs * MU * EV + scaleV.natAbs * MV * EU + EU * EV + R := by
  have hU : (scaleU * msgU).natAbs ≤ scaleU.natAbs * MU := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hmsgU
  have hV : (scaleV * msgV).natAbs ≤ scaleV.natAbs * MV := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hmsgV
  simpa [hadamardError, hadamardBound] using
    canonical_slot_submultiplicative (scaleU * msgU) (scaleV * msgV) errU errV relin
      (scaleU.natAbs * MU) (scaleV.natAbs * MV) EU EV R hU hV herrU herrV hr

/-- Public-plaintext GEMM preserves the exact phase and scales its error by the column
`L1` weight.  There is no ciphertext/ciphertext multiplication in this relation, hence
no relinearization or level transition to account for. -/
theorem zero_limb_plaintext_weight_gemm_error_linearity (s S : Int) (Be : Nat)
    (items : List (Int × CkksCt))
    (h : ∀ p ∈ items, p.2.scale = S ∧ p.2.PhaseOK s ∧ p.2.err.natAbs ≤ Be) :
    let b' := wsumInt (fun p => p.2.b) items
    let a' := wsumInt (fun p => p.2.a) items
    let m' := wsumInt (fun p => p.2.msg) items
    let e' := wsumInt (fun p => p.2.err) items
    b' + a' * s = S * m' + e' ∧ e'.natAbs ≤ wL1 items * Be := by
  exact gemm_pt32_phase_invariant s S Be items h

/-- A certified integer scale graft.  The equation is exactly
`inputScale * sInt * weightQuant = targetScale * qDiv`; it is the arithmetic content that
rounding alone cannot supply. -/
structure ScaleGraft where
  inputScale : Nat
  weightQuant : Nat
  targetScale : Nat
  qDiv : Nat
  sInt : Nat
  qPos : 0 < qDiv
  exact : inputScale * sInt * weightQuant = targetScale * qDiv

/-- Scale immediately before the grafted `ModDown`. -/
def ScaleGraft.rawScale (g : ScaleGraft) : Nat := g.inputScale * g.sInt * g.weightQuant

/-- Scale after dividing by the product of dropped primes. -/
def ScaleGraft.outputScale (g : ScaleGraft) : Nat := g.rawScale / g.qDiv

/-- **Zero scale drift.**  A certified graft lands at `targetScale * qDiv` before `ModDown`
and at exactly `targetScale` afterwards. -/
theorem scale_graft_zero_drift (g : ScaleGraft) :
    g.rawScale = g.targetScale * g.qDiv ∧ g.outputScale = g.targetScale := by
  refine ⟨g.exact, ?_⟩
  unfold ScaleGraft.outputScale
  rw [show g.rawScale = g.targetScale * g.qDiv from g.exact]
  simpa [Nat.mul_comm] using Nat.mul_div_right g.targetScale g.qPos

/-- Consecutive grafts to a common residual scale have exactly equal output scales. -/
theorem consecutive_scale_grafts_zero_drift (g₁ g₂ : ScaleGraft)
    (hcommon : g₁.targetScale = g₂.targetScale) :
    g₁.outputScale = g₂.outputScale := by
  rw [(scale_graft_zero_drift g₁).2, (scale_graft_zero_drift g₂).2, hcommon]

/-- Positive nearest-integer division, with ties rounded upward as in `f64::round` on
positive inputs. -/
def roundedGraftInteger (numerator denominator : Nat) : Nat :=
  (numerator + denominator / 2) / denominator

/-- **`#tooth` Rounded does not mean drift-free.**  Rounding `5/2` chooses graft `3`, but
input scale `2` then lands at `6`, not the target `5`. -/
theorem tooth_rounded_scale_graft_can_drift :
    roundedGraftInteger 5 2 = 3 ∧ 2 * roundedGraftInteger 5 2 ≠ 5 := by
  decide

/-! ## 3. Tail-free `P_12` wrap stripping -/

/-- Saturating clip to the certified `P_12` integer envelope `[-12,12]`. -/
def clipP12 (i : Int) : Int :=
  if 12 < i then 12 else if i < -12 then -12 else i

/-- **Tail-free `P_12`.**  Under the existing tight `ModRaise` hypotheses and Hamming
weight `h≤22`, every wrap has magnitude at most `floor(h/2)+1≤12`, is strictly inside the
quarter-unit-extended strip (`4|I|<49`), and is unchanged by clipping. -/
theorem p12_modRaise_wrap_inside_strip {n : Nat} (q0 h : Nat) (hq0 : 0 < q0)
    (b0 a0 s phase0 : Fin n → Int) (c : Fin n)
    (hb : 2 * (b0 c).natAbs ≤ q0)
    (ha : ∀ k : Fin n, 2 * (a0 k).natAbs ≤ q0)
    (hs : l1Norm s ≤ h) (hh : h ≤ 22)
    (hph : 2 * (phase0 c).natAbs < q0)
    (hcong : (q0 : Int) ∣ (b0 c + mulNegacyclic a0 s c) - phase0 c) :
    let I := wrapInt q0 b0 a0 s phase0 c
    I.natAbs ≤ 12 ∧ 4 * I.natAbs < 49 ∧ clipP12 I = I := by
  have ht := modRaise_wrap_bound_tight q0 h hq0 b0 a0 s phase0 c hb ha hs hph hcong
  have hhalf : h / 2 + 1 ≤ 12 := by omega
  have hI : (wrapInt q0 b0 a0 s phase0 c).natAbs ≤ 12 := by omega
  refine ⟨hI, by omega, ?_⟩
  unfold clipP12
  split
  · rename_i hgt
    have : 12 < (wrapInt q0 b0 a0 s phase0 c).natAbs := by omega
    omega
  · split
    · rename_i _ hlt
      have : 12 < (wrapInt q0 b0 a0 s phase0 c).natAbs := by omega
      omega
    · rfl

/-- **`#tooth` One coordinate beyond the envelope clips.**  `I=13` is outside the strict
`P_12` strip and saturates to `12`; the proof cannot be extended to `h=24` by padding. -/
theorem tooth_p12_wrap_13_clips :
    4 * (13 : Int).natAbs ≥ 49 ∧ clipP12 13 = 12 ∧ clipP12 13 ≠ 13 := by
  decide

/-- The deployed bottom prime for `n=1024` satisfies the `C_127` splitting congruence. -/
def c127Q0N1024 : Nat := 1072896001

theorem c127_q0_n1024_splits : c127Q0N1024 % (127 * 2 * 1024) = 1 := by
  decide

/-! ## 4. Joint-vector `IND-CPA^D` flooding and raw-decryption tooth -/

/-- Structurally recursive binary search for `isqrt x`.  The invariant is
`lo²≤x<hi²` and `hi-lo≤2^fuel`. -/
def isqrtBin : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, x =>
      if lo + 1 ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ x then isqrtBin fuel mid hi x
        else isqrtBin fuel lo mid x

private theorem isqrtBin_spec : ∀ (fuel lo hi x : Nat),
    lo * lo ≤ x → x < hi * hi → hi - lo ≤ 2 ^ fuel →
    let r := isqrtBin fuel lo hi x
    r * r ≤ x ∧ x < (r + 1) * (r + 1)
  | 0, lo, hi, x, hlo, hhi, hspan => by
      simp only [Nat.pow_zero] at hspan
      have h1 : hi ≤ lo + 1 := by omega
      have h2 : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul h1 h1
      exact ⟨hlo, Nat.lt_of_lt_of_le hhi h2⟩
  | fuel + 1, lo, hi, x, hlo, hhi, hspan => by
      unfold isqrtBin
      split
      · rename_i hge
        have h2 : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hge hge
        exact ⟨hlo, Nat.lt_of_lt_of_le hhi h2⟩
      · rename_i hlt
        dsimp only
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
          rw [Nat.pow_succ, Nat.mul_two]
        split
        · rename_i hmid
          exact isqrtBin_spec fuel ((lo + hi) / 2) hi x hmid hhi (by omega)
        · rename_i hmid
          exact isqrtBin_spec fuel lo ((lo + hi) / 2) x hlo (by omega) (by omega)

/-- Exact ceiling square root.  The structural binary search keeps concrete certificates
reducible in the kernel; `Nat.sqrt` is only a fallback beyond the deployed 128-bit range. -/
def ceilSqrt (x : Nat) : Nat :=
  let r := if x < 2 ^ 128 then isqrtBin 64 0 (2 ^ 64) x else Nat.sqrt x
  if r * r = x then r else r + 1

/-- The ceiling square root covers the radicand. -/
theorem le_ceilSqrt_sq (x : Nat) : x ≤ ceilSqrt x * ceilSqrt x := by
  unfold ceilSqrt
  dsimp only
  by_cases hsmall : x < 2 ^ 128
  · simp only [hsmall, ↓reduceIte]
    have hsp := isqrtBin_spec 64 0 (2 ^ 64) x (Nat.zero_le x) (by simpa using hsmall) (by decide)
    dsimp only at hsp
    split
    · rename_i heq
      exact Nat.le_of_eq heq.symm
    · exact Nat.le_of_lt hsp.2
  · simp only [hsmall, ↓reduceIte]
    split
    · rename_i heq
      exact Nat.le_of_eq heq.symm
    · exact Nat.le_of_lt (Nat.lt_succ_sqrt x)

/-- Joint integer flooding width `2^s * ceil_sqrt(C*18*n) * B_err`. -/
def jointFloodWidth (statBits channels ringN errBound : Nat) : Nat :=
  2 ^ statBits * ceilSqrt (channels * 18 * ringN) * errBound

/-- Total `L1` magnitude of all exposed integer error coordinates. -/
def jointL1 : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | m + 1, e => jointL1 m e + (e m).natAbs

/-- Squared `L2` magnitude, kept in `Nat` after taking `natAbs`. -/
def jointNormSq : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | m + 1, e => jointNormSq m e + (e m).natAbs * (e m).natAbs

theorem jointL1_le (B : Nat) (e : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → (e i).natAbs ≤ B) → jointL1 m e ≤ m * B
  | 0, _ => by simp [jointL1]
  | m + 1, h => by
    have ih := jointL1_le B e m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    simp only [jointL1, Nat.succ_mul]
    omega

theorem jointNormSq_le (B : Nat) (e : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → (e i).natAbs ≤ B) → jointNormSq m e ≤ m * (B * B)
  | 0, _ => by simp [jointNormSq]
  | m + 1, h => by
    have ih := jointNormSq_le B e m (fun i hi => h i (by omega))
    have hm : (e m).natAbs * (e m).natAbs ≤ B * B :=
      Nat.mul_le_mul (h m (by omega)) (h m (by omega))
    simp only [jointNormSq, Nat.succ_mul]
    omega

/-- **Joint-vector flooding bound.**  Let `M=C*18*n`, `r=ceil_sqrt(M)`, and
`F=2^s*r*B_err`.  For every error vector with all `M` coordinates bounded by `B_err`:

* `2^(2s) * ||e||² ≤ F²`, so the integer Gaussian width dominates the joint `L2` error by
  `2^s` simultaneously across the vector;
* `2^s*r*||e||₁ ≤ M*F`, the exact numerator/denominator form of the independent
  product-uniform union bound `||e||₁/F ≤ M/(2^s*r)`.

The square-root factor in the first conclusion is essential; scalar-only flooding does not
prove the joint Gaussian statement. -/
theorem joint_vector_indcpad_flooding_bound (statBits channels ringN B F : Nat)
    (hF : F = jointFloodWidth statBits channels ringN B)
    (e : Nat → Int)
    (he : ∀ i, i < channels * 18 * ringN → (e i).natAbs ≤ B) :
    (2 ^ statBits) ^ 2 * jointNormSq (channels * 18 * ringN) e ≤ F * F ∧
      2 ^ statBits * ceilSqrt (channels * 18 * ringN) * jointL1 (channels * 18 * ringN) e ≤
        (channels * 18 * ringN) * F := by
  let M := channels * 18 * ringN
  let r := ceilSqrt M
  have hnorm : jointNormSq M e ≤ M * (B * B) := jointNormSq_le B e M he
  have hl1 : jointL1 M e ≤ M * B := jointL1_le B e M he
  have hsqrt : M ≤ r * r := le_ceilSqrt_sq M
  have hrad : M * (B * B) ≤ (r * r) * (B * B) := Nat.mul_le_mul_right (B * B) hsqrt
  have hnorm' : (2 ^ statBits) ^ 2 * jointNormSq M e ≤
      (2 ^ statBits) ^ 2 * ((r * r) * (B * B)) :=
    Nat.le_trans (Nat.mul_le_mul_left _ hnorm) (Nat.mul_le_mul_left _ hrad)
  have hl1' : 2 ^ statBits * r * jointL1 M e ≤ 2 ^ statBits * r * (M * B) :=
    Nat.mul_le_mul_left _ hl1
  have hFsq : F * F = (2 ^ statBits) ^ 2 * ((r * r) * (B * B)) := by
    rw [hF]
    unfold jointFloodWidth
    dsimp only [M, r]
    grind
  have hFl1 : M * F = 2 ^ statBits * r * (M * B) := by
    rw [hF]
    unfold jointFloodWidth
    dsimp only [M, r]
    grind
  exact ⟨hFsq ▸ hnorm', hFl1 ▸ hl1'⟩

/-- Exact executable flooding-width controls at both deployed ring degrees. -/
theorem joint_flooding_ceil_sqrt_controls :
    ceilSqrt (64 * 18 * 1024) = 1087 ∧
    ceilSqrt (64 * 18 * 2048) = 1536 ∧
    jointFloodWidth 32 64 1024 8 = 2 ^ 32 * 1087 * 8 := by
  decide +kernel

/-- Public candidate recovered from one unrounded centered decryption. -/
def recoveredSecretMod (q0 aInv b dec : Int) : Int :=
  (aInv * (b - dec)) % (q0 : Int)

/-- **`#tooth` One unrounded decryption determines the key modulo `q0`.**  At any splitting
prime projection with `a` invertible, centered raw decryption exposes `m+e`.  The public
candidate `aInv*(b-dec) mod q0` is exactly `s mod q0`; moreover any second secret
consistent with the same ciphertext and known plaintext/noise relation has that same
residue.  Flooding or an exact output grid must therefore destroy this raw equation. -/
theorem tooth_one_unrounded_decryption_recovers_unique_secret_mod_q0
    (q0 : Nat) (hq0 : 2 ≤ q0) (a aInv s s' b m e : Int)
    (hinv : (q0 : Int) ∣ aInv * a - 1)
    (hcong : (q0 : Int) ∣ b - (a * s + m + e))
    (hcong' : (q0 : Int) ∣ b - (a * s' + m + e))
    (hsmall : 2 * (m + e).natAbs < q0) :
    let dec := centered (q0 : Int) (b - a * s)
    recoveredSecretMod q0 aInv b dec = s % (q0 : Int) ∧
      s % (q0 : Int) = s' % (q0 : Int) := by
  obtain ⟨k, hk⟩ := hcong
  obtain ⟨ki, hki⟩ := hinv
  have hq0int : (0 : Int) < (q0 : Int) := by omega
  have hdec : centered (q0 : Int) (b - a * s) = m + e := by
    apply centered_of_small (q0 : Int) (b - a * s) (m + e) k hq0int
    · omega
    · exact_mod_cast hsmall
  have hrec : (q0 : Int) ∣ aInv * (b - centered (q0 : Int) (b - a * s)) - s := by
    rw [hdec]
    refine ⟨aInv * k + ki * s, ?_⟩
    have hm : b - (m + e) = a * s + (q0 : Int) * k := by omega
    rw [hm]
    grind
  have hss : (q0 : Int) ∣ s - s' := by
    obtain ⟨k', hk'⟩ := hcong'
    refine ⟨aInv * (k' - k) - ki * (s - s'), ?_⟩
    grind
  exact ⟨Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hrec),
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hss)⟩

/-! ## 5. Tropical noise semiring and decryption lowering -/

/-- Finite bit grade or an unbounded grade, mirroring Rust `WidthGrade`. -/
inductive NoiseGrade where
  | finite (bits : Nat)
  | inf
  deriving DecidableEq, Repr

namespace NoiseGrade

/-- Tropical parallel/branch join. -/
def join : NoiseGrade → NoiseGrade → NoiseGrade
  | .finite a, .finite b => .finite (max a b)
  | _, _ => .inf

/-- Tropical sequential/product accumulation. -/
def seq : NoiseGrade → NoiseGrade → NoiseGrade
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .inf

/-- Addition first joins the operands and then adds one carry bit. -/
def add (a b : NoiseGrade) : NoiseGrade := seq (join a b) (.finite 1)

/-- Multiplication accumulates operand grades and `kRelin` relinearization bits. -/
def mul (a b : NoiseGrade) (kRelin : Nat) : NoiseGrade := seq (seq a b) (.finite kRelin)

/-- A finite grade certifies the strict integer bound `B < 2^ν`; infinity certifies none. -/
def Certifies : NoiseGrade → Nat → Prop
  | .finite ν, B => B < 2 ^ ν
  | .inf, _ => False

theorem join_assoc (a b c : NoiseGrade) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join, Nat.max_assoc]

theorem join_comm (a b : NoiseGrade) : join a b = join b a := by
  cases a <;> cases b <;> simp [join, Nat.max_comm]

theorem join_idem (a : NoiseGrade) : join a a = a := by
  cases a <;> simp [join]

theorem seq_assoc (a b c : NoiseGrade) : seq (seq a b) c = seq a (seq b c) := by
  cases a <;> cases b <;> cases c <;> simp [seq, Nat.add_assoc]

theorem seq_comm (a b : NoiseGrade) : seq a b = seq b a := by
  cases a <;> cases b <;> simp [seq, Nat.add_comm]

theorem seq_zero_left (a : NoiseGrade) : seq (.finite 0) a = a := by
  cases a <;> simp [seq]

theorem seq_zero_right (a : NoiseGrade) : seq a (.finite 0) = a := by
  cases a <;> simp [seq]

theorem left_distrib (a b c : NoiseGrade) : seq a (join b c) = join (seq a b) (seq a c) := by
  cases a with
  | inf => cases b <;> cases c <;> rfl
  | finite x =>
    cases b with
    | inf => cases c <;> rfl
    | finite y =>
      cases c with
      | inf => rfl
      | finite z => simp only [seq, join, NoiseGrade.finite.injEq]; omega

/-- **Addition lowering.**  Strict input bit bounds imply
`a+b < 2^(max(ν₁,ν₂)+1)`, including the exact carry-bit boundary. -/
theorem add_sound {g₁ g₂ : NoiseGrade} {a b : Nat}
    (ha : Certifies g₁ a) (hb : Certifies g₂ b) : Certifies (add g₁ g₂) (a + b) := by
  cases g₁ with
  | inf => simp [Certifies] at ha
  | finite ν₁ =>
    cases g₂ with
    | inf => simp [Certifies] at hb
    | finite ν₂ =>
      simp only [Certifies] at ha hb
      simp only [add, seq, join, Certifies]
      have h₁ : 2 ^ ν₁ ≤ 2 ^ max ν₁ ν₂ :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h₂ : 2 ^ ν₂ ≤ 2 ^ max ν₁ ν₂ :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]
      omega

/-- **Multiplication/relinearization lowering.**  If `a<2^ν₁`, `b<2^ν₂`, and
`r<2^k`, then `a*b+r < 2^(ν₁+ν₂+k)`.  The proof compares `(a+1)(b+1)(r+1)` with the
three power bounds, so no approximation or overflow truncation is hidden. -/
theorem mul_sound {g₁ g₂ : NoiseGrade} {a b r : Nat} (kRelin : Nat)
    (ha : Certifies g₁ a) (hb : Certifies g₂ b) (hr : r < 2 ^ kRelin) :
    Certifies (mul g₁ g₂ kRelin) (a * b + r) := by
  cases g₁ with
  | inf => simp [Certifies] at ha
  | finite ν₁ =>
    cases g₂ with
    | inf => simp [Certifies] at hb
    | finite ν₂ =>
      simp only [Certifies] at ha hb
      simp only [mul, seq, Certifies]
      have ha' : a + 1 ≤ 2 ^ ν₁ := by omega
      have hb' : b + 1 ≤ 2 ^ ν₂ := by omega
      have hr' : r + 1 ≤ 2 ^ kRelin := by omega
      have hle : (a + 1) * (b + 1) * (r + 1) ≤
          (2 ^ ν₁) * (2 ^ ν₂) * (2 ^ kRelin) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hr'
      have hexpand : (a + 1) * (b + 1) * (r + 1) =
          a * b * r + a * b + a * r + b * r + a + b + r + 1 := by grind
      have hlt : a * b + r < (a + 1) * (b + 1) * (r + 1) := by omega
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.lt_of_lt_of_le hlt hle

end NoiseGrade

/-- Natural-number image of `ClientChannelBudget::total_coeff_bound`.  The embedding norm
is supplied in a fixed-point unit chosen by the caller; all operations remain exact. -/
def totalCoeffBound (scaleAbs phiInvScaled slotMsgBound coeffErrBound : Nat) : Nat :=
  scaleAbs * phiInvScaled * slotMsgBound + coeffErrBound

/-- **Tropical decryption correctness.**  If the computed total coefficient bound is below
`2^ν` and `2^ν < Q/2`, every congruent integer representative centered-decrypts to the same
exact phase `y`. -/
theorem tropical_noise_decrypts_without_wrap {ν Q B : Nat} (x y k : Int)
    (hcert : NoiseGrade.Certifies (.finite ν) B)
    (hy : y.natAbs ≤ B) (hν : 2 ^ ν < Q / 2) (hQ : 0 < Q)
    (hx : x = y + (Q : Int) * k) :
    centered (Q : Int) x = y := by
  have hB : B < 2 ^ ν := hcert
  have hnat : 2 * y.natAbs < Q := by omega
  apply centered_of_small (Q : Int) x y k (by omega) hx
  exact_mod_cast hnat

/-- The same lowering specialized to the actual total-coefficient budget shape. -/
theorem tropical_total_coeff_budget_decrypts {ν Q : Nat}
    (scaleAbs phiInvScaled slotMsgBound coeffErrBound : Nat) (x y k : Int)
    (hcert : NoiseGrade.Certifies (.finite ν)
      (totalCoeffBound scaleAbs phiInvScaled slotMsgBound coeffErrBound))
    (hy : y.natAbs ≤ totalCoeffBound scaleAbs phiInvScaled slotMsgBound coeffErrBound)
    (hν : 2 ^ ν < Q / 2) (hQ : 0 < Q) (hx : x = y + (Q : Int) * k) :
    centered (Q : Int) x = y := by
  exact tropical_noise_decrypts_without_wrap x y k hcert hy hν hQ hx

/-! ## 6. Kernel theorem/axiom and non-vacuity audits -/

#audit_hfhss_theorem c127_n1024_cap_certificate
#audit_hfhss_theorem c127_n2048_cap_certificate
#audit_hfhss_theorem c127_pq_safe_profile_n1024
#audit_hfhss_theorem c127_pq_safe_profile_n2048
#audit_hfhss_theorem c127_pq_safe_profile_certifies_128
#audit_hfhss_theorem tooth_n1024_13_limbs_below_pq_floor
#audit_hfhss_theorem canonical_slot_mul_exact
#audit_hfhss_theorem canonical_slot_submultiplicative
#audit_hfhss_theorem canonical_scaled_slot_submultiplicative
#audit_hfhss_theorem zero_limb_plaintext_weight_gemm_error_linearity
#audit_hfhss_theorem scale_graft_zero_drift
#audit_hfhss_theorem consecutive_scale_grafts_zero_drift
#audit_hfhss_theorem tooth_rounded_scale_graft_can_drift
#audit_hfhss_theorem p12_modRaise_wrap_inside_strip
#audit_hfhss_theorem tooth_p12_wrap_13_clips
#audit_hfhss_theorem le_ceilSqrt_sq
#audit_hfhss_theorem jointL1_le
#audit_hfhss_theorem jointNormSq_le
#audit_hfhss_theorem joint_vector_indcpad_flooding_bound
#audit_hfhss_theorem joint_flooding_ceil_sqrt_controls
#audit_hfhss_theorem tooth_one_unrounded_decryption_recovers_unique_secret_mod_q0
#audit_hfhss_theorem NoiseGrade.add_sound
#audit_hfhss_theorem NoiseGrade.mul_sound
#audit_hfhss_theorem tropical_noise_decrypts_without_wrap
#audit_hfhss_theorem tropical_total_coeff_budget_decrypts

end Hfhss.C127SingleServerFhe
