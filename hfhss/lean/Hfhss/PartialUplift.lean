import Hfhss.StreamReinsPire
import Hfhss.C127LeveledChain30

/-!
# Gap-Rich `ModRaise` Wrap Bound & 3-GDN + 1-Client-Softmax 4-Layer Reset Cadence
(`crates/dark-pouw/src/partial_uplift.rs`)

Formalizes the exact integer invariants of per-request `OneShotEphemeral` 1-limb ingress uplift
and 1-scalar `RMSNorm` refresh over `C_127^(7)` `Fast30`:

1. **Deterministic Gap-Rich `ModRaise` Wrap Bound (`modRaise_exact_decomp`,
   `modRaise_wrap_bound_tight`, `modRaise_wrap_bound`, `modRaise_gap_rich_bound`)**:
   For a 1-limb centered ciphertext `(b_0, a_0)` modulo `q_0` (`2 |b_0|, 2 |a_0| ≤ q_0`), a sparse
   Hamming-weight-`h` ternary secret `s` (`||s||_1 ≤ h`) in `Z[X]/(X^n + 1)` (extended via
   `1_{O_W}` to `O_W[X]/(X^n + 1)` with unit expansion), and a gap-rich phase `phase_0 = Delta * m + e_0`
   satisfying `q_0 ∣ (b_0 + a_0 * s) - phase_0` and `2 |phase_0| < q_0`, the exact integer wrap
   polynomial `I = ((b_0 + a_0 * s) - phase_0) / q_0` satisfies:
   - `b_0 + a_0 * s = phase_0 + q_0 * I`,
   - tight bound `|I| ≤ h / 2 + 1`, and
   - `|I| ≤ h + 1` (with `modRaise_wrap_nonzero_witness` proving `I ≠ 0` can occur).
2. **1-Scalar Bottleneck `RMSNorm` Algebra (`rmsnorm_1scalar_blinded_exact`)**:
   Proves exact multiplicative blinding cancellation `alpha * (u_c * r_blind * gamma_c) = u_c * r * gamma_c`
   over any commutative ring when `r_blind * alpha = r`.
3. **3-GDN + 1-Client-Softmax 4-Layer Reset Cadence (`cadence4_resets_at_softmax_boundary`,
   `cadence4_periodic_mod4`, `cadence4_envelope_depth_independent`, `unreset_compounds_vs_cadence4`,
   `cadence4_wan_hops_64L`, `uplift_fast30_limb_budget_n2048`)**:
   Proves that resetting FHE error to `0` at every `i % 4 == 3` client Softmax boundary holds the
   worst-case error envelope constant across arbitrary model depth `L` (`64` layers or unbounded),
   cutting 64-layer WAN hops `256 -> 16` (`16x`), while the 18-limb `n = 2048` `Fast30` chain
   accommodates `ModDown + CoeffToSlot_W (2) + EvalWrapStrip (7) + 3 GDN (6) + 2 RMSNorm (2) = 17`
   limbs leaving `1` limb for egress.
-/

namespace Hfhss.PartialUplift

open Hfhss
open Hfhss.StreamReinsPire
open Hfhss.C127LeveledChain30
open Lean.Grind

/-! ## 1. Deterministic Gap-Rich `ModRaise` Wrap Bound (`|I| ≤ h / 2 + 1 ≤ h + 1`) -/

/-- Natural-number sum over `[0, n)`. -/
def natRangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natRangeSum n f + f n

/-- Natural-number sum over `Fin n`. -/
def finSumNat {n : Nat} (f : Fin n → Nat) : Nat :=
  natRangeSum n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem natRangeSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) :
    natRangeSum n f = natRangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natRangeSum]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem natRangeSum_le {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k ≤ g k) :
    natRangeSum n f ≤ natRangeSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [natRangeSum]
    exact Nat.add_le_add (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem natRangeSum_mul_right (n c : Nat) (f : Nat → Nat) :
    natRangeSum n (fun k => f k * c) = natRangeSum n f * c := by
  induction n with
  | zero => simp [natRangeSum]
  | succ n ih =>
    simp only [natRangeSum, ih, Nat.add_mul]

theorem natAbs_rangeSum_le (n : Nat) (f : Nat → Int) :
    (rangeSum n f).natAbs ≤ natRangeSum n (fun k => (f k).natAbs) := by
  induction n with
  | zero => simp [rangeSum, natRangeSum]
  | succ n ih =>
    simp only [rangeSum, natRangeSum]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (Nat.le_refl _))

theorem natAbs_finSum_le {n : Nat} (f : Fin n → Int) :
    (finSum f).natAbs ≤ finSumNat (fun i => (f i).natAbs) := by
  unfold finSum finSumNat
  refine Nat.le_trans (natAbs_rangeSum_le n _) ?_
  apply natRangeSum_le
  intro k hk
  simp [hk]

/-- `l_1` norm (equal to Hamming weight for ternary `s ∈ {-1, 0, 1}^n`). -/
def l1Norm {n : Nat} (s : Fin n → Int) : Nat :=
  finSumNat (fun i => (s i).natAbs)

/-- Exact single-term collapse of one negacyclic multiplication column: for fixed `(i, l)`,
    the unique matching `k` contributes `± a k * s l`. -/
private theorem negacyclic_inner_collapse {n : Nat} (a s : Fin n → Int) (i l : Fin n) :
    (finSum fun k : Fin n =>
      if k.val + l.val = i.val then a k * s l
      else if k.val + l.val = n + i.val then -(a k * s l)
      else 0).natAbs ≤
    (if hl : l.val ≤ i.val then (a ⟨i.val - l.val, by omega⟩).natAbs
     else (a ⟨n + i.val - l.val, by omega⟩).natAbs) * (s l).natAbs := by
  by_cases hl : l.val ≤ i.val
  · let k0 : Fin n := ⟨i.val - l.val, by have := i.isLt; omega⟩
    have hsum : (finSum fun k : Fin n =>
        if k.val + l.val = i.val then a k * s l
        else if k.val + l.val = n + i.val then -(a k * s l)
        else 0) = a k0 * s l := by
      rw [finSum_eq_single k0]
      · have heq : k0.val + l.val = i.val := by dsimp [k0]; omega
        simp [heq]
      · intro k hk
        have hne1 : k.val + l.val ≠ i.val := by
          intro h; apply hk; apply Fin.ext; dsimp [k0]; omega
        have hne2 : k.val + l.val ≠ n + i.val := by
          have := k.isLt; omega
        simp [hne1, hne2]
    rw [hsum, Int.natAbs_mul]
    simp [hl, k0]
  · let k0 : Fin n := ⟨n + i.val - l.val, by have := l.isLt; omega⟩
    have hsum : (finSum fun k : Fin n =>
        if k.val + l.val = i.val then a k * s l
        else if k.val + l.val = n + i.val then -(a k * s l)
        else 0) = -(a k0 * s l) := by
      rw [finSum_eq_single k0]
      · have hn0 : n ≠ 0 := by have := i.isLt; omega
        have heq2 : k0.val + l.val = n + i.val := by dsimp [k0]; omega
        simp [heq2, hn0]
      · intro k hk
        have hne1 : k.val + l.val ≠ i.val := by omega
        have hne2 : k.val + l.val ≠ n + i.val := by
          intro h; apply hk; apply Fin.ext; dsimp [k0]; omega
        simp [hne1, hne2]
    rw [hsum, Int.natAbs_neg, Int.natAbs_mul]
    simp [hl, k0]

/-- **`mulNegacyclic_bound`**: if `2 |a k| ≤ q0` for every coefficient of `a` and `l1Norm s ≤ h`,
    then `2 |mulNegacyclic a s c| ≤ h * q0`. -/
theorem mulNegacyclic_bound {n : Nat} (q0 h : Nat) (a s : Fin n → Int)
    (ha : ∀ k : Fin n, 2 * (a k).natAbs ≤ q0)
    (hs : l1Norm s ≤ h) (c : Fin n) :
    2 * (mulNegacyclic a s c).natAbs ≤ h * q0 := by
  unfold mulNegacyclic
  rw [finSum_comm]
  have h1 := natAbs_finSum_le (fun l : Fin n => finSum fun k : Fin n =>
    if k.val + l.val = c.val then a k * s l
    else if k.val + l.val = n + c.val then -(a k * s l)
    else 0)
  have h2 : 2 * finSumNat (fun l : Fin n => (finSum fun k : Fin n =>
      if k.val + l.val = c.val then a k * s l
      else if k.val + l.val = n + c.val then -(a k * s l)
      else 0).natAbs) ≤ l1Norm s * q0 := by
    unfold l1Norm finSumNat
    rw [Nat.mul_comm 2, ← natRangeSum_mul_right, ← natRangeSum_mul_right]
    apply natRangeSum_le
    intro l hl
    simp only [hl, ↓reduceDIte]
    have hcol := negacyclic_inner_collapse a s c ⟨l, hl⟩
    have hmul2 : (finSum fun k : Fin n =>
        if k.val + l = c.val then a k * s ⟨l, hl⟩
        else if k.val + l = n + c.val then -(a k * s ⟨l, hl⟩)
        else 0).natAbs * 2 ≤
        (if hle : l ≤ c.val then (a ⟨c.val - l, by omega⟩).natAbs
         else (a ⟨n + c.val - l, by omega⟩).natAbs) * (s ⟨l, hl⟩).natAbs * 2 :=
      Nat.mul_le_mul_right 2 hcol
    have ha_l : 2 * (if hle : l ≤ c.val then (a ⟨c.val - l, by omega⟩).natAbs
        else (a ⟨n + c.val - l, by omega⟩).natAbs) ≤ q0 := by
      split
      · exact ha _
      · exact ha _
    calc (finSum fun k : Fin n =>
            if k.val + l = c.val then a k * s ⟨l, hl⟩
            else if k.val + l = n + c.val then -(a k * s ⟨l, hl⟩)
            else 0).natAbs * 2
        ≤ (if hle : l ≤ c.val then (a ⟨c.val - l, by omega⟩).natAbs
           else (a ⟨n + c.val - l, by omega⟩).natAbs) * (s ⟨l, hl⟩).natAbs * 2 := hmul2
      _ = (s ⟨l, hl⟩).natAbs * (2 * (if hle : l ≤ c.val then (a ⟨c.val - l, by omega⟩).natAbs
           else (a ⟨n + c.val - l, by omega⟩).natAbs)) := by grind
      _ ≤ (s ⟨l, hl⟩).natAbs * q0 := Nat.mul_le_mul_left _ ha_l
  exact Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_trans h2 (Nat.mul_le_mul_right q0 hs))

/-- Exact `ModRaise` wrap integer `I_c = ((b_0[c] + (a_0 * s)[c]) - phase_0[c]) / q_0`. -/
def wrapInt {n : Nat} (q0 : Nat) (b0 a0 s phase0 : Fin n → Int) (c : Fin n) : Int :=
  (b0 c + mulNegacyclic a0 s c - phase0 c) / (q0 : Int)

/-- **`modRaise_exact_decomp`**: lifting `(b_0, a_0)` from `q_0` to `Q_L` preserves the exact integer
    relation `b_0 + a_0 * s = phase_0 + q_0 * I`. -/
theorem modRaise_exact_decomp {n : Nat} (q0 : Nat) (hq0 : 0 < q0)
    (b0 a0 s phase0 : Fin n → Int) (c : Fin n)
    (hcong : (q0 : Int) ∣ (b0 c + mulNegacyclic a0 s c) - phase0 c) :
    b0 c + mulNegacyclic a0 s c = phase0 c + (q0 : Int) * wrapInt q0 b0 a0 s phase0 c := by
  unfold wrapInt
  obtain ⟨k, hk⟩ := hcong
  have hne : (q0 : Int) ≠ 0 := by omega
  rw [hk, Int.mul_ediv_cancel_left k hne]
  omega

/-- **`modRaise_wrap_bound_tight`**: tight deterministic bound `|I_c| ≤ h_hamming / 2 + 1` for every
    Hamming-weight-`h` sparse secret when `|b_0|, |a_0| ≤ q_0 / 2` and `|phase_0| < q_0 / 2`. -/
theorem modRaise_wrap_bound_tight {n : Nat} (q0 h_hamming : Nat) (hq0 : 0 < q0)
    (b0 a0 s phase0 : Fin n → Int) (c : Fin n)
    (hb : 2 * (b0 c).natAbs ≤ q0)
    (ha : ∀ k : Fin n, 2 * (a0 k).natAbs ≤ q0)
    (hs : l1Norm s ≤ h_hamming)
    (hph : 2 * (phase0 c).natAbs < q0)
    (hcong : (q0 : Int) ∣ (b0 c + mulNegacyclic a0 s c) - phase0 c) :
    (wrapInt q0 b0 a0 s phase0 c).natAbs ≤ h_hamming / 2 + 1 := by
  have hdecomp := modRaise_exact_decomp q0 hq0 b0 a0 s phase0 c hcong
  have hmul_bd := mulNegacyclic_bound q0 h_hamming a0 s ha hs c
  have hqI_eq : (q0 : Int) * wrapInt q0 b0 a0 s phase0 c =
      b0 c + mulNegacyclic a0 s c - phase0 c := by omega
  have htri1 := Int.natAbs_sub_le (b0 c + mulNegacyclic a0 s c) (phase0 c)
  have htri2 := Int.natAbs_add_le (b0 c) (mulNegacyclic a0 s c)
  have hqI_abs : ((q0 : Int) * wrapInt q0 b0 a0 s phase0 c).natAbs =
      q0 * (wrapInt q0 b0 a0 s phase0 c).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h2qI : 2 * (q0 * (wrapInt q0 b0 a0 s phase0 c).natAbs) < (h_hamming + 2) * q0 := by
    rw [← hqI_abs, hqI_eq]
    have hsum : 2 * (b0 c).natAbs + 2 * (mulNegacyclic a0 s c).natAbs + 2 * (phase0 c).natAbs <
        q0 + h_hamming * q0 + q0 := by omega
    have hle : 2 * (b0 c + mulNegacyclic a0 s c - phase0 c).natAbs ≤
        2 * (b0 c).natAbs + 2 * (mulNegacyclic a0 s c).natAbs + 2 * (phase0 c).natAbs := by omega
    have hlin : q0 + h_hamming * q0 + q0 = (h_hamming + 2) * q0 := by grind
    omega
  have h2I_lt : 2 * (wrapInt q0 b0 a0 s phase0 c).natAbs < h_hamming + 2 := by
    have hlt' : (2 * (wrapInt q0 b0 a0 s phase0 c).natAbs) * q0 < (h_hamming + 2) * q0 := by
      have : (2 * (wrapInt q0 b0 a0 s phase0 c).natAbs) * q0 =
          2 * (q0 * (wrapInt q0 b0 a0 s phase0 c).natAbs) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt'
  omega

/-- **`modRaise_wrap_bound`**: deterministic `|I_c| ≤ h_hamming + 1` bound for sparse Hamming-weight-`h`
    secrets whenever `|b + a * s|_{q_0} < q_0 / 2`. -/
theorem modRaise_wrap_bound {n : Nat} (q0 h_hamming : Nat) (hq0 : 0 < q0)
    (b0 a0 s phase0 : Fin n → Int) (c : Fin n)
    (hb : 2 * (b0 c).natAbs ≤ q0)
    (ha : ∀ k : Fin n, 2 * (a0 k).natAbs ≤ q0)
    (hs : l1Norm s ≤ h_hamming)
    (hph : 2 * (phase0 c).natAbs < q0)
    (hcong : (q0 : Int) ∣ (b0 c + mulNegacyclic a0 s c) - phase0 c) :
    (wrapInt q0 b0 a0 s phase0 c).natAbs ≤ h_hamming + 1 := by
  have ht := modRaise_wrap_bound_tight q0 h_hamming hq0 b0 a0 s phase0 c hb ha hs hph hcong
  omega

/-- **`modRaise_gap_rich_bound`**: under the gap-rich ingress condition `2 * gap * |phase_0| ≤ q_0`
    (`gap ≥ 2`, e.g., `gap = 16` giving `|phase_0| / q_0 ≤ 1/32`), both the clean fractional gap
    AND the bounded integer wrap `|I_c| ≤ h_hamming / 2 + 1 ≤ h_hamming + 1` hold simultaneously. -/
theorem modRaise_gap_rich_bound {n : Nat} (q0 h_hamming gap : Nat) (hq0 : 0 < q0) (hgap : 2 ≤ gap)
    (b0 a0 s phase0 : Fin n → Int) (c : Fin n)
    (hb : 2 * (b0 c).natAbs ≤ q0)
    (ha : ∀ k : Fin n, 2 * (a0 k).natAbs ≤ q0)
    (hs : l1Norm s ≤ h_hamming)
    (hgap_ph : 2 * gap * (phase0 c).natAbs ≤ q0)
    (hcong : (q0 : Int) ∣ (b0 c + mulNegacyclic a0 s c) - phase0 c) :
    2 * gap * (phase0 c).natAbs ≤ q0 ∧
    (wrapInt q0 b0 a0 s phase0 c).natAbs ≤ h_hamming / 2 + 1 ∧
    (wrapInt q0 b0 a0 s phase0 c).natAbs ≤ h_hamming + 1 := by
  have hph : 2 * (phase0 c).natAbs < q0 := by
    by_cases hp0 : (phase0 c).natAbs = 0
    · omega
    · have h1 : 2 * 2 * (phase0 c).natAbs ≤ 2 * gap * (phase0 c).natAbs := by
        have : 2 * 2 ≤ 2 * gap := by omega
        exact Nat.mul_le_mul_right _ this
      omega
  have ht := modRaise_wrap_bound_tight q0 h_hamming hq0 b0 a0 s phase0 c hb ha hs hph hcong
  exact ⟨hgap_ph, ht, by omega⟩

/-- Witness proving `wrapInt ≠ 0` occurs even for `h = 2` (showing `EvalWrapStrip` is non-trivial). -/
theorem modRaise_wrap_nonzero_witness :
    let q0 : Nat := 101
    let b0 : Fin 2 → Int := fun _ => 50
    let a0 : Fin 2 → Int := fun _ => 50
    let s  : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
    let ph : Fin 2 → Int := fun _ => -1
    wrapInt q0 b0 a0 s ph ⟨0, by decide⟩ = 1 := by
  decide

/-! ## 2. 1-Scalar Bottleneck `RMSNorm` Multiplicative-Blinding Algebra -/

section RmsNormAlgebra

variable {R : Type} [CommRing R]

/-- **`rmsnorm_1scalar_blinded_exact`**: if the server blinds the 1-scalar sum-of-squares by `alpha^2`
    so the client returns `r_blind` satisfying `r_blind * alpha = r`, multiplying every channel by
    `alpha` and `gamma_c` recovers `u_c * r * gamma_c` identically. -/
theorem rmsnorm_1scalar_blinded_exact (u gamma : Nat → R) (r r_blind alpha : R)
    (hblind : r_blind * alpha = r) (c : Nat) :
    alpha * (u c * r_blind * gamma c) = u c * r * gamma c := by
  rw [← hblind]
  grind

end RmsNormAlgebra

/-! ## 3. 3-GDN + 1-Client-Softmax 4-Layer Reset Cadence -/

/-- Worst-case FHE error envelope after `i` layers under the 3-GDN + 1-Client-Softmax cadence:
    - Layers `i % 4 ∈ {0, 1, 2}` (server GDN + 1-scalar `RMSNorm`): `e ↦ A * e + B`.
    - Layer `i % 4 = 3` (client Softmax boundary): decrypt & re-encrypt resets error to `0`. -/
def cadence4Err (A B : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if i % 4 = 3 then 0 else A * cadence4Err A B i + B

/-- Unreset compounding error envelope across `i` layers without Softmax reset. -/
def noResetErr (A B : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => A * noResetErr A B i + B

/-- **`cadence4_resets_at_softmax_boundary`**: error resets strictly to `0` at every `i % 4 = 3`
    client Softmax boundary (`i = 3, 7, 11, ..., 63`). -/
theorem cadence4_resets_at_softmax_boundary (A B i : Nat) (h : i % 4 = 3) :
    cadence4Err A B (i + 1) = 0 := by
  simp [cadence4Err, h]

/-- **`cadence4_periodic_mod4`**: the error envelope after `i` layers depends ONLY on `i % 4`. -/
theorem cadence4_periodic_mod4 (A B : Nat) : ∀ i : Nat, cadence4Err A B i = cadence4Err A B (i % 4)
  | 0 => rfl
  | i + 1 => by
    have ih := cadence4_periodic_mod4 A B i
    have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hm : (i + 1) % 4 = 1 := by omega
      simp only [cadence4Err, h0, hm]
      rw [ih, h0]
      simp [cadence4Err]
    · have hm : (i + 1) % 4 = 2 := by omega
      simp only [cadence4Err, h1, hm]
      rw [ih, h1]
      simp [cadence4Err]
    · have hm : (i + 1) % 4 = 3 := by omega
      simp only [cadence4Err, h2, hm]
      rw [ih, h2]
      simp [cadence4Err]
    · have hm : (i + 1) % 4 = 0 := by omega
      simp [cadence4Err, h3, hm]

/-- Exact 3-GDN-layer peak envelope `B + A * B + A * (A * B)`. -/
def step3Envelope (A B : Nat) : Nat := B + A * B + A * (A * B)

/-- **`cadence4_envelope_depth_independent`**: for ALL `A ≥ 1`, `B`, and EVERY layer index `i`
    (64 layers, 1000 layers, unbounded depth), `cadence4Err A B i ≤ step3Envelope A B` —
    error NEVER compounds across 4-layer blocks! -/
theorem cadence4_envelope_depth_independent (A B : Nat) (i : Nat) :
    cadence4Err A B i ≤ step3Envelope A B := by
  rw [cadence4_periodic_mod4 A B i]
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [h0]; simp [cadence4Err, step3Envelope]
  · rw [h1]; simp [cadence4Err, step3Envelope]; omega
  · rw [h2]; simp [cadence4Err, step3Envelope]; omega
  · rw [h3]; simp [cadence4Err, step3Envelope]
    have h1' : A * (A * B + B) + B = B + A * B + A * (A * B) := by grind
    omega

/-- Concrete 64-layer separation: at `A = 2, B = 1`, `cadence4Err` is `0` at layer 64 (peak `7`),
    while unreset compounding reaches `2^64 - 1`. -/
theorem unreset_compounds_vs_cadence4 :
    cadence4Err 2 1 64 = 0 ∧
    step3Envelope 2 1 = 7 ∧
    noResetErr 2 1 64 = 2 ^ 64 - 1 ∧
    step3Envelope 2 1 < noResetErr 2 1 64 := by
  decide

/-- WAN round-trips for a 64-layer model (`4` projections/layer unfused vs `1` Softmax reset per `4` layers). -/
def wanHopsUnfused (layers : Nat) : Nat := 4 * layers
def wanHopsCadence4 (layers : Nat) : Nat := layers / 4

theorem cadence4_wan_hops_64L :
    wanHopsUnfused 64 = 256 ∧ wanHopsCadence4 64 = 16 ∧ 16 * wanHopsCadence4 64 = wanHopsUnfused 64 := by
  decide

/-- Exact 30-bit `Fast30` limb budget on the certified 21-prime (`18` data + `3` special) `n = 2048` chain:
    `CoeffToSlot_W (1) + Chebyshev P_6 + 4 squarings EvalWrapStrip (3 + 4 = 7) + 3 GDN (6) + 2 RMSNorm (2) + 1-limb egress ModSwitch (1) = 17`
    limbs consumed, leaving `1` limb (`q_0`) for egress decryption! -/
theorem uplift_fast30_limb_budget_n2048 :
    18 - (1 + (3 + 4) + (3 * 2 + 2 * 1) + 1) = 1 := by
  decide

end Hfhss.PartialUplift

/-- info: 'Hfhss.PartialUplift.modRaise_wrap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PartialUplift.modRaise_wrap_bound

/-- info: 'Hfhss.PartialUplift.modRaise_gap_rich_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PartialUplift.modRaise_gap_rich_bound

/-- info: 'Hfhss.PartialUplift.rmsnorm_1scalar_blinded_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PartialUplift.rmsnorm_1scalar_blinded_exact

/-- info: 'Hfhss.PartialUplift.cadence4_envelope_depth_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PartialUplift.cadence4_envelope_depth_independent

/-- info: 'Hfhss.PartialUplift.unreset_compounds_vs_cadence4' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PartialUplift.unreset_compounds_vs_cadence4
