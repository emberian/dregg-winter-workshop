import Hfhss.Tactics
import Dsig.Tactics.StdAxioms

/-!
# Celeritas Compressed-Shoup NTT & Argand Directed $s$-$t$ Min-Cut Relinearization

Machine-checked Lean 4 proofs for `hfhss/crates/dark-pouw/src/celeritas_ntt.rs` and
`hfhss/crates/dark-pouw/shaders/fhe/celeritas_ntt32.comp`:

1. **Celeritas Compressed Shoup Twiddle Recovery (`arXiv:2612.06132` §5.2):**
   - `celeritas_compressed_shoup_exact`: for any word width `W`, odd modulus `q < 2^W`, and nonzero
     twiddle `0 < w < q`, storing only the Shoup quotient `w' = (w * 2^W) / q` uniquely recovers
     `w = (w' * q) / 2^W + 1`, halving global twiddle table storage and traffic.
   - `celeritas_shoup_mul_lazy_correct`: the Harvey Shoup lazy product `x * w - ((x * w') / 2^W) * q`
     never underflows, stays strictly below `2 * q`, and is exact modulo `q` for all `x < 2^W`.
   - `celeritas_parity_twiddle_factor`: bit-reversed negacyclic NTT indices satisfy
     `bitRev (k + 1) (2 * m + 1) = bitRev (k + 1) (2 * m) + 2^k`, so
     `psi ^ bitRev(2m + 1) ≡ psi ^ bitRev(2m) * psi ^ (n/2) (mod q)`, justifying the 75%
     parity-factored Compressed Shoup table cut.
   - Negative teeth `tooth_compressed_shoup_zero_fails` and `tooth_compressed_shoup_even_modulus_fails`
     demonstrating that `0 < w` and `q % 2 = 1` are non-vacuous necessities.

2. **Argand Directed $s$-$t$ Min-Cut Deferred Relinearization (`ePrint 2026/3271` §4.3):**
   - `deferred_relinearize_eval_eq`: evaluating a linear projection `L` directly on 3-component
     `(d_0, d_1, d_2)` tensor products followed by a single cut-point relinearization equals eager
     relinearization + `L` modulo the explicit relinearization noise budget
     `|phase_deferred - phase_eager| ≤ B_def + wL1 * B_relin`, and is exact when the noise terms
     agree.
   - `mincut_relinearize_restores_degree1`: every finite-capacity $s$-$t$ cut in Argand's directed
     capacity network separating degree-`2` multiplication producers from degree-`1`-requiring
     consumers and outputs guarantees:
     (a) every multiplication gate receives degree-`1` (`c = 2`) inputs,
     (b) every DAG node maintains bounded ciphertext degree `≤ 2` (`c ≤ 3`),
     (c) every graph output port is restored to degree `1` (`c = 2`), and
     (d) every placed relinearization honors the final-level precision guard `depth v < lMax`.
   - Negative tooth `tooth_uncut_mul_chain_exceeds_degree2`: removing the cut between two chained
     multiplications overflows degree `2`.
-/

namespace Hfhss.CeleritasAndArgandMinCut

set_option autoImplicit false

/-! ## 1. Celeritas Compressed Shoup & Parity-Factored Twiddle Reconstruction -/

/-- `W`-bit Shoup quotient `w' = floor(w * 2^W / q)`. -/
def shoupQuot (W q w : Nat) : Nat :=
  (w * 2 ^ W) / q

/-- Celeritas in-register twiddle reconstruction `floor(w' * q / 2^W) + 1`. -/
def recoverTwiddle (W q w' : Nat) : Nat :=
  (w' * q) / 2 ^ W + 1

private theorem odd_dvd_of_dvd_mul_two {q a : Nat} (hq_odd : q % 2 = 1) (hdvd : q ∣ a * 2) :
    q ∣ a := by
  rcases hdvd with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have h1 : (a * 2) % 2 = 0 := by omega
    have h2 : (q * k) % 2 = ((q % 2) * (k % 2)) % 2 := Nat.mul_mod q k 2
    rw [hk] at h1
    rw [hq_odd, Nat.one_mul, Nat.mod_mod] at h2
    omega
  refine ⟨k / 2, ?_⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have hmul : a * 2 = (q * (k / 2)) * 2 := by
    calc
      a * 2 = q * k := hk
      _ = q * (2 * (k / 2)) := by rw [← hk2]
      _ = (q * (k / 2)) * 2 := by grind
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul

private theorem odd_not_dvd_mul_pow2 {q w : Nat} (hq_odd : q % 2 = 1)
    (hw_pos : 0 < w) (hw_lt : w < q) :
    ∀ W : Nat, ¬ (q ∣ w * 2 ^ W) := by
  intro W
  induction W with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    intro hdvd
    have hle := Nat.le_of_dvd hw_pos hdvd
    omega
  | succ k ih =>
    intro hdvd
    have hrew : w * 2 ^ (k + 1) = (w * 2 ^ k) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hrew] at hdvd
    exact ih (odd_dvd_of_dvd_mul_two hq_odd hdvd)

/-- **Celeritas Compressed Shoup Exact Recovery (`arXiv:2612.06132` §5.2):**
For any word width `W`, odd modulus `q < 2^W`, and nonzero twiddle `0 < w < q`, reconstructing
`w` from its Shoup quotient `w' = floor(w * 2^W / q)` via `floor(w' * q / 2^W) + 1` is exact. -/
theorem celeritas_compressed_shoup_exact (W q w : Nat)
    (hq_odd : q % 2 = 1) (hq_lt : q < 2 ^ W)
    (hw_pos : 0 < w) (hw_lt : w < q) :
    recoverTwiddle W q (shoupQuot W q w) = w := by
  unfold recoverTwiddle shoupQuot
  have hpow_pos : 0 < 2 ^ W := Nat.two_pow_pos W
  have hndvd : ¬ (q ∣ w * 2 ^ W) := odd_not_dvd_mul_pow2 hq_odd hw_pos hw_lt W
  have hr_pos : 0 < (w * 2 ^ W) % q := by
    rcases Nat.eq_zero_or_pos ((w * 2 ^ W) % q) with hz | hpos
    · exact absurd (Nat.dvd_of_mod_eq_zero hz) hndvd
    · exact hpos
  have hq_pos : 0 < q := by omega
  have hr_lt_q : (w * 2 ^ W) % q < q := Nat.mod_lt _ hq_pos
  have hdm : q * ((w * 2 ^ W) / q) + (w * 2 ^ W) % q = w * 2 ^ W :=
    Nat.div_add_mod (w * 2 ^ W) q
  have hprod : ((w * 2 ^ W) / q) * q = (w - 1) * 2 ^ W + (2 ^ W - (w * 2 ^ W) % q) := by
    have hmul : w * 2 ^ W = (w - 1) * 2 ^ W + 2 ^ W := by
      calc
        w * 2 ^ W = ((w - 1) + 1) * 2 ^ W := by rw [Nat.sub_add_cancel hw_pos]
        _ = (w - 1) * 2 ^ W + 2 ^ W := by rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm] at hdm
    omega
  rw [hprod, Nat.mul_comm (w - 1) (2 ^ W)]
  have hrem_lt : 2 ^ W - (w * 2 ^ W) % q < 2 ^ W := by omega
  rw [Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hrem_lt]
  omega

/-- 32-bit C127 RNS instantiation (`p < 2^30 < 2^32`). -/
theorem celeritas_compressed_shoup_exact_32 (q w : Nat)
    (hq_odd : q % 2 = 1) (hq_lt : q < 2 ^ 32)
    (hw_pos : 0 < w) (hw_lt : w < q) :
    recoverTwiddle 32 q (shoupQuot 32 q w) = w :=
  celeritas_compressed_shoup_exact 32 q w hq_odd hq_lt hw_pos hw_lt

/-- 64-bit C127 RNS instantiation (`p < 2^55 < 2^64`). -/
theorem celeritas_compressed_shoup_exact_64 (q w : Nat)
    (hq_odd : q % 2 = 1) (hq_lt : q < 2 ^ 64)
    (hw_pos : 0 < w) (hw_lt : w < q) :
    recoverTwiddle 64 q (shoupQuot 64 q w) = w :=
  celeritas_compressed_shoup_exact 64 q w hq_odd hq_lt hw_pos hw_lt

/-- **`#tooth` Zero twiddle fails Compressed Shoup recovery:** `w = 0` yields `w' = 0`, whose
reconstruction returns `1 ≠ 0` (proving `0 < w` is non-vacuous). -/
theorem tooth_compressed_shoup_zero_fails :
    recoverTwiddle 32 1072896001 (shoupQuot 32 1072896001 0) ≠ 0 := by
  decide

/-- **`#tooth` Even modulus fails Compressed Shoup recovery:** for `q = 2, w = 1, W = 32`, `q ∣ 2^32`
so `w' * q / 2^32 + 1 = 2 ≠ 1` (proving `q % 2 = 1` is non-vacuous). -/
theorem tooth_compressed_shoup_even_modulus_fails :
    recoverTwiddle 32 2 (shoupQuot 32 2 1) ≠ 1 := by
  decide

/-- **Harvey-Shoup Lazy Multiplication Correctness (paired with Celeritas recovery):**
For `w' = shoupQuot W q w` and any `x < 2^W`, let `qEst = (x * w') / 2^W`. Then:
1. `qEst * q ≤ x * w` (no unsigned underflow),
2. `x * w - qEst * q < 2 * q` (output stays in Harvey's lazy range `[0, 2q)`), and
3. `(x * w - qEst * q) % q = (x * w) % q` (exact residue modulo `q`). -/
theorem celeritas_shoup_mul_lazy_correct (W q w x : Nat)
    (hq_pos : 0 < q) (hx_lt : x < 2 ^ W) :
    let w' := shoupQuot W q w
    let qEst := (x * w') / 2 ^ W
    qEst * q ≤ x * w ∧
    x * w - qEst * q < 2 * q ∧
    (x * w - qEst * q) % q = (x * w) % q := by
  intro w' qEst
  have hpow_pos : 0 < 2 ^ W := Nat.two_pow_pos W
  have hw'_le : w' * q ≤ w * 2 ^ W := Nat.div_mul_le_self (w * 2 ^ W) q
  have hqEst_le : qEst * 2 ^ W ≤ x * w' := Nat.div_mul_le_self (x * w') (2 ^ W)
  have hle_scaled : (qEst * q) * 2 ^ W ≤ (x * w) * 2 ^ W := by
    calc
      (qEst * q) * 2 ^ W = (qEst * 2 ^ W) * q := by rw [Nat.mul_right_comm]
      _ ≤ (x * w') * q := Nat.mul_le_mul_right q hqEst_le
      _ = x * (w' * q) := Nat.mul_assoc x w' q
      _ ≤ x * (w * 2 ^ W) := Nat.mul_le_mul_left x hw'_le
      _ = (x * w) * 2 ^ W := (Nat.mul_assoc x w (2 ^ W)).symm
  have hle : qEst * q ≤ x * w := Nat.le_of_mul_le_mul_right hle_scaled hpow_pos
  have hw'_gt : w * 2 ^ W < (w' + 1) * q := by
    have h1 := Nat.div_add_mod (w * 2 ^ W) q
    have h2 := Nat.mod_lt (w * 2 ^ W) hq_pos
    rw [Nat.add_mul, Nat.one_mul]
    change q * w' + (w * 2 ^ W) % q = w * 2 ^ W at h1
    rw [Nat.mul_comm] at h1
    omega
  have hqEst_gt : x * w' < (qEst + 1) * 2 ^ W := by
    have h1 := Nat.div_add_mod (x * w') (2 ^ W)
    have h2 := Nat.mod_lt (x * w') hpow_pos
    rw [Nat.add_mul, Nat.one_mul]
    change 2 ^ W * qEst + (x * w') % 2 ^ W = x * w' at h1
    rw [Nat.mul_comm] at h1
    omega
  have hlt_scaled : (x * w) * 2 ^ W < ((qEst + 2) * q) * 2 ^ W := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Nat.zero_mul]
      have hpos1 : 0 < (qEst + 2) * q := Nat.mul_pos (Nat.succ_pos _) hq_pos
      exact Nat.mul_pos hpos1 hpow_pos
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      have h1 : x * (w * 2 ^ W) < x * ((w' + 1) * q) := Nat.mul_lt_mul_of_pos_left hw'_gt hx_pos
      have h2 : x * ((w' + 1) * q) = (x * w') * q + x * q := by grind
      have h3 : (x * w') * q < ((qEst + 1) * 2 ^ W) * q := Nat.mul_lt_mul_of_pos_right hqEst_gt hq_pos
      have h4 : x * q < (2 ^ W) * q := Nat.mul_lt_mul_of_pos_right hx_lt hq_pos
      have h5 : ((qEst + 1) * 2 ^ W) * q + (2 ^ W) * q = ((qEst + 2) * q) * 2 ^ W := by grind
      rw [Nat.mul_assoc]
      omega
  have hlt : x * w < (qEst + 2) * q := Nat.lt_of_mul_lt_mul_right hlt_scaled
  have hbound : x * w - qEst * q < 2 * q := by
    rw [Nat.add_mul] at hlt
    omega
  have hmod : (x * w - qEst * q) % q = (x * w) % q := by
    have hsum : (x * w - qEst * q) + qEst * q = x * w := Nat.sub_add_cancel hle
    calc
      (x * w - qEst * q) % q = ((x * w - qEst * q) + qEst * q) % q :=
        (Nat.add_mul_mod_self_right (x * w - qEst * q) qEst q).symm
      _ = (x * w) % q := by rw [hsum]
  exact ⟨hle, hbound, hmod⟩

/-- `k`-bit reversal of `x`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRev k (x / 2)

/-- **Parity Bit-Reversal Decomposition:** `bitRev (k+1) (2m+1) = bitRev (k+1) (2m) + 2^k`. -/
theorem bitRev_odd_eq_even_add_half (k m : Nat) :
    bitRev (k + 1) (2 * m + 1) = bitRev (k + 1) (2 * m) + 2 ^ k := by
  simp only [bitRev]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m) % 2 = 0 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m) / 2 = m := by omega
  rw [h1, h2, h3, h4]
  omega

/-- **Celeritas 75% Parity-Factored Twiddle Identity:**
In bit-reversed negacyclic NTT layout (`n = 2^(k+1)`), every odd-indexed twiddle equals the
adjacent even-indexed twiddle times the single constant 4th root `psi ^ (n / 2) mod q`. -/
theorem celeritas_parity_twiddle_factor (k m psi q : Nat) :
    psi ^ bitRev (k + 1) (2 * m + 1) % q =
      (psi ^ bitRev (k + 1) (2 * m) * psi ^ (2 ^ k)) % q := by
  rw [bitRev_odd_eq_even_add_half k m, Nat.pow_add]

/-! ## 2. Argand 3-Component Deferred Relinearization (`deferred_relinearize_eval_eq`) -/

/-- Standard 2-component (`degree 1`) RLWE/CKKS ciphertext `(c0, c1)` with phase `c0 + c1 * s`. -/
structure Ct2 where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

/-- Post-multiplication 3-component (`degree 2`) ciphertext `(d0, d1, d2)` with phase `d0 + d1 * s + d2 * s^2`. -/
structure Ct3 where
  d0 : Int
  d1 : Int
  d2 : Int
  deriving DecidableEq, Repr

def Ct2.phase (s : Int) (ct : Ct2) : Int :=
  ct.c0 + ct.c1 * s

def Ct3.phase (s : Int) (ct : Ct3) : Int :=
  ct.d0 + ct.d1 * s + ct.d2 * (s * s)

/-- Unrelinearized tensor product `u ⊗ v` yielding a 3-component ciphertext. -/
def tensorMul (u v : Ct2) : Ct3 :=
  ⟨u.c0 * v.c0, u.c0 * v.c1 + u.c1 * v.c0, u.c1 * v.c1⟩

theorem phase_tensorMul (s : Int) (u v : Ct2) :
    (tensorMul u v).phase s = u.phase s * v.phase s := by
  unfold tensorMul Ct3.phase Ct2.phase
  grind

/-- Apply key-switching output `(ks0, ks1)` to collapse `d2 * s^2` back into a 2-component ciphertext. -/
def applyRelin (ct : Ct3) (ks0 ks1 : Int) : Ct2 :=
  ⟨ct.d0 + ks0, ct.d1 + ks1⟩

theorem phase_applyRelin (s ks0 ks1 err : Int) (ct : Ct3)
    (hks : ks0 + ks1 * s = ct.d2 * (s * s) + err) :
    (applyRelin ct ks0 ks1).phase s = ct.phase s + err := by
  unfold applyRelin Ct2.phase Ct3.phase
  grind

/-- Linear combination of 2-component ciphertexts. -/
def linComb2 : List (Int × Ct2) → Ct2
  | [] => ⟨0, 0⟩
  | (w, ct) :: rest =>
      let r := linComb2 rest
      ⟨w * ct.c0 + r.c0, w * ct.c1 + r.c1⟩

/-- Linear combination of 3-component ciphertexts (`0` relinearizations). -/
def linComb3 : List (Int × Ct3) → Ct3
  | [] => ⟨0, 0, 0⟩
  | (w, ct) :: rest =>
      let r := linComb3 rest
      ⟨w * ct.d0 + r.d0, w * ct.d1 + r.d1, w * ct.d2 + r.d2⟩

theorem phase_linComb2 (s : Int) : ∀ (ts : List (Int × Ct2)),
    (linComb2 ts).phase s = (ts.map fun p => p.1 * p.2.phase s).sum
  | [] => by simp [linComb2, Ct2.phase]
  | (w, ct) :: rest => by
      have ih := phase_linComb2 s rest
      simp only [linComb2, List.map_cons, List.sum_cons]
      unfold Ct2.phase at ih ⊢
      grind

theorem phase_linComb3 (s : Int) : ∀ (ts : List (Int × Ct3)),
    (linComb3 ts).phase s = (ts.map fun p => p.1 * p.2.phase s).sum
  | [] => by simp [linComb3, Ct3.phase]
  | (w, ct) :: rest => by
      have ih := phase_linComb3 s rest
      simp only [linComb3, List.map_cons, List.sum_cons]
      unfold Ct3.phase at ih ⊢
      grind

/-- One weighted multiplication term together with its eager key-switch output and error. -/
structure MulTerm where
  weight : Int
  lhs : Ct2
  rhs : Ct2
  eagerKs0 : Int
  eagerKs1 : Int
  eagerErr : Int

/-- `L1` norm of the integer linear combination weights. -/
def termWL1 : List MulTerm → Nat
  | [] => 0
  | t :: rest => t.weight.natAbs + termWL1 rest

private theorem eager_sum_decomp (s : Int) :
    ∀ (items : List MulTerm),
      (∀ t ∈ items, t.eagerKs0 + t.eagerKs1 * s = (tensorMul t.lhs t.rhs).d2 * (s * s) + t.eagerErr) →
      (linComb2 (items.map fun t : MulTerm => (t.weight, applyRelin (tensorMul t.lhs t.rhs) t.eagerKs0 t.eagerKs1))).phase s =
        (items.map fun t : MulTerm => t.weight * (t.lhs.phase s * t.rhs.phase s)).sum +
        (items.map fun t : MulTerm => t.weight * t.eagerErr).sum
  | [], _ => by simp [linComb2, Ct2.phase]
  | t :: rest, hks => by
      have h0 := hks t List.mem_cons_self
      have hrest := eager_sum_decomp s rest (fun x hx => hks x (List.mem_cons_of_mem _ hx))
      have hp : (applyRelin (tensorMul t.lhs t.rhs) t.eagerKs0 t.eagerKs1).phase s =
          t.lhs.phase s * t.rhs.phase s + t.eagerErr := by
        rw [phase_applyRelin s t.eagerKs0 t.eagerKs1 t.eagerErr (tensorMul t.lhs t.rhs) h0, phase_tensorMul]
      have hhead : (linComb2 ((t.weight, applyRelin (tensorMul t.lhs t.rhs) t.eagerKs0 t.eagerKs1) ::
          rest.map fun x : MulTerm => (x.weight, applyRelin (tensorMul x.lhs x.rhs) x.eagerKs0 x.eagerKs1))).phase s =
          t.weight * (applyRelin (tensorMul t.lhs t.rhs) t.eagerKs0 t.eagerKs1).phase s +
          (linComb2 (rest.map fun x : MulTerm => (x.weight, applyRelin (tensorMul x.lhs x.rhs) x.eagerKs0 x.eagerKs1))).phase s := by
        simp only [linComb2, Ct2.phase]
        grind
      rw [List.map_cons, hhead, hp, hrest]
      simp only [List.map_cons, List.sum_cons]
      grind

private theorem weighted_err_bound (B : Nat) :
    ∀ (items : List MulTerm),
      (∀ t ∈ items, t.eagerErr.natAbs ≤ B) →
      ((items.map fun t : MulTerm => t.weight * t.eagerErr).sum).natAbs ≤ termWL1 items * B
  | [], _ => by simp [termWL1]
  | t :: rest, hb => by
      have h0 := hb t List.mem_cons_self
      have ih := weighted_err_bound B rest (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, termWL1]
      have hm : (t.weight * t.eagerErr).natAbs ≤ t.weight.natAbs * B := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ h0
      have htri := Int.natAbs_add_le (t.weight * t.eagerErr) ((rest.map fun x : MulTerm => x.weight * x.eagerErr).sum)
      rw [Nat.add_mul]
      omega

/-- **`deferred_relinearize_eval_eq` (Argand Deferred 3-Component Linear Evaluation Soundness):**
Evaluating a linear combination `L` directly on 3-component tensor products `tensorMul u_i v_i`
followed by ONE cut-point relinearization `(defKs0, defKs1)` produces the exact same ideal product
sum as eager relinearization + `L`, differing only by the bounded relinearization noise difference
`|phase_deferred - phase_eager| ≤ B_def + termWL1(items) * B_relin`. -/
theorem deferred_relinearize_eval_eq (s defKs0 defKs1 defErr : Int) (B_def B_relin : Nat)
    (items : List MulTerm)
    (hEagerKs : ∀ t ∈ items, t.eagerKs0 + t.eagerKs1 * s = (tensorMul t.lhs t.rhs).d2 * (s * s) + t.eagerErr)
    (hEagerErr : ∀ t ∈ items, t.eagerErr.natAbs ≤ B_relin)
    (hDefKs : defKs0 + defKs1 * s =
      (linComb3 (items.map fun t : MulTerm => (t.weight, tensorMul t.lhs t.rhs))).d2 * (s * s) + defErr)
    (hDefErr : defErr.natAbs ≤ B_def) :
    let deferred := applyRelin (linComb3 (items.map fun t : MulTerm => (t.weight, tensorMul t.lhs t.rhs))) defKs0 defKs1
    let eager := linComb2 (items.map fun t : MulTerm => (t.weight, applyRelin (tensorMul t.lhs t.rhs) t.eagerKs0 t.eagerKs1))
    let ideal := (items.map fun t : MulTerm => t.weight * (t.lhs.phase s * t.rhs.phase s)).sum
    deferred.phase s = ideal + defErr ∧
    eager.phase s = ideal + (items.map fun t : MulTerm => t.weight * t.eagerErr).sum ∧
    (deferred.phase s - eager.phase s).natAbs ≤ B_def + termWL1 items * B_relin := by
  intro deferred eager ideal
  have hdef : deferred.phase s = ideal + defErr := by
    unfold deferred ideal
    rw [phase_applyRelin s defKs0 defKs1 defErr _ hDefKs, phase_linComb3]
    have hmap : ((items.map fun t : MulTerm => (t.weight, tensorMul t.lhs t.rhs)).map fun p => p.1 * p.2.phase s) =
        items.map fun t : MulTerm => t.weight * (t.lhs.phase s * t.rhs.phase s) := by
      rw [List.map_map]
      congr 1
      funext t
      simp only [Function.comp_apply, phase_tensorMul]
    rw [hmap]
  have heag : eager.phase s = ideal + (items.map fun t : MulTerm => t.weight * t.eagerErr).sum :=
    eager_sum_decomp s items hEagerKs
  have hwe := weighted_err_bound B_relin items hEagerErr
  have hdiff : deferred.phase s - eager.phase s =
      defErr + -((items.map fun t : MulTerm => t.weight * t.eagerErr).sum) := by
    rw [hdef, heag]
    grind
  have hbound : (deferred.phase s - eager.phase s).natAbs ≤ B_def + termWL1 items * B_relin := by
    rw [hdiff]
    have htri := Int.natAbs_add_le defErr (-((items.map fun t : MulTerm => t.weight * t.eagerErr).sum))
    rw [Int.natAbs_neg] at htri
    omega
  exact ⟨hdef, heag, hbound⟩

/-! ## 3. Argand Directed $s$-$t$ Min-Cut Degree & Final-Level Guard (`mincut_relinearize_restores_degree1`) -/

/-- Node operation in a topologically ordered C127 algebraic DAG. -/
inductive DagOp where
  | input
  | lin (srcs : List Nat)
  | mul (a b : Nat)
  deriving DecidableEq, Repr

/-- A topologically ordered algebraic DAG over nodes `0 ..< size`. -/
structure AlgDag where
  size : Nat
  op : Nat → DagOp
  depth : Nat → Nat
  outputs : List Nat
  topo_lin : ∀ v srcs u, v < size → op v = .lin srcs → u ∈ srcs → u < v
  topo_mul : ∀ v a b, v < size → op v = .mul a b → a < v ∧ b < v
  outputs_lt : ∀ v, v ∈ outputs → v < size

/-- A finite-capacity $s$-$t$ cut `(inS, inSY)` in Argand's directed capacity network (Algorithm 1):
- `inS v = true`: node `v` executes in 3-component (`c = 3`) mode (`v ∈ V_s`).
- `inSY v = false`: downstream `V_t` consumers receive a degree-`1` (`c = 2`) ciphertext.
- A shared relinearization `Relin(v)` is inserted precisely at cut edges `inS v = true ∧ inSY v = false`.
Every infinite-capacity edge of Algorithm 1 becomes a hard implication below. -/
structure ValidArgandCut (dag : AlgDag) (lMax : Nat) where
  inS : Nat → Bool
  inSY : Nat → Bool
  /-- `v_s → v` (cap `∞`) for every multiplication producer. -/
  mul_in_S : ∀ v a b, v < dag.size → dag.op v = .mul a b → inS v = true
  /-- Final-level precision guard: `v → y_v` has cap `∞` when `depth v ≥ lMax`. -/
  final_level_guard : ∀ v, v < dag.size → lMax ≤ dag.depth v → inS v = true → inSY v = true
  /-- `y_v → v_t` (cap `∞`) for every graph output port. -/
  output_in_T : ∀ v, v ∈ dag.outputs → inSY v = false
  /-- `y_a → v_t` and `y_b → v_t` (cap `∞`) for every multiplication input (`V_req2`). -/
  mul_inputs_in_T : ∀ v a b, v < dag.size → dag.op v = .mul a b → inSY a = false ∧ inSY b = false
  /-- `y_u → v` (cap `∞`) for every linear consumer `v` reading `u`. -/
  lin_prop : ∀ v srcs u, v < dag.size → dag.op v = .lin srcs → u ∈ srcs → inSY u = true → inS v = true

/-- True iff the $s$-$t$ cut inserts a shared `Relin(v)` node at `v`. -/
def ValidArgandCut.relinAt {dag : AlgDag} {lMax : Nat} (cut : ValidArgandCut dag lMax) (v : Nat) : Bool :=
  cut.inS v && !cut.inSY v

/-- Maximum of a list of natural numbers (floor `1`, since every ciphertext has degree `≥ 1`). -/
def maxDegList : List Nat → Nat
  | [] => 1
  | x :: xs => Nat.max x (maxDegList xs)

private theorem maxDegList_le {k : Nat} (hk : 1 ≤ k) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x ≤ k) → maxDegList xs ≤ k
  | [], _ => hk
  | x :: xs, hall => by
      simp only [maxDegList]
      have hx := hall x List.mem_cons_self
      have hxs := maxDegList_le hk xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact Nat.max_le.mpr ⟨hx, hxs⟩

private theorem maxDegList_eq_one :
    ∀ (xs : List Nat), (∀ x ∈ xs, x = 1) → maxDegList xs = 1
  | [], _ => rfl
  | x :: xs, hall => by
      simp only [maxDegList]
      have hx := hall x List.mem_cons_self
      have hxs := maxDegList_eq_one xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      rw [hx, hxs]
      rfl

/-- Unscheduled raw degree evaluator for negative-tooth comparison. -/
def evalRawDeg (dag : AlgDag) (relin : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, v =>
      let delivered := fun u => if relin u then 1 else evalRawDeg dag relin fuel u
      match dag.op v with
      | .input => 1
      | .lin srcs => maxDegList (srcs.map fun u => evalRawDeg dag relin fuel u)
      | .mul a b => delivered a + delivered b

/-- Schedule-exact evaluation degree: a linear node `v` on `V_t` (`inS v = false`) reads every
input via the `V_t` port (`delivered`), while a linear node on `V_s` reads raw outputs; every
`mul` gate reads via the `V_t` port (`delivered`). -/
def scheduledRawDeg (dag : AlgDag) {lMax : Nat} (cut : ValidArgandCut dag lMax) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, v =>
      let delivered := fun u => if cut.relinAt u then 1 else scheduledRawDeg dag cut fuel u
      match dag.op v with
      | .input => 1
      | .lin srcs =>
          if cut.inS v then
            maxDegList (srcs.map fun u => scheduledRawDeg dag cut fuel u)
          else
            maxDegList (srcs.map fun u => delivered u)
      | .mul a b => delivered a + delivered b

/-- Degree delivered to `V_t` consumers (`mul` gates, `V_t` linear nodes, and output ports). -/
def scheduledDeliveredDeg (dag : AlgDag) {lMax : Nat} (cut : ValidArgandCut dag lMax) (v : Nat) : Nat :=
  if cut.relinAt v then 1 else scheduledRawDeg dag cut (v + 1) v

private theorem scheduledRawDeg_fuel_indep (dag : AlgDag) {lMax : Nat} (cut : ValidArgandCut dag lMax) :
    ∀ (f1 f2 v : Nat), v < dag.size → v < f1 → v < f2 →
      scheduledRawDeg dag cut f1 v = scheduledRawDeg dag cut f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h; omega
  | succ k1 ih =>
      intro f2 v hv h1 h2
      cases f2 with
      | zero => omega
      | succ k2 =>
          simp only [scheduledRawDeg]
          cases hop : dag.op v with
          | input => rfl
          | mul a b =>
              have ⟨ha, hb⟩ := dag.topo_mul v a b hv hop
              have ea := ih k2 a (by omega) (by omega) (by omega)
              have eb := ih k2 b (by omega) (by omega) (by omega)
              simp only [ea, eb]
          | lin srcs =>
              have hmap1 : srcs.map (fun u => scheduledRawDeg dag cut k1 u) =
                  srcs.map (fun u => scheduledRawDeg dag cut k2 u) := by
                apply List.map_congr_left
                intro u hu
                have huv := dag.topo_lin v srcs u hv hop hu
                exact ih k2 u (by omega) (by omega) (by omega)
              have hmap2 : srcs.map (fun u => if cut.relinAt u = true then 1 else scheduledRawDeg dag cut k1 u) =
                  srcs.map (fun u => if cut.relinAt u = true then 1 else scheduledRawDeg dag cut k2 u) := by
                apply List.map_congr_left
                intro u hu
                have huv := dag.topo_lin v srcs u hv hop hu
                rw [ih k2 u (by omega) (by omega) (by omega)]
              cases cut.inS v <;> simp [hmap1, hmap2]

private theorem scheduledRawDeg_invariants_prefix (dag : AlgDag) {lMax : Nat} (cut : ValidArgandCut dag lMax) :
    ∀ (bound v : Nat), v < bound → v < dag.size →
      scheduledRawDeg dag cut (v + 1) v ≤ 2 ∧
      (cut.inS v = false → scheduledRawDeg dag cut (v + 1) v = 1) ∧
      (cut.inSY v = false → scheduledDeliveredDeg dag cut v = 1) := by
  intro bound
  induction bound with
  | zero => intro v hlt; omega
  | succ b ih =>
      intro v hvb hv
      have hraw_and_inS :
          scheduledRawDeg dag cut (v + 1) v ≤ 2 ∧
          (cut.inS v = false → scheduledRawDeg dag cut (v + 1) v = 1) := by
        simp only [scheduledRawDeg]
        cases hop : dag.op v with
        | input => dsimp only; exact ⟨by omega, fun _ => rfl⟩
        | mul a c =>
            dsimp only
            have ⟨ha, hc⟩ := dag.topo_mul v a c hv hop
            have ⟨ha_inT, hc_inT⟩ := cut.mul_inputs_in_T v a c hv hop
            have hmulS := cut.mul_in_S v a c hv hop
            have iha := (ih a (by omega) (by omega)).2.2 ha_inT
            have ihc := (ih c (by omega) (by omega)).2.2 hc_inT
            have hda : (if cut.relinAt a = true then 1 else scheduledRawDeg dag cut v a) = 1 := by
              unfold scheduledDeliveredDeg at iha
              rw [scheduledRawDeg_fuel_indep dag cut v (a + 1) a (by omega) ha (by omega)]
              exact iha
            have hdc : (if cut.relinAt c = true then 1 else scheduledRawDeg dag cut v c) = 1 := by
              unfold scheduledDeliveredDeg at ihc
              rw [scheduledRawDeg_fuel_indep dag cut v (c + 1) c (by omega) hc (by omega)]
              exact ihc
            rw [hda, hdc]
            refine ⟨by omega, fun hf => ?_⟩
            rw [hmulS] at hf
            cases hf
        | lin srcs =>
            dsimp only
            cases hs : cut.inS v with
            | true =>
                simp only [↓reduceIte]
                refine ⟨?_, fun hf => by cases hf⟩
                apply maxDegList_le (by omega)
                intro d hd
                rcases List.mem_map.1 hd with ⟨u, hu, rfl⟩
                have huv := dag.topo_lin v srcs u hv hop hu
                rw [scheduledRawDeg_fuel_indep dag cut v (u + 1) u (by omega) huv (by omega)]
                exact (ih u (by omega) (by omega)).1
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have heq1 : maxDegList (srcs.map fun u => if cut.relinAt u = true then 1 else scheduledRawDeg dag cut v u) = 1 := by
                  apply maxDegList_eq_one
                  intro d hd
                  rcases List.mem_map.1 hd with ⟨u, hu, rfl⟩
                  have huv := dag.topo_lin v srcs u hv hop hu
                  have huT : cut.inSY u = false := by
                    cases hsy : cut.inSY u with
                    | false => rfl
                    | true =>
                        have := cut.lin_prop v srcs u hv hop hu hsy
                        rw [hs] at this
                        cases this
                  have ihu := (ih u (by omega) (by omega)).2.2 huT
                  unfold scheduledDeliveredDeg at ihu
                  rw [scheduledRawDeg_fuel_indep dag cut v (u + 1) u (by omega) huv (by omega)]
                  exact ihu
                rw [heq1]
                exact ⟨by omega, fun _ => rfl⟩
      refine ⟨hraw_and_inS.1, hraw_and_inS.2, fun hsy => ?_⟩
      unfold scheduledDeliveredDeg ValidArgandCut.relinAt
      cases hs : cut.inS v with
      | true => simp [hsy]
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hraw_and_inS.2 hs

private theorem scheduledRawDeg_invariants (dag : AlgDag) {lMax : Nat} (cut : ValidArgandCut dag lMax)
    (v : Nat) (hv : v < dag.size) :
    scheduledRawDeg dag cut (v + 1) v ≤ 2 ∧
    (cut.inS v = false → scheduledRawDeg dag cut (v + 1) v = 1) ∧
    (cut.inSY v = false → scheduledDeliveredDeg dag cut v = 1) :=
  scheduledRawDeg_invariants_prefix dag cut dag.size v hv hv

/-- **`mincut_relinearize_restores_degree1` (Argand Directed $s$-$t$ Min-Cut Soundness Theorem):**
For any finite-capacity $s$-$t$ cut `cut` in Argand's relinearization network with budget `lMax`:
1. Every DAG node `v < dag.size` stays at bounded ciphertext degree `≤ 2` (`c ≤ 3`),
2. Every multiplication gate `mul a b` receives both inputs at exact degree `1` (`c = 2`),
3. Every graph output port `v ∈ dag.outputs` is restored to exact degree `1` (`c = 2`), and
4. Every placed relinearization satisfies the final-level precision guard `dag.depth v < lMax`. -/
theorem mincut_relinearize_restores_degree1 (dag : AlgDag) (lMax : Nat)
    (cut : ValidArgandCut dag lMax) :
    (∀ v, v < dag.size → scheduledRawDeg dag cut (v + 1) v ≤ 2) ∧
    (∀ v a b, v < dag.size → dag.op v = .mul a b →
      scheduledDeliveredDeg dag cut a = 1 ∧ scheduledDeliveredDeg dag cut b = 1) ∧
    (∀ v, v ∈ dag.outputs → scheduledDeliveredDeg dag cut v = 1) ∧
    (∀ v, v < dag.size → cut.relinAt v = true → dag.depth v < lMax) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (scheduledRawDeg_invariants dag cut v hv).1
  · intro v a b hv hop
    have ⟨ha, hb⟩ := dag.topo_mul v a b hv hop
    have ⟨haT, hbT⟩ := cut.mul_inputs_in_T v a b hv hop
    exact ⟨(scheduledRawDeg_invariants dag cut a (by omega)).2.2 haT,
           (scheduledRawDeg_invariants dag cut b (by omega)).2.2 hbT⟩
  · intro v hv
    have hlt := dag.outputs_lt v hv
    exact (scheduledRawDeg_invariants dag cut v hlt).2.2 (cut.output_in_T v hv)
  · intro v hv hrel
    unfold ValidArgandCut.relinAt at hrel
    have ⟨hs, hsy⟩ : cut.inS v = true ∧ cut.inSY v = false := by
      cases h1 : cut.inS v <;> cases h2 : cut.inSY v <;> simp_all
    rcases Nat.lt_or_ge (dag.depth v) lMax with hlt | hle
    · exact hlt
    · have hmust := cut.final_level_guard v hv hle hs
      rw [hsy] at hmust
      cases hmust

/-- Concrete 3-node chained-multiplication DAG (`0: input`, `1: mul 0 0`, `2: mul 1 0`). -/
def chainedMulDag : AlgDag where
  size := 3
  op := fun v => if v = 0 then .input else if v = 1 then .mul 0 0 else .mul 1 0
  depth := fun v => v
  outputs := [2]
  topo_lin := by
    intro v srcs u hv hop
    by_cases h0 : v = 0
    · simp [h0] at hop
    · by_cases h1 : v = 1
      · simp [h1] at hop
      · simp [h0, h1] at hop
  topo_mul := by
    intro v a b hv hop
    by_cases h0 : v = 0
    · simp [h0] at hop
    · by_cases h1 : v = 1
      · simp [h1] at hop
        rcases hop with ⟨rfl, rfl⟩
        omega
      · have hv2 : v = 2 := by omega
        subst hv2
        simp at hop
        rcases hop with ⟨rfl, rfl⟩
        omega
  outputs_lt := by
    intro v hv
    simp only [List.mem_singleton] at hv
    omega

/-- **`#tooth` Omitting the $s$-$t$ cut between chained multiplications exceeds degree `2`:**
Without relinearization at node `1` (`relin = fun _ => false`), node `2` reaches raw degree `3 > 2`. -/
theorem tooth_uncut_mul_chain_exceeds_degree2 :
    2 < evalRawDeg chainedMulDag (fun _ => false) 3 2 := by
  decide

/-! ## 4. Quadratic $\delta_2 s^2$ Rescale Noise Envelope for 3-Component Ciphertexts (`rescale_ct3_meta`) -/

/-- 2-component (`c = 2`) RNS rescale rounding slot-error envelope `cRound * n * phi * (1 + sCan)`,
matching `CkksEngine::rescale_meta`. -/
def ct2RescaleSlotBound (cRound n phi sCan : Nat) : Nat :=
  cRound * n * phi * (1 + sCan)

/-- 3-component (`c = 3`) RNS rescale rounding slot-error envelope
`cRound * n * phi * (1 + sCan + sCan^2)`, matching `rescale_ct3_meta` in `celeritas_ntt.rs` and
accounting for the quadratic `\delta_2 s^2` rounding residual on `(d_0, d_1, d_2)`. -/
def ct3RescaleSlotBound (cRound n phi sCan : Nat) : Nat :=
  cRound * n * phi * (1 + sCan + sCan * sCan)

/-- **`ct3_rescale_phase_and_quadratic_slot_bound`:**
When a 3-component ciphertext `ct = (d_0, d_1, d_2)` is rescaled componentwise by `qDiv` to
`ct' = (d_0', d_1', d_2')` with rounding residuals `delta = (\delta_0, \delta_1, \delta_2)` satisfying
`qDiv * ct'.d_i = ct.d_i + delta.d_i`, `|\delta_i| ≤ cRound * n * phi`, and `|s| ≤ sCan`:
1. `qDiv * ct'.phase s = ct.phase s + delta.phase s`, and
2. `(delta.phase s).natAbs ≤ ct3RescaleSlotBound cRound n phi sCan`. -/
theorem ct3_rescale_phase_and_quadratic_slot_bound
    (ct ct' delta : Ct3) (qDiv s : Int) (cRound n phi sCan : Nat)
    (hd0 : qDiv * ct'.d0 = ct.d0 + delta.d0)
    (hd1 : qDiv * ct'.d1 = ct.d1 + delta.d1)
    (hd2 : qDiv * ct'.d2 = ct.d2 + delta.d2)
    (hb0 : delta.d0.natAbs ≤ cRound * n * phi)
    (hb1 : delta.d1.natAbs ≤ cRound * n * phi)
    (hb2 : delta.d2.natAbs ≤ cRound * n * phi)
    (hs : s.natAbs ≤ sCan) :
    qDiv * ct'.phase s = ct.phase s + delta.phase s ∧
    (delta.phase s).natAbs ≤ ct3RescaleSlotBound cRound n phi sCan := by
  refine ⟨?_, ?_⟩
  · unfold Ct3.phase
    calc
      qDiv * (ct'.d0 + ct'.d1 * s + ct'.d2 * (s * s))
          = qDiv * ct'.d0 + (qDiv * ct'.d1) * s + (qDiv * ct'.d2) * (s * s) := by grind
      _ = (ct.d0 + delta.d0) + (ct.d1 + delta.d1) * s + (ct.d2 + delta.d2) * (s * s) := by
            rw [hd0, hd1, hd2]
      _ = (ct.d0 + ct.d1 * s + ct.d2 * (s * s)) + (delta.d0 + delta.d1 * s + delta.d2 * (s * s)) := by
            grind
  · unfold Ct3.phase ct3RescaleSlotBound
    have htri1 := Int.natAbs_add_le (delta.d0 + delta.d1 * s) (delta.d2 * (s * s))
    have htri0 := Int.natAbs_add_le delta.d0 (delta.d1 * s)
    have hm1 : (delta.d1 * s).natAbs ≤ (cRound * n * phi) * sCan := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hb1 hs
    have hss : (s * s).natAbs ≤ sCan * sCan := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hs hs
    have hm2 : (delta.d2 * (s * s)).natAbs ≤ (cRound * n * phi) * (sCan * sCan) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hb2 hss
    have hdistrib :
        cRound * n * phi * (1 + sCan + sCan * sCan) =
          cRound * n * phi + (cRound * n * phi) * sCan + (cRound * n * phi) * (sCan * sCan) := by
      grind
    rw [hdistrib]
    have hsum :
        delta.d0.natAbs + (delta.d1 * s).natAbs + (delta.d2 * (s * s)).natAbs ≤
          cRound * n * phi + (cRound * n * phi) * sCan + (cRound * n * phi) * (sCan * sCan) :=
      Nat.add_le_add (Nat.add_le_add hb0 hm1) hm2
    omega

/-- **`ct3RescaleSlotBound_strictly_dominates_ct2`:**
Whenever `cRound > 0`, `n > 0`, `phi > 0`, and `sCan > 0`, the 3-component rescale envelope
`ct3RescaleSlotBound` equals `ct2RescaleSlotBound + cRound * n * phi * sCan^2` and strictly
dominates the 2-component envelope `ct2RescaleSlotBound`. -/
theorem ct3RescaleSlotBound_strictly_dominates_ct2
    (cRound n phi sCan : Nat)
    (hc : 0 < cRound) (hn : 0 < n) (hphi : 0 < phi) (hs : 0 < sCan) :
    ct3RescaleSlotBound cRound n phi sCan =
      ct2RescaleSlotBound cRound n phi sCan + cRound * n * phi * (sCan * sCan) ∧
    ct2RescaleSlotBound cRound n phi sCan < ct3RescaleSlotBound cRound n phi sCan := by
  have heq :
      ct3RescaleSlotBound cRound n phi sCan =
        ct2RescaleSlotBound cRound n phi sCan + cRound * n * phi * (sCan * sCan) := by
    unfold ct3RescaleSlotBound ct2RescaleSlotBound
    grind
  have hpos1 : 0 < cRound * n := Nat.mul_pos hc hn
  have hpos2 : 0 < cRound * n * phi := Nat.mul_pos hpos1 hphi
  have hpos3 : 0 < sCan * sCan := Nat.mul_pos hs hs
  have hpos : 0 < cRound * n * phi * (sCan * sCan) := Nat.mul_pos hpos2 hpos3
  exact ⟨heq, by omega⟩

/-- **`#tooth` 2-component `rescale_meta` strictly underestimates 3-component rescale error:**
Whenever `|\delta_2| > 0` and `s > 0`, 2-component `ct2RescaleSlotBound` strictly underestimates
the 3-component rounding residual `\delta_0 + \delta_1 s + \delta_2 s^2` at `\delta_0 = \delta_1 = cRound * n * phi`. -/
theorem tooth_ct2_rescale_bound_underestimates_ct3
    (cRound n phi s delta2 : Nat)
    (hd2 : 0 < delta2) (hs : 0 < s) :
    let B := cRound * n * phi
    let delta : Ct3 := ⟨(B : Int), (B : Int), (delta2 : Int)⟩
    ct2RescaleSlotBound cRound n phi s < (delta.phase (s : Int)).natAbs := by
  intro B delta
  have hss : 0 < s * s := Nat.mul_pos hs hs
  have hd2s : 0 < delta2 * (s * s) := Nat.mul_pos hd2 hss
  have hphase : delta.phase (s : Int) = ((B + B * s + delta2 * (s * s) : Nat) : Int) := by
    unfold delta Ct3.phase
    grind
  rw [hphase, Int.natAbs_natCast]
  unfold ct2RescaleSlotBound
  have hB : cRound * n * phi * (1 + s) = B + B * s := by
    dsimp only [B]
    grind
  rw [hB]
  omega

end Hfhss.CeleritasAndArgandMinCut

#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.celeritas_compressed_shoup_exact
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.celeritas_compressed_shoup_exact_32
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.celeritas_compressed_shoup_exact_64
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.tooth_compressed_shoup_zero_fails
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.tooth_compressed_shoup_even_modulus_fails
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.celeritas_shoup_mul_lazy_correct
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.bitRev_odd_eq_even_add_half
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.celeritas_parity_twiddle_factor
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.phase_tensorMul
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.phase_applyRelin
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.deferred_relinearize_eval_eq
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.mincut_relinearize_restores_degree1
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.tooth_uncut_mul_chain_exceeds_degree2
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.ct3_rescale_phase_and_quadratic_slot_bound
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.ct3RescaleSlotBound_strictly_dominates_ct2
#audit_hfhss_theorem Hfhss.CeleritasAndArgandMinCut.tooth_ct2_rescale_bound_underestimates_ct3

#assert_std_axioms
  Hfhss.CeleritasAndArgandMinCut.celeritas_compressed_shoup_exact
  Hfhss.CeleritasAndArgandMinCut.celeritas_shoup_mul_lazy_correct
  Hfhss.CeleritasAndArgandMinCut.celeritas_parity_twiddle_factor
  Hfhss.CeleritasAndArgandMinCut.deferred_relinearize_eval_eq
  Hfhss.CeleritasAndArgandMinCut.mincut_relinearize_restores_degree1
  Hfhss.CeleritasAndArgandMinCut.tooth_compressed_shoup_zero_fails
  Hfhss.CeleritasAndArgandMinCut.tooth_compressed_shoup_even_modulus_fails
  Hfhss.CeleritasAndArgandMinCut.tooth_uncut_mul_chain_exceeds_degree2
  Hfhss.CeleritasAndArgandMinCut.ct3_rescale_phase_and_quadratic_slot_bound
  Hfhss.CeleritasAndArgandMinCut.ct3RescaleSlotBound_strictly_dominates_ct2
  Hfhss.CeleritasAndArgandMinCut.tooth_ct2_rescale_bound_underestimates_ct3
