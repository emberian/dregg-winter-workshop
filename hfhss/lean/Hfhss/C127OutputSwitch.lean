/-!
# C127 `ct x ct` LoRA: the output switch `q_0 -> q_out`

`crates/dark-pouw/src/c127_ctct_lora.rs` downloads the LoRA output modulo the 38-bit prime
`q_out = 274,876,735,489` instead of the 54-bit `q_0`. This file checks the two facts that switch rests on.

1. `switch_decrypts`: the BGV switch `c' = (q_out c - t w) / q_0` (with `t w = q_out c (mod q_0)`) turns a
   decryption `m + t e (mod q_0)` into one of `q_out m + t (q_out e - w_0 - w_1 s)`, scaled by `q_0`. The new
   noise is `q_out / q_0` times the old plus the rounding `(w_0 + w_1 s) t / q_0`. Stated over any commutative
   ring, so it covers `Z[X, Z, W] / (X^n + 1, Z^n + 1, O_W)`. `delta_divisible` shows `q_0 | q_out c - t w`
   for `w = q_out t^{-1} c (mod q_0)`.
2. `c127_out_fits_q_out`: the worst-case `l_inf` chain of `noise_bound` (in the Rust file), recomputed in
   exact natural numbers with every division rounded up, at `n = 512`, `K = 5120` (`K_1 = 285`), `r = 32`, both
   plaintext primes and both relinearization modes. Every stage fits its modulus, and the switched output
   stays below `q_out / 2`. `rejects_c127_out_smaller_prime_fails` shows the largest prime `= 1 mod 127 * 2048`
   below the threshold `2^37.903` does not fit.

The chain's inputs (`gamma_W = 239`, the per-stage formulas) are those of `noise_bound`. The Rust test
`output_switch_exact_bound_matches_lean` evaluates the same chain in `u128`.
-/

namespace Hfhss.C127OutputSwitch

/-! ## 1. Algebra of the switch -/

/-- `q_0 (d_0' + d_1' s - q_out K) = q_out m + t (q_out e - w_0 - w_1 s)`: modulo `q_out` and after dividing
    by `q_0` (a unit modulo `t`), the switched ciphertext decrypts to `q_out q_0^{-1} m` plus `t` times noise. -/
theorem switch_decrypts {R : Type} [Lean.Grind.CommRing R] (q0 qs t c0 c1 s m e K c0' c1' w0 w1 : R)
    (h : c0 + c1 * s = m + t * e + q0 * K)
    (h0 : q0 * c0' = qs * c0 - t * w0) (h1 : q0 * c1' = qs * c1 - t * w1) :
    q0 * (c0' + c1' * s - qs * K) = qs * m + t * (qs * e - w0 - w1 * s) := by
  grind

/-- `delta = t w` with `w = q_out tinv c - q_0 k` and `t tinv = 1 + q_0 j` satisfies
    `q_out c - delta = q_0 (t k - q_out c j)`, so `c' = (q_out c - delta) / q_0` is integral. -/
theorem delta_divisible (q0 qs t tinv c k j : Int) (ht : t * tinv = 1 + q0 * j) :
    qs * c - t * (qs * tinv * c - q0 * k) = q0 * (t * k - qs * c * j) := by
  grind

/-! ## 2. Exact worst-case chain at the deployed parameters -/

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

def q0 : Nat := 18014398506876929
def q1 : Nat := 18014398492311553
def pSp : Nat := 18014398489710593
def qOut : Nat := 274876735489
def gammaW : Nat := 239
def nRing : Nat := 512
def lDig : Nat := 2
def k1 : Nat := 285
def rank : Nat := 32

/-- The stage-2 tensor bound, the output bound modulo `q_0`, and the extra rounding, as in `noise_bound`
    (`galois = true` is `RelinMode::GaloisBsgs`). -/
def chain (t : Nat) (galois : Bool) : Nat × Nat × Nat :=
  let n := nRing
  let g := gammaW
  let qmax := max q0 q1
  let fresh := cdiv (3 * t) 2
  let b1 := k1 * g * fresh * fresh
  let rnd := cdiv (t * (1 + n * g)) 2
  let digit := fun e => cdiv (t * lDig * qmax * e * g) (2 * pSp)
  let c2 := if galois then cdiv (t * n * (2 * lDig * qmax * n * g + pSp * (1 + n * g))) (2 * pSp)
    else digit (n * n)
  let c3 := digit (n * n)
  let br := b1 + c2 + c3 + rnd
  let ks := digit n + rnd
  let s1 := 2 * br + ks
  let s2 := 3 * s1 + 2 * ks
  let s3 := 3 * s2 + 2 * ks
  let b2 := rank * g * s3 * fresh
  (b2, cdiv (b2 + c2 + c3) q1 + rnd, rnd)

/-- Every bound fits: the stage-2 tensor below `Q / 2`, the output below `q_0 / 2` before the switch,
    and below `qs / 2` after it. -/
def fits (qs t : Nat) (galois : Bool) : Bool :=
  let (b2, oq0, rnd) := chain t galois
  decide (2 * b2 < q0 * q1) && decide (2 * oq0 < q0) && decide (2 * (cdiv (oq0 * qs) q0 + rnd) < qs)

def fitsAll (qs : Nat) : Bool :=
  [2096009, 2091437].all fun t => [false, true].all fun gal => fits qs t gal

theorem c127_out_fits_q_out : fitsAll qOut = true := by decide +kernel

theorem q_out_is_38_bits_and_ntt_friendly : 2 ^ 37 ≤ qOut ∧ qOut < 2 ^ 38 ∧ qOut % (127 * 2048) = 1 := by
  decide

/-- **Counterexample**: `256,951,699,457`, the largest prime `= 1 mod 127 * 2048` below the threshold, does not fit,
    so the bound is not vacuous and `q_out` cannot drop below 38 bits. -/
theorem rejects_c127_out_smaller_prime_fails : fitsAll 256951699457 = false := by decide +kernel

/-- **Counterexample**: keeping the 38-bit modulus but skipping the `q_0` step (the pre-switch bound `2^43.9`
    against `q_out`) does not fit. -/
theorem rejects_c127_unswitched_noise_exceeds_q_out :
    ¬ (2 * (chain 2096009 false).2.1 < qOut) := by decide +kernel

end Hfhss.C127OutputSwitch
