import Hfhss.TracedMatrixHss
import Dsig.Prelude.CountingGame
import Dsig.Tactics.StdAxioms

/-!
# `StreamReinsPIRe-PTQ1` (`crates/dark-pouw/src/stream_reinspire.rs`)

Block-negacyclic public matrix, linear scan, single-key ring packing with two masks, and a pre-decrypt verdict.

1. **Scan and mask are one object** (`scan_extract0`, `hint_extract0`, `lwe_phase_eq_hint`, `scan_phase`).
   The public matrix is `A = [N(a_0) | ... | N(a_{B-1})]` with row `r` of `N(a)` the coefficients of `X^r * a`
   (`negRow`). For a weight column `w` the scan `sum_c b_c w_c` is the constant term of `b * conj(w)`, and the mask
   `sum_r s_r (A W)_r` of a query `b_c = -(s a)_c + e_c + Delta x_c` is exactly the LWE phase of `(A W, Y)`:
   `Y = -<s, A W> + E W + Delta X W`.
2. **Horner packing with one Galois key** (`ks_exact`, `chain_phase`, `zc_closed`, `minus_key_relation`,
   `two_mask_phase`). Over any commutative ring with an endomorphism `tau` (the Galois automorphism `X -> X^5`), the
   `n/2`-step chain `Z_{s+1} = W_s u + tau(Z_s)` is carried as `(c0, c1)` with one gadget key switch per step, and
   `c0 + c1 u = Z + noise` with `noise` the digit-weighted key errors. `Z` is the closed form
   `sum_j tau^j(W_{m-1-j} u)`. The `-<5>` half of the Galois group is the same chain under `u' = conj(u)` with the
   key `conj(ksk)`, which the miner derives from the uploaded one: the client decrypts with `(s, conj s)` only.
3. **Decoding** (`decode_exact`, `center_of_small`, `no_wrap`): rounding to a multiple of `Delta` is exact when the
   total error is below `Delta / 2`, and nothing wraps modulo `q` when `|X W| Delta + Delta / 2 + noise < q / 2`.
   `ev80_budget`, `std128_budget` pin the shipped `(Delta, window)` pairs against `q`.
4. **Verdict before secret** (`Gate`, `reject_reads_zero`, `verdict_secret_independent`, `leaky_verdict_distinguishes`,
   `probe_adjoint`, `probe_unique`): the accept bit is a function of public values only, a reject reads no secret
   (ePrint 2026/3039), an honest linear sketch passes every probe, and for a wrong answer exactly one value of a
   probe coordinate passes when the modulus is a field.

5. **Direct response relation** (`scan_probe_adjoint`, `direct_complete`, `direct_sound`): with a native `Z_q`
   query the response is `b* = B W + H ksk`, an honest answer passes every probe `(u, c) = (W rho, H^T rho)`, and a
   wrong coordinate passes at most one value of `rho_i`. `Y5`/`Z` are not sent on the happy path.
6. **No modulus switch of `b*`** (`wrap_pair_residue`): a small-probe tolerance check is fooled by `(q + 1) / 2` on
   two coordinates.
7. **Deployed shapes** (`everyday80`, `standard128`, `sketchBytes`, `responseBytes`): sizes of the happy-path wire.
8. **Epoch Toeplitz RLWE equivalence, reaction-oracle severance, and shift-equivariant court**
   (`EpochToeplitzRlweEquiv`, `block_negacyclic_toeplitz_cancels_secret`,
   `PreDecryptSketchBlocksReactionOracle`, `ShiftEquivariantCourtHint`,
   `dispute58_chunk16_shift_exact`): dense EpochPIR Toeplitz equivalence, Trap A cancellation on
   block-negacyclic `A`, adaptive autoregressive IND-CPA^D -> passive IND-CPA reduction under a
   pre-decrypt linear sketch, and 16-chunk-aligned single-root (`H'_0`) `Dispute58` Case A shift.

Outside this file: the Galois trace identity `sum_{g in Z_{2n}^*} tau_g(f) = n f_0` that makes the target
`Y + n^{-1} sum_g tau_g(s) V_g` equal the message (it enters `two_mask_decrypt` as the hypothesis `htarget`), the
Bernstein tails behind the noise bounds (they enter as `total < Delta / 2`), and exactness of the auxiliary-prime
products (checked at run time by `exact_bound_ok`).
-/

namespace Hfhss.StreamReinsPire

open Hfhss

/-! ## 1. Block-negacyclic scan and mask -/

/-- Row `r` of the negacyclic matrix of `a`: the coefficients of `X^r * a`. -/
def negRow {n : Nat} (a : Fin n → Int) (r c : Fin n) : Int := mulNegacyclic (basisNegacyclic r) a c

theorem negRow_eq {n : Nat} (a : Fin n → Int) (r c : Fin n) :
    negRow a r c = finSum (fun l : Fin n =>
      if r.val + l.val = c.val then a l else if r.val + l.val = n + c.val then -(a l) else 0) := by
  unfold negRow mulNegacyclic
  rw [finSum_eq_single r]
  · apply finSum_congr
    intro l
    simp [basisNegacyclic]
  · intro k hk
    apply finSum_eq_zero
    intro l
    simp [basisNegacyclic, hk]

/-- `s * a = sum_r s_r (X^r * a)`: the LWE view of a ring product. -/
theorem mulNegacyclic_basis_sum {n : Nat} (s a : Fin n → Int) (c : Fin n) :
    mulNegacyclic s a c = finSum (fun r : Fin n => s r * negRow a r c) := by
  have h : ∀ r : Fin n, s r * negRow a r c = finSum (fun l : Fin n =>
      if r.val + l.val = c.val then s r * a l else if r.val + l.val = n + c.val then -(s r * a l) else 0) := by
    intro r
    rw [negRow_eq, ← finSum_mul_left]
    apply finSum_congr
    intro l
    by_cases h1 : r.val + l.val = c.val <;> by_cases h2 : r.val + l.val = n + c.val <;> simp [h1, h2] <;>
      (by_cases hn : n = 0 <;> simp [hn, Int.mul_neg])
  rw [finSum_congr h]
  rfl

/-- **`scan_extract0`**: the scan of one block is the constant term of `b * conj(w)`. -/
theorem scan_extract0 {n : Nat} (hn : 0 < n) (b w : Fin n → Int) :
    finSum (fun c : Fin n => b c * w c) = mulNegacyclic b (conjNegacyclic w) ⟨0, hn⟩ :=
  (mulNegacyclic_conj_zero b w hn).symm

/-- The `r`-th entry of `(A W)` for one block is the constant term of `(X^r a) * conj(w)`. -/
theorem hint_extract0 {n : Nat} (hn : 0 < n) (a w : Fin n → Int) (r : Fin n) :
    finSum (fun c : Fin n => negRow a r c * w c) =
      mulNegacyclic (mulNegacyclic (basisNegacyclic r) a) (conjNegacyclic w) ⟨0, hn⟩ :=
  (mulNegacyclic_conj_zero (mulNegacyclic (basisNegacyclic r) a) w hn).symm

/-- `(A W)_r` for `A = [N(a_0) | ... | N(a_{B-1})]` and the weight column `w` cut into `B` blocks. -/
def hintCol {B n : Nat} (a w : Fin B → Fin n → Int) (r : Fin n) : Int :=
  finSum (fun b : Fin B => finSum (fun c : Fin n => negRow (a b) r c * w b c))

theorem inner_swap {n : Nat} (s : Fin n → Int) (N : Fin n → Fin n → Int) (w : Fin n → Int) :
    finSum (fun c : Fin n => finSum (fun r : Fin n => s r * N r c) * w c) =
      finSum (fun r : Fin n => s r * finSum (fun c : Fin n => N r c * w c)) := by
  have h1 : ∀ c : Fin n, finSum (fun r : Fin n => s r * N r c) * w c =
      finSum (fun r : Fin n => s r * N r c * w c) := fun c => (finSum_mul_right _ _).symm
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro r
  rw [← finSum_mul_left]
  apply finSum_congr
  intro c
  rw [Int.mul_assoc]

/-- **`lwe_phase_eq_hint`**: the mask part of the scan, `sum_b sum_c (s * a_b)_c w_{b,c}`, is `<s, A W>`. -/
theorem lwe_phase_eq_hint {B n : Nat} (s : Fin n → Int) (a w : Fin B → Fin n → Int) :
    finSum (fun b : Fin B => finSum (fun c : Fin n => mulNegacyclic s (a b) c * w b c)) =
      finSum (fun r : Fin n => s r * hintCol a w r) := by
  have h1 : ∀ b : Fin B, finSum (fun c : Fin n => mulNegacyclic s (a b) c * w b c) =
      finSum (fun r : Fin n => s r * finSum (fun c : Fin n => negRow (a b) r c * w b c)) := by
    intro b
    rw [← inner_swap s (fun r c => negRow (a b) r c) (w b)]
    apply finSum_congr
    intro c
    rw [mulNegacyclic_basis_sum s (a b) c]
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro r
  unfold hintCol
  rw [finSum_mul_left]

theorem finSum_neg {n : Nat} (f : Fin n → Int) : finSum (fun i : Fin n => -f i) = -finSum f := by
  have := finSum_mul_left (n := n) (-1) f
  simp only [Int.neg_mul, Int.one_mul] at this
  exact this

/-- **`scan_phase`**: the linear scan of `b_{b,c} = -(s a_b)_c + e_{b,c} + Delta x_{b,c}` against `w` is the LWE phase
of the hint column: `Y = -<s, A W> + E W + Delta X W`. -/
theorem scan_phase {B n : Nat} (s : Fin n → Int) (a w e x : Fin B → Fin n → Int) (delta : Int) :
    finSum (fun b : Fin B => finSum (fun c : Fin n =>
      (-(mulNegacyclic s (a b) c) + e b c + delta * x b c) * w b c)) =
      -finSum (fun r : Fin n => s r * hintCol a w r)
        + finSum (fun b : Fin B => finSum (fun c : Fin n => e b c * w b c))
        + delta * finSum (fun b : Fin B => finSum (fun c : Fin n => x b c * w b c)) := by
  have h1 : ∀ b : Fin B, finSum (fun c : Fin n => (-(mulNegacyclic s (a b) c) + e b c + delta * x b c) * w b c) =
      -finSum (fun c : Fin n => mulNegacyclic s (a b) c * w b c)
        + finSum (fun c : Fin n => e b c * w b c) + delta * finSum (fun c : Fin n => x b c * w b c) := by
    intro b
    have h2 : ∀ c : Fin n, (-(mulNegacyclic s (a b) c) + e b c + delta * x b c) * w b c =
        (-(mulNegacyclic s (a b) c * w b c) + e b c * w b c) + delta * (x b c * w b c) := by
      intro c; rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc]
    rw [finSum_congr h2, finSum_add, finSum_add, finSum_neg, finSum_mul_left]
  rw [finSum_congr h1, finSum_add, finSum_add, finSum_neg, finSum_mul_left, ← lwe_phase_eq_hint s a w]

/-! ## 2. Horner packing with one key switching key -/

open Lean.Grind

section Ring

variable {R : Type} [CommRing R]

/-- `sum_{r < n} f r`. -/
def sumTo (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_add (f g : Nat → R) : ∀ n, sumTo (fun r => f r + g r) n = sumTo f n + sumTo g n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; grind

theorem sumTo_neg (f : Nat → R) : ∀ n, sumTo (fun r => -f r) n = -sumTo f n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_neg f n]; grind

theorem sumTo_mul_right (f : Nat → R) (c : R) : ∀ n, sumTo (fun r => f r * c) n = sumTo f n * c
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_mul_right f c n]; grind

theorem sumTo_congr (f g : Nat → R) : ∀ n, (∀ r, r < n → f r = g r) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr f g n (fun r hr => h r (by omega)), h n (by omega)]

theorem sumTo_succ_shift (f : Nat → R) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun r => f (r + 1)) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by
    have ih := sumTo_succ_shift f n
    show sumTo f (n + 1) + f (n + 1) = f 0 + (sumTo (fun r => f (r + 1)) n + f (n + 1))
    rw [ih]
    grind

/-- Hypotheses on the Galois automorphism: a ring endomorphism. -/
structure RingEnd (τ : R → R) : Prop where
  add : ∀ x y, τ (x + y) = τ x + τ y
  mul : ∀ x y, τ (x * y) = τ x * τ y

theorem RingEnd.zero {τ : R → R} (h : RingEnd τ) : τ 0 = 0 := by
  have h0 : (0 : R) + 0 = 0 := by grind
  have := h.add 0 0
  rw [h0] at this
  grind

theorem ringEnd_sumTo {τ : R → R} (h : RingEnd τ) (f : Nat → R) :
    ∀ n, τ (sumTo f n) = sumTo (fun r => τ (f r)) n
  | 0 => by simp only [sumTo]; exact h.zero
  | n + 1 => by
    simp only [sumTo]
    rw [h.add, ringEnd_sumTo h f n]

/-- **`ks_exact`**: one gadget key switch. With `b_l = -a_l u + e_l + g_l tau(u)` and digits `D_l` with
`sum_l D_l g_l = tau(c1)`, the switched pair `(tau c0 + sum D_l b_l, sum D_l a_l)` has phase
`tau(c0 + c1 u) + sum_l D_l e_l` under `u`. -/
theorem ks_exact {τ : R → R} (h : RingEnd τ) (u : R) (ell : Nat) (a e g D : Nat → R) (c0 c1 : R)
    (hgad : sumTo (fun l => D l * g l) ell = τ c1) :
    (τ c0 + sumTo (fun l => D l * (-(a l * u) + e l + g l * τ u)) ell) + sumTo (fun l => D l * a l) ell * u
      = τ (c0 + c1 * u) + sumTo (fun l => D l * e l) ell := by
  have h1 : sumTo (fun l => D l * (-(a l * u) + e l + g l * τ u)) ell =
      -(sumTo (fun l => D l * a l) ell * u) + sumTo (fun l => D l * e l) ell
        + sumTo (fun l => D l * g l) ell * τ u := by
    rw [← sumTo_mul_right, ← sumTo_mul_right, ← sumTo_neg, ← sumTo_add, ← sumTo_add]
    apply sumTo_congr
    intro l _
    grind
  rw [h1, hgad, h.add, h.mul]
  grind

/-- One Horner chain: `(c0, c1)` after `s` steps. Step `s` adds `W s` to `c1`. -/
def chain (τ : R → R) (ell : Nat) (a b W : Nat → R) (D : Nat → Nat → R) : Nat → R × R
  | 0 => (0, 0)
  | s + 1 =>
    let st := chain τ ell a b W D s
    (τ st.1 + sumTo (fun l => D s l * b l) ell, sumTo (fun l => D s l * a l) ell + W s)

/-- The target `Z_{s+1} = W_s u + tau(Z_s)`. -/
def zc (τ : R → R) (u : R) (W : Nat → R) : Nat → R
  | 0 => 0
  | s + 1 => W s * u + τ (zc τ u W s)

/-- The accumulated key-switch noise `N_{s+1} = tau(N_s) + sum_l D_l e_l`. -/
def noise (τ : R → R) (ell : Nat) (e : Nat → R) (D : Nat → Nat → R) : Nat → R
  | 0 => 0
  | s + 1 => τ (noise τ ell e D s) + sumTo (fun l => D s l * e l) ell

/-- One step of the chain preserves `c0 + c1 u = Z + N`. -/
theorem step_phase {τ : R → R} (h : RingEnd τ) (u : R) (ell : Nat) (a e g D : Nat → R) (Ws c0 c1 Z N : R)
    (hgad : sumTo (fun l => D l * g l) ell = τ c1) (hph : c0 + c1 * u = Z + N) :
    (τ c0 + sumTo (fun l => D l * (-(a l * u) + e l + g l * τ u)) ell)
        + (sumTo (fun l => D l * a l) ell + Ws) * u
      = (Ws * u + τ Z) + (τ N + sumTo (fun l => D l * e l) ell) := by
  have hk := ks_exact h u ell a e g D c0 c1 hgad
  rw [hph, h.add] at hk
  grind

/-- **`chain_phase`**: with the gadget identity at every step, `c0 + c1 u = Z + N`. -/
theorem chain_phase {τ : R → R} (h : RingEnd τ) (u : R) (ell : Nat) (a e g W : Nat → R) (D : Nat → Nat → R)
    (steps : Nat)
    (hgad : ∀ s, s < steps →
      sumTo (fun l => D s l * g l) ell = τ (chain τ ell a (fun l => -(a l * u) + e l + g l * τ u) W D s).2) :
    ∀ s, s ≤ steps →
      (chain τ ell a (fun l => -(a l * u) + e l + g l * τ u) W D s).1
        + (chain τ ell a (fun l => -(a l * u) + e l + g l * τ u) W D s).2 * u
        = zc τ u W s + noise τ ell e D s
  | 0, _ => by simp only [chain, zc, noise]; grind
  | s + 1, hs => by
    have ih := chain_phase h u ell a e g W D steps hgad s (by omega)
    exact step_phase h u ell a e g (D s) (W s) _ _ _ _ (hgad s (by omega)) ih

/-- Iterates of `tau`. -/
def it (τ : R → R) : Nat → R → R
  | 0, x => x
  | k + 1, x => τ (it τ k x)

theorem ringEnd_it_add {τ : R → R} (h : RingEnd τ) (k : Nat) (x y : R) :
    it τ k (x + y) = it τ k x + it τ k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [it]; rw [ih, h.add]

theorem ringEnd_it_zero {τ : R → R} (h : RingEnd τ) (k : Nat) : it τ k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [it]; rw [ih, h.zero]

theorem ringEnd_it_sumTo {τ : R → R} (h : RingEnd τ) (f : Nat → R) (k : Nat) :
    ∀ n, it τ k (sumTo f n) = sumTo (fun r => it τ k (f r)) n
  | 0 => by simp only [sumTo]; exact ringEnd_it_zero h k
  | n + 1 => by
    simp only [sumTo]
    rw [ringEnd_it_add h, ringEnd_it_sumTo h f k n]

/-- **`zc_closed`**: `Z_{s+1} = sum_{j <= s} tau^j(W_{s-j} u)`, the Galois-twisted sum `sum_j tau^j(u) V_j`
with `V_j = tau^j(W_{s-j})` when `tau` is multiplicative. -/
theorem zc_closed {τ : R → R} (h : RingEnd τ) (u : R) (W : Nat → R) :
    ∀ s, zc τ u W (s + 1) = sumTo (fun j => it τ j (W (s - j) * u)) (s + 1)
  | 0 => by simp only [zc, sumTo, it, Nat.sub_zero]; rw [h.zero]; grind
  | s + 1 => by
    have ih := zc_closed h u W s
    show W (s + 1) * u + τ (zc τ u W (s + 1)) = _
    rw [ih, ringEnd_sumTo h, sumTo_succ_shift (fun j => it τ j (W (s + 1 - j) * u))]
    have hs : sumTo (fun r => τ (it τ r (W (s - r) * u))) (s + 1) =
        sumTo (fun r => it τ (r + 1) (W (s + 1 - (r + 1)) * u)) (s + 1) := by
      apply sumTo_congr
      intro r _
      simp only [it]
      have : s + 1 - (r + 1) = s - r := by omega
      rw [this]
    rw [hs]
    simp only [it, Nat.sub_zero]

theorem it_mul {τ : R → R} (h : RingEnd τ) (k : Nat) (x y : R) : it τ k (x * y) = it τ k x * it τ k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [it]; rw [ih, h.mul]

/-- **`minus_key_relation`**: if `conj` is an endomorphism commuting with `tau` and fixing the gadget constants,
the key for `u' = conj u` is `conj` applied to the uploaded key: `conj b_l = -conj a_l u' + conj e_l + g_l tau(u')`. -/
theorem ringEnd_neg {κ : R → R} (hκ : RingEnd κ) (x : R) : κ (-x) = -κ x := by
  have h0 : x + -x = 0 := by grind
  have := hκ.add x (-x)
  rw [h0, hκ.zero] at this
  grind

theorem minus_key_relation {τ κ : R → R} (hκ : RingEnd κ) (hcomm : ∀ x, κ (τ x) = τ (κ x))
    (g : Nat → R) (hg : ∀ l, κ (g l) = g l) (u a e : R) (l : Nat) :
    κ (-(a * u) + e + g l * τ u) = -(κ a * κ u) + κ e + g l * τ (κ u) := by
  rw [hκ.add, hκ.add, ringEnd_neg hκ, hκ.mul, hκ.mul, hg, hcomm]

/-- **`two_mask_phase`**: with the `+` chain under `u` and the `-` chain under `conj u`, the client's phase
`Y + c0⁺ + c0⁻ + c1⁺ u + c1⁻ u'` is `Y + Z⁺ + Z⁻ + N⁺ + N⁻`: only `u` and `conj u` are read. -/
theorem two_mask_phase (Y c0p c1p c0m c1m u um zp zm np nm : R)
    (hp : c0p + c1p * u = zp + np) (hm : c0m + c1m * um = zm + nm) :
    (Y + c0p + c0m) + c1p * u + c1m * um = Y + zp + zm + (np + nm) := by
  grind

/-- **`two_mask_decrypt`**: if the public target `Y + Z⁺ + Z⁻` is `Delta M + e'` (the Galois trace identity applied
to the LWE ciphertexts), the phase is the message plus `e'` and the key-switch noises. -/
theorem two_mask_decrypt (Y c0p c1p c0m c1m u um zp zm np nm M e' delta : R)
    (hp : c0p + c1p * u = zp + np) (hm : c0m + c1m * um = zm + nm)
    (htarget : Y + zp + zm = delta * M + e') :
    (Y + c0p + c0m) + c1p * u + c1m * um = delta * M + (e' + np + nm) := by
  have := two_mask_phase Y c0p c1p c0m c1m u um zp zm np nm hp hm
  rw [this]
  have h2 : Y + zp + zm + (np + nm) = (Y + zp + zm) + (np + nm) := rfl
  rw [h2, htarget]
  grind

end Ring

/-! ## 3. Decoding and the shipped budgets -/

theorem decode_exact (h : Int) (hh : 0 < h) (m e : Int) (he1 : -h ≤ e) (he2 : e < h) :
    (2 * h * m + e + h) / (2 * h) = m := by
  have h2 : (2 * h) ≠ 0 := by omega
  have : 2 * h * m + e + h = (e + h) + (2 * h) * m := by grind
  rw [this, Int.add_mul_ediv_left _ _ h2]
  have : (e + h) / (2 * h) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  omega

/-- Centered residue modulo `q`. -/
def centerMod (q v : Int) : Int := if 2 * (v % q) > q then v % q - q else v % q

theorem center_of_small (q x : Int) (hq : 0 < q) (hx : 2 * x.natAbs < q) : centerMod q x = x := by
  unfold centerMod
  by_cases hneg : x < 0
  · have h1 : x % q = x + q := by
      have : (x + q) % q = x + q := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← this, Int.add_emod_right]
    rw [h1]
    by_cases hc : 2 * (x + q) > q <;> simp [hc] <;> omega
  · have hpos : 0 ≤ x := by omega
    have h1 : x % q = x := Int.emod_eq_of_lt hpos (by omega)
    rw [h1]
    by_cases hc : 2 * x > q <;> simp [hc] <;> omega

/-- **`no_wrap`**: the centered phase is `Delta m + e` itself when it is small against `q`, so decoding by rounding
sees no modular wrap. -/
theorem no_wrap (q delta m e : Int) (hq : 0 < q) (hsmall : 2 * (delta * m + e).natAbs < q) :
    centerMod q (delta * m + e) = delta * m + e :=
  center_of_small q _ hq hsmall

/-- Decoding in full: the centered phase of `Delta m + e` rounds to `m` when `|e| < Delta / 2`, `Delta = 2 h`. -/
theorem decode_phase (q h m e : Int) (hh : 0 < h) (hq : 0 < q) (he1 : -h ≤ e) (he2 : e < h)
    (hsmall : 2 * (2 * h * m + e).natAbs < q) :
    (centerMod q (2 * h * m + e) + h) / (2 * h) = m := by
  rw [no_wrap q (2 * h) m e hq hsmall]
  exact decode_exact h hh m e he1 he2

/-- The shipped `Everyday80` derivation on layer-0 `mlp.gate_proj` (`delta_bits = 31`, `msg_abs_max = 2^22 - 2`):
for every total error below `Delta / 2 = 2^30`, the largest message plus that error stays below `q / 2`. -/
theorem ev80_budget : 2 * ((2 ^ 31 : Int) * (2 ^ 22 - 2 + 1) + 2 ^ 30) < 18014398508400641 := by
  decide

/-- The shipped 54-bit `Standard128` derivation (`delta_bits = 32`, `msg_abs_max = 2^21 - 2`). -/
theorem std128_budget : 2 * ((2 ^ 32 : Int) * (2 ^ 21 - 2 + 1) + 2 ^ 31) < 18014398508400641 := by
  decide

/-- Canonical 58-bit `Everyday80` noise budget (`q = 288230373735792641`, `n = 2048, ell = 8, z_bits = 8, CBD(256)`):
    `StreamLayerParams::derive` selects `delta_bits = 27` (`msg_abs_max = 1073741813`, `<= 2^28` aligned) across
    all layers up to `K = 5120, N = 16384, max_rows = 512, wmax = 127` (`total_noise <= 56_792_010 < 2^26`),
    and the flooded `CBD(512)` variant selects `delta_bits = 28` (`msg_abs_max = 536870905`, still aligned!). -/
theorem ev80_58b_budget :
    2 * ((2 ^ 27 : Int) * (1073741813 + 1) + 2 ^ 26) < 288230373735792641 ∧
    2 * ((2 ^ 28 : Int) * (536870905 + 1) + 2 ^ 27) < 288230373735792641 := by
  decide

/-- Canonical 58-bit `Standard128` noise budget (`q = 288230373735792641`, `n = 4096, ell = 8, z_bits = 8, CBD(256)`):
    `StreamLayerParams::derive` selects `delta_bits = 28` (`msg_abs_max = 536870905`, `<= 2^28` aligned) across
    all layers up to `K = 5120, N = 16384, max_rows = 512, wmax = 127` (`total_noise <= 110_887_496 < 2^27`). -/
theorem std128_58b_budget :
    2 * ((2 ^ 28 : Int) * (536870905 + 1) + 2 ^ 27) < 288230373735792641 ∧
    2 * ((2 ^ 27 : Int) * (1073741813 + 1) + 2 ^ 26) < 288230373735792641 := by
  decide

/-- Exact end-to-end 58-bit `Everyday80` rounding recovery (`CBD(256)`, `delta = 2^27 = 134217728`, `h = 2^26 = 67108864`):
    every message `|m| ≤ 1073741813` and error `e ∈ [-2^26, 2^26)` decodes with zero modular wraparound. -/
theorem ev80_58b_decode_exact (m e : Int)
    (hm_lo : -1073741813 ≤ m) (hm_hi : m ≤ 1073741813)
    (he1 : -67108864 ≤ e) (he2 : e < 67108864) :
    (centerMod 288230373735792641 (2 * 67108864 * m + e) + 67108864) / (2 * 67108864) = m :=
  decode_phase 288230373735792641 67108864 m e (by omega) (by omega) he1 he2 (by omega)

/-- Exact end-to-end 58-bit `Standard128` rounding recovery (`CBD(256)`, `delta = 2^28 = 268435456`, `h = 2^27 = 134217728`):
    every message `|m| ≤ 536870905` and error `e ∈ [-2^27, 2^27)` decodes with zero modular wraparound. -/
theorem std128_58b_decode_exact (m e : Int)
    (hm_lo : -536870905 ≤ m) (hm_hi : m ≤ 536870905)
    (he1 : -134217728 ≤ e) (he2 : e < 134217728) :
    (centerMod 288230373735792641 (2 * 134217728 * m + e) + 134217728) / (2 * 134217728) = m :=
  decode_phase 288230373735792641 134217728 m e (by omega) (by omega) he1 he2 (by omega)

/-! ## 4. The verdict is a function of public values; the secret is read after it -/

structure Gate (Pub Resp Sec Out : Type) where
  verdict : Pub → Resp → Bool
  decrypt : Sec → Resp → Out

/-- The output and the number of secret reads. -/
def Gate.run {Pub Resp Sec Out : Type} (g : Gate Pub Resp Sec Out) (pub : Pub) (sec : Sec) (resp : Resp) :
    Option Out × Nat :=
  if g.verdict pub resp then (some (g.decrypt sec resp), 1) else (none, 0)

theorem reject_reads_zero {Pub Resp Sec Out : Type} (g : Gate Pub Resp Sec Out) (pub : Pub) (sec : Sec) (resp : Resp)
    (h : g.verdict pub resp = false) : g.run pub sec resp = (none, 0) := by
  simp [Gate.run, h]

/-- **`verdict_secret_independent`**: whether the response is accepted, and whether the secret is read, is the same
for every secret. -/
theorem verdict_secret_independent {Pub Resp Sec Out : Type} (g : Gate Pub Resp Sec Out) (pub : Pub)
    (sec sec' : Sec) (resp : Resp) :
    (g.run pub sec resp).1.isSome = (g.run pub sec' resp).1.isSome ∧ (g.run pub sec resp).2 = (g.run pub sec' resp).2 := by
  by_cases h : g.verdict pub resp <;> simp [Gate.run, h]

/-- A verifier that looks at the decrypted value (the shape of ePrint 2026/3039's oracle) is not of this form:
its accept bit separates two secrets. -/
theorem leaky_verdict_distinguishes :
    ∃ (sec sec' : Int) (resp : Int), ((fun (s r : Int) => decide (0 ≤ s + r)) sec resp) ≠
      ((fun (s r : Int) => decide (0 ≤ s + r)) sec' resp) :=
  ⟨1, -2, 0, by decide⟩

section Probe

variable {R : Type} [CommRing R]

theorem sumTo_comm (m n : Nat) (f : Nat → Nat → R) :
    sumTo (fun i => sumTo (fun j => f i j) n) m = sumTo (fun j => sumTo (fun i => f i j) m) n := by
  induction m with
  | zero => induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo] at *; rw [← ih]; grind
  | succ m ih => simp only [sumTo]; rw [ih, ← sumTo_add]

theorem mul_sumTo' (c : R) (f : Nat → R) : ∀ n, c * sumTo f n = sumTo (fun r => c * f r) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by
    have ih := mul_sumTo' c f n
    simp only [sumTo]
    grind

/-- **`probe_adjoint`**: for the packing map `v = H k` (`H` public), a probe `rho` satisfies
`<rho, H k> = <H^T rho, k>`: the sketch is the vector `H^T rho` and an honest answer passes every probe. -/
theorem probe_adjoint (rows cols : Nat) (H : Nat → Nat → R) (k rho : Nat → R) :
    sumTo (fun i => rho i * sumTo (fun j => H i j * k j) cols) rows =
      sumTo (fun j => sumTo (fun i => rho i * H i j) rows * k j) cols := by
  have h1 : ∀ i, rho i * sumTo (fun j => H i j * k j) cols = sumTo (fun j => rho i * (H i j * k j)) cols :=
    fun i => mul_sumTo' _ _ _
  rw [sumTo_congr _ _ rows (fun i _ => h1 i), sumTo_comm]
  apply sumTo_congr
  intro j _
  rw [← sumTo_mul_right]
  apply sumTo_congr
  intro i _
  grind

/-- **`probe_unique`**: if the error `delta_i` of a response coordinate is cancellable (a field), two probes that
differ only in coordinate `i` and both annihilate the error agree there. At most one of the `q` values of `rho_i`
passes, so a wrong answer passes a uniform probe with probability at most `1 / q`. -/
theorem probe_unique (δi r1 r2 rest : R) (hcancel : ∀ x y, δi * x = δi * y → x = y)
    (h1 : rest + δi * r1 = 0) (h2 : rest + δi * r2 = 0) : r1 = r2 := by
  apply hcancel
  grind

end Probe

/-! ## 5. The direct response relation (`DirectStreamSketch`) -/

section Direct

variable {R : Type} [CommRing R]

theorem sumTo_split_at (f : Nat → R) (i : Nat) : ∀ n, i < n →
    sumTo f n = sumTo (fun j => if j = i then 0 else f j) n + f i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [sumTo]
    by_cases hi : i = n
    · subst hi
      have : sumTo f i = sumTo (fun j => if j = i then 0 else f j) i :=
        sumTo_congr _ _ i (fun r hr => by simp [Nat.ne_of_lt hr])
      rw [← this]; simp; grind
    · have ih := sumTo_split_at f i n (by omega)
      have hn : n ≠ i := fun h => hi h.symm
      rw [ih]; simp only [hn, ite_false]; grind

/-- **`scan_probe_adjoint`**: `<rho, B W> = <W rho, B>` for the scan `(B W)_j = sum_k B_k W_{k j}`. -/
theorem scan_probe_adjoint (K N : Nat) (W : Nat → Nat → R) (B rho : Nat → R) :
    sumTo (fun j => rho j * sumTo (fun k => B k * W k j) K) N =
      sumTo (fun k => sumTo (fun j => W k j * rho j) N * B k) K := by
  have h := probe_adjoint N K (fun j k => W k j) B rho
  have e1 : ∀ j, rho j * sumTo (fun k => B k * W k j) K = rho j * sumTo (fun k => W k j * B k) K := by
    intro j; congr 1; exact sumTo_congr _ _ K (fun k _ => by grind)
  rw [sumTo_congr _ _ N (fun j _ => e1 j), h]
  exact sumTo_congr _ _ K (fun k _ => by
    have : sumTo (fun j => rho j * W k j) N = sumTo (fun j => W k j * rho j) N :=
      sumTo_congr _ _ N (fun j _ => by grind)
    rw [this])

/-- **`direct_complete`**: an honest response `b*_j = (B W)_j + (H ksk)_j` passes every probe of the direct
sketch `u = W rho`, `c = H^T rho`: `<rho, b*> = <u, B> + <c, ksk>`. -/
theorem direct_complete (K N L : Nat) (W : Nat → Nat → R) (H : Nat → Nat → R) (B ksk rho bstar : Nat → R)
    (hb : ∀ j, bstar j = sumTo (fun k => B k * W k j) K + sumTo (fun l => H j l * ksk l) L) :
    sumTo (fun j => rho j * bstar j) N =
      sumTo (fun k => sumTo (fun j => W k j * rho j) N * B k) K +
        sumTo (fun l => sumTo (fun j => rho j * H j l) N * ksk l) L := by
  have e : ∀ j, rho j * bstar j =
      rho j * sumTo (fun k => B k * W k j) K + rho j * sumTo (fun l => H j l * ksk l) L := by
    intro j; rw [hb j]; grind
  rw [sumTo_congr _ _ N (fun j _ => e j), sumTo_add, scan_probe_adjoint, probe_adjoint]

/-- **`direct_sound`** (extractor form). A response `b'` that differs from the honest `b` at coordinate `i` by a
cancellable `delta_i` (any nonzero element of the field `Z_q`) passes at most one value of `rho_i`: two probes
that agree off `i` and both accept `b'` agree at `i`. The extractor is the tampered coordinate itself,
`extract b b' = i` with `b' i ≠ b i`; the sketch's accept predicate at `extract b b'` is the probe equation. -/
theorem direct_sound (N i : Nat) (hi : i < N) (b b' : Nat → R) (rho1 rho2 : Nat → R)
    (hagree : ∀ j, j ≠ i → rho1 j = rho2 j)
    (hcancel : ∀ x y, (b' i - b i) * x = (b' i - b i) * y → x = y)
    (hpass1 : sumTo (fun j => rho1 j * b' j) N = sumTo (fun j => rho1 j * b j) N)
    (hpass2 : sumTo (fun j => rho2 j * b' j) N = sumTo (fun j => rho2 j * b j) N) : rho1 i = rho2 i := by
  have hd : ∀ rho : Nat → R, sumTo (fun j => rho j * (b' j - b j)) N =
      sumTo (fun j => rho j * b' j) N - sumTo (fun j => rho j * b j) N := by
    intro rho
    have : sumTo (fun j => rho j * b' j) N =
        sumTo (fun j => rho j * (b' j - b j)) N + sumTo (fun j => rho j * b j) N := by
      rw [← sumTo_add]; exact sumTo_congr _ _ N (fun j _ => by grind)
    grind
  have z1 : sumTo (fun j => rho1 j * (b' j - b j)) N = 0 := by rw [hd]; grind
  have z2 : sumTo (fun j => rho2 j * (b' j - b j)) N = 0 := by rw [hd]; grind
  have s1 := sumTo_split_at (fun j => rho1 j * (b' j - b j)) i N hi
  have s2 := sumTo_split_at (fun j => rho2 j * (b' j - b j)) i N hi
  have hrest : sumTo (fun j => if j = i then 0 else rho1 j * (b' j - b j)) N =
      sumTo (fun j => if j = i then 0 else rho2 j * (b' j - b j)) N :=
    sumTo_congr _ _ N (fun j _ => by by_cases h : j = i <;> simp [h, hagree j])
  apply hcancel
  grind

end Direct

/-! ## 6. Why the response is not modulus-switched

A tolerance check with small probes `rho_a, rho_b` is fooled by `delta = (q + 1) / 2` on two coordinates whenever
`rho_a + rho_b` is even: `(rho_a + rho_b) delta` is then `(rho_a + rho_b) / 2` modulo `q`, far below any
tolerance that absorbs a switch's rounding. -/

theorem half_double (q : Int) (hq : q % 2 = 1) : 2 * ((q + 1) / 2) = q + 1 := by omega

theorem wrap_pair_is_small (q m : Int) (hq : q % 2 = 1) (ra rb : Int) (hm : ra + rb = 2 * m) :
    ((ra + rb) * ((q + 1) / 2)) % q = (m * (q + 1)) % q := by
  rw [hm, show 2 * m * ((q + 1) / 2) = m * (2 * ((q + 1) / 2)) by grind, half_double q hq]

theorem wrap_pair_residue (q m : Int) (hq : q % 2 = 1) (ra rb : Int) (hm : ra + rb = 2 * m) :
    ((ra + rb) * ((q + 1) / 2)) % q = m % q := by
  rw [wrap_pair_is_small q m hq ra rb hm]
  have : m * (q + 1) = m + q * m := by grind
  rw [this]; simp

/-! ## 7. Canonical 58-bit NTT-friendly profile, primality certificate, and happy-path wire -/

/-- Canonical 58-bit NTT-friendly `StreamReinsPIRe` prime `2^58 - 9 * 2^28 + 1 = (2^30 - 9) * 2^28 + 1`. -/
def qStream58 : Nat := 2 ^ 58 - 9 * 2 ^ 28 + 1

theorem qStream58_eq : qStream58 = 288230373735792641 := rfl

/-- `2^28` divides `qStream58 - 1`, providing primitive `2^d`-th roots of unity for all `d ≤ 28`. -/
theorem qStream58_two_pow_28_dvd : 2 ^ 28 ∣ (qStream58 - 1) :=
  ⟨2 ^ 30 - 9, by decide⟩

theorem qStream58_two_pow_dvd_sub_one (d : Nat) (hd : d ≤ 28) : 2 ^ d ∣ (qStream58 - 1) := by
  have h28_pow : 2 ^ 28 = 2 ^ d * 2 ^ (28 - d) := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  refine ⟨2 ^ (28 - d) * (2 ^ 30 - 9), ?_⟩
  have hbase : qStream58 - 1 = 2 ^ 28 * (2 ^ 30 - 9) := by decide
  rw [hbase, h28_pow, Nat.mul_assoc]

/-- For every `1 ≤ d ≤ 28`, `qStream58 % (2^d) = 1` (`qStream58 ≡ 1 (mod 2^d)`).
    (At `d = 0`, `2^0 = 1` so `2^0 ∣ qStream58 - 1` holds and `% 1 = 0`.) -/
theorem qStream58_mod_two_pow (d : Nat) (hd1 : 1 ≤ d) (hd28 : d ≤ 28) :
    qStream58 % (2 ^ d) = 1 := by
  obtain ⟨k, hk⟩ := qStream58_two_pow_dvd_sub_one d hd28
  have hq : qStream58 = 1 + 2 ^ d * k := by
    have hpos : 1 ≤ qStream58 := by unfold qStream58; omega
    omega
  have hgt1 : 1 < 2 ^ d := by
    have hd_eq : d = 1 + (d - 1) := by omega
    rw [hd_eq, Nat.pow_add]
    have hp : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
    omega
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgt1]

/-- Shipped `Everyday80` 58-bit noise/message budget (`CBD(256)`, `delta_bits = 27`, `msg_abs_max = 1073741813`)
    and `Delta`-alignment (`qStream58 % 2^27 = 1`). -/
theorem ev80_budget_58 :
    2 * ((2 ^ 27 : Int) * (1073741813 + 1) + 2 ^ 26) < (qStream58 : Int) ∧
    qStream58 % (2 ^ 27) = 1 := by
  decide

/-- Shipped `Standard128` 58-bit noise/message budget (`CBD(256)`, `delta_bits = 28`, `msg_abs_max = 536870905`)
    and `Delta`-alignment (`qStream58 % 2^28 = 1`). -/
theorem std128_budget_58 :
    2 * ((2 ^ 28 : Int) * (536870905 + 1) + 2 ^ 27) < (qStream58 : Int) ∧
    qStream58 % (2 ^ 28) = 1 := by
  decide

/-- Exact auxiliary-prime headroom (`ell = 8, n <= 4096, z_bits = 8, limb_bits = 29`) against `P_AUX = 2104331932528386049`:
    both key-switch (`ell * n * 2^28 * 2^7 = 2^50`) and gadget coverage (`ell * z_bits = 64 >= 58 + 1`) hold strictly. -/
theorem aux_prime_exact_headroom_58 :
    2 * (8 * 4096 * 2 ^ 28 * 2 ^ 7) < 2104331932528386049 ∧
    8 * 8 ≥ 58 + 1 := by
  decide

/-- Standalone primality predicate on `Nat`: `1 < p` and no proper divisor `1 < d < p` divides `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, 1 < d → d < p → ¬ (d ∣ p)

section PrimalityAndPigeonhole

/-- Finite Pigeonhole Principle: any `f : Fin (m + 1) → Fin m` identifies two distinct indices `i < j`. -/
theorem fin_pigeonhole : ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i.val < j.val ∧ f i = f j
  | 0, f => by
    have h0 := (f ⟨0, by omega⟩).isLt
    omega
  | m + 1, f => by
    by_cases hhit : ∃ i : Fin (m + 1), f ⟨i.val, by omega⟩ = f ⟨m + 1, by omega⟩
    · obtain ⟨i, hi⟩ := hhit
      exact ⟨⟨i.val, by omega⟩, ⟨m + 1, by omega⟩, i.isLt, hi⟩
    · have hmiss : ∀ i : Fin (m + 1), (f ⟨i.val, by omega⟩).val ≠ (f ⟨m + 1, by omega⟩).val := by
        intro i heq
        apply hhit
        exact ⟨i, Fin.ext heq⟩
      let top := (f ⟨m + 1, by omega⟩).val
      have htop_lt : top < m + 1 := (f ⟨m + 1, by omega⟩).isLt
      let g : Fin (m + 1) → Fin m := fun i =>
        let v := (f ⟨i.val, by omega⟩).val
        have hv_lt : v < m + 1 := (f ⟨i.val, by omega⟩).isLt
        have hv_ne : v ≠ top := hmiss i
        ⟨if v < top then v else v - 1, by
          by_cases hv : v < top
          · simp [hv]; omega
          · simp [hv]; omega⟩
      obtain ⟨i, j, hij_lt, hg_eq⟩ := fin_pigeonhole m g
      have hg_val : (g i).val = (g j).val := congrArg Fin.val hg_eq
      dsimp only [g] at hg_val
      have hvi_ne : (f ⟨i.val, by omega⟩).val ≠ top := hmiss i
      have hvj_ne : (f ⟨j.val, by omega⟩).val ≠ top := hmiss j
      have hv_eq : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val := by
        by_cases h1 : (f ⟨i.val, by omega⟩).val < top <;>
          by_cases h2 : (f ⟨j.val, by omega⟩).val < top <;>
          simp [h1, h2] at hg_val <;> omega
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij_lt, Fin.ext hv_eq⟩

/-- Every injective endomorphism `Fin n → Fin n` is surjective. -/
theorem fin_surjective_of_injective : ∀ {n : Nat} (f : Fin n → Fin n),
    Function.Injective f → Function.Surjective f
  | 0, _, _, y => nomatch y
  | m + 1, f, hf, y => by
    apply Classical.byContradiction
    intro hnot
    have hmiss : ∀ x : Fin (m + 1), (f x).val ≠ y.val := by
      intro x heq
      exact hnot ⟨x, Fin.ext heq⟩
    let g : Fin (m + 1) → Fin m := fun x =>
      let v := (f x).val
      have hv_lt : v < m + 1 := (f x).isLt
      have hv_ne : v ≠ y.val := hmiss x
      ⟨if v < y.val then v else v - 1, by
        by_cases hv : v < y.val
        · simp [hv]; omega
        · simp [hv]; omega⟩
    obtain ⟨i, j, hij, hg_eq⟩ := fin_pigeonhole m g
    have hg_val : (g i).val = (g j).val := congrArg Fin.val hg_eq
    dsimp only [g] at hg_val
    have hvi_ne := hmiss i
    have hvj_ne := hmiss j
    have hv_eq : (f i).val = (f j).val := by
      by_cases h1 : (f i).val < y.val <;>
        by_cases h2 : (f j).val < y.val <;>
        simp [h1, h2] at hg_val <;> omega
    have hij_eq := hf (Fin.ext hv_eq)
    have : i.val = j.val := congrArg Fin.val hij_eq
    omega

/-- Irreducible Peano exponentiation so large exponents `e ~ 2^58` inside propositions never trigger
    Lean's C++ `mpz_pow_ui` literal evaluator during `whnf`. -/
def natPow (a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => natPow a e * a

private theorem natPow_zero (a : Nat) : natPow a 0 = 1 := rfl
private theorem natPow_succ (a e : Nat) : natPow a (e + 1) = natPow a e * a := rfl
private theorem natPow_add (a x : Nat) : ∀ y : Nat, natPow a (x + y) = natPow a x * natPow a y
  | 0 => by simp [natPow]
  | y + 1 => by
    have : x + (y + 1) = (x + y) + 1 := by omega
    rw [this, natPow_succ, natPow_add a x y, natPow_succ, Nat.mul_assoc]

attribute [irreducible] natPow

/-- Fuel-bounded structural binary modular exponentiation (`0` well-founded recursion). -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModFuel fuel a (e / 2) m
      let sq := (r * r) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

theorem powModFuel_eq : ∀ (fuel a e m : Nat), e < 2 ^ fuel → powModFuel fuel a e m = (natPow a e) % m
  | 0, a, e, m, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    rw [natPow_zero]
    rfl
  | fuel + 1, a, e, m, he => by
    simp only [powModFuel]
    by_cases he0 : e = 0
    · subst he0; simp [natPow_zero]
    · simp only [he0, ↓reduceIte]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      have he_half : e / 2 < 2 ^ fuel := by omega
      rw [powModFuel_eq fuel a (e / 2) m he_half]
      have hsq : (((natPow a (e / 2)) % m) * ((natPow a (e / 2)) % m)) % m = (natPow a (2 * (e / 2))) % m := by
        rw [← Nat.mul_mod, show 2 * (e / 2) = e / 2 + e / 2 by omega, natPow_add]
      have he_div := Nat.div_add_mod e 2
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, hsq, ← Nat.mul_mod]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        conv => rhs; rw [he_eq, natPow_succ]
      · simp only [hodd, ↓reduceIte, hsq]
        have he_eq : e = 2 * (e / 2) := by omega
        rw [← he_eq]

/-- Trial division checker on `[2, 2 + k)`. -/
def noDivisorIn (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | d, k + 1 => decide (n % d ≠ 0) && noDivisorIn n (d + 1) k

private theorem noDivisorIn_sound (n : Nat) : ∀ (d k : Nat),
    noDivisorIn n d k = true → ∀ x : Nat, d ≤ x → x < d + k → ¬ (x ∣ n)
  | d, 0, _, x, hlo, hhi => by omega
  | d, k + 1, h, x, hlo, hhi => by
    simp only [noDivisorIn, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hxd : x = d
    · subst hxd
      rintro ⟨c, rfl⟩
      simp at h
    · exact noDivisorIn_sound n (d + 1) k h.2 x (by omega) (by omega)

/-- Certified small-prime test via `B * B > p` and `noDivisorIn p 2 (B - 2)`. -/
theorem isPrimeNat_of_sqrt_scan {p B : Nat} (hp : 1 < p) (hB : p < B * B)
    (hscan : noDivisorIn p 2 (B - 2) = true) : IsPrimeNat p := by
  refine ⟨hp, fun d hd1 hdp hdvd => ?_⟩
  rcases hdvd with ⟨q, hq_eq⟩
  have hq1 : 1 < q := by
    by_cases hle : q ≤ 1
    · have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    · omega
  by_cases hdB : d < B
  · exact noDivisorIn_sound p 2 (B - 2) hscan d (by omega) (by omega) ⟨q, hq_eq⟩
  · have hqB : q < B := by
      apply Classical.byContradiction
      intro hnot
      have hmul : B * B ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact noDivisorIn_sound p 2 (B - 2) hscan q (by omega) (by omega) ⟨d, by rw [Nat.mul_comm]; exact hq_eq⟩

private theorem prime_2 : IsPrimeNat 2 := ⟨by omega, fun d hd1 hd2 => by omega⟩
private theorem prime_5 : IsPrimeNat 5 := isPrimeNat_of_sqrt_scan (B := 3) (by omega) (by omega) (by decide)
private theorem prime_6553 : IsPrimeNat 6553 :=
  isPrimeNat_of_sqrt_scan (B := 81) (by omega) (by omega) (by decide +kernel)
private theorem prime_32771 : IsPrimeNat 32771 :=
  isPrimeNat_of_sqrt_scan (B := 182) (by omega) (by omega) (by decide +kernel)

/-- Gauss's descent proof of Euclid's Lemma: if `IsPrimeNat p` and `p ∣ x * y`, then `p ∣ x ∨ p ∣ y`. -/
private theorem prime_dvd_mul {p : Nat} (hp : IsPrimeNat p) :
    ∀ {x y : Nat}, p ∣ x * y → p ∣ x ∨ p ∣ y := by
  intro x y hxy
  by_cases hy : p ∣ y
  · exact Or.inr hy
  · left
    -- Enough to show `(x % p) = 0`; descend on `r < p` satisfying `p ∣ r * y`.
    have hdesc : ∀ n : Nat, ∀ r < n, r < p → p ∣ r * y → r = 0 := by
      intro n
      induction n with
      | zero => intro r hr; omega
      | succ n ih =>
        intro r hrn hrp hry
        by_cases hr0 : r = 0
        · exact hr0
        · by_cases hr1 : r = 1
          · subst hr1; simp at hry; exact absurd hry hy
          · have hndvd : ¬ (r ∣ p) := hp.2 r (by omega) hrp
            have hrem_pos : 0 < p % r := by
              have := Nat.div_add_mod p r
              by_cases h0 : p % r = 0
              · exfalso; exact hndvd ⟨p / r, by omega⟩
              · omega
            have hrem_lt : p % r < r := Nat.mod_lt p (by omega)
            have hdiv := Nat.div_add_mod p r
            -- (p % r) * y + (r * y) * (p / r) = p * y
            have heq : (p % r) * y + (r * y) * (p / r) = p * y := by
              calc
                (p % r) * y + (r * y) * (p / r)
                  = (r * (p / r) + p % r) * y := by
                    rw [Nat.add_mul, Nat.mul_right_comm r y (p / r)]; omega
                _ = p * y := by rw [hdiv]
            obtain ⟨k, hk⟩ := hry
            have hrem_dvd : p ∣ (p % r) * y := by
              refine ⟨y - k * (p / r), ?_⟩
              have hle : (r * y) * (p / r) ≤ p * y := by omega
              rw [hk, Nat.mul_assoc] at heq hle
              rw [Nat.mul_sub_left_distrib]
              omega
            have h0 := ih (p % r) (by omega) (by omega) hrem_dvd
            omega
    have hmod_dvd : p ∣ (x % p) * y := by
      have hx := Nat.div_add_mod x p
      obtain ⟨c, hc⟩ := hxy
      have heq : p * ((x / p) * y) + (x % p) * y = p * c := by
        calc
          p * ((x / p) * y) + (x % p) * y
            = (p * (x / p) + x % p) * y := by rw [Nat.add_mul, Nat.mul_assoc]
          _ = x * y := by rw [hx]
          _ = p * c := hc
      refine ⟨c - (x / p) * y, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hp_pos : 0 < p := by have := hp.1; omega
    have hrem0 := hdesc p (x % p) (Nat.mod_lt x hp_pos) (Nat.mod_lt x hp_pos) hmod_dvd
    exact ⟨x / p, by have := Nat.div_add_mod x p; omega⟩

private theorem prime_dvd_pow {p a : Nat} (hp : IsPrimeNat p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0, h => by
    rw [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by omega) h
    have hp1 := hp.1
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_dvd_pow hp k h1
    · exact h2

/-- Find the smallest divisor `≥ start` within `fuel` steps (`n` if none). -/
private def leastDivFrom (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | d, fuel + 1 => if n % d = 0 then d else leastDivFrom n (d + 1) fuel

private theorem leastDivFrom_spec (n : Nat) : ∀ (d fuel : Nat),
    d ≤ n → n ≤ d + fuel →
    (d ≤ leastDivFrom n d fuel ∧ leastDivFrom n d fuel ∣ n ∧
      ∀ x : Nat, d ≤ x → x < leastDivFrom n d fuel → ¬ (x ∣ n))
  | d, 0, hdn, hnf => by
    have hd_eq : d = n := by omega
    subst hd_eq
    dsimp only [leastDivFrom]
    exact ⟨Nat.le_refl _, Nat.dvd_refl _, fun _ h1 h2 => by omega⟩
  | d, fuel + 1, hdn, hnf => by
    simp only [leastDivFrom]
    by_cases hmod : n % d = 0
    · simp only [hmod, ↓reduceIte]
      exact ⟨Nat.le_refl _, ⟨n / d, by have := Nat.div_add_mod n d; omega⟩, fun _ h1 h2 => by omega⟩
    · simp only [hmod, ↓reduceIte]
      have hd_lt : d < n := by
        by_cases heq : d = n
        · subst heq; simp at hmod
        · omega
      obtain ⟨h1, h2, h3⟩ := leastDivFrom_spec n (d + 1) fuel (by omega) (by omega)
      refine ⟨by omega, h2, fun x hx1 hx2 => ?_⟩
      by_cases hxd : x = d
      · subst hxd
        rintro ⟨c, rfl⟩
        simp at hmod
      · exact h3 x (by omega) hx2

/-- Every `Q > 1` has a prime divisor `p ∣ Q`. -/
private theorem exists_prime_dvd {Q : Nat} (hQ : 1 < Q) : ∃ p : Nat, IsPrimeNat p ∧ p ∣ Q := by
  let p := leastDivFrom Q 2 (Q - 2)
  obtain ⟨hp2, hpdvd, hpmin⟩ := leastDivFrom_spec Q 2 (Q - 2) (by omega) (by omega)
  refine ⟨p, ⟨by omega, fun x hx1 hxp hxdvd => ?_⟩, hpdvd⟩
  exact hpmin x (by omega) hxp (Nat.dvd_trans hxdvd hpdvd)

private theorem pow_mul_mod_one {a m d : Nat} (hm : (natPow a m) % d = 1) (hd1 : 1 < d) :
    ∀ q : Nat, (natPow a (m * q)) % d = 1
  | 0 => by simp [natPow_zero, Nat.mod_eq_of_lt hd1]
  | q + 1 => by
    rw [Nat.mul_succ, natPow_add, Nat.mul_mod, pow_mul_mod_one hm hd1 q, hm]
    simp [Nat.mod_eq_of_lt hd1]

private theorem unit_cancel_pow_mod {a E d i : Nat} (hd1 : 1 < d) (hE : 1 ≤ E)
    (h1 : (natPow a E) % d = 1) : (((natPow a (E - 1)) ^ i) * (natPow a i)) % d = 1 := by
  have hau : ((natPow a (E - 1)) * a) % d = 1 := by
    have hE_eq : (E - 1) + 1 = E := by omega
    rw [← natPow_succ, hE_eq, h1]
  induction i with
  | zero => simp [natPow_zero, Nat.mod_eq_of_lt hd1]
  | succ i ih =>
    have heq : ((natPow a (E - 1)) ^ (i + 1)) * (natPow a (i + 1)) =
        (((natPow a (E - 1)) ^ i) * (natPow a i)) * ((natPow a (E - 1)) * a) := by
      rw [Nat.pow_succ, natPow_succ]
      calc
        (natPow a (E - 1)) ^ i * natPow a (E - 1) * (natPow a i * a)
          = (natPow a (E - 1)) ^ i * (natPow a (E - 1) * (natPow a i * a)) := Nat.mul_assoc _ _ _
        _ = (natPow a (E - 1)) ^ i * (natPow a i * (natPow a (E - 1) * a)) := by
          rw [← Nat.mul_assoc (natPow a (E - 1)), Nat.mul_comm (natPow a (E - 1)) (natPow a i), Nat.mul_assoc]
        _ = ((natPow a (E - 1)) ^ i * natPow a i) * (natPow a (E - 1) * a) := (Nat.mul_assoc _ _ _).symm
    rw [heq, Nat.mul_mod, ih, hau]
    simp [Nat.mod_eq_of_lt hd1]

/-- Any unit `a` mod `d > 1` (`a^E % d = 1`) has a positive exponent `1 ≤ k < d` with `a^k % d = 1`
    (proved directly by Pigeonhole on the `d` powers into `d - 1` nonzero residues — zero FLT needed!). -/
private theorem exists_order_lt_divisor {a E d : Nat} (hd1 : 1 < d) (hE : 1 ≤ E)
    (h1 : (natPow a E) % d = 1) : ∃ k : Nat, 1 ≤ k ∧ k < d ∧ (natPow a k) % d = 1 := by
  have hnz : ∀ i : Nat, (natPow a i) % d ≠ 0 := by
    intro i hz
    have hcan := unit_cancel_pow_mod hd1 hE h1 (i := i)
    rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod] at hcan
    omega
  let m := d - 1
  have hd_eq : m + 1 = d := by omega
  let f : Fin (m + 1) → Fin m := fun i =>
    have hlt : (natPow a i.val) % d < d := Nat.mod_lt _ (by omega)
    have hpos : 0 < (natPow a i.val) % d := Nat.pos_of_ne_zero (hnz i.val)
    ⟨(natPow a i.val) % d - 1, by omega⟩
  obtain ⟨i, j, hij, hfeq⟩ := fin_pigeonhole m f
  have hval := congrArg Fin.val hfeq
  dsimp only [f] at hval
  have hi_pos : 0 < (natPow a i.val) % d := Nat.pos_of_ne_zero (hnz i.val)
  have hj_pos : 0 < (natPow a j.val) % d := Nat.pos_of_ne_zero (hnz j.val)
  have hmod_eq : (natPow a i.val) % d = (natPow a j.val) % d := by omega
  let k := j.val - i.val
  refine ⟨k, by omega, by omega, ?_⟩
  have hj_split : j.val = i.val + k := by omega
  have hcan := unit_cancel_pow_mod hd1 hE h1 (i := i.val)
  have hmul : (((natPow a (E - 1)) ^ i.val) * (natPow a j.val)) % d = 1 := by
    rw [Nat.mul_mod, ← hmod_eq, ← Nat.mul_mod, hcan]
  rw [hj_split, natPow_add, ← Nat.mul_assoc, Nat.mul_mod, hcan, Nat.one_mul, Nat.mod_mod] at hmul
  exact hmul

/-- Least positive exponent scan in `[start, start + fuel]`. -/
private def leastOrderFrom (a d : Nat) : Nat → Nat → Nat
  | start, 0 => start
  | start, fuel + 1 => if (natPow a start) % d = 1 then start else leastOrderFrom a d (start + 1) fuel

private theorem leastOrderFrom_spec (a d : Nat) : ∀ (st fuel k : Nat),
    st ≤ k → k ≤ st + fuel → (natPow a k) % d = 1 →
    (st ≤ leastOrderFrom a d st fuel ∧
     leastOrderFrom a d st fuel ≤ k ∧
     (natPow a (leastOrderFrom a d st fuel)) % d = 1 ∧
     ∀ x : Nat, st ≤ x → x < leastOrderFrom a d st fuel → (natPow a x) % d ≠ 1)
  | st, 0, k, h1, h2, hk => by
    have heq : st = k := by omega
    subst heq
    dsimp only [leastOrderFrom]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hk, fun _ hx1 hx2 => by omega⟩
  | st, fuel + 1, k, h1, h2, hk => by
    simp only [leastOrderFrom]
    by_cases hst : (natPow a st) % d = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hst h)]
      exact ⟨Nat.le_refl _, h1, hst, fun _ hx1 hx2 => by omega⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hst)]
      have hlt : st < k := by by_cases he : st = k; { subst he; exact absurd hk hst }; omega
      obtain ⟨g1, g2, g3, g4⟩ := leastOrderFrom_spec a d (st + 1) fuel k (by omega) (by omega) hk
      refine ⟨by omega, g2, g3, fun x hx1 hx2 => ?_⟩
      by_cases hxs : x = st
      · subst hxs; exact hst
      · exact g4 x (by omega) hx2

/-- **Genuine Lucas Primality Theorem for `qStream58 = 288230373735792641`** (`0` external axioms):
    Using the complete prime factorization `qStream58 - 1 = 2^28 * 5 * 6553 * 32771` and primitive
    root witness `a = 6`, no `1 < d < qStream58` divides `qStream58`. -/
theorem qStream58_prime : IsPrimeNat qStream58 := by
  have hN1_fact : qStream58 - 1 = 2 ^ 28 * 5 * 6553 * 32771 := by decide
  have hf_all : powModFuel 60 6 (qStream58 - 1) qStream58 = 1 := by decide +kernel
  have hf_2 : 1 < powModFuel 60 6 ((qStream58 - 1) / 2) qStream58 ∧
      Nat.gcd (powModFuel 60 6 ((qStream58 - 1) / 2) qStream58 - 1) qStream58 = 1 := by decide +kernel
  have hf_5 : 1 < powModFuel 60 6 ((qStream58 - 1) / 5) qStream58 ∧
      Nat.gcd (powModFuel 60 6 ((qStream58 - 1) / 5) qStream58 - 1) qStream58 = 1 := by decide +kernel
  have hf_6553 : 1 < powModFuel 60 6 ((qStream58 - 1) / 6553) qStream58 ∧
      Nat.gcd (powModFuel 60 6 ((qStream58 - 1) / 6553) qStream58 - 1) qStream58 = 1 := by decide +kernel
  have hf_32771 : 1 < powModFuel 60 6 ((qStream58 - 1) / 32771) qStream58 ∧
      Nat.gcd (powModFuel 60 6 ((qStream58 - 1) / 32771) qStream58 - 1) qStream58 = 1 := by decide +kernel
  refine ⟨by unfold qStream58; omega, fun d hd1 hdN hdvd => ?_⟩
  have h1_N : (natPow 6 (qStream58 - 1)) % qStream58 = 1 := by
    rw [← powModFuel_eq 60 6 (qStream58 - 1) qStream58 (by unfold qStream58; omega)]
    exact hf_all
  have h1_d : (natPow 6 (qStream58 - 1)) % d = 1 := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, h1_N, Nat.mod_eq_of_lt hd1]
  obtain ⟨k, hk1, hkd, hk_mod⟩ :=
    exists_order_lt_divisor hd1 (by unfold qStream58; omega) h1_d
  let m := leastOrderFrom 6 d 1 (k - 1)
  obtain ⟨hm1, hmk, hm_mod, hm_min⟩ := leastOrderFrom_spec 6 d 1 (k - 1) k hk1 (by omega) hk_mod
  -- Show `m ∣ qStream58 - 1`
  have hm_dvd : m ∣ (qStream58 - 1) := by
    have hdiv := Nat.div_add_mod (qStream58 - 1) m
    have hrem_mod : (natPow 6 ((qStream58 - 1) % m)) % d = 1 := by
      have hsplit : (natPow 6 (m * ((qStream58 - 1) / m) + (qStream58 - 1) % m)) % d = 1 := by
        rwa [hdiv]
      rw [natPow_add, Nat.mul_mod, pow_mul_mod_one hm_mod hd1, Nat.one_mul, Nat.mod_mod] at hsplit
      exact hsplit
    by_cases hr0 : (qStream58 - 1) % m = 0
    · exact ⟨(qStream58 - 1) / m, by omega⟩
    · exfalso
      exact hm_min ((qStream58 - 1) % m) (by omega) (Nat.mod_lt _ (by omega)) hrem_mod
  obtain ⟨Q, hQ_eq⟩ := hm_dvd
  have hQ_gt1 : 1 < Q := by
    by_cases hle : Q ≤ 1
    · have : Q = 0 ∨ Q = 1 := by omega
      rcases this with rfl | rfl <;> (unfold qStream58 at *; omega)
    · omega
  obtain ⟨p, hp_prime, hp_dvd_Q⟩ := exists_prime_dvd hQ_gt1
  -- Since `p` is prime and divides `qStream58 - 1 = 2^28 * 5 * 6553 * 32771`, `p ∈ {2, 5, 6553, 32771}`!
  have hp_dvd_M : p ∣ (2 ^ 28 * 5 * 6553 * 32771) := by
    rw [← hN1_fact, hQ_eq]
    exact Nat.dvd_trans hp_dvd_Q ⟨m, Nat.mul_comm m Q⟩
  have hp_cases : p = 2 ∨ p = 5 ∨ p = 6553 ∨ p = 32771 := by
    rcases prime_dvd_mul hp_prime hp_dvd_M with h123 | h32771
    · rcases prime_dvd_mul hp_prime h123 with h12 | h6553
      · rcases prime_dvd_mul hp_prime h12 with h2pow | h5
        · have h2 := prime_dvd_pow hp_prime 28 h2pow
          left
          by_cases heq : p = 2
          · exact heq
          · exfalso; exact prime_2.2 p hp_prime.1 (by have := Nat.le_of_dvd (by omega) h2; omega) h2
        · right; left
          by_cases heq : p = 5
          · exact heq
          · exfalso; exact prime_5.2 p hp_prime.1 (by have := Nat.le_of_dvd (by omega) h5; omega) h5
      · right; right; left
        by_cases heq : p = 6553
        · exact heq
        · exfalso; exact prime_6553.2 p hp_prime.1 (by have := Nat.le_of_dvd (by omega) h6553; omega) h6553
    · right; right; right
      by_cases heq : p = 32771
      · exact heq
      · exfalso; exact prime_32771.2 p hp_prime.1 (by have := Nat.le_of_dvd (by omega) h32771; omega) h32771
  -- For whichever `p`, `m ∣ (qStream58 - 1) / p`, forcing `d ∣ gcd(w_p - 1, qStream58) = 1`, contradiction!
  obtain ⟨c, rfl⟩ := hp_dvd_Q
  have hm_dvd_cof : m ∣ (qStream58 - 1) / p := by
    have hp_pos : 0 < p := by have := hp_prime.1; omega
    have hmul : qStream58 - 1 = (m * c) * p := by
      rw [hQ_eq, Nat.mul_comm p c, ← Nat.mul_assoc]
    rw [hmul, Nat.mul_div_cancel _ hp_pos]
    exact ⟨c, rfl⟩
  have hN_lt60 : qStream58 - 1 < 2 ^ 60 := by decide
  have hcheck : ∀ q : Nat, q = p →
      1 < powModFuel 60 6 ((qStream58 - 1) / q) qStream58 ∧
      Nat.gcd (powModFuel 60 6 ((qStream58 - 1) / q) qStream58 - 1) qStream58 = 1 → False := by
    intro q hqp ⟨hw_gt1, hgcd1⟩
    subst hqp
    obtain ⟨u, hu⟩ := hm_dvd_cof
    let w := powModFuel 60 6 ((qStream58 - 1) / q) qStream58
    have hw_eq : w = (natPow 6 ((qStream58 - 1) / q)) % qStream58 :=
      powModFuel_eq 60 6 ((qStream58 - 1) / q) qStream58
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt60)
    have hw_mod_d : w % d = 1 := by
      rw [hw_eq, Nat.mod_mod_of_dvd _ hdvd, hu, pow_mul_mod_one hm_mod hd1 u]
    have hd_dvd_w1 : d ∣ (w - 1) := by
      have hdiv := Nat.div_add_mod w d
      rw [hw_mod_d] at hdiv
      exact ⟨w / d, by omega⟩
    have hd_dvd_1 : d ∣ 1 := hgcd1 ▸ Nat.dvd_gcd hd_dvd_w1 hdvd
    have := Nat.le_of_dvd (by omega) hd_dvd_1
    omega
  rcases hp_cases with rfl | rfl | rfl | rfl
  · exact hcheck 2 rfl hf_2
  · exact hcheck 5 rfl hf_5
  · exact hcheck 6553 rfl hf_6553
  · exact hcheck 32771 rfl hf_32771

end PrimalityAndPigeonhole

/-- The ring and gadget shape of a `StreamReinsPIRe-PTQ1` deployment. -/
structure StreamShape where
  n : Nat
  qBits : Nat
  zBits : Nat
  ell : Nat

/-- Canonical 58-bit `Everyday80` shape (`n = 2048, qBits = 58, zBits = 8, ell = 8`). -/
def everyday80 : StreamShape := ⟨2048, 58, 8, 8⟩

/-- Canonical 58-bit `Standard128` shape (`n = 4096, qBits = 58, zBits = 8, ell = 8`). -/
def standard128 : StreamShape := ⟨4096, 58, 8, 8⟩

/-- Legacy 54-bit reference shapes retained for wire-overhead comparisons. -/
def everyday80Legacy54 : StreamShape := ⟨2048, 54, 14, 4⟩
def standard128Legacy54 : StreamShape := ⟨4096, 54, 14, 4⟩

/-- Bytes of one direct sketch: `tau` packing probes of `ell` ring elements and `tau` scan vectors of `K` residues,
each residue at `qBits` bits. -/
def sketchBytes (s : StreamShape) (tau k : Nat) : Nat := (tau * (s.ell * s.n + k) * s.qBits + 7) / 8

/-- Bytes of `rows x nCols` live coefficients of `b*` at `qBits` bits. -/
def responseBytes (s : StreamShape) (rows nCols : Nat) : Nat := (rows * nCols * s.qBits + 7) / 8

/-- The unpacked response being replaced: `Y5` at 5 bytes, `Z` at 3 bytes and `b*` at `qBits` bits, per column. -/
def legacyBitsPerCol (s : StreamShape) : Nat := 8 * (5 + 3) + s.qBits

theorem ev80_response_per_col : responseBytes everyday80 1 8 = 58 := by decide
theorem std128_response_per_col : responseBytes standard128 1 8 = 58 := by decide
theorem ev80_legacy_over_direct : legacyBitsPerCol everyday80 = 122 ∧ everyday80.qBits = 58 := by decide
theorem std128_legacy_over_direct : legacyBitsPerCol standard128 = 122 ∧ standard128.qBits = 58 := by decide
theorem ev80_sketch_bytes (k : Nat) : sketchBytes everyday80 2 k = (2 * (8 * 2048 + k) * 58 + 7) / 8 := rfl
theorem ev80_sketch_5120 : sketchBytes everyday80 2 5120 = 311_808 := by decide
theorem std128_sketch_5120 : sketchBytes standard128 2 5120 = 549_376 := by decide

/-! ## 8. Simply-Transitive Galois Group & Negacyclic NTT `H'_W` Extractor (`S5` §1.3) -/

section SimplyTransitiveNtt

private theorem mod_two_mul_odd {x n : Nat} (hx : x % 2 = 1) : (x % (2 * n)) % 2 = 1 := by
  rw [Nat.mod_mod_of_dvd x ⟨n, rfl⟩, hx]

private theorem mod_two_mul_pos_of_odd {x n : Nat} (hx : x % 2 = 1) : 0 < x % (2 * n) := by
  have := mod_two_mul_odd (n := n) hx
  omega

/-- Lifting-the-Exponent (LTE) at `2` for `5^(2^m)`: `5^(2^m) = 1 + u_m * 2^(m + 2)` with `u_m` odd. -/
theorem five_pow_two_pow : ∀ m : Nat, ∃ u : Nat, u % 2 = 1 ∧ 5 ^ (2 ^ m) = 1 + u * 2 ^ (m + 2)
  | 0 => ⟨1, by decide, by decide⟩
  | m + 1 => by
    obtain ⟨u, hu_odd, hu_eq⟩ := five_pow_two_pow m
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    refine ⟨u + u * u * 2 ^ (m + 1), ?_, ?_⟩
    · have heven : (u * u * 2 ^ (m + 1)) % 2 = 0 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      omega
    · have hlhs : 5 ^ (2 ^ (m + 1)) = (1 + u * 2 ^ (m + 2)) * (1 + u * 2 ^ (m + 2)) := by
        rw [hpow2, Nat.pow_add, hu_eq]
      rw [hlhs]
      have hm3 : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
        have : m + 1 + 2 = (m + 2) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hm_sq : 2 ^ (m + 2) * 2 ^ (m + 2) = 2 ^ (m + 1) * 2 ^ (m + 1 + 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        exact congrArg (2 ^ ·) (by omega)
      calc
        (1 + u * 2 ^ (m + 2)) * (1 + u * 2 ^ (m + 2))
          = 1 + 2 * (u * 2 ^ (m + 2)) + (u * u) * (2 ^ (m + 2) * 2 ^ (m + 2)) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            have hmid : (u * 2 ^ (m + 2)) * (u * 2 ^ (m + 2)) =
                (u * u) * (2 ^ (m + 2) * 2 ^ (m + 2)) := by
              calc
                (u * 2 ^ (m + 2)) * (u * 2 ^ (m + 2))
                  = u * (2 ^ (m + 2) * (u * 2 ^ (m + 2))) := Nat.mul_assoc _ _ _
                _ = u * ((2 ^ (m + 2) * u) * 2 ^ (m + 2)) := by rw [← Nat.mul_assoc (2 ^ (m + 2)) u]
                _ = u * ((u * 2 ^ (m + 2)) * 2 ^ (m + 2)) := by rw [Nat.mul_comm (2 ^ (m + 2)) u]
                _ = u * (u * (2 ^ (m + 2) * 2 ^ (m + 2))) := by rw [Nat.mul_assoc u (2 ^ (m + 2))]
                _ = (u * u) * (2 ^ (m + 2) * 2 ^ (m + 2)) := (Nat.mul_assoc _ _ _).symm
            rw [hmid]
            omega
        _ = 1 + u * 2 ^ (m + 1 + 2) + (u * u * 2 ^ (m + 1)) * 2 ^ (m + 1 + 2) := by
            rw [hm_sq, ← Nat.mul_assoc (u * u), hm3]
            have : 2 * (u * 2 ^ (m + 2)) = u * (2 * 2 ^ (m + 2)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 u, Nat.mul_assoc]
            rw [this]
        _ = 1 + (u + u * u * 2 ^ (m + 1)) * 2 ^ (m + 1 + 2) := by
            rw [Nat.add_mul, ← Nat.add_assoc]

theorem five_pow_mod_four : ∀ j : Nat, (5 ^ j) % 4 = 1
  | 0 => rfl
  | j + 1 => by rw [Nat.pow_succ, Nat.mul_mod, five_pow_mod_four j]

theorem five_pow_mod_two (j : Nat) : (5 ^ j) % 2 = 1 := by
  have := five_pow_mod_four j
  omega

/-- Exact valuation of `5^(2^m * q) mod 2^(m + 3)` for odd `q`: always `1 + 2^(m + 2)`. -/
theorem five_pow_two_pow_mul_odd_mod (m : Nat) :
    ∀ q : Nat, q % 2 = 1 → (5 ^ (2 ^ m * q)) % 2 ^ (m + 3) = 1 + 2 ^ (m + 2) := by
  obtain ⟨u, hu_odd, hu_eq⟩ := five_pow_two_pow m
  have hm3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
    have : m + 3 = (m + 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hm2_ge4 : 4 ≤ 2 ^ (m + 2) := by
    have h4 : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [Nat.pow_add]
    have hp : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have h1_lt : 1 < 2 ^ (m + 3) := by rw [hm3]; omega
  have h1p_lt : 1 + 2 ^ (m + 2) < 2 ^ (m + 3) := by rw [hm3]; omega
  have hbase : (5 ^ (2 ^ m)) % 2 ^ (m + 3) = 1 + 2 ^ (m + 2) := by
    have hu_split : u = 2 * (u / 2) + 1 := by omega
    rw [hu_eq, hu_split, Nat.add_mul, Nat.one_mul]
    have hmul : (2 * (u / 2)) * 2 ^ (m + 2) = 2 ^ (m + 3) * (u / 2) := by
      rw [hm3, Nat.mul_assoc, Nat.mul_comm (u / 2) (2 ^ (m + 2)), ← Nat.mul_assoc]
    have hcomm : 1 + (2 ^ (m + 3) * (u / 2) + 2 ^ (m + 2)) = (1 + 2 ^ (m + 2)) + 2 ^ (m + 3) * (u / 2) := by
      rw [Nat.add_comm (2 ^ (m + 3) * (u / 2)) (2 ^ (m + 2)), Nat.add_assoc]
    rw [hmul, hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1p_lt]
  have hsq : ((1 + 2 ^ (m + 2)) * (1 + 2 ^ (m + 2))) % 2 ^ (m + 3) = 1 := by
    have hexp : (1 + 2 ^ (m + 2)) * (1 + 2 ^ (m + 2)) =
        1 + 2 ^ (m + 3) * (1 + 2 ^ (m + 1)) := by
      have h22 : 2 ^ (m + 2) * 2 ^ (m + 2) = 2 ^ (m + 3) * 2 ^ (m + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        exact congrArg (2 ^ ·) (by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      rw [h22, hm3]
      omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1_lt]
  have hsq_pow : ((1 + 2 ^ (m + 2)) ^ 2) % 2 ^ (m + 3) = 1 := by
    have hp2 : (1 + 2 ^ (m + 2)) ^ 2 = (1 + 2 ^ (m + 2)) * (1 + 2 ^ (m + 2)) := by
      rw [Nat.pow_succ (1 + 2 ^ (m + 2)) 1, Nat.pow_one]
    rw [hp2, hsq]
  have hpair : ∀ t : Nat, ((1 + 2 ^ (m + 2)) ^ (2 * t)) % 2 ^ (m + 3) = 1 := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt h1_lt]
    | succ t ih =>
      have he : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [he, Nat.pow_add (1 + 2 ^ (m + 2)) (2 * t) 2, Nat.mul_mod, ih, hsq_pow]
      simp [Nat.mod_eq_of_lt h1_lt]
  intro q hq
  have hq_eq : q = 2 * (q / 2) + 1 := by omega
  rw [Nat.pow_mul, Nat.pow_mod, hbase, hq_eq, Nat.pow_succ (1 + 2 ^ (m + 2)) (2 * (q / 2)),
      Nat.mul_mod, hpair (q / 2), Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt h1p_lt]

/-- Factor any positive integer `d > 0` as `2^m * q` with `q` odd. -/
private theorem exists_two_pow_mul_odd : ∀ (n d : Nat), d ≤ n → 0 < d →
    ∃ m q : Nat, q % 2 = 1 ∧ d = 2 ^ m * q
  | 0, d, hdn, hd0 => by omega
  | n + 1, d, hdn, hd0 => by
    by_cases hodd : d % 2 = 1
    · exact ⟨0, d, hodd, by simp⟩
    · have heven : d % 2 = 0 := by omega
      have hd_half_pos : 0 < d / 2 := by omega
      have hd_half_le : d / 2 ≤ n := by omega
      obtain ⟨m, q, hq_odd, h_eq⟩ := exists_two_pow_mul_odd n (d / 2) hd_half_le hd_half_pos
      refine ⟨m + 1, q, hq_odd, ?_⟩
      have hd2 : 2 * (d / 2) = d := by have := Nat.div_add_mod d 2; omega
      rw [Nat.pow_succ, show 2 ^ m * 2 * q = 2 * (2 ^ m * q) by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc], ← h_eq, hd2]

/-- Map `(b, j) ∈ Bool × Fin (n / 2)` to `(if b then -5^j else 5^j) mod 2n` in `[0, 2n)`. -/
def galoisResidue (n : Nat) (b : Bool) (j : Fin (n / 2)) : Nat :=
  if b then (2 * n - (5 ^ j.val) % (2 * n)) % (2 * n)
  else (5 ^ j.val) % (2 * n)

/-- Equivalent `Int` formulation `((if b then -5^j else 5^j) % 2n).toNat`. -/
theorem galoisResidue_eq_int_emod {n : Nat} (hn : 0 < n) (b : Bool) (j : Fin (n / 2)) :
    (galoisResidue n b j : Int) =
      (if b then -(((5 ^ j.val : Nat) : Int)) else ((5 ^ j.val : Nat) : Int)) % (2 * (n : Int)) := by
  unfold galoisResidue
  have h2n_pos : 0 < 2 * n := by omega
  let r := (5 ^ j.val) % (2 * n)
  have hr_lt : r < 2 * n := Nat.mod_lt _ h2n_pos
  have hr_odd : r % 2 = 1 := mod_two_mul_odd (five_pow_mod_two j.val)
  have hr_pos : 0 < r := by omega
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Int.natCast_emod (5 ^ j.val) (2 * n)).symm
  | true =>
    simp only [↓reduceIte]
    have hsub_lt : 2 * n - r < 2 * n := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    have hdiv : 2 * n * ((5 ^ j.val) / (2 * n)) + r = 5 ^ j.val := Nat.div_add_mod (5 ^ j.val) (2 * n)
    let q := (5 ^ j.val) / (2 * n)
    have hsub_add : (2 * n - r) + r = 2 * n := Nat.sub_add_cancel (Nat.le_of_lt hr_lt)
    have hint : -(((5 ^ j.val : Nat) : Int)) =
        (-(q : Int) - 1) * (2 * (n : Int)) + ((2 * n - r : Nat) : Int) := by
      have h1 : ((5 ^ j.val : Nat) : Int) = ((2 * n : Nat) : Int) * (q : Int) + (r : Int) := by
        conv => lhs; rw [← hdiv]
        rw [Int.natCast_add, Int.natCast_mul]
      have h2 : ((2 * n - r : Nat) : Int) + (r : Int) = ((2 * n : Nat) : Int) := by
        rw [← Int.natCast_add, hsub_add]
      have h3 : ((2 * n : Nat) : Int) = 2 * (n : Int) := by rw [Int.natCast_mul]; rfl
      rw [h1]; grind
    rw [hint, Int.add_comm, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]

theorem galoisResidue_lt_and_mod4 {k : Nat} (hk : 1 ≤ k) (b : Bool) (j : Fin (2 ^ k / 2)) :
    galoisResidue (2 ^ k) b j < 2 * 2 ^ k ∧
    galoisResidue (2 ^ k) b j % 2 = 1 ∧
    galoisResidue (2 ^ k) b j % 4 = (if b then 3 else 1) := by
  have h4_dvd : 4 ∣ 2 * 2 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨2 ^ m, by rw [Nat.pow_succ]; omega⟩
  have h2n_pos : 0 < 2 * 2 ^ k := by have := Nat.two_pow_pos k; omega
  let r := (5 ^ j.val) % (2 * 2 ^ k)
  have hr_lt : r < 2 * 2 ^ k := Nat.mod_lt _ h2n_pos
  have hr_mod4 : r % 4 = 1 := by
    dsimp [r]
    rw [Nat.mod_mod_of_dvd _ h4_dvd, five_pow_mod_four]
  unfold galoisResidue
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hr_lt, by omega, hr_mod4⟩
  | true =>
    simp only [↓reduceIte]
    have hr_pos : 0 < r := by omega
    have hsub_lt : 2 * 2 ^ k - r < 2 * 2 ^ k := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    obtain ⟨c, hc⟩ := h4_dvd
    exact ⟨hsub_lt, by omega, by omega⟩

/-- Subtype of odd residues in `Fin (2 * n)`. -/
abbrev OddResidueMod2n (n : Nat) := { y : Fin (2 * n) // y.val % 2 = 1 }

/-- Total Galois residue map `(b, j) ↦ (± 5^j mod 2n)` into the `n` odd residues modulo `2n`. -/
def galoisOddMap {k : Nat} (hk : 1 ≤ k) (p : Bool × Fin (2 ^ k / 2)) : OddResidueMod2n (2 ^ k) :=
  ⟨⟨galoisResidue (2 ^ k) p.1 p.2, (galoisResidue_lt_and_mod4 hk p.1 p.2).1⟩,
   (galoisResidue_lt_and_mod4 hk p.1 p.2).2.1⟩

/-- Injectivity of `5^j mod 2^(k+1)` on `Fin (2^k / 2)`. -/
theorem five_pow_mod_injective {k : Nat} (hk : 1 ≤ k) (j1 j2 : Fin (2 ^ k / 2))
    (heq : (5 ^ j1.val) % (2 * 2 ^ k) = (5 ^ j2.val) % (2 * 2 ^ k)) : j1 = j2 := by
  have half_eq : 2 ^ k / 2 = 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [Nat.pow_succ]
  have hwlog : ∀ (a b : Nat), a < b → b < 2 ^ (k - 1) →
      (5 ^ a) % (2 * 2 ^ k) = (5 ^ b) % (2 * 2 ^ k) → False := by
    intro a b hab hb heq_ab
    let d := b - a
    obtain ⟨m, q, hq_odd, hd_eq⟩ := exists_two_pow_mul_odd d d (Nat.le_refl _) (by omega)
    have hm_lt : m < k - 1 := by
      apply Classical.byContradiction
      intro hnot
      have hm_ge : 2 ^ (k - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have hq_pos : 1 ≤ q := by omega
      have hmul : 2 ^ (k - 1) ≤ 2 ^ m * q := by
        calc
          2 ^ (k - 1) = 2 ^ (k - 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ m * q := Nat.mul_le_mul hm_ge hq_pos
      omega
    have hdvd : 2 ^ (m + 3) ∣ 2 * 2 ^ k := by
      have hk1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hk1]
      have hsplit : k + 1 = (m + 3) + (k - 2 - m) := by omega
      exact ⟨2 ^ (k - 2 - m), by rw [hsplit, Nat.pow_add]⟩
    have hmod_m3 : (5 ^ a) % 2 ^ (m + 3) = (5 ^ b) % 2 ^ (m + 3) := by
      rw [← Nat.mod_mod_of_dvd (5 ^ a) hdvd, heq_ab, Nat.mod_mod_of_dvd (5 ^ b) hdvd]
    have hb_split : b = a + 2 ^ m * q := by omega
    rw [hb_split, Nat.pow_add 5 a (2 ^ m * q), Nat.mul_mod, five_pow_two_pow_mul_odd_mod m q hq_odd] at hmod_m3
    have hm3_eq : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
      have : m + 3 = (m + 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    -- `(5^a % M) * (1 + M/2) ≡ 5^a + M/2 (mod M)` since `5^a` is odd!
    let r := (5 ^ a) % 2 ^ (m + 3)
    have hr_odd : r % 2 = 1 := by
      dsimp [r]; rw [hm3_eq]; exact mod_two_mul_odd (five_pow_mod_two a)
    have hr_lt : r < 2 * 2 ^ (m + 2) := by dsimp [r]; rw [← hm3_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr_prod : (r * (1 + 2 ^ (m + 2))) % (2 * 2 ^ (m + 2)) =
        (r + 2 ^ (m + 2)) % (2 * 2 ^ (m + 2)) := by
      have hr_split : r = 2 * (r / 2) + 1 := by omega
      have hmul : r * 2 ^ (m + 2) = 2 ^ (m + 2) + (2 * 2 ^ (m + 2)) * (r / 2) := by
        conv => lhs; rw [hr_split]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (r / 2) (2 ^ (m + 2)), ← Nat.mul_assoc]
        omega
      rw [Nat.mul_add, Nat.mul_one, hmul,
          show r + (2 ^ (m + 2) + 2 * 2 ^ (m + 2) * (r / 2)) = (r + 2 ^ (m + 2)) + (2 * 2 ^ (m + 2)) * (r / 2) by omega,
          Nat.add_mul_mod_self_left]
    dsimp [r] at hr_prod hr_lt
    rw [hm3_eq] at hr_prod hr_lt hmod_m3
    have hm2_pos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
    rw [hr_prod] at hmod_m3
    generalize (5 ^ a) % (2 * 2 ^ (m + 2)) = rem at hr_lt hmod_m3
    by_cases hhalf : rem < 2 ^ (m + 2)
    · rw [Nat.mod_eq_of_lt (a := rem + 2 ^ (m + 2)) (b := 2 * 2 ^ (m + 2)) (by omega)] at hmod_m3
      omega
    · have hwrap : (rem + 2 ^ (m + 2)) % (2 * 2 ^ (m + 2)) = rem - 2 ^ (m + 2) := by
        have heq_w : rem + 2 ^ (m + 2) = (rem - 2 ^ (m + 2)) + (2 * 2 ^ (m + 2)) * 1 := by omega
        rw [heq_w, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (a := rem - 2 ^ (m + 2)) (b := 2 * 2 ^ (m + 2)) (by omega)]
      rw [hwrap] at hmod_m3
      omega
  by_cases hlt : j1.val < j2.val
  · exfalso; exact hwlog j1.val j2.val hlt (by have := j2.isLt; omega) heq
  · by_cases hgt : j2.val < j1.val
    · exfalso; exact hwlog j2.val j1.val hgt (by have := j1.isLt; omega) heq.symm
    · exact Fin.ext (by omega)

/-- **`galoisOddMap_bijective` (`S5` §1.3 Part 1)**:
    For every `k ≥ 1` (`n = 2^k ≥ 2`), the Galois residue map
    `(b, j) ∈ Bool × Fin (n / 2) ↦ (if b then -5^j else 5^j) mod 2n`
    is a **bijection** (`Injective ∧ Surjective`) onto the `n` odd residues in `Z / 2n Z`! -/
theorem galoisOddMap_bijective {k : Nat} (hk : 1 ≤ k) :
    Function.Injective (galoisOddMap hk) ∧ Function.Surjective (galoisOddMap hk) := by
  have hinj : Function.Injective (galoisOddMap hk) := by
    intro ⟨b1, j1⟩ ⟨b2, j2⟩ heq
    have hval : galoisResidue (2 ^ k) b1 j1 = galoisResidue (2 ^ k) b2 j2 :=
      congrArg (fun x => x.val.val) heq
    have hm1 := (galoisResidue_lt_and_mod4 hk b1 j1).2.2
    have hm2 := (galoisResidue_lt_and_mod4 hk b2 j2).2.2
    have hb_eq : b1 = b2 := by
      rw [hval] at hm1
      cases b1 <;> cases b2 <;> simp at hm1 hm2 <;> try rfl
      all_goals omega
    subst hb_eq
    cases b1 with
    | false =>
      unfold galoisResidue at hval
      simp only [Bool.false_eq_true, ↓reduceIte] at hval
      exact congrArg (false, ·) (five_pow_mod_injective hk j1 j2 hval)
    | true =>
      unfold galoisResidue at hval
      simp only [↓reduceIte] at hval
      have h2n_pos : 0 < 2 * 2 ^ k := by have := Nat.two_pow_pos k; omega
      let r1 := (5 ^ j1.val) % (2 * 2 ^ k)
      let r2 := (5 ^ j2.val) % (2 * 2 ^ k)
      have hr1_pos : 0 < r1 := mod_two_mul_pos_of_odd (five_pow_mod_two j1.val)
      have hr2_pos : 0 < r2 := mod_two_mul_pos_of_odd (five_pow_mod_two j2.val)
      have hr1_lt : r1 < 2 * 2 ^ k := Nat.mod_lt (5 ^ j1.val) h2n_pos
      have hr2_lt : r2 < 2 * 2 ^ k := Nat.mod_lt (5 ^ j2.val) h2n_pos
      change (2 * 2 ^ k - r1) % (2 * 2 ^ k) = (2 * 2 ^ k - r2) % (2 * 2 ^ k) at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      have hr_eq : r1 = r2 := by omega
      exact congrArg (true, ·) (five_pow_mod_injective hk j1 j2 hr_eq)
  refine ⟨hinj, ?_⟩
  -- Transport injectivity across `Fin (2^k) ↔ Bool × Fin (2^k / 2)` and `OddResidueMod2n (2^k) ↔ Fin (2^k)`
  have hhalf2 : 2 * (2 ^ k / 2) = 2 ^ k := by
    have : k = (k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  let decodeDom : Fin (2 ^ k) → Bool × Fin (2 ^ k / 2) := fun x =>
    if hx : x.val < 2 ^ k / 2 then (false, ⟨x.val, hx⟩)
    else (true, ⟨x.val - 2 ^ k / 2, by omega⟩)
  have hdec_inj : Function.Injective decodeDom := by
    intro x1 x2 hd
    dsimp only [decodeDom] at hd
    by_cases h1 : x1.val < 2 ^ k / 2 <;> by_cases h2 : x2.val < 2 ^ k / 2 <;>
      simp [h1, h2] at hd
    · exact Fin.ext hd
    · exact Fin.ext (by omega)
  let encodeCod : OddResidueMod2n (2 ^ k) → Fin (2 ^ k) := fun y =>
    ⟨y.val.val / 2, by have := y.val.isLt; omega⟩
  have henc_inj : Function.Injective encodeCod := by
    intro y1 y2 he
    have hv := congrArg Fin.val he
    dsimp only [encodeCod] at hv
    have hy1 := y1.property
    have hy2 := y2.property
    apply Subtype.ext; apply Fin.ext; omega
  let comp : Fin (2 ^ k) → Fin (2 ^ k) := fun x => encodeCod (galoisOddMap hk (decodeDom x))
  have hcomp_inj : Function.Injective comp :=
    fun x1 x2 hc => hdec_inj (hinj (henc_inj hc))
  have hcomp_surj := fin_surjective_of_injective comp hcomp_inj
  intro y
  obtain ⟨x, hx⟩ := hcomp_surj (encodeCod y)
  exact ⟨decodeDom x, henc_inj hx⟩

/-- Negacyclic NTT slot permutation `π_g(r) = (((2r + 1) * g mod 2n) - 1) / 2` for odd `g`. -/
def nttPerm {n : Nat} (hn : 0 < n) (g : Nat) (hg : g % 2 = 1) (r : Fin n) : Fin n :=
  have hodd : (((2 * r.val + 1) * g) % (2 * n)) % 2 = 1 :=
    mod_two_mul_odd (by rw [Nat.mul_mod]; simp [hg])
  have hlt : ((2 * r.val + 1) * g) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  ⟨(((2 * r.val + 1) * g) % (2 * n) - 1) / 2, by omega⟩

theorem two_mul_nttPerm_add_one {n : Nat} (hn : 0 < n) (g : Nat) (hg : g % 2 = 1) (r : Fin n) :
    2 * (nttPerm hn g hg r).val + 1 = ((2 * r.val + 1) * g) % (2 * n) := by
  unfold nttPerm
  let rem := ((2 * r.val + 1) * g) % (2 * n)
  have hodd : rem % 2 = 1 := mod_two_mul_odd (by rw [Nat.mul_mod]; simp [hg])
  change 2 * ((rem - 1) / 2) + 1 = rem
  omega

private theorem neg_odd_mod_two_n {n g : Nat} (hn : 0 < n) (hg : g % 2 = 1) :
    ((2 * n - g % (2 * n)) % (2 * n)) % 2 = 1 := by
  have hrem_odd : (g % (2 * n)) % 2 = 1 := mod_two_mul_odd hg
  have hrem_lt : g % (2 * n) < 2 * n := Nat.mod_lt g (by omega)
  generalize g % (2 * n) = rem at hrem_odd hrem_lt ⊢
  rw [Nat.mod_eq_of_lt (a := 2 * n - rem) (b := 2 * n) (by omega)]
  omega

/-- Mirror identity: `π_{-g}(r) = n - 1 - π_g(r)` for odd `g` (`gNeg = (2n - g % 2n) % 2n`). -/
theorem nttPerm_neg_eq_mirror {n : Nat} (hn : 0 < n) (g : Nat) (hg : g % 2 = 1) (r : Fin n) :
    let gNeg := (2 * n - g % (2 * n)) % (2 * n)
    have hgNeg : gNeg % 2 = 1 := neg_odd_mod_two_n hn hg
    (nttPerm hn gNeg hgNeg r).val = n - 1 - (nttPerm hn g hg r).val := by
  intro gNeg hgNeg
  have hp := two_mul_nttPerm_add_one hn g hg r
  have hm := two_mul_nttPerm_add_one hn gNeg hgNeg r
  let rem := g % (2 * n)
  have hg_lt : rem < 2 * n := Nat.mod_lt g (by omega : 0 < 2 * n)
  have hg_pos : 0 < rem := mod_two_mul_pos_of_odd hg
  have hgNeg_eq : gNeg = 2 * n - rem := by
    change (2 * n - rem) % (2 * n) = 2 * n - rem
    exact Nat.mod_eq_of_lt (by omega)
  -- Show `(2r + 1)*g % 2n + (2r + 1)*gNeg % 2n = 2n`
  have hsum_mod : (((2 * r.val + 1) * g) % (2 * n) + ((2 * r.val + 1) * gNeg) % (2 * n)) % (2 * n) = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add]
    have hadd : g + gNeg = 2 * n * (g / (2 * n) + 1) := by
      have hdiv : 2 * n * (g / (2 * n)) + rem = g := Nat.div_add_mod g (2 * n)
      rw [hgNeg_eq, Nat.mul_add, Nat.mul_one]
      omega
    rw [hadd, show (2 * r.val + 1) * (2 * n * (g / (2 * n) + 1)) =
      2 * n * ((2 * r.val + 1) * (g / (2 * n) + 1)) by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * r.val + 1) (2 * n), Nat.mul_assoc],
      Nat.mul_mod_right]
  have h1_lt : 2 * (nttPerm hn g hg r).val + 1 < 2 * n := by have := (nttPerm hn g hg r).isLt; omega
  have h2_lt : 2 * (nttPerm hn gNeg hgNeg r).val + 1 < 2 * n := by have := (nttPerm hn gNeg hgNeg r).isLt; omega
  rw [← hp, ← hm] at hsum_mod
  let S := (2 * (nttPerm hn g hg r).val + 1) + (2 * (nttPerm hn gNeg hgNeg r).val + 1)
  have hS_ge2 : 2 ≤ S := by dsimp [S]; omega
  have hS_lt4n : S < 4 * n := by dsimp [S]; omega
  have hsum_exact : S = 2 * n := by
    have hdiv : 2 * n * (S / (2 * n)) + S % (2 * n) = S := Nat.div_add_mod S (2 * n)
    change S % (2 * n) = 0 at hsum_mod
    rw [hsum_mod, Nat.add_zero] at hdiv
    generalize S / (2 * n) = q at hdiv
    match q with
    | 0 => rw [Nat.mul_zero] at hdiv; omega
    | 1 => rw [Nat.mul_one] at hdiv; exact hdiv.symm
    | q' + 2 =>
      rw [Nat.mul_add] at hdiv
      have : 0 ≤ 2 * n * q' := Nat.zero_le _
      omega
  dsimp [S] at hsum_exact
  omega

/-- Every odd integer `u` satisfies `u^(2^m) ≡ 1 (mod 2^(m + 1))` (so `u` is invertible mod `2^(m + 1)`). -/
private theorem odd_pow_two_pow_mod (u : Nat) (hu : u % 2 = 1) :
    ∀ m : Nat, (u ^ (2 ^ m)) % 2 ^ (m + 1) = 1
  | 0 => by simp; omega
  | m + 1 => by
    have ih := odd_pow_two_pow_mod u hu m
    have hdiv := Nat.div_add_mod (u ^ (2 ^ m)) (2 ^ (m + 1))
    rw [ih] at hdiv
    let q := (u ^ (2 ^ m)) / 2 ^ (m + 1)
    have hpow : u ^ (2 ^ (m + 1)) = (2 ^ (m + 1) * q + 1) * (2 ^ (m + 1) * q + 1) := by
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      conv => lhs; rw [h2, Nat.pow_add, ← hdiv]
    have hexp : (2 ^ (m + 1) * q + 1) * (2 ^ (m + 1) * q + 1) =
        1 + 2 ^ (m + 1 + 1) * (q + 2 ^ m * (q * q)) := by
      have hm2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsq : (2 ^ (m + 1) * q) * (2 ^ (m + 1) * q) = 2 ^ (m + 1 + 1) * (2 ^ m * (q * q)) := by
        have hpow_eq : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) * 2 ^ m := by
          rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        calc
          (2 ^ (m + 1) * q) * (2 ^ (m + 1) * q)
            = (2 ^ (m + 1) * 2 ^ (m + 1)) * (q * q) := by
              rw [Nat.mul_assoc (2 ^ (m + 1)), ← Nat.mul_assoc q, Nat.mul_comm q (2 ^ (m + 1)),
                  Nat.mul_assoc (2 ^ (m + 1)), ← Nat.mul_assoc]
          _ = 2 ^ (m + 1 + 1) * (2 ^ m * (q * q)) := by rw [hpow_eq, Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      rw [hsq, hm2, Nat.mul_assoc 2 (2 ^ (m + 1)) q]
      omega
    rw [hpow, hexp, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (m + 1); omega)]

/-- Orbit map for fixed row slot `r : Fin (2^k)`:
    `false, j ↦ π_{5^j}(r)` and `true, j ↦ n - 1 - π_{5^j}(r)`. -/
def slotOrbit {k : Nat} (_hk : 1 ≤ k) (r : Fin (2 ^ k)) (p : Bool × Fin (2 ^ k / 2)) : Fin (2 ^ k) :=
  let sPos := nttPerm (Nat.two_pow_pos k) (5 ^ p.2.val) (five_pow_mod_two p.2.val) r
  if p.1 then ⟨2 ^ k - 1 - sPos.val, by omega⟩ else sPos

/-- **Simply-Transitive Slot Orbit Theorem (`slotOrbit_bijective`)**:
    For every `k ≥ 1` (`n = 2^k`) and every row slot `r : Fin n`, `slotOrbit hk r` is a
    **bijection** (`Injective ∧ Surjective`) from `Bool × Fin (n / 2)` onto all `n` column slots `Fin n`! -/
theorem slotOrbit_bijective {k : Nat} (hk : 1 ≤ k) (r : Fin (2 ^ k)) :
    Function.Injective (slotOrbit hk r) ∧ Function.Surjective (slotOrbit hk r) := by
  have hn : 0 < 2 ^ k := Nat.two_pow_pos k
  have hslot_mod : ∀ p : Bool × Fin (2 ^ k / 2),
      2 * (slotOrbit hk r p).val + 1 = ((2 * r.val + 1) * galoisResidue (2 ^ k) p.1 p.2) % (2 * 2 ^ k) := by
    rintro ⟨b, j⟩
    unfold slotOrbit galoisResidue
    dsimp only
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [two_mul_nttPerm_add_one, Nat.mul_mod (2 * r.val + 1) ((5 ^ j.val) % (2 * 2 ^ k)),
          Nat.mod_mod, ← Nat.mul_mod]
    | true =>
      simp only [↓reduceIte]
      have hmir := nttPerm_neg_eq_mirror hn (5 ^ j.val) (five_pow_mod_two j.val) r
      dsimp only at hmir
      rw [← hmir, two_mul_nttPerm_add_one]
  have hinj : Function.Injective (slotOrbit hk r) := by
    intro p1 p2 heq
    have hm := congrArg (fun s : Fin (2 ^ k) => 2 * s.val + 1) heq
    rw [hslot_mod p1, hslot_mod p2] at hm
    -- Cancel odd factor `u = 2 * r.val + 1` modulo `2 * 2^k = 2^(k + 1)` using `u^(2^k) ≡ 1`!
    let u := 2 * r.val + 1
    let uInv := u ^ (2 ^ k - 1)
    have hu_inv : (uInv * u) % (2 * 2 ^ k) = 1 := by
      have hpow_eq : (2 ^ k - 1).succ = 2 ^ k := by omega
      have h2k1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      dsimp [uInv, u]
      rw [← Nat.pow_succ, hpow_eq, h2k1]
      exact odd_pow_two_pow_mod (2 * r.val + 1) (by omega) k
    have hcan : ∀ g : Nat, g < 2 * 2 ^ k → (uInv * ((u * g) % (2 * 2 ^ k))) % (2 * 2 ^ k) = g := by
      intro g hg
      rw [Nat.mul_mod uInv, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (uInv * u), hu_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hg]
    have hg1_lt := (galoisResidue_lt_and_mod4 hk p1.1 p1.2).1
    have hg2_lt := (galoisResidue_lt_and_mod4 hk p2.1 p2.2).1
    have hg_eq : galoisResidue (2 ^ k) p1.1 p1.2 = galoisResidue (2 ^ k) p2.1 p2.2 := by
      have hc := congrArg (fun z => (uInv * z) % (2 * 2 ^ k)) hm
      rwa [hcan _ hg1_lt, hcan _ hg2_lt] at hc
    exact (galoisOddMap_bijective hk).1 (Subtype.ext (Fin.ext hg_eq))
  refine ⟨hinj, ?_⟩
  let decodeDom : Fin (2 ^ k) → Bool × Fin (2 ^ k / 2) := fun x =>
    if hx : x.val < 2 ^ k / 2 then (false, ⟨x.val, hx⟩)
    else (true, ⟨x.val - 2 ^ k / 2, by
      have : 2 * (2 ^ k / 2) = 2 ^ k := by
        have hk1 : k = (k - 1) + 1 := by omega
        rw [hk1, Nat.pow_succ]; omega
      omega⟩)
  have hdec_inj : Function.Injective decodeDom := by
    intro x1 x2 hd
    dsimp only [decodeDom] at hd
    by_cases h1 : x1.val < 2 ^ k / 2 <;> by_cases h2 : x2.val < 2 ^ k / 2 <;>
      simp [h1, h2] at hd
    · exact Fin.ext hd
    · exact Fin.ext (by omega)
  have hsurj := fin_surjective_of_injective (fun x => slotOrbit hk r (decodeDom x))
    (fun x1 x2 hc => hdec_inj (hinj hc))
  intro s
  obtain ⟨x, hx⟩ := hsurj s
  exact ⟨decodeDom x, hx⟩

section NttRing

variable {R : Type} [CommRing R]

/-- Standalone ring power `x^m` over `CommRing R`. -/
def rpow (x : R) : Nat → R
  | 0 => 1
  | m + 1 => rpow x m * x

theorem rpow_add (x : R) (a : Nat) : ∀ b : Nat, rpow x (a + b) = rpow x a * rpow x b
  | 0 => by simp only [Nat.add_zero, rpow]; grind
  | b + 1 => by
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this]; simp only [rpow]; rw [rpow_add x a b]; grind

theorem rpow_mul (x : R) (a : Nat) : ∀ b : Nat, rpow x (a * b) = rpow (rpow x a) b
  | 0 => rfl
  | b + 1 => by rw [Nat.mul_succ, rpow_add, rpow, rpow_mul x a b]

private theorem rpow_neg_one_odd : ∀ u : Nat, u % 2 = 1 → rpow (-1 : R) u = -1
  | 0, h => by omega
  | 1, _ => by simp only [rpow]; grind
  | u + 2, h => by
    have ih := rpow_neg_one_odd u (by omega)
    simp only [rpow]
    rw [ih]; grind

private theorem rpow_period_2n {n : Nat} {ψ : R} (hψ : rpow ψ n = -1) (q rem : Nat) :
    rpow ψ (2 * n * q + rem) = rpow ψ rem := by
  have h2n : rpow ψ (2 * n) = 1 := by
    have : 2 * n = n + n := by omega
    rw [this, rpow_add, hψ]; grind
  have h1pow : ∀ q : Nat, rpow (1 : R) q = 1 := by
    intro q; induction q with | zero => rfl | succ q ih => simp only [rpow, ih]; grind
  rw [rpow_add, rpow_mul, h2n, h1pow]; grind

/-- Finite sum over `Fin n` in `CommRing R`. -/
def finSumR {n : Nat} (f : Fin n → R) : R :=
  sumTo (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) n

theorem finSumR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    finSumR f = finSumR g :=
  sumTo_congr _ _ n (fun i hi => by simp [hi, h ⟨i, hi⟩])

theorem finSumR_add {n : Nat} (f g : Fin n → R) :
    finSumR (fun i => f i + g i) = finSumR f + finSumR g := by
  unfold finSumR
  rw [← sumTo_add]
  apply sumTo_congr
  intro i hi; simp [hi]

theorem finSumR_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSumR (fun i => c * f i) = c * finSumR f := by
  unfold finSumR
  rw [mul_sumTo']
  apply sumTo_congr
  intro i hi; simp [hi]

theorem finSumR_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSumR (fun i => f i * c) = finSumR f * c := by
  unfold finSumR
  rw [← sumTo_mul_right]
  apply sumTo_congr
  intro i hi; simp [hi]

theorem finSumR_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSumR (fun i => finSumR (fun j => f i j)) =
      finSumR (fun j => finSumR (fun i => f i j)) := by
  unfold finSumR
  have hL : sumTo (fun i => if hi : i < m then sumTo (fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) n else 0) m =
      sumTo (fun i => sumTo (fun j => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) n) m := by
    apply sumTo_congr
    intro i hi; simp [hi]
  have hR : sumTo (fun j => if hj : j < n then sumTo (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) m else 0) n =
      sumTo (fun j => sumTo (fun i => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) m) n := by
    apply sumTo_congr
    intro j hj
    by_cases hj' : j < n
    · simp only [hj', ↓reduceDIte]
    · omega
  rw [hL, hR, sumTo_comm]

theorem finSumR_eq_single {n : Nat} (i0 : Fin n) (f : Fin n → R)
    (hz : ∀ i : Fin n, i ≠ i0 → f i = 0) : finSumR f = f i0 := by
  unfold finSumR
  rw [sumTo_split_at _ i0.val n i0.isLt]
  have h0 : sumTo (fun j => if j = i0.val then 0 else if hi : j < n then f ⟨j, hi⟩ else 0) n = 0 := by
    have : ∀ m, (∀ j < m, (if j = i0.val then (0 : R) else if hi : j < n then f ⟨j, hi⟩ else 0) = 0) →
        sumTo (fun j => if j = i0.val then 0 else if hi : j < n then f ⟨j, hi⟩ else 0) m = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; simp only [sumTo]; rw [ih (fun j hj => hm j (by omega)), hm m (by omega)]; grind
    apply this
    intro j hj
    by_cases hji : j = i0.val
    · simp [hji]
    · simp only [hji, ↓reduceIte, hj, ↓reduceDIte]
      exact hz ⟨j, hj⟩ (fun he => hji (congrArg Fin.val he))
  rw [h0]
  simp only [i0.isLt, ↓reduceDIte]
  grind

/-- Negacyclic convolution `(a * b) mod (X^n + 1)` over `CommRing R`. -/
def mulNegR {n : Nat} (a b : Fin n → R) (c : Fin n) : R :=
  finSumR (fun i : Fin n =>
    finSumR (fun j : Fin n =>
      if i.val + j.val = c.val then a i * b j
      else if i.val + j.val = n + c.val then -(a i * b j)
      else 0))

/-- Coefficient-domain Galois endomorphism `τ_g : X^c ↦ X^{g * c} mod (X^n + 1)`. -/
def tauNegR {n : Nat} (g : Nat) (p : Fin n → R) (d : Fin n) : R :=
  finSumR (fun c : Fin n =>
    let rem := (g * c.val) % (2 * n)
    if rem = d.val then p c
    else if rem = n + d.val then -(p c)
    else 0)

/-- Negacyclic NTT slot evaluation `p̂[r] = ∑_{c < n} p_c ψ^{(2r + 1) c}`. -/
def nttSlot {n : Nat} (ψ : R) (p : Fin n → R) (r : Fin n) : R :=
  finSumR (fun c : Fin n => p c * rpow ψ ((2 * r.val + 1) * c.val))

theorem nttSlot_add {n : Nat} (ψ : R) (a b : Fin n → R) (r : Fin n) :
    nttSlot ψ (fun c => a c + b c) r = nttSlot ψ a r + nttSlot ψ b r := by
  unfold nttSlot
  rw [← finSumR_add]
  apply finSumR_congr
  intro c; grind

/-- Negacyclic NTT convolution theorem: when `ψ^n = -1`, `nttSlot ψ (mulNegR a b) r = nttSlot ψ a r * nttSlot ψ b r`. -/
theorem nttSlot_mulNegR {n : Nat} (hn : 0 < n) {ψ : R} (hψ : rpow ψ n = -1)
    (a b : Fin n → R) (r : Fin n) :
    nttSlot ψ (mulNegR a b) r = nttSlot ψ a r * nttSlot ψ b r := by
  unfold nttSlot mulNegR
  have h1 : ∀ c : Fin n,
      finSumR (fun i : Fin n => finSumR (fun j : Fin n =>
        if i.val + j.val = c.val then a i * b j
        else if i.val + j.val = n + c.val then -(a i * b j) else 0)) * rpow ψ ((2 * r.val + 1) * c.val) =
      finSumR (fun i : Fin n => finSumR (fun j : Fin n =>
        (if i.val + j.val = c.val then a i * b j
         else if i.val + j.val = n + c.val then -(a i * b j) else 0) * rpow ψ ((2 * r.val + 1) * c.val))) := by
    intro c
    rw [← finSumR_mul_right]
    apply finSumR_congr; intro i; rw [← finSumR_mul_right]
  rw [finSumR_congr h1, finSumR_comm]
  have hR : finSumR (fun c : Fin n => a c * rpow ψ ((2 * r.val + 1) * c.val)) *
      finSumR (fun c : Fin n => b c * rpow ψ ((2 * r.val + 1) * c.val)) =
      finSumR (fun i : Fin n => finSumR (fun j : Fin n =>
        a i * b j * rpow ψ ((2 * r.val + 1) * (i.val + j.val)))) := by
    rw [← finSumR_mul_right]
    apply finSumR_congr; intro i
    rw [← finSumR_mul_left]
    apply finSumR_congr; intro j
    rw [Nat.mul_add, rpow_add]
    grind
  rw [hR]
  apply finSumR_congr; intro i
  rw [finSumR_comm]
  apply finSumR_congr; intro j
  by_cases hij : i.val + j.val < n
  · rw [finSumR_eq_single ⟨i.val + j.val, hij⟩]
    · simp only [↓reduceIte]
    · intro c hc
      have hne1 : i.val + j.val ≠ c.val := fun h => hc (Fin.ext h.symm)
      have hne2 : i.val + j.val ≠ n + c.val := by omega
      simp [hne1, hne2]; grind
  · have hwrap_lt : i.val + j.val - n < n := by omega
    rw [finSumR_eq_single ⟨i.val + j.val - n, hwrap_lt⟩]
    · have hne1 : i.val + j.val ≠ i.val + j.val - n := by omega
      have heq2 : i.val + j.val = n + (i.val + j.val - n) := by omega
      have hite : (if i.val + j.val = i.val + j.val - n then a i * b j
          else if i.val + j.val = n + (i.val + j.val - n) then -(a i * b j) else 0) = -(a i * b j) := by
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
            ite_eq_left_iff.mpr (fun h => absurd heq2 h)]
      dsimp only
      rw [hite]
      have hsplit : (2 * r.val + 1) * (i.val + j.val) =
          n * (2 * r.val + 1) + (2 * r.val + 1) * (i.val + j.val - n) := by
        conv => lhs; rw [heq2]
        rw [Nat.mul_add, Nat.mul_comm (2 * r.val + 1) n]
      rw [hsplit, rpow_add, rpow_mul ψ n (2 * r.val + 1), hψ, rpow_neg_one_odd (2 * r.val + 1) (by omega)]
      grind
    · intro c hc
      have hne1 : i.val + j.val ≠ c.val := by have := c.isLt; omega
      have hne2 : i.val + j.val ≠ n + c.val := by
        intro h; exact hc (Fin.ext (by dsimp; omega))
      simp [hne1, hne2]; grind

/-- Negacyclic NTT Galois permutation theorem: when `ψ^n = -1` and `g` is odd,
    `nttSlot ψ (tauNegR g p) r = nttSlot ψ p (nttPerm hn g hg r)`. -/
theorem nttSlot_tauNegR {n : Nat} (hn : 0 < n) {ψ : R} (hψ : rpow ψ n = -1)
    (g : Nat) (hg : g % 2 = 1) (p : Fin n → R) (r : Fin n) :
    nttSlot ψ (tauNegR g p) r = nttSlot ψ p (nttPerm hn g hg r) := by
  unfold nttSlot tauNegR
  have h1 : ∀ d : Fin n,
      finSumR (fun c : Fin n =>
        let rem := (g * c.val) % (2 * n)
        if rem = d.val then p c else if rem = n + d.val then -(p c) else 0) * rpow ψ ((2 * r.val + 1) * d.val) =
      finSumR (fun c : Fin n =>
        (let rem := (g * c.val) % (2 * n)
         if rem = d.val then p c else if rem = n + d.val then -(p c) else 0) * rpow ψ ((2 * r.val + 1) * d.val)) :=
    fun d => (finSumR_mul_right _ _).symm
  rw [finSumR_congr h1, finSumR_comm]
  apply finSumR_congr
  intro c
  let rem := (g * c.val) % (2 * n)
  have hrem_lt : rem < 2 * n := Nat.mod_lt _ (by omega)
  -- Express `ψ^{(2 * π_g(r) + 1) * c}` as `ψ^{(2r + 1) * rem}`
  have hpow_perm : rpow ψ ((2 * (nttPerm hn g hg r).val + 1) * c.val) =
      rpow ψ ((2 * r.val + 1) * rem) := by
    have hp := two_mul_nttPerm_add_one hn g hg r
    have hdiv1 := Nat.div_add_mod ((2 * r.val + 1) * g) (2 * n)
    have hdiv2 := Nat.div_add_mod (g * c.val) (2 * n)
    have hlhs : rpow ψ (((2 * r.val + 1) * g) * c.val) =
        rpow ψ ((2 * (nttPerm hn g hg r).val + 1) * c.val) := by
      have he1 : ((2 * r.val + 1) * g) * c.val =
          2 * n * ((((2 * r.val + 1) * g) / (2 * n)) * c.val) +
            (2 * (nttPerm hn g hg r).val + 1) * c.val := by
        rw [hp, ← Nat.mul_assoc (2 * n), ← Nat.add_mul, hdiv1]
      rw [he1, rpow_period_2n hψ]
    have hrhs : rpow ψ ((2 * r.val + 1) * (g * c.val)) =
        rpow ψ ((2 * r.val + 1) * rem) := by
      have he2 : (2 * r.val + 1) * (g * c.val) =
          2 * n * ((2 * r.val + 1) * ((g * c.val) / (2 * n))) +
            (2 * r.val + 1) * rem := by
        dsimp [rem]
        rw [← Nat.mul_assoc (2 * n), Nat.mul_comm (2 * n) (2 * r.val + 1),
            Nat.mul_assoc (2 * r.val + 1), ← Nat.mul_add, hdiv2]
      rw [he2, rpow_period_2n hψ]
    rw [← hlhs, ← hrhs, Nat.mul_assoc]
  rw [hpow_perm]
  by_cases hlt : rem < n
  · rw [finSumR_eq_single ⟨rem, hlt⟩]
    · simp only [rem, ↓reduceIte]
    · intro d hd
      have hne1 : rem ≠ d.val := fun h => hd (Fin.ext h.symm)
      have hne2 : rem ≠ n + d.val := by omega
      simp [rem, hne1, hne2]; grind
  · have hw_lt : rem - n < n := by omega
    rw [finSumR_eq_single ⟨rem - n, hw_lt⟩]
    · have hne1 : rem ≠ rem - n := by omega
      have heq2 : rem = n + (rem - n) := by omega
      have hite : (if rem = rem - n then p c
          else if rem = n + (rem - n) then -(p c) else 0) = -(p c) := by
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
            ite_eq_left_iff.mpr (fun h => absurd heq2 h)]
      dsimp only [rem] at hite heq2 ⊢
      rw [hite]
      have hsplit : (2 * r.val + 1) * ((g * c.val) % (2 * n)) =
          n * (2 * r.val + 1) + (2 * r.val + 1) * ((g * c.val) % (2 * n) - n) := by
        conv => lhs; rw [heq2]
        rw [Nat.mul_add, Nat.mul_comm (2 * r.val + 1) n]
      rw [hsplit, rpow_add, rpow_mul ψ n (2 * r.val + 1), hψ, rpow_neg_one_odd (2 * r.val + 1) (by omega)]
      grind
    · intro d hd
      have hne1 : rem ≠ d.val := by have := d.isLt; omega
      have hne2 : rem ≠ n + d.val := fun h => hd (Fin.ext (by dsimp; omega))
      dsimp only [rem] at hne1 hne2 ⊢
      simp [hne1, hne2]; grind

/-- Coefficient-domain `+`/`-` Horner `c0` sum for gadget limb `l` (`S5` §1.3, `n = 2^k`):
    `c_{0, l} = ∑_{j < n/2} (τ_{5^j}(D^+_{j, l}) * τ_{5^j}(ksk_l) + τ_{5^j}(D^-_{j, l}) * τ_{-5^j}(ksk_l))`. -/
def hornerTwoChainLimb {k : Nat} (_hk : 1 ≤ k)
    (Dplus Dminus : Fin (2 ^ k / 2) → Fin (2 ^ k) → R)
    (ksk : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  fun c => finSumR (fun j : Fin (2 ^ k / 2) =>
    let gPos := 5 ^ j.val
    let gNeg := (2 * 2 ^ k - (5 ^ j.val) % (2 * 2 ^ k)) % (2 * 2 ^ k)
    mulNegR (tauNegR gPos (Dplus j)) (tauNegR gPos ksk) c +
      mulNegR (tauNegR gPos (Dminus j)) (tauNegR gNeg ksk) c)

/-- Single-entry NTT-domain slot operator `A_l` (`S5` §1.3):
    populates every entry `(r, s)` directly via the unique Galois orbit preimage of `s`. -/
def nttSlotOperator {k : Nat} (_hk : 1 ≤ k) (ψ : R)
    (Dplus Dminus : Fin (2 ^ k / 2) → Fin (2 ^ k) → R)
    (r s : Fin (2 ^ k)) : R :=
  finSumR (fun j : Fin (2 ^ k / 2) =>
    let sPos := nttPerm (Nat.two_pow_pos k) (5 ^ j.val) (five_pow_mod_two j.val) r
    let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
    (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
      (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0))

private theorem nttSlot_finSumR {m n : Nat} (ψ : R) (F : Fin m → Fin n → R) (r : Fin n) :
    nttSlot ψ (fun c => finSumR (fun j => F j c)) r =
      finSumR (fun j => nttSlot ψ (F j) r) := by
  unfold nttSlot
  have h1 : ∀ c : Fin n, finSumR (fun j => F j c) * rpow ψ ((2 * r.val + 1) * c.val) =
      finSumR (fun j => F j c * rpow ψ ((2 * r.val + 1) * c.val)) :=
    fun _ => (finSumR_mul_right _ _).symm
  rw [finSumR_congr h1, finSumR_comm]

/-- **Main NTT `H'_W` Slot-Operator Theorem (`horner_ntt_slot_operator`, `S5` §1.3)**:
    Over any commutative ring `R` with primitive `2n`-th negacyclic root `ψ` (`ψ^n = -1`, `n = 2^k ≥ 2`):
    1. **Exact `+` entry**: `A_l[r, π_{5^j}(r)] = D̂^+_{j, l}[π_{5^j}(r)]` (zero collisions across all `j` and `-` entries!),
    2. **Exact `-` entry**: `A_l[r, n - 1 - π_{5^j}(r)] = D̂^-_{j, l}[π_{5^j}(r)]`, and
    3. **Exact Horner chain reduction**: evaluating `hornerTwoChainLimb` in the negacyclic NTT slot basis
       equals the matrix-vector product `(A_l · ksk̂_l)[r] = ∑_{s < n} A_l[r, s] * ksk̂_l[s]`! -/
theorem horner_ntt_slot_operator {k : Nat} (hk : 1 ≤ k) {ψ : R} (hψ : rpow ψ (2 ^ k) = -1)
    (Dplus Dminus : Fin (2 ^ k / 2) → Fin (2 ^ k) → R) :
    let hn : 0 < 2 ^ k := Nat.two_pow_pos k
    let A := nttSlotOperator hk ψ Dplus Dminus
    (∀ (r : Fin (2 ^ k)) (j : Fin (2 ^ k / 2)),
      let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
      A r sPos = nttSlot ψ (Dplus j) sPos) ∧
    (∀ (r : Fin (2 ^ k)) (j : Fin (2 ^ k / 2)),
      let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
      let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
      A r sNeg = nttSlot ψ (Dminus j) sPos) ∧
    (∀ (ksk : Fin (2 ^ k) → R) (r : Fin (2 ^ k)),
      nttSlot ψ (hornerTwoChainLimb hk Dplus Dminus ksk) r =
        finSumR (fun s : Fin (2 ^ k) => A r s * nttSlot ψ ksk s)) := by
  intro hn A
  refine ⟨?_, ?_, ?_⟩
  · intro r j0 sPos0
    have horb_inj := (slotOrbit_bijective hk r).1
    unfold A nttSlotOperator
    rw [finSumR_eq_single j0]
    · have hne_neg : sPos0 ≠ ⟨2 ^ k - 1 - sPos0.val, by omega⟩ := by
        intro heq
        have hfalse := horb_inj (a₁ := (false, j0)) (a₂ := (true, j0)) heq
        cases hfalse
      dsimp only [sPos0] at hne_neg ⊢
      simp only [↓reduceIte, hne_neg]
      grind
    · intro j hj
      have hne_pos : sPos0 ≠ nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r := by
        intro heq
        have hpair := horb_inj (a₁ := (false, j0)) (a₂ := (false, j)) heq
        exact hj (Prod.mk.inj hpair).2.symm
      have hne_neg : sPos0 ≠ ⟨2 ^ k - 1 - (nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r).val, by omega⟩ := by
        intro heq
        have hpair := horb_inj (a₁ := (false, j0)) (a₂ := (true, j)) heq
        cases hpair
      simp only [hne_pos, hne_neg, ↓reduceIte]
      grind
  · intro r j0 sPos0 sNeg0
    have horb_inj := (slotOrbit_bijective hk r).1
    unfold A nttSlotOperator
    rw [finSumR_eq_single j0]
    · have hne_pos : sNeg0 ≠ sPos0 := by
        intro heq
        have hfalse := horb_inj (a₁ := (true, j0)) (a₂ := (false, j0)) heq
        cases hfalse
      dsimp only [sNeg0, sPos0] at hne_pos ⊢
      simp only [hne_pos, ↓reduceIte]
      grind
    · intro j hj
      have hne_pos : sNeg0 ≠ nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r := by
        intro heq
        have hpair := horb_inj (a₁ := (true, j0)) (a₂ := (false, j)) heq
        cases hpair
      have hne_neg : sNeg0 ≠ ⟨2 ^ k - 1 - (nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r).val, by omega⟩ := by
        intro heq
        have hpair := horb_inj (a₁ := (true, j0)) (a₂ := (true, j)) heq
        exact hj (Prod.mk.inj hpair).2.symm
      simp only [hne_pos, hne_neg, ↓reduceIte]
      grind
  · intro ksk r
    unfold hornerTwoChainLimb A nttSlotOperator
    rw [nttSlot_finSumR]
    have hR_swap :
        finSumR (fun s : Fin (2 ^ k) =>
          finSumR (fun j : Fin (2 ^ k / 2) =>
            let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
            let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
            (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
              (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0)) * nttSlot ψ ksk s) =
        finSumR (fun j : Fin (2 ^ k / 2) =>
          finSumR (fun s : Fin (2 ^ k) =>
            (let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
             let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
             (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
               (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0)) * nttSlot ψ ksk s)) := by
      have hmul : ∀ s : Fin (2 ^ k),
          finSumR (fun j : Fin (2 ^ k / 2) =>
            let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
            let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
            (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
              (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0)) * nttSlot ψ ksk s =
          finSumR (fun j : Fin (2 ^ k / 2) =>
            ((let sPos := nttPerm hn (5 ^ j.val) (five_pow_mod_two j.val) r
              let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
              (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
                (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0)) * nttSlot ψ ksk s)) :=
        fun _ => (finSumR_mul_right _ _).symm
      rw [finSumR_congr hmul, finSumR_comm]
    rw [hR_swap]
    apply finSumR_congr
    intro j
    let gPos := 5 ^ j.val
    let gNeg := (2 * 2 ^ k - (5 ^ j.val) % (2 * 2 ^ k)) % (2 * 2 ^ k)
    have hgNeg_odd : gNeg % 2 = 1 := neg_odd_mod_two_n hn (five_pow_mod_two j.val)
    rw [nttSlot_add, nttSlot_mulNegR hn hψ, nttSlot_mulNegR hn hψ,
        nttSlot_tauNegR hn hψ gPos (five_pow_mod_two j.val),
        nttSlot_tauNegR hn hψ gPos (five_pow_mod_two j.val),
        nttSlot_tauNegR hn hψ gPos (five_pow_mod_two j.val),
        nttSlot_tauNegR hn hψ gNeg hgNeg_odd]
    let sPos := nttPerm hn gPos (five_pow_mod_two j.val) r
    let sNeg : Fin (2 ^ k) := ⟨2 ^ k - 1 - sPos.val, by omega⟩
    have hperm_neg : nttPerm hn gNeg hgNeg_odd r = sNeg := by
      apply Fin.ext
      exact nttPerm_neg_eq_mirror hn gPos (five_pow_mod_two j.val) r
    rw [hperm_neg]
    have hsplit :
        finSumR (fun s : Fin (2 ^ k) =>
          ((if s = sPos then nttSlot ψ (Dplus j) sPos else 0) +
            (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0)) * nttSlot ψ ksk s) =
        finSumR (fun s : Fin (2 ^ k) =>
          (if s = sPos then nttSlot ψ (Dplus j) sPos else 0) * nttSlot ψ ksk s) +
        finSumR (fun s : Fin (2 ^ k) =>
          (if s = sNeg then nttSlot ψ (Dminus j) sPos else 0) * nttSlot ψ ksk s) := by
      rw [← finSumR_add]
      apply finSumR_congr; intro s; grind
    rw [hsplit]
    rw [finSumR_eq_single sPos _ (fun s hs => by simp [hs]; grind),
        finSumR_eq_single sNeg _ (fun s hs => by simp [hs]; grind)]
    simp only [↓reduceIte]
    rfl

end NttRing

end SimplyTransitiveNtt

/-! ## 8. Epoch Toeplitz RLWE Equivalence, Reaction-Oracle Severance, & Shift-Equivariant Court -/

/-- Negacyclic Toeplitz matrix `Toep(s)` whose `k`-th column is `coeff(X^k * s(X))`. -/
def toepNeg {d : Nat} (s : Fin d → Int) (c k : Fin d) : Int :=
  mulNegacyclic (basisNegacyclic k) s c

theorem toepNeg_eq {d : Nat} (s : Fin d → Int) (c k : Fin d) :
    toepNeg s c k =
      if hkc : k.val ≤ c.val then s ⟨c.val - k.val, by have := c.isLt; omega⟩
      else -s ⟨d + c.val - k.val, by have := c.isLt; have := k.isLt; omega⟩ := by
  have hd_pos : d ≠ 0 := by have := c.isLt; omega
  unfold toepNeg mulNegacyclic
  rw [finSum_eq_single k]
  · by_cases hkc : k.val ≤ c.val
    · simp only [hkc, ↓reduceDIte]
      let idx : Fin d := ⟨c.val - k.val, by have := c.isLt; omega⟩
      rw [finSum_eq_single idx]
      · have hsum : k.val + idx.val = c.val := by dsimp [idx]; omega
        simp [basisNegacyclic, hsum]
        exact congrArg s (Fin.ext rfl)
      · intro l hl
        have hne1 : k.val + l.val ≠ c.val := by
          intro h; apply hl; apply Fin.ext; dsimp [idx]; omega
        have hne2 : k.val + l.val ≠ d + c.val := by have := l.isLt; omega
        simp [hne1, hne2]
    · simp only [hkc, ↓reduceDIte]
      let idx : Fin d := ⟨d + c.val - k.val, by have := c.isLt; have := k.isLt; omega⟩
      rw [finSum_eq_single idx]
      · have hsum2 : k.val + idx.val = d + c.val := by
          dsimp [idx]; have := c.isLt; have := k.isLt; omega
        rw [hsum2]
        simp only [basisNegacyclic, ↓reduceIte, Int.one_mul]
        have hne_dc : d + c.val ≠ c.val := by omega
        simp only [hne_dc, ↓reduceIte]
        exact congrArg (- ·) (congrArg s (Fin.ext rfl))
      · intro l hl
        have hne1 : k.val + l.val ≠ c.val := by omega
        have hne2 : k.val + l.val ≠ d + c.val := by
          intro h; apply hl; apply Fin.ext; dsimp [idx]; omega
        simp [hne1, hne2]
  · intro r hr
    unfold finSum
    apply rangeSum_eq_zero
    intro l hl
    simp [hl, basisNegacyclic, hr]

/-- **`EpochToeplitzRlweEquiv`** `[Mechanized]`:
    For any unstructured public matrix `A : Fin K → Fin d → Int`, secret `s : Fin d → Int`,
    noise matrix `E : Fin K → Fin d → Int`, and adaptive dense activation sequence
    `X_act : Fin d → Fin K → Int`, the `k`-th epoch query coordinate `(A · s^(k) + e_k + Δ x_k)_r`
    equals the `k`-th coefficient of the RLWE sample `a_r(X) · conj(s)(X) + e_r(X)` plus `Δ x_{k, r}`. -/
theorem EpochToeplitzRlweEquiv {K d : Nat}
    (A : Fin K → Fin d → Int) (s : Fin d → Int)
    (E : Fin K → Fin d → Int) (X_act : Fin d → Fin K → Int) (delta : Int)
    (r : Fin K) (k : Fin d) :
    finSum (fun c : Fin d => A r c * toepNeg s c k) + E r k + delta * X_act k r =
      mulNegacyclic (A r) (conjNegacyclic s) k + E r k + delta * X_act k r := by
  suffices hmul : finSum (fun c : Fin d => A r c * toepNeg s c k) =
      mulNegacyclic (A r) (conjNegacyclic s) k by rw [hmul]
  unfold mulNegacyclic
  apply finSum_congr; intro c
  rw [toepNeg_eq]
  by_cases hkc : k.val ≤ c.val
  · simp only [hkc, ↓reduceDIte]
    by_cases heq : k.val = c.val
    · let l0 : Fin d := ⟨0, by have := c.isLt; omega⟩
      rw [finSum_eq_single l0]
      · have hc_eq : c.val + l0.val = k.val := by dsimp [l0]; omega
        have hconj : conjNegacyclic s l0 = s ⟨c.val - k.val, by have := c.isLt; omega⟩ := by
          change s l0 = s ⟨c.val - k.val, _⟩
          exact congrArg s (Fin.ext (by dsimp [l0]; omega))
        rw [hc_eq, hconj]; simp
      · intro l hl
        have hne1 : c.val + l.val ≠ k.val := by
          intro h; apply hl; apply Fin.ext; dsimp [l0]; omega
        have hne2 : c.val + l.val ≠ d + k.val := by have := l.isLt; omega
        simp [hne1, hne2]
    · let l1 : Fin d := ⟨d + k.val - c.val, by have := c.isLt; have := k.isLt; omega⟩
      rw [finSum_eq_single l1]
      · have hne1 : d + k.val ≠ k.val := by have := c.isLt; omega
        have heq2 : c.val + l1.val = d + k.val := by dsimp [l1]; have := c.isLt; omega
        have hl1_pos : l1.val ≠ 0 := by dsimp [l1]; have := c.isLt; omega
        have hconj : conjNegacyclic s l1 = -s ⟨c.val - k.val, by have := c.isLt; omega⟩ := by
          unfold conjNegacyclic; simp only [hl1_pos, ↓reduceDIte]
          exact congrArg (- ·) (congrArg s (Fin.ext (by dsimp [l1]; have := c.isLt; omega)))
        rw [heq2, hconj]; simp only [hne1, ↓reduceIte]; grind
      · intro l hl
        have hne1 : c.val + l.val ≠ k.val := by omega
        have hne2 : c.val + l.val ≠ d + k.val := by
          intro h; apply hl; apply Fin.ext; dsimp [l1]; omega
        simp [hne1, hne2]
  · simp only [hkc, ↓reduceDIte]
    let l2 : Fin d := ⟨k.val - c.val, by have := k.isLt; omega⟩
    rw [finSum_eq_single l2]
    · have heq1 : c.val + l2.val = k.val := by dsimp [l2]; omega
      have hl2_pos : l2.val ≠ 0 := by dsimp [l2]; omega
      have hconj : conjNegacyclic s l2 = -s ⟨d + c.val - k.val, by have := c.isLt; have := k.isLt; omega⟩ := by
        unfold conjNegacyclic; simp only [hl2_pos, ↓reduceDIte]
        exact congrArg (- ·) (congrArg s (Fin.ext (by dsimp [l2]; have := k.isLt; omega)))
      rw [heq1, hconj]; simp only [↓reduceIte]
    · intro l hl
      have hne1 : c.val + l.val ≠ k.val := by
        intro h; apply hl; apply Fin.ext; dsimp [l2]; omega
      have hne2 : c.val + l.val ≠ d + k.val := by have := l.isLt; omega
      simp [hne1, hne2]

/-- **Trap A Refutation (`block_negacyclic_toeplitz_cancels_secret`)** `[Mechanized]`:
    Reusing rotated secrets `s^(0), s^(1)` on a negacyclic public block `toepNeg a` cancels `s` and leaks `x`. -/
theorem block_negacyclic_toeplitz_cancels_secret {d : Nat} (hd : 2 ≤ d)
    (a s e0 e1 x0 x1 : Fin d → Int) (delta : Int)
    (hcomm : ∀ (i : Fin d) (hi : i.val + 1 < d),
      finSum (fun c : Fin d => toepNeg a ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) =
      finSum (fun c : Fin d => toepNeg a i c * toepNeg s c ⟨0, by omega⟩)) :
    ∀ (i : Fin d) (hi : i.val + 1 < d),
      let i1 : Fin d := ⟨i.val + 1, hi⟩
      let c0 := finSum (fun c : Fin d => toepNeg a i c * toepNeg s c ⟨0, by omega⟩) + e0 i + delta * x0 i
      let c1 := finSum (fun c : Fin d => toepNeg a i1 c * toepNeg s c ⟨1, by omega⟩) + e1 i1 + delta * x1 i1
      c1 - c0 = (e1 i1 - e0 i) + delta * (x1 i1 - x0 i) := by
  intro i hi i1 c0 c1; dsimp only [c0, c1, i1]; rw [hcomm i hi]; grind

/-- **Positive Companion (`distinctA_blocks_rotation_cancellation`)** `[Mechanized]`:
    When query 1 uses a fresh public block `a1` rather than reusing `a0`, the difference `c1 - c0`
    retains the exact secret-dependent LWE mask `finSum (fun c => (toepNeg a1 i1 c - toepNeg a0 i1 c) * toepNeg s c 1)`. -/
theorem distinctA_blocks_rotation_cancellation {d : Nat} (hd : 2 ≤ d)
    (a0 a1 s e0 e1 x0 x1 : Fin d → Int) (delta : Int)
    (hcomm0 : ∀ (i : Fin d) (hi : i.val + 1 < d),
      finSum (fun c : Fin d => toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) =
      finSum (fun c : Fin d => toepNeg a0 i c * toepNeg s c ⟨0, by omega⟩)) :
    ∀ (i : Fin d) (hi : i.val + 1 < d),
      let i1 : Fin d := ⟨i.val + 1, hi⟩
      let c0 := finSum (fun c : Fin d => toepNeg a0 i c * toepNeg s c ⟨0, by omega⟩) + e0 i + delta * x0 i
      let c1 := finSum (fun c : Fin d => toepNeg a1 i1 c * toepNeg s c ⟨1, by omega⟩) + e1 i1 + delta * x1 i1
      c1 - c0 =
        finSum (fun c : Fin d => (toepNeg a1 i1 c - toepNeg a0 i1 c) * toepNeg s c ⟨1, by omega⟩) +
        (e1 i1 - e0 i) + delta * (x1 i1 - x0 i) := by
  intro i hi i1 c0 c1
  dsimp only [c0, c1, i1]
  rw [← hcomm0 i hi]
  have hdiff :
      finSum (fun c : Fin d => toepNeg a1 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) -
        finSum (fun c : Fin d => toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) =
      finSum (fun c : Fin d =>
        (toepNeg a1 ⟨i.val + 1, hi⟩ c - toepNeg a0 ⟨i.val + 1, hi⟩ c) * toepNeg s c ⟨1, by omega⟩) := by
    have hneg :
        -finSum (fun c : Fin d => toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) =
        finSum (fun c : Fin d => -(toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩)) :=
      (finSum_neg _).symm
    have hsub :
        finSum (fun c : Fin d => toepNeg a1 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) -
          finSum (fun c : Fin d => toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) =
        finSum (fun c : Fin d => toepNeg a1 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) +
          -finSum (fun c : Fin d => toepNeg a0 ⟨i.val + 1, hi⟩ c * toepNeg s c ⟨1, by omega⟩) := by
      omega
    rw [hsub, hneg, ← finSum_add]
    apply finSum_congr
    intro c
    rw [Int.sub_mul]
    omega
  rw [Int.mul_sub]
  omega

open Dsig.Prelude.CountingGame

structure AutoRegInferenceGame (Sec ProbeCoin SessCoin Query Resp Plain Out : Type) where
  Cp : Nat
  Cs : Nat
  honestResp : SessCoin → Nat → Query → Resp
  sketchAccepts : ProbeCoin → Query → Resp → Resp → Bool
  decrypt : Sec → Nat → Resp → Out
  idealEval : Nat → Plain → Out
  nextAct : Bool → List Out → Plain
  encrypt : Sec → SessCoin → Nat → Plain → Query
  secOf : SessCoin → Sec

structure MaliciousAutoRegWorker (SessCoin Query Resp : Type) where
  tamper : SessCoin → Nat → List (Query × Option Resp) → Query → Resp
  distinguish : List (Query × Option Resp) → Bool

def runRealAutoReg {Sec ProbeCoin SessCoin Query Resp Plain Out : Type}
    (G : AutoRegInferenceGame Sec ProbeCoin SessCoin Query Resp Plain Out)
    (Adv : MaliciousAutoRegWorker SessCoin Query Resp)
    (pc : ProbeCoin) (sc : SessCoin) (b : Bool) :
    Nat → Nat → List Out → List (Query × Option Resp) → List (Query × Option Resp)
  | 0, _, _, hist => hist
  | rem + 1, step, outs, hist =>
    let x := G.nextAct b outs
    let q := G.encrypt (G.secOf sc) sc step x
    let r' := Adv.tamper sc step hist q
    let rHon := G.honestResp sc step q
    if G.sketchAccepts pc q rHon r' then
      let y := G.decrypt (G.secOf sc) step r'
      runRealAutoReg G Adv pc sc b rem (step + 1) (outs ++ [y]) (hist ++ [(q, some r')])
    else hist ++ [(q, none)]

def runPassiveIdealAutoReg {Sec ProbeCoin SessCoin Query Resp Plain Out : Type} [DecidableEq Resp]
    (G : AutoRegInferenceGame Sec ProbeCoin SessCoin Query Resp Plain Out)
    (Adv : MaliciousAutoRegWorker SessCoin Query Resp) (sc : SessCoin) (b : Bool) :
    Nat → Nat → List Out → List (Query × Option Resp) → List (Query × Option Resp)
  | 0, _, _, hist => hist
  | rem + 1, step, outs, hist =>
    let x := G.nextAct b outs
    let q := G.encrypt (G.secOf sc) sc step x
    let r' := Adv.tamper sc step hist q
    let rHon := G.honestResp sc step q
    if r' = rHon then
      runPassiveIdealAutoReg G Adv sc b rem (step + 1) (outs ++ [G.idealEval step x]) (hist ++ [(q, some r')])
    else hist ++ [(q, none)]

def sketchForgedOnIdeal {Sec ProbeCoin SessCoin Query Resp Plain Out : Type} [DecidableEq Resp]
    (G : AutoRegInferenceGame Sec ProbeCoin SessCoin Query Resp Plain Out)
    (Adv : MaliciousAutoRegWorker SessCoin Query Resp)
    (pc : ProbeCoin) (sc : SessCoin) (b : Bool) :
    Nat → Nat → List Out → List (Query × Option Resp) → Bool
  | 0, _, _, _ => false
  | rem + 1, step, outs, hist =>
    let x := G.nextAct b outs
    let q := G.encrypt (G.secOf sc) sc step x
    let r' := Adv.tamper sc step hist q
    let rHon := G.honestResp sc step q
    if r' = rHon then
      sketchForgedOnIdeal G Adv pc sc b rem (step + 1) (outs ++ [G.idealEval step x]) (hist ++ [(q, some r')])
    else G.sketchAccepts pc q rHon r'

theorem real_eq_passive_unless_forged {Sec ProbeCoin SessCoin Query Resp Plain Out : Type} [DecidableEq Resp]
    (G : AutoRegInferenceGame Sec ProbeCoin SessCoin Query Resp Plain Out)
    (Adv : MaliciousAutoRegWorker SessCoin Query Resp) (pc : ProbeCoin) (sc : SessCoin) (b : Bool)
    (hComplete : ∀ q rHon, G.sketchAccepts pc q rHon rHon = true)
    (hGoodNoise : ∀ step x,
      G.decrypt (G.secOf sc) step (G.honestResp sc step (G.encrypt (G.secOf sc) sc step x)) =
        G.idealEval step x) :
    ∀ rem step outs hist,
      sketchForgedOnIdeal G Adv pc sc b rem step outs hist = false →
      runRealAutoReg G Adv pc sc b rem step outs hist = runPassiveIdealAutoReg G Adv sc b rem step outs hist
  | 0, _, _, _, _ => rfl
  | rem + 1, step, outs, hist, hNoForge => by
    unfold sketchForgedOnIdeal at hNoForge
    unfold runRealAutoReg runPassiveIdealAutoReg
    dsimp only at hNoForge ⊢
    by_cases hEq : Adv.tamper sc step hist (G.encrypt (G.secOf sc) sc step (G.nextAct b outs)) =
        G.honestResp sc step (G.encrypt (G.secOf sc) sc step (G.nextAct b outs))
    · simp only [hEq, ↓reduceIte] at hNoForge ⊢
      rw [hComplete _ _]; simp only [↓reduceIte]; rw [hGoodNoise step (G.nextAct b outs)]
      exact real_eq_passive_unless_forged G Adv pc sc b hComplete hGoodNoise rem (step + 1) _ _ hNoForge
    · simp only [hEq, ↓reduceIte] at hNoForge ⊢; rw [hNoForge]; rfl

/-- **`PreDecryptSketchBlocksReactionOracle`** `[Mechanized, Constructive]`:
    Severs the adaptive `T`-step autoregressive IND-CPA^D decryption-reaction oracle completely,
    bounding malicious-worker advantage by passive zero-decryption IND-CPA advantage plus the
    `pc`-independent ideal forgery mass (`≤ T / q^τ`) and noise-overflow mass. -/
theorem PreDecryptSketchBlocksReactionOracle {Sec ProbeCoin SessCoin Query Resp Plain Out : Type}
    [DecidableEq Resp]
    (G : AutoRegInferenceGame Sec ProbeCoin SessCoin Query Resp Plain Out)
    (Adv : MaliciousAutoRegWorker SessCoin Query Resp)
    (pCoin : Fin G.Cp → ProbeCoin) (sCoin : Fin G.Cs → SessCoin) (T : Nat)
    (hComplete : ∀ i q rHon, G.sketchAccepts (pCoin i) q rHon rHon = true)
    (goodNoise : SessCoin → Bool)
    (hGood : ∀ sc, goodNoise sc = true → ∀ step x,
      G.decrypt (G.secOf sc) step (G.honestResp sc step (G.encrypt (G.secOf sc) sc step x)) =
        G.idealEval step x) :
    let realCount (b : Bool) := qsum G.Cp fun i => qsum G.Cs fun j =>
      if Adv.distinguish (runRealAutoReg G Adv (pCoin i) (sCoin j) b T 0 [] []) then 1 else 0
    let passiveCount (b : Bool) := qsum G.Cp fun _i => qsum G.Cs fun j =>
      if Adv.distinguish (runPassiveIdealAutoReg G Adv (sCoin j) b T 0 [] []) then 1 else 0
    let forgeOrNoiseCount (b : Bool) := qsum G.Cp fun i => qsum G.Cs fun j =>
      if sketchForgedOnIdeal G Adv (pCoin i) (sCoin j) b T 0 [] [] || !(goodNoise (sCoin j)) then 1 else 0
    natAbsDiff (realCount false) (realCount true) ≤
      natAbsDiff (passiveCount false) (passiveCount true) +
        forgeOrNoiseCount false + forgeOrNoiseCount true := by
  intro realCount passiveCount forgeOrNoiseCount
  have hBound : ∀ b : Bool, natAbsDiff (realCount b) (passiveCount b) ≤ forgeOrNoiseCount b := by
    intro b; dsimp only [realCount, passiveCount, forgeOrNoiseCount]
    refine Nat.le_trans (natAbsDiff_qsum_le _ _) (Nat.le_trans (qsum_le_qsum (fun _ => natAbsDiff_qsum_le _ _)) ?_)
    apply qsum_le_qsum; intro i; apply qsum_le_qsum; intro j
    by_cases hF : sketchForgedOnIdeal G Adv (pCoin i) (sCoin j) b T 0 [] [] = true
    · rw [hF]; simp [natAbsDiff]
      cases Adv.distinguish (runRealAutoReg G Adv (pCoin i) (sCoin j) b T 0 [] []) <;>
        cases Adv.distinguish (runPassiveIdealAutoReg G Adv (sCoin j) b T 0 [] []) <;> decide
    · have hF0 := Bool.eq_false_iff.mpr hF
      by_cases hGN : goodNoise (sCoin j) = true
      · rw [real_eq_passive_unless_forged G Adv (pCoin i) (sCoin j) b (hComplete i) (hGood _ hGN) T 0 [] [] hF0,
            hF0, hGN]; simp [natAbsDiff]
      · rw [hF0, Bool.eq_false_iff.mpr hGN]; simp [natAbsDiff]
        cases Adv.distinguish (runRealAutoReg G Adv (pCoin i) (sCoin j) b T 0 [] []) <;>
          cases Adv.distinguish (runPassiveIdealAutoReg G Adv (sCoin j) b T 0 [] []) <;> decide
  have h1 := hBound false; have h2 := hBound true
  have hTri1 := natAbsDiff_triangle (realCount false) (passiveCount false) (realCount true)
  have hTri2 := natAbsDiff_triangle (passiveCount false) (passiveCount true) (realCount true)
  unfold natAbsDiff at h1 h2 hTri1 hTri2 ⊢; omega

/-- Subring inverse time-shift `U^{-t}` (`U = X^d`) and row extractor `[U^t]`. -/
def subringShiftInv {T d : Nat} (t : Fin T) (p : Fin (T * d) → Int) (c : Fin (T * d)) : Int :=
  if _ht0 : t.val = 0 then p c
  else if hlt : c.val + t.val * d < T * d then p ⟨c.val + t.val * d, hlt⟩
  else -p ⟨c.val + t.val * d - T * d, by
    have := c.isLt; have := Nat.mul_le_mul_right d (Nat.le_of_lt t.isLt); omega⟩

def extractTimeRow {T d B_out : Nat}
    (M : Fin B_out → Fin (T * d) → Int) (t : Fin T) (ob : Fin B_out) (j_loc : Fin d) : Int :=
  M ob ⟨t.val * d + j_loc.val, by
    have ht : (t.val + 1) * d ≤ T * d := Nat.mul_le_mul_right d t.isLt
    have := j_loc.isLt
    rw [Nat.add_mul, Nat.one_mul] at ht; omega⟩

/-- **`ShiftEquivariantCourtHint`** `[Mechanized, Constructive]`:
    `L`-linearity reduces every row `t < T`'s packing residual to the single row-`0` operator `H'_0`
    evaluated at `U^{-t} ksk`. -/
theorem ShiftEquivariantCourtHint {T d L B_out : Nat} (hT : 0 < T)
    (packOp : (Fin L → Fin (T * d) → Int) → Fin B_out → Fin (T * d) → Int)
    (hEquiv : ∀ (t : Fin T) (ksk : Fin L → Fin (T * d) → Int) (ob : Fin B_out) (c : Fin (T * d)),
      packOp (fun l => subringShiftInv t (ksk l)) ob c = subringShiftInv t (packOp ksk ob) c)
    (H0 : Fin B_out → Fin d → Fin L → Fin (T * d) → Int)
    (hH0 : ∀ (ksk : Fin L → Fin (T * d) → Int) (ob : Fin B_out) (j_loc : Fin d),
      extractTimeRow (packOp ksk) ⟨0, hT⟩ ob j_loc =
        finSum (fun l : Fin L => finSum (fun c : Fin (T * d) => H0 ob j_loc l c * ksk l c)))
    (t : Fin T) (ksk : Fin L → Fin (T * d) → Int) (ob : Fin B_out) (j_loc : Fin d) :
    extractTimeRow (packOp ksk) t ob j_loc =
      finSum (fun l : Fin L =>
        finSum (fun c : Fin (T * d) => H0 ob j_loc l c * subringShiftInv t (ksk l) c)) := by
  rw [← hH0 (fun l => subringShiftInv t (ksk l)) ob j_loc]
  unfold extractTimeRow; rw [hEquiv t ksk ob]; unfold subringShiftInv
  by_cases ht0 : t.val = 0
  · simp only [ht0, ↓reduceDIte]
  · simp only [ht0, ↓reduceDIte]
    have hlt : 0 * d + j_loc.val + t.val * d < T * d := by
      have ht1 : (t.val + 1) * d ≤ T * d := Nat.mul_le_mul_right d t.isLt
      have := j_loc.isLt
      rw [Nat.add_mul, Nat.one_mul] at ht1; omega
    simp only [hlt, ↓reduceDIte]
    exact congrArg (packOp ksk ob) (Fin.ext (by dsimp; omega))

/-- **`dispute58_chunk16_shift_exact`** `[Mechanized, Constructive]`:
    When `d = 16 * cs`, every 16-residue `Dispute58` chunk `q_blk` of `U^{-t} p` equals `±1` times
    a single contiguous 16-residue chunk of `p`, enabling 1-root `Dispute58` Case A with `0 B` overhead. -/
theorem dispute58_chunk16_shift_exact {T cs : Nat}
    (t : Fin T) (p : Fin (T * (16 * cs)) → Int) (q_blk : Fin (T * cs)) (i : Fin 16) :
    let cIdx : Fin (T * (16 * cs)) := ⟨16 * q_blk.val + i.val, by
      have := q_blk.isLt; have := i.isLt; have _ := Nat.mul_le_mul_left 16 q_blk.isLt
      have : 16 * (T * cs) = T * (16 * cs) := by rw [← Nat.mul_assoc, Nat.mul_comm 16 T, Nat.mul_assoc]
      omega⟩
    subringShiftInv (d := 16 * cs) t p cIdx =
      if hNoWrap : q_blk.val + t.val * cs < T * cs then
        p ⟨16 * (q_blk.val + t.val * cs) + i.val, by
          have := i.isLt; have _ := Nat.mul_le_mul_left 16 hNoWrap
          have : 16 * (T * cs) = T * (16 * cs) := by rw [← Nat.mul_assoc, Nat.mul_comm 16 T, Nat.mul_assoc]
          omega⟩
      else
        -p ⟨16 * (q_blk.val + t.val * cs - T * cs) + i.val, by
          have _ := q_blk.isLt; have := Nat.mul_le_mul_right cs (Nat.le_of_lt t.isLt); have := i.isLt
          have hlt2 : q_blk.val + t.val * cs - T * cs < T * cs := by omega
          have _ := Nat.mul_le_mul_left 16 hlt2
          have : 16 * (T * cs) = T * (16 * cs) := by rw [← Nat.mul_assoc, Nat.mul_comm 16 T, Nat.mul_assoc]
          omega⟩ := by
  intro cIdx; unfold subringShiftInv
  have hr : 16 * (T * cs) = T * (16 * cs) := by rw [← Nat.mul_assoc, Nat.mul_comm 16 T, Nat.mul_assoc]
  have htd : t.val * (16 * cs) = 16 * (t.val * cs) := by rw [← Nat.mul_assoc, Nat.mul_comm t.val 16, Nat.mul_assoc]
  by_cases ht0 : t.val = 0
  · simp only [ht0, ↓reduceDIte]
    have hnw : q_blk.val + 0 * cs < T * cs := by have := q_blk.isLt; omega
    simp only [hnw, ↓reduceDIte]
    exact congrArg p (Fin.ext (by dsimp [cIdx]; omega))
  · simp only [ht0, ↓reduceDIte]
    by_cases hNoWrap : q_blk.val + t.val * cs < T * cs
    · simp only [hNoWrap, ↓reduceDIte]
      have hElemLt : cIdx.val + t.val * (16 * cs) < T * (16 * cs) := by
        dsimp [cIdx]; have := i.isLt; have _ := Nat.mul_le_mul_left 16 hNoWrap; omega
      simp only [hElemLt, ↓reduceDIte]; exact congrArg p (Fin.ext (by dsimp [cIdx]; omega))
    · simp only [hNoWrap, ↓reduceDIte]
      have hElemGe : ¬ (cIdx.val + t.val * (16 * cs) < T * (16 * cs)) := by
        dsimp [cIdx]; have _ := Nat.mul_le_mul_left 16 (show T * cs ≤ q_blk.val + t.val * cs by omega); omega
      simp only [hElemGe, ↓reduceDIte]
      exact congrArg (- ·) (congrArg p (Fin.ext (by
        dsimp [cIdx]; have _ := Nat.mul_le_mul_left 16 (show T * cs ≤ q_blk.val + t.val * cs by omega); omega)))

/-! ## 9. Split-Key Wrap-Around Rounding: `r_Q = Δ - 1` Flip Floor vs `Δ`-Aligned `m`-Party Lagrange Exactness -/

/-- Divisor-form primality corollary of `qStream58_prime` (`2 ≤ qStream58 ∧ ∀ d, d ∣ qStream58 → d = 1 ∨ d = qStream58`). -/
theorem qStream58_dvd_one_or_self :
    2 ≤ qStream58 ∧ ∀ d : Nat, d ∣ qStream58 → d = 1 ∨ d = qStream58 := by
  refine ⟨qStream58_prime.1, fun d hd => ?_⟩
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by unfold qStream58; omega)
  have hle : d ≤ qStream58 := Nat.le_of_dvd (by unfold qStream58; omega) hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdq : d = qStream58
    · exact Or.inr hdq
    · exact False.elim (qStream58_prime.2 d (by omega) (by omega) hd)

/-- Nearest-integer scaling `⌊z / Δ⌉ = ⌊(z + Δ / 2) / Δ⌋` for even scaling factor `Δ ≥ 2`. -/
def roundDiv (Δ z : Int) : Int := (z + Δ / 2) / Δ

/-- **Negative Floor (`unaligned_modulus_flips_wrapped_decrypt`):**
    When `Q ≡ Δ - 1 (mod Δ)` (`r_Q = Δ - 1`, even `Δ ≥ 4`), wrapping partial decryptions by `k * Q`
    shifts `roundDiv Δ` by `+k` ULPs even at zero noise `e = 0`, and shifts nearest-integer rounding
    by `-1` ULP for any valid negative noise `e ∈ [-Δ / 2, -Δ / 2 + k)`. -/
theorem unaligned_modulus_flips_wrapped_decrypt
    (Δ Q m e k : Int)
    (hΔ_pos : 4 ≤ Δ)
    (hΔ_even : Δ % 2 = 0)
    (hrQ : Q % Δ = Δ - 1)
    (hk_pos : 1 ≤ k)
    (hk_hi : k ≤ Δ / 2)
    (he_lo : -(Δ / 2) ≤ e)
    (he_hi : e < -(Δ / 2) + k) :
    roundDiv Δ (Δ * m + 0 + k * Q) = m + k * (Q / Δ) + k ∧
    roundDiv Δ (Δ * m + 0 + k * Q) ≠ m + k * (Q / Δ) ∧
    roundDiv Δ (Δ * m + e + k * Q) = m + k * ((Q + 1) / Δ) - 1 := by
  have hΔ_ne : Δ ≠ 0 := by omega
  have hQ_decomp : Q = Δ * (Q / Δ) + (Δ - 1) := by
    have := Int.emod_def Q Δ
    omega
  have hQ1_div : (Q + 1) / Δ = Q / Δ + 1 := by
    have hQ1 : Q + 1 = (Q / Δ + 1) * Δ := by
      have hmul : Δ * (Q / Δ) + Δ = (Q / Δ + 1) * Δ := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm]
      omega
    rw [hQ1, Int.mul_ediv_cancel _ hΔ_ne]
  have hkQ_expand : k * Q = k * (Q / Δ) * Δ + k * Δ - k := by
    calc
      k * Q = k * (Δ * (Q / Δ) + (Δ - 1)) := by rw [← hQ_decomp]
      _ = k * (Δ * (Q / Δ)) + k * (Δ - 1) := Int.mul_add _ _ _
      _ = k * (Q / Δ) * Δ + (k * Δ - k * 1) := by
            rw [Int.mul_comm Δ (Q / Δ), Int.mul_assoc, Int.mul_sub]
      _ = k * (Q / Δ) * Δ + k * Δ - k := by omega
  have hzero_expand : Δ * m + 0 + k * Q + Δ / 2 = (Δ / 2 - k) + (m + k * (Q / Δ) + k) * Δ := by
    have h3 : (m + k * (Q / Δ) + k) * Δ = Δ * m + k * (Q / Δ) * Δ + k * Δ := by
      rw [Int.add_mul, Int.add_mul, Int.mul_comm m Δ]
    omega
  have hzero_rem : (Δ / 2 - k) / Δ = 0 := by
    apply Int.ediv_eq_zero_of_lt <;> omega
  constructor
  · unfold roundDiv
    rw [hzero_expand, Int.add_mul_ediv_right _ _ hΔ_ne, hzero_rem]
    omega
  constructor
  · unfold roundDiv
    rw [hzero_expand, Int.add_mul_ediv_right _ _ hΔ_ne, hzero_rem]
    omega
  · unfold roundDiv
    rw [hQ1_div]
    have hexpand : Δ * m + e + k * Q + Δ / 2 = (e - k + Δ / 2 + Δ) + (m + k * (Q / Δ + 1) - 1) * Δ := by
      have h3 : (m + k * (Q / Δ + 1) - 1) * Δ = Δ * m + k * (Q / Δ) * Δ + k * Δ - Δ := by
        calc
          (m + k * (Q / Δ + 1) - 1) * Δ
            = (m + (k * (Q / Δ) + k * 1) - 1) * Δ := by rw [Int.mul_add]
          _ = (m + (k * (Q / Δ) + k * 1)) * Δ - 1 * Δ := Int.sub_mul _ _ _
          _ = m * Δ + (k * (Q / Δ) + k * 1) * Δ - 1 * Δ := by rw [Int.add_mul]
          _ = m * Δ + (k * (Q / Δ) * Δ + k * 1 * Δ) - 1 * Δ := by rw [Int.add_mul]
          _ = Δ * m + k * (Q / Δ) * Δ + k * Δ - Δ := by
                rw [Int.mul_comm m Δ, Int.mul_one, Int.one_mul]
                omega
      omega
    rw [hexpand, Int.add_mul_ediv_right _ _ hΔ_ne]
    have hrem : (e - k + Δ / 2 + Δ) / Δ = 0 := by
      apply Int.ediv_eq_zero_of_lt <;> omega
    omega

private theorem qStream58_int_pow2_props :
    ∀ d : Fin 29, 1 ≤ d.val →
      (2 : Int) ≤ (2 : Int) ^ d.val ∧
      ((2 : Int) ^ d.val) % 2 = 0 ∧
      ((Int.ofNat qStream58 - 1) / ((2 : Int) ^ d.val)) * ((2 : Int) ^ d.val) + 1 = Int.ofNat qStream58 := by
  decide

private theorem qStream58_int_quot_dvd_ring :
    ∀ d r : Fin 29, d.val + r.val ≤ 28 →
      (((Int.ofNat qStream58 - 1) / ((2 : Int) ^ d.val)) / ((2 : Int) ^ r.val)) * ((2 : Int) ^ r.val)
      = (Int.ofNat qStream58 - 1) / ((2 : Int) ^ d.val) := by
  decide

/-- **Positive Theorem (`delta_aligned_rQ_eq_one_exact_split_decrypt`):**
    For `Q = qStream58 = 2^58 - 9 * 2^28 + 1` and `Δ = 2^d` (`1 ≤ d ≤ 28`), wrapping partial decryptions
    by `k · Q` shifts `⌊· / Δ⌉` by the exact integer multiple `k · (Q - 1) / Δ` whenever `-Δ / 2 ≤ e + k < Δ / 2`. -/
theorem delta_aligned_rQ_eq_one_exact_split_decrypt
    (d : Fin 29) (hd : 1 ≤ d.val)
    (m e k : Int)
    (he_lo : -(((2 : Int) ^ d.val) / 2) ≤ e + k)
    (he_hi : e + k < ((2 : Int) ^ d.val) / 2) :
    let Δ : Int := (2 : Int) ^ d.val
    let Q : Int := Int.ofNat qStream58
    roundDiv Δ (Δ * m + e + k * Q) = m + k * ((Q - 1) / Δ) := by
  intro Δ Q
  rcases qStream58_int_pow2_props d hd with ⟨_hΔ_pos, _hΔ_even, hQ_eq⟩
  have hΔ_ne : Δ ≠ 0 := by dsimp [Δ]; omega
  have hQ_decomp : Q = ((Q - 1) / Δ) * Δ + 1 := hQ_eq.symm
  unfold roundDiv
  have hexpand : Δ * m + e + k * Q + Δ / 2 = (e + k + Δ / 2) + (m + k * ((Q - 1) / Δ)) * Δ := by
    have hkQ : k * Q = k * (((Q - 1) / Δ) * Δ + 1) := congrArg (k * ·) hQ_decomp
    have hkQ2 : k * (((Q - 1) / Δ) * Δ + 1) = k * ((Q - 1) / Δ) * Δ + k := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have hmul : (m + k * ((Q - 1) / Δ)) * Δ = Δ * m + k * ((Q - 1) / Δ) * Δ := by
      rw [Int.add_mul, Int.mul_comm m Δ]
    omega
  rw [hexpand, Int.add_mul_ediv_right _ _ hΔ_ne]
  have hrem : (e + k + Δ / 2) / Δ = 0 := by
    apply Int.ediv_eq_zero_of_lt
    · dsimp [Δ] at *; omega
    · dsimp [Δ] at *; omega
  omega

/-- Ring-modulus corollary: when `d + r ≤ 28`, `(qStream58 - 1) / 2^d` is an exact multiple of `2^r`. -/
theorem delta_aligned_wrap_vanishes_mod_ring
    (d r : Fin 29) (hd : 1 ≤ d.val) (hdr : d.val + r.val ≤ 28)
    (m e k : Int)
    (he_lo : -(((2 : Int) ^ d.val) / 2) ≤ e + k)
    (he_hi : e + k < ((2 : Int) ^ d.val) / 2) :
    (roundDiv ((2 : Int) ^ d.val) (((2 : Int) ^ d.val) * m + e + k * Int.ofNat qStream58)) % ((2 : Int) ^ r.val)
    = m % ((2 : Int) ^ r.val) := by
  rw [delta_aligned_rQ_eq_one_exact_split_decrypt d hd m e k he_lo he_hi]
  have hquot := (qStream58_int_quot_dvd_ring d r hdr).symm
  rw [hquot, ← Int.mul_assoc, Int.add_mul_emod_self_right]

/-- Arbitrary `m`-party Shamir Lagrange / additive modular combination
    `u = (∑_{i=0}^{m-1} λ_i · u_i) mod qStream58 ∈ [0, qStream58)`. -/
def lagrangeModCombine (m : Nat) (lam u_share : Fin m → Int) : Int :=
  (rangeSum m (fun i => if hi : i < m then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0)) % Int.ofNat qStream58

/-- Canonical modular decryption phase `(b_star - u) mod qStream58 ∈ [0, qStream58)`. -/
def streamPhaseModQ (b_star u : Int) : Int :=
  (b_star - u) % Int.ofNat qStream58

private theorem qStream58_int_scale_ring_bounds :
    ∀ d r : Fin 29, 1 ≤ d.val → d.val + r.val ≤ 28 →
      (2 : Int) ≤ (2 : Int) ^ d.val ∧
      (1 : Int) ≤ (2 : Int) ^ r.val ∧
      ((2 : Int) ^ d.val) * ((2 : Int) ^ r.val) ≤ (2 : Int) ^ 28 ∧
      (2 : Int) ^ 28 < Int.ofNat qStream58 := by
  decide

/-- **End-to-End `m`-Party Shamir/Additive Modular Wrap & Exact Split-Decrypt Theorem
    (`m_share_lagrange_wrap_le_one_exact_decrypt`):**
    Derives `k ∈ {0, 1}` modular wrap unconditionally from `m_pt ∈ [0, 2^r)` (`d + r ≤ 28`) and
    `|e| < Δ / 2 - 1` with **zero** wrap-count hypotheses, proving `(roundDiv Δ phase) % 2^r = m_pt`! -/
theorem m_share_lagrange_wrap_le_one_exact_decrypt
    (d r : Fin 29) (hd : 1 ≤ d.val) (hdr : d.val + r.val ≤ 28)
    (numParties : Nat) (lam u_share : Fin numParties → Int)
    (b_star m_pt e : Int)
    (hm_pt : 0 ≤ m_pt ∧ m_pt < (2 : Int) ^ r.val)
    (hcipher :
      b_star % Int.ofNat qStream58 =
        (rangeSum numParties (fun i => if hi : i < numParties then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0) +
         ((2 : Int) ^ d.val) * m_pt + e) % Int.ofNat qStream58)
    (he_abs : Int.ofNat e.natAbs < ((2 : Int) ^ d.val) / 2 - 1) :
    let Q := Int.ofNat qStream58
    let Δ := (2 : Int) ^ d.val
    let M_ring := (2 : Int) ^ r.val
    let u := lagrangeModCombine numParties lam u_share
    let phase := streamPhaseModQ b_star u
    0 ≤ u ∧ u < Q ∧
    0 ≤ phase ∧ phase < Q ∧
    ∃ k : Int,
      (k = 0 ∨ k = 1) ∧
      phase = Δ * m_pt + e + k * Q ∧
      (roundDiv Δ phase) % M_ring = m_pt % M_ring ∧
      (roundDiv Δ phase) % M_ring = m_pt := by
  intro Q Δ M_ring u phase
  have hQ_pos : 0 < Q := by dsimp [Q]; decide
  rcases qStream58_int_scale_ring_bounds d r hd hdr with ⟨_hΔ_ge2, _hM_ge1, hProd_le, h28_lt_Q⟩
  have hu_lo : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hu_hi : u < Q := Int.emod_lt_of_pos _ hQ_pos
  have hph_lo : 0 ≤ phase := Int.emod_nonneg _ (by omega)
  have hph_hi : phase < Q := Int.emod_lt_of_pos _ hQ_pos
  let S := rangeSum numParties (fun i => if hi : i < numParties then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0)
  let v := Δ * m_pt + e
  have hphase_eq_vmod : phase = v % Q := by
    dsimp only [phase, streamPhaseModQ, u, lagrangeModCombine, S, v, Q, Δ]
    rw [Int.sub_emod b_star (S % Int.ofNat qStream58) (Int.ofNat qStream58),
        Int.emod_emod_of_dvd S (Int.dvd_refl (Int.ofNat qStream58)),
        hcipher]
    have hsum_split : S + (((2 : Int) ^ d.val) * m_pt + e) = S + ((2 : Int) ^ d.val) * m_pt + e := by omega
    rw [← hsum_split, ← Int.sub_emod (S + (((2 : Int) ^ d.val) * m_pt + e)) S (Int.ofNat qStream58)]
    have hcancel : S + (((2 : Int) ^ d.val) * m_pt + e) - S = ((2 : Int) ^ d.val) * m_pt + e := by omega
    rw [hcancel]
  have hm_le : m_pt ≤ M_ring - 1 := by dsimp [M_ring]; omega
  have hΔm_lo : 0 ≤ Δ * m_pt := Int.mul_nonneg (by dsimp [Δ] at *; omega) hm_pt.1
  have hΔm_hi : Δ * m_pt ≤ Δ * M_ring - Δ := by
    have hmul : Δ * m_pt ≤ Δ * (M_ring - 1) :=
      Int.mul_le_mul_of_nonneg_left hm_le (by dsimp [Δ] at *; omega)
    have hsub : Δ * (M_ring - 1) = Δ * M_ring - Δ := by rw [Int.mul_sub, Int.mul_one]
    omega
  have hv_lo : -Q < v := by dsimp [v, Δ, M_ring, Q] at *; omega
  have hv_hi : v < Q := by dsimp [v, Δ, M_ring, Q] at *; omega
  have hm_mod : m_pt % M_ring = m_pt := Int.emod_eq_of_lt hm_pt.1 hm_pt.2
  refine ⟨hu_lo, hu_hi, hph_lo, hph_hi, ?_⟩
  by_cases hv_nonneg : 0 ≤ v
  · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      have hph0 : phase = Δ * m_pt + e + 0 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph0]
      exact delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 0
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega)
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      have hph0 : phase = Δ * m_pt + e + 0 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph0, delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 0
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega), hm_mod]
  · refine ⟨1, Or.inr rfl, ?_, ?_, ?_⟩
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]; exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]; exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      have hph1 : phase = Δ * m_pt + e + 1 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph1]
      exact delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 1
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega)
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]; exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      have hph1 : phase = Δ * m_pt + e + 1 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph1, delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 1
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega), hm_mod]

/-- Concrete non-vacuity witness on `Everyday80` (`d = 20, r = 8`) with a `5`-party Lagrange sum `> 3 * qStream58`
    and negative RLWE noise `e = -100` where the `k = 1` wrap branch actively fires yet recovers `m_pt = 0`! -/
theorem m_share_lagrange_wrap_everyday80_witness :
    let d : Fin 29 := ⟨20, by decide⟩
    let r : Fin 29 := ⟨8, by decide⟩
    let lam : Fin 5 → Int := fun i => Int.ofNat (i.val + 2)
    let u_sh : Fin 5 → Int := fun _ => Int.ofNat (qStream58 - 7)
    let S := rangeSum 5 (fun i => if hi : i < 5 then lam ⟨i, hi⟩ * u_sh ⟨i, hi⟩ else 0)
    let m_pt : Int := 0
    let e : Int := -100
    let b_star : Int := (S + ((2 : Int) ^ d.val) * m_pt + e) % Int.ofNat qStream58
    let u := lagrangeModCombine 5 lam u_sh
    let phase := streamPhaseModQ b_star u
    3 * Int.ofNat qStream58 < S ∧
    phase = e + 1 * Int.ofNat qStream58 ∧
    (roundDiv ((2 : Int) ^ d.val) phase) % ((2 : Int) ^ r.val) = m_pt := by
  decide

end Hfhss.StreamReinsPire

#assert_std_axioms
  Hfhss.StreamReinsPire.scan_extract0
  Hfhss.StreamReinsPire.hint_extract0
  Hfhss.StreamReinsPire.lwe_phase_eq_hint
  Hfhss.StreamReinsPire.scan_phase
  Hfhss.StreamReinsPire.mulNegacyclic_basis_sum
  Hfhss.StreamReinsPire.ks_exact
  Hfhss.StreamReinsPire.step_phase
  Hfhss.StreamReinsPire.chain_phase
  Hfhss.StreamReinsPire.zc_closed
  Hfhss.StreamReinsPire.minus_key_relation
  Hfhss.StreamReinsPire.two_mask_phase
  Hfhss.StreamReinsPire.two_mask_decrypt
  Hfhss.StreamReinsPire.decode_exact
  Hfhss.StreamReinsPire.center_of_small
  Hfhss.StreamReinsPire.no_wrap
  Hfhss.StreamReinsPire.decode_phase
  Hfhss.StreamReinsPire.ev80_budget
  Hfhss.StreamReinsPire.std128_budget
  Hfhss.StreamReinsPire.ev80_58b_budget
  Hfhss.StreamReinsPire.std128_58b_budget
  Hfhss.StreamReinsPire.ev80_58b_decode_exact
  Hfhss.StreamReinsPire.std128_58b_decode_exact
  Hfhss.StreamReinsPire.reject_reads_zero
  Hfhss.StreamReinsPire.verdict_secret_independent
  Hfhss.StreamReinsPire.leaky_verdict_distinguishes
  Hfhss.StreamReinsPire.probe_adjoint
  Hfhss.StreamReinsPire.probe_unique
  Hfhss.StreamReinsPire.scan_probe_adjoint
  Hfhss.StreamReinsPire.direct_complete
  Hfhss.StreamReinsPire.direct_sound
  Hfhss.StreamReinsPire.wrap_pair_residue
  Hfhss.StreamReinsPire.qStream58_prime
  Hfhss.StreamReinsPire.qStream58_dvd_one_or_self
  Hfhss.StreamReinsPire.qStream58_mod_two_pow
  Hfhss.StreamReinsPire.ev80_budget_58
  Hfhss.StreamReinsPire.std128_budget_58
  Hfhss.StreamReinsPire.galoisOddMap_bijective
  Hfhss.StreamReinsPire.slotOrbit_bijective
  Hfhss.StreamReinsPire.horner_ntt_slot_operator
  Hfhss.StreamReinsPire.EpochToeplitzRlweEquiv
  Hfhss.StreamReinsPire.block_negacyclic_toeplitz_cancels_secret
  Hfhss.StreamReinsPire.distinctA_blocks_rotation_cancellation
  Hfhss.StreamReinsPire.PreDecryptSketchBlocksReactionOracle
  Hfhss.StreamReinsPire.ShiftEquivariantCourtHint
  Hfhss.StreamReinsPire.dispute58_chunk16_shift_exact
  Hfhss.StreamReinsPire.unaligned_modulus_flips_wrapped_decrypt
  Hfhss.StreamReinsPire.delta_aligned_rQ_eq_one_exact_split_decrypt
  Hfhss.StreamReinsPire.delta_aligned_wrap_vanishes_mod_ring
  Hfhss.StreamReinsPire.m_share_lagrange_wrap_le_one_exact_decrypt
  Hfhss.StreamReinsPire.m_share_lagrange_wrap_everyday80_witness
