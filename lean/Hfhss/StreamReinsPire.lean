import Hfhss.TracedMatrixHss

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

/-- The shipped `Standard128` derivation (`delta_bits = 32`, `msg_abs_max = 2^21 - 2`). -/
theorem std128_budget : 2 * ((2 ^ 32 : Int) * (2 ^ 21 - 2 + 1) + 2 ^ 31) < 18014398508400641 := by
  decide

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

/-! ## 7. Deployed shapes and the happy-path wire -/

/-- The ring and gadget shape of a `StreamReinsPIRe-PTQ1` deployment. -/
structure StreamShape where
  n : Nat
  qBits : Nat
  zBits : Nat
  ell : Nat

def everyday80 : StreamShape := ⟨2048, 54, 14, 4⟩
def standard128 : StreamShape := ⟨4096, 54, 14, 4⟩

/-- Bytes of one direct sketch: `tau` packing probes of `ell` ring elements and `tau` scan vectors of `K` residues,
each residue at `qBits` bits. -/
def sketchBytes (s : StreamShape) (tau k : Nat) : Nat := (tau * (s.ell * s.n + k) * s.qBits + 7) / 8

/-- Bytes of `rows x nCols` live coefficients of `b*` at `qBits` bits. -/
def responseBytes (s : StreamShape) (rows nCols : Nat) : Nat := (rows * nCols * s.qBits + 7) / 8

/-- The unpacked response being replaced: `Y5` at 5 bytes, `Z` at 3 bytes and `b*` at 54 bits, per column. -/
def legacyBitsPerCol (s : StreamShape) : Nat := 8 * (5 + 3) + s.qBits

theorem ev80_response_per_col : responseBytes everyday80 1 8 = 54 := by decide
theorem std128_response_per_col : responseBytes standard128 1 8 = 54 := by decide
theorem ev80_legacy_over_direct : legacyBitsPerCol everyday80 = 118 ∧ everyday80.qBits = 54 := by decide
theorem std128_legacy_over_direct : legacyBitsPerCol standard128 = 118 ∧ standard128.qBits = 54 := by decide
theorem ev80_sketch_bytes (k : Nat) : sketchBytes everyday80 2 k = (2 * (4 * 2048 + k) * 54 + 7) / 8 := rfl
theorem ev80_sketch_5120 : sketchBytes everyday80 2 5120 = 179_712 := by decide
theorem std128_sketch_5120 : sketchBytes standard128 2 5120 = 290_304 := by decide


end Hfhss.StreamReinsPire
