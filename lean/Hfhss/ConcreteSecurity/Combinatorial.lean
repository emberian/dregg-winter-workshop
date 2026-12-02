import Hfhss.AuthenticatedShares

/-!
# Exact counting bounds (`ConcreteSecurity/Combinatorial.lean`)

Bounds that are statements about natural numbers, with no real-number model.

1. **Binomials.** `choose` by Pascal's rule; `choose_mul_descFact`:
   `C(n, k) · k (k-1) ⋯ (k-w+1) = C(n-w, k-w) · n (n-1) ⋯ (n-w+1)`, which lets ratios of binomials
   that are far too large to evaluate be compared through two short products.
2. **Prange ISD on the dual Ring-LPN instance** of `dark-pcg-custody` (`silent_pcg.rs`:
   `RING_N = 2^14`, `LPN_C = 4`, `LPN_T = 16`). Cost model `prangeSuccess`: one iteration picks an
   information set of `k` of the `n = c N` positions and succeeds iff it avoids the `w = c t` error
   positions, for an error uniform among weight-`w` vectors: probability `C(n-w, k-w) / C(n, k)`.
   `prange_iterations`: that probability is at most `2^-128`.
3. **Arora–Ge sample count** for the Compact Matrix-LWE rows: linearisation over an error support of
   size `D` has `C(n + D, D)` monomials and needs as many samples; the key releases at most
   `SAMPLE_CAP = 2^16`.
4. **MAC checks**: a list of `Q` deviating streams is accepted by at most `Q` of the `p61` values of
   the unknown key part (`mac_many_streams`), from `mac_stream_forgery_le_one`.
5. **One-hot sketch**: `510 / p61 ≤ 2^-51` (`one_hot_sketch_bits`), from
   `one_hot_sketch_soundness_fp61`.
-/

namespace Hfhss.ConcreteSecurity

/-! ## 1. Binomials -/

/-- Binomial coefficient by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- `(n + 1) · C(n, k) = C(n + 1, k + 1) · (k + 1)`. -/
theorem succ_mul_choose : ∀ n k : Nat, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by decide
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have ih := succ_mul_choose n 0
    rw [choose_zero_right] at ih
    show (n + 1 + 1) * choose (n + 1) 0 = (choose (n + 1) 0 + choose (n + 1) (0 + 1)) * (0 + 1)
    rw [choose_zero_right]
    omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose n k
    have ih2 := succ_mul_choose n (k + 1)
    rw [choose_succ_succ (n + 1) (k + 1)]
    rw [choose_succ_succ n k] at ih1 ⊢
    generalize choose n k = a at *
    generalize choose n (k + 1) = b at *
    generalize choose (n + 1) (k + 1 + 1) = d at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
    omega

theorem choose_pos : ∀ n k : Nat, k ≤ n → 0 < choose n k
  | n, 0, _ => by rw [choose_zero_right]; exact Nat.one_pos
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    rw [choose_succ_succ]
    exact Nat.lt_of_lt_of_le (choose_pos n k (by omega)) (Nat.le_add_right _ _)

/-- `n (n-1) ⋯ (n-w+1)`. -/
def descFact (n : Nat) : Nat → Nat
  | 0 => 1
  | w + 1 => n * descFact (n - 1) w

/-- `C(n, k) · k^{\underline{w}} = C(n - w, k - w) · n^{\underline{w}}` for `w ≤ k ≤ n`. -/
theorem choose_mul_descFact : ∀ (w n k : Nat), w ≤ k → k ≤ n →
    choose n k * descFact k w = choose (n - w) (k - w) * descFact n w
  | 0, n, k, _, _ => by simp [descFact]
  | w + 1, n + 1, k + 1, hw, hk => by
    have ih := choose_mul_descFact w n k (by omega) (by omega)
    have hs := succ_mul_choose n k
    simp only [descFact, Nat.succ_sub_succ]
    calc choose (n + 1) (k + 1) * ((k + 1) * descFact k w)
        = (choose (n + 1) (k + 1) * (k + 1)) * descFact k w := by ac_rfl
      _ = (n + 1) * choose n k * descFact k w := by rw [← hs]
      _ = (n + 1) * (choose n k * descFact k w) := by ac_rfl
      _ = (n + 1) * (choose (n - w) (k - w) * descFact n w) := by rw [ih]
      _ = choose (n - w) (k - w) * ((n + 1) * descFact n w) := by ac_rfl
  | w + 1, 0, k + 1, _, hk => by omega
  | w + 1, n, 0, hw, _ => by omega

/-! ## 2. Prange ISD on the dual Ring-LPN instance -/

/-- `dark-pcg-custody::silent_pcg`: `RING_N`, `LPN_C`, `LPN_T`. -/
structure LpnParams where
  ringN : Nat
  c : Nat
  t : Nat
  deriving Repr, DecidableEq

/-- Code length `n = c N`. -/
def LpnParams.len (L : LpnParams) : Nat := L.c * L.ringN
/-- Information-set size `k = N` (the dual instance `H e = x`, `H ∈ F^{N × cN}`). -/
def LpnParams.dim (L : LpnParams) : Nat := L.ringN
/-- Error weight `w = c t`. -/
def LpnParams.weight (L : LpnParams) : Nat := L.c * L.t

/-- **Prange cost model.** One iteration succeeds with probability `C(n-w, k-w) / C(n, k)`: this
    states that the fraction is at most `2^-bits`. -/
def PrangeSuccessLe (L : LpnParams) (bits : Nat) : Prop :=
  choose (L.len - L.weight) (L.dim - L.weight) * 2 ^ bits ≤ choose L.len L.dim

/-- The product comparison that decides `PrangeSuccessLe`. -/
def prangeCheck (L : LpnParams) (bits : Nat) : Bool :=
  decide (L.weight ≤ L.dim) && decide (L.dim ≤ L.len) &&
    decide (2 ^ bits * descFact L.dim L.weight ≤ descFact L.len L.weight)

theorem descFact_pos : ∀ (w n : Nat), w ≤ n → 0 < descFact n w
  | 0, _, _ => Nat.one_pos
  | w + 1, n + 1, h => Nat.mul_pos (Nat.succ_pos n) (descFact_pos w n (by omega))
  | w + 1, 0, h => by omega

theorem prangeCheck_sound {L : LpnParams} {bits : Nat} (h : prangeCheck L bits = true) :
    PrangeSuccessLe L bits := by
  simp only [prangeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hk⟩, hc⟩ := h
  have hid := choose_mul_descFact L.weight L.len L.dim hw hk
  unfold PrangeSuccessLe
  apply Nat.le_of_mul_le_mul_right _ (descFact_pos L.weight L.dim hw)
  calc choose (L.len - L.weight) (L.dim - L.weight) * 2 ^ bits * descFact L.dim L.weight
      = choose (L.len - L.weight) (L.dim - L.weight) * (2 ^ bits * descFact L.dim L.weight) := by ac_rfl
    _ ≤ choose (L.len - L.weight) (L.dim - L.weight) * descFact L.len L.weight := Nat.mul_le_mul_left _ hc
    _ = choose L.len L.dim * descFact L.dim L.weight := hid.symm

/-- The converse, for teeth: if the product comparison fails, so does the bound. -/
theorem prangeCheck_complete {L : LpnParams} {bits : Nat} (hw : L.weight ≤ L.dim) (hk : L.dim ≤ L.len)
    (h : PrangeSuccessLe L bits) : 2 ^ bits * descFact L.dim L.weight ≤ descFact L.len L.weight := by
  have hid := choose_mul_descFact L.weight L.len L.dim hw hk
  unfold PrangeSuccessLe at h
  have hpos : 0 < choose (L.len - L.weight) (L.dim - L.weight) := choose_pos _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc choose (L.len - L.weight) (L.dim - L.weight) * (2 ^ bits * descFact L.dim L.weight)
      = choose (L.len - L.weight) (L.dim - L.weight) * 2 ^ bits * descFact L.dim L.weight := by ac_rfl
    _ ≤ choose L.len L.dim * descFact L.dim L.weight := Nat.mul_le_mul_right _ h
    _ = choose (L.len - L.weight) (L.dim - L.weight) * descFact L.len L.weight := hid

/-- The shipped parameters: `N = 2^14`, `c = 4`, `t = 16`. -/
def pcgLpn : LpnParams := ⟨2 ^ 14, 4, 16⟩

/-- **Prange on the shipped dual Ring-LPN instance** (`n = 65536`, `k = 16384`, `w = 64`): one
    iteration succeeds with probability at most `2^-128`. -/
theorem prange_iterations : PrangeSuccessLe pcgLpn 128 := prangeCheck_sound (by decide +kernel)

/-- Tooth: `2^-129` is false; the level is `128` to the bit. -/
theorem rejects_prange_not_129 : ¬ PrangeSuccessLe pcgLpn 129 := by
  intro h
  have := prangeCheck_complete (by decide) (by decide) h
  exact absurd this (by decide +kernel)

/-- Tooth: with `t = 15` nonzeros per polynomial the same bound fails. -/
theorem rejects_prange_t15 : ¬ PrangeSuccessLe ⟨2 ^ 14, 4, 15⟩ 128 := by
  intro h
  have := prangeCheck_complete (by decide) (by decide) h
  exact absurd this (by decide +kernel)

/-- With every one of the `N` cyclic shifts of the target credited as a separate target (a factor
    `N = 2^14` on the success probability, the most a decoding-one-out-of-many argument on a
    quasi-cyclic code can claim), the per-iteration success is still at most `2^-114`. -/
theorem prange_iterations_with_shift_credit :
    choose (pcgLpn.len - pcgLpn.weight) (pcgLpn.dim - pcgLpn.weight) * pcgLpn.ringN * 2 ^ 114
      ≤ choose pcgLpn.len pcgLpn.dim := by
  have h := prange_iterations
  unfold PrangeSuccessLe at h
  have e : pcgLpn.ringN * 2 ^ 114 = 2 ^ 128 := by decide
  rw [Nat.mul_assoc, e]; exact h

/-! ## 3. Arora–Ge sample count -/

/-- `compact_mlwe::SAMPLE_CAP`: rows ever encrypted under one key. -/
def sampleCap : Nat := 2 ^ 16

/-- Monomials of degree at most `D` in `n` variables: `C(n + D, D)`. -/
def aroraGeMonomials (n D : Nat) : Nat := choose (n + D) D

theorem aroraGe_mul_factorial (n D : Nat) :
    aroraGeMonomials n D * descFact D D = descFact (n + D) D := by
  have h := choose_mul_descFact D (n + D) D (Nat.le_refl _) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel, Nat.sub_self, choose_zero_right, Nat.one_mul] at h
  exact h

/-- `cap < C(n + D, D)` from `cap · D! < (n + D)^{\underline{D}}`. -/
theorem aroraGe_needs_more_samples {n D cap : Nat} (h : cap * descFact D D < descFact (n + D) D) :
    cap < aroraGeMonomials n D := by
  rw [← aroraGe_mul_factorial] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- **Compact Matrix-LWE, `d_lwe = 2560`, one corrupt custodian** (noise support `{-2, …, 2}`):
    linearisation needs more than `2^16` samples under one key. -/
theorem aroraGe_cap_2560_one_corrupt : sampleCap < aroraGeMonomials 2560 5 :=
  aroraGe_needs_more_samples (by decide +kernel)

/-- Two corrupt custodians (noise support `{-1, 0, 1}`). -/
theorem aroraGe_cap_2560_two_corrupt : sampleCap < aroraGeMonomials 2560 3 :=
  aroraGe_needs_more_samples (by decide +kernel)

/-- No corrupt custodian (noise support `{-3, …, 3}`). -/
theorem aroraGe_cap_2560_joint : sampleCap < aroraGeMonomials 2560 7 :=
  aroraGe_needs_more_samples (by decide +kernel)

/-- `Q5`, `d_lwe = 2048`, the three views. -/
theorem aroraGe_cap_2048 :
    sampleCap < aroraGeMonomials 2048 5 ∧ sampleCap < aroraGeMonomials 2048 3 ∧
      sampleCap < aroraGeMonomials 2048 7 :=
  ⟨aroraGe_needs_more_samples (by decide +kernel), aroraGe_needs_more_samples (by decide +kernel),
    aroraGe_needs_more_samples (by decide +kernel)⟩

set_option exponentiation.threshold 20000 in
/-- Tooth: the cap is what stops the attack. Given `C(n + D, D)` samples, linear algebra at exponent
    `ω = 2.37` on the one-corrupt system costs `M^2.37 < 2^128`. -/
theorem rejects_aroraGe_cost_below_128_without_cap : aroraGeMonomials 2560 5 ^ 237 < 2 ^ (128 * 100) := by
  have h := aroraGe_mul_factorial 2560 5
  have hlt : descFact (2560 + 5) 5 ^ 237 < 2 ^ (128 * 100) * descFact 5 5 ^ 237 := by decide +kernel
  rw [← h, Nat.mul_pow] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Tooth: a cap of `2^50` would not be enough. -/
theorem rejects_aroraGe_cap_2_50 : ¬ (2 ^ 50 < aroraGeMonomials 2560 5) := by
  intro h
  have h2 := aroraGe_mul_factorial 2560 5
  have : 2 ^ 50 * descFact 5 5 < descFact (2560 + 5) 5 := by
    rw [← h2]; exact Nat.mul_lt_mul_of_pos_right h (by decide)
  exact absurd this (by decide +kernel)

/-- `subring_ct_pt::PT6_JOINT_KEY_ROW_CAP` and `c127_ctct_lora::C127_SAMPLE_CAP`: `2^24` rows. -/
def pt6JointCap : Nat := 2 ^ 24

/-- **Tier-1 `n = 2304` tightened cap (`2^24`)**: blocks Arora–Ge linearisation even against two corrupt
    custodians (`D = 3`, `C(2307, 3) = 2^30.9`) as well as one corrupt custodian (`D = 5`). -/
theorem aroraGe_cap_pt6_2304 :
    pt6JointCap < aroraGeMonomials 2304 3 ∧ pt6JointCap < aroraGeMonomials 2304 5 :=
  ⟨aroraGe_needs_more_samples (by decide +kernel), aroraGe_needs_more_samples (by decide +kernel)⟩

/-- Tooth: the former `2^40` joint cap left two-corrupt Arora–Ge (`D = 3`, `2^30.9` monomials) open. -/
theorem rejects_aroraGe_pt6_2_40_fails_two_corrupt : ¬ (2 ^ 40 < aroraGeMonomials 2304 3) := by
  intro h
  have h2 := aroraGe_mul_factorial 2304 3
  have : 2 ^ 40 * descFact 3 3 < descFact (2304 + 3) 3 := by
    rw [← h2]; exact Nat.mul_lt_mul_of_pos_right h (by decide)
  exact absurd this (by decide +kernel)

/-! ## 4. MAC checks over a whole run -/

/-- Some stream of the list is accepted by the key part `D`. -/
def anyStreamAccepts (K D : Fp61) : List (List (Fp61 × Fp61)) → Bool
  | [] => false
  | s :: rest => FinFieldSpec.streamAccepts fp61Field K D s || anyStreamAccepts K D rest

/-- A stream that carries a deviation: some entry has a value error or a MAC error. -/
def BadStream (s : List (Fp61 × Fp61)) : Prop :=
  ∃ p ∈ s, p.1 ≠ fp61Field.zero ∨ p.2 ≠ fp61Field.zero

/-- **`Q` deviating streams.** The corrupt custodian's deviations along the non-aborting path of a run
    form a list of streams, each with at least one error. At most `Q` of the `p61` values of the key
    part it does not know accept any of them. -/
theorem mac_many_streams (K : Fp61) : ∀ L : List (List (Fp61 × Fp61)), (∀ s ∈ L, BadStream s) →
    finCount p61 (fun x => anyStreamAccepts K (fp61Field.ofFin x) L) ≤ L.length
  | [], _ => by
    show finCount p61 (fun _ => false) ≤ 0
    have h0 : ∀ m, finCount m (fun _ => false) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [finCount, ihm]
    rw [h0]; exact Nat.le_refl _
  | s :: rest, h => by
    obtain ⟨p, hp, hbad⟩ := h s (List.mem_cons_self ..)
    have h1 : finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) s) ≤ 1 :=
      FinFieldSpec.mac_stream_forgery_le_one fp61Field K s p hp hbad
    have h2 := mac_many_streams K rest (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have h3 := finCount_or_le p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) s)
      (fun x => anyStreamAccepts K (fp61Field.ofFin x) rest)
    show finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) s
      || anyStreamAccepts K (fp61Field.ofFin x) rest) ≤ rest.length + 1
    omega

/-- With at most `2^k` deviating streams, the accepting fraction of keys is at most `2^-(60-k)`. -/
theorem mac_many_streams_bits (K : Fp61) (L : List (List (Fp61 × Fp61))) (h : ∀ s ∈ L, BadStream s)
    {k : Nat} (hk : k ≤ 60) (hQ : L.length ≤ 2 ^ k) :
    finCount p61 (fun x => anyStreamAccepts K (fp61Field.ofFin x) L) * 2 ^ (60 - k) ≤ p61 := by
  have h1 := Nat.le_trans (mac_many_streams K L h) hQ
  have h2 : 2 ^ k * 2 ^ (60 - k) = 2 ^ 60 := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : 2 ^ 60 ≤ p61 := by decide
  exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_of_eq h2)) h3

/-- Tooth: `p61 < 2^61`, so `61 - k` bits is not available from this count. -/
theorem rejects_p61_lt_two_pow_61 : p61 < 2 ^ 61 := by decide

/-! ## 5. One-hot sketch -/

/-- `510 / p61 ≤ 2^-51`, and not `2^-52`: the bit level of `one_hot_sketch_soundness_fp61`
    (`K = 256` entries, at most `2K - 2 = 510` accepting challenges). -/
theorem one_hot_sketch_bits : 510 * 2 ^ 51 ≤ p61 ∧ ¬ (510 * 2 ^ 52 ≤ p61) := by decide

/-- **One-hot sketch, bit level.** A length-256 vector with two nonzero entries passes the sketch for at
    most a `2^-51` fraction of the challenges. -/
theorem one_hot_sketch_fraction (C : Fp61) (u : List Fp61) (hlen : u.length = 256) (i j : Nat)
    (hij : i < j) (hi : u.getD i fp61Field.zero ≠ fp61Field.zero)
    (hj : u.getD j fp61Field.zero ≠ fp61Field.zero) :
    finCount p61 (fun x =>
      fp61Field.sub (fp61Field.mul (FinFieldSpec.evalPoly fp61Field u x) (FinFieldSpec.evalPoly fp61Field u x))
        (fp61Field.mul C (FinFieldSpec.evalPoly fp61Field u (fp61Field.mul x x))) == fp61Field.zero)
      * 2 ^ 51 ≤ p61 :=
  Nat.le_trans (Nat.mul_le_mul_right _ (VectorSpline.one_hot_sketch_soundness_fp61 C u hlen i j hij hi hj).1)
    one_hot_sketch_bits.1

end Hfhss.ConcreteSecurity
