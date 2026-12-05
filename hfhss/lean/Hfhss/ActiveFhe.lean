import Hfhss.Tactics
import Lean
import Hfhss.AuthenticatedShares

/-!
# Active security of the 3-custodian matrix-LWE path (`ActiveFhe.lean`)

Models `dark_pouw::coheld5` and the Mode B wiring of `bonsai27b_full_layer0_3proc` (and the
standalone harness `crates/dark-fhe-active`). Three custodians, at most one malicious, abort on any failed check.
The ciphertext modulus is `Q5 = 251 * 241 * 239 * 233 * 229 = 771400770593`. Custodian `p`'s key share
is the sum of two ternary components, one co-held with each peer (both expanded from the pair seeds).

1. **Fingerprint check of a partial decryption.** `p` publishes a row `d = -a u + m`. Its peers hold a
   key `ξ` that `p` does not know and two halves summing to `d · ξ`, and accept iff the published row
   has that fingerprint. For a published `d + e` the residual is exactly `e · ξ`
   (`fingerprint_residual_indep`): it mentions neither the key share, the plaintext, the noise nor the
   mask, so two executions with different secrets have the same residual
   (`fingerprint_residual_same`). The honest row passes (`fingerprint_honest_accepts`).
2. **Fingerprint forgery.** If `e` is nonzero at position `j`, then with every other key coordinate
   fixed at most one value of `ξ_j` gives `e · ξ = c` (`fingerprint_key_unique`,
   `fingerprint_forgery_le_one`). With `τ` independent key columns each column accepts for at most one
   value (`fingerprint_tau_forgery`), and of the `|F|^τ` tuples of `j`-th coordinates at most one
   accepts all columns (`fingerprint_tau_forgery_count`). `fingerprint_tau17_forgery_f229` instantiates
   `τ = 17` over `GF(229)`, the smallest prime factor of `Q5`: at most one of `229^17 > 2^128` tuples.
   The check itself runs over `Z_Q5`; that statement is item 3.
   A key that the publisher knows gives no bound: for `ξ = [k₀, k₁]` with `k₀ ≠ 0` the nonzero
   deviation `[k₁, -k₀]` has fingerprint `0` and passes the check (`rejects_fingerprint_known_key`,
   over `GF(229)` `rejects_fingerprint_known_key_f229`).
3. **Forgery over `Z_Q5`.** An error that is nonzero modulo `Q5` is nonzero modulo one of the
   five primes (`crt5_nonzero`); `q5_factorisation`, `tau17_exceeds_2_pow_128`. Acceptance modulo `Q5`
   implies acceptance modulo that prime `p`, which fixes `ξ_j mod p`, so if `e_j ≢ 0 (mod Q5)` at
   most `Q5 / p ≤ Q5 / 229` of the keys `ξ_j ∈ [0, Q5)` accept (`fingerprint_forgery_mod_prime`,
   `fingerprint_forgery_zq5`, which consumes `crt5_nonzero`). Of the `Q5^τ` tuples of `j`-th
   coordinates of `τ` independent columns at most `(Q5 / 229)^τ` accept
   (`fingerprint_tau_forgery_zq5`, from the product count `finCount_tuple_le`); at `τ = 17` this is a
   fraction `229^-17 < 2^-128` (`fingerprint_tau17_forgery_zq5`, `zq5_tau17_fraction`). The deviation
   `e = [Q5]`, nonzero but `≡ 0 (mod Q5)`, is accepted by every key
   (`rejects_fingerprint_zq5_multiple`).
4. **Flooding.** The client rounds with `roundQ Δ q x = (x + q) / Δ`, `Δ = 4 q`, where `/` on `Int`
   is `Int.ediv`; for `Δ > 0` this is the floor quotient (`roundQ_eq_fdiv`). The bias term of the
   implementation cancels and is left out. If `|e| + 6 B < q` and six flood terms have `|φ_i| ≤ B`,
   then `Δ m + e + ∑ φ_i` rounds to `m` (`flood_round_correct`). At `Δ = 1024`, `q = 256`, `B = 43`
   it rounds to `m - 1` (`rejects_flood_out_of_bound`).
5. **Checking after decryption leaks the noise** (`postcheck_depends_on_noise`): with `Δ = 1024`,
   `q = 256` and an injected deviation `767 = 3 q - 1`, the rounded value is `m` for noise `0` and
   `m + 1` for noise `1`. The fingerprint residual of item 1 does not depend on the noise
   (`fingerprint_residual_same`).

The decryption phase of the Mode B pipeline (`crates/dark-pouw`) is built only from public values and
values that two custodians both know. There the MAC key is `Δ = Δ_0 + Δ_1 + Δ_2` over `Fp61` and
custodian `p` knows every `Δ_i` except `Δ_p`.

6. **Authenticating a pair-known value without communication.** If `i` and `j` know `v` and `k` is the
   third custodian, `i` takes `(v, (Δ_j + Δ_k) v)`, `j` takes `(0, Δ_i v)`, `k` takes zeros; the MAC
   shares sum to `Δ v` (`known_auth_mac_sum`, `known_auth_honest_accepts`). If `i` uses `v'` with MAC
   share `(Δ_j + Δ_k) v' + ε'`, the residual is `ε' + Δ_i (v - v')` (`known_auth_forgery_residual`),
   and for `v' ≠ v` at most one `Δ_i` accepts (`known_auth_forgery_le_one`,
   `known_auth_forgery_fp61`). If `j` shifts its MAC share by `ε' ≠ 0`, the residual is `ε'` and no key
   accepts (`known_auth_mac_only_residual`, `known_auth_mac_only_rejected`,
   `known_auth_mac_only_rejected_fp61`). `rejects_known_auth_discriminates` checks both outcomes over
   `Fp61`.
7. **Phase wrap.** `z = ((V - M01) mod Q5) - M12 - M20 + 2 Q5` is `P + w Q5` for the phase
    `P = (V - M01 - M12 - M20) mod Q5` and some `w ∈ {0, 1, 2}`, with `0 < z < 3 Q5` (`phase_wrap`).
8. **Decoding the wrap count.** With `y = floor((z + K) / 2^38) + c`, `K = 107374182400` and carry
    `c ∈ {0, 1}`, `y / 3 = w` for every phase `P < 442381631488` (`wrap_decode_window`). The message
    window `Q5 / 2 + 2 Δ` lies inside it for every `Δ ≤ 2^34` (`wrap_decode_window_covers_plan`). At
    the first phase outside it, `P = 442381631488 < Q5` with `w = 0`, `c = 1`, the decoded count is `1`
    (`rejects_wrap_decode_without_gap`).
9. **Checking the message components.** `D (D - Q5) (D - 2 Q5) (D - 3 Q5) ≡ 0 (mod p61)` with
    `-2^42 < D < 2^43` forces `D ∈ {0, Q5, 2 Q5, 3 Q5}` (`msg_component_check`, from the primality of
    `p61` through `p61_dvd_mul`, `p61_int_emod_mul`). For `D = X01 + X12 + X20 - X` with components in
    `[0, Q5)` and `|X| < 2^41` the components sum to `X` modulo `Q5` (`msg_components_sum`). Without the
    range, `D = p61` passes (`rejects_msg_check_without_range`).
10. **Flooding cannot smudge inside `Q5`, while wide uniform windows do smudge.** For any weights
    `w` supported on `[0, L)` (`SupportedOn w L`, total mass `S = natSum L w`) and shift `t`,
    `shiftMass w L t` equals exact `S * TVD(w/S, shift_t(w/S))` (`shiftMass_eq_l1_half_of_supported`)
    and satisfies `S ≤ k * shiftMass w L t` whenever `L ≤ k * t` (`shift_tv_lower`,
    `shift_tv_lower_ceil` with `k = ⌈L / t⌉`). Without `SupportedOn w L`, out-of-window mass in
    `[L, L + t)` inflates `shiftMass` above `S * TVD` (`out_of_window_weight_breaks_naive_shiftMass`,
    `wide_uniform_tvd_violates_unbounded_hhide`). Under `SupportedOn w (12 * B + 1)` and rounding
    `4 * (6 * B + τ) < Δ ≤ Q5`, hiding `τ` to `2^-40` forces `τ = 0` (`smudging_infeasible`).
    Conversely, uniform smudging on `[0, L)` satisfies `shiftMass = min t L ≤ B` and unconditional
    `TVD ≤ B / L ≤ 2^-40` whenever `2^40 * B ≤ L` (`uniform_smudging_tvd_le`), instantiated at the
    deployed two-plane RNS truncation windows (`K = 119`, `vb = 48, 58`) and 40-bit noise flooding. -/

namespace Hfhss
namespace ActiveFhe

/-! ## 1–2. Fingerprints over any finite field -/

section Field

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- Inner product of two lists (truncated to the shorter one). -/
def dot : List E → List E → E
  | x :: xs, y :: ys => F.add (F.mul x y) (dot xs ys)
  | _, _ => F.zero

/-- Entrywise sum. -/
def vadd (u v : List E) : List E := List.zipWith F.add u v

/-- Scalar multiple. -/
def vscale (a : E) (u : List E) : List E := u.map (F.mul a)

/-- One row of the honest partial decryption, `-a u + m`. -/
def honestRow (a : E) (u m : List E) : List E := vadd F (vscale F (F.neg a) u) m

/-- Residual of the peers' check: fingerprint of the published row minus the sum of the two halves. -/
def checkResidual (d ξ : List E) (hq hr : E) : E := F.sub (dot F d ξ) (F.add hq hr)

theorem add_shuffle (a b c d : E) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b (F.add c d), ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d,
    ← F.add_assoc a c (F.add b d)]

theorem add_sub_cancel_left (x y : E) : F.sub (F.add x y) x = y := by
  rw [F.sub_eq_add_neg, F.add_comm x y, F.add_assoc, F.add_neg, F.add_zero]

theorem dot_comm : ∀ (u v : List E), dot F u v = dot F v u
  | [], [] => rfl
  | [], _ :: _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
    show F.add (F.mul x y) (dot F xs ys) = F.add (F.mul y x) (dot F ys xs)
    rw [dot_comm xs ys, F.mul_comm]

theorem dot_vadd : ∀ (d e ξ : List E), d.length = e.length →
    dot F (vadd F d e) ξ = F.add (dot F d ξ) (dot F e ξ)
  | [], [], _, _ => by simp [vadd, dot, F.add_zero]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [vadd, dot, F.add_zero]
  | x :: xs, y :: ys, k :: ks, h => by
    have ih := dot_vadd xs ys ks (by simpa using h)
    show F.add (F.mul (F.add x y) k) (dot F (vadd F xs ys) ks)
      = F.add (F.add (F.mul x k) (dot F xs ks)) (F.add (F.mul y k) (dot F ys ks))
    rw [ih, F.right_distrib, add_shuffle]

theorem honestRow_length (a : E) (u m : List E) (hu : u.length = m.length) :
    (honestRow F a u m).length = m.length := by
  simp [honestRow, vadd, vscale, hu]

/-- **Fingerprint residual.** The published row is `-a u + m + e` and the halves sum to the fingerprint
    of the honest row. The residual is `e · ξ`: the right-hand side has no `a`, `u`, `m`. -/
theorem fingerprint_residual_indep (a : E) (u m e ξ : List E) (hq hr : E)
    (hu : u.length = m.length) (he : e.length = m.length)
    (htag : F.add hq hr = dot F (honestRow F a u m) ξ) :
    checkResidual F (vadd F (honestRow F a u m) e) ξ hq hr = dot F e ξ := by
  unfold checkResidual
  rw [htag, dot_vadd F _ _ _ ((honestRow_length F a u m hu).trans he.symm)]
  exact add_sub_cancel_left F _ _

/-- Two executions with different key shares, masks and halves, the same deviation `e` and the same
    key `ξ` have the same residual. -/
theorem fingerprint_residual_same (a a' : E) (u m u' m' e ξ : List E) (hq hr hq' hr' : E)
    (hu : u.length = m.length) (he : e.length = m.length)
    (hu' : u'.length = m'.length) (he' : e.length = m'.length)
    (htag : F.add hq hr = dot F (honestRow F a u m) ξ)
    (htag' : F.add hq' hr' = dot F (honestRow F a' u' m') ξ) :
    checkResidual F (vadd F (honestRow F a u m) e) ξ hq hr
      = checkResidual F (vadd F (honestRow F a' u' m') e) ξ hq' hr' := by
  rw [fingerprint_residual_indep F a u m e ξ hq hr hu he htag,
    fingerprint_residual_indep F a' u' m' e ξ hq' hr' hu' he' htag']

/-- The honest row has residual zero. -/
theorem fingerprint_honest_accepts (a : E) (u m ξ : List E) (hq hr : E)
    (htag : F.add hq hr = dot F (honestRow F a u m) ξ) :
    checkResidual F (honestRow F a u m) ξ hq hr = F.zero := by
  unfold checkResidual
  rw [htag]
  exact F.sub_self _

omit [DecidableEq E] in
theorem lt_length_of_getD_ne : ∀ (e : List E) (j : Nat) (z : E), e.getD j z ≠ z → j < e.length
  | [], _, _, h => absurd rfl h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, j + 1, z, h => Nat.succ_lt_succ (lt_length_of_getD_ne xs j z h)

/-- As a function of the `j`-th key coordinate, the fingerprint is affine with slope `e_j`. -/
theorem dot_set : ∀ (e ξ : List E) (j : Nat), j < e.length → j < ξ.length →
    ∃ b, ∀ x, dot F e (ξ.set j x) = F.add (F.mul (e.getD j F.zero) x) b
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: ys, _ :: ks, 0, _, _ => ⟨dot F ys ks, fun _ => rfl⟩
  | y :: ys, k :: ks, j + 1, h1, h2 => by
    obtain ⟨b, hb⟩ := dot_set ys ks j (by simpa using h1) (by simpa using h2)
    refine ⟨F.add (F.mul y k) b, fun x => ?_⟩
    show F.add (F.mul y k) (dot F ys (ks.set j x))
      = F.add (F.mul (ys.getD j F.zero) x) (F.add (F.mul y k) b)
    rw [hb x, ← F.add_assoc, ← F.add_assoc, F.add_comm (F.mul y k)]

/-- If `e_j ≠ 0`, two values of `ξ_j` with the same fingerprint are equal. -/
theorem fingerprint_key_unique (e ξ : List E) (j : Nat) (c : E)
    (he : e.getD j F.zero ≠ F.zero) (hj : j < ξ.length) {x y : E}
    (hx : dot F e (ξ.set j x) = c) (hy : dot F e (ξ.set j y) = c) : x = y := by
  obtain ⟨b, hb⟩ := dot_set F e ξ j (lt_length_of_getD_ne e j F.zero he) hj
  rw [hb x] at hx
  rw [hb y] at hy
  have h := hx.trans hy.symm
  rw [F.add_comm (F.mul _ x) b, F.add_comm (F.mul _ y) b] at h
  exact F.mul_left_cancel he (F.add_left_cancel h)

/-- **Fingerprint forgery.** For a deviation with `e_j ≠ 0`, every fixing of the other key coordinates
    and every target `c`, at most one value of `ξ_j` gives `e · ξ = c`. -/
theorem fingerprint_forgery_le_one (e ξ : List E) (j : Nat) (c : E)
    (he : e.getD j F.zero ≠ F.zero) (hj : j < ξ.length) :
    finCount F.card (fun x => dot F e (ξ.set j (F.ofFin x)) == c) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i k hi hk
  exact F.ofFin_injective
    (fingerprint_key_unique F e ξ j c he hj (by simpa using hi) (by simpa using hk))

/-- **`τ` key columns, per column.** Each column accepts for at most one value of its `j`-th
    coordinate. -/
theorem fingerprint_tau_forgery (τ : Nat) (e : List E) (ξ : Fin τ → List E) (c : Fin τ → E) (j : Nat)
    (he : e.getD j F.zero ≠ F.zero) (hj : ∀ k, j < (ξ k).length) (k : Fin τ) :
    finCount F.card (fun x => dot F e ((ξ k).set j (F.ofFin x)) == c k) ≤ 1 :=
  fingerprint_forgery_le_one F e (ξ k) j (c k) he (hj k)

theorem decodeVecE_injective : ∀ (d : Nat) (a b : Fin (F.card ^ d)),
    decodeVecE F d a = decodeVecE F d b → a = b
  | 0, a, b, _ => by
    have ha : a.val < F.card ^ 0 := a.isLt
    have hb : b.val < F.card ^ 0 := b.isLt
    have h1 : F.card ^ 0 = 1 := Nat.pow_zero _
    exact Fin.ext (by omega)
  | d + 1, a, b, h => by
    have hc_pos : 0 < F.card := by have := F.card_gt_one; omega
    have hpow : F.card ^ (d + 1) = F.card * F.card ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : ∀ i : Fin (F.card ^ (d + 1)), i.val / F.card < F.card ^ d := fun i =>
      Nat.div_lt_of_lt_mul (hpow ▸ i.isLt)
    have hlast := congrFun h ⟨d, by omega⟩
    simp only [decodeVecE, ↓reduceDIte] at hlast
    have hmod : a.val % F.card = b.val % F.card := congrArg Fin.val (F.ofFin_injective hlast)
    have hrest : decodeVecE F d ⟨a.val / F.card, hlt a⟩ = decodeVecE F d ⟨b.val / F.card, hlt b⟩ := by
      funext k
      have hk := congrFun h ⟨k.val, by have := k.isLt; omega⟩
      have hne : k.val ≠ d := by have := k.isLt; omega
      simp only [decodeVecE, hne, ↓reduceDIte] at hk
      exact hk
    have hdiv : a.val / F.card = b.val / F.card :=
      congrArg Fin.val (decodeVecE_injective d _ _ hrest)
    apply Fin.ext
    have h1 := Nat.div_add_mod a.val F.card
    have h2 := Nat.div_add_mod b.val F.card
    rw [hdiv, hmod] at h1
    omega

/-- If each of `d` predicates has at most one solution, at most one of the `|F|^d` tuples satisfies
    all of them. -/
theorem finCount_all_unique (d : Nat) (P : Fin d → E → Bool)
    (huniq : ∀ k x y, P k x = true → P k y = true → x = y) :
    finCount (F.card ^ d) (fun idx => allFinBool d (fun k => P k (decodeVecE F d idx k))) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro a b ha hb
  apply decodeVecE_injective F d
  funext k
  exact huniq k _ _ (allFinBool_implies ha k) (allFinBool_implies hb k)

/-- **`τ` key columns, counted.** Of the `|F|^τ` tuples of `j`-th coordinates of the `τ` key columns,
    at most one makes every column accept. -/
theorem fingerprint_tau_forgery_count (τ : Nat) (e : List E) (ξ : Fin τ → List E) (c : Fin τ → E)
    (j : Nat) (he : e.getD j F.zero ≠ F.zero) (hj : ∀ k, j < (ξ k).length) :
    finCount (F.card ^ τ) (fun idx =>
      allFinBool τ (fun k => dot F e ((ξ k).set j (decodeVecE F τ idx k)) == c k)) ≤ 1 :=
  finCount_all_unique F τ (fun k x => dot F e ((ξ k).set j x) == c k)
    (fun k _ _ hx hy =>
      fingerprint_key_unique F e (ξ k) j (c k) he (hj k) (by simpa using hx) (by simpa using hy))

/-- **Control: the key must be unknown to the publisher.** A publisher that knows the key
    `ξ = [k₀, k₁]` with `k₀ ≠ 0` deviates by `e = [k₁, -k₀]`. The deviation is nonzero at position `1`
    (so it is the kind of deviation `fingerprint_forgery_le_one` bounds for an unknown key), its
    fingerprint `e · ξ` is `0`, and the deviated row passes the peers' check for every honest
    execution. -/
theorem rejects_fingerprint_known_key (k₀ k₁ : E) (hk : k₀ ≠ F.zero) :
    [k₁, F.neg k₀].getD 1 F.zero ≠ F.zero ∧ dot F [k₁, F.neg k₀] [k₀, k₁] = F.zero ∧
    ∀ (a : E) (u m : List E) (hq hr : E), u.length = m.length → m.length = 2 →
      F.add hq hr = dot F (honestRow F a u m) [k₀, k₁] →
      checkResidual F (vadd F (honestRow F a u m) [k₁, F.neg k₀]) [k₀, k₁] hq hr = F.zero := by
  have hdot : dot F [k₁, F.neg k₀] [k₀, k₁] = F.zero := by
    show F.add (F.mul k₁ k₀) (F.add (F.mul (F.neg k₀) k₁) F.zero) = F.zero
    rw [F.add_zero, F.neg_mul, F.mul_comm k₀ k₁, F.add_neg]
  refine ⟨?_, hdot, fun a u m hq hr hu hm htag => ?_⟩
  · show F.neg k₀ ≠ F.zero
    intro h
    have h' := F.add_neg k₀
    rw [h, F.add_zero] at h'
    exact hk h'
  · rw [fingerprint_residual_indep F a u m [k₁, F.neg k₀] [k₀, k₁] hq hr hu (by simp [hm]) htag]
    exact hdot

end Field

/-! ## `GF(229)`: the smallest prime factor of `Q5` -/

/-- `GF(229)`. -/
def f229 : FinFieldSpec (Fin 229) :=
  mkPrimeFieldSpec 229 (by decide)
    (fun a h0 hlt => (by decide +kernel : ∀ a, a < 229 → 0 < a → Nat.gcd a 229 = 1) a hlt h0)

theorem f229_card : f229.card = 229 := rfl

theorem tau17_exceeds_2_pow_128 : 2 ^ 128 < 229 ^ 17 := by decide

/-- **Seventeen key columns over `GF(229)`**: at most one of the `229^17 > 2^128` tuples of `j`-th key
    coordinates makes all seventeen columns accept a deviation with `e_j ≠ 0`. This is the prime-field
    model; the statement over `Z_Q5`, where the check runs, is `fingerprint_tau_forgery_zq5`
    (`fingerprint_tau17_forgery_zq5` at `τ = 17`), which consumes `crt5_nonzero`. -/
theorem fingerprint_tau17_forgery_f229 (e : List (Fin 229)) (ξ : Fin 17 → List (Fin 229))
    (c : Fin 17 → Fin 229) (j : Nat) (he : e.getD j f229.zero ≠ f229.zero)
    (hj : ∀ k, j < (ξ k).length) :
    finCount (f229.card ^ 17) (fun idx =>
      allFinBool 17 (fun k => dot f229 e ((ξ k).set j (decodeVecE f229 17 idx k)) == c k)) ≤ 1 ∧
    2 ^ 128 < f229.card ^ 17 :=
  ⟨fingerprint_tau_forgery_count f229 17 e ξ c j he hj, tau17_exceeds_2_pow_128⟩

/-- **Control over `GF(229)`**: the check discriminates. For the deviation `e = [1]` and target `5`, the key
    `5` accepts and the key `6` does not. -/
theorem rejects_fingerprint_discriminates :
    dot f229 [1] [5] = 5 ∧ dot f229 [1] [6] ≠ 5 := by
  decide

/-- **Known-key control over `GF(229)`**: for the key `ξ = [2, 3]` the deviation `e = [3, -2] = [3, 227]`
    is nonzero and has fingerprint `0`. -/
theorem rejects_fingerprint_known_key_f229 :
    f229.neg 2 = 227 ∧ (227 : Fin 229) ≠ f229.zero ∧ dot f229 [3, 227] [2, 3] = f229.zero := by
  decide

/-! ## 3. Reduction to a prime factor of `Q5` -/

theorem q5_factorisation : 771400770593 = 251 * 241 * 239 * 233 * 229 := by decide

theorem h5_eq : 385700385296 = (771400770593 - 1) / 2 := by decide


/-- Two coprime moduli (with a Bézout certificate) that divide `e` have a product that divides `e`. -/
theorem emod_mul_of_bezout (e p q u v : Int) (hb : u * p + v * q = 1)
    (hp : e % p = 0) (hq : e % q = 0) : e % (p * q) = 0 := by
  obtain ⟨k₁, h₁⟩ := Int.dvd_of_emod_eq_zero hp
  obtain ⟨k₂, h₂⟩ := Int.dvd_of_emod_eq_zero hq
  apply Int.emod_eq_zero_of_dvd
  refine ⟨u * k₂ + v * k₁, ?_⟩
  have he : e = (u * p + v * q) * e := by rw [hb, Int.one_mul]
  grind

/-- An error that is nonzero modulo `Q5` is nonzero modulo one of its five prime factors. -/
theorem crt5_nonzero (e : Int) (h : e % 771400770593 ≠ 0) :
    e % 251 ≠ 0 ∨ e % 241 ≠ 0 ∨ e % 239 ≠ 0 ∨ e % 233 ≠ 0 ∨ e % 229 ≠ 0 := by
  by_cases h1 : e % 251 = 0
  · by_cases h2 : e % 241 = 0
    · by_cases h3 : e % 239 = 0
      · by_cases h4 : e % 233 = 0
        · by_cases h5 : e % 229 = 0
          · have a2 : e % (251 * 241) = 0 :=
              emod_mul_of_bezout e 251 241 (-24) (25) (by decide) h1 h2
            have a3 : e % (60491 * 239) = 0 :=
              emod_mul_of_bezout e 60491 239 (10) (-2531) (by decide) a2 h3
            have a4 : e % (14457349 * 233) = 0 :=
              emod_mul_of_bezout e 14457349 233 (-24) (1489169) (by decide) a3 h4
            have a5 : e % (3368562317 * 229) = 0 :=
              emod_mul_of_bezout e 3368562317 229 (-44) (647234681) (by decide) a4 h5
            exact absurd a5 h
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-! ### Fingerprint forgery over `Z_Q5`

The check runs over `Z_Q5`, which is not a field. Acceptance modulo `Q5` implies acceptance modulo
every prime factor `p`, and modulo a prime `p` with `e_j ≢ 0` the accepted keys share one residue. -/

/-- Inner product of two integer lists (truncated to the shorter one). -/
def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

/-- One output lane of `coheld5::zq::matmul`. The verifier supplies a
canonical row of the published partial and one strided column of its key.
Model the width of the accumulator at every multiply-add. -/
def coheldDotU128 : List (Fin 771400770593) → List (Fin 771400770593) → Nat → Nat
  | x :: xs, y :: ys, acc => coheldDotU128 xs ys ((acc + x.val * y.val) % 2 ^ 128)
  | _, _, acc => acc

private theorem coheldDotU128_exact (xs ys : List (Fin 771400770593)) (acc : Nat)
    (h : acc + xs.length * (771400770593 * 771400770593) < 2 ^ 128) :
    (coheldDotU128 xs ys acc : Int) =
      (acc : Int) + dotInt (xs.map (fun x => (x.val : Int))) (ys.map (fun y => (y.val : Int))) := by
  induction xs generalizing ys acc with
  | nil => simp [coheldDotU128, dotInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [coheldDotU128, dotInt]
    | cons y ys =>
      have hxy := Nat.mul_le_mul (Nat.le_of_lt x.isLt) (Nat.le_of_lt y.isLt)
      rw [List.length_cons, Nat.succ_mul xs.length] at h
      have next : acc + x.val * y.val + xs.length * (771400770593 * 771400770593) < 2 ^ 128 := by omega
      have fits : acc + x.val * y.val < 2 ^ 128 := by omega
      simp only [coheldDotU128, Nat.mod_eq_of_lt fits, ih ys _ next, List.map_cons, dotInt,
        Int.natCast_add, Int.natCast_mul, Int.add_assoc]

/-- The kernel reduces once at the end. The Rust inner-dimension check
`inner < 1 << 40` suffices for every one of the seventeen fingerprint columns. -/
theorem verify_partial_fingerprint_arithmetic {n : Nat} (hn : n < 2 ^ 40)
    (row : Fin n → Fin 771400770593) (xi : Fin n → Fin 17 → Fin 771400770593) (j : Fin 17) :
    let xs := List.ofFn row
    let ys := List.ofFn (fun i => xi i j)
    ((coheldDotU128 xs ys 0 % 771400770593 : Nat) : Int) =
      dotInt (xs.map (fun x => (x.val : Int))) (ys.map (fun y => (y.val : Int))) % 771400770593 := by
  intro xs ys
  have bound : 0 + xs.length * (771400770593 * 771400770593) < 2 ^ 128 := by
    rw [show xs.length = n from List.length_ofFn]
    omega
  have heq := coheldDotU128_exact xs ys 0 bound
  rw [Int.natCast_emod, heq]
  change (0 + _) % (771400770593 : Int) = _
  rw [Int.zero_add]

#audit_hfhss_theorem verify_partial_fingerprint_arithmetic
/-- info: 'Hfhss.ActiveFhe.verify_partial_fingerprint_arithmetic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_partial_fingerprint_arithmetic

/-- As a function of the `j`-th key coordinate, the integer fingerprint is affine with slope `e_j`. -/
theorem dotInt_set : ∀ (e ξ : List Int) (j : Nat), j < e.length → j < ξ.length →
    ∃ b, ∀ x, dotInt e (ξ.set j x) = e.getD j 0 * x + b
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: ys, _ :: ks, 0, _, _ => ⟨dotInt ys ks, fun _ => rfl⟩
  | y :: ys, k :: ks, j + 1, h1, h2 => by
    obtain ⟨b, hb⟩ := dotInt_set ys ks j (by simpa using h1) (by simpa using h2)
    refine ⟨y * k + b, fun x => ?_⟩
    show y * k + dotInt ys (ks.set j x) = ys.getD j 0 * x + (y * k + b)
    rw [hb x, Int.add_left_comm]

/-- Cancellation modulo `p`, where `p` is prime in the form "every `0 < a < p` is coprime to `p`". -/
theorem int_emod_prime_cancel (p : Nat) (hp1 : 1 < p)
    (hprime : ∀ a, a < p → 0 < a → Nat.gcd a p = 1) (a d : Int)
    (ha : a % (p : Int) ≠ 0) (h : (a * d) % (p : Int) = 0) : d % (p : Int) = 0 := by
  have hd : (p : Int) ∣ a * d := Int.dvd_of_emod_eq_zero h
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  have hna : a.natAbs % p ≠ 0 := fun h0 =>
    ha (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero h0)))
  have hcop : Nat.gcd p a.natAbs = 1 := by
    rw [Nat.gcd_rec]
    exact hprime _ (Nat.mod_lt _ (by omega)) (Nat.pos_of_ne_zero hna)
  exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr (Nat.Coprime.dvd_of_dvd_mul_left hcop hd))

/-- If all accepted indices of `[0, M p)` share one residue modulo `p`, at most `M` are accepted. -/
theorem finCount_same_residue_le (M p : Nat) (P : Fin (M * p) → Bool)
    (hP : ∀ i k, P i = true → P k = true → i.val % p = k.val % p) : finCount (M * p) P ≤ M := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    rw [finCount_cast (Nat.mul_zero M) P]
    exact Nat.zero_le M
  · have h := finCount_mul_fiber_bound M p 1 hp P (fun q => by
      apply finCount_le_one_of_unique
      intro i k hi hk
      have hik := hP _ _ hi hk
      dsimp only at hik
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt] at hik
      exact Fin.ext hik)
    rwa [Nat.mul_one] at h

/-- **Fingerprint forgery modulo a composite `N = M p`.** If `p` is a prime factor of `N` and
    `e_j ≢ 0 (mod p)`, then for every fixing of the other key coordinates and every target `c`, at
    most `M = N / p` of the `N` values `ξ_j ∈ [0, N)` give `e · ξ ≡ c (mod N)`. -/
theorem fingerprint_forgery_mod_prime (N M p : Nat) (hN : N = M * p) (hp1 : 1 < p)
    (hprime : ∀ a, a < p → 0 < a → Nat.gcd a p = 1)
    (e ξ : List Int) (j : Nat) (c : Int) (hj : j < ξ.length) (he : e.getD j 0 % (p : Int) ≠ 0) :
    finCount N (fun x => decide (dotInt e (ξ.set j (x.val : Int)) % (N : Int) = c % (N : Int)))
      ≤ M := by
  have hej : e.getD j 0 ≠ 0 := fun h0 => he (by rw [h0, Int.zero_emod])
  obtain ⟨b, hb⟩ := dotInt_set e ξ j (lt_length_of_getD_ne e j 0 hej) hj
  have hpN : (p : Int) ∣ (N : Int) := ⟨M, by rw [hN, Int.natCast_mul, Int.mul_comm]⟩
  rw [finCount_cast hN]
  apply finCount_same_residue_le M p
  intro x y hx hy
  simp only [decide_eq_true_eq, hb] at hx hy
  have hxp := congrArg (· % (p : Int)) hx
  have hyp := congrArg (· % (p : Int)) hy
  simp only [Int.emod_emod_of_dvd _ hpN] at hxp hyp
  have hxy : (e.getD j 0 * ((x.val : Int) - (y.val : Int))) % (p : Int) = 0 := by
    have hsub : e.getD j 0 * (x.val : Int) + b - (e.getD j 0 * (y.val : Int) + b)
        = e.getD j 0 * ((x.val : Int) - (y.val : Int)) := by
      rw [Int.mul_sub]; omega
    rw [← hsub]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hxp.trans hyp.symm)
  have hres := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (int_emod_prime_cancel p hp1 hprime _ _ he hxy)
  rw [← Int.natCast_emod, ← Int.natCast_emod] at hres
  exact Int.ofNat.inj hres

/-- **Fingerprint forgery over `Z_Q5`.** If `e_j ≢ 0 (mod Q5)`, then for every fixing of the other key
    coordinates and every target `c`, at most `Q5 / 229` of the `Q5` values `ξ_j ∈ [0, Q5)` give
    `e · ξ ≡ c (mod Q5)`. By `crt5_nonzero`, `e_j ≢ 0` modulo some prime factor `p ≥ 229`, and
    `fingerprint_forgery_mod_prime` bounds the count by `Q5 / p ≤ Q5 / 229`. -/
theorem fingerprint_forgery_zq5 (e ξ : List Int) (j : Nat) (c : Int)
    (he : e.getD j 0 % 771400770593 ≠ 0) (hj : j < ξ.length) :
    finCount 771400770593 (fun x =>
      decide (dotInt e (ξ.set j (x.val : Int)) % 771400770593 = c % 771400770593))
      ≤ 771400770593 / 229 := by
  rcases crt5_nonzero _ he with h | h | h | h | h
  · exact Nat.le_trans (fingerprint_forgery_mod_prime 771400770593 3073309843 251 (by decide)
      (by decide) (by decide +kernel) e ξ j c hj h) (by decide)
  · exact Nat.le_trans (fingerprint_forgery_mod_prime 771400770593 3200833073 241 (by decide)
      (by decide) (by decide +kernel) e ξ j c hj h) (by decide)
  · exact Nat.le_trans (fingerprint_forgery_mod_prime 771400770593 3227618287 239 (by decide)
      (by decide) (by decide +kernel) e ξ j c hj h) (by decide)
  · exact Nat.le_trans (fingerprint_forgery_mod_prime 771400770593 3310732921 233 (by decide)
      (by decide) (by decide +kernel) e ξ j c hj h) (by decide)
  · exact Nat.le_trans (fingerprint_forgery_mod_prime 771400770593 3368562317 229 (by decide)
      (by decide) (by decide +kernel) e ξ j c hj h) (by decide)

theorem q5_div_229 : 771400770593 / 229 = 3368562317 := by decide

/-- Digit `k` of `idx` in the base-`N` decoding of `[0, N ^ τ)` into `τ`-tuples, in the order of
    `decodeVecE`: coordinate `τ - 1` is `idx % N`. -/
def zdigit (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | τ + 1, idx, k => if k = τ then idx % N else zdigit N τ (idx / N) k

/-- The inverse of `zdigit`: the index of the tuple `d` (coordinates `k < τ`). -/
def zencode (N : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | τ + 1 => zencode N d τ * N + d τ

theorem zdigit_lt (N : Nat) (hN : 0 < N) : ∀ τ idx k, zdigit N τ idx k < N
  | 0, _, _ => hN
  | τ + 1, idx, k => by
    simp only [zdigit]
    split
    · exact Nat.mod_lt _ hN
    · exact zdigit_lt N hN τ _ k

theorem zencode_lt (N : Nat) (d : Nat → Nat) : ∀ τ, (∀ k, k < τ → d k < N) → zencode N d τ < N ^ τ
  | 0, _ => Nat.zero_lt_one
  | τ + 1, hd => by
    have ih := zencode_lt N d τ (fun k hk => hd k (by omega))
    have hτ := hd τ (by omega)
    have hm : (zencode N d τ + 1) * N ≤ N ^ τ * N := Nat.mul_le_mul_right N ih
    rw [Nat.succ_mul] at hm
    show zencode N d τ * N + d τ < N ^ (τ + 1)
    rw [Nat.pow_succ]
    omega

theorem zdigit_zencode (N : Nat) (d : Nat → Nat) : ∀ τ, (∀ k, k < τ → d k < N) →
    ∀ k, k < τ → zdigit N τ (zencode N d τ) k = d k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | τ + 1, hd, k, hk => by
    have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) (hd 0 (by omega))
    have hτ := hd τ (by omega)
    simp only [zdigit, zencode]
    split
    · next h => subst h; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτ]
    · next h =>
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hτ, Nat.zero_add]
      exact zdigit_zencode N d τ (fun k hk => hd k (by omega)) k (by omega)

theorem zdigit_injective (N : Nat) : ∀ τ (a b : Nat), a < N ^ τ → b < N ^ τ →
    (∀ k, k < τ → zdigit N τ a k = zdigit N τ b k) → a = b
  | 0, a, b, ha, hb, _ => by
    rw [Nat.pow_zero] at ha hb
    omega
  | τ + 1, a, b, ha, hb, h => by
    rw [Nat.pow_succ] at ha hb
    have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at ha)
    have hmod : a % N = b % N := by
      have := h τ (by omega)
      simpa [zdigit] using this
    have hdiv : a / N = b / N := by
      apply zdigit_injective N τ _ _ ((Nat.div_lt_iff_lt_mul hN).mpr ha)
        ((Nat.div_lt_iff_lt_mul hN).mpr hb)
      intro k hk
      have := h k (by omega)
      simpa [zdigit, Nat.ne_of_lt hk] using this
    have h1 := Nat.div_add_mod a N
    have h2 := Nat.div_add_mod b N
    rw [hdiv, hmod] at h1
    omega

theorem finCount_false_const : ∀ N : Nat, finCount N (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by simp [finCount, finCount_false_const n]

/-- **Product count.** Splitting `i ∈ [0, M N)` as `(i / N, i % N)`, the indices accepted by a
    predicate on each part number the product of the two counts. -/
theorem finCount_div_mod_mul (N : Nat) (hN : 0 < N) (Q R : Nat → Bool) : ∀ M,
    finCount (M * N) (fun i => Q (i.val / N) && R (i.val % N))
      = finCount M (fun q => Q q.val) * finCount N (fun r => R r.val)
  | 0 => by
    rw [finCount_cast (Nat.zero_mul N)]
    simp [finCount]
  | m + 1 => by
    rw [finCount_cast (Nat.succ_mul m N), finCount_add_split (m * N) N]
    dsimp only
    have h2 : (fun j : Fin N => Q ((m * N + j.val) / N) && R ((m * N + j.val) % N))
        = (fun j : Fin N => Q m && R j.val) := by
      funext j
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt, Nat.zero_add]
    rw [h2, finCount_div_mod_mul N hN Q R m]
    simp only [finCount]
    by_cases hq : Q m = true
    · simp [hq, Nat.add_mul]
    · simp [hq, finCount_false_const]

/-- **Independent columns, counted.** If for each of `τ` predicates at most `B` of `[0, N)` are
    accepted, at most `B ^ τ` of the `N ^ τ` tuples (decoded by `zdigit`) are accepted by all. -/
theorem finCount_tuple_le (N B : Nat) (hN : 0 < N) : ∀ (τ : Nat) (P : Fin τ → Nat → Bool),
    (∀ k, finCount N (fun x => P k x.val) ≤ B) →
    finCount (N ^ τ) (fun idx => allFinBool τ (fun k => P k (zdigit N τ idx.val k.val))) ≤ B ^ τ
  | 0, _, _ => by
    rw [Nat.pow_zero]
    exact finCount_le_one_of_unique _ _ (fun i k _ _ => by
      have := i.isLt; have := k.isLt; exact Fin.ext (by omega))
  | τ + 1, P, hP => by
    have ih := finCount_tuple_le N B hN τ (fun k => P ⟨k.val, by omega⟩) (fun k => hP _)
    rw [finCount_cast (Nat.pow_succ N τ)]
    calc _ = finCount (N ^ τ * N) (fun i =>
            (fun q => allFinBool τ (fun k => P ⟨k.val, by omega⟩ (zdigit N τ q k.val))) (i.val / N)
              && (fun r => P ⟨τ, by omega⟩ r) (i.val % N)) := by
          apply congrArg
          funext i
          have h1 : ∀ k : Fin τ, zdigit N (τ + 1) i.val k.val = zdigit N τ (i.val / N) k.val :=
            fun k => by simp [zdigit, Nat.ne_of_lt k.isLt]
          have h2 : zdigit N (τ + 1) i.val τ = i.val % N := by simp [zdigit]
          simp only [allFinBool, h1, h2]
      _ = _ := finCount_div_mod_mul N hN
            (fun q => allFinBool τ (fun k => P ⟨k.val, by omega⟩ (zdigit N τ q k.val)))
            (fun r => P ⟨τ, by omega⟩ r) (N ^ τ)
      _ ≤ B ^ τ * B := Nat.mul_le_mul ih (hP ⟨τ, by omega⟩)
      _ = B ^ (τ + 1) := (Nat.pow_succ B τ).symm

/-- **`τ` key columns over `Z_Q5`, counted.** Of the `Q5 ^ τ` tuples of `j`-th coordinates of `τ`
    independent key columns (index `idx ∈ [0, Q5 ^ τ)`, coordinate `k` is `zdigit Q5 τ idx k`, a
    bijection onto `[0, Q5)^τ` by `zdigit_lt`, `zdigit_injective`, `zdigit_zencode`), at most
    `(Q5 / 229) ^ τ` make every column accept a deviation with `e_j ≢ 0 (mod Q5)`. Each column is
    bounded by `fingerprint_forgery_zq5` (which consumes `crt5_nonzero`), and the columns multiply
    by `finCount_tuple_le`. -/
theorem fingerprint_tau_forgery_zq5 (τ : Nat) (e : List Int) (ξ : Fin τ → List Int)
    (c : Fin τ → Int) (j : Nat) (he : e.getD j 0 % 771400770593 ≠ 0)
    (hj : ∀ k, j < (ξ k).length) :
    finCount (771400770593 ^ τ) (fun idx => allFinBool τ (fun k =>
      decide (dotInt e ((ξ k).set j (zdigit 771400770593 τ idx.val k.val : Int)) % 771400770593
        = c k % 771400770593)))
      ≤ (771400770593 / 229) ^ τ :=
  finCount_tuple_le 771400770593 (771400770593 / 229) (by decide) τ
    (fun k x => decide (dotInt e ((ξ k).set j (x : Int)) % 771400770593 = c k % 771400770593))
    (fun k => fingerprint_forgery_zq5 e (ξ k) j (c k) he (hj k))

/-- At `τ = 17` the accepted fraction `(Q5 / 229)^17 / Q5^17` is exactly `229^-17`, below `2^-128`. -/
theorem zq5_tau17_fraction :
    (771400770593 / 229) ^ 17 * 229 ^ 17 = 771400770593 ^ 17 ∧
    2 ^ 128 * (771400770593 / 229) ^ 17 < 771400770593 ^ 17 := by
  decide

/-- **Seventeen key columns over `Z_Q5`**: at most `(Q5 / 229)^17` of the `Q5^17` tuples, a fraction
    `229^-17 < 2^-128`, make all seventeen columns accept. -/
theorem fingerprint_tau17_forgery_zq5 (e : List Int) (ξ : Fin 17 → List Int) (c : Fin 17 → Int)
    (j : Nat) (he : e.getD j 0 % 771400770593 ≠ 0) (hj : ∀ k, j < (ξ k).length) :
    finCount (771400770593 ^ 17) (fun idx => allFinBool 17 (fun k =>
      decide (dotInt e ((ξ k).set j (zdigit 771400770593 17 idx.val k.val : Int)) % 771400770593
        = c k % 771400770593)))
      ≤ (771400770593 / 229) ^ 17 ∧
    (771400770593 / 229) ^ 17 * 229 ^ 17 = 771400770593 ^ 17 ∧
    2 ^ 128 * (771400770593 / 229) ^ 17 < 771400770593 ^ 17 :=
  ⟨fingerprint_tau_forgery_zq5 17 e ξ c j he hj, zq5_tau17_fraction⟩

/-- The hypotheses of `fingerprint_forgery_zq5` and `fingerprint_tau17_forgery_zq5` hold for
    `e = [1]`, `ξ = [0]`, `j = 0`. -/
example : finCount 771400770593 (fun x =>
      decide (dotInt [1] ([0].set 0 (x.val : Int)) % 771400770593 = 5 % 771400770593))
      ≤ 771400770593 / 229 :=
  fingerprint_forgery_zq5 [1] [0] 0 5 (by decide) (by decide)

example := fingerprint_tau17_forgery_zq5 [1] (fun _ => [0]) (fun _ => 5) 0 (by decide)
  (fun _ => by decide)

/-- **Control: the deviation must be nonzero modulo `Q5`.** `e = [Q5]` is nonzero as an integer and
    `≡ 0 (mod Q5)`, and every one of the `Q5` keys accepts it at target `0`, so the bound
    `Q5 / 229` of `fingerprint_forgery_zq5` fails without `e_j ≢ 0 (mod Q5)`. -/
theorem rejects_fingerprint_zq5_multiple :
    [(771400770593 : Int)].getD 0 0 ≠ 0 ∧ [(771400770593 : Int)].getD 0 0 % 771400770593 = 0 ∧
    finCount 771400770593 (fun x =>
      decide (dotInt [771400770593] ([0].set 0 (x.val : Int)) % 771400770593 = 0 % 771400770593))
      = 771400770593 ∧
    771400770593 / 229 < 771400770593 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  have h : (fun x : Fin 771400770593 =>
      decide (dotInt [771400770593] ([0].set 0 (x.val : Int)) % 771400770593 = 0 % 771400770593))
      = fun _ => true := by
    funext x
    show decide ((771400770593 * (x.val : Int) + 0) % 771400770593 = 0 % 771400770593) = true
    rw [Int.add_zero, Int.mul_emod_right, Int.zero_emod]
    rfl
  rw [h, finCount_const_true]

/-! ## 4–5. Flooding and rounding -/

/-- The client's rounding with offset `q = Δ / 4`. `/` on `Int` is `Int.ediv`. -/
def roundQ (Δ q x : Int) : Int := (x + q) / Δ

/-- For a positive modulus the quotient is the floor quotient. -/
theorem roundQ_eq_fdiv (Δ q x : Int) (hΔ : 0 < Δ) : roundQ Δ q x = Int.fdiv (x + q) Δ := by
  unfold roundQ
  exact (Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hΔ)).symm

/-- Negative numerators round toward minus infinity. -/
theorem roundQ_floor_negative : roundQ 1024 256 (-257) = -1 ∧ roundQ 1024 256 (-1281) = -2 := by
  decide

/-- **Flooded rounding.** Six flood terms of magnitude at most `B` and noise `e` with
    `|e| + 6 B < q = Δ / 4` do not change the rounded message. -/
theorem flood_round_correct (Δ q m e B φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ : Int)
    (hΔ : Δ = 4 * q) (hq : 0 < q)
    (hb : (e.natAbs : Int) + 6 * B < q)
    (h1 : (φ₁.natAbs : Int) ≤ B) (h2 : (φ₂.natAbs : Int) ≤ B) (h3 : (φ₃.natAbs : Int) ≤ B)
    (h4 : (φ₄.natAbs : Int) ≤ B) (h5 : (φ₅.natAbs : Int) ≤ B) (h6 : (φ₆.natAbs : Int) ≤ B) :
    roundQ Δ q (Δ * m + e + (φ₁ + φ₂ + φ₃ + φ₄ + φ₅ + φ₆)) = m := by
  subst hΔ
  unfold roundQ
  have hre : 4 * q * m + e + (φ₁ + φ₂ + φ₃ + φ₄ + φ₅ + φ₆) + q
      = (e + (φ₁ + φ₂ + φ₃ + φ₄ + φ₅ + φ₆) + q) + 4 * q * m := by omega
  rw [hre, Int.add_mul_ediv_left _ _ (by omega : (4 * q : Int) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

/-- **Control: the flood bound is tight.** At `Δ = 1024`, `q = 256`, `e = 0` the hypothesis allows
    `B ≤ 42`. With `B = 43` and all six flood terms equal to `-43`, the value rounds to `m - 1`. -/
theorem rejects_flood_out_of_bound (m : Int) :
    roundQ 1024 256 (1024 * m + 0 + (-43 + -43 + -43 + -43 + -43 + -43)) = m - 1 ∧
    ((-43 : Int).natAbs : Int) ≤ 43 ∧
    ((0 : Int).natAbs : Int) + 6 * 42 < 256 ∧
    ¬ ((0 : Int).natAbs : Int) + 6 * 43 < 256 := by
  unfold roundQ
  omega

/-- **Control: a check on the decrypted value depends on the secret noise.** At `Δ = 1024`, `q = 256`
    with injected deviation `767 = 3 q - 1`, noise `0` rounds to `m` and noise `1` rounds to `m + 1`. A
    verifier that inspects the decrypted value therefore accepts or rejects depending on the noise. The
    fingerprint check does not: by `fingerprint_residual_same` its residual for a fixed deviation and
    key is the same whatever the noise and secrets are. -/
theorem postcheck_depends_on_noise (m : Int) :
    roundQ 1024 256 (1024 * m + 0 + 767) = m ∧ roundQ 1024 256 (1024 * m + 1 + 767) = m + 1 := by
  unfold roundQ
  omega

/-! ## 6. Authentication of a value two custodians both know -/

section KnownAuth

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

theorem fadd_left_comm (a b c : E) : F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a b, F.add_assoc]

/-- **Zero-communication authentication of a pair-known value.** Custodians `i` and `j` both know `v`;
    `i` takes value share `v` and MAC share `(Δ_j + Δ_k) v`, `j` takes value share `0` and MAC share
    `Δ_i v`, the third custodian `k` takes zeros. The MAC shares sum to `Δ` times the value shares. -/
theorem known_auth_mac_sum (Di Dj Dk v : E) :
    F.add (F.add (F.mul (F.add Dj Dk) v) (F.mul Di v)) F.zero
      = F.mul (F.add (F.add Di Dj) Dk) (F.add (F.add v F.zero) F.zero) := by
  simp only [F.add_zero]
  rw [F.add_assoc Di Dj Dk, F.right_distrib Di (F.add Dj Dk) v, F.add_comm]

/-- Residual of the MAC check for value shares `(v_i, v_j, 0)` and MAC shares `(m_i, m_j, 0)` under the
    key `Δ = Δ_i + Δ_j + Δ_k`. -/
def knownAuthResidual (Di Dj Dk vi vj mi mj : E) : E :=
  F.sub (F.add (F.add mi mj) F.zero) (F.mul (F.add (F.add Di Dj) Dk) (F.add (F.add vi vj) F.zero))

/-- The honest shares pass. -/
theorem known_auth_honest_accepts (Di Dj Dk v : E) :
    knownAuthResidual F Di Dj Dk v F.zero (F.mul (F.add Dj Dk) v) (F.mul Di v) = F.zero := by
  unfold knownAuthResidual
  rw [← known_auth_mac_sum F Di Dj Dk v, F.sub_self]

/-- **Deviation of `i`.** `i` uses value `v'` with MAC share `(Δ_j + Δ_k) v' + ε'` and `j` is honest. The
    residual is `ε' + Δ_i (v - v')`, and `Δ_i` is the key part `i` does not know. -/
theorem known_auth_forgery_residual (Di Dj Dk v v' ε' : E) :
    knownAuthResidual F Di Dj Dk v' F.zero (F.add (F.mul (F.add Dj Dk) v') ε') (F.mul Di v)
      = F.add ε' (F.mul Di (F.sub v v')) := by
  unfold knownAuthResidual
  simp only [F.add_zero]
  rw [F.add_assoc Di Dj Dk, F.right_distrib Di (F.add Dj Dk) v', F.mul_sub, F.sub_eq_add_neg,
    F.sub_eq_add_neg, F.neg_add_distrib]
  have hac : F.add (F.add (F.add (F.mul (F.add Dj Dk) v') ε') (F.mul Di v))
        (F.add (F.neg (F.mul Di v')) (F.neg (F.mul (F.add Dj Dk) v')))
      = F.add (F.add (F.mul (F.add Dj Dk) v') (F.neg (F.mul (F.add Dj Dk) v')))
          (F.add ε' (F.add (F.mul Di v) (F.neg (F.mul Di v')))) := by
    simp only [F.add_assoc, fadd_left_comm F (F.neg (F.mul (F.add Dj Dk) v'))]
    rw [F.add_comm (F.neg (F.mul Di v'))]
  rw [hac, F.add_neg, F.zero_add]

/-- **MAC forgery by `i`.** For `v' ≠ v`, at most one value of `Δ_i` accepts. -/
theorem known_auth_forgery_le_one (Dj Dk v v' ε' : E) (hv : v' ≠ v) :
    finCount F.card (fun x =>
      knownAuthResidual F (F.ofFin x) Dj Dk v' F.zero (F.add (F.mul (F.add Dj Dk) v') ε')
        (F.mul (F.ofFin x) v) == F.zero) ≤ 1 := by
  have ha : F.sub v v' ≠ F.zero := fun h => hv (F.eq_of_sub_eq_zero h).symm
  have hfun : (fun x : Fin F.card =>
      knownAuthResidual F (F.ofFin x) Dj Dk v' F.zero (F.add (F.mul (F.add Dj Dk) v') ε')
        (F.mul (F.ofFin x) v) == F.zero)
      = (fun x => F.add (F.mul (F.sub v v') (F.ofFin x)) ε' == F.zero) := by
    funext x
    rw [known_auth_forgery_residual, F.add_comm, F.mul_comm]
  rw [hfun]
  exact F.affine_roots_le_one (F.sub v v') ε' ha

/-- **Deviation of `j`.** `j` keeps its value share and uses MAC share `Δ_i v + ε'`: the residual is `ε'`. -/
theorem known_auth_mac_only_residual (Di Dj Dk v ε' : E) :
    knownAuthResidual F Di Dj Dk v F.zero (F.mul (F.add Dj Dk) v) (F.add (F.mul Di v) ε') = ε' := by
  unfold knownAuthResidual
  simp only [F.add_zero]
  rw [F.add_assoc Di Dj Dk, F.right_distrib Di (F.add Dj Dk) v, ← F.add_assoc,
    F.add_comm (F.mul (F.add Dj Dk) v)]
  exact add_sub_cancel_left F _ _

/-- **MAC-only deviation of `j`**: for `ε' ≠ 0` no key accepts. This is the `ε = 0` case of
    `macResidual` with the known part `K = Δ_j + Δ_k` and the unknown part `Δ_i`. -/
theorem known_auth_mac_only_rejected (Di Dj Dk v ε' : E) (hε' : ε' ≠ F.zero) :
    knownAuthResidual F Di Dj Dk v F.zero (F.mul (F.add Dj Dk) v) (F.add (F.mul Di v) ε') ≠ F.zero ∧
    FinFieldSpec.macResidual F (F.add Dj Dk) F.zero ε' Di ≠ F.zero := by
  refine ⟨?_, FinFieldSpec.mac_only_error_rejected F (F.add Dj Dk) ε' Di hε'⟩
  rw [known_auth_mac_only_residual]
  exact hε'

end KnownAuth

/-- **Forgery by `i` over `Fp61`**: probability `≤ 1 / p61` over the unknown `Δ_i`. -/
theorem known_auth_forgery_fp61 (Dj Dk v v' ε' : Fp61) (hv : v' ≠ v) :
    finCount p61 (fun x =>
      knownAuthResidual fp61Field (fp61Field.ofFin x) Dj Dk v' fp61Field.zero
        (fp61Field.add (fp61Field.mul (fp61Field.add Dj Dk) v') ε') (fp61Field.mul (fp61Field.ofFin x) v)
        == fp61Field.zero) ≤ 1 ∧
    RatProb.le (finUniformProb p61 p61_pos (fun x =>
      knownAuthResidual fp61Field (fp61Field.ofFin x) Dj Dk v' fp61Field.zero
        (fp61Field.add (fp61Field.mul (fp61Field.add Dj Dk) v') ε') (fp61Field.mul (fp61Field.ofFin x) v)
        == fp61Field.zero)) ⟨1, p61, p61_pos⟩ := by
  have hc := known_auth_forgery_le_one fp61Field Dj Dk v v' ε' hv
  have hc' : finCount p61 (fun x =>
      knownAuthResidual fp61Field (fp61Field.ofFin x) Dj Dk v' fp61Field.zero
        (fp61Field.add (fp61Field.mul (fp61Field.add Dj Dk) v') ε') (fp61Field.mul (fp61Field.ofFin x) v)
        == fp61Field.zero) ≤ 1 := hc
  refine ⟨hc', ?_⟩
  show _ * p61 ≤ 1 * p61
  exact Nat.mul_le_mul_right _ hc'

/-- **MAC-only deviation of `j` over `Fp61`.** -/
theorem known_auth_mac_only_rejected_fp61 (Di Dj Dk v ε' : Fp61) (hε' : ε' ≠ fp61Field.zero) :
    knownAuthResidual fp61Field Di Dj Dk v fp61Field.zero (fp61Field.mul (fp61Field.add Dj Dk) v)
      (fp61Field.add (fp61Field.mul Di v) ε') ≠ fp61Field.zero :=
  (known_auth_mac_only_rejected fp61Field Di Dj Dk v ε' hε').1

/-- **Control over `Fp61`**: with `Δ_j = Δ_k = 0`, `v = 0`, `v' = 1`, `ε' = 5`, the key part `Δ_i = 5`
    is the forgery and `Δ_i = 0` is rejected. -/
theorem rejects_known_auth_discriminates :
    knownAuthResidual fp61Field 5 0 0 1 fp61Field.zero (fp61Field.add (fp61Field.mul (fp61Field.add 0 0) 1) 5)
      (fp61Field.mul 5 0) = fp61Field.zero ∧
    knownAuthResidual fp61Field 0 0 0 1 fp61Field.zero (fp61Field.add (fp61Field.mul (fp61Field.add 0 0) 1) 5)
      (fp61Field.mul 0 0) ≠ fp61Field.zero := by
  decide

example : (1 : Fp61) ≠ 0 ∧ (5 : Fp61) ≠ fp61Field.zero := by decide

/-! ## 7. The phase from pair-known residues -/

/-- `z = ((V - M01) mod Q5) - M12 - M20 + 2 Q5`. -/
def wrapZ (V M01 M12 M20 : Int) : Int := (V - M01) % 771400770593 - M12 - M20 + 2 * 771400770593

/-- The phase `P = (V - M01 - M12 - M20) mod Q5`. -/
def phaseOf (V M01 M12 M20 : Int) : Int := (V - M01 - M12 - M20) % 771400770593

/-- **Phase wrap.** For `M12`, `M20` in `[0, Q5)`, `z = P + w Q5` with `w ∈ {0, 1, 2}` and
    `0 < z < 3 Q5`. The ranges of `V` and `M01` are not needed: `(V - M01) mod Q5` is in `[0, Q5)`. -/
theorem phase_wrap (V M01 M12 M20 : Int) (h12₀ : 0 ≤ M12) (h12 : M12 < 771400770593)
    (h20₀ : 0 ≤ M20) (h20 : M20 < 771400770593) :
    (∃ w : Int, (w = 0 ∨ w = 1 ∨ w = 2) ∧
      wrapZ V M01 M12 M20 = phaseOf V M01 M12 M20 + w * 771400770593) ∧
    0 < wrapZ V M01 M12 M20 ∧ wrapZ V M01 M12 M20 < 3 * 771400770593 := by
  unfold wrapZ phaseOf
  refine ⟨⟨((V - M01) % 771400770593 - M12 - M20 + 2 * 771400770593
      - (V - M01 - M12 - M20) % 771400770593) / 771400770593, ?_, ?_⟩, ?_, ?_⟩ <;> omega

example : wrapZ 0 0 0 0 = phaseOf 0 0 0 0 + 2 * 771400770593 :=
  by decide

/-! ## 8. Decoding the wrap count -/

/-- `y = floor((z + K) / 2^38) + c` with `K = 107374182400` and truncation carry `c`. -/
def wrapY (z c : Nat) : Nat := (z + 107374182400) / 2 ^ 38 + c

/-- **Wrap decoding.** In the window `P < 442381631488 = 2^39 - K`, for `w ≤ 2` and `c ≤ 1`,
    `3 w ≤ y ≤ 3 w + 2`, hence `y / 3 = w`. -/
theorem wrap_decode_window (P w c : Nat) (hP : P < 442381631488) (hw : w ≤ 2) (hc : c ≤ 1) :
    3 * w ≤ wrapY (P + w * 771400770593) c ∧ wrapY (P + w * 771400770593) c ≤ 3 * w + 2 ∧
    wrapY (P + w * 771400770593) c / 3 = w := by
  unfold wrapY
  omega

/-- The message window `P < Q5 / 2 + 2 Δ` lies inside the decoding window for every `Δ ≤ 2^34`. -/
theorem wrap_decode_window_covers_plan (Δ : Nat) (hΔ : Δ ≤ 2 ^ 34) :
    385700385296 + 2 * Δ < 442381631488 := by
  omega

example : 385700385296 + 2 * 2 ^ 16 < 442381631488 := wrap_decode_window_covers_plan _ (by decide)

/-- **Control: the window is load-bearing.** The phase `P = 442381631488` is the first one outside the
    window and is still below `Q5`. With `w = 0` and `c = 1` the decoded count `wrapY P 1 / 3` is `1`,
    not `w = 0`. -/
theorem rejects_wrap_decode_without_gap :
    442381631488 < 771400770593 ∧ wrapY (442381631488 + 0 * 771400770593) 1 / 3 = 1 := by
  decide

/-! ## 9. Checking the pair-known message components -/

theorem p61_dvd_mul (m n : Nat) (h : p61 ∣ m * n) : p61 ∣ m ∨ p61 ∣ n := by
  by_cases hm : m % p61 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hm)
  · right
    have hcop : Nat.gcd p61 m = 1 := by
      rw [Nat.gcd_rec]
      exact p61_is_prime (m % p61) (Nat.pos_of_ne_zero hm) (Nat.mod_lt _ p61_pos)
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

/-- A product that vanishes modulo `p61` has a factor that vanishes modulo `p61`. -/
theorem p61_int_emod_mul (a b : Int) (h : (a * b) % 2287828610704211969 = 0) :
    a % 2287828610704211969 = 0 ∨ b % 2287828610704211969 = 0 := by
  have hp : ((p61 : Nat) : Int) = 2287828610704211969 := by rw [p61_eq_dec]; rfl
  have hd : ((p61 : Nat) : Int) ∣ a * b := by rw [hp]; exact Int.dvd_of_emod_eq_zero h
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  rcases p61_dvd_mul _ _ hd with ha | hb
  · left; rw [← hp]; exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr ha)
  · right; rw [← hp]; exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hb)

/-- **Message component check.** If `D (D - Q5) (D - 2 Q5) (D - 3 Q5) ≡ 0 (mod p61)` and
    `-2^42 < D < 2^43`, then `D ∈ {0, Q5, 2 Q5, 3 Q5}`. -/
theorem msg_component_check (D : Int)
    (h : (D * (D - 771400770593) * (D - 2 * 771400770593) * (D - 3 * 771400770593))
      % 2287828610704211969 = 0)
    (hlo : -2 ^ 42 < D) (hhi : D < 2 ^ 43) :
    D = 0 ∨ D = 771400770593 ∨ D = 2 * 771400770593 ∨ D = 3 * 771400770593 := by
  rcases p61_int_emod_mul _ _ h with h1 | h1
  · rcases p61_int_emod_mul _ _ h1 with h2 | h2
    · rcases p61_int_emod_mul _ _ h2 with h3 | h3
      · left; omega
      · right; left; omega
    · right; right; left; omega
  · right; right; right; omega

/-- **The components sum to the activation modulo `Q5`.** -/
theorem msg_components_sum (X01 X12 X20 X : Int)
    (h01₀ : 0 ≤ X01) (h01 : X01 < 771400770593) (h12₀ : 0 ≤ X12) (h12 : X12 < 771400770593)
    (h20₀ : 0 ≤ X20) (h20 : X20 < 771400770593) (hXlo : -2 ^ 41 < X) (hXhi : X < 2 ^ 41)
    (h : ((X01 + X12 + X20 - X) * ((X01 + X12 + X20 - X) - 771400770593)
      * ((X01 + X12 + X20 - X) - 2 * 771400770593) * ((X01 + X12 + X20 - X) - 3 * 771400770593))
      % 2287828610704211969 = 0) :
    (X01 + X12 + X20) % 771400770593 = X % 771400770593 := by
  have hD := msg_component_check (X01 + X12 + X20 - X) h (by omega) (by omega)
  omega

example : msg_component_check 0 (by decide) (by decide) (by decide) = Or.inl rfl := rfl

/-- **Control: the range is load-bearing.** `D = p61` satisfies the congruence and is outside the set. -/
theorem rejects_msg_check_without_range :
    ((2287828610704211969 : Int) * (2287828610704211969 - 771400770593)
      * (2287828610704211969 - 2 * 771400770593) * (2287828610704211969 - 3 * 771400770593))
      % 2287828610704211969 = 0 ∧
    ¬ ((2287828610704211969 : Int) = 0 ∨ (2287828610704211969 : Int) = 771400770593 ∨
      (2287828610704211969 : Int) = 2 * 771400770593 ∨ (2287828610704211969 : Int) = 3 * 771400770593) := by
  decide

/-! ## 10. Noise flooding cannot smudge inside `Q5` -/

/-- `natSum n f = f 0 + … + f (n - 1)`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- The weights `w` shifted by `t`: `x ↦ w (x - t)`, read as `0` for `x < t`. -/
def shiftW (w : Nat → Nat) (t x : Nat) : Nat := if x < t then 0 else w (x - t)

/-- `Σ_{x < N} (w x - w (x - t))` with truncated subtraction: the mass that the shift by `t` moves
    off the points `x < N`. -/
def shiftMoved (w : Nat → Nat) (t N : Nat) : Nat := natSum N (fun x => w x - shiftW w t x)

/-- Support predicate: `w` places zero mass outside `[0, L)`. -/
def SupportedOn (w : Nat → Nat) (L : Nat) : Prop :=
  ∀ x, L ≤ x → w x = 0

/-- Exact `L1` distance numerator `Σ_{x < N} |w x - w (x - t)|` over `[0, N)`. -/
def shiftL1 (w : Nat → Nat) (t N : Nat) : Nat :=
  natSum N (fun x => (w x - shiftW w t x) + (shiftW w t x - w x))

/-- The mass moved by the shift by `t` of weights on `[0, L)`: `D(t) = Σ_{x < L + t} (w x - w (x - t))`.
    When `SupportedOn w L` holds with total mass `S = natSum L w`, `2 * shiftMass w L t = shiftL1 w t N`
    for every `N ≥ L + t`, so `shiftMass w L t` equals `S` times the exact statistical distance (TVD)
    between `w / S` and its shift by `t`. Without `SupportedOn w L`, mass in `[L, L + t)` inflates
    `shiftMass` above `S * TVD` (`out_of_window_weight_breaks_naive_shiftMass`). -/
def shiftMass (w : Nat → Nat) (L t : Nat) : Nat := shiftMoved w t (L + t)

theorem natSum_le_natSum {f g : Nat → Nat} : ∀ n, (∀ x, x < n → f x ≤ g x) → natSum n f ≤ natSum n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (natSum_le_natSum n (fun x hx => h x (by omega))) (h n (by omega))

theorem natSum_add (f g : Nat → Nat) : ∀ n, natSum n (fun x => f x + g x) = natSum n f + natSum n g
  | 0 => rfl
  | n + 1 => by
    show natSum n (fun x => f x + g x) + (f n + g n) = (natSum n f + f n) + (natSum n g + g n)
    rw [natSum_add f g n]
    omega

theorem natSum_const_zero : ∀ n, natSum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show natSum n (fun _ => 0) + 0 = 0; rw [natSum_const_zero n]

theorem natSum_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) : natSum m f ≤ natSum n f := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Shifting a sequence right by `t` and summing over `x < N` is summing it over `x < N - t`. -/
theorem natSum_shiftW (g : Nat → Nat) (t : Nat) : ∀ N, natSum N (shiftW g t) = natSum (N - t) g
  | 0 => by simp [natSum]
  | N + 1 => by
    show natSum N (shiftW g t) + shiftW g t N = natSum (N + 1 - t) g
    rw [natSum_shiftW g t N]
    unfold shiftW
    by_cases hN : N < t
    · have h1 : N + 1 - t = 0 := by omega
      have h2 : N - t = 0 := by omega
      simp [hN, h1, h2]
    · have h1 : N + 1 - t = (N - t) + 1 := by omega
      simp [hN, h1, natSum]

/-- Shifting by `j t` moves at most `j` times the mass that shifting by `t` moves (triangle inequality
    along `0, t, 2 t, …, j t`). -/
theorem shiftMoved_mul_le (w : Nat → Nat) (t N : Nat) :
    ∀ j, shiftMoved w (j * t) N ≤ j * shiftMoved w t N
  | 0 => by
    have h : shiftMoved w (0 * t) N = natSum N (fun _ => 0) := by
      unfold shiftMoved
      congr 1
      funext x
      simp [shiftW]
    rw [h, natSum_const_zero]
    exact Nat.zero_le _
  | j + 1 => by
    have ih := shiftMoved_mul_le w t N j
    have hpt : ∀ x, x < N → w x - shiftW w ((j + 1) * t) x
        ≤ (w x - shiftW w t x) + shiftW (fun y => w y - shiftW w (j * t) y) t x := by
      intro x _
      unfold shiftW
      by_cases hx : x < t
      · have : x < (j + 1) * t := by rw [Nat.succ_mul]; omega
        simp [hx, this]
      · have hjt : (x < (j + 1) * t) ↔ (x - t < j * t) := by rw [Nat.succ_mul]; omega
        have hsub : x - (j + 1) * t = x - t - j * t := by rw [Nat.succ_mul]; omega
        simp only [hx, ite_false, hjt, hsub]
        omega
    calc shiftMoved w ((j + 1) * t) N
        ≤ natSum N (fun x => (w x - shiftW w t x)
            + shiftW (fun y => w y - shiftW w (j * t) y) t x) := natSum_le_natSum N hpt
      _ = shiftMoved w t N + natSum (N - t) (fun y => w y - shiftW w (j * t) y) := by
          rw [natSum_add, natSum_shiftW]; rfl
      _ ≤ shiftMoved w t N + shiftMoved w (j * t) N :=
          Nat.add_le_add_left (natSum_mono _ (Nat.sub_le N t)) _
      _ ≤ shiftMoved w t N + j * shiftMoved w t N := Nat.add_le_add_left ih _
      _ = (j + 1) * shiftMoved w t N := by rw [Nat.succ_mul, Nat.add_comm]

/-- **Lower bound on the shift distance.** For weights `w` with `S = Σ_{x < L} w x` and any `k` with
    `L ≤ k t`, `S ≤ k D(t)`: shifting `k` times by `t` moves all the mass off `[0, L)`, and each shift
    moves at most `D(t)`. For a law supported on `[0, L)` the statistical distance between it and its
    shift by `t` is therefore at least `1 / k`. -/
theorem shift_tv_lower (w : Nat → Nat) (L t k : Nat) (hk : L ≤ k * t) :
    natSum L w ≤ k * shiftMass w L t := by
  have hall : natSum L w = natSum L (fun x => w x - shiftW w (k * t) x) := by
    have : ∀ n, n ≤ L → natSum n w = natSum n (fun x => w x - shiftW w (k * t) x) := by
      intro n
      induction n with
      | zero => intro; rfl
      | succ n ih =>
        intro hn
        show natSum n w + w n = natSum n _ + (w n - shiftW w (k * t) n)
        have : n < k * t := by omega
        rw [ih (by omega)]
        simp [shiftW, this]
    exact this L (Nat.le_refl _)
  rw [hall]
  exact Nat.le_trans (natSum_mono _ (Nat.le_add_right L t)) (shiftMoved_mul_le w t (L + t) k)

/-- `shift_tv_lower` at `k = ⌈L / t⌉ = (L + t - 1) / t`, for `t ≥ 1`. -/
theorem shift_tv_lower_ceil (w : Nat → Nat) (L t : Nat) (ht : 1 ≤ t) :
    natSum L w ≤ ((L + t - 1) / t) * shiftMass w L t := by
  apply shift_tv_lower
  have h1 := Nat.div_add_mod (L + t - 1) t
  have h2 := Nat.mod_lt (L + t - 1) (by omega : 0 < t)
  rw [Nat.mul_comm]
  omega

/-- If `w` vanishes from `L` onwards, summing up to any `N ≥ L` gives `natSum L w`. -/
theorem natSum_eq_of_supported (w : Nat → Nat) (L : Nat) (hsupp : SupportedOn w L) :
    ∀ N, L ≤ N → natSum N w = natSum L w
  | 0, hLN => by have h0 : L = 0 := by omega
                 rw [h0]
  | N + 1, hLN => by
    by_cases hEq : N + 1 = L
    · rw [hEq]
    · show natSum N w + w N = natSum L w
      rw [natSum_eq_of_supported w L hsupp N (by omega), hsupp N (by omega), Nat.add_zero]

/-- Pointwise identity for natural-number positive/negative parts:
    `Σ f + Σ (g - f) = Σ g + Σ (f - g)`. -/
theorem natSum_pos_neg_balance (f g : Nat → Nat) :
    ∀ N, natSum N f + natSum N (fun x => g x - f x) = natSum N g + natSum N (fun x => f x - g x)
  | 0 => rfl
  | N + 1 => by
    have ih := natSum_pos_neg_balance f g N
    show (natSum N f + f N) + (natSum N (fun x => g x - f x) + (g N - f N))
      = (natSum N g + g N) + (natSum N (fun x => f x - g x) + (f N - g N))
    omega

/-- Under `SupportedOn w L`, `shiftMoved w t N` stabilizes at `L` (and hence equals `shiftMass w L t`
    for every `N ≥ L`). -/
theorem shiftMoved_eq_of_supported (w : Nat → Nat) (L t : Nat) (hsupp : SupportedOn w L) :
    ∀ N, L ≤ N → shiftMoved w t N = shiftMoved w t L
  | 0, hLN => by have h0 : L = 0 := by omega
                 rw [h0]
  | N + 1, hLN => by
    by_cases hEq : N + 1 = L
    · rw [hEq]
    · unfold shiftMoved
      show natSum N (fun x => w x - shiftW w t x) + (w N - shiftW w t N) = shiftMoved w t L
      rw [hsupp N (by omega), Nat.zero_sub, Nat.add_zero]
      exact shiftMoved_eq_of_supported w L t hsupp N (by omega)

/-- **Exact TVD identity under support.** When `SupportedOn w L`, for every `N ≥ L + t`,
    `shiftMoved w t N = shiftMass w L t` and `2 * shiftMass w L t = shiftL1 w t N`.
    Thus `shiftMass w L t / natSum L w` is literally the total variation distance between
    `w / S` and its shift by `t`. -/
theorem shiftMass_eq_l1_half_of_supported (w : Nat → Nat) (L t N : Nat)
    (hsupp : SupportedOn w L) (hN : L + t ≤ N) :
    shiftMoved w t N = shiftMass w L t ∧ 2 * shiftMass w L t = shiftL1 w t N := by
  have hstabN : shiftMoved w t N = shiftMoved w t L :=
    shiftMoved_eq_of_supported w L t hsupp N (by omega)
  have hstabLT : shiftMass w L t = shiftMoved w t L :=
    shiftMoved_eq_of_supported w L t hsupp (L + t) (Nat.le_add_right L t)
  have hmove : shiftMoved w t N = shiftMass w L t := by rw [hstabN, hstabLT]
  refine ⟨hmove, ?_⟩
  have hbal := natSum_pos_neg_balance w (shiftW w t) N
  have hwN : natSum N w = natSum L w := natSum_eq_of_supported w L hsupp N (by omega)
  have hshN : natSum N (shiftW w t) = natSum L w := by
    rw [natSum_shiftW]
    exact natSum_eq_of_supported w L hsupp (N - t) (by omega)
  have hsym : natSum N (fun x => shiftW w t x - w x) = shiftMoved w t N := by
    unfold shiftMoved
    omega
  unfold shiftL1
  rw [natSum_add]
  change 2 * shiftMass w L t = shiftMoved w t N + natSum N (fun x => shiftW w t x - w x)
  rw [hsym, hmove]
  omega

/-- Concrete weight function with mass outside `[0, 2)`: `w(0) = 1`, `w(2) = 100`, else `0`. -/
def outOfWindowWeight (x : Nat) : Nat :=
  if x = 0 then 1 else if x = 2 then 100 else 0

/-- **Falsifier (`out_of_window_weight_breaks_naive_shiftMass`)**:
    Without `SupportedOn w L`, `shiftMass w L t` is NOT a lower bound on `S * TVD(w, shift_t(w))`.
    At `L = 2, t = 1, w(0) = 1, w(2) = 100`, window mass `S = natSum 2 w = 1`, total mass is
    `101`, `shiftL1 w 1 4 = 202` (so `TVD = 1` and `S * TVD = 1`), yet `shiftMass w 2 1 = 101 > 1`
    because out-of-window mass at `x = 2 ∈ [L, L + t)` inflates `shiftMass`. -/
theorem out_of_window_weight_breaks_naive_shiftMass :
    natSum 2 outOfWindowWeight = 1 ∧
    natSum 3 outOfWindowWeight = 101 ∧
    shiftMass outOfWindowWeight 2 1 = 101 ∧
    shiftL1 outOfWindowWeight 1 4 = 202 ∧
    ¬ (shiftMass outOfWindowWeight 2 1 ≤ natSum 2 outOfWindowWeight) := by
  decide

/-- Uniform indicator weight on `[0, L)`. -/
def uniformWindow (L x : Nat) : Nat := if x < L then 1 else 0

theorem uniformWindow_supported (L : Nat) : SupportedOn (uniformWindow L) L := by
  intro x hx
  unfold uniformWindow
  have : ¬ x < L := by omega
  simp [this]

theorem uniformWindow_mass (L : Nat) : natSum L (uniformWindow L) = L := by
  suffices h : ∀ n, n ≤ L → natSum n (uniformWindow L) = n from h L (Nat.le_refl L)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    show natSum n (uniformWindow L) + uniformWindow L n = n + 1
    rw [ih (by omega)]
    unfold uniformWindow
    have : n < L := by omega
    simp [this]

theorem uniformWindow_shiftMoved (L t : Nat) :
    ∀ N, shiftMoved (uniformWindow L) t N = min t (min N L)
  | 0 => by simp [shiftMoved, natSum]
  | N + 1 => by
    unfold shiftMoved
    show natSum N (fun x => uniformWindow L x - shiftW (uniformWindow L) t x)
      + (uniformWindow L N - shiftW (uniformWindow L) t N) = min t (min (N + 1) L)
    have ih : natSum N (fun x => uniformWindow L x - shiftW (uniformWindow L) t x)
        = min t (min N L) := uniformWindow_shiftMoved L t N
    rw [ih]
    unfold uniformWindow shiftW
    by_cases hNL : N < L <;> by_cases hNt : N < t <;>
      simp only [hNL, hNt, ↓reduceIte, Nat.min_def] <;>
      grind

/-- For uniform weights on `[0, L)`, `shiftMass (uniformWindow L) L t = min t L`. -/
theorem uniformWindow_shiftMass (L t : Nat) : shiftMass (uniformWindow L) L t = min t L := by
  unfold shiftMass
  rw [uniformWindow_shiftMoved]
  omega

/-- **Falsifier (`wide_uniform_tvd_violates_unbounded_hhide`)**:
    A uniform distribution on `[0, 2^41)` has true statistical distance `1 / 2^41 ≤ 2^-40` under
    shift `t = 1` (so `2^40 * shiftMass w (2^41) 1 ≤ natSum (2^41) w`), yet relative to the smaller
    window `L = 2` (`natSum 2 w = 2`), `shiftMass w 2 1 = 1` violates `2^40 * shiftMass w 2 1 ≤ 2`.
    Hence `TVD ≤ 2^-40` does NOT imply `hhide` unless `SupportedOn w L` holds. -/
theorem wide_uniform_tvd_violates_unbounded_hhide :
    let w := uniformWindow (2 ^ 41)
    2 ^ 40 * shiftMass w (2 ^ 41) 1 ≤ natSum (2 ^ 41) w ∧
    shiftMass w 2 1 = 1 ∧
    natSum 2 w = 2 ∧
    ¬ (2 ^ 40 * shiftMass w 2 1 ≤ natSum 2 w) := by
  intro w
  have h1 : shiftMass w (2 ^ 41) 1 = 1 := by
    dsimp only [w]; rw [uniformWindow_shiftMass]; omega
  have h2 : natSum (2 ^ 41) w = 2 ^ 41 := uniformWindow_mass (2 ^ 41)
  have h3 : shiftMass w 2 1 = 1 := by
    dsimp only [w, shiftMass]; rw [uniformWindow_shiftMoved]; omega
  have h4 : natSum 2 w = 2 := by
    dsimp only [w, natSum, uniformWindow]; decide
  rw [h1, h2, h3, h4]
  omega

/-- **Unconditional smudging TVD upper bound.** For uniform smudging noise on `[0, L)` (`L > 0`)
    and any secret shift `t ≤ B`:
    1. `shiftMass (uniformWindow L) L t ≤ B` and `2 * shiftMass = shiftL1` (exact `L1 / 2` TVD);
    2. Whenever `2^s * B ≤ L`, the statistical distance satisfies `TVD ≤ B / L ≤ 2^-s`, i.e.
       `2^s * shiftMass (uniformWindow L) L t ≤ natSum L (uniformWindow L)`. -/
theorem uniform_smudging_tvd_le (L B t s : Nat) (ht : t ≤ B) :
    SupportedOn (uniformWindow L) L ∧
    shiftMass (uniformWindow L) L t ≤ B ∧
    2 * shiftMass (uniformWindow L) L t = shiftL1 (uniformWindow L) t (L + t) ∧
    (2 ^ s * B ≤ L → 2 ^ s * shiftMass (uniformWindow L) L t ≤ natSum L (uniformWindow L)) := by
  have hsupp := uniformWindow_supported L
  have hsm := uniformWindow_shiftMass L t
  have hl1 := (shiftMass_eq_l1_half_of_supported (uniformWindow L) L t (L + t) hsupp (Nat.le_refl _)).2
  have hmass := uniformWindow_mass L
  refine ⟨hsupp, ?_, hl1, ?_⟩
  · rw [hsm]; exact Nat.le_trans (Nat.min_le_left t L) ht
  · intro hL
    rw [hsm, hmass]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ s) (Nat.le_trans (Nat.min_le_left t L) ht)) hL

/-- Deployed two-plane `RnsTruncation` smudging (`K = 119`, `L = 2^119`):
    - at `vb = 48` (shift `|x - x'| < 2^49`), `TVD ≤ 2^-70 ≤ 2^-40`;
    - at `vb = 58` (shift `|x - x'| < 2^59`), `TVD ≤ 2^-60 ≤ 2^-40`. -/
theorem deployed_rns_trunc_smudging_vb48 (t : Nat) (ht : t ≤ 2 ^ 49) :
    2 ^ 70 * shiftMass (uniformWindow (2 ^ 119)) (2 ^ 119) t
      ≤ natSum (2 ^ 119) (uniformWindow (2 ^ 119)) ∧
    2 ^ 40 * shiftMass (uniformWindow (2 ^ 119)) (2 ^ 119) t
      ≤ natSum (2 ^ 119) (uniformWindow (2 ^ 119)) := by
  have h70 := (uniform_smudging_tvd_le (2 ^ 119) (2 ^ 49) t 70 ht).2.2.2 (by decide)
  have h40 := (uniform_smudging_tvd_le (2 ^ 119) (2 ^ 49) t 40 ht).2.2.2 (by decide)
  exact ⟨h70, h40⟩

theorem deployed_rns_trunc_smudging_vb58 (t : Nat) (ht : t ≤ 2 ^ 59) :
    2 ^ 60 * shiftMass (uniformWindow (2 ^ 119)) (2 ^ 119) t
      ≤ natSum (2 ^ 119) (uniformWindow (2 ^ 119)) ∧
    2 ^ 40 * shiftMass (uniformWindow (2 ^ 119)) (2 ^ 119) t
      ≤ natSum (2 ^ 119) (uniformWindow (2 ^ 119)) := by
  have h60 := (uniform_smudging_tvd_le (2 ^ 119) (2 ^ 59) t 60 ht).2.2.2 (by decide)
  have h40 := (uniform_smudging_tvd_le (2 ^ 119) (2 ^ 59) t 40 ht).2.2.2 (by decide)
  exact ⟨h60, h40⟩

/-- Deployed 40-bit statistical smudging at `Q_PT6` `Delta/4 = 2^18` noise bound requires `L = 2^58`
    (which fits `M = p61 * m61 ≈ 2^122` but exceeds `Q5 ≈ 2^39.5`), giving `TVD ≤ B / L ≤ 2^-40`. -/
theorem deployed_40bit_smudging_qpt6_noise (t : Nat) (ht : t ≤ 2 ^ 18) :
    2 ^ 40 * shiftMass (uniformWindow (2 ^ 58)) (2 ^ 58) t
      ≤ natSum (2 ^ 58) (uniformWindow (2 ^ 58)) ∧
    771400770593 < 2 ^ 58 := by
  exact ⟨(uniform_smudging_tvd_le (2 ^ 58) (2 ^ 18) t 40 ht).2.2.2 (by decide), by decide⟩

/-- **Smudging is infeasible inside `Q5` (exact `L1` / TVD formulation).** For any flood law `w`
    supported on `[0, 12 B + 1)` (`hsupp`, genuinely used via `shiftMass_eq_l1_half_of_supported`
    to identify `shiftL1 w τ N = 2 * shiftMass w (12 B + 1) τ`), total mass `S > 0`, and any
    summation window `N ≥ 12 B + 1 + τ`, hiding `τ` to exact total variation distance `≤ 2^-40`
    (`2^40 * shiftL1 w τ N ≤ 2 * S`) together with `4 (6 B + τ) < Δ ≤ Q5` forces `τ = 0`. -/
theorem smudging_infeasible_tvd (w : Nat → Nat) (B τ Δ N : Nat)
    (hsupp : SupportedOn w (12 * B + 1)) (hN : 12 * B + 1 + τ ≤ N)
    (hS : 0 < natSum (12 * B + 1) w)
    (hhide : 2 ^ 40 * shiftL1 w τ N ≤ 2 * natSum (12 * B + 1) w)
    (h1 : 4 * (6 * B + τ) < Δ) (h2 : Δ ≤ 771400770593) : τ = 0 := by
  have hl1 := (shiftMass_eq_l1_half_of_supported w (12 * B + 1) τ N hsupp hN).2
  have hmass : 2 ^ 40 * shiftMass w (12 * B + 1) τ ≤ natSum (12 * B + 1) w := by
    rw [← hl1] at hhide
    omega
  by_cases hτ : τ = 0
  · exact hτ
  · exfalso
    have hlow := shift_tv_lower w (12 * B + 1) τ (12 * B + 1)
      (Nat.le_mul_of_pos_right _ (by omega))
    have hD : 0 < shiftMass w (12 * B + 1) τ := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, Nat.mul_zero] at hlow
      omega
    have hk : 2 ^ 40 ≤ 12 * B + 1 :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hmass hlow) hD
    omega

/-- **Smudging is infeasible inside `Q5` (`shiftMass` form).** Requires `SupportedOn w (12 B + 1)`
    so `shiftMass w (12 B + 1) τ` equals `S * TVD` by `shiftMass_eq_l1_half_of_supported`. -/
theorem smudging_infeasible (w : Nat → Nat) (B τ Δ : Nat)
    (hsupp : SupportedOn w (12 * B + 1)) (hS : 0 < natSum (12 * B + 1) w)
    (hhide : 2 ^ 40 * shiftMass w (12 * B + 1) τ ≤ natSum (12 * B + 1) w)
    (h1 : 4 * (6 * B + τ) < Δ) (h2 : Δ ≤ 771400770593) : τ = 0 := by
  have hl1 := (shiftMass_eq_l1_half_of_supported w (12 * B + 1) τ (12 * B + 1 + τ) hsupp (Nat.le_refl _)).2
  exact smudging_infeasible_tvd w B τ Δ (12 * B + 1 + τ) hsupp (Nat.le_refl _) hS
    (by rw [← hl1]; omega) h1 h2

/-- The point mass at `0`. -/
def pointMass (x : Nat) : Nat := if x = 0 then 1 else 0

theorem pointMass_supported : SupportedOn pointMass 1 := by
  intro x hx
  unfold pointMass
  have : x ≠ 0 := by omega
  simp [this]

/-- The hypotheses of `smudging_infeasible` hold at `τ = 0` (point mass, `B = 0`, `Δ = 1`). -/
example : smudging_infeasible pointMass 0 0 1 pointMass_supported (by decide) (by decide) (by decide) (by decide) = rfl :=
  rfl

/-- At `τ = 1` and `B = 1` (`L = 13`) the uniform weights on `[0, 13)` move exactly one unit of mass
    out of `13`, so the hiding hypothesis fails while the rounding hypotheses hold at `Δ = 100`. -/
example : shiftMass (fun x => if x < 13 then 1 else 0) 13 1 = 1 ∧
    natSum 13 (fun x => if x < 13 then 1 else 0) = 13 ∧
    ¬ 2 ^ 40 * shiftMass (fun x => if x < 13 then 1 else 0) 13 1 ≤ 13 ∧
    4 * (6 * 1 + 1) < 100 ∧ 100 ≤ 771400770593 := by
  decide

/-- With `τ = 1`, every flood law supported on `[0, 13)` with positive mass violates the hiding
    hypothesis at `Δ = 100`. -/
example (w : Nat → Nat) (hsupp : SupportedOn w 13) (hS : 0 < natSum 13 w) :
    ¬ 2 ^ 40 * shiftMass w 13 1 ≤ natSum 13 w :=
  fun h => absurd (smudging_infeasible w 1 1 100 hsupp hS h (by decide) (by decide)) (by decide)

theorem finCount_val_lt : ∀ (N t : Nat), t ≤ N → finCount N (fun i => decide (i.val < t)) = t
  | 0, t, h => by simp [finCount]; omega
  | n + 1, t, h => by
    simp only [finCount]
    by_cases ht : t ≤ n
    · have ih := finCount_val_lt n t ht
      have hn : ¬ n < t := by omega
      simp only [hn, decide_false]
      simpa using ih
    · have htn : t = n + 1 := by omega
      subst htn
      have hall : (fun i : Fin n => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val < n + 1))
          = (fun _ => true) := by
        funext i; simp [Nat.lt_succ_of_lt i.isLt]
      rw [hall, finCount_const_true]
      simp

/-- **Uniform shift.** Index `[-B, B]` by `x = i - B` for `i < 2 B + 1`. For a shift `t ≤ 2 B + 1`,
    exactly `t` of the `2 B + 1` points `x` have `x - t ∉ [-B, B]`: the statistical distance between the
    uniform distribution on `[-B, B]` and its shift by `t` is `t / (2 B + 1)`. -/
theorem uniform_shift_count (B t : Nat) (ht : t ≤ 2 * B + 1) :
    finCount (2 * B + 1) (fun i =>
      !decide (-(B : Int) ≤ ((i.val : Int) - B) - t ∧ ((i.val : Int) - B) - t ≤ B)) = t := by
  have hfun : (fun i : Fin (2 * B + 1) =>
      !decide (-(B : Int) ≤ ((i.val : Int) - B) - t ∧ ((i.val : Int) - B) - t ≤ B))
      = (fun i => decide (i.val < t)) := by
    funext i
    have hi := i.isLt
    rw [← decide_not]
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)
  rw [hfun]
  exact finCount_val_lt (2 * B + 1) t ht

/-- The count at `B = 2`, `t = 3`, evaluated. -/
example : finCount (2 * 2 + 1) (fun i =>
    !decide (-(2 : Int) ≤ ((i.val : Int) - 2) - 3 ∧ ((i.val : Int) - 2) - 3 ≤ 2)) = 3 := by decide

#counterexample_as fingerprint_residual_indep
#counterexample_as fingerprint_residual_same
#counterexample_as fingerprint_honest_accepts
#counterexample_as fingerprint_key_unique
#counterexample_as fingerprint_forgery_le_one
#counterexample_as fingerprint_tau_forgery
#counterexample_as fingerprint_tau_forgery_count
#counterexample_as rejects_fingerprint_known_key
#counterexample_as fingerprint_tau17_forgery_f229
#counterexample_as rejects_fingerprint_discriminates
#counterexample_as rejects_fingerprint_known_key_f229
#counterexample_as crt5_nonzero
#counterexample_as int_emod_prime_cancel
#counterexample_as finCount_same_residue_le
#counterexample_as fingerprint_forgery_mod_prime
#counterexample_as fingerprint_forgery_zq5
#counterexample_as zdigit_injective
#counterexample_as zdigit_zencode
#counterexample_as finCount_div_mod_mul
#counterexample_as finCount_tuple_le
#counterexample_as fingerprint_tau_forgery_zq5
#counterexample_as zq5_tau17_fraction
#counterexample_as fingerprint_tau17_forgery_zq5
#counterexample_as rejects_fingerprint_zq5_multiple
#counterexample_as roundQ_eq_fdiv
#counterexample_as flood_round_correct
#counterexample_as rejects_flood_out_of_bound
#counterexample_as postcheck_depends_on_noise
#counterexample_as known_auth_mac_sum
#counterexample_as known_auth_honest_accepts
#counterexample_as known_auth_forgery_residual
#counterexample_as known_auth_forgery_le_one
#counterexample_as known_auth_mac_only_residual
#counterexample_as known_auth_mac_only_rejected
#counterexample_as known_auth_forgery_fp61
#counterexample_as known_auth_mac_only_rejected_fp61
#counterexample_as rejects_known_auth_discriminates
#counterexample_as phase_wrap
#counterexample_as wrap_decode_window
#counterexample_as wrap_decode_window_covers_plan
#counterexample_as rejects_wrap_decode_without_gap
#counterexample_as p61_dvd_mul
#counterexample_as p61_int_emod_mul
#counterexample_as msg_component_check
#counterexample_as msg_components_sum
#counterexample_as rejects_msg_check_without_range
#counterexample_as shift_tv_lower
#counterexample_as shift_tv_lower_ceil
#counterexample_as smudging_infeasible
#counterexample_as finCount_val_lt
#counterexample_as uniform_shift_count

end ActiveFhe
end Hfhss
