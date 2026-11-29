import Lean
import Hfhss.AuthenticatedShares

/-!
# Active security of the 3-custodian matrix-LWE path (`ActiveFhe.lean`)

Models `crates/dark-fhe-active`. Three custodians, at most one malicious, abort on any failed check.
The ciphertext modulus is `Q5 = 251 * 241 * 239 * 233 * 229 = 771400770593`; the proof system works
modulo the prime `pd = 2^61 - 2^54 + 1 = 2287828610704211969`. Custodian `p` holds a ternary key share
`S_p`, and each of its two peers co-holds one additive component of it.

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
   accepts all columns (`fingerprint_tau_forgery_count`). `fingerprint_tau8_forgery_f229` instantiates
   `τ = 8` over `GF(229)`, the smallest prime factor of `Q5`: at most one of `229^8 > 2^62` tuples.
   A key that the publisher knows gives no bound (`tooth_fingerprint_known_key`).
3. **Reduction to a prime factor.** An error that is nonzero modulo `Q5` is nonzero modulo one of the
   five primes (`crt5_nonzero`); `q5_factorisation`, `tau8_exceeds_2_pow_62`.
4. **Ternary zero-check.** `x (x - 1) (x + 1) = 0` forces `x ∈ {-1, 0, 1}` over `Int`
   (`trit_of_zerocheck`) and over any field (`trit_of_zerocheck_field`); eight ternary digits give
   `|∑ 3^j t_j| ≤ 3280` (`digits8_bound`).
5. **Keygen well-formedness extractor.** For at most `2048` terms `a_d s_d` with
   `|a_d| ≤ 385700385296 = (Q5 - 1) / 2`, ternary `s_d` and `e`, `|z| ≤ 3280` and `0 ≤ P < Q5`, the
   congruence `∑ a_d s_d + e - Q5 z - P ≡ 0 (mod pd)` holds over the integers, hence
   `(∑ a_d s_d + e) mod Q5 = P` (`wf_extract_nowrap`). Without the range bound on `z` the conclusion
   fails (`tooth_wf_without_range`).
6. **Binding of the co-held components.** The components are fixed before the public matrix is drawn.
   If they differ from the committed key at position `j`, at most one value of the `j`-th coordinate
   of a row `a` gives `a · δ = c` (`coheld_binding_le_one`), and at most three give one of three
   targets (`coheld_binding_three_targets`).
7. **Flooding.** The client rounds with `roundQ Δ q x = (x + q) / Δ`, `Δ = 4 q`, where `/` on `Int`
   is `Int.ediv`; for `Δ > 0` this is the floor quotient (`roundQ_eq_fdiv`). The bias term of the
   implementation cancels and is left out. If `|e| + 6 B < q` and six flood terms have `|φ_i| ≤ B`,
   then `Δ m + e + ∑ φ_i` rounds to `m` (`flood_round_correct`). At `Δ = 1024`, `q = 256`, `B = 43`
   it rounds to `m - 1` (`tooth_flood_out_of_bound`).
8. **Checking after decryption leaks the noise** (`postcheck_depends_on_noise`): with `Δ = 1024`,
   `q = 256` and an injected deviation `767 = 3 q - 1`, the rounded value is `m` for noise `0` and
   `m + 1` for noise `1`, while the fingerprint residual of item 1 is the same in both executions.

The decryption phase of the Mode B pipeline (`crates/dark-pouw`) is built only from public values and
values that two custodians both know. There the MAC key is `Δ = Δ_0 + Δ_1 + Δ_2` over `Fp61` and
custodian `p` knows every `Δ_i` except `Δ_p`.

9. **Authenticating a pair-known value without communication.** If `i` and `j` know `v` and `k` is the
   third custodian, `i` takes `(v, (Δ_j + Δ_k) v)`, `j` takes `(0, Δ_i v)`, `k` takes zeros; the MAC
   shares sum to `Δ v` (`known_auth_mac_sum`, `known_auth_honest_accepts`). If `i` uses `v'` with MAC
   share `(Δ_j + Δ_k) v' + ε'`, the residual is `ε' + Δ_i (v - v')` (`known_auth_forgery_residual`),
   and for `v' ≠ v` at most one `Δ_i` accepts (`known_auth_forgery_le_one`,
   `known_auth_forgery_fp61`). If `j` shifts its MAC share by `ε' ≠ 0`, the residual is `ε'` and no key
   accepts (`known_auth_mac_only_residual`, `known_auth_mac_only_rejected`,
   `known_auth_mac_only_rejected_fp61`). `tooth_known_auth_discriminates` checks both outcomes over
   `Fp61`.
10. **Phase wrap.** `z = ((V - M01) mod Q5) - M12 - M20 + 2 Q5` is `P + w Q5` for the phase
    `P = (V - M01 - M12 - M20) mod Q5` and some `w ∈ {0, 1, 2}`, with `0 < z < 3 Q5` (`phase_wrap`).
11. **Decoding the wrap count.** With `y = floor((z + K) / 2^38) + c`, `K = 107374182400` and carry
    `c ∈ {0, 1}`, `y / 3 = w` for every phase `P < 442381631488` (`wrap_decode_window`). The message
    window `Q5 / 2 + 2 Δ` lies inside it (`wrap_decode_window_covers_plan`); just outside it the decoded
    count is wrong (`tooth_wrap_decode_without_gap`).
12. **Checking the message components.** `D (D - Q5) (D - 2 Q5) (D - 3 Q5) ≡ 0 (mod p61)` with
    `-2^42 < D < 2^43` forces `D ∈ {0, Q5, 2 Q5, 3 Q5}` (`msg_component_check`, from the primality of
    `p61` through `p61_dvd_mul`, `p61_int_emod_mul`). For `D = X01 + X12 + X20 - X` with components in
    `[0, Q5)` and `|X| < 2^41` the components sum to `X` modulo `Q5` (`msg_components_sum`). Without the
    range, `D = p61` passes (`tooth_msg_check_without_range`).
13. **Flooding cannot smudge inside `Q5`.** The uniform distribution on `[-B, B]` and its shift by
    `t ≤ 2 B + 1` differ on exactly `t` of the `2 B + 1` points (`uniform_shift_count`), so distance
    `2^-40` needs `2^40 τ ≤ B`; together with correct rounding, `4 (6 B + τ) < Δ ≤ Q5`, this forces
    `τ = 0` (`smudging_infeasible`).
-/

namespace Hfhss
namespace ActiveFhe

/-! ## 1–2, 6. Fingerprints over any finite field -/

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

/-- **Tooth: the key must be unknown to the publisher.** Knowing `ξ`, the publisher hits any target
    `c` of its choice by deviating in one coordinate with `ξ_0 ≠ 0`. -/
theorem tooth_fingerprint_known_key (k c : E) (ks : List E) (hk : k ≠ F.zero) :
    dot F [F.mul c (F.inv k)] (k :: ks) = c := by
  show F.add (F.mul (F.mul c (F.inv k)) k) F.zero = c
  rw [F.add_zero, F.mul_assoc, F.mul_comm (F.inv k) k, F.mul_inv_cancel k hk, F.mul_one]

/-- **Binding of a co-held component.** `δ` is the difference between the co-held components and the
    committed key, fixed before the row `a` is drawn. If `δ_j ≠ 0`, at most one value of `a_j` gives
    `a · δ = c`. -/
theorem coheld_binding_le_one (a δ : List E) (j : Nat) (c : E)
    (hδ : δ.getD j F.zero ≠ F.zero) (hj : j < a.length) :
    finCount F.card (fun x => dot F (a.set j (F.ofFin x)) δ == c) ≤ 1 := by
  have hfun : (fun x : Fin F.card => dot F (a.set j (F.ofFin x)) δ == c)
      = (fun x => dot F δ (a.set j (F.ofFin x)) == c) := by
    funext x; rw [dot_comm]
  rw [hfun]
  exact fingerprint_forgery_le_one F δ a j c hδ hj

/-- **Binding with three targets** (the error term of the public key is ternary, so the targets are
    `c - 1`, `c`, `c + 1`): at most three values of `a_j` hit one of them. -/
theorem coheld_binding_three_targets (a δ : List E) (j : Nat) (c₁ c₂ c₃ : E)
    (hδ : δ.getD j F.zero ≠ F.zero) (hj : j < a.length) :
    finCount F.card (fun x =>
      dot F (a.set j (F.ofFin x)) δ == c₁ || dot F (a.set j (F.ofFin x)) δ == c₂
        || dot F (a.set j (F.ofFin x)) δ == c₃) ≤ 3 := by
  have h1 := coheld_binding_le_one F a δ j c₁ hδ hj
  have h2 := coheld_binding_le_one F a δ j c₂ hδ hj
  have h3 := coheld_binding_le_one F a δ j c₃ hδ hj
  have h12 := finCount_or_le F.card (fun x => dot F (a.set j (F.ofFin x)) δ == c₁)
    (fun x => dot F (a.set j (F.ofFin x)) δ == c₂)
  have h123 := finCount_or_le F.card
    (fun x => dot F (a.set j (F.ofFin x)) δ == c₁ || dot F (a.set j (F.ofFin x)) δ == c₂)
    (fun x => dot F (a.set j (F.ofFin x)) δ == c₃)
  omega

/-- **Ternary zero-check over a field.** -/
theorem trit_of_zerocheck_field (x : E)
    (h : F.mul x (F.mul (F.sub x F.one) (F.add x F.one)) = F.zero) :
    x = F.neg F.one ∨ x = F.zero ∨ x = F.one := by
  by_cases h0 : x = F.zero
  · exact Or.inr (Or.inl h0)
  by_cases h1 : F.sub x F.one = F.zero
  · exact Or.inr (Or.inr (F.eq_of_sub_eq_zero h1))
  by_cases h2 : F.add x F.one = F.zero
  · left
    have h3 : F.add (F.add x F.one) (F.neg F.one) = F.add F.zero (F.neg F.one) := by rw [h2]
    rwa [F.add_assoc, F.add_neg, F.add_zero, F.zero_add] at h3
  · exact absurd h (F.mul_ne_zero h0 (F.mul_ne_zero h1 h2))

end Field

/-! ## `GF(229)`: the smallest prime factor of `Q5` -/

/-- `GF(229)`. -/
def f229 : FinFieldSpec (Fin 229) :=
  mkPrimeFieldSpec 229 (by decide)
    (fun a h0 hlt => (by decide +kernel : ∀ a, a < 229 → 0 < a → Nat.gcd a 229 = 1) a hlt h0)

theorem f229_card : f229.card = 229 := rfl

theorem tau8_exceeds_2_pow_62 : 2 ^ 62 < 229 ^ 8 := by decide

/-- **Eight key columns over `GF(229)`**: at most one of the `229^8 > 2^62` tuples of `j`-th key
    coordinates makes all eight columns accept a deviation with `e_j ≠ 0`. -/
theorem fingerprint_tau8_forgery_f229 (e : List (Fin 229)) (ξ : Fin 8 → List (Fin 229))
    (c : Fin 8 → Fin 229) (j : Nat) (he : e.getD j f229.zero ≠ f229.zero)
    (hj : ∀ k, j < (ξ k).length) :
    finCount (f229.card ^ 8) (fun idx =>
      allFinBool 8 (fun k => dot f229 e ((ξ k).set j (decodeVecE f229 8 idx k)) == c k)) ≤ 1 ∧
    2 ^ 62 < f229.card ^ 8 :=
  ⟨fingerprint_tau_forgery_count f229 8 e ξ c j he hj, tau8_exceeds_2_pow_62⟩

/-- **Tooth over `GF(229)`**: the check discriminates. For the deviation `e = [1]` and target `5`, the key
    `5` accepts and the key `6` does not. -/
theorem tooth_fingerprint_discriminates :
    dot f229 [1] [5] = 5 ∧ dot f229 [1] [6] ≠ 5 := by
  decide

/-! ## 3. Reduction to a prime factor of `Q5` -/

theorem q5_factorisation : 771400770593 = 251 * 241 * 239 * 233 * 229 := by decide

theorem h5_eq : 385700385296 = (771400770593 - 1) / 2 := by decide

theorem pd_eq : 2287828610704211969 = 2 ^ 61 - 2 ^ 54 + 1 := by decide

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

/-! ## 4. Ternary zero-check and the quotient digits -/

/-- **Ternary zero-check over the integers.** -/
theorem trit_of_zerocheck (x : Int) (h : x * (x - 1) * (x + 1) = 0) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1
  · rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (by omega)

/-- Eight ternary digits bound the quotient: `|∑_{j<8} 3^j t_j| ≤ (3^8 - 1) / 2 = 3280`. -/
theorem digits8_bound (t0 t1 t2 t3 t4 t5 t6 t7 : Int)
    (h0 : t0 = -1 ∨ t0 = 0 ∨ t0 = 1) (h1 : t1 = -1 ∨ t1 = 0 ∨ t1 = 1)
    (h2 : t2 = -1 ∨ t2 = 0 ∨ t2 = 1) (h3 : t3 = -1 ∨ t3 = 0 ∨ t3 = 1)
    (h4 : t4 = -1 ∨ t4 = 0 ∨ t4 = 1) (h5 : t5 = -1 ∨ t5 = 0 ∨ t5 = 1)
    (h6 : t6 = -1 ∨ t6 = 0 ∨ t6 = 1) (h7 : t7 = -1 ∨ t7 = 0 ∨ t7 = 1) :
    (t0 + 3 * t1 + 9 * t2 + 27 * t3 + 81 * t4 + 243 * t5 + 729 * t6 + 2187 * t7).natAbs ≤ 3280 := by
  have b0 : -1 ≤ t0 ∧ t0 ≤ 1 := by omega
  have b1 : -1 ≤ t1 ∧ t1 ≤ 1 := by omega
  have b2 : -1 ≤ t2 ∧ t2 ≤ 1 := by omega
  have b3 : -1 ≤ t3 ∧ t3 ≤ 1 := by omega
  have b4 : -1 ≤ t4 ∧ t4 ≤ 1 := by omega
  have b5 : -1 ≤ t5 ∧ t5 ≤ 1 := by omega
  have b6 : -1 ≤ t6 ∧ t6 ≤ 1 := by omega
  have b7 : -1 ≤ t7 ∧ t7 ≤ 1 := by omega
  clear h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-! ## 5. Keygen well-formedness: the congruence modulo `pd` holds over the integers -/

/-- Integer inner product of two lists (truncated to the shorter one). -/
def dotInt : List Int → List Int → Int
  | a :: as, s :: ss => a * s + dotInt as ss
  | _, _ => 0

/-- `|∑ a_d s_d| ≤ n H` for `|a_d| ≤ H` and ternary `s_d`. -/
theorem dotInt_natAbs_le (H : Nat) : ∀ (as ss : List Int),
    (∀ a ∈ as, a.natAbs ≤ H) → (∀ s ∈ ss, s = -1 ∨ s = 0 ∨ s = 1) →
    (dotInt as ss).natAbs ≤ as.length * H
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | a :: as, s :: ss, ha, hs => by
    have ih := dotInt_natAbs_le H as ss (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have ha0 := ha a List.mem_cons_self
    have hs0 := hs s List.mem_cons_self
    have hlen : (a :: as).length * H = as.length * H + H := by
      rw [List.length_cons, Nat.succ_mul]
    rw [hlen]
    show (a * s + dotInt as ss).natAbs ≤ as.length * H + H
    rcases hs0 with h | h | h <;> subst h <;> omega

/-- **Extractor statement.** With the committed values in range, the congruence modulo `pd` is an
    equation over the integers, so the published `P` is the reduction of `∑ a_d s_d + e` modulo `Q5`.
    The magnitude of the left-hand side is at most
    `2048 * 385700385296 + 1 + 3280 * Q5 + Q5 = 3320880317401842 < pd`. -/
theorem wf_extract_nowrap (as ss : List Int) (e z P : Int)
    (hlen : as.length = ss.length) (hn : as.length ≤ 2048)
    (ha : ∀ a ∈ as, a.natAbs ≤ 385700385296) (hs : ∀ s ∈ ss, s = -1 ∨ s = 0 ∨ s = 1)
    (he : e = -1 ∨ e = 0 ∨ e = 1) (hz : z.natAbs ≤ 3280)
    (hP0 : 0 ≤ P) (hP : P < 771400770593)
    (hcong : (dotInt as ss + e - 771400770593 * z - P) % 2287828610704211969 = 0) :
    dotInt as ss + e = P + 771400770593 * z ∧ (dotInt as ss + e) % 771400770593 = P := by
  have _ := hlen
  have hb := dotInt_natAbs_le 385700385296 as ss ha hs
  have hb2 : as.length * 385700385296 ≤ 2048 * 385700385296 := Nat.mul_le_mul_right _ hn
  have heq : dotInt as ss + e = P + 771400770593 * z := by omega
  refine ⟨heq, ?_⟩
  rw [heq]
  omega

/-- **Tooth: the range bound on `z` is load-bearing.** With `a = s = 1`, `e = 0`, `P = 0` and the
    out-of-range quotient `z = Q5⁻¹ mod pd`, the congruence modulo `pd` holds and
    `(a s + e) mod Q5 = 1 ≠ P`. -/
theorem tooth_wf_without_range :
    (dotInt [1] [1] + 0 - 771400770593 * 873031392836913235 - 0) % 2287828610704211969 = 0 ∧
    (dotInt [1] [1] + 0) % 771400770593 ≠ 0 ∧
    ¬ (873031392836913235 : Int).natAbs ≤ 3280 := by
  decide

/-! ## 7–8. Flooding and rounding -/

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

/-- **Tooth: the flood bound is tight.** At `Δ = 1024`, `q = 256`, `e = 0` the hypothesis allows
    `B ≤ 42`. With `B = 43` and all six flood terms equal to `-43`, the value rounds to `m - 1`. -/
theorem tooth_flood_out_of_bound (m : Int) :
    roundQ 1024 256 (1024 * m + 0 + (-43 + -43 + -43 + -43 + -43 + -43)) = m - 1 ∧
    ((-43 : Int).natAbs : Int) ≤ 43 ∧
    ((0 : Int).natAbs : Int) + 6 * 42 < 256 ∧
    ¬ ((0 : Int).natAbs : Int) + 6 * 43 < 256 := by
  unfold roundQ
  omega

/-- **Tooth: a check on the decrypted value depends on the secret noise.** At `Δ = 1024`, `q = 256`
    with injected deviation `767 = 3 q - 1`, noise `0` rounds to `m` and noise `1` rounds to `m + 1`. A
    verifier that inspects the decrypted value therefore accepts or rejects depending on the noise,
    whereas the residual of `fingerprint_residual_indep` is the same in both executions. -/
theorem postcheck_depends_on_noise (m : Int) :
    roundQ 1024 256 (1024 * m + 0 + 767) = m ∧ roundQ 1024 256 (1024 * m + 1 + 767) = m + 1 := by
  unfold roundQ
  omega

/-! ## 9. Authentication of a value two custodians both know -/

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

/-- **Tooth over `Fp61`**: with `Δ_j = Δ_k = 0`, `v = 0`, `v' = 1`, `ε' = 5`, the key part `Δ_i = 5`
    is the forgery and `Δ_i = 0` is rejected. -/
theorem tooth_known_auth_discriminates :
    knownAuthResidual fp61Field 5 0 0 1 fp61Field.zero (fp61Field.add (fp61Field.mul (fp61Field.add 0 0) 1) 5)
      (fp61Field.mul 5 0) = fp61Field.zero ∧
    knownAuthResidual fp61Field 0 0 0 1 fp61Field.zero (fp61Field.add (fp61Field.mul (fp61Field.add 0 0) 1) 5)
      (fp61Field.mul 0 0) ≠ fp61Field.zero := by
  decide

example : (1 : Fp61) ≠ 0 ∧ (5 : Fp61) ≠ fp61Field.zero := by decide

/-! ## 10. The phase from pair-known residues -/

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

/-! ## 11. Decoding the wrap count -/

/-- `y = floor((z + K) / 2^38) + c` with `K = 107374182400` and truncation carry `c`. -/
def wrapY (z c : Nat) : Nat := (z + 107374182400) / 2 ^ 38 + c

/-- **Wrap decoding.** In the window `P < 442381631488 = 2^39 - K`, for `w ≤ 2` and `c ≤ 1`,
    `3 w ≤ y ≤ 3 w + 2`, hence `y / 3 = w`. -/
theorem wrap_decode_window (P w c : Nat) (hP : P < 442381631488) (hw : w ≤ 2) (hc : c ≤ 1) :
    3 * w ≤ wrapY (P + w * 771400770593) c ∧ wrapY (P + w * 771400770593) c ≤ 3 * w + 2 ∧
    wrapY (P + w * 771400770593) c / 3 = w := by
  unfold wrapY
  omega

/-- The message window `P < Q5 / 2 + 2 Δ` with `Δ = 2^16` lies inside the decoding window. -/
theorem wrap_decode_window_covers_plan : 385700385296 + 2 * 2 ^ 16 < 442381631488 := by decide

/-- **Tooth: the window is load-bearing.** At `P = 442381631488 < Q5`, `w = 0` and `c = 1` the decoded
    count is `1`. -/
theorem tooth_wrap_decode_without_gap :
    442381631488 ≤ 442381631488 ∧ 442381631488 < 771400770593 ∧
    wrapY (442381631488 + 0 * 771400770593) 1 / 3 ≠ 0 := by
  decide

/-! ## 12. Checking the pair-known message components -/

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

/-- **Tooth: the range is load-bearing.** `D = p61` satisfies the congruence and is outside the set. -/
theorem tooth_msg_check_without_range :
    ((2287828610704211969 : Int) * (2287828610704211969 - 771400770593)
      * (2287828610704211969 - 2 * 771400770593) * (2287828610704211969 - 3 * 771400770593))
      % 2287828610704211969 = 0 ∧
    ¬ ((2287828610704211969 : Int) = 0 ∨ (2287828610704211969 : Int) = 771400770593 ∨
      (2287828610704211969 : Int) = 2 * 771400770593 ∨ (2287828610704211969 : Int) = 3 * 771400770593) := by
  decide

/-! ## 13. Noise flooding cannot smudge inside `Q5` -/

/-- **Smudging is infeasible.** Correct rounding needs `4 (6 B + τ) < Δ ≤ Q5` (six flood terms of
    magnitude `B` and noise of magnitude `τ`, as in `flood_round_correct` with `q = Δ / 4`), and
    statistical distance `≤ 2^-40` between the flooded noise and the flood alone needs
    `2^40 τ ≤ B` (`uniform_shift_count`). Both hold only for `τ = 0`. -/
theorem smudging_infeasible (B τ Δ : Nat) (h1 : 4 * (6 * B + τ) < Δ) (h2 : Δ ≤ 771400770593)
    (h3 : 2 ^ 40 * τ ≤ B) : τ = 0 := by
  omega

example : smudging_infeasible 0 0 1 (by decide) (by decide) (by decide) = rfl := rfl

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

#tooth_as fingerprint_residual_indep
#tooth_as fingerprint_residual_same
#tooth_as fingerprint_honest_accepts
#tooth_as fingerprint_key_unique
#tooth_as fingerprint_forgery_le_one
#tooth_as fingerprint_tau_forgery
#tooth_as fingerprint_tau_forgery_count
#tooth_as tooth_fingerprint_known_key
#tooth_as coheld_binding_le_one
#tooth_as coheld_binding_three_targets
#tooth_as trit_of_zerocheck_field
#tooth_as fingerprint_tau8_forgery_f229
#tooth_as tooth_fingerprint_discriminates
#tooth_as crt5_nonzero
#tooth_as trit_of_zerocheck
#tooth_as digits8_bound
#tooth_as wf_extract_nowrap
#tooth_as tooth_wf_without_range
#tooth_as roundQ_eq_fdiv
#tooth_as flood_round_correct
#tooth_as tooth_flood_out_of_bound
#tooth_as postcheck_depends_on_noise
#tooth_as known_auth_mac_sum
#tooth_as known_auth_honest_accepts
#tooth_as known_auth_forgery_residual
#tooth_as known_auth_forgery_le_one
#tooth_as known_auth_mac_only_residual
#tooth_as known_auth_mac_only_rejected
#tooth_as known_auth_forgery_fp61
#tooth_as known_auth_mac_only_rejected_fp61
#tooth_as tooth_known_auth_discriminates
#tooth_as phase_wrap
#tooth_as wrap_decode_window
#tooth_as wrap_decode_window_covers_plan
#tooth_as tooth_wrap_decode_without_gap
#tooth_as p61_dvd_mul
#tooth_as p61_int_emod_mul
#tooth_as msg_component_check
#tooth_as msg_components_sum
#tooth_as tooth_msg_check_without_range
#tooth_as smudging_infeasible
#tooth_as finCount_val_lt
#tooth_as uniform_shift_count

end ActiveFhe
end Hfhss
