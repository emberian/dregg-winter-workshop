/-
# `Dsig.Piop.PointerLinkSound` — the lookup link of `PointerLinkCo`, and the coin order it needs

## The lookup link (sections 2–4)

After the index sum-check, the identity the protocol needs is

  `Σ_j access(j) M(j) = rv`,  `access(j) = Σ_{k,u,p} eq(τ_k, u) μ_{k,p} en_{k,p}(u) [σ_{k,p}(u) = j]`,
  `rv = Σ_{k,u,p} eq(τ_k, u) μ_{k,p} en_{k,p}(u) V_{k,p}(u)`.

The coordinates are compressed as the Rust does (`compress`): a 64-bit word `x` becomes
`x_τ = Σ_b eq(τ_b, b) x_b`, the extension of its bit table at the 6-variable point `τ_b`, and a
tuple of words `(x_c)_c` becomes `Σ_c γ_c x_{c,τ}`. The arena port `(val, addr)` against the entry
`(T[j], j)` is the instance with two words and `γ = (1, γ)`; the sponge target (12 columns, no
index) is the instance with 12 words; `coord` takes any list.

* `index_sum_sub_rv`: with every pointer below `2^w`, `Σ_j access(j) M(j) - rv` is
  `Σ_{(k,p)} μ_{k,p} Σ_u eq(τ_k, u) en_{k,p}(u) (M(σ_{k,p}(u)) - V_{k,p}(u))`.
* `lookup_link_rejects`: if some enabled port of some row reads a tuple different from the entry
  its pointer selects, that sum is zero on at most a `(6 + C + m_k + P) / |S|` fraction of the
  coins `(τ_b, γ, τ_1 … τ_K, μ)`. With `pointer_product` (`PointerLinkBatch`) one-hot pointers
  make the row side's `Π_i ẽ_i(r_i)` equal to `eq(r, σ)`, so `access~` is the extension of
  `access`; `batched_onehot_rejects` handles pointers that are not one-hot.

## The coin order (sections 1 and 2)

`PointerLinkCo` draws `λ` and `λ2` after every host's shares (`draw_row_coins`, transcript label
`v4`, since 2026-12-09): the order `lambda_separation` (section 2) assumes. Section 1 records why
the order before it was wrong. Then, `PointerLinkCo::bind` drew `λ` and `λ2` with the other
coefficients, **before** the prover sent `rv` and the index sum-check ran. Nothing then bound `access~(r)` but the row equation
`access_k + λ2 rv_k = A_k(r) + λ2 R_k (+ the λ terms, equal on both sides for one-hot pointers)`,
and `λ2` is already known. `rust_order_attack` is a complete cheating strategy: for a lookup
that is false (`R ≠ L`), with `S = Σ_j M(j)` and `1 + λ2 S ≠ 0`, the prover sends

  `rv' = (L + λ2 R S) / (1 + λ2 S)`, `Δ = λ2 (R - rv')`,

runs the index sum-check **honestly** on the shifted table `access + Δ` (whose hypercube sum is
exactly `rv'`), sends `access' = access~(r) + Δ` and the shares `(access', rv')`, and runs the row
side honestly. Every check passes at every `r`. When `S = 0` (for instance, any target whose words
XOR to zero, with `w ≥ 2`) the shift needs no division and the attack works for every `λ2`
(`rust_order_attack_sum_zero`, and the `GF(2)` instance `attack_instance`).

`lambda_separation` is the fix's step: if `λ, λ2` are drawn after the shares are absorbed, the row
equation forces `access_k = A_k(r)`, `rv_k = R_k` and a zero mirror term except on `2/|S|` of the
`(λ, λ2)`, after which the index sum-check is an ordinary sum-check of `Σ_j A(j) M(j) = R`.
-/
import Dsig.Piop.PointerLinkBatch

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The coin order before 2026-12-09 (`λ, λ2` drawn at bind) admitted a forged lookup -/

section Attack

theorem sub_add_cancel' {R : Type} [LawfulCommRing R] (a b : R) : sub (add a b) b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem pl_sumTo_add {R : Type} [LawfulCommRing R] (f g : Nat → R) : ∀ n,
    sumTo (fun x => add (f x) (g x)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero _).symm
  | n + 1 => by
    show add (sumTo (fun x => add (f x) (g x)) n) (add (f n) (g n))
      = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [pl_sumTo_add f g n, add_add_add_comm]

theorem pl_sumTo_mul_left {R : Type} [LawfulCommRing R] (c : R) (f : Nat → R) : ∀ n,
    sumTo (fun x => mul c (f x)) n = mul c (sumTo f n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo (fun x => mul c (f x)) n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [pl_sumTo_mul_left c f n, left_distrib]

/-- The hypercube sum of the shifted table `(access + Δ) · M` is `L + Δ S`. -/
theorem shifted_sum {R : Type} [LawfulCommRing R] (acc M : Nat → R) (Δ : R) (N : Nat) :
    sumTo (fun j => mul (add (acc j) Δ) (M j)) N
      = add (sumTo (fun j => mul (acc j) (M j)) N) (mul Δ (sumTo M N)) := by
  rw [← pl_sumTo_mul_left, ← pl_sumTo_add]
  exact sumTo_congr N (fun j _ => right_distrib _ _ _)

/-- **The attack, `S = 0`.** If the entries' compressions sum to zero, for **every** `λ2`: the
prover claims `rv' = L` (the true index sum), proves it with the honest sum-check of the table
`access + Δ`, `Δ = λ2 (R - L)`, and the row equation holds with the honest row values although
the true `rv` is `R`. The three conclusions are: the shifted table sums to the claimed `rv'`;
its extension at any `r` is `access~(r) + Δ` (the value the prover sends as `access`); and the
row-side target `access' + λ2 rv' + λ oh` equals the honest row sum `access~(r) + λ2 R + λ oh`. -/
theorem rust_order_attack_sum_zero {R : Type} [LawfulCommRing R] (acc M : Nat → R) (w : Nat)
    (hS : sumTo M (2 ^ w) = zero) (Rtrue lam lam2 oh : R) :
    let L := sumTo (fun j => mul (acc j) (M j)) (2 ^ w)
    let Δ := mul lam2 (sub Rtrue L)
    sumTo (fun j => mul (add (acc j) Δ) (M j)) (2 ^ w) = L ∧
    (∀ r : List R, mle (fun j => add (acc j) Δ) r = add (mle acc r) Δ) ∧
    (∀ r : List R, add (add (add (mle acc r) Δ) (mul lam2 L)) (mul lam oh)
      = add (add (mle acc r) (mul lam2 Rtrue)) (mul lam oh)) := by
  intro L Δ
  refine ⟨?_, fun r => ?_, fun r => ?_⟩
  · rw [shifted_sum, hS, LawfulCommRing.mul_zero, add_zero]
  · rw [mle_add, mle_const]
  · congr 1
    rw [add_assoc]
    congr 1
    show add (mul lam2 (sub Rtrue L)) (mul lam2 L) = mul lam2 Rtrue
    rw [← left_distrib, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-- **The attack, general `S`.** Over a field, for every `λ2` with `1 + λ2 S ≠ 0` (all but at most
one value when `S ≠ 0`, every value when `S = 0`): with `rv' = (L + λ2 R S) / (1 + λ2 S)` and
`Δ = λ2 (R - rv')`, the shifted table sums to `rv'`, its extension at every `r` is
`access~(r) + Δ`, and the row target `access' + λ2 rv' + λ oh` equals the honest row sum
`access~(r) + λ2 R + λ oh`. Nothing here asks `R = L`. -/
theorem rust_order_attack {R : Type} [LawfulField R] (acc M : Nat → R) (w : Nat)
    (Rtrue lam lam2 oh : R) (hD : add one (mul lam2 (sumTo M (2 ^ w))) ≠ zero) :
    let S := sumTo M (2 ^ w)
    let L := sumTo (fun j => mul (acc j) (M j)) (2 ^ w)
    let rv' := mul (add L (mul (mul lam2 S) Rtrue)) (LawfulField.inv (add one (mul lam2 S)))
    let Δ := mul lam2 (sub Rtrue rv')
    sumTo (fun j => mul (add (acc j) Δ) (M j)) (2 ^ w) = rv' ∧
    (∀ r : List R, mle (fun j => add (acc j) Δ) r = add (mle acc r) Δ) ∧
    (∀ r : List R, add (add (add (mle acc r) Δ) (mul lam2 rv')) (mul lam oh)
      = add (add (mle acc r) (mul lam2 Rtrue)) (mul lam oh)) := by
  intro S L rv' Δ
  have hrv : add rv' (mul rv' (mul lam2 S)) = add L (mul (mul lam2 S) Rtrue) := by
    have h1 : mul rv' (add one (mul lam2 S)) = add L (mul (mul lam2 S) Rtrue) := by
      show mul (mul _ (LawfulField.inv (add one (mul lam2 S)))) (add one (mul lam2 S)) = _
      rw [mul_assoc, mul_comm (LawfulField.inv _), LawfulField.mul_inv_cancel _ hD, mul_one]
    rw [left_distrib, mul_one] at h1
    exact h1
  refine ⟨?_, fun r => ?_, fun r => ?_⟩
  · rw [shifted_sum]
    show add L (mul (mul lam2 (sub Rtrue rv')) S) = rv'
    rw [mul_assoc, mul_comm (sub Rtrue rv') S, ← mul_assoc, mul_sub]
    -- `L + (K R - K rv') = (L + K R) - K rv' = (rv' + rv' K) - K rv' = rv'`
    rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg, ← hrv, mul_comm rv' (mul lam2 S),
      sub_add_cancel']
  · rw [mle_add, mle_const]
  · congr 1
    rw [add_assoc]
    congr 1
    show add (mul lam2 (sub Rtrue rv')) (mul lam2 rv') = mul lam2 Rtrue
    rw [← left_distrib, sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

/-! A concrete forged lookup over `GF(2)`, width 1: the pointer is one-hot at entry 0 with
weight 1, so `access = (1, 0)`; the compressed entries are `M = (1, 1)` (so `S = 0`), and the port
claims the compressed coordinate `R = 0 ≠ 1 = M(0)`. For both values of `λ2` and at every point
the verifier's equations hold. -/

section Instance

attribute [local instance] boolRing

def attackAcc : Nat → Bool := ind 0
def attackM : Nat → Bool := fun _ => true

theorem attack_lookup_false :
    sumTo (fun j => mul (attackAcc j) (attackM j)) (2 ^ 1) ≠ (false : Bool) := by decide

theorem attack_instance (lam lam2 oh : Bool) :
    let L := sumTo (fun j => mul (attackAcc j) (attackM j)) (2 ^ 1)
    let Δ := mul lam2 (sub false L)
    sumTo (fun j => mul (add (attackAcc j) Δ) (attackM j)) (2 ^ 1) = L ∧
    (∀ r : List Bool, mle (fun j => add (attackAcc j) Δ) r = add (mle attackAcc r) Δ) ∧
    (∀ r : List Bool, add (add (add (mle attackAcc r) Δ) (mul lam2 L)) (mul lam oh)
      = add (add (mle attackAcc r) (mul lam2 false)) (mul lam oh)) :=
  rust_order_attack_sum_zero attackAcc attackM 1 (by decide) false lam lam2 oh

end Instance

end Attack

/-! ## 2. The fix: `λ, λ2` after the shares -/

section Separation

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

local instance addAssoc : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance addComm : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩

/-- The row equation as a function of `(λ, λ2)`:
`(A + λ2 R + λ O) - (access + λ2 rv)`, where `O` is the true mirror sum. -/
def rowGap (A Rt O acc rv : R) : List R → R
  | l :: l2 :: _ => sub (add (add A (mul l2 Rt)) (mul l O)) (add acc (mul l2 rv))
  | _ => zero

omit [DecidableEq R] in
theorem polyDeg_affine (c0 c1 : R) : PolyDeg (fun r => add c0 (mul r c1)) 1 :=
  polyDeg_add (polyDeg_const c0 1) (polyDeg_mul (d := 1) (e := 0) polyDeg_id (polyDeg_const c1 0))

/-- **Separation by `λ, λ2`.** If the shares are wrong (`access ≠ A` or `rv ≠ R`) or the mirror
sum `O` is nonzero, the row equation holds on at most `2 |S|` of the `|S|^2` pairs `(λ, λ2)`. -/
theorem lambda_separation (S : List R) (hS : S.Nodup) (A Rt O acc rv : R)
    (hbad : acc ≠ A ∨ rv ≠ Rt ∨ O ≠ zero) :
    ((tuples S 2).filter (fun l => decide (rowGap A Rt O acc rv l = zero))).length * S.length
      ≤ 2 * S.length ^ 2 := by
  have hdeg : ∀ pref suf : List R,
      PolyDeg (fun r => rowGap A Rt O acc rv (pref ++ r :: suf)) ((fun _ => 1) pref.length) := by
    intro pref suf
    match pref, suf with
    | [], [] => exact polyDeg_const zero 1
    | [], l2 :: _ =>
      refine polyDeg_congr (fun r => ?_) (polyDeg_affine
        (sub (add A (mul l2 Rt)) (add acc (mul l2 rv))) O)
      show _ = sub (add (add A (mul l2 Rt)) (mul r O)) (add acc (mul l2 rv))
      rw [sub_eq_add_neg, sub_eq_add_neg]
      ac_rfl
    | [l], _ =>
      refine polyDeg_congr (fun r => ?_) (polyDeg_affine (sub (add A (mul l O)) acc)
        (sub Rt rv))
      show _ = sub (add (add A (mul r Rt)) (mul l O)) (add acc (mul r rv))
      rw [mul_sub]
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
    | _ :: _ :: _, _ => exact polyDeg_const _ 1
  have hwit : ∃ c ∈ tuples [zero, one] 2, rowGap A Rt O acc rv c ≠ zero := by
    have h01 : ∀ x y : R, sub x y = zero → x = y := fun x y h => eq_of_sub_eq_zero h
    by_cases hA : acc = A
    · rcases hbad with h | h | h
      · exact absurd hA h
      · refine ⟨[zero, one], by simp [tuples], fun h0 => h ?_⟩
        have := h01 _ _ h0
        rw [LawfulCommRing.zero_mul, add_zero, one_mul, one_mul, hA] at this
        exact (add_left_cancel this).symm
      · refine ⟨[one, zero], by simp [tuples], fun h0 => h ?_⟩
        have := h01 _ _ h0
        rw [LawfulCommRing.zero_mul, add_zero, LawfulCommRing.zero_mul, add_zero, one_mul, hA]
          at this
        exact (add_left_cancel (this.trans (add_zero A).symm))
    · refine ⟨[zero, zero], by simp [tuples], fun h0 => hA ?_⟩
      have := h01 _ _ h0
      rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, add_zero,
        add_zero, add_zero] at this
      exact this.symm
  have h := grid_zero_count S [zero, one] hS (rowGap A Rt O acc rv) 2 (fun _ => 1) hdeg hwit
  rwa [degSum_const _ 1 2 0 (fun _ _ => rfl)] at h

end Separation

/-! ## 3. Compressions and the port defect -/

section Compress

variable {R : Type} [LawfulIntegralDomain R]

/-- The bit table of a 64-bit word. -/
def wordBits (x : Nat) : Nat → R := fun b => bitVal (x.testBit b)

/-- `x_τ = Σ_b eq(τ_b, b) x_b`, at the 6-variable point `τ_b`. -/
def compress (τb : List R) (x : Nat) : R := mle (wordBits x) τb

/-- `Σ_c γ_c x_{c,τ}`. -/
def coord (τb γ : List R) (ws : List Nat) : R := linComb zero (ws.map (compress τb)) γ

/-- The defect of a port reading the tuple `p` against the entry tuple `e`. -/
def portDefect (τb γ : List R) (e p : List Nat) : R := sub (coord τb γ e) (coord τb γ p)

theorem portDefect_eq (τb γ : List R) (e p : List Nat) (hl : e.length = p.length) :
    portDefect τb γ e p
      = linComb zero (List.zipWith sub (e.map (compress τb)) (p.map (compress τb))) γ := by
  unfold portDefect coord
  rw [linComb_eq_dot, linComb_eq_dot, linComb_eq_dot, zero_add, zero_add, zero_add,
    dotList_sub _ _ _ (by simp [hl])]

end Compress

section PortRejects

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem getD_lt {α : Type} (l : List α) (d : α) {c : Nat} (h : c < l.length) : l.getD c d = l[c] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

omit [DecidableEq R] in
theorem wordBits_differ {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hne : x ≠ y) :
    ∃ b, b < 2 ^ 6 ∧ sub (wordBits x b : R) (wordBits y b) ≠ zero := by
  have : ∃ b, x.testBit b ≠ y.testBit b := by
    apply Classical.byContradiction
    intro h
    exact hne (Nat.eq_of_testBit_eq (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)))
  obtain ⟨b, hb⟩ := this
  have hb64 : b < 64 := by
    apply Classical.byContradiction
    intro hge
    apply hb
    have h1 : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  refine ⟨b, by simpa using hb64, fun h0 => ?_⟩
  have := eq_of_sub_eq_zero h0
  unfold wordBits bitVal at this
  cases hxb : x.testBit b <;> cases hyb : y.testBit b <;> rw [hxb, hyb] at this hb
  · exact hb rfl
  · exact LawfulIntegralDomain.zero_ne_one (by simpa using this)
  · exact LawfulIntegralDomain.zero_ne_one (by simpa using this.symm)
  · exact hb rfl

/-- **The compression separates tuples.** If the port's tuple `p` differs from the entry's `e`
(same length `C`, 64-bit words), the compressed defect vanishes on at most
`(6 + C) · |S|^(5 + C)` of the coins `(τ_b, γ) ∈ S^(6 + C)`. -/
theorem port_defect_rejects (S : List R) (hS : S.Nodup) (e p : List Nat) (hl : e.length = p.length)
    (he : ∀ x ∈ e, x < 2 ^ 64) (hp : ∀ x ∈ p, x < 2 ^ 64) (hne : e ≠ p) :
    ((tuples S (6 + p.length)).filter
        (fun z => decide (portDefect (z.take 6) (z.drop 6) e p = zero))).length * S.length
      ≤ (6 + p.length) * S.length ^ (6 + p.length) := by
  obtain ⟨c, hc, hcne⟩ : ∃ c, c < p.length ∧ e.getD c 0 ≠ p.getD c 0 := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply List.ext_getElem hl
    intro i h1 h2
    have := Classical.byContradiction (fun hi => h ⟨i, h2, hi⟩)
    rwa [getD_lt _ _ h1, getD_lt _ _ h2] at this
  have hec : e.getD c 0 < 2 ^ 64 := he _ (by
    rw [getD_lt _ _ (show c < e.length by omega)]; exact List.getElem_mem _)
  have hpc : p.getD c 0 < 2 ^ 64 := hp _ (by
    rw [getD_lt _ _ hc]; exact List.getElem_mem _)
  obtain ⟨b, hb, hbne⟩ := wordBits_differ (R := R) hec hpc hcne
  let diff : Nat → R := fun x => sub (wordBits (e.getD c 0) x) (wordBits (p.getD c 0) x)
  have h := count_compose S 6 p.length 6 p.length
    (fun τb => decide (mle diff τb = zero))
    (fun z => decide (portDefect (z.take 6) (z.drop 6) e p = zero))
    (mle_zero_count S hS diff 6 ⟨b, hb, hbne⟩) (fun τb hτ hA => by
      have hlτ := tuples_length S 6 τb hτ
      have hcg : (tuples S p.length).filter
            (fun s => decide (portDefect ((τb ++ s).take 6) ((τb ++ s).drop 6) e p = zero))
          = (tuples S p.length).filter (fun γ => decide (linComb zero
              (List.zipWith sub (e.map (compress τb)) (p.map (compress τb))) γ = zero)) := by
        apply List.filter_congr
        intro s _
        rw [← hlτ, List.take_left, List.drop_left, portDefect_eq _ _ _ _ hl]
      rw [hcg]
      have hlen : (List.zipWith sub (e.map (compress τb)) (p.map (compress (R := R) τb))).length
          = p.length := by simp [hl]
      have hmem : ∃ a, a ∈ List.zipWith sub (e.map (compress τb)) (p.map (compress τb)) ∧ a ≠ zero := by
        refine ⟨sub (compress τb (e.getD c 0)) (compress τb (p.getD c 0)), ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          refine ⟨c, by rw [hlen]; exact hc, ?_⟩
          rw [getD_lt _ _ hc, getD_lt _ _ (show c < e.length by omega)]
          simp
        · unfold compress
          rw [← mle_sub]
          intro h0
          rw [decide_eq_true h0] at hA
          exact absurd hA (by decide)
      have hlin := lin_zero_count S hS _ hmem
      rw [hlen] at hlin
      exact hlin)
  exact h

end PortRejects

/-! ## 4. The lookup identity and its rejection -/

section SumAlgebra

variable {R : Type} [LawfulCommRing R]

theorem pl_sumTo_swap (f : Nat → Nat → R) (m : Nat) : ∀ n,
    sumTo (fun j => sumTo (fun s => f j s) m) n = sumTo (fun s => sumTo (fun j => f j s) n) m
  | 0 => (sumTo_eq_zero m (fun _ _ => rfl)).symm
  | n + 1 => by
    show add (sumTo (fun j => sumTo (fun s => f j s) m) n) (sumTo (fun s => f n s) m)
      = sumTo (fun s => add (sumTo (fun j => f j s) n) (f n s)) m
    rw [pl_sumTo_swap f m n, pl_sumTo_add]

theorem pl_sumTo_mul_right (c : R) (f : Nat → R) (n : Nat) :
    sumTo (fun x => mul (f x) c) n = mul (sumTo f n) c := by
  rw [mul_comm, ← pl_sumTo_mul_left]
  exact sumTo_congr n (fun _ _ => mul_comm _ _)

theorem pl_sumTo_sub (f g : Nat → R) (n : Nat) :
    sumTo (fun x => sub (f x) (g x)) n = sub (sumTo f n) (sumTo g n) := by
  have hneg : sumTo (fun x => neg (g x)) n = neg (sumTo g n) := by
    rw [show (fun x => neg (g x)) = fun x => mul (neg one) (g x) from
      funext (fun x => by rw [LawfulCommRing.neg_mul, one_mul]), pl_sumTo_mul_left,
      LawfulCommRing.neg_mul, one_mul]
  rw [sub_eq_add_neg, ← hneg, ← pl_sumTo_add]
  exact sumTo_congr n (fun _ _ => sub_eq_add_neg _ _)

theorem sumTo_succ_left' (g : Nat → R) : ∀ n,
    sumTo g (n + 1) = add (g 0) (sumTo (fun s => g (s + 1)) n)
  | 0 => by
    show add zero (g 0) = add (g 0) zero
    rw [zero_add, add_zero]
  | n + 1 => by
    show add (sumTo g (n + 1)) (g (n + 1)) = add (g 0) (add (sumTo (fun s => g (s + 1)) n) (g (n + 1)))
    rw [sumTo_succ_left' g n, add_assoc]

/-- `Σ_j [a = j] M(j) = M(a)` for `a < N`. -/
theorem sum_ind_mul (M : Nat → R) (a : Nat) : ∀ N, a < N →
    sumTo (fun j => mul (ind a j) (M j)) N = M a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show add (sumTo (fun j => mul (ind a j) (M j)) N) (mul (ind a N) (M N)) = M a
    by_cases hN : a < N
    · rw [sum_ind_mul M a N hN]
      show add (M a) (mul (bitVal (decide (N = a))) (M N)) = M a
      rw [decide_eq_false (by omega)]
      show add (M a) (mul zero (M N)) = M a
      rw [LawfulCommRing.zero_mul, add_zero]
    · have ha : a = N := by omega
      subst ha
      rw [sumTo_eq_zero a (fun j hj => by
        show mul (bitVal (decide (j = a))) (M j) = zero
        rw [decide_eq_false (by omega)]
        exact LawfulCommRing.zero_mul _)]
      show add zero (mul (bitVal (decide (a = a))) (M a)) = M a
      rw [decide_eq_true rfl]
      show add zero (mul one (M a)) = M a
      rw [zero_add, one_mul]

end SumAlgebra

section Lookup

variable {R : Type} [LawfulIntegralDomain R]

/-- `access(j) = Σ_s μ_s Σ_u eq(τ_{k(s)}, u) en_s(u) [σ_s(u) = j]`, over the (host, port) slots
`s < P`; slot `s` has the row point `pt s` (its host's `τ_k`). -/
def accessAt (P : Nat) (pt : Nat → List R) (en : Nat → Nat → R) (σ : Nat → Nat → Nat)
    (μ : Nat → R) (j : Nat) : R :=
  sumTo (fun s => mul (μ s) (sumTo (fun u => mul (mul (eqTab (pt s) u) (en s u)) (ind (σ s u) j))
    (2 ^ (pt s).length))) P

/-- `rv = Σ_s μ_s Σ_u eq(τ_{k(s)}, u) en_s(u) V_s(u)`. -/
def rvAt (P : Nat) (pt : Nat → List R) (en : Nat → Nat → R) (V : Nat → Nat → R) (μ : Nat → R) : R :=
  sumTo (fun s => mul (μ s) (sumTo (fun u => mul (mul (eqTab (pt s) u) (en s u)) (V s u))
    (2 ^ (pt s).length))) P

/-- **The lookup identity as a sum of port defects.** With every pointer below `2^w`,
`Σ_j access(j) M(j) - rv = Σ_s μ_s Σ_u eq(τ_{k(s)}, u) en_s(u) (M(σ_s(u)) - V_s(u))`, the inner
sum being the extension of the row table at the host's row point. -/
theorem index_sum_sub_rv (P w : Nat) (pt : Nat → List R) (en : Nat → Nat → R)
    (σ : Nat → Nat → Nat) (M : Nat → R) (V : Nat → Nat → R) (μ : Nat → R)
    (hσ : ∀ s u, s < P → u < 2 ^ (pt s).length → σ s u < 2 ^ w) :
    sub (sumTo (fun j => mul (accessAt P pt en σ μ j) (M j)) (2 ^ w)) (rvAt P pt en V μ)
      = sumTo (fun s => mul (μ s) (mle (fun u => mul (en s u) (sub (M (σ s u)) (V s u))) (pt s))) P := by
  have h1 : sumTo (fun j => mul (accessAt P pt en σ μ j) (M j)) (2 ^ w)
      = sumTo (fun s => mul (μ s) (sumTo (fun u => mul (mul (eqTab (pt s) u) (en s u)) (M (σ s u)))
          (2 ^ (pt s).length))) P := by
    have e1 : ∀ j, mul (accessAt P pt en σ μ j) (M j)
        = sumTo (fun s => mul (μ s) (sumTo (fun u => mul (mul (eqTab (pt s) u) (en s u))
            (mul (ind (σ s u) j) (M j))) (2 ^ (pt s).length))) P := fun j => by
      unfold accessAt
      rw [← pl_sumTo_mul_right]
      refine sumTo_congr P (fun s _ => ?_)
      rw [mul_assoc, ← pl_sumTo_mul_right]
      congr 1
      exact sumTo_congr _ (fun u _ => mul_assoc _ _ _)
    rw [sumTo_congr (2 ^ w) (fun j _ => e1 j), pl_sumTo_swap]
    refine sumTo_congr P (fun s hs => ?_)
    rw [pl_sumTo_mul_left, pl_sumTo_swap]
    congr 1
    refine sumTo_congr _ (fun u hu => ?_)
    rw [pl_sumTo_mul_left, sum_ind_mul M _ _ (hσ s u hs hu)]
  rw [h1]
  unfold rvAt
  rw [← pl_sumTo_sub]
  refine sumTo_congr P (fun s _ => ?_)
  rw [← mul_sub, ← pl_sumTo_sub, ← sum_eq_mul_eq_mle]
  congr 1
  exact sumTo_congr _ (fun u _ => by rw [← mul_sub, mul_assoc])

/-- The row point of host `k`: its block of the concatenated row points `τ_1 ++ … ++ τ_K`. -/
def hostPt (ms : List Nat) (k : Nat) (τ : List R) : List R :=
  (τ.drop (ms.take k).sum).take (ms.getD k 0)

theorem dot_range' (f : Nat → R) : ∀ (μ : List R) (k : Nat),
    dotList μ ((List.range' k μ.length).map f)
      = sumTo (fun s => mul (μ.getD s zero) (f (k + s))) μ.length
  | [], _ => rfl
  | c :: cs, k => by
    show add (mul c (f k)) (dotList cs ((List.range' (k + 1) cs.length).map f)) = _
    rw [dot_range' f cs (k + 1), List.length_cons, sumTo_succ_left']
    congr 1
    refine sumTo_congr _ (fun s _ => ?_)
    show mul (cs.getD s zero) (f (k + 1 + s)) = mul (cs.getD s zero) (f (k + (s + 1)))
    rw [show k + 1 + s = k + (s + 1) by omega]

/-- `linComb` over the slots is the slot-weighted sum. -/
theorem linComb_range (f : Nat → R) (P : Nat) (μ : List R) (hμ : μ.length = P) :
    linComb zero ((List.range P).map f) μ = sumTo (fun s => mul (μ.getD s zero) (f s)) P := by
  rw [linComb_eq_dot, zero_add, List.range_eq_range', ← hμ, dot_range' f μ 0]
  exact sumTo_congr _ (fun s _ => by rw [Nat.zero_add])

theorem offset_split (l : List Nat) (k : Nat) (h : k < l.length) :
    ∃ c, l.sum = (l.take k).sum + (l.getD k 0 + c) := by
  refine ⟨(l.drop (k + 1)).sum, ?_⟩
  rw [getD_lt _ _ h]
  conv => lhs; rw [← List.take_append_drop k l]
  rw [List.sum_append, List.drop_eq_getElem_cons h, List.sum_cons]

variable [DecidableEq R]

/-- The lookup defect at the coins `(τ_b, γ, τ, μ)`: slot `s` of host `host s` reads the tuple
`port s u` in row `u`, against the entry tuple `entry (σ s u)` its pointer selects. -/
def lookupDefect (ms : List Nat) (host : Nat → Nat) (P : Nat) (en : Nat → Nat → R)
    (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat) (entry : Nat → List Nat)
    (τb γ τ μ : List R) : R :=
  sumTo (fun s => mul (μ.getD s zero) (mle (fun u => mul (en s u)
    (portDefect τb γ (entry (σ s u)) (port s u))) (hostPt ms (host s) τ))) P

/-- The lookup link rejects, for any way of making `τ_b` and `γ` of `q` coins: if they hide the
defect of the misread port on at most `B · |S|^(q-1)` of the `q` coins (`hA`), the lookup defect
vanishes on at most `(B + m_k + P) · |S|^(n-1)` of the coins `(cz, τ_1 … τ_K, μ) ∈ S^n`,
`n = q + Σ_k m_k + P`. -/
theorem lookup_link_rejects_of (q B : Nat) (tb gm : List R → List R) (S : List R) (hS : S.Nodup) (ms : List Nat) (host : Nat → Nat)
    (P : Nat) (en : Nat → Nat → R) (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat)
    (entry : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P) (hk : host s₀ < ms.length)
    (hu : u₀ < 2 ^ ms.getD (host s₀) 0) (hen : en s₀ u₀ ≠ zero)
    (hA : ((tuples S q).filter (fun cz => decide
        (portDefect (tb cz) (gm cz) (entry (σ s₀ u₀)) (port s₀ u₀) = zero))).length * S.length ≤ B * S.length ^ q) :
    ((tuples S (q + (ms.sum + P))).filter (fun z => decide
        (lookupDefect ms host P en σ port entry (tb (z.take q)) (gm (z.take q))
          ((z.drop q).take ms.sum) ((z.drop q).drop ms.sum) = zero))).length * S.length
      ≤ (B + (ms.getD (host s₀) 0 + P)) * S.length ^ (q + (ms.sum + P)) := by
  refine count_compose S q (ms.sum + P) B (ms.getD (host s₀) 0 + P) _ _ hA
    (fun cz hcz hAcz => ?_)
  have hlc := tuples_length S _ cz hcz
  have hdne : portDefect (tb cz) (gm cz) (entry (σ s₀ u₀)) (port s₀ u₀) ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hAcz; exact absurd hAcz (by decide)
  have hc1 : (tuples S (ms.sum + P)).filter (fun s => decide (lookupDefect ms host P en σ port entry
        (tb ((cz ++ s).take q)) (gm ((cz ++ s).take q))
        (((cz ++ s).drop q).take ms.sum) (((cz ++ s).drop q).drop ms.sum) = zero))
      = (tuples S (ms.sum + P)).filter (fun s => decide (lookupDefect ms host P en σ port entry
        (tb cz) (gm cz) (s.take ms.sum) (s.drop ms.sum) = zero)) := by
    apply List.filter_congr
    intro s _
    rw [← hlc, List.take_left, List.drop_left]
  rw [hc1]
  let tab : Nat → R := fun u => mul (en s₀ u) (portDefect (tb cz) (gm cz)
    (entry (σ s₀ u)) (port s₀ u))
  -- the row point of the bad port's host
  have hA2 : ((tuples S ms.sum).filter (fun τ => decide (mle tab (hostPt ms (host s₀) τ) = zero))).length
      * S.length ≤ ms.getD (host s₀) 0 * S.length ^ ms.sum := by
    obtain ⟨c, hc⟩ := offset_split ms (host s₀) hk
    rw [hc]
    exact count_slice S _ _ c _ (fun x => decide (mle tab x = zero))
      (mle_zero_count S hS tab _ ⟨u₀, hu, LawfulIntegralDomain.mul_ne_zero hen hdne⟩)
  refine count_compose S ms.sum P (ms.getD (host s₀) 0) P _ _ hA2 (fun τ hτ hAτ => ?_)
  have hlτ := tuples_length S _ τ hτ
  have hne : mle tab (hostPt ms (host s₀) τ) ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hAτ; exact absurd hAτ (by decide)
  let f : Nat → R := fun s => mle (fun u => mul (en s u)
    (portDefect (tb cz) (gm cz) (entry (σ s u)) (port s u))) (hostPt ms (host s) τ)
  have hc2 : (tuples S P).filter (fun s => decide (lookupDefect ms host P en σ port entry
        (tb cz) (gm cz) ((τ ++ s).take ms.sum) ((τ ++ s).drop ms.sum) = zero))
      = (tuples S P).filter (fun μ => decide (linComb zero ((List.range P).map f) μ = zero)) := by
    apply List.filter_congr
    intro μ hμ
    rw [← hlτ, List.take_left, List.drop_left, linComb_range f P μ (tuples_length S P μ hμ)]
    rfl
  rw [hc2]
  have hlen : ((List.range P).map f).length = P := by simp
  have hlin := lin_zero_count S hS ((List.range P).map f)
    ⟨f s₀, List.mem_map.mpr ⟨s₀, List.mem_range.mpr hs, rfl⟩, hne⟩
  rw [hlen] at hlin
  exact hlin

/-- **The lookup link rejects.** If an enabled port (`en ≠ 0`) of row `u₀` of slot `s₀` reads a
tuple of `C` words different from the entry its pointer selects, the lookup defect vanishes on at
most `(6 + C + m_k + P) · |S|^(n-1)` of the coins `(τ_b, γ, τ_1 … τ_K, μ) ∈ S^n`,
`n = 6 + C + Σ_k m_k + P`, `m_k` the lane variables of the port's host. -/
theorem lookup_link_rejects (S : List R) (hS : S.Nodup) (ms : List Nat) (host : Nat → Nat)
    (P C : Nat) (en : Nat → Nat → R) (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat)
    (entry : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P) (hk : host s₀ < ms.length)
    (hu : u₀ < 2 ^ ms.getD (host s₀) 0) (hen : en s₀ u₀ ≠ zero)
    (hlp : (port s₀ u₀).length = C) (hle : (entry (σ s₀ u₀)).length = C)
    (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ entry (σ s₀ u₀), x < 2 ^ 64)
    (hbad : entry (σ s₀ u₀) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (ms.sum + P))).filter (fun z => decide
        (lookupDefect ms host P en σ port entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take ms.sum) ((z.drop (6 + C)).drop ms.sum) = zero))).length * S.length
      ≤ ((6 + C) + (ms.getD (host s₀) 0 + P)) * S.length ^ ((6 + C) + (ms.sum + P)) := by
  refine lookup_link_rejects_of (6 + C) (6 + C) (·.take 6) (·.drop 6) S hS ms host P en σ port entry s₀ u₀ hs hk hu hen ?_
  have := port_defect_rejects S hS _ _ (hle.trans hlp.symm) hwe hwp hbad
  rwa [hlp] at this

end Lookup

end Dsig.Piop.PointerLink
