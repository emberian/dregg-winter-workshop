-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireRows

/-!
# The row sum-check of `CycleLink`, as the Rust runs it

`CycleLink::rows` in `dsig-slab/src/hotwire_link.rs` builds one `Rows` sum-check over the
pointer rows. After the index point `r` and the prover's `access` values it draws, in this order,
one scale per tier group, one `mu` per read, the mirror weights `alpha` (one per chunk), the row
point `τ`, and one scale per continue claim. The terms are

* `input = shifted(0, r)` weighted by `[g < steps]`, by each tier's scale on that tier's rows and
  by `mu_q · w_q` for each read before the step;
* `mirror(r, alpha)` weighted by `[g < steps] eq(τ, g)`;
* `last = shifted(0, bits(steps - 1))` weighted by `scale · bit_zero · w_c` for each continue claim;
* `output = shifted(1, r)` weighted by `mu_q · w_q` for each read after the step.

`Cycle.terms`, `Cycle.target` and `Cycle.terminal` are those, and `terminal_eq` says the terms at
`z` are the Rust's `Σ term.at(bits, z)` on the true bit columns. `cube_gap` is the identity the
sum-check turns on: the true sum minus the target is

  `parity + Σ_k s_k · tier_k + Σ_q mu_q · read_q + mirror(τ, α) + Σ_c κ_c · continue_c`,

each residual with the weight the Rust draws for it. On one-hot rows the residuals are
`HotwireLink.cycleCheck`, `HotwireLink.tierCheck`, the access defect and the flag defect
(`parityRes_eq`, `tierRes_eq`, `readSum_eq`, `contRes_zero_iff`).

`Cycle.sound`: for fixed tables, any `access` as a function of `r` and any round messages, the
coin tuples on which the verifier accepts while `Good` fails number at most
`(max (2 w) W + n + 1 + degree · n) · |S|^(coins - 1)`: `2 w` for the mirror identity of a chunk
of width `w`, or `W` for the parity or a tier identity at `r`; `n` for the row point; `1` for the
fresh weights; `degree · n` for the rounds.
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.Twist.Shared (prodWith evalWith mulF TLen TFull)
open Dsig.Piop.HotwireCarry
open Dsig.Piop.HotwireLink (prefixTable interval Permutes TierCoverage cycleCheck tierCheck
  tierCount active)

/-! ## Tier groups -/

/-- The tier group of row `g`: the last `k ≤ K` with `bounds k ≤ g`. -/
def tierOf (bounds : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, g => if bounds (K + 1) ≤ g then K + 1 else tierOf bounds K g

theorem tierOf_le (bounds : Nat → Nat) : ∀ K g, tierOf bounds K g ≤ K
  | 0, _ => Nat.le_refl 0
  | K + 1, g => by
    show (if bounds (K + 1) ≤ g then K + 1 else tierOf bounds K g) ≤ K + 1
    by_cases h : bounds (K + 1) ≤ g
    · rw [ite_eq_left h]
      exact Nat.le_refl _
    · rw [ite_eq_right h]
      exact Nat.le_succ_of_le (tierOf_le bounds K g)

theorem tierOf_low (bounds : Nat → Nat) (h0 : bounds 0 = 0) : ∀ K g, bounds (tierOf bounds K g) ≤ g
  | 0, g => by
    show bounds 0 ≤ g
    rw [h0]
    exact Nat.zero_le g
  | K + 1, g => by
    show bounds (if bounds (K + 1) ≤ g then K + 1 else tierOf bounds K g) ≤ g
    by_cases h : bounds (K + 1) ≤ g
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      exact tierOf_low bounds h0 K g

theorem tierOf_high (bounds : Nat → Nat) : ∀ K g k, tierOf bounds K g < k → k ≤ K → g < bounds k
  | 0, g, k, h, hk => by
    have h' : 0 < k := h
    omega
  | K + 1, g, k, h, hk => by
    have h' : (if bounds (K + 1) ≤ g then K + 1 else tierOf bounds K g) < k := h
    by_cases hb : bounds (K + 1) ≤ g
    · rw [ite_eq_left hb] at h'
      omega
    · rw [ite_eq_right hb] at h'
      by_cases hk' : k = K + 1
      · subst hk'
        omega
      · exact tierOf_high bounds K g k h' (by omega)

theorem tierOf_iff (bounds : Nat → Nat) (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j)
    (h0 : bounds 0 = 0) (K g k : Nat) (hk : k < K) :
    tierOf bounds K g = k ↔ bounds k ≤ g ∧ g < bounds (k + 1) := by
  constructor
  · intro e
    subst e
    exact ⟨tierOf_low bounds h0 K g, tierOf_high bounds K g _ (Nat.lt_succ_self _) hk⟩
  · intro ⟨lo, hi⟩
    have h1 : ¬ tierOf bounds K g < k := fun h => by
      have := tierOf_high bounds K g k h (Nat.le_of_lt hk)
      omega
    have h2 : ¬ k < tierOf bounds K g := fun h => by
      have hm := mono (k + 1) (tierOf bounds K g) h
      have hl := tierOf_low bounds h0 K g
      omega
    omega

#assert_std_axioms tierOf_le tierOf_low tierOf_high tierOf_iff

/-! ## The instance -/

/-- The public data of one `CycleLink::rows`: the chunk widths, the `T = steps` live rows among
`2^n`, the tier groups (group `k` is the rows, and the cycles, `[bounds k, bounds (k + 1))`), the
reads (region window, entry or exit, the lane coordinates of the host's claim) and the continue
claims (region window, the claim's bit and lane coordinates, its value). -/
structure Cycle (R : Type) where
  ws : List Nat
  T : Nat
  n : Nat
  K : Nat
  bounds : Nat → Nat
  Q : Nat
  rstart : Nat → Nat
  rcount : Nat → Nat
  rafter : Nat → Bool
  rlanes : Nat → List R
  C : Nat
  cstart : Nat → Nat
  ccount : Nat → Nat
  cbits : Nat → List R
  clanes : Nat → List R
  cy : Nat → R

theorem eqTab_bits {R : Type} [LawfulCommRing R] (W k j : Nat) (hk : k < 2 ^ W) (hj : j < 2 ^ W) :
    eqTab ((bitsOf W k).map (bitVal : Bool → R)) j = bitVal (decide (k = j)) := by
  have hlen : ((bitsOf W k).map (bitVal : Bool → R)).length = W := by
    rw [List.length_map, bitsOf_length]
  rw [← Shared.mle_ind ((bitsOf W k).map (bitVal : Bool → R)) j (by rw [hlen]; exact hj), mle_bits,
    bitIndex_bitsOf W k hk]

theorem rowSum_window {R : Type} [LawfulCommRing R] (n s c : Nat) (hN : s + c ≤ 2 ^ n)
    (h F : Nat → R) : rowSum n F (winW s c h) = sumTo (fun k => mul (F (s + k)) (h k)) c :=
  (sumTo_congr _ (fun g _ => mul_comm (F g) (winW s c h g))).trans
    ((sumTo_window s c _ hN h F).trans (sumTo_congr _ (fun k _ => mul_comm (h k) (F (s + k)))))

theorem mle_ite {R : Type} [LawfulCommRing R] (c : Prop) [Decidable c] (a b : Nat → R)
    (z : List R) : mle (fun g => if c then a g else b g) z = if c then mle a z else mle b z := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact mle_congr z (fun g _ => ite_eq_left h)
  · rw [ite_eq_right h]
    exact mle_congr z (fun g _ => ite_eq_right h)

namespace Cycle

section Defs

variable {R : Type} [LawfulIntegralDomain R] (I : Cycle R) (E : Nat → Nat → Nat → R)

/-- What `CycleLink::new`, `with_tiers` and `bind` check. -/
structure Valid : Prop where
  rows : I.T ≤ 2 ^ I.n
  fits : I.T < 2 ^ I.ws.sum
  mono : ∀ i j, i ≤ j → I.bounds i ≤ I.bounds j
  ends : 0 < I.K → I.bounds 0 = 0 ∧ I.bounds I.K = I.T
  reads : ∀ q, q < I.Q → I.rstart q + I.rcount q ≤ I.T ∧ I.rcount q ≤ 2 ^ (I.rlanes q).length
    ∧ (I.rlanes q).length ≤ I.n
  conts : ∀ c, c < I.C → I.cstart c + I.ccount c ≤ I.T ∧ I.ccount c ≤ 2 ^ (I.clanes c).length
    ∧ (I.clanes c).length ≤ I.n

/-- A read after the step is at offset one in the state table. -/
def off (q : Nat) : Nat := if I.rafter q = true then 1 else 0

/-- `[g in region] eq(lanes_q, g - start)`: the row weight of read `q`. -/
def rdW (q : Nat) : Nat → R := winW (I.rstart q) (I.rcount q) (eqTab (I.rlanes q))

/-- The row weight of continue claim `c`. -/
def ctW (c : Nat) : Nat → R := winW (I.cstart c) (I.ccount c) (eqTab (I.clanes c))

/-- `eq_at_index(bits, 0)`. -/
def bitZero (c : Nat) : R := eqTab (I.cbits c) 0

/-- `PrefixRobpW2::new(lanes.len(), count).eval(lanes)`. -/
def live (c : Nat) : R := mle (prefixTable (I.ccount c)) (I.clanes c)

/-- `bits_point(steps - 1, bits)`. -/
def lastPt : List R := (bitsOf I.ws.sum (I.T - 1)).map bitVal

/-- The weights of `input`: the parity weight, the tier scales, the reads before the step. -/
def wIn (s mu : List R) : Nat → R := fun g =>
  add (add (prefixTable I.T g)
      (sumTo (fun k => mul (s.getD k zero) (interval I.bounds k g)) I.K))
    (sumTo (fun q => mul (mu.getD q zero) (if I.rafter q = true then zero else I.rdW q g)) I.Q)

/-- The weights of `output`: the reads after the step. -/
def wOut (mu : List R) : Nat → R := fun g =>
  sumTo (fun q => mul (mu.getD q zero) (if I.rafter q = true then I.rdW q g else zero)) I.Q

/-- The weight of `mirror`. -/
def wMir (τ : List R) : Nat → R := winW 0 I.T (eqTab τ)

/-- The weights of `last`. -/
def wLast (κ : List R) : Nat → R := fun g =>
  sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c)) (I.ctW c g)) I.C

/-- **The terms of `CycleLink::rows`**, in the Rust's order: `input`, `mirror`, `last`, `output`.
The Rust leaves out `last` and `output` when they have no weight; their value is then zero. -/
def terms (r s mu α τ κ : List R) : List (Term R) :=
  rterm (I.wIn s mu) (directT E I.ws r)
    ++ (rterm (I.wMir τ) (mirrorT E I.ws r α)
    ++ (rterm (I.wLast κ) (directT E I.ws I.lastPt)
    ++ rterm (I.wOut mu) (chainT E I.ws (digits I.ws 1) 0 r 0 0)))

/-- **The target**: `prefix_steps(r) + Σ_k s_k · interval_k(r) + Σ_q mu_q · access_q
+ Σ_c κ_c · (y_c + bit_zero_c · live_c)`. -/
def target (acc : Nat → R) (r s mu κ : List R) : R :=
  add (add (add (mle (prefixTable I.T) r)
      (sumTo (fun k => mul (s.getD k zero) (mle (interval I.bounds k) r)) I.K))
    (sumTo (fun q => mul (mu.getD q zero) (acc q)) I.Q))
    (sumTo (fun c => mul (κ.getD c zero) (add (I.cy c) (mul (I.bitZero c) (I.live c)))) I.C)

/-- `Σ_w w.at(z)` of `input`. -/
def wInAt (s mu z : List R) : R :=
  add (add (mle (prefixTable I.T) z)
      (sumTo (fun k => mul (s.getD k zero) (mle (interval I.bounds k) z)) I.K))
    (sumTo (fun q => mul (mu.getD q zero)
      (if I.rafter q = true then zero else windowRs (I.rlanes q) z (I.rstart q) (I.rcount q))) I.Q)

/-- `Σ_w w.at(z)` of `output`. -/
def wOutAt (mu z : List R) : R :=
  sumTo (fun q => mul (mu.getD q zero)
    (if I.rafter q = true then windowRs (I.rlanes q) z (I.rstart q) (I.rcount q) else zero)) I.Q

/-- `Σ_w w.at(z)` of `last`. -/
def wLastAt (κ z : List R) : R :=
  sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c))
    (windowRs (I.clanes c) z (I.cstart c) (I.ccount c))) I.C

/-- **The terminal value** `Σ_term term.at(bits, z)` on the true bit columns `opened E z`. -/
def terminal (r s mu α τ κ z : List R) : R :=
  add (mul (phi I.ws (opened E z) 0 r) (I.wInAt s mu z))
    (add (mul (mirrorV I.ws r α (opened E z)) (windowRs τ z 0 I.T))
    (add (mul (phi I.ws (opened E z) 0 I.lastPt) (I.wLastAt κ z))
      (mul (phi I.ws (opened E z) 1 r) (I.wOutAt mu z))))

/-- `Rows::degree`. -/
def deg : Nat := max (I.ws.length + 1) 3

theorem terms_full (r s mu α τ κ : List R) : TFull (I.terms E r s mu α τ κ) :=
  Shared.tfull_append (tfull_rterm (tfull_directT _ _) _)
    (Shared.tfull_append (tfull_rterm (tfull_mirrorT _ _ _) _)
      (Shared.tfull_append (tfull_rterm (tfull_directT _ _) _)
        (tfull_rterm (tfull_chainT _ _ _ _ _ _) _)))

/-- Every term has at most `Rows::degree` factors. -/
theorem terms_len (r s mu α τ κ : List R) : TLen I.deg (I.terms E r s mu α τ κ) :=
  Shared.tlen_append (Shared.tlen_mono (tlen_rterm (tlen_directT _ _) _) (Nat.le_max_left _ _))
    (Shared.tlen_append (Shared.tlen_mono (tlen_rterm (tlen_mirrorT _ _ _) _) (Nat.le_max_right _ _))
      (Shared.tlen_append
        (Shared.tlen_mono (tlen_rterm (tlen_directT _ _) _) (Nat.le_max_left _ _))
        (Shared.tlen_mono (tlen_rterm (tlen_chainT _ _ _ _ _ _) _) (Nat.le_max_left _ _))))

/-! ### The terminal value -/

theorem mle_rdW (h2 : Char2 R) (hv : I.Valid) (z : List R) (hz : z.length = I.n) (q : Nat)
    (hq : q < I.Q) : mle (I.rdW q) z = windowRs (I.rlanes q) z (I.rstart q) (I.rcount q) := by
  obtain ⟨h1, h3, h4⟩ := hv.reads q hq
  have hT := hv.rows
  exact (window_eq h2 (I.rlanes q) z (I.rstart q) (I.rcount q) (by omega) h3
    (by rw [hz]; omega)).symm

theorem mle_ctW (h2 : Char2 R) (hv : I.Valid) (z : List R) (hz : z.length = I.n) (c : Nat)
    (hc : c < I.C) : mle (I.ctW c) z = windowRs (I.clanes c) z (I.cstart c) (I.ccount c) := by
  obtain ⟨h1, h3, h4⟩ := hv.conts c hc
  have hT := hv.rows
  exact (window_eq h2 (I.clanes c) z (I.cstart c) (I.ccount c) (by omega) h3
    (by rw [hz]; omega)).symm

theorem mle_wIn (h2 : Char2 R) (hv : I.Valid) (s mu z : List R) (hz : z.length = I.n) :
    mle (I.wIn s mu) z = I.wInAt s mu z := by
  have hB : mle (fun g => sumTo (fun k => mul (s.getD k zero) (interval I.bounds k g)) I.K) z
      = sumTo (fun k => mul (s.getD k zero) (mle (interval I.bounds k) z)) I.K := by
    rw [mle_sumTo (fun k g => mul (s.getD k zero) (interval I.bounds k g))]
    exact sumTo_congr _ (fun k _ => mle_scale _ _ _)
  have hC : mle (fun g => sumTo (fun q => mul (mu.getD q zero)
        (if I.rafter q = true then zero else I.rdW q g)) I.Q) z
      = sumTo (fun q => mul (mu.getD q zero)
        (if I.rafter q = true then zero
          else windowRs (I.rlanes q) z (I.rstart q) (I.rcount q))) I.Q := by
    rw [mle_sumTo (fun q g => mul (mu.getD q zero) (if I.rafter q = true then zero else I.rdW q g))]
    exact sumTo_congr _ (fun q hq => by
      show mle (fun g => mul (mu.getD q zero) (if I.rafter q = true then zero else I.rdW q g)) z
        = mul (mu.getD q zero)
          (if I.rafter q = true then zero else windowRs (I.rlanes q) z (I.rstart q) (I.rcount q))
      rw [mle_scale, mle_ite (I.rafter q = true) (fun _ => zero) (I.rdW q) z, mle_const,
        I.mle_rdW h2 hv z hz q hq])
  show mle (fun g => add (add (prefixTable I.T g)
      (sumTo (fun k => mul (s.getD k zero) (interval I.bounds k g)) I.K))
    (sumTo (fun q => mul (mu.getD q zero) (if I.rafter q = true then zero else I.rdW q g)) I.Q)) z
    = add (add (mle (prefixTable I.T) z)
        (sumTo (fun k => mul (s.getD k zero) (mle (interval I.bounds k) z)) I.K))
      (sumTo (fun q => mul (mu.getD q zero)
        (if I.rafter q = true then zero else windowRs (I.rlanes q) z (I.rstart q) (I.rcount q))) I.Q)
  rw [mle_add, mle_add, hB, hC] <;> rfl

theorem mle_wOut (h2 : Char2 R) (hv : I.Valid) (mu z : List R) (hz : z.length = I.n) :
    mle (I.wOut mu) z = I.wOutAt mu z := by
  show mle (fun g => sumTo (fun q => mul (mu.getD q zero)
      (if I.rafter q = true then I.rdW q g else zero)) I.Q) z
    = sumTo (fun q => mul (mu.getD q zero)
      (if I.rafter q = true then windowRs (I.rlanes q) z (I.rstart q) (I.rcount q) else zero)) I.Q
  rw [mle_sumTo (fun q g => mul (mu.getD q zero) (if I.rafter q = true then I.rdW q g else zero))]
  exact sumTo_congr _ (fun q hq => by
    show mle (fun g => mul (mu.getD q zero) (if I.rafter q = true then I.rdW q g else zero)) z
      = mul (mu.getD q zero)
        (if I.rafter q = true then windowRs (I.rlanes q) z (I.rstart q) (I.rcount q) else zero)
    rw [mle_scale, mle_ite (I.rafter q = true) (I.rdW q) (fun _ => zero) z, mle_const,
      I.mle_rdW h2 hv z hz q hq])

theorem mle_wLast (h2 : Char2 R) (hv : I.Valid) (κ z : List R) (hz : z.length = I.n) :
    mle (I.wLast κ) z = I.wLastAt κ z := by
  show mle (fun g => sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c)) (I.ctW c g)) I.C) z
    = sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c))
      (windowRs (I.clanes c) z (I.cstart c) (I.ccount c))) I.C
  rw [mle_sumTo (fun c g => mul (mul (κ.getD c zero) (I.bitZero c)) (I.ctW c g))]
  exact sumTo_congr _ (fun c hc => by
    show mle (fun g => mul (mul (κ.getD c zero) (I.bitZero c)) (I.ctW c g)) z
      = mul (mul (κ.getD c zero) (I.bitZero c)) (windowRs (I.clanes c) z (I.cstart c) (I.ccount c))
    rw [mle_scale, ← I.mle_ctW h2 hv z hz c hc] <;> rfl)

theorem mle_wMir (h2 : Char2 R) (hv : I.Valid) (τ z : List R) (hτ : τ.length = I.n)
    (hz : z.length = I.n) : mle (I.wMir τ) z = windowRs τ z 0 I.T := by
  have hT := hv.rows
  exact (window_eq h2 τ z 0 I.T (by omega) (by rw [hτ]; exact hT)
    (by rw [hz, Nat.zero_add]; exact hT)).symm

/-- **The terms at `z` are the Rust's terminal value** on the true bit columns. -/
theorem terminal_eq (h2 : Char2 R) (hv : I.Valid) (r s mu α τ κ z : List R)
    (hτ : τ.length = I.n) (hz : z.length = I.n) :
    evalMle (I.terms E r s mu α τ κ) z = I.terminal E r s mu α τ κ z := by
  have ho := reads_open E z
  unfold terms terminal
  rw [evalMle_append, evalMle_append, evalMle_append, evalMle_rterm, evalMle_rterm, evalMle_rterm,
    evalMle_rterm, evalWith_directT ho, evalWith_mirrorT ho, evalWith_directT ho,
    evalWith_carryT ho, I.mle_wIn h2 hv s mu z hz, I.mle_wOut h2 hv mu z hz,
    I.mle_wLast h2 hv κ z hz, I.mle_wMir h2 hv τ z hτ hz]

/-! ### The gap identity -/

/-- `Σ_g w(g) · phi ws (E · g) l x` over the rows. -/
def phiSum (l : Nat) (x : List R) (wt : Nat → R) : R :=
  rowSum I.n (fun g => phi I.ws (rowOf E g) l x) wt

/-- The parity residual: `Σ_{g<T} phi(E g, 0, r) - [j<T]~(r)`. -/
def parityRes (r : List R) : R :=
  sub (I.phiSum E 0 r (prefixTable I.T)) (mle (prefixTable I.T) r)

/-- The residual of tier group `k`. -/
def tierRes (k : Nat) (r : List R) : R :=
  sub (I.phiSum E 0 r (interval I.bounds k)) (mle (interval I.bounds k) r)

/-- The residual of read `q`: `Σ_g w_q(g) · phi(E g, after_q, r) - access_q`. -/
def readRes (acc : Nat → R) (q : Nat) (r : List R) : R :=
  sub (I.phiSum E (I.off q) r (I.rdW q)) (acc q)

/-- The residual of continue claim `c`. -/
def contRes (c : Nat) : R :=
  sub (mul (I.bitZero c) (I.phiSum E 0 I.lastPt (I.ctW c)))
    (add (I.cy c) (mul (I.bitZero c) (I.live c)))

/-- The batched mirror defect of the live rows. -/
def mirrorRes (r τ α : List R) : R := batchedDefect (mirDef E I.ws I.T) I.ws.length r τ α

/-- The gap before the continue scales. -/
def gapHead (acc : Nat → R) (r s mu α τ : List R) : R :=
  add (add (add (I.parityRes E r) (sumTo (fun k => mul (s.getD k zero) (I.tierRes E k r)) I.K))
      (sumTo (fun q => mul (mu.getD q zero) (I.readRes E acc q r)) I.Q))
    (I.mirrorRes E r τ α)

/-- The weighted sum of the residuals. -/
def gap (acc : Nat → R) (r s mu α τ κ : List R) : R :=
  add (I.gapHead E acc r s mu α τ) (sumTo (fun c => mul (κ.getD c zero) (I.contRes E c)) I.C)

theorem read_merge (r : List R) (q : Nat) :
    add (I.phiSum E 0 r (fun g => if I.rafter q = true then zero else I.rdW q g))
        (I.phiSum E 1 r (fun g => if I.rafter q = true then I.rdW q g else zero))
      = I.phiSum E (I.off q) r (I.rdW q) := by
  by_cases ha : I.rafter q = true
  · have e1 : (fun g => if I.rafter q = true then (zero : R) else I.rdW q g) = fun _ => zero :=
      funext (fun g => ite_eq_left ha)
    have e2 : (fun g => if I.rafter q = true then I.rdW q g else zero) = I.rdW q :=
      funext (fun g => ite_eq_left ha)
    have e3 : I.off q = 1 := by
      show (if I.rafter q = true then 1 else 0) = 1
      exact ite_eq_left ha
    have e4 : I.phiSum E 0 r (fun _ => zero) = zero := rowSum_zero _ _
    rw [e1, e2, e3, e4, zero_add]
  · have e1 : (fun g => if I.rafter q = true then (zero : R) else I.rdW q g) = I.rdW q :=
      funext (fun g => ite_eq_right ha)
    have e2 : (fun g => if I.rafter q = true then I.rdW q g else (zero : R)) = fun _ => zero :=
      funext (fun g => ite_eq_right ha)
    have e3 : I.off q = 0 := by
      show (if I.rafter q = true then 1 else 0) = 0
      exact ite_eq_right ha
    have e4 : I.phiSum E 1 r (fun _ => zero) = zero := rowSum_zero _ _
    rw [e1, e2, e3, e4, add_zero]

/-- **The gap identity.** For any tables, the true sum of the row summand minus the verifier's
target is the weighted sum of the residuals, each with the weight the Rust draws for it. -/
theorem cube_gap (h2 : Char2 R) (acc : Nat → R) (r s mu α τ κ : List R)
    (hr : r.length = I.ws.sum) (hτ : τ.length = I.n) :
    sub (cubeSum (I.terms E r s mu α τ κ) I.n) (I.target acc r s mu κ)
      = I.gap E acc r s mu α τ κ := by
  have hrow := fun g => reads_row E g
  have hin : cubeSum (rterm (I.wIn s mu) (directT E I.ws r)) I.n = I.phiSum E 0 r (I.wIn s mu) :=
    cubeSum_rterm _ _ _ _ (fun g => evalWith_directT (hrow g) I.ws r)
  have hlast : cubeSum (rterm (I.wLast κ) (directT E I.ws I.lastPt)) I.n
      = I.phiSum E 0 I.lastPt (I.wLast κ) :=
    cubeSum_rterm _ _ _ _ (fun g => evalWith_directT (hrow g) I.ws I.lastPt)
  have hout : cubeSum (rterm (I.wOut mu) (chainT E I.ws (digits I.ws 1) 0 r 0 0)) I.n
      = I.phiSum E 1 r (I.wOut mu) :=
    cubeSum_rterm _ _ _ _ (fun g => evalWith_carryT (hrow g) I.ws 1 r)
  have hmir : cubeSum (rterm (I.wMir τ) (mirrorT E I.ws r α)) I.n = I.mirrorRes E r τ α := by
    rw [cubeSum_rterm _ _ _ (fun g => mirrorV I.ws r α (rowOf E g))
      (fun g => evalWith_mirrorT (hrow g) I.ws r α), ← hτ]
    exact rowSum_mirror h2 E I.ws I.T r α τ hr
  have e_in : I.phiSum E 0 r (I.wIn s mu)
      = add (add (I.phiSum E 0 r (prefixTable I.T))
          (sumTo (fun k => mul (s.getD k zero) (I.phiSum E 0 r (interval I.bounds k))) I.K))
        (sumTo (fun q => mul (mu.getD q zero)
          (I.phiSum E 0 r (fun g => if I.rafter q = true then zero else I.rdW q g))) I.Q) := by
    show rowSum I.n (fun g => phi I.ws (rowOf E g) 0 r) (fun g => add (add (prefixTable I.T g)
        (sumTo (fun k => mul (s.getD k zero) (interval I.bounds k g)) I.K))
      (sumTo (fun q => mul (mu.getD q zero) (if I.rafter q = true then zero else I.rdW q g)) I.Q)) = _
    rw [rowSum_add, rowSum_add, rowSum_sum, rowSum_sum] <;> rfl
  have e_out : I.phiSum E 1 r (I.wOut mu)
      = sumTo (fun q => mul (mu.getD q zero)
          (I.phiSum E 1 r (fun g => if I.rafter q = true then I.rdW q g else zero))) I.Q :=
    rowSum_sum I.n (fun g => phi I.ws (rowOf E g) 1 r) (fun q => mu.getD q zero)
      (fun q g => if I.rafter q = true then I.rdW q g else zero) I.Q
  have e_last : I.phiSum E 0 I.lastPt (I.wLast κ)
      = sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c))
          (I.phiSum E 0 I.lastPt (I.ctW c))) I.C :=
    rowSum_sum I.n (fun g => phi I.ws (rowOf E g) 0 I.lastPt)
      (fun c => mul (κ.getD c zero) (I.bitZero c)) (fun c g => I.ctW c g) I.C
  have hreads : sumTo (fun q => mul (mu.getD q zero) (I.phiSum E (I.off q) r (I.rdW q))) I.Q
      = add (sumTo (fun q => mul (mu.getD q zero)
            (I.phiSum E 0 r (fun g => if I.rafter q = true then zero else I.rdW q g))) I.Q)
          (sumTo (fun q => mul (mu.getD q zero)
            (I.phiSum E 1 r (fun g => if I.rafter q = true then I.rdW q g else zero))) I.Q) := by
    rw [← sumTo_add]
    exact sumTo_congr _ (fun q _ => by
      show mul (mu.getD q zero) (I.phiSum E (I.off q) r (I.rdW q))
        = add (mul (mu.getD q zero)
            (I.phiSum E 0 r (fun g => if I.rafter q = true then zero else I.rdW q g)))
          (mul (mu.getD q zero)
            (I.phiSum E 1 r (fun g => if I.rafter q = true then I.rdW q g else zero)))
      rw [← I.read_merge E r q, left_distrib])
  have hcont : sumTo (fun c => mul (κ.getD c zero)
        (mul (I.bitZero c) (I.phiSum E 0 I.lastPt (I.ctW c)))) I.C
      = sumTo (fun c => mul (mul (κ.getD c zero) (I.bitZero c))
        (I.phiSum E 0 I.lastPt (I.ctW c))) I.C :=
    sumTo_congr _ (fun c _ => (mul_assoc _ _ _).symm)
  unfold terms target gap gapHead parityRes tierRes readRes contRes
  rw [cubeSum_append, cubeSum_append, cubeSum_append, hin, hmir, hlast, hout, e_in, e_out, e_last,
    sumTo_mul_sub, sumTo_mul_sub, sumTo_mul_sub, hreads, hcont]
  field_alg

end Defs

/-! ## What the residuals say on one-hot rows -/

section Meaning

variable {R : Type} [LawfulIntegralDomain R] (I : Cycle R) (E : Nat → Nat → Nat → R)

/-- The cycle a row's pointer decodes to. -/
def sig (a : Nat → Nat → Nat) : Fin I.T → Nat := fun g => Shared.baseOf I.ws (a g.val)

/-- The tier group of a row. -/
def tier : Fin I.T → Nat := fun g => tierOf I.bounds I.K g.val

theorem phi_row (a : Nat → Nat → Nat) (g : Nat) (hg : g < I.T)
    (hot : Base I.ws (rowOf E g) (a g)) (r : List R) (hr : r.length = I.ws.sum) :
    phi I.ws (rowOf E g) 0 r = mle (ind (active (I.sig a) g)) r := by
  have fit := Shared.baseOf_lt I.ws (a g) (fun i hi => (hot i hi).1)
  have hact : active (I.sig a) g = Shared.baseOf I.ws (a g) := dite_eq_left hg
  rw [hact, phi_eq I.ws _ _ hot 0 (Nat.two_pow_pos _) r hr, Nat.add_zero, ite_eq_left fit]
  exact (Shared.mle_ind r _ (by rw [hr]; exact fit)).symm

/-- **The parity residual is `HotwireLink.cycleCheck`** of the decoded cycles. -/
theorem parityRes_eq (hv : I.Valid) (a : Nat → Nat → Nat)
    (hot : ∀ g, g < I.T → Base I.ws (rowOf E g) (a g)) (r : List R) (hr : r.length = I.ws.sum) :
    I.parityRes E r = cycleCheck (I.sig a) r := by
  show sub (sumTo (fun g => mul (phi I.ws (rowOf E g) 0 r) (prefixTable I.T g)) (2 ^ I.n))
      (mle (prefixTable I.T) r)
    = sub (sumTo (fun g => mle (ind (active (I.sig a) g)) r) I.T) (mle (prefixTable I.T) r)
  rw [sumTo_prefix I.T (2 ^ I.n) hv.rows]
  congr 1
  exact sumTo_congr _ (fun g hg => I.phi_row E a g hg (hot g hg) r hr)

theorem tier_lt (hv : I.Valid) (hK : 0 < I.K) (g : Nat) (hg : g < I.T) :
    tierOf I.bounds I.K g < I.K := by
  have h1 := tierOf_le I.bounds I.K g
  have h2 := tierOf_low I.bounds (hv.ends hK).1 I.K g
  have h3 := (hv.ends hK).2
  apply Nat.lt_of_le_of_ne h1
  intro he
  rw [he, h3] at h2
  omega

/-- **A tier's residual is `HotwireLink.tierCheck`** of the decoded cycles. -/
theorem tierRes_eq (hv : I.Valid) (hK : 0 < I.K) (a : Nat → Nat → Nat)
    (hot : ∀ g, g < I.T → Base I.ws (rowOf E g) (a g)) (k : Nat) (hk : k < I.K) (r : List R)
    (hr : r.length = I.ws.sum) :
    I.tierRes E k r = tierCheck (I.sig a) I.tier I.bounds k r := by
  have hint : mle (interval I.bounds k) r
      = sub (mle (prefixTable (I.bounds (k + 1))) r) (mle (prefixTable (I.bounds k)) r) :=
    mle_sub _ _ _
  rw [HotwireLink.tierCheck_eq]
  show sub (sumTo (fun g => mul (phi I.ws (rowOf E g) 0 r) (interval I.bounds k g)) (2 ^ I.n))
      (mle (interval I.bounds k) r) = _
  rw [hint]
  congr 1
  refine sumTo_prefix_of I.T _ hv.rows (fun g hg => ?_) (fun g hg _ => ?_)
  · have hact : active I.tier g = tierOf I.bounds I.K g := dite_eq_left hg
    show mul (phi I.ws (rowOf E g) 0 r) (interval I.bounds k g)
      = (if active I.tier g = k then mle (ind (active (I.sig a) g)) r else zero)
    rw [hact, interval_val I.bounds hv.mono, I.phi_row E a g hg (hot g hg) r hr]
    by_cases hin : I.bounds k ≤ g ∧ g < I.bounds (k + 1)
    · rw [ite_eq_left hin,
        ite_eq_left ((tierOf_iff I.bounds hv.mono (hv.ends hK).1 I.K g k hk).mpr hin), mul_one]
    · rw [ite_eq_right hin,
        ite_eq_right (fun h => hin ((tierOf_iff I.bounds hv.mono (hv.ends hK).1 I.K g k hk).mp h)),
        LawfulCommRing.mul_zero]
  · show mul (phi I.ws (rowOf E g) 0 r) (interval I.bounds k g) = zero
    have hb : I.bounds (k + 1) ≤ g := by
      have h1 := hv.mono (k + 1) I.K hk
      have h2 := (hv.ends hK).2
      omega
    rw [interval_val I.bounds hv.mono, ite_eq_right (fun h => absurd h.2 (by omega)),
      LawfulCommRing.mul_zero]

theorem sig_lt (a : Nat → Nat → Nat) (hperm : Permutes (I.sig a)) (g : Nat) (hg : g < I.T) :
    Shared.baseOf I.ws (a g) < I.T := by
  obtain ⟨row, order, allRows⟩ := hperm
  obtain ⟨j, hj⟩ := allRows ⟨g, hg⟩
  have h := order j
  rw [hj] at h
  have hlt := j.isLt
  show I.sig a ⟨g, hg⟩ < I.T
  rw [h]
  exact hlt

theorem off_le (q : Nat) : I.off q ≤ 1 := by
  show (if I.rafter q = true then 1 else 0) ≤ 1
  by_cases h : I.rafter q = true
  · rw [ite_eq_left h]
    exact Nat.le_refl 1
  · rw [ite_eq_right h]
    exact Nat.zero_le 1

/-- The value `access_q` must have: `A_q(r) = Σ_g w_q(g) · eq(r, σ(g) + after_q)`. -/
def trueAccess (a : Nat → Nat → Nat) (q : Nat) (r : List R) : R :=
  rowSum I.n (fun g => eqTab r (Shared.baseOf I.ws (a g) + I.off q)) (I.rdW q)

/-- **On a permutation of one-hot rows, a read's row sum is `A_q(r)`.** -/
theorem readSum_eq (hv : I.Valid) (a : Nat → Nat → Nat)
    (hot : ∀ g, g < I.T → Base I.ws (rowOf E g) (a g)) (hperm : Permutes (I.sig a)) (q : Nat)
    (hq : q < I.Q) (r : List R) (hr : r.length = I.ws.sum) :
    I.phiSum E (I.off q) r (I.rdW q) = I.trueAccess a q r :=
  sumTo_congr _ (fun g _ => by
    show mul (phi I.ws (rowOf E g) (I.off q) r) (winW (I.rstart q) (I.rcount q) (eqTab (I.rlanes q)) g)
      = mul (eqTab r (Shared.baseOf I.ws (a g) + I.off q))
        (winW (I.rstart q) (I.rcount q) (eqTab (I.rlanes q)) g)
    by_cases hin : I.rstart q ≤ g ∧ g < I.rstart q + I.rcount q
    · have hg : g < I.T := by
        have := (hv.reads q hq).1
        omega
      have hσ := I.sig_lt a hperm g hg
      have hoff := I.off_le q
      have hfit := hv.fits
      have hl : I.off q < 2 ^ I.ws.sum := by omega
      have hf : Shared.baseOf I.ws (a g) + I.off q < 2 ^ I.ws.sum := by omega
      rw [phi_eq I.ws _ _ (hot g hg) (I.off q) hl r hr, ite_eq_left hf]
    · have hz : winW (I.rstart q) (I.rcount q) (eqTab (I.rlanes q)) g = zero := ite_eq_right hin
      rw [hz, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero])

/-- The continue claim of region `c` is true: its value is the extension, at the claim's point,
of the flags "bit zero, live row, not the final step". -/
def ContTrue (a : Nat → Nat → Nat) (c : Nat) : Prop :=
  I.cy c = mul (I.bitZero c)
    (rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c))

theorem lastPt_length : (I.lastPt : List R).length = I.ws.sum := by
  show ((bitsOf I.ws.sum (I.T - 1)).map (bitVal : Bool → R)).length = I.ws.sum
  rw [List.length_map, bitsOf_length]

/-- **A continue residual vanishes exactly when the claim is true**, on one-hot rows. -/
theorem contRes_zero_iff (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat)
    (hot : ∀ g, g < I.T → Base I.ws (rowOf E g) (a g)) (c : Nat) (hc : c < I.C) :
    I.contRes E c = zero ↔ I.ContTrue a c := by
  obtain ⟨h1, h3, h4⟩ := hv.conts c hc
  have hT := hv.rows
  have hfit := hv.fits
  have hN : I.cstart c + I.ccount c ≤ 2 ^ I.n := by omega
  -- the three sums over the window
  have hPS : I.phiSum E 0 I.lastPt (I.ctW c)
      = sumTo (fun k => mul (bitVal (decide (Shared.baseOf I.ws (a (I.cstart c + k)) = I.T - 1)))
          (eqTab (I.clanes c) k)) (I.ccount c) := by
    show rowSum I.n (fun g => phi I.ws (rowOf E g) 0 I.lastPt)
      (winW (I.cstart c) (I.ccount c) (eqTab (I.clanes c))) = _
    rw [rowSum_window I.n _ _ hN]
    exact sumTo_congr _ (fun k hk => by
      have hg : I.cstart c + k < I.T := by omega
      have fit := Shared.baseOf_lt I.ws (a (I.cstart c + k)) (fun i hi => (hot _ hg i hi).1)
      show mul (phi I.ws (rowOf E (I.cstart c + k)) 0 I.lastPt) (eqTab (I.clanes c) k) = _
      rw [phi_eq I.ws _ _ (hot _ hg) 0 (Nat.two_pow_pos _) I.lastPt I.lastPt_length, Nat.add_zero,
        ite_eq_left fit]
      show mul (eqTab ((bitsOf I.ws.sum (I.T - 1)).map bitVal) (Shared.baseOf I.ws (a (I.cstart c + k))))
        (eqTab (I.clanes c) k) = _
      rw [eqTab_bits I.ws.sum (I.T - 1) _ (by omega) fit]
      congr 1
      exact congrArg bitVal (decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩))
  have hNE : rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c)
      = sumTo (fun k => mul (bitVal (decide (Shared.baseOf I.ws (a (I.cstart c + k)) ≠ I.T - 1)))
          (eqTab (I.clanes c) k)) (I.ccount c) :=
    rowSum_window I.n _ _ hN _ _
  have hlive : I.live c = sumTo (fun k => eqTab (I.clanes c) k) (I.ccount c) := by
    show mle (prefixTable (I.ccount c)) (I.clanes c) = _
    rw [← sum_eq_mul_eq_mle]
    exact sumTo_prefix (I.ccount c) _ h3 (eqTab (I.clanes c))
  have hsum : add (I.phiSum E 0 I.lastPt (I.ctW c))
      (rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c))
      = I.live c := by
    rw [hPS, hNE, hlive, ← sumTo_add]
    exact sumTo_congr _ (fun k _ => by
      show add (mul (bitVal (decide (Shared.baseOf I.ws (a (I.cstart c + k)) = I.T - 1)))
            (eqTab (I.clanes c) k))
          (mul (bitVal (decide (Shared.baseOf I.ws (a (I.cstart c + k)) ≠ I.T - 1)))
            (eqTab (I.clanes c) k)) = eqTab (I.clanes c) k
      by_cases he : Shared.baseOf I.ws (a (I.cstart c + k)) = I.T - 1
      · rw [bitVal_mul_ite, bitVal_mul_ite, ite_eq_left he, ite_eq_right (fun h => h he), add_zero]
      · rw [bitVal_mul_ite, bitVal_mul_ite, ite_eq_right he, ite_eq_left he, zero_add])
  -- in characteristic 2 the residual is `cy + bit_zero · NE`
  have hres : I.contRes E c = add (I.cy c) (mul (I.bitZero c)
      (rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c))) := by
    show sub (mul (I.bitZero c) (I.phiSum E 0 I.lastPt (I.ctW c)))
      (add (I.cy c) (mul (I.bitZero c) (I.live c))) = _
    rw [← hsum, sub_char2 h2]
    have hx : ∀ b p y v : R, add (mul b p) (add y (mul b (add p v)))
        = add (add (mul b p) (mul b p)) (add y (mul b v)) := by
      intro b p y v
      field_alg
    rw [hx, add_self_char2 h2, zero_add]
  rw [hres]
  constructor
  · intro h0
    have hy : ∀ y v : R, y = add (add y v) v := fun y v => by
      rw [add_assoc, add_self_char2 h2, add_zero]
    show I.cy c = _
    rw [hy (I.cy c) (mul (I.bitZero c)
      (rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c))),
      h0, zero_add]
  · intro ht
    have ht' : I.cy c = mul (I.bitZero c)
      (rowSum I.n (fun g => bitVal (decide (Shared.baseOf I.ws (a g) ≠ I.T - 1))) (I.ctW c)) := ht
    rw [ht', add_self_char2 h2]

end Meaning

/-! ## Soundness -/

section Sound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (I : Cycle R)
  (E : Nat → Nat → Nat → R)

/-- The coins between `r` and `τ`: the tier scales, the `mu`s and `alpha`. -/
def P1 : Nat := I.K + (I.Q + I.ws.length)

/-- All coins, in the Rust's order: `r`, tier scales, `mu`, `alpha`, `τ`, continue scales, `z`. -/
def coins : Nat := I.ws.sum + (I.P1 + (I.n + (I.C + I.n)))

def sOf (p : List R) : List R := p.take I.K
def muOf (p : List R) : List R := (p.drop I.K).take I.Q
def alOf (p : List R) : List R := (p.drop I.K).drop I.Q

/-- `Rows::verify` on true openings: the rounds against the target, and the last claim against
`Σ term.at(bits, z)`. `acc r` is the prover's `access` after `r`; `P` gives the round messages
from the coins before the rounds and the row coins so far. -/
def acceptsAt (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (r p τ κ z : List R) :
    Bool :=
  decide (scRun (P (r ++ (p ++ (τ ++ κ)))) (fun _ => I.deg) []
      (I.target (acc r) r (I.sOf p) (I.muOf p) κ) z
    = some (I.terminal E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ z))

/-- The verifier on one tuple of all coins. -/
def accepts (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (u : List R) : Bool :=
  I.acceptsAt E acc P (u.take I.ws.sum) ((u.drop I.ws.sum).take I.P1)
    (((u.drop I.ws.sum).drop I.P1).take I.n) ((((u.drop I.ws.sum).drop I.P1).drop I.n).take I.C)
    ((((u.drop I.ws.sum).drop I.P1).drop I.n).drop I.C)

theorem split_eq (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (r p τ κ z : List R)
    (lp : p.length = I.P1) (lτ : τ.length = I.n) (lκ : κ.length = I.C) :
    I.acceptsAt E acc P r ((p ++ (τ ++ (κ ++ z))).take I.P1)
        (((p ++ (τ ++ (κ ++ z))).drop I.P1).take I.n)
        ((((p ++ (τ ++ (κ ++ z))).drop I.P1).drop I.n).take I.C)
        ((((p ++ (τ ++ (κ ++ z))).drop I.P1).drop I.n).drop I.C)
      = I.acceptsAt E acc P r p τ κ z := by
  rw [List.take_left' lp, List.drop_left' lp, List.take_left' lτ, List.drop_left' lτ,
    List.take_left' lκ, List.drop_left' lκ]

/-- Some residual of the gap is not zero at `r`: the parity, a tier, a read, a continue claim, or
the mirror defect of a chunk of a live row. -/
def Defect (acc : Nat → R) (r : List R) : Prop :=
  I.parityRes E r ≠ zero ∨ (∃ k, k < I.K ∧ I.tierRes E k r ≠ zero)
    ∨ (∃ q, q < I.Q ∧ I.readRes E acc q r ≠ zero) ∨ (∃ c, c < I.C ∧ I.contRes E c ≠ zero)
    ∨ (∃ i, i < I.ws.length ∧ ∃ u, u < 2 ^ I.n ∧ mirDef E I.ws I.T i u r ≠ zero)

/-- The gap before the continue scales, as a table over the rows whose extension at `τ` it is. -/
def tab (acc : Nat → R) (r p : List R) : Nat → R := fun u =>
  add (add (add (I.parityRes E r)
        (sumTo (fun k => mul ((I.sOf p).getD k zero) (I.tierRes E k r)) I.K))
      (sumTo (fun q => mul ((I.muOf p).getD q zero) (I.readRes E acc q r)) I.Q))
    (sumTo (fun i => mul ((I.alOf p).getD i zero) (mirDef E I.ws I.T i u r)) I.ws.length)

/-- The coefficients of that table's entry `u` in the tier scales, the `mu`s and `alpha`. -/
def coefs (acc : Nat → R) (r : List R) (u : Nat) : List R :=
  (List.range I.K).map (fun k => I.tierRes E k r)
    ++ ((List.range I.Q).map (fun q => I.readRes E acc q r)
    ++ (List.range I.ws.length).map (fun i => mirDef E I.ws I.T i u r))

theorem coefs_length (acc : Nat → R) (r : List R) (u : Nat) :
    (I.coefs E acc r u).length = I.P1 := by
  show ((List.range I.K).map (fun k => I.tierRes E k r)
    ++ ((List.range I.Q).map (fun q => I.readRes E acc q r)
    ++ (List.range I.ws.length).map (fun i => mirDef E I.ws I.T i u r))).length
    = I.K + (I.Q + I.ws.length)
  rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map,
    List.length_range, List.length_range, List.length_range]

theorem tab_lin (acc : Nat → R) (r p : List R) (u : Nat) :
    I.tab E acc r p u = linComb (I.parityRes E r) (I.coefs E acc r u) p := by
  unfold coefs
  rw [Wide.linComb_append, Wide.linComb_append, Shared.linComb_fun, Shared.linComb_fun,
    Shared.linComb_fun, List.length_map, List.length_range, List.length_map,
    List.length_range] <;> rfl

theorem gapHead_eq (acc : Nat → R) (r p τ : List R) :
    I.gapHead E acc r (I.sOf p) (I.muOf p) (I.alOf p) τ = mle (I.tab E acc r p) τ := by
  have hm : I.mirrorRes E r τ (I.alOf p)
      = mle (fun u => sumTo (fun i => mul ((I.alOf p).getD i zero) (mirDef E I.ws I.T i u r))
          I.ws.length) τ := by
    show linComb zero ((List.range I.ws.length).map
      (fun q => mle (fun u => mirDef E I.ws I.T q u r) τ)) (I.alOf p) = _
    rw [Wide.linComb_range,
      mle_sumTo (fun i u => mul ((I.alOf p).getD i zero) (mirDef E I.ws I.T i u r))]
    exact sumTo_congr _ (fun i _ => (mle_scale _ _ _).symm)
  show add (add (add (I.parityRes E r)
        (sumTo (fun k => mul ((I.sOf p).getD k zero) (I.tierRes E k r)) I.K))
      (sumTo (fun q => mul ((I.muOf p).getD q zero) (I.readRes E acc q r)) I.Q))
    (I.mirrorRes E r τ (I.alOf p))
    = mle (fun u => add (add (add (I.parityRes E r)
        (sumTo (fun k => mul ((I.sOf p).getD k zero) (I.tierRes E k r)) I.K))
      (sumTo (fun q => mul ((I.muOf p).getD q zero) (I.readRes E acc q r)) I.Q))
    (sumTo (fun i => mul ((I.alOf p).getD i zero) (mirDef E I.ws I.T i u r)) I.ws.length)) τ
  rw [mle_add, mle_const, hm]

/-- **The rounds.** With a nonzero gap, the rounds and the final check pass on at most
`degree · n` of the row points. -/
theorem z_count (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (r p τ κ : List R)
    (hr : r.length = I.ws.sum) (hτ : τ.length = I.n)
    (hgap : I.gap E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ κ ≠ zero) :
    ((tuples S I.n).filter (fun z => I.acceptsAt E acc P r p τ κ z)).length * S.length
      ≤ I.deg * I.n * S.length ^ I.n :=
  rows_sumcheck S hS I.n I.deg (I.terms E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ)
    (I.terms_full E _ _ _ _ _ _) (I.terms_len E _ _ _ _ _ _)
    (I.target (acc r) r (I.sOf p) (I.muOf p) κ)
    (by rw [I.cube_gap E h2 (acc r) r _ _ _ τ κ hr hτ]; exact hgap)
    (P (r ++ (p ++ (τ ++ κ)))) (fun z => I.terminal E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ z)
    (fun z hz => I.terminal_eq E h2 hv r _ _ _ τ κ z hτ hz)

/-- **After a defect at `r`.** Whatever residual is not zero, the coins after `r` on which the
verifier accepts number at most `(n + 1 + degree · n) · |S|^(rest - 1)`. -/
theorem defect_count (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (r : List R)
    (hr : r ∈ tuples S I.ws.sum) (hd : I.Defect E (acc r) r) :
    ((tuples S (I.P1 + (I.n + (I.C + I.n)))).filter (fun t =>
      I.acceptsAt E acc P r (t.take I.P1) ((t.drop I.P1).take I.n)
        (((t.drop I.P1).drop I.n).take I.C) (((t.drop I.P1).drop I.n).drop I.C))).length * S.length
      ≤ ((I.n + 1) + I.deg * I.n) * S.length ^ (I.P1 + (I.n + (I.C + I.n))) := by
  have lr := tuples_length S _ r hr
  by_cases hC : ∃ c, c < I.C ∧ I.contRes E c ≠ zero
  · -- a continue residual: its fresh scale catches it, whatever came before
    obtain ⟨c, hc, hne⟩ := hC
    refine Shared.count_weaken S _ (0 + (0 + (1 + I.deg * I.n))) _ _ (by omega) ?_
    refine count_compose S I.P1 (I.n + (I.C + I.n)) 0 _ (fun _ => false) _ (count_none S _)
      (fun p hp _ => ?_)
    refine count_compose S I.n (I.C + I.n) 0 _ (fun _ => false) _ (count_none S _)
      (fun τ hτ _ => ?_)
    have lp := tuples_length S _ p hp
    have lτ := tuples_length S _ τ hτ
    refine count_compose S I.C I.n 1 _
      (fun κ => decide (linComb (I.gapHead E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ)
        ((List.range I.C).map (I.contRes E)) κ = zero)) _ ?_ (fun κ hκ hgap => ?_)
    · have h := affine_count S hS ((List.range I.C).map (I.contRes E))
        (I.gapHead E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ)
        (Or.inr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, hne⟩)
      rwa [List.length_map, List.length_range] at h
    · have lκ := tuples_length S _ κ hκ
      have hg : I.gap E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ κ ≠ zero := by
        intro h0
        apply of_decide_eq_false hgap
        rw [Shared.linComb_fun]
        exact h0
      exact Shared.count_mono S _ _ _ _
        (fun z _ hz => by rw [← I.split_eq E acc P r p τ κ z lp lτ lκ]; exact hz)
        (I.z_count E h2 hv S hS acc P r p τ κ lr lτ hg)
  · -- no continue residual: the gap is the extension at `τ` of a table that is not zero
    have hCz : ∀ c, c < I.C → I.contRes E c = zero :=
      fun c hc => Classical.byContradiction (fun h => hC ⟨c, hc, h⟩)
    have hgapκ : ∀ p τ κ : List R, I.gap E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ κ
        = mle (I.tab E (acc r) r p) τ := fun p τ κ => by
      have hz : sumTo (fun c => mul (κ.getD c zero) (I.contRes E c)) I.C = zero :=
        sumTo_eq_zero I.C (fun c hc => by
          show mul (κ.getD c zero) (I.contRes E c) = zero
          rw [hCz c hc, LawfulCommRing.mul_zero])
      show add (I.gapHead E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ)
        (sumTo (fun c => mul (κ.getD c zero) (I.contRes E c)) I.C) = _
      rw [hz, add_zero]
      exact I.gapHead_eq E (acc r) r p τ
    obtain ⟨u0, hu0, hwit⟩ : ∃ u0, u0 < 2 ^ I.n ∧
        (I.parityRes E r ≠ zero ∨ ∃ a, a ∈ I.coefs E (acc r) r u0 ∧ a ≠ zero) := by
      rcases hd with h | ⟨k, hk, h⟩ | ⟨q, hq, h⟩ | ⟨c, hc, h⟩ | ⟨i, hi, u, hu, h⟩
      · exact ⟨0, Nat.two_pow_pos _, Or.inl h⟩
      · exact ⟨0, Nat.two_pow_pos _, Or.inr ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), h⟩⟩
      · exact ⟨0, Nat.two_pow_pos _, Or.inr ⟨_, List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)), h⟩⟩
      · exact absurd (hCz c hc) h
      · exact ⟨u, hu, Or.inr ⟨_, List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), h⟩⟩
    refine Shared.count_weaken S _ (1 + (I.n + (0 + I.deg * I.n))) _ _ (by omega) ?_
    refine count_compose S I.P1 (I.n + (I.C + I.n)) 1 _
      (fun p => allZero (I.tab E (acc r) r p) I.n) _ ?_ (fun p hp hA => ?_)
    · have h := affine_count S hS (I.coefs E (acc r) r u0) (I.parityRes E r) hwit
      rw [I.coefs_length] at h
      refine Shared.count_mono S _ _ _ _ (fun p _ hp => ?_) h
      apply decide_eq_true
      rw [← I.tab_lin]
      exact (allZero_iff _ _).mp hp u0 hu0
    · have lp := tuples_length S _ p hp
      have hex : ∃ u, u < 2 ^ I.n ∧ I.tab E (acc r) r p u ≠ zero := by
        apply Classical.byContradiction
        intro hno
        have hall : allZero (I.tab E (acc r) r p) I.n = true :=
          (allZero_iff _ _).mpr (fun u hu => Classical.byContradiction (fun h => hno ⟨u, hu, h⟩))
        rw [hall] at hA
        exact absurd hA (by decide)
      refine count_compose S I.n (I.C + I.n) I.n _
        (fun τ => decide (mle (I.tab E (acc r) r p) τ = zero)) _
        (mle_zero_count S hS _ I.n hex) (fun τ hτ hA2 => ?_)
      have lτ := tuples_length S _ τ hτ
      refine count_compose S I.C I.n 0 _ (fun _ => false) _ (count_none S _) (fun κ hκ _ => ?_)
      have lκ := tuples_length S _ κ hκ
      have hg : I.gap E (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ κ ≠ zero := by
        rw [hgapκ p τ κ]
        exact of_decide_eq_false hA2
      exact Shared.count_mono S _ _ _ _
        (fun z _ hz => by rw [← I.split_eq E acc P r p τ κ z lp lτ lκ]; exact hz)
        (I.z_count E h2 hv S hS acc P r p τ κ lr lτ hg)

/-- **One stage at `r`, then the rest.** If outside a set `A` of at most `X · |S|^(W-1)` index
points every tuple of the event `B` is accepted with a defect at its `r`, then `B` holds on at
most `(X + n + 1 + degree · n) · |S|^(coins - 1)` tuples. -/
theorem reject (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (X : Nat) (A : List R → Bool)
    (hA : ((tuples S I.ws.sum).filter A).length * S.length ≤ X * S.length ^ I.ws.sum)
    (B : List R → Bool)
    (hB : ∀ r, r ∈ tuples S I.ws.sum → A r = false →
      ∀ t, t ∈ tuples S (I.P1 + (I.n + (I.C + I.n))) → B (r ++ t) = true →
        I.accepts E acc P (r ++ t) = true ∧ I.Defect E (acc r) r) :
    ((tuples S I.coins).filter B).length * S.length
      ≤ (X + ((I.n + 1) + I.deg * I.n)) * S.length ^ I.coins := by
  refine count_compose S I.ws.sum (I.P1 + (I.n + (I.C + I.n))) X _ A B hA (fun r hr hAr => ?_)
  have lr := tuples_length S _ r hr
  by_cases hd : I.Defect E (acc r) r
  · refine Shared.count_mono S _ _ _ _ (fun t ht hBt => ?_)
      (I.defect_count E h2 hv S hS acc P r hr hd)
    have h := (hB r hr hAr t ht hBt).1
    have e : I.accepts E acc P (r ++ t)
        = I.acceptsAt E acc P r (t.take I.P1) ((t.drop I.P1).take I.n)
          (((t.drop I.P1).drop I.n).take I.C) (((t.drop I.P1).drop I.n).drop I.C) := by
      show I.acceptsAt E acc P ((r ++ t).take I.ws.sum) (((r ++ t).drop I.ws.sum).take I.P1)
        ((((r ++ t).drop I.ws.sum).drop I.P1).take I.n)
        (((((r ++ t).drop I.ws.sum).drop I.P1).drop I.n).take I.C)
        (((((r ++ t).drop I.ws.sum).drop I.P1).drop I.n).drop I.C) = _
      rw [List.take_left' lr, List.drop_left' lr]
    rw [← e]
    exact h
  · have hnil : (tuples S (I.P1 + (I.n + (I.C + I.n)))).filter (fun t => B (r ++ t)) = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht hBt => hd (hB r hr hAr t ht hBt).2)
    rw [hnil]
    simp

/-- The rows are a permutation of the cycles with one-hot pointers, every tier group covers its
own interval, and every continue claim is true. `a g` are the digits of row `g`'s pointer. -/
structure Static (a : Nat → Nat → Nat) : Prop where
  hot : ∀ g, g < I.T → Base I.ws (rowOf E g) (a g)
  perm : Permutes (I.sig a)
  tiers : 0 < I.K → TierCoverage (R := R) (I.sig a) I.tier I.bounds
  conts : ∀ c, c < I.C → I.ContTrue a c

/-- What an accepted row sum-check establishes at the index point `r`: `Static`, and every
`access` value is `A_q(r)` of the decoded cycles. -/
def Good (acc : List R → Nat → R) (r : List R) : Prop :=
  ∃ a, I.Static E a ∧ ∀ q, q < I.Q → acc r q = I.trueAccess a q r

/-- The error numerator: `2 w` (mirror, for the widest chunk) or `W` (parity or a tier at `r`),
then `n` (row point), `1` (fresh weights) and `degree · n` (rounds). -/
def numerator : Nat := max (2 * wmax I.ws) I.ws.sum + ((I.n + 1) + I.deg * I.n)

/-- **Soundness of `CycleLink`'s row sum-check.** Fixed tables, true openings, uniform coins in
the Rust's order. For any `access` as a function of `r` and any round messages, every set `B` of
coin tuples on which the verifier accepts while `Good` fails at the tuple's index point has at
most `numerator · |S|^(coins - 1)` elements. -/
theorem sound (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R) (B : List R → Bool)
    (hB : ∀ u, B u = true → I.accepts E acc P u = true ∧ ¬ I.Good E acc (u.take I.ws.sum)) :
    ((tuples S I.coins).filter B).length * S.length ≤ I.numerator * S.length ^ I.coins := by
  have hX : ∀ X, X ≤ max (2 * wmax I.ws) I.ws.sum →
      ((tuples S I.coins).filter B).length * S.length
        ≤ (X + ((I.n + 1) + I.deg * I.n)) * S.length ^ I.coins →
      ((tuples S I.coins).filter B).length * S.length ≤ I.numerator * S.length ^ I.coins :=
    fun X hXle h => Shared.count_weaken S _ _ _ _ (Nat.add_le_add_right hXle _) h
  by_cases hst : ∃ a, I.Static E a
  · -- the tables are good: only a wrong `access` is left
    obtain ⟨a, ha⟩ := hst
    refine hX 0 (Nat.zero_le _) (I.reject E h2 hv S hS acc P 0 (fun _ => false) (count_none S _) B
      (fun r hr _ t ht hBt => ?_))
    have lr := tuples_length S _ r hr
    obtain ⟨hacc, hng⟩ := hB _ hBt
    rw [List.take_left' lr] at hng
    refine ⟨hacc, Or.inr (Or.inr (Or.inl ?_))⟩
    have hex : ∃ q, q < I.Q ∧ acc r q ≠ I.trueAccess a q r :=
      Classical.byContradiction (fun hno => hng ⟨a, ha, fun q hq =>
        Classical.byContradiction (fun h => hno ⟨q, hq, h⟩)⟩)
    obtain ⟨q, hq, hne⟩ := hex
    refine ⟨q, hq, fun h0 => hne ?_⟩
    have hsub : sub (I.phiSum E (I.off q) r (I.rdW q)) (acc r q) = zero := h0
    rw [← eq_of_sub_eq_zero hsub]
    exact I.readSum_eq E hv a ha.hot ha.perm q hq r lr
  · have hnst : ∀ a, ¬ I.Static E a := fun a h => hst ⟨a, h⟩
    by_cases hoh : ∀ g, g < I.T → ∀ i, i < I.ws.length → OneHot (E i g) (I.ws.getD i 0)
    · have hex : ∀ g, ∃ as, g < I.T → Base I.ws (rowOf E g) as := fun g => by
        by_cases hg : g < I.T
        · obtain ⟨as, h⟩ := exists_base I.ws (rowOf E g) (hoh g hg)
          exact ⟨as, fun _ => h⟩
        · exact ⟨fun _ => 0, fun h => absurd h hg⟩
      obtain ⟨a, ha⟩ : ∃ a : Nat → Nat → Nat, ∀ g, g < I.T → Base I.ws (rowOf E g) (a g) :=
        ⟨fun g => Classical.choose (hex g), fun g hg => Classical.choose_spec (hex g) hg⟩
      by_cases hperm : Permutes (I.sig a)
      · by_cases htier : 0 < I.K → TierCoverage (R := R) (I.sig a) I.tier I.bounds
        · -- a false continue claim
          have hcont : ∃ c, c < I.C ∧ ¬ I.ContTrue a c :=
            Classical.byContradiction (fun hno => hnst a ⟨ha, hperm, htier, fun c hc =>
              Classical.byContradiction (fun h => hno ⟨c, hc, h⟩)⟩)
          obtain ⟨c, hc, hcf⟩ := hcont
          exact hX 0 (Nat.zero_le _) (I.reject E h2 hv S hS acc P 0 (fun _ => false)
            (count_none S _) B (fun r hr _ t ht hBt => ⟨(hB _ hBt).1,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, fun h0 =>
                hcf ((I.contRes_zero_iff E h2 hv a ha c hc).mp h0)⟩)))⟩))
        · -- a tier group that does not cover its interval
          have hK : 0 < I.K := Classical.byContradiction (fun h => htier (fun h' => absurd h' h))
          have hbad : ¬ TierCoverage (R := R) (I.sig a) I.tier I.bounds := fun h => htier (fun _ => h)
          obtain ⟨g, j, hj⟩ : ∃ g j : Fin I.T, tierCount (I.sig a) I.tier (I.tier g) j.val
              ≠ (interval I.bounds (I.tier g) j.val : R) :=
            Classical.byContradiction (fun hn => hbad (fun g j =>
              Classical.byContradiction (fun ne => hn ⟨g, j, ne⟩)))
          have defect : sub (tierCount (I.sig a) I.tier (I.tier g) j.val)
              (interval I.bounds (I.tier g) j.val) ≠ (zero : R) := fun he => hj (eq_of_sub_eq_zero he)
          have hk : I.tier g < I.K := I.tier_lt hv hK g.val g.isLt
          refine hX I.ws.sum (Nat.le_max_right _ _) (I.reject E h2 hv S hS acc P I.ws.sum
            (fun r => decide (tierCheck (I.sig a) I.tier I.bounds (I.tier g) r = zero))
            (mle_zero_count S hS _ _
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt hv.fits), defect⟩) B
            (fun r hr hAr t ht hBt => ⟨(hB _ hBt).1, Or.inr (Or.inl ⟨I.tier g, hk, ?_⟩)⟩))
          rw [I.tierRes_eq E hv hK a ha (I.tier g) hk r (tuples_length S _ r hr)]
          exact of_decide_eq_false hAr
      · -- not a permutation of the cycles
        refine hX I.ws.sum (Nat.le_max_right _ _) (I.reject E h2 hv S hS acc P I.ws.sum
          (fun r => decide (cycleCheck (I.sig a) r = zero))
          (HotwireLink.cycleCheck_rejects S hS (I.sig a) I.ws.sum (Nat.le_of_lt hv.fits) hperm) B
          (fun r hr hAr t ht hBt => ⟨(hB _ hBt).1, Or.inl ?_⟩))
        rw [I.parityRes_eq E hv a ha r (tuples_length S _ r hr)]
        exact of_decide_eq_false hAr
    · -- a chunk of a live row that is not one-hot
      obtain ⟨g, hg, i, hi, hbad⟩ : ∃ g, g < I.T ∧ ∃ i, i < I.ws.length ∧
          ¬ OneHot (E i g) (I.ws.getD i 0) :=
        Classical.byContradiction (fun hno => hoh (fun g hg i hi =>
          Classical.byContradiction (fun h => hno ⟨g, hg, i, hi, h⟩)))
      refine hX (2 * I.ws.getD i 0)
        (Nat.le_trans (Nat.mul_le_mul_left 2 (getD_le_wmax I.ws i hi)) (Nat.le_max_left _ _))
        (I.reject E h2 hv S hS acc P _
          (fun r => decide (slotDefect E (fun i => I.ws.getD i 0) (shiftOf I.ws) i g r = zero))
          (slotDefect_count h2 S hS E _ _ I.ws.sum i g (shiftOf_le I.ws i hi) hbad) B
          (fun r hr hAr t ht hBt => ⟨(hB _ hBt).1, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i, hi, g, Nat.lt_of_lt_of_le hg hv.rows, ?_⟩)))⟩))
      rw [show mirDef E I.ws I.T i g r
        = slotDefect E (fun i => I.ws.getD i 0) (shiftOf I.ws) i g r from ite_eq_left hg]
      exact of_decide_eq_false hAr

/-- Fixed tables that pass on more tuples than the soundness allowance
have a static decoding. No claim about an individual accepting draw is
needed. The decoded permutation can then be used by `run_of_static`. -/
theorem static_of_acceptance (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R)
    (often : I.numerator * S.length ^ I.coins <
      ((tuples S I.coins).filter (I.accepts E acc P)).length * S.length) :
    ∃ a, I.Static E a := by
  apply Classical.byContradiction
  intro absent
  apply Nat.not_le_of_gt often
  refine I.sound E h2 hv S hS acc P (I.accepts E acc P) fun u hu => ⟨hu, ?_⟩
  rintro ⟨a, ha, _⟩
  exact absent ⟨a, ha⟩

end Sound

end Cycle

#assert_std_axioms Cycle.terms_full Cycle.terms_len Cycle.terminal_eq Cycle.cube_gap
  Cycle.parityRes_eq Cycle.tierRes_eq Cycle.readSum_eq Cycle.contRes_zero_iff
#assert_std_axioms Cycle.z_count Cycle.defect_count Cycle.reject Cycle.sound Cycle.static_of_acceptance

end Dsig.Piop.HotwireRows
