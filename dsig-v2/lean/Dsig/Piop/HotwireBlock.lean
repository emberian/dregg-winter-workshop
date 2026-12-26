-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireCycle

/-!
# The row sum-check of `BlockLink`, as the Rust runs it

`BlockLink::rows` in `dsig-slab/src/hotwire_link.rs` builds one `Rows` sum-check over the base
rows of contiguous memory ports. After binding the reads it draws the index point `r`, the row
point `τ`, the mirror weights `alpha` (one per chunk), one scale per distinct public length and
one scale per read. The terms are

* `mirror(r, alpha)` weighted by `[g < count] eq(τ, g)`;
* for each distinct length, `overflow(len - 1)` masked to the rows of that length at `τ`;
* for each read, `byte_address(claim bits)` on the read's window of rows (`Bases`), or
  `shifted(offset, address)` masked to the rows longer than the offset (`Shifted`).

`Block.terms`, `Block.target` and `Block.terminal` are those, `terminal_eq` says the terms at `z`
are the Rust's `Σ term.at(bits, z)` on the true bit columns, and `cube_gap` is the identity

  `Σ_g summand(g) - target = mirror(r, τ, α) + Σ_L s_L · overflow_L(τ) + Σ_q κ_q · read_q`.

`Block.sound`: unless every row is one-hot, no row's block passes the end of the address space,
and every read's claim is the true extension (`Block.Good`), the verifier accepts on at most
`(2 w + n + 1 + degree · n) · |S|^(coins - 1)` coin tuples, for any round messages.
`Good.block` is then `HotwireCarry.block_iff` on every row.
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.Twist.Shared (prodWith evalWith mulF TLen TFull)
open Dsig.Piop.HotwireCarry

/-! ## Lists of terms by index -/

section Cat

variable {R : Type} [LawfulCommRing R]

/-- `g 0 ++ ... ++ g (n - 1)`: one group of terms per index. -/
def catT (g : Nat → List (Term R)) : Nat → List (Term R)
  | 0 => []
  | n + 1 => catT g n ++ g n

theorem cubeSum_catT (g : Nat → List (Term R)) (m : Nat) : ∀ n,
    cubeSum (catT g n) m = sumTo (fun j => cubeSum (g j) m) n
  | 0 => by
    show sumTo (evalTerms ([] : List (Term R))) (2 ^ m) = zero
    exact sumTo_eq_zero _ (fun _ _ => rfl)
  | n + 1 => by
    show cubeSum (catT g n ++ g n) m = add (sumTo (fun j => cubeSum (g j) m) n) (cubeSum (g n) m)
    rw [cubeSum_append, cubeSum_catT g m n]

theorem evalMle_catT (g : Nat → List (Term R)) (z : List R) : ∀ n,
    evalMle (catT g n) z = sumTo (fun j => evalMle (g j) z) n
  | 0 => rfl
  | n + 1 => by
    show evalMle (catT g n ++ g n) z = add (sumTo (fun j => evalMle (g j) z) n) (evalMle (g n) z)
    rw [evalMle_append, evalMle_catT g z n]

theorem tfull_catT (g : Nat → List (Term R)) (h : ∀ j, TFull (g j)) : ∀ n, TFull (catT g n)
  | 0 => fun t ht => absurd ht List.not_mem_nil
  | n + 1 => Shared.tfull_append (tfull_catT g h n) (h n)

theorem tlen_catT (K : Nat) (g : Nat → List (Term R)) (h : ∀ j, TLen K (g j)) :
    ∀ n, TLen K (catT g n)
  | 0 => fun t ht => absurd ht List.not_mem_nil
  | n + 1 => Shared.tlen_append (tlen_catT K g h n) (h n)

theorem rowSum_scale (n : Nat) (F : Nat → R) (c : R) (w : Nat → R) :
    rowSum n F (fun g => mul c (w g)) = mul c (rowSum n F w) := by
  show sumTo (fun g => mul (F g) (mul c (w g))) (2 ^ n)
    = mul c (sumTo (fun g => mul (F g) (w g)) (2 ^ n))
  rw [← Shared.sumTo_scale]
  exact sumTo_congr _ (fun g _ => by
    show mul (F g) (mul c (w g)) = mul c (mul (F g) (w g))
    field_alg)

end Cat

/-! ## The instance -/

/-- The public data of one `BlockLink::rows`: the chunk widths, the `M` records among `2^n`
rows with their public lengths, the distinct lengths in the order their scales are drawn, and the
reads: `kind q = false` is `BlockRead::Bases` (a window of rows, the claim's six bit coordinates
and its row coordinates), `kind q = true` is `BlockRead::Shifted` (an offset, the address point,
the claim's point over the records). -/
structure Block (R : Type) where
  ws : List Nat
  M : Nat
  n : Nat
  len : Nat → Nat
  L : Nat
  lval : Nat → Nat
  Q : Nat
  kind : Nat → Bool
  bstart : Nat → Nat
  bcount : Nat → Nat
  bbits : Nat → List R
  blanes : Nat → List R
  soff : Nat → Nat
  saddr : Nat → List R
  spt : Nat → List R
  claim : Nat → R

namespace Block

section Defs

variable {R : Type} [LawfulIntegralDomain R] (I : Block R) (E : Nat → Nat → Nat → R)

/-- What `BlockLink::new` and `rows` check. -/
structure Valid : Prop where
  rows : I.M ≤ 2 ^ I.n
  lens : ∀ g, g < I.M → 0 < I.len g ∧ I.len g ≤ 2 ^ I.ws.sum
  cover : ∀ g, g < I.M → ∃ j, j < I.L ∧ I.lval j = I.len g
  lvals : ∀ j, j < I.L → 0 < I.lval j ∧ I.lval j ≤ 2 ^ I.ws.sum
  shifted : ∀ q, q < I.Q → I.kind q = true →
    I.soff q < 2 ^ I.ws.sum ∧ (I.saddr q).length = I.ws.sum ∧ (I.spt q).length = I.n
  bases : ∀ q, q < I.Q → I.kind q = false → I.bstart q + I.bcount q ≤ I.M
    ∧ I.bcount q ≤ 2 ^ (I.blanes q).length ∧ (I.blanes q).length ≤ I.n

/-- The rows of the `j`-th distinct length. -/
def lenMask (j : Nat) : Nat → Bool := fun g => decide (I.len g = I.lval j)

/-- The rows longer than read `q`'s offset. -/
def offMask (q : Nat) : Nat → Bool := fun g => decide (I.soff q < I.len g)

/-- `Digits::shifted`: `Body::Direct` at offset zero, `Body::Carry` otherwise. -/
def shiftedT (l : Nat) (x : List R) : List (Term R) :=
  if l = 0 then directT E I.ws x else chainT E I.ws (digits I.ws l) 0 x 0 0

/-- The weight of the `j`-th overflow term. -/
def ovW (sL τ : List R) (j : Nat) : Nat → R :=
  fun g => mul (sL.getD j zero) (maskedW (I.lenMask j) I.M (eqTab τ) g)

/-- The row weight of read `q`, without its scale. -/
def rdRow (q : Nat) : Nat → R := fun g =>
  if I.kind q = true then maskedW (I.offMask q) I.M (eqTab (I.spt q)) g
  else winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g

/-- The weight of read `q`'s term. -/
def rdW (κ : List R) (q : Nat) : Nat → R := fun g => mul (κ.getD q zero) (I.rdRow q g)

/-- The body of read `q`'s term. -/
def rdBody (q : Nat) : List (Term R) :=
  if I.kind q = true then I.shiftedT E (I.soff q) (I.saddr q) else addrT E (I.bbits q) I.ws 0 0

/-- The value of read `q`'s body on a row. -/
def rdV (q : Nat) (es : Nat → Nat → R) : R :=
  if I.kind q = true then phi I.ws es (I.soff q) (I.saddr q) else addrV (I.bbits q) I.ws 0 es

/-- **The terms of `BlockLink::rows`**, in the Rust's order. -/
def terms (r τ α sL κ : List R) : List (Term R) :=
  rterm (winW 0 I.M (eqTab τ)) (mirrorT E I.ws r α)
    ++ (catT (fun j => rterm (I.ovW sL τ j) (overflowT E I.ws (I.lval j - 1))) I.L
    ++ catT (fun q => rterm (I.rdW κ q) (I.rdBody E q)) I.Q)

/-- **The target**: `Σ_q scale_q · claim_q`. -/
def target (κ : List R) : R := sumTo (fun q => mul (κ.getD q zero) (I.claim q)) I.Q

/-- `Σ_w w.at(z)` of read `q`'s term, without its scale. -/
def rdRowAt (z : List R) (q : Nat) : R :=
  if I.kind q = true then maskedRs (I.offMask q) I.M (I.spt q) z
  else windowRs (I.blanes q) z (I.bstart q) (I.bcount q)

/-- **The terminal value** `Σ_term term.at(bits, z)` on the true bit columns `opened E z`. -/
def terminal (r τ α sL κ z : List R) : R :=
  add (mul (mirrorV I.ws r α (opened E z)) (windowRs τ z 0 I.M))
    (add (sumTo (fun j => mul (overflow I.ws (opened E z) (I.lval j - 1))
        (mul (sL.getD j zero) (maskedRs (I.lenMask j) I.M τ z))) I.L)
      (sumTo (fun q => mul (I.rdV q (opened E z)) (mul (κ.getD q zero) (I.rdRowAt z q))) I.Q))

/-- `Rows::degree`. -/
def deg : Nat := max (I.ws.length + 1) 3

theorem evalWith_shiftedT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) (l : Nat)
    (x : List R) : evalWith φ (I.shiftedT E l x) = phi I.ws es l x := by
  show evalWith φ (if l = 0 then directT E I.ws x else chainT E I.ws (digits I.ws l) 0 x 0 0) = _
  by_cases h : l = 0
  · rw [ite_eq_left h, h]
    exact evalWith_directT hφ I.ws x
  · rw [ite_eq_right h]
    exact evalWith_carryT hφ I.ws l x

theorem evalWith_rdBody {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) (q : Nat) :
    evalWith φ (I.rdBody E q) = I.rdV q es := by
  show evalWith φ (if I.kind q = true then I.shiftedT E (I.soff q) (I.saddr q)
      else addrT E (I.bbits q) I.ws 0 0)
    = (if I.kind q = true then phi I.ws es (I.soff q) (I.saddr q) else addrV (I.bbits q) I.ws 0 es)
  by_cases h : I.kind q = true
  · rw [ite_eq_left h, ite_eq_left h]
    exact I.evalWith_shiftedT E hφ _ _
  · rw [ite_eq_right h, ite_eq_right h, evalWith_addrT hφ, shift0 es]

theorem tfull_rdBody (q : Nat) : TFull (I.rdBody E q) := by
  show TFull (if I.kind q = true then
    (if I.soff q = 0 then directT E I.ws (I.saddr q)
      else chainT E I.ws (digits I.ws (I.soff q)) 0 (I.saddr q) 0 0)
    else addrT E (I.bbits q) I.ws 0 0)
  by_cases h : I.kind q = true
  · rw [ite_eq_left h]
    by_cases h0 : I.soff q = 0
    · rw [ite_eq_left h0]
      exact tfull_directT _ _
    · rw [ite_eq_right h0]
      exact tfull_chainT _ _ _ _ _ _
  · rw [ite_eq_right h]
    exact tfull_addrT _ _ _ _

theorem tlen_rdBody (q : Nat) : TLen (max I.ws.length 2) (I.rdBody E q) := by
  show TLen _ (if I.kind q = true then
    (if I.soff q = 0 then directT E I.ws (I.saddr q)
      else chainT E I.ws (digits I.ws (I.soff q)) 0 (I.saddr q) 0 0)
    else addrT E (I.bbits q) I.ws 0 0)
  by_cases h : I.kind q = true
  · rw [ite_eq_left h]
    by_cases h0 : I.soff q = 0
    · rw [ite_eq_left h0]
      exact Shared.tlen_mono (tlen_directT _ _) (Nat.le_max_left _ _)
    · rw [ite_eq_right h0]
      exact Shared.tlen_mono (tlen_chainT _ _ _ _ _ _) (Nat.le_max_left _ _)
  · rw [ite_eq_right h]
    exact Shared.tlen_mono (tlen_addrT _ _ _ _) (by omega)

theorem terms_full (r τ α sL κ : List R) : TFull (I.terms E r τ α sL κ) :=
  Shared.tfull_append (tfull_rterm (tfull_mirrorT _ _ _) _)
    (Shared.tfull_append (tfull_catT _ (fun _ => tfull_rterm (tfull_overflowT _ _) _) _)
      (tfull_catT _ (fun q => tfull_rterm (I.tfull_rdBody E q) _) _))

/-- Every term has at most `Rows::degree` factors. -/
theorem terms_len (r τ α sL κ : List R) : TLen I.deg (I.terms E r τ α sL κ) :=
  Shared.tlen_append (Shared.tlen_mono (tlen_rterm (tlen_mirrorT _ _ _) _) (Nat.le_max_right _ _))
    (Shared.tlen_append
      (tlen_catT _ _ (fun _ => Shared.tlen_mono (tlen_rterm (tlen_overflowT _ _) _)
        (Nat.le_max_left _ _)) _)
      (tlen_catT _ _ (fun q => Shared.tlen_mono (tlen_rterm (I.tlen_rdBody E q) _)
        (by show max I.ws.length 2 + 1 ≤ max (I.ws.length + 1) 3; omega)) _))

/-! ### The terminal value -/

theorem mle_rdRow (h2 : Char2 R) (hv : I.Valid) (z : List R) (hz : z.length = I.n) (q : Nat)
    (hq : q < I.Q) : mle (I.rdRow q) z = I.rdRowAt z q := by
  have hM := hv.rows
  show mle (fun g => if I.kind q = true then maskedW (I.offMask q) I.M (eqTab (I.spt q)) g
      else winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g) z
    = (if I.kind q = true then maskedRs (I.offMask q) I.M (I.spt q) z
      else windowRs (I.blanes q) z (I.bstart q) (I.bcount q))
  rw [mle_ite (I.kind q = true) (maskedW (I.offMask q) I.M (eqTab (I.spt q)))
    (winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q))) z]
  by_cases h : I.kind q = true
  · obtain ⟨_, _, h3⟩ := hv.shifted q hq h
    rw [ite_eq_left h, ite_eq_left h,
      maskedRs_eq h2 _ _ _ z (by omega) (by rw [h3]; exact hM) (by rw [hz]; exact hM)]
  · have hk : I.kind q = false := by
      cases hc : I.kind q
      · rfl
      · exact absurd hc h
    obtain ⟨h1, h3, h4⟩ := hv.bases q hq hk
    rw [ite_eq_right h, ite_eq_right h,
      window_eq h2 _ z _ _ (by omega) h3 (by rw [hz]; omega)]

/-- **The terms at `z` are the Rust's terminal value** on the true bit columns. -/
theorem terminal_eq (h2 : Char2 R) (hv : I.Valid) (r τ α sL κ z : List R)
    (hτ : τ.length = I.n) (hz : z.length = I.n) :
    evalMle (I.terms E r τ α sL κ) z = I.terminal E r τ α sL κ z := by
  have ho := reads_open E z
  have hM := hv.rows
  have hmir : mle (winW 0 I.M (eqTab τ)) z = windowRs τ z 0 I.M :=
    (window_eq h2 τ z 0 I.M (by omega) (by rw [hτ]; exact hM)
      (by rw [hz, Nat.zero_add]; exact hM)).symm
  have hov : sumTo (fun j => evalMle (rterm (I.ovW sL τ j) (overflowT E I.ws (I.lval j - 1))) z) I.L
      = sumTo (fun j => mul (overflow I.ws (opened E z) (I.lval j - 1))
          (mul (sL.getD j zero) (maskedRs (I.lenMask j) I.M τ z))) I.L :=
    sumTo_congr _ (fun j hj => by
      have hl : I.lval j - 1 < 2 ^ I.ws.sum := by
        have := hv.lvals j hj
        omega
      show evalMle (rterm (I.ovW sL τ j) (overflowT E I.ws (I.lval j - 1))) z
        = mul (overflow I.ws (opened E z) (I.lval j - 1))
          (mul (sL.getD j zero) (maskedRs (I.lenMask j) I.M τ z))
      rw [evalMle_rterm, evalWith_overflowT ho I.ws _ hl,
        maskedRs_eq h2 _ _ τ z (by omega) (by rw [hτ]; exact hM) (by rw [hz]; exact hM)]
      congr 1
      exact mle_scale _ _ _)
  have hrd : sumTo (fun q => evalMle (rterm (I.rdW κ q) (I.rdBody E q)) z) I.Q
      = sumTo (fun q => mul (I.rdV q (opened E z)) (mul (κ.getD q zero) (I.rdRowAt z q))) I.Q :=
    sumTo_congr _ (fun q hq => by
      show evalMle (rterm (I.rdW κ q) (I.rdBody E q)) z
        = mul (I.rdV q (opened E z)) (mul (κ.getD q zero) (I.rdRowAt z q))
      rw [evalMle_rterm, I.evalWith_rdBody E ho, ← I.mle_rdRow h2 hv z hz q hq]
      congr 1
      exact mle_scale _ _ _)
  unfold terms terminal
  rw [evalMle_append, evalMle_append, evalMle_rterm, evalMle_catT, evalMle_catT,
    evalWith_mirrorT ho, hmir, hov, hrd]

/-! ### The gap identity -/

/-- The batched mirror defect of the records. -/
def mirrorRes (r τ α : List R) : R := batchedDefect (mirDef E I.ws I.M) I.ws.length r τ α

/-- The overflow sum of the `j`-th distinct length at `τ`. -/
def ovSum (j : Nat) (τ : List R) : R :=
  rowSum I.n (fun g => overflow I.ws (rowOf E g) (I.lval j - 1))
    (maskedW (I.lenMask j) I.M (eqTab τ))

/-- The row sum of read `q`. -/
def rdSum (q : Nat) : R := rowSum I.n (fun g => I.rdV q (rowOf E g)) (I.rdRow q)

/-- The residual of read `q`. -/
def readRes (q : Nat) : R := sub (I.rdSum E q) (I.claim q)

/-- The weighted sum of the residuals. -/
def gap (r τ α sL κ : List R) : R :=
  add (add (I.mirrorRes E r τ α) (sumTo (fun j => mul (sL.getD j zero) (I.ovSum E j τ)) I.L))
    (sumTo (fun q => mul (κ.getD q zero) (I.readRes E q)) I.Q)

/-- **The gap identity.** For any tables, the true sum of the row summand minus the verifier's
target is the batched mirror defect, plus each length's overflow sum with its scale, plus each
read's residual with its scale. -/
theorem cube_gap (h2 : Char2 R) (hv : I.Valid) (r τ α sL κ : List R) (hr : r.length = I.ws.sum)
    (hτ : τ.length = I.n) :
    sub (cubeSum (I.terms E r τ α sL κ) I.n) (I.target κ) = I.gap E r τ α sL κ := by
  have hrow := fun g => reads_row E g
  have hmir : cubeSum (rterm (winW 0 I.M (eqTab τ)) (mirrorT E I.ws r α)) I.n
      = I.mirrorRes E r τ α := by
    rw [cubeSum_rterm _ _ _ (fun g => mirrorV I.ws r α (rowOf E g))
      (fun g => evalWith_mirrorT (hrow g) I.ws r α), ← hτ]
    exact rowSum_mirror h2 E I.ws I.M r α τ hr
  have hov : sumTo (fun j => cubeSum (rterm (I.ovW sL τ j) (overflowT E I.ws (I.lval j - 1))) I.n) I.L
      = sumTo (fun j => mul (sL.getD j zero) (I.ovSum E j τ)) I.L :=
    sumTo_congr _ (fun j hj => by
      have hl : I.lval j - 1 < 2 ^ I.ws.sum := by
        have := hv.lvals j hj
        omega
      show cubeSum (rterm (I.ovW sL τ j) (overflowT E I.ws (I.lval j - 1))) I.n
        = mul (sL.getD j zero) (I.ovSum E j τ)
      rw [cubeSum_rterm _ _ _ (fun g => overflow I.ws (rowOf E g) (I.lval j - 1))
        (fun g => evalWith_overflowT (hrow g) I.ws _ hl)]
      exact rowSum_scale _ _ _ _)
  have hrd : sumTo (fun q => cubeSum (rterm (I.rdW κ q) (I.rdBody E q)) I.n) I.Q
      = sumTo (fun q => mul (κ.getD q zero) (I.rdSum E q)) I.Q :=
    sumTo_congr _ (fun q _ => by
      show cubeSum (rterm (I.rdW κ q) (I.rdBody E q)) I.n = mul (κ.getD q zero) (I.rdSum E q)
      rw [cubeSum_rterm _ _ _ (fun g => I.rdV q (rowOf E g))
        (fun g => I.evalWith_rdBody E (hrow g) q)]
      exact rowSum_scale _ _ _ _)
  unfold terms target gap readRes
  rw [cubeSum_append, cubeSum_append, cubeSum_catT, cubeSum_catT, hmir, hov, hrd, sumTo_mul_sub]
  field_alg

end Defs

/-! ## What the residuals say on one-hot rows -/

section Meaning

variable {R : Type} [LawfulIntegralDomain R] (I : Block R) (E : Nat → Nat → Nat → R)

/-- The overflow value of row `u` when it has the `j`-th distinct length. -/
def ovDef (j : Nat) : Nat → R := fun u =>
  if u < I.M ∧ I.len u = I.lval j then overflow I.ws (rowOf E u) (I.lval j - 1) else zero

/-- **A length's overflow sum is the extension at `τ` of its rows' overflow values.** -/
theorem ovSum_eq (h2 : Char2 R) (j : Nat) (τ : List R) (hτ : τ.length = I.n) :
    I.ovSum E j τ = mle (I.ovDef E j) τ := by
  rw [← sum_eq_mul_eq_mle, hτ]
  exact sumTo_congr _ (fun g _ => by
    show mul (overflow I.ws (rowOf E g) (I.lval j - 1)) (maskedW (I.lenMask j) I.M (eqTab τ) g)
      = mul (eqTab τ g)
        (if g < I.M ∧ I.len g = I.lval j then overflow I.ws (rowOf E g) (I.lval j - 1) else zero)
    rw [maskedW_eq h2]
    by_cases hc : g < I.M ∧ I.len g = I.lval j
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, decide_eq_true hc.2⟩, mul_comm]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, of_decide_eq_true h.2⟩),
        LawfulCommRing.mul_zero, LawfulCommRing.mul_zero])

/-- The bits of a word index against the claim's bit weights: bit `t` of the word index is bit
`3 + t` of the byte address. -/
def bitsAt (pt : List R) (W b : Nat) : R :=
  sumTo (fun t => if b.testBit t = true then eqTab pt (3 + t) else zero) W

/-- The true value of a `Shifted` claim: the extension over the records of
`[offset < len] · eq(address, base + offset)`. -/
def shTrue (a : Nat → Nat → Nat) (q : Nat) : R :=
  rowSum I.n (fun g => if I.soff q < I.len g then
      eqTab (I.saddr q) (Shared.baseOf I.ws (a g) + I.soff q) else zero)
    (winW 0 I.M (eqTab (I.spt q)))

/-- The true value of a `Bases` claim: the extension, over the bits and the window's rows, of
the byte addresses of the bases. -/
def baTrue (a : Nat → Nat → Nat) (q : Nat) : R :=
  rowSum I.n (fun g => bitsAt (I.bbits q) I.ws.sum (Shared.baseOf I.ws (a g)))
    (winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)))

def trueClaim (a : Nat → Nat → Nat) (q : Nat) : R :=
  if I.kind q = true then I.shTrue a q else I.baTrue a q

/-- A row whose block ends inside the address space. -/
theorem fit_of_overflow (a : Nat → Nat → Nat) (g : Nat)
    (hot : Base I.ws (rowOf E g) (a g))
    (hfit : overflow I.ws (rowOf E g) (I.len g - 1) = zero) :
    Shared.baseOf I.ws (a g) + (I.len g - 1) < 2 ^ I.ws.sum := by
  rw [overflow_eq _ _ _ hot] at hfit
  apply Classical.byContradiction
  intro hn
  rw [ite_eq_right hn] at hfit
  exact LawfulIntegralDomain.zero_ne_one hfit.symm

/-- **On one-hot rows that fit, a read's row sum is the true value of its claim.** -/
theorem rdSum_eq (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat)
    (hot : ∀ g, g < I.M → Base I.ws (rowOf E g) (a g))
    (hfit : ∀ g, g < I.M → overflow I.ws (rowOf E g) (I.len g - 1) = zero) (q : Nat)
    (hq : q < I.Q) : I.rdSum E q = I.trueClaim a q := by
  by_cases hk : I.kind q = true
  · obtain ⟨h1, h2', _⟩ := hv.shifted q hq hk
    show _ = (if I.kind q = true then I.shTrue a q else I.baTrue a q)
    rw [ite_eq_left hk]
    exact sumTo_congr _ (fun g _ => by
      show mul (if I.kind q = true then phi I.ws (rowOf E g) (I.soff q) (I.saddr q)
            else addrV (I.bbits q) I.ws 0 (rowOf E g))
          (if I.kind q = true then maskedW (I.offMask q) I.M (eqTab (I.spt q)) g
            else winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g)
        = mul (if I.soff q < I.len g then
            eqTab (I.saddr q) (Shared.baseOf I.ws (a g) + I.soff q) else zero)
          (winW 0 I.M (eqTab (I.spt q)) g)
      rw [ite_eq_left hk, ite_eq_left hk, maskedW_eq h2, winW_zero]
      by_cases hg : g < I.M
      · by_cases ho : I.soff q < I.len g
        · have hb := I.fit_of_overflow E a g (hot g hg) (hfit g hg)
          have hf : Shared.baseOf I.ws (a g) + I.soff q < 2 ^ I.ws.sum := by omega
          rw [ite_eq_left ⟨hg, decide_eq_true ho⟩, ite_eq_left ho, ite_eq_left hg,
            phi_eq I.ws _ _ (hot g hg) (I.soff q) h1 (I.saddr q) h2', ite_eq_left hf]
        · rw [ite_eq_right (fun h => ho (of_decide_eq_true h.2)), ite_eq_right ho,
            LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]
      · rw [ite_eq_right (fun h => hg h.1), ite_eq_right hg, LawfulCommRing.mul_zero,
          LawfulCommRing.mul_zero])
  · have hk' : I.kind q = false := by
      cases hc : I.kind q
      · rfl
      · exact absurd hc hk
    obtain ⟨h1, _, _⟩ := hv.bases q hq hk'
    show _ = (if I.kind q = true then I.shTrue a q else I.baTrue a q)
    rw [ite_eq_right hk]
    exact sumTo_congr _ (fun g _ => by
      show mul (if I.kind q = true then phi I.ws (rowOf E g) (I.soff q) (I.saddr q)
            else addrV (I.bbits q) I.ws 0 (rowOf E g))
          (if I.kind q = true then maskedW (I.offMask q) I.M (eqTab (I.spt q)) g
            else winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g)
        = mul (bitsAt (I.bbits q) I.ws.sum (Shared.baseOf I.ws (a g)))
          (winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g)
      rw [ite_eq_right hk, ite_eq_right hk]
      by_cases hin : I.bstart q ≤ g ∧ g < I.bstart q + I.bcount q
      · have hg : g < I.M := by omega
        rw [addrV_base (I.bbits q) I.ws 0 _ _ (hot g hg)]
        rfl
      · have hz : winW (I.bstart q) (I.bcount q) (eqTab (I.blanes q)) g = zero := ite_eq_right hin
        rw [hz, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero])

/-- **What an accepted `BlockLink` establishes**: every record's row is one-hot with digits
`a g`, its block of `len g` words ends inside the address space, and every read's claim is the
true extension over the records. -/
structure Good (a : Nat → Nat → Nat) : Prop where
  hot : ∀ g, g < I.M → Base I.ws (rowOf E g) (a g)
  fits : ∀ g, g < I.M → overflow I.ws (rowOf E g) (I.len g - 1) = zero
  reads : ∀ q, q < I.Q → I.claim q = I.trueClaim a q

/-- **Every word of every record's block**: `HotwireCarry.block_iff` on each row. One base and
one last-offset check give the indicator of every word `base + l`, `l < len`, at any point. -/
theorem Good.block {a : Nat → Nat → Nat} (h : I.Good E a) (g : Nat) (hg : g < I.M) (r : List R)
    (hr : r.length = I.ws.sum) (l : Nat) (hl : l < I.len g) :
    Shared.baseOf I.ws (a g) + l < 2 ^ I.ws.sum ∧
      phi I.ws (rowOf E g) l r = eqTab r (Shared.baseOf I.ws (a g) + l) :=
  (block_iff (Ne.symm LawfulIntegralDomain.zero_ne_one) I.ws _ _ (h.hot g hg) (I.len g) r hr).mp
    (h.fits g hg) l hl

end Meaning

/-! ## Soundness -/

section Sound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (I : Block R)
  (E : Nat → Nat → Nat → R)

/-- The coins after `τ`: `alpha`, the length scales, the read scales. -/
def P2 : Nat := I.ws.length + (I.L + I.Q)

/-- All coins, in the Rust's order: `r`, `τ`, `alpha`, length scales, read scales, `z`. -/
def coins : Nat := I.ws.sum + (I.n + (I.P2 + I.n))

def alOf (p : List R) : List R := p.take I.ws.length
def slOf (p : List R) : List R := (p.drop I.ws.length).take I.L
def kOf (p : List R) : List R := (p.drop I.ws.length).drop I.L

/-- `Rows::verify` on true openings. `P` gives the round messages from the coins before the
rounds and the row coins so far. -/
def acceptsAt (P : List R → List R → UniPoly R) (r τ p z : List R) : Bool :=
  decide (scRun (P (r ++ (τ ++ p))) (fun _ => I.deg) [] (I.target (I.kOf p)) z
    = some (I.terminal E r τ (I.alOf p) (I.slOf p) (I.kOf p) z))

/-- The verifier on one tuple of all coins. -/
def accepts (P : List R → List R → UniPoly R) (u : List R) : Bool :=
  I.acceptsAt E P (u.take I.ws.sum) ((u.drop I.ws.sum).take I.n)
    (((u.drop I.ws.sum).drop I.n).take I.P2) (((u.drop I.ws.sum).drop I.n).drop I.P2)

theorem split_eq (P : List R → List R → UniPoly R) (r τ p z : List R) (lr : r.length = I.ws.sum)
    (lτ : τ.length = I.n) (lp : p.length = I.P2) :
    I.accepts E P (r ++ (τ ++ (p ++ z))) = I.acceptsAt E P r τ p z := by
  show I.acceptsAt E P ((r ++ (τ ++ (p ++ z))).take I.ws.sum)
    (((r ++ (τ ++ (p ++ z))).drop I.ws.sum).take I.n)
    ((((r ++ (τ ++ (p ++ z))).drop I.ws.sum).drop I.n).take I.P2)
    ((((r ++ (τ ++ (p ++ z))).drop I.ws.sum).drop I.n).drop I.P2) = _
  rw [List.take_left' lr, List.drop_left' lr, List.take_left' lτ, List.drop_left' lτ,
    List.take_left' lp, List.drop_left' lp]

/-- The coefficients of the gap in `alpha`, the length scales and the read scales. -/
def coefs (r τ : List R) : List R :=
  (List.range I.ws.length).map (fun i => mle (fun u => mirDef E I.ws I.M i u r) τ)
    ++ ((List.range I.L).map (fun j => I.ovSum E j τ) ++ (List.range I.Q).map (fun q => I.readRes E q))

theorem coefs_length (r τ : List R) : (I.coefs E r τ).length = I.P2 := by
  show ((List.range I.ws.length).map (fun i => mle (fun u => mirDef E I.ws I.M i u r) τ)
    ++ ((List.range I.L).map (fun j => I.ovSum E j τ)
    ++ (List.range I.Q).map (fun q => I.readRes E q))).length = I.ws.length + (I.L + I.Q)
  rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map,
    List.length_range, List.length_range, List.length_range]

theorem gap_lin (r τ p : List R) :
    I.gap E r τ (I.alOf p) (I.slOf p) (I.kOf p) = linComb zero (I.coefs E r τ) p := by
  have hm : I.mirrorRes E r τ (I.alOf p)
      = add zero (sumTo (fun i => mul ((I.alOf p).getD i zero)
          (mle (fun u => mirDef E I.ws I.M i u r) τ)) I.ws.length) :=
    Shared.linComb_fun zero _ _ _
  show add (add (I.mirrorRes E r τ (I.alOf p))
      (sumTo (fun j => mul ((I.slOf p).getD j zero) (I.ovSum E j τ)) I.L))
    (sumTo (fun q => mul ((I.kOf p).getD q zero) (I.readRes E q)) I.Q) = _
  unfold coefs
  rw [hm, Wide.linComb_append, Wide.linComb_append, Shared.linComb_fun, Shared.linComb_fun,
    Shared.linComb_fun, List.length_map, List.length_range, List.length_map,
    List.length_range] <;> rfl

/-- Some coefficient of the gap is not zero at `(r, τ)`. -/
def Defect (r τ : List R) : Prop :=
  (∃ i, i < I.ws.length ∧ mle (fun u => mirDef E I.ws I.M i u r) τ ≠ zero)
    ∨ (∃ j, j < I.L ∧ I.ovSum E j τ ≠ zero) ∨ (∃ q, q < I.Q ∧ I.readRes E q ≠ zero)

/-- **The rounds.** With a nonzero gap, the rounds and the final check pass on at most
`degree · n` of the row points. -/
theorem z_count (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (P : List R → List R → UniPoly R) (r τ p : List R) (hr : r.length = I.ws.sum)
    (hτ : τ.length = I.n) (hgap : I.gap E r τ (I.alOf p) (I.slOf p) (I.kOf p) ≠ zero) :
    ((tuples S I.n).filter (fun z => I.acceptsAt E P r τ p z)).length * S.length
      ≤ I.deg * I.n * S.length ^ I.n :=
  rows_sumcheck S hS I.n I.deg (I.terms E r τ (I.alOf p) (I.slOf p) (I.kOf p))
    (I.terms_full E _ _ _ _ _) (I.terms_len E _ _ _ _ _) (I.target (I.kOf p))
    (by rw [I.cube_gap E h2 hv r τ _ _ _ hr hτ]; exact hgap)
    (P (r ++ (τ ++ p))) (fun z => I.terminal E r τ (I.alOf p) (I.slOf p) (I.kOf p) z)
    (fun z hz => I.terminal_eq E h2 hv r τ _ _ _ z hτ hz)

/-- **Two stages, then the rest.** If outside a set `A` of at most `X · |S|^(W-1)` index points,
and then outside a set `A2 r` of at most `Y · |S|^(n-1)` row points, some coefficient of the gap
is not zero, the verifier accepts on at most `(X + Y + 1 + degree · n) · |S|^(coins - 1)`
tuples. -/
theorem reject (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (P : List R → List R → UniPoly R) (X Y : Nat) (A : List R → Bool)
    (hA : ((tuples S I.ws.sum).filter A).length * S.length ≤ X * S.length ^ I.ws.sum)
    (A2 : List R → List R → Bool)
    (hA2 : ∀ r, r ∈ tuples S I.ws.sum → A r = false →
      ((tuples S I.n).filter (A2 r)).length * S.length ≤ Y * S.length ^ I.n)
    (hD : ∀ r, r ∈ tuples S I.ws.sum → A r = false → ∀ τ, τ ∈ tuples S I.n → A2 r τ = false →
      I.Defect E r τ) :
    ((tuples S I.coins).filter (I.accepts E P)).length * S.length
      ≤ (X + (Y + (1 + I.deg * I.n))) * S.length ^ I.coins := by
  refine count_compose S I.ws.sum (I.n + (I.P2 + I.n)) X _ A _ hA (fun r hr hAr => ?_)
  refine count_compose S I.n (I.P2 + I.n) Y _ (A2 r) _ (hA2 r hr hAr) (fun τ hτ hAτ => ?_)
  have lr := tuples_length S _ r hr
  have lτ := tuples_length S _ τ hτ
  have hd := hD r hr hAr τ hτ hAτ
  refine count_compose S I.P2 I.n 1 _
    (fun p => decide (linComb zero (I.coefs E r τ) p = zero)) _ ?_ (fun p hp hne => ?_)
  · have hw : ∃ a, a ∈ I.coefs E r τ ∧ a ≠ zero := by
      rcases hd with ⟨i, hi, h⟩ | ⟨j, hj, h⟩ | ⟨q, hq, h⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), h⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), h⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)), h⟩
    have h := affine_count S hS (I.coefs E r τ) zero (Or.inr hw)
    rwa [I.coefs_length] at h
  · have lp := tuples_length S _ p hp
    have hg : I.gap E r τ (I.alOf p) (I.slOf p) (I.kOf p) ≠ zero := by
      rw [I.gap_lin]
      exact of_decide_eq_false hne
    exact Shared.count_mono S _ _ _ _
      (fun z _ hz => by rw [← I.split_eq E P r τ p z lr lτ lp]; exact hz)
      (I.z_count E h2 hv S hS P r τ p lr lτ hg)

/-- The error numerator: `2 w` (mirror, for the widest chunk), `n` (row point), `1` (fresh
weights), `degree · n` (rounds). -/
def numerator : Nat := 2 * wmax I.ws + (I.n + (1 + I.deg * I.n))

/-- **Soundness of `BlockLink`'s row sum-check.** Fixed tables, true openings, uniform coins in
the Rust's order. Unless the tables are `Good`, for any round messages the verifier accepts on at
most `numerator · |S|^(coins - 1)` coin tuples. -/
theorem sound (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (P : List R → List R → UniPoly R) (hbad : ¬ ∃ a, I.Good E a) :
    ((tuples S I.coins).filter (I.accepts E P)).length * S.length
      ≤ I.numerator * S.length ^ I.coins := by
  have hXY : ∀ X Y, X ≤ 2 * wmax I.ws → Y ≤ I.n →
      ((tuples S I.coins).filter (I.accepts E P)).length * S.length
        ≤ (X + (Y + (1 + I.deg * I.n))) * S.length ^ I.coins →
      ((tuples S I.coins).filter (I.accepts E P)).length * S.length
        ≤ I.numerator * S.length ^ I.coins :=
    fun X Y hX hY h => Shared.count_weaken S _ _ _ _
      (Nat.add_le_add hX (Nat.add_le_add_right hY _)) h
  by_cases hoh : ∀ g, g < I.M → ∀ i, i < I.ws.length → OneHot (E i g) (I.ws.getD i 0)
  · have hex : ∀ g, ∃ as, g < I.M → Base I.ws (rowOf E g) as := fun g => by
      by_cases hg : g < I.M
      · obtain ⟨as, h⟩ := exists_base I.ws (rowOf E g) (hoh g hg)
        exact ⟨as, fun _ => h⟩
      · exact ⟨fun _ => 0, fun h => absurd h hg⟩
    obtain ⟨a, ha⟩ : ∃ a : Nat → Nat → Nat, ∀ g, g < I.M → Base I.ws (rowOf E g) (a g) :=
      ⟨fun g => Classical.choose (hex g), fun g hg => Classical.choose_spec (hex g) hg⟩
    by_cases hfit : ∀ g, g < I.M → overflow I.ws (rowOf E g) (I.len g - 1) = zero
    · -- a false read claim
      have hrd : ∃ q, q < I.Q ∧ I.claim q ≠ I.trueClaim a q :=
        Classical.byContradiction (fun hno => hbad ⟨a, ha, hfit, fun q hq =>
          Classical.byContradiction (fun h => hno ⟨q, hq, h⟩)⟩)
      obtain ⟨q, hq, hne⟩ := hrd
      refine hXY 0 0 (Nat.zero_le _) (Nat.zero_le _) (I.reject E h2 hv S hS P 0 0 (fun _ => false)
        (count_none S _) (fun _ _ => false) (fun _ _ _ => count_none S _)
        (fun r _ _ τ _ _ => Or.inr (Or.inr ⟨q, hq, fun h0 => hne ?_⟩)))
      have hsub : sub (I.rdSum E q) (I.claim q) = zero := h0
      rw [← eq_of_sub_eq_zero hsub]
      exact I.rdSum_eq E h2 hv a ha hfit q hq
    · -- a block that passes the end of the address space
      obtain ⟨g, hg, hov⟩ : ∃ g, g < I.M ∧ overflow I.ws (rowOf E g) (I.len g - 1) ≠ zero :=
        Classical.byContradiction (fun hno => hfit (fun g hg =>
          Classical.byContradiction (fun h => hno ⟨g, hg, h⟩)))
      obtain ⟨j, hj, hlv⟩ := hv.cover g hg
      have hdef : I.ovDef E j g ≠ zero := by
        show (if g < I.M ∧ I.len g = I.lval j then overflow I.ws (rowOf E g) (I.lval j - 1)
          else zero) ≠ zero
        rw [ite_eq_left ⟨hg, hlv.symm⟩, hlv]
        exact hov
      refine hXY 0 I.n (Nat.zero_le _) (Nat.le_refl _) (I.reject E h2 hv S hS P 0 I.n
        (fun _ => false) (count_none S _)
        (fun _ τ => decide (mle (I.ovDef E j) τ = zero))
        (fun _ _ _ => mle_zero_count S hS _ I.n ⟨g, Nat.lt_of_lt_of_le hg hv.rows, hdef⟩)
        (fun r _ _ τ hτ hAτ => Or.inr (Or.inl ⟨j, hj, ?_⟩)))
      rw [I.ovSum_eq E h2 j τ (tuples_length S _ τ hτ)]
      exact of_decide_eq_false hAτ
  · -- a chunk of a record's row that is not one-hot
    obtain ⟨g, hg, i, hi, hbad'⟩ : ∃ g, g < I.M ∧ ∃ i, i < I.ws.length ∧
        ¬ OneHot (E i g) (I.ws.getD i 0) :=
      Classical.byContradiction (fun hno => hoh (fun g hg i hi =>
        Classical.byContradiction (fun h => hno ⟨g, hg, i, hi, h⟩)))
    refine hXY (2 * I.ws.getD i 0) I.n (Nat.mul_le_mul_left 2 (getD_le_wmax I.ws i hi))
      (Nat.le_refl _) (I.reject E h2 hv S hS P _ I.n
        (fun r => decide (slotDefect E (fun i => I.ws.getD i 0) (shiftOf I.ws) i g r = zero))
        (slotDefect_count h2 S hS E _ _ I.ws.sum i g (shiftOf_le I.ws i hi) hbad')
        (fun r τ => decide (mle (fun u => mirDef E I.ws I.M i u r) τ = zero))
        (fun r _ hAr => mle_zero_count S hS _ I.n ⟨g, Nat.lt_of_lt_of_le hg hv.rows, by
          show mirDef E I.ws I.M i g r ≠ zero
          rw [show mirDef E I.ws I.M i g r
            = slotDefect E (fun i => I.ws.getD i 0) (shiftOf I.ws) i g r from ite_eq_left hg]
          exact of_decide_eq_false hAr⟩)
        (fun r _ _ τ _ hAτ => Or.inl ⟨i, hi, of_decide_eq_false hAτ⟩))

end Sound

end Block

#assert_std_axioms cubeSum_catT evalMle_catT rowSum_scale Block.terms_full Block.terms_len
  Block.terminal_eq Block.cube_gap Block.ovSum_eq Block.rdSum_eq Block.Good.block
#assert_std_axioms Block.z_count Block.reject Block.sound

end Dsig.Piop.HotwireRows
