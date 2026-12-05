import Hfhss.DeepSoundness
import Hfhss.DarkPouw

/-!
# Secret weights by 2-of-3 replicated sharing (`RssWeights.lean`)

Models `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rss.rs`. The owner deals
`W = W_0 + W_1 + W_2` with `W_0`, `W_1` uniform and `W_2 = W - W_0 - W_1`; custodian `p` holds
`W_p` and `S_p = W_p + W_{p+1}`. Activations are 3-way additive (`X = X_0 + X_1 + X_2`), MAC key
`Δ = Δ_0 + Δ_1 + Δ_2` with custodian `p` holding every `Δ_i` but `Δ_p` (`AuthenticatedShares.lean`).

1. **Algebra of the formulas.** The local products `Z_p = X'_p S_p + X'_{p+1} W_p` of the three
   custodians sum to `X W` for any shares, and the two zero sharings cancel
   (`rss_local_product_sum`, `rss_product_sum`, entrywise over matrices `rss_matmul_sum`, and with the
   zero sharings over matrices `rss_matmul_sum_masked`). The local
   MAC share `Δ_{p+2} W_p + Δ_{p+1} S_p` sums to `Δ W` (`rss_weight_mac_sum`). A custodian that uses
   `W_p + δ` in both its value and MAC share leaves the MAC residual `-Δ_p δ`, whose key part it
   does not hold (`rss_weight_copy_residual`).
2. **One custodian's view is uniform, whatever the weight.** For each custodian `c` and secret `w`,
   the map from the dealing randomness `(r_0, r_1)` and the unknown pair-seed mask `f` to `c`'s view
   (its two weight shares and the forwarded activation share `x_{c+1} + f - k`) has an explicit
   two-sided inverse (`rss_view_bijective`); hence for any two secrets there is a bijection of the
   randomness carrying one view onto the other (`rss_view_same_law`): the view under uniform
   randomness has the same law for every `(w, x_{c+1})`. The check's messages (hand-offs to the Beaver pair, the
   zero test's MAC share) are the sender's share plus a mask the receiver lacks; with them the whole view still has
   a secret-independent law (`rss_full_view_same_law`). The independence and uniformity of the masks (PRF outputs of
   pair seeds the receiver does not hold, dealt Beaver masks) is the modelling assumption, not proved here.
3. **Batched Freivalds.** The zero test of `RssBatch::verify` accepts the coin `c = (s, r)` iff
   `s^T D r = 0` for the error matrix `D`. If `D ≠ 0`, at most `2 p^(T+N-1)` coins of `GF(p)^(T+N)`
   are accepted (`freivalds_batch_count`), probability `≤ 2/p` (`freivalds_batch_sound_ratProb`);
   instantiated for `p61` (`freivalds_batch_fp61`). `rss.rs` draws one `(s_j, r_j)` per product and
   tests `Σ_j s_j^T E_j r_j`, which is `s^T D r` for the concatenated coin and the block-diagonal
   `D = diag(E_j)` (nonzero iff some `E_j` is); the coin's coordinate order there differs from
   `(s, r)` by a fixed permutation, which preserves uniformity. That correspondence is stated, not
   mechanized. The bound is not vacuous: `freivalds_batch_rejects_example` exhibits an error matrix
   and a coin the test rejects, and `freivalds_batch_zero_accepts_all` shows the honest `D = 0`
   passes every coin.
-/

namespace Hfhss.RssWeights

open Hfhss

instance : NeZero p61 := ⟨by decide⟩

/-! ## 1. Algebra -/

/-- Custodian `p`'s local product entry `x'_p (w_p + w_{p+1}) + x'_{p+1} w_p` (`rss.rs`, `gemm2_nt`
    with `S_p = W_p + W_{p+1}`). -/
def localTerm (xp xn wp wn : Fp61) : Fp61 := xp * (wp + wn) + xn * wp

/-- The nine cross terms, once each. -/
theorem rss_local_product_sum (x0 x1 x2 w0 w1 w2 : Fp61) :
    localTerm x0 x1 w0 w1 + localTerm x1 x2 w1 w2 + localTerm x2 x0 w2 w0
      = (x0 + x1 + x2) * (w0 + w1 + w2) := by
  unfold localTerm; grind

/-- The product as `rss_matmul` computes it: custodian `p` re-randomizes its activation share with
    `ζ_p = f_{p,p+1} - f_{p+2,p}`, forms `localTerm` from `x'_p`, the forwarded `x'_{p+1}` and its weight
    shares, and adds `η_p = g_{p,p+1} - g_{p+2,p}` before `auth3`. -/
theorem rss_product_sum (x0 x1 x2 w0 w1 w2 f01 f12 f20 g01 g12 g20 : Fp61) :
    (localTerm (x0 + (f01 - f20)) (x1 + (f12 - f01)) w0 w1 + (g01 - g20))
      + (localTerm (x1 + (f12 - f01)) (x2 + (f20 - f12)) w1 w2 + (g12 - g01))
      + (localTerm (x2 + (f20 - f12)) (x0 + (f01 - f20)) w2 w0 + (g20 - g12))
      = (x0 + x1 + x2) * (w0 + w1 + w2) := by
  unfold localTerm; grind

/-- Entrywise over matrices (`X_p : t × k`, `W_p : n × k`, output entry `(i, j)`): the local products
    of the three custodians sum to `(Σ X_p) (Σ W_p)^T`. -/
theorem rss_matmul_sum {t k n : Nat} (X0 X1 X2 : DarkPouw.Mat Fp61 t k) (W0 W1 W2 : DarkPouw.Mat Fp61 n k)
    (i : Fin t) (j : Fin n) :
    DarkPouw.ringSum k (fun c => localTerm (X0 i c) (X1 i c) (W0 j c) (W1 j c))
      + DarkPouw.ringSum k (fun c => localTerm (X1 i c) (X2 i c) (W1 j c) (W2 j c))
      + DarkPouw.ringSum k (fun c => localTerm (X2 i c) (X0 i c) (W2 j c) (W0 j c))
      = DarkPouw.ringSum k (fun c => (X0 i c + X1 i c + X2 i c) * (W0 j c + W1 j c + W2 j c)) := by
  rw [← DarkPouw.ringSum_add, ← DarkPouw.ringSum_add]
  exact DarkPouw.ringSum_congr (fun c => rss_local_product_sum _ _ _ _ _ _)

/-- `rss_matmul_sum` with both zero sharings as `rss_matmul` applies them: the activation shares are shifted by
    matrices `F_p` with `F_0 + F_1 + F_2 = 0` entrywise, and each output share by `G_p` with `G_0 + G_1 + G_2 = 0`
    (stated as `F_2 = -(F_0 + F_1)`, `G_2 = -(G_0 + G_1)`). -/
theorem rss_matmul_sum_masked {t k n : Nat} (X0 X1 X2 F0 F1 F2 : DarkPouw.Mat Fp61 t k)
    (W0 W1 W2 : DarkPouw.Mat Fp61 n k) (G0 G1 G2 : DarkPouw.Mat Fp61 t n)
    (hF : ∀ i c, F2 i c = -(F0 i c + F1 i c)) (hG : ∀ i j, G2 i j = -(G0 i j + G1 i j)) (i : Fin t) (j : Fin n) :
    (DarkPouw.ringSum k (fun c => localTerm (X0 i c + F0 i c) (X1 i c + F1 i c) (W0 j c) (W1 j c)) + G0 i j)
      + (DarkPouw.ringSum k (fun c => localTerm (X1 i c + F1 i c) (X2 i c + F2 i c) (W1 j c) (W2 j c)) + G1 i j)
      + (DarkPouw.ringSum k (fun c => localTerm (X2 i c + F2 i c) (X0 i c + F0 i c) (W2 j c) (W0 j c)) + G2 i j)
      = DarkPouw.ringSum k (fun c => (X0 i c + X1 i c + X2 i c) * (W0 j c + W1 j c + W2 j c)) := by
  let Y0 : DarkPouw.Mat Fp61 t k := fun i c => X0 i c + F0 i c
  let Y1 : DarkPouw.Mat Fp61 t k := fun i c => X1 i c + F1 i c
  let Y2 : DarkPouw.Mat Fp61 t k := fun i c => X2 i c + F2 i c
  have hm := rss_matmul_sum Y0 Y1 Y2 W0 W1 W2 i j
  have hs : DarkPouw.ringSum k (fun c => (Y0 i c + Y1 i c + Y2 i c) * (W0 j c + W1 j c + W2 j c))
      = DarkPouw.ringSum k (fun c => (X0 i c + X1 i c + X2 i c) * (W0 j c + W1 j c + W2 j c)) :=
    DarkPouw.ringSum_congr (fun c => by
      have h := hF i c
      show ((X0 i c + F0 i c) + (X1 i c + F1 i c) + (X2 i c + F2 i c)) * _ = _
      rw [h]; grind)
  have hg := hG i j
  generalize hA : DarkPouw.ringSum k (fun c => localTerm (Y0 i c) (Y1 i c) (W0 j c) (W1 j c)) = A at hm
  generalize hB : DarkPouw.ringSum k (fun c => localTerm (Y1 i c) (Y2 i c) (W1 j c) (W2 j c)) = B at hm
  generalize hC : DarkPouw.ringSum k (fun c => localTerm (Y2 i c) (Y0 i c) (W2 j c) (W0 j c)) = C at hm
  show (A + G0 i j) + (B + G1 i j) + (C + G2 i j) = _
  rw [← hs, ← hm, hg]
  grind

/-- Local MAC share of a replicated weight (`RssBatch::verify`): custodian `p` holds
    `Δ_{p+2} w_p + Δ_{p+1} (w_p + w_{p+1})`. -/
def weightMac (dn dnn wp wn : Fp61) : Fp61 := dnn * wp + dn * (wp + wn)

theorem rss_weight_mac_sum (Δ0 Δ1 Δ2 w0 w1 w2 : Fp61) :
    weightMac Δ1 Δ2 w0 w1 + weightMac Δ2 Δ0 w1 w2 + weightMac Δ0 Δ1 w2 w0
      = (Δ0 + Δ1 + Δ2) * (w0 + w1 + w2) := by
  unfold weightMac; grind

/-- Custodian 0 computes the MAC of its weight share with `w_0 + δ` (value share and its own MAC share); custodian 2
    still holds the dealt `w_0`. The MAC residual of the weight vector is `-Δ_0 δ`, and `Δ_0` is the key part
    custodian 0 lacks. In `rss_weight_copy` the zero test also sees a value residual (custodian 2's product term
    `X'_2 W_0` uses the dealt copy); this theorem is the MAC part alone. -/
theorem rss_weight_copy_residual (Δ0 Δ1 Δ2 w0 w1 w2 δ : Fp61) :
    (weightMac Δ1 Δ2 (w0 + δ) w1 + weightMac Δ2 Δ0 w1 w2 + weightMac Δ0 Δ1 w2 w0)
      - (Δ0 + Δ1 + Δ2) * ((w0 + δ) + w1 + w2) = -(Δ0 * δ) := by
  unfold weightMac; grind

/-! ## 2. One custodian's view -/

/-- Custodian `c`'s weight shares `(W_c, W_{c+1})` for the dealing randomness `(r_0, r_1)` =
    `(W_0, W_1)` and `W_2 = w - r_0 - r_1`. -/
def weightView (c : Fin 3) (w : Fp61) (r : Fp61 × Fp61) : Fp61 × Fp61 :=
  match c with
  | ⟨0, _⟩ => (r.1, r.2)
  | ⟨1, _⟩ => (r.2, w - r.1 - r.2)
  | ⟨_ + 2, _⟩ => (w - r.1 - r.2, r.1)

def weightViewInv (c : Fin 3) (w : Fp61) (y : Fp61 × Fp61) : Fp61 × Fp61 :=
  match c with
  | ⟨0, _⟩ => (y.1, y.2)
  | ⟨1, _⟩ => (w - y.1 - y.2, y.1)
  | ⟨_ + 2, _⟩ => (y.2, w - y.1 - y.2)

/-- The view of `c` in one product: its two weight shares and the forwarded activation share
    `x'_{c+1} = x_{c+1} + f - k`, where `f = F(s_{c+1,c+2})` is the mask `c` does not hold and `k` the one
    it does. -/
def view (c : Fin 3) (w x k : Fp61) (rf : (Fp61 × Fp61) × Fp61) : (Fp61 × Fp61) × Fp61 :=
  (weightView c w rf.1, x + rf.2 - k)

def viewInv (c : Fin 3) (w x k : Fp61) (y : (Fp61 × Fp61) × Fp61) : (Fp61 × Fp61) × Fp61 :=
  (weightViewInv c w y.1, y.2 - x + k)

theorem rss_view_bijective (c : Fin 3) (w x k : Fp61) :
    (∀ rf, viewInv c w x k (view c w x k rf) = rf) ∧ (∀ y, view c w x k (viewInv c w x k y) = y) := by
  refine ⟨fun ⟨⟨r0, r1⟩, f⟩ => ?_, fun ⟨⟨u, v⟩, z⟩ => ?_⟩
  · match c with
    | ⟨0, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind
    | ⟨1, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind
    | ⟨_ + 2, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind
  · match c with
    | ⟨0, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind
    | ⟨1, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind
    | ⟨_ + 2, _⟩ => simp only [view, viewInv, weightView, weightViewInv, Prod.mk.injEq]; grind

/-- For any two secrets `(w, x)`, `(w', x')` the randomness map `σ = viewInv' ∘ view` is a bijection
    (inverse `viewInv ∘ view'`) carrying one view onto the other, so the view's law under uniform
    randomness does not depend on the secrets. -/
theorem rss_view_same_law (c : Fin 3) (w x w' x' k : Fp61) :
    ∃ σ τ : (Fp61 × Fp61) × Fp61 → (Fp61 × Fp61) × Fp61,
      (∀ rf, τ (σ rf) = rf) ∧ (∀ rf, σ (τ rf) = rf) ∧ (∀ rf, view c w' x' k (σ rf) = view c w x k rf) := by
  obtain ⟨h1, h2⟩ := rss_view_bijective c w x k
  obtain ⟨h1', h2'⟩ := rss_view_bijective c w' x' k
  refine ⟨fun rf => viewInv c w' x' k (view c w x k rf), fun rf => viewInv c w x k (view c w' x' k rf), ?_, ?_, ?_⟩
  · intro rf; simp only [h2', h1]
  · intro rf; simp only [h2, h1']
  · intro rf; exact h2' _

/-- The messages custodian `a` receives in `RssBatch::verify`, entry `i`: the sender's share `h i` (any function of
    the secrets and of what `a` knows) plus the sender's zero-sharing term `g i - e i`, with `g i = F(s_{d+2,d})`
    the mask `a` does not hold and `e i = F(s_{d,d+1})` the one it does (`Party::rss_handoff`; the zero test's MAC
    share has the same form). `rss_zero` adds `e - g`, i.e. the mask enters with the opposite sign; negation is a
    bijection of `Fp61`, so the statement covers it with `g` replaced by `-g`. Under `--weaken rss_mask` the message is `h i` alone, and for the shares of `W^T r`
    `h` determines `Δ_1` (`rss.rs`, `rss_curious`). -/
def handoffView {m : Nat} (h e g : Fin m → Fp61) : Fin m → Fp61 := fun i => h i + g i - e i

/-- The whole view of one product and its check: weight shares, forwarded activation share, check hand-offs. For
    any two values of the secrets (`w, x, h` against `w', x', h'`) a bijection of the randomness (dealing seeds,
    forwarding mask, hand-off masks) carries one view onto the other, so with independent uniform masks the view's
    law does not depend on the weight, the activation or the sender's shares. -/
theorem rss_full_view_same_law {m : Nat} (c : Fin 3) (w x w' x' k : Fp61) (h h' e : Fin m → Fp61) :
    ∃ σ τ : ((Fp61 × Fp61) × Fp61) × (Fin m → Fp61) → ((Fp61 × Fp61) × Fp61) × (Fin m → Fp61),
      (∀ q, τ (σ q) = q) ∧ (∀ q, σ (τ q) = q) ∧
      (∀ q, (view c w' x' k (σ q).1, handoffView h' e (σ q).2) = (view c w x k q.1, handoffView h e q.2)) := by
  obtain ⟨σ0, τ0, hl, hr, hv⟩ := rss_view_same_law c w x w' x' k
  refine ⟨fun q => (σ0 q.1, fun i => q.2 i + h i - h' i), fun q => (τ0 q.1, fun i => q.2 i - h i + h' i), ?_, ?_, ?_⟩
  · intro ⟨a, g⟩; simp only [hl, Prod.mk.injEq, true_and]; funext i; grind
  · intro ⟨a, g⟩; simp only [hr, Prod.mk.injEq, true_and]; funext i; grind
  · intro ⟨a, g⟩; simp only [hv, Prod.mk.injEq, true_and]; funext i; simp only [handoffView]; grind

/-! ## 3. Batched Freivalds -/

section Freivalds

variable {p : Nat} [NeZero p]

/-- The zero test of `RssBatch::verify` on the coin `c = (s, r)`, `s = c ∘ castAdd`, `r = c ∘ natAdd`:
    accept iff `s^T D r = 0`. -/
def batchAccept {T N : Nat} (D : DarkPouw.Mat (Fin p) T N) (c : Fin (T + N) → Fin p) : Bool :=
  decide (DarkPouw.ringSum T (fun i => c (Fin.castAdd N i) * DarkPouw.matVec D (fun j => c (Fin.natAdd T j)) i) = 0)

theorem vecSum_add (q : Nat) : ∀ (n : Nat) (f g : (Fin n → Fin q) → Nat),
    DarkPouw.vecSum q n (fun v => f v + g v) = DarkPouw.vecSum q n f + DarkPouw.vecSum q n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show DarkPouw.natSum q (fun x => DarkPouw.vecSum q n (fun w => f (DarkPouw.vcons x w) + g (DarkPouw.vcons x w))) = _
    rw [DarkPouw.natSum_congr (fun x => vecSum_add q n (fun w => f (DarkPouw.vcons x w)) (fun w => g (DarkPouw.vcons x w))),
      DarkPouw.natSum_add]
    rfl

theorem vecCount_or_le (q n : Nat) (P Q : (Fin n → Fin q) → Bool) :
    DarkPouw.vecCount q n (fun v => P v || Q v) ≤ DarkPouw.vecCount q n P + DarkPouw.vecCount q n Q := by
  unfold DarkPouw.vecCount
  rw [← vecSum_add]
  exact DarkPouw.vecSum_le q n _ _ (fun v => by cases h1 : P v <;> cases h2 : Q v <;> simp [h1, h2])

theorem freivalds_batch_count (hp : DarkPouw.IsPrime p) {T N : Nat} (D : DarkPouw.Mat (Fin p) T N)
    (hD : ∃ i j, D i j ≠ 0) :
    DarkPouw.vecCount p (T + N) (batchAccept D) * p ≤ 2 * p ^ (T + N) := by
  obtain ⟨i0, j0, hij⟩ := hD
  let rp : (Fin (T + N) → Fin p) → Fin N → Fin p := fun c j => c (Fin.natAdd T j)
  let sp : (Fin (T + N) → Fin p) → Fin T → Fin p := fun c i => c (Fin.castAdd N i)
  -- `R1`: the probe `r` already kills row `i0`; `R2`: it does not, and `s` kills the combination.
  let R1 : (Fin (T + N) → Fin p) → Bool := fun c => decide (DarkPouw.matVec D (rp c) i0 = 0)
  let R2 : (Fin (T + N) → Fin p) → Bool := fun c =>
    !R1 c && decide (DarkPouw.ringSum T (fun i => sp c i * DarkPouw.matVec D (rp c) i) = 0)
  have himp : ∀ c, batchAccept D c = true → (R1 c || R2 c) = true := by
    intro c hc
    cases h1 : R1 c with
    | true => rfl
    | false => simp only [R2, h1, Bool.not_false, Bool.true_and, Bool.false_or]; exact hc
  have hnat : ∀ (a : Fin N) (b : Fin T), Fin.natAdd T a ≠ Fin.castAdd N b := by
    intro a b h; have := congrArg Fin.val h; simp at this; have := b.isLt; omega
  have hc1 : DarkPouw.vecCount p (T + N) R1 * p ≤ p ^ (T + N) := by
    apply DarkPouw.vecCount_mul_le_of_coord_unique p (T + N) (Fin.natAdd T j0) R1
    intro v w hvw hv hw
    have hv0 : DarkPouw.matVec D (rp v) i0 = 0 := of_decide_eq_true hv
    have hw0 : DarkPouw.matVec D (rp w) i0 = 0 := of_decide_eq_true hw
    have hoff : ∀ k, k ≠ j0 → rp v k = rp w k := by
      intro k hk; apply hvw; intro h; apply hk
      have := congrArg Fin.val h; simp at this; exact Fin.ext this
    have hdiff : DarkPouw.ringSum N (fun k => D i0 k * (rp v k - rp w k)) = D i0 j0 * (rp v j0 - rp w j0) :=
      DarkPouw.ringSum_single N _ j0 (fun k hk => by rw [hoff k hk, DarkPouw.sub_self']; exact Lean.Grind.Semiring.mul_zero _)
    have hzero : DarkPouw.ringSum N (fun k => D i0 k * (rp v k - rp w k)) = 0 := by
      rw [DarkPouw.ringSum_congr (fun k => DarkPouw.mul_sub' (D i0 k) (rp v k) (rp w k)), DarkPouw.ringSum_sub]
      show DarkPouw.matVec D (rp v) i0 - DarkPouw.matVec D (rp w) i0 = 0
      rw [hv0, hw0]; exact DarkPouw.sub_self' _
    rw [hzero] at hdiff
    exact DarkPouw.eq_of_sub_eq_zero' (DarkPouw.fin_prime_eq_zero_of_mul hp _ _ hij hdiff.symm)
  have hc2 : DarkPouw.vecCount p (T + N) R2 * p ≤ p ^ (T + N) := by
    apply DarkPouw.vecCount_mul_le_of_coord_unique p (T + N) (Fin.castAdd N i0) R2
    intro v w hvw hv hw
    have hr : rp v = rp w := funext (fun j => hvw _ (hnat j i0))
    simp only [R2, R1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv hw
    obtain ⟨hy, hv0⟩ := hv
    obtain ⟨_, hw0⟩ := hw
    have hv0 : DarkPouw.ringSum T (fun i => sp v i * DarkPouw.matVec D (rp v) i) = 0 := of_decide_eq_true hv0
    have hw0 : DarkPouw.ringSum T (fun i => sp w i * DarkPouw.matVec D (rp w) i) = 0 := of_decide_eq_true hw0
    rw [← hr] at hw0
    have hoff : ∀ i, i ≠ i0 → sp v i = sp w i := by
      intro i hi; apply hvw; intro h; apply hi
      have := congrArg Fin.val h; simp at this; exact Fin.ext this
    have hdiff : DarkPouw.ringSum T (fun i => (sp v i - sp w i) * DarkPouw.matVec D (rp v) i)
        = (sp v i0 - sp w i0) * DarkPouw.matVec D (rp v) i0 :=
      DarkPouw.ringSum_single T _ i0 (fun i hi => by rw [hoff i hi, DarkPouw.sub_self']; exact Lean.Grind.Semiring.zero_mul _)
    have hzero : DarkPouw.ringSum T (fun i => (sp v i - sp w i) * DarkPouw.matVec D (rp v) i) = 0 := by
      rw [DarkPouw.ringSum_congr (fun i => DarkPouw.sub_mul' (sp v i) (sp w i) _), DarkPouw.ringSum_sub, hv0, hw0]
      exact DarkPouw.sub_self' _
    rw [hzero] at hdiff
    have hm : DarkPouw.matVec D (rp v) i0 * (sp v i0 - sp w i0) = 0 := by
      rw [Lean.Grind.CommSemiring.mul_comm]; exact hdiff.symm
    exact DarkPouw.eq_of_sub_eq_zero' (DarkPouw.fin_prime_eq_zero_of_mul hp _ _ hy hm)
  have hle := DarkPouw.vecCount_le_of_imp p (T + N) _ _ himp
  have hor := vecCount_or_le p (T + N) R1 R2
  calc DarkPouw.vecCount p (T + N) (batchAccept D) * p
      ≤ (DarkPouw.vecCount p (T + N) R1 + DarkPouw.vecCount p (T + N) R2) * p :=
        Nat.mul_le_mul_right p (Nat.le_trans hle hor)
    _ = DarkPouw.vecCount p (T + N) R1 * p + DarkPouw.vecCount p (T + N) R2 * p := Nat.add_mul _ _ _
    _ ≤ p ^ (T + N) + p ^ (T + N) := Nat.add_le_add hc1 hc2
    _ = 2 * p ^ (T + N) := by omega

/-- Probability form: a nonzero error passes the batched test with probability `≤ 2 / p`. -/
theorem freivalds_batch_sound_ratProb (hp : DarkPouw.IsPrime p) {T N : Nat} (D : DarkPouw.Mat (Fin p) T N)
    (hD : ∃ i j, D i j ≠ 0) :
    RatProb.le ⟨DarkPouw.vecCount p (T + N) (batchAccept D), p ^ (T + N), Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))⟩
      ⟨2, p, Nat.pos_of_ne_zero (NeZero.ne p)⟩ :=
  freivalds_batch_count hp D hD

/-- The honest case: with `D = 0` every coin is accepted (completeness of the test). -/
theorem freivalds_batch_zero_accepts_all {T N : Nat} (c : Fin (T + N) → Fin p) :
    batchAccept (fun (_ : Fin T) (_ : Fin N) => (0 : Fin p)) c = true := by
  unfold batchAccept
  apply decide_eq_true
  rw [DarkPouw.ringSum_congr (fun i => by
    show c (Fin.castAdd N i) * DarkPouw.ringSum N (fun k => (0 : Fin p) * c (Fin.natAdd T k)) = 0
    rw [DarkPouw.ringSum_congr (fun k => Lean.Grind.Semiring.zero_mul (c (Fin.natAdd T k))), DarkPouw.ringSum_zero]
    exact Lean.Grind.Semiring.mul_zero _)]
  exact DarkPouw.ringSum_zero T

end Freivalds

theorem p61_isPrime : DarkPouw.IsPrime p61 := by
  refine ⟨by decide, fun d hd2 hdp hmod => ?_⟩
  have hg := p61_is_prime d (by omega) hdp
  have hdvd : d ∣ p61 := Nat.dvd_of_mod_eq_zero hmod
  rw [Nat.gcd_eq_left hdvd] at hg
  omega

/-- `p61` instance: a nonzero error of `RssBatch::verify` passes with probability `≤ 2 / p61`. -/
theorem freivalds_batch_fp61 {T N : Nat} (D : DarkPouw.Mat Fp61 T N) (hD : ∃ i j, D i j ≠ 0) :
    DarkPouw.vecCount p61 (T + N) (batchAccept D) * p61 ≤ 2 * p61 ^ (T + N) :=
  freivalds_batch_count p61_isPrime D hD

/-- The test is not vacuous: the `1 × 1` error `D = [1]` is rejected by the coin `s = r = 1`. -/
theorem freivalds_batch_rejects_example :
    batchAccept (p := p61) (fun (_ : Fin 1) (_ : Fin 1) => (1 : Fp61)) (fun _ => 1) = false := by
  decide

end Hfhss.RssWeights

/-! ## Axiom audit: standard kernel axioms only -/

/-- info: 'Hfhss.RssWeights.rss_product_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_product_sum

/-- info: 'Hfhss.RssWeights.rss_matmul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_matmul_sum

/-- info: 'Hfhss.RssWeights.rss_weight_mac_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_weight_mac_sum

/-- info: 'Hfhss.RssWeights.rss_weight_copy_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_weight_copy_residual

/-- info: 'Hfhss.RssWeights.rss_view_same_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_view_same_law

/-- info: 'Hfhss.RssWeights.freivalds_batch_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.freivalds_batch_fp61

/-- info: 'Hfhss.RssWeights.freivalds_batch_sound_ratProb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.freivalds_batch_sound_ratProb

/-- info: 'Hfhss.RssWeights.freivalds_batch_zero_accepts_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.freivalds_batch_zero_accepts_all

/-- info: 'Hfhss.RssWeights.freivalds_batch_rejects_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.freivalds_batch_rejects_example

/-- info: 'Hfhss.RssWeights.rss_full_view_same_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_full_view_same_law

/-- info: 'Hfhss.RssWeights.rss_matmul_sum_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RssWeights.rss_matmul_sum_masked
