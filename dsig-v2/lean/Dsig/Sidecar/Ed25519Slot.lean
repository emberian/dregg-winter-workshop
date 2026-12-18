import Dsig.Sidecar.Ed25519Key
import Dsig.Sidecar.KeyTie
import Dsig.Curves.EllPrime
import Dsig.Curves.Spec
import Dsig.Sidecar.ChainSound

/-!
# `Dsig.Sidecar.Ed25519Slot` — a slot's Ed25519 signatures from the two batch proofs

The signature proof (`Ed25519Sig.circuit`, pairs of signatures) chains a running point from `O`
through `+ [z_i] R_i` to a revealed point `P`; the key proof (`Ed25519Key.circuit`, pairs of
distinct keys) chains it on from `P` through `+ [r_j] A_j` to `Q`. The verifier computes
`σ = Σ_i z_i s_i mod ℓ`, checks every `s_i < ℓ` and `Q = [σ] B` itself. The tie
(`KeyTie.tie_sound`) makes each key's limb sums the integers `Σ_{i signed by j} z_{i,a} k_{i,b}`, so
`r_j ≡ Σ_{i signed by j} z_i k_i (mod ℓ)` (`Ed25519Key.limb_sound`).

`combination_zero`: from these, `Σ_i [z_i] T_i = O` with `T_i = [s_i] B + [k_i] (-A_{key i}) - R_i`
(`Ed25519Batch.tOf`), by regrouping the keys' terms (`gsum_regroup`) and replacing scalars by
their residues modulo `ℓ`, which kills `B` and every `A_j` (`[8] A'_j = A_j`). `slot_batch_sound`
then gives `Core` of every signature by `Ed25519Batch.batch_sound`, or `z` in its counted set. The two
chains come from the verifier's chain claims (`chained_of_chainClaim`, `Dsig.Sidecar.ChainSound`), or
a chain challenge in its counted set (`ChainRoot`).
-/

namespace Dsig.Sidecar.Ed25519Slot

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Verify Dsig.Curves.EdGroup Dsig.Sidecar.Ed25519Batch
open Dsig.Curves.Edwards (F dNat)
open Dsig.Curves.Core (Core)

set_option autoImplicit false

/-! ## Sums -/

/-- `f 0 + … + f (n - 1)`. -/
def gsum (f : Nat → Aff) : Nat → Aff
  | 0 => zero
  | n + 1 => add (gsum f n) (f n)

section Sums

variable (hG : GroupLaw)
include hG

theorem gsum_on {f : Nat → Aff} (hf : ∀ i, onC (f i)) : ∀ n, onC (gsum f n)
  | 0 => zero_on
  | n + 1 => hG.add_on _ _ (gsum_on hf n) (hf n)

theorem gsum_on_lt {f : Nat → Aff} : ∀ n, (∀ i, i < n → onC (f i)) → onC (gsum f n)
  | 0, _ => zero_on
  | n + 1, hf => hG.add_on _ _ (gsum_on_lt n fun i hi => hf i (by omega)) (hf n (by omega))

theorem gsum_add {f g : Nat → Aff} (hf : ∀ i, onC (f i)) (hg : ∀ i, onC (g i)) :
    ∀ n, gsum (fun i => add (f i) (g i)) n = add (gsum f n) (gsum g n)
  | 0 => (hG.zero_add _ zero_on).symm
  | n + 1 => by
    show add (gsum _ n) (add (f n) (g n)) = add (add (gsum f n) (f n)) (add (gsum g n) (g n))
    rw [gsum_add hf hg n, add_add_add_comm hG (gsum_on hG hf n) (gsum_on hG hg n) (hf n) (hg n)]

omit hG in
theorem gsum_congr {f g : Nat → Aff} : ∀ n, (∀ i, i < n → f i = g i) → gsum f n = gsum g n
  | 0, _ => rfl
  | n + 1, h => by
    show add (gsum f n) (f n) = add (gsum g n) (g n)
    rw [gsum_congr n fun i hi => h i (by omega), h n (by omega)]

theorem gsum_zero : ∀ n, gsum (fun _ => zero) n = zero
  | 0 => rfl
  | n + 1 => by show add (gsum _ n) zero = zero; rw [gsum_zero n]; exact hG.zero_add _ zero_on

/-- Only bucket `k` is non-zero. -/
theorem gsum_single (X : Nat → Aff) (hX : ∀ j, onC (X j)) (w k : Nat) :
    ∀ m, k < m → gsum (fun j => nsmul (if k = j then w else 0) (X j)) m = nsmul w (X k)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show add (gsum _ m) (nsmul (if k = m then w else 0) (X m)) = _
    rcases Nat.lt_or_ge k m with hk | hk
    · rw [gsum_single X hX w k m hk, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ k = m by omega))]
      exact add_zero' hG (nsmul_on hG _ (hX k))
    · have e : k = m := by omega
      subst e
      rw [gsum_congr k (g := fun _ => zero) fun i hi => by rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ k = i by omega))]; rfl, gsum_zero hG,
        ite_eq_left_of_eq_true _ _ (eq_true rfl), hG.zero_add _ (nsmul_on hG _ (hX k))]

/-- `w 0 + … + w (n - 1)`. -/
def natSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum w n + w n

theorem gsum_nsmul {x : Aff} (hx : onC x) (w : Nat → Nat) :
    ∀ n, gsum (fun i => nsmul (w i) x) n = nsmul (natSum w n) x
  | 0 => rfl
  | n + 1 => by
    show add (gsum _ n) (nsmul (w n) x) = nsmul (natSum w n + w n) x
    rw [gsum_nsmul hx w n, nsmul_add hG hx]

/-- The weight of bucket `j`: `Σ_{i < n, key i = j} w i`. -/
def bucket (w key : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bucket w key j n + if key n = j then w n else 0

/-- **Regrouping by key.** `Σ_i [w_i] X_{key i} = Σ_j [Σ_{key i = j} w_i] X_j`. -/
theorem gsum_regroup (X : Nat → Aff) (hX : ∀ j, onC (X j)) (w key : Nat → Nat) (m : Nat) :
    ∀ n, (∀ i, i < n → key i < m) →
      gsum (fun i => nsmul (w i) (X (key i))) n = gsum (fun j => nsmul (bucket w key j n) (X j)) m
  | 0, _ => by
    rw [gsum_congr m (f := fun j => nsmul (bucket w key j 0) (X j)) (g := fun _ => zero) fun j _ => rfl,
      gsum_zero hG]; rfl
  | n + 1, hk => by
    show add (gsum _ n) (nsmul (w n) (X (key n))) = _
    rw [gsum_regroup X hX w key m n (fun i hi => hk i (by omega)),
      ← gsum_single hG X hX (w n) (key n) m (hk n (by omega)),
      ← gsum_add hG (fun j => nsmul_on hG _ (hX j)) (fun j => nsmul_on hG _ (hX j))]
    apply gsum_congr
    intro j _
    show add (nsmul (bucket w key j n) (X j)) (nsmul (if key n = j then w n else 0) (X j)) =
      nsmul (bucket w key j n + if key n = j then w n else 0) (X j)
    rw [nsmul_add hG (hX j)]

/-- A scalar acts through its residue modulo `ℓ` on a point `ℓ` kills. -/
theorem nsmul_mod {x : Aff} (hx : onC x) (hl : nsmul ellNat x = zero) (a : Nat) :
    nsmul a x = nsmul (a % ellNat) x := by
  conv => lhs; rw [← Nat.div_add_mod a ellNat]
  rw [nsmul_add hG hx, Nat.mul_comm, nsmul_mul hG hx, hl, nsmul_zero_pt hG, hG.zero_add _ (nsmul_on hG _ hx)]

/-- `[a] x + [a] (-x) = O`. -/
theorem nsmul_neg_cancel {x : Aff} (hx : onC x) (a : Nat) : add (nsmul a x) (nsmul a (neg x)) = zero := by
  rw [← nsmul_add_pt hG hx (neg_on hx), hG.add_comm _ _ hx (neg_on hx), hG.neg_add _ hx, nsmul_zero_pt hG]

/-- **A chain of pair copies.** Copies `c < N`: copy `0` starts at `x`, each copy starts where the
previous one ended, and copy `c`, started on the curve, adds `f (2 c) + f (2 c + 1)` to its running
point. Then every copy starts on the curve and copy `M` ends at `x + Σ_{i < 2 (M + 1)} f i`. -/
theorem chain_pairs (f : Nat → Aff) (hf : ∀ i, onC (f i)) (pin pout : Nat → Aff) (x : Aff) (hx : onC x)
    (N : Nat) (h0 : pin 0 = x) (hlink : ∀ c, c + 1 < N → pin (c + 1) = pout c)
    (hstep : ∀ c, c < N → onC (pin c) → pout c = add (pin c) (add (f (2 * c)) (f (2 * c + 1)))) :
    ∀ M, M < N → onC (pin M) ∧ pout M = add x (gsum f (2 * (M + 1)))
  | 0, hM => by
    refine ⟨h0 ▸ hx, ?_⟩
    rw [hstep 0 hM (h0 ▸ hx), h0]
    show _ = add x (add (add zero (f 0)) (f 1))
    rw [hG.zero_add _ (hf 0)]
  | M + 1, hM => by
    obtain ⟨_, ih⟩ := chain_pairs f hf pin pout x hx N h0 hlink hstep M (by omega)
    have hon : onC (pin (M + 1)) := by
      rw [hlink M hM, ih]; exact hG.add_on _ _ hx (gsum_on hG hf _)
    refine ⟨hon, ?_⟩
    rw [hstep (M + 1) hM hon, hlink M hM, ih]
    show _ = add x (add (add (gsum f (2 * (M + 1))) (f (2 * (M + 1)))) (f (2 * (M + 1) + 1)))
    rw [hG.add_assoc _ _ _ hx (gsum_on hG hf _) (hG.add_on _ _ (hf _) (hf _)),
      hG.add_assoc _ _ _ (gsum_on hG hf _) (hf _) (hf _)]

/-- Terms that are `O` past `n` do not change the sum. -/
theorem gsum_tail {f : Nat → Aff} (hf : ∀ i, onC (f i)) (n : Nat) :
    ∀ N, n ≤ N → (∀ i, n ≤ i → i < N → f i = zero) → gsum f N = gsum f n
  | 0, h, _ => by rw [show n = 0 by omega]
  | N + 1, h, hz => by
    rcases Nat.lt_or_ge n (N + 1) with hl | hl
    · show add (gsum f N) (f N) = _
      rw [hz N (by omega) (by omega), add_zero' hG (gsum_on hG hf N),
        gsum_tail hf n N (by omega) fun i h1 h2 => hz i h1 (by omega)]
    · rw [show n = N + 1 by omega]

end Sums

/-! ## The combination -/

/-- **The combination vanishes.** Signatures `i < n` with nonce points `R i`, keys `key i < m`,
scalars `s i`, challenges `k i` and coefficients `z i`; keys `j < m` with points `A j` and ladder
scalars `r j`. If every `A j` and `R i` is `[8]` of a curve point, `P = Σ_i [z_i] R_i` (the
signature chain), `Q = P + Σ_j [r_j] A_j` (the key chain), `r_j ≡ Σ_{key i = j} z_i k_i` and
`σ ≡ Σ_i z_i s_i (mod ℓ)` and `Q = [σ] B`, then `Σ_i [z_i] T_i = O`. -/
theorem combination_zero (hG : GroupLaw) (n m : Nat) (R A : Nat → Aff) (key s k z r : Nat → Nat)
    (σ : Nat) (P Q : Aff) (hkey : ∀ i, i < n → key i < m)
    (hR : ∀ i, ∃ a, onC a ∧ nsmul 8 a = R i) (hA : ∀ j, ∃ a, onC a ∧ nsmul 8 a = A j)
    (hP : P = gsum (fun i => nsmul (z i) (R i)) n)
    (hQ : Q = add P (gsum (fun j => nsmul (r j) (A j)) m))
    (hr : ∀ j, j < m → r j % ellNat = bucket (fun i => z i * k i) key j n % ellNat)
    (hσ : σ % ellNat = natSum (fun i => z i * s i) n % ellNat)
    (hB : Q = nsmul σ Baff) :
    wsum z (fun i => tOf (A (key i)) (R i) (s i) (k i)) n = zero := by
  have onR : ∀ i, onC (R i) := fun i => by obtain ⟨a, ha, e⟩ := hR i; rw [← e]; exact nsmul_on hG 8 ha
  have onA : ∀ j, onC (A j) := fun j => by obtain ⟨a, ha, e⟩ := hA j; rw [← e]; exact nsmul_on hG 8 ha
  have kA : ∀ j, nsmul ellNat (A j) = zero := fun j => by
    obtain ⟨a, ha, e⟩ := hA j; rw [← e]; exact ell_of_eight hG ha
  have onNA : ∀ j, onC (neg (A j)) := fun j => neg_on (onA j)
  have onNR : ∀ i, onC (neg (R i)) := fun i => neg_on (onR i)
  -- split each term
  let fB : Nat → Aff := fun i => nsmul (z i * s i) Baff
  let fA : Nat → Aff := fun i => nsmul (z i * k i) (neg (A (key i)))
  let fR : Nat → Aff := fun i => nsmul (z i) (neg (R i))
  have oB : ∀ i, onC (fB i) := fun i => nsmul_on hG _ Baff_on
  have oA : ∀ i, onC (fA i) := fun i => nsmul_on hG _ (onNA _)
  have oR : ∀ i, onC (fR i) := fun i => nsmul_on hG _ (onNR i)
  have hsplit : wsum z (fun i => tOf (A (key i)) (R i) (s i) (k i)) n =
      gsum (fun i => add (add (fB i) (fA i)) (fR i)) n := by
    have : ∀ n', wsum z (fun i => tOf (A (key i)) (R i) (s i) (k i)) n' =
        gsum (fun i => nsmul (z i) (tOf (A (key i)) (R i) (s i) (k i))) n' := by
      intro n'; induction n' with
      | zero => rfl
      | succ n' ih => show add _ _ = add _ _; rw [ih]
    rw [this]
    apply gsum_congr
    intro i _
    unfold tOf
    rw [nsmul_add_pt hG (hG.add_on _ _ (nsmul_on hG _ Baff_on) (nsmul_on hG _ (onNA _))) (onNR i),
      nsmul_add_pt hG (nsmul_on hG _ Baff_on) (nsmul_on hG _ (onNA _)), ← nsmul_mul hG Baff_on,
      ← nsmul_mul hG (onNA _)]
  rw [hsplit, gsum_add hG (fun i => hG.add_on _ _ (oB i) (oA i)) oR, gsum_add hG oB oA]
  -- the base point's part is `Q`
  have hBpart : gsum fB n = Q := by
    rw [gsum_nsmul hG Baff_on, nsmul_mod hG Baff_on hG.base_ell, ← hσ, ← nsmul_mod hG Baff_on hG.base_ell, hB]
  -- the keys' part is `-Σ_j [r_j] A_j`
  have hApart : gsum fA n = gsum (fun j => nsmul (r j) (neg (A j))) m := by
    rw [gsum_regroup hG (fun j => neg (A j)) onNA (fun i => z i * k i) key m n hkey]
    apply gsum_congr
    intro j hj
    rw [nsmul_mod hG (onNA j) (nsmul_neg_zero hG (onA j) (kA j)), ← hr j hj,
      ← nsmul_mod hG (onNA j) (nsmul_neg_zero hG (onA j) (kA j))]
  have cancelA : add (gsum (fun j => nsmul (r j) (A j)) m) (gsum (fun j => nsmul (r j) (neg (A j))) m) = zero := by
    rw [← gsum_add hG (fun j => nsmul_on hG _ (onA j)) (fun j => nsmul_on hG _ (onNA j)),
      gsum_congr m (g := fun _ => zero) fun j _ => nsmul_neg_cancel hG (onA j) _, gsum_zero hG]
  have cancelR : add (gsum (fun i => nsmul (z i) (R i)) n) (gsum fR n) = zero := by
    rw [← gsum_add hG (fun i => nsmul_on hG _ (onR i)) oR,
      gsum_congr n (g := fun _ => zero) fun i _ => nsmul_neg_cancel hG (onR i) _, gsum_zero hG]
  have oSA := gsum_on hG (fun j => nsmul_on hG (r j) (onA j)) m
  have oNA := gsum_on hG (fun j => nsmul_on hG (r j) (onNA j)) m
  have oP := gsum_on hG (fun i => nsmul_on hG (z i) (onR i)) n
  have oNR := gsum_on hG oR n
  rw [hBpart, hApart, hQ, hP, hG.add_assoc _ _ _ oP oSA oNA, cancelA, add_zero' hG oP, cancelR]

/-! ## Limb sums -/

theorem bucket_congr {f g : Nat → Nat} (key : Nat → Nat) (j : Nat) :
    ∀ n, (∀ i, i < n → f i = g i) → bucket f key j n = bucket g key j n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bucket]; rw [bucket_congr key j n fun i hi => h i (by omega), h n (by omega)]

theorem bucket_le {w : Nat → Nat} (key : Nat → Nat) (j B : Nat) :
    ∀ n, (∀ i, i < n → w i ≤ B) → bucket w key j n ≤ n * B
  | 0, _ => by simp [bucket]
  | n + 1, h => by
    have ih := bucket_le key j B n fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [bucket]; rw [Nat.succ_mul]; split <;> omega

/-- The limb combination of buckets is the bucket of the limb combination. -/
theorem bucket_limbs (x00 x01 x02 x03 x10 x11 x12 x13 key : Nat → Nat) (j : Nat) : ∀ n,
    bucket (fun i => x00 i + 2 ^ 64 * (x01 i + x10 i) + 2 ^ 128 * (x02 i + x11 i) +
      2 ^ 192 * (x03 i + x12 i) + 2 ^ 256 * x13 i) key j n =
    bucket x00 key j n + 2 ^ 64 * (bucket x01 key j n + bucket x10 key j n) +
      2 ^ 128 * (bucket x02 key j n + bucket x11 key j n) +
      2 ^ 192 * (bucket x03 key j n + bucket x12 key j n) + 2 ^ 256 * bucket x13 key j n
  | 0 => rfl
  | n + 1 => by
    simp only [bucket]; rw [bucket_limbs x00 x01 x02 x03 x10 x11 x12 x13 key j n]
    split <;> omega

/-- `bucket` in the field. -/
def fbucket (w : Nat → F) (key : Nat → Nat) (j : Nat) : Nat → F
  | 0 => 0
  | n + 1 => fbucket w key j n + if key n = j then w n else 0

theorem fbucket_congr {f g : Nat → F} (key : Nat → Nat) (j : Nat) :
    ∀ n, (∀ i, i < n → f i = g i) → fbucket f key j n = fbucket g key j n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fbucket]; rw [fbucket_congr key j n fun i hi => h i (by omega), h n (by omega)]

theorem fbucket_ofNat (w key : Nat → Nat) (j : Nat) : ∀ n,
    fbucket (fun i => Fin.ofNat p (w i)) key j n = Fin.ofNat p (bucket w key j n)
  | 0 => by apply Fin.ext; simp [fbucket, bucket]
  | n + 1 => by
    simp only [fbucket, bucket, fbucket_ofNat w key j n, ofNat_add']
    split
    · rfl
    · congr 1

/-- Limb `a < 2` of a `z` below `2^128`. -/
def zLimb (z a : Nat) : Nat := if a = 0 then z % 2 ^ 64 else z / 2 ^ 64

/-- Bits `64 b .. 64 b + 63` of row `r`'s `k`. -/
def kPart (r b : Nat) : List Nat := ((Ed25519Sig.kS r).drop (64 * b)).take 64

theorem bitsVal_parts (input : Nat → F) (l : List Nat) (hl : l.length = 256) :
    bitsVal input l = bitsVal input ((l.drop 0).take 64) + 2 ^ 64 * (bitsVal input ((l.drop 64).take 64) +
      2 ^ 64 * (bitsVal input ((l.drop 128).take 64) + 2 ^ 64 * bitsVal input ((l.drop 192).take 64))) := by
  have s1 := bitsVal_take_drop input l 64
  have s2 := bitsVal_take_drop input (l.drop 64) 64
  have s3 := bitsVal_take_drop input (l.drop 128) 64
  have d2 : (l.drop 64).drop 64 = l.drop 128 := by simp [List.drop_drop]
  have d3 : (l.drop 128).drop 64 = l.drop 192 := by simp [List.drop_drop]
  have t3 : (l.drop 192).take 64 = l.drop 192 := List.take_of_length_le (by simp [hl])
  rw [d2] at s2; rw [d3] at s3
  rw [List.drop_zero, t3, s1, s2, s3]

/-- `z k` in limbs: `Σ_ab 2^{64 (a + b)} z_a k_b`. -/
theorem mul_limbs (z k0 k1 k2 k3 : Nat) :
    z * (k0 + 2 ^ 64 * (k1 + 2 ^ 64 * (k2 + 2 ^ 64 * k3))) =
      zLimb z 0 * k0 + 2 ^ 64 * (zLimb z 0 * k1 + zLimb z 1 * k0) + 2 ^ 128 * (zLimb z 0 * k2 + zLimb z 1 * k1) +
        2 ^ 192 * (zLimb z 0 * k3 + zLimb z 1 * k2) + 2 ^ 256 * (zLimb z 1 * k3) := by
  have e : z = z % 2 ^ 64 + 2 ^ 64 * (z / 2 ^ 64) := (Nat.mod_add_div z _).symm
  simp only [zLimb, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
  generalize z % 2 ^ 64 = a at e
  generalize z / 2 ^ 64 = b at e
  subst e
  grind

/-! ## Decoding is a function -/

/-- **An encoding decodes to at most one point**: `y` is the encoding's low bits, and `x` is the
root of `x^2 (1 + d y^2) = y^2 - 1` (`1 + d y^2 ≠ 0` on the curve) with the encoding's parity
(the two roots `x` and `p - x` have different parities, `p` odd). So a row's `T` is a function of
its encodings, `s` and `k`. -/
theorem decodes_unique {e x y x' y' : Nat} (h : DecodesTo e x y) (h' : DecodesTo e x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨hy, _, hxp, hpar, hc⟩ := h
  obtain ⟨hy', _, hxp', hpar', hc'⟩ := h'
  have ey : y = y' := by rw [hy, hy']
  subst ey
  refine ⟨?_, rfl⟩
  unfold OnCurve at hc hc'
  generalize hX : Fin.ofNat p x = X at hc
  generalize hX' : Fin.ofNat p x' = X' at hc'
  generalize hY : Fin.ofNat p y = Y at hc hc'
  generalize hD : (Fin.ofNat p dNat : F) = D at hc hc'
  have hm : (X * X - X' * X') * (1 + Y * Y * D) = 0 := by grind
  rcases Prime.fin_mul_eq_zero Prime.p25519_prime hm with e1 | e1
  · have e2 : (X - X') * (X + X') = 0 := by grind
    rcases Prime.fin_mul_eq_zero Prime.p25519_prime e2 with e3 | e3
    · have : X = X' := by grind
      rw [← hX, ← hX'] at this
      exact ofNat_inj hxp hxp' this
    · rw [← hX, ← hX', ← ofNat_add'] at e3
      have := congrArg Fin.val e3
      simp only [Fin.val_ofNat, Fin.val_zero] at this
      generalize e / 2 ^ 255 = t at hpar hpar'
      have hd := Nat.div_add_mod (x + x') p
      rw [this] at hd
      have hp2 : p % 2 = 1 := by decide
      have hq : (x + x') / p < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize (x + x') / p = q at hd hq
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
  · exfalso
    have e4 : Y * Y = 1 := by grind
    have : (1 : F) + D = 0 := by grind
    rw [← hD] at this
    exact absurd this (by decide)


/-! ## The slot, from what the copies establish -/

/-- What a copy establishes of a point and its encoding: the encoding decodes to it, it is `[8]` of a
curve point, and `X([8] pt) ≠ 0`. -/
structure PtOk (enc : Nat) (pt : Aff) : Prop where
  dec : DecodesTo enc pt.1.val pt.2.val
  wit : ∃ a, onC a ∧ nsmul 8 a = pt
  small : (Strict.times8 (Strict.aff pt.1 pt.2)).X ≠ 0

theorem PtOk.on {enc : Nat} {pt : Aff} (h : PtOk enc pt) : onC pt := by
  have := h.dec.2.2.2.2; rwa [ofNat_val', ofNat_val'] at this

/-- Signature `i`'s row of the batch: its nonce `R i` with encoding `rEnc i`, key row `key i`'s point
and encoding, `k`, `s`. -/
def rowOf (rEnc aEnc kv sv key : Nat → Nat) (R A : Nat → Aff) (i : Nat) : Row :=
  ⟨aEnc (key i), rEnc i, kv i, sv i, (A (key i)).1.val, (A (key i)).2.val, (R i).1.val, (R i).2.val⟩

theorem rowOf_T (rEnc aEnc kv sv key : Nat → Nat) (R A : Nat → Aff) (i : Nat) :
    (rowOf rEnc aEnc kv sv key R A i).T = tOf (A (key i)) (R i) (sv i) (kv i) := by
  simp only [Row.T, Row.A, Row.R, rowOf, ofNat_val', Prod.eta]

theorem wsum_congrT {T T' : Nat → Aff} (z : Nat → Nat) :
    ∀ n, (∀ i, i < n → T i = T' i) → wsum z T n = wsum z T' n
  | 0, _ => rfl
  | n + 1, h => by
    show add (wsum z T n) (nsmul (z n) (T n)) = add (wsum z T' n) (nsmul (z n) (T' n))
    rw [wsum_congrT z n fun i hi => h i (by omega), h n (by omega)]

/-- **The batch from its two chains.** Signatures `i < n` with nonce points `R i` (encodings
`rEnc i`), challenges `kv i < 2^256`, scalars `sv i < ℓ` and coefficients `zv i < ℓ`; key rows
`j < m` with points `A j` (encodings `aEnc j`) and ladder scalars `rv j`; signature `i` signed by key
row `key i`. If the signature chain ends at `P = Σ_i [z_i] R_i`, the key chain from `P` ends at
`[σ] B` with `σ = Σ_i z_i s_i mod ℓ`, and `r_j ≡ Σ_{key i = j} z_i k_i (mod ℓ)`, then
`Σ_i [z_i] T_i = O` and every signature satisfies `Core`, or `z_j` is, given the other
coefficients, the only value below `ℓ` at which the combination vanishes for some `j`. -/
theorem slot_core (hG : GroupLaw) (n m : Nat) (rEnc aEnc kv zv sv rv key : Nat → Nat) (R A : Nat → Aff)
    (hR : ∀ i, i < n → PtOk (rEnc i) (R i)) (hk : ∀ i, i < n → kv i < 2 ^ 256)
    (hA : ∀ j, j < m → PtOk (aEnc j) (A j)) (hkey : ∀ i, i < n → key i < m)
    (hs : ∀ i, i < n → sv i < ellNat) (hzl : ∀ i, i < n → zv i < ellNat)
    (P : Aff) (hP : P = gsum (fun i => nsmul (zv i) (R i)) n)
    (hQ : nsmul (natSum (fun i => zv i * sv i) n % ellNat) Baff = add P (gsum (fun j => nsmul (rv j) (A j)) m))
    (hr : ∀ j, j < m → rv j % ellNat = bucket (fun i => zv i * kv i) key j n % ellNat) :
    wsum zv (fun i => tOf (A (key i)) (R i) (sv i) (kv i)) n = zero ∧
    ((∀ i, i < n → Core (aEnc (key i)) (rEnc i) (kv i) (sv i)) ∨
      ∃ j, j < n ∧ ∀ z' : Nat → Nat, (∀ i, i ≠ j → z' i = zv i) → z' j < ellNat →
        wsum z' (fun i => tOf (A (key i)) (R i) (sv i) (kv i)) n = zero → z' j = zv j) := by
  let R' : Nat → Aff := fun i => if i < n then R i else zero
  let A' : Nat → Aff := fun j => if j < m then A j else zero
  have hR' : ∀ i, ∃ a, onC a ∧ nsmul 8 a = R' i := fun i => by
    by_cases hi : i < n
    · simp only [R', hi, ite_true]; exact (hR i hi).wit
    · simp only [R', hi, ite_false]; exact ⟨zero, zero_on, nsmul_zero_pt hG 8⟩
  have hA' : ∀ j, ∃ a, onC a ∧ nsmul 8 a = A' j := fun j => by
    by_cases hj : j < m
    · simp only [A', hj, ite_true]; exact (hA j hj).wit
    · simp only [A', hj, ite_false]; exact ⟨zero, zero_on, nsmul_zero_pt hG 8⟩
  have hP' : P = gsum (fun i => nsmul (zv i) (R' i)) n := by
    rw [hP]; exact gsum_congr n fun i hi => by simp only [R', hi, ite_true]
  have hQ' : nsmul (natSum (fun i => zv i * sv i) n % ellNat) Baff =
      add P (gsum (fun j => nsmul (rv j) (A' j)) m) := by
    rw [hQ, gsum_congr m (f := fun j => nsmul (rv j) (A j)) (g := fun j => nsmul (rv j) (A' j))
      fun j hj => by simp only [A', hj, ite_true]]
  have hz := combination_zero hG n m R' A' key sv kv zv rv _ P _ hkey hR' hA' hP' hQ' hr
    (Nat.mod_mod _ _) rfl
  have hT : ∀ i, i < n → tOf (A (key i)) (R i) (sv i) (kv i) = tOf (A' (key i)) (R' i) (sv i) (kv i) :=
    fun i hi => by simp only [R', A', hi, hkey i hi, ite_true]
  have hW : wsum zv (fun i => tOf (A (key i)) (R i) (sv i) (kv i)) n = zero := by
    rw [wsum_congrT zv n hT]; exact hz
  refine ⟨hW, ?_⟩
  let rows := rowOf rEnc aEnc kv sv key R A
  have hterm : term (fun _ => true) rows = fun i => tOf (A (key i)) (R i) (sv i) (kv i) := by
    funext i; simp only [term, ite_true, rows, rowOf_T]
  have hF : ∀ i, i < n → (fun _ => true) i = true → (rows i).Fast := fun i hi _ => by
    have a := hA (key i) (hkey i hi)
    have r := hR i hi
    refine ⟨a.dec, r.dec, hs i hi, hk i hi, ?_, ?_, ?_, ?_⟩
    · simp only [rows, rowOf, ofNat_val']; exact a.small
    · simp only [rows, rowOf, ofNat_val']; exact r.small
    · simp only [Row.A, rows, rowOf, ofNat_val', Prod.eta]; exact a.wit
    · simp only [Row.R, rows, rowOf, ofNat_val', Prod.eta]; exact r.wit
  rcases batch_sound hG Dsig.Curves.EllPrime.ell_prime (fun _ => true) rows n hF
    (fun i _ hf => absurd hf (by simp)) with h | ⟨j, hj, H⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, hj, fun z' hz' hz'l hw => ?_⟩
    rw [hterm] at H
    exact H z' zv hz' hz'l (hzl j hj) hw hW

/-! ## The stacked proofs -/

section Stacked

open Dsig.Sidecar.KeyTie (dot tie_sound)

variable (lam : Nat)

/-- Signature copy `c`'s input block. -/
def sigBlk (inS : Nat → F) (c : Nat) : Nat → F :=
  sblock (Ed25519Sig.circuit lam) (Ed25519Sig.circuit lam).lgStride c inS

/-- Key copy `d`'s input block. -/
def keyBlk (inK : Nat → F) (d : Nat) : Nat → F :=
  sblock Ed25519Key.circuit Ed25519Key.circuit.lgStride d inK

/-- Signature `i` is row `i % 2` of signature copy `i / 2`: its nonce point, `R_enc`, `k`. -/
def sigR (inS : Nat → F) (i : Nat) : Aff :=
  (sigBlk lam inS (i / 2) (Ed25519Sig.xR lam (i % 2)), sigBlk lam inS (i / 2) (Ed25519Sig.yR lam (i % 2)))
def sigEnc (inS : Nat → F) (i : Nat) : Nat := bitsVal (sigBlk lam inS (i / 2)) (Ed25519Sig.rEnc (i % 2))
def sigK (inS : Nat → F) (i : Nat) : Nat := bitsVal (sigBlk lam inS (i / 2)) (Ed25519Sig.kS (i % 2))

/-- Key row `j` is row `j % 2` of key copy `j / 2`: its point, `A_enc`, ladder scalar `r_j`. -/
def keyA (inK : Nat → F) (j : Nat) : Aff :=
  (keyBlk inK (j / 2) (Ed25519Sig.xR 254 (j % 2)), keyBlk inK (j / 2) (Ed25519Sig.yR 254 (j % 2)))
def keyEnc (inK : Nat → F) (j : Nat) : Nat := bitsVal (keyBlk inK (j / 2)) (Ed25519Sig.rEnc (j % 2))
def keyR (inK : Nat → F) (j : Nat) : Nat := bitsVal (keyBlk inK (j / 2)) (Ed25519Sig.zS 254 (j % 2))

/-- The chained values of each copy, affine. -/
def sigIn (inS : Nat → F) (c : Nat) : Aff := (sigBlk lam inS c (Ed25519Sig.xin lam), sigBlk lam inS c (Ed25519Sig.yin lam))
def sigOut (inS : Nat → F) (c : Nat) : Aff :=
  (sigBlk lam inS c (Ed25519Sig.xout lam), sigBlk lam inS c (Ed25519Sig.yout lam))
def keyIn (inK : Nat → F) (d : Nat) : Aff := (keyBlk inK d (Ed25519Sig.xin 254), keyBlk inK d (Ed25519Sig.yin 254))
def keyOut (inK : Nat → F) (d : Nat) : Aff := (keyBlk inK d (Ed25519Sig.xout 254), keyBlk inK d (Ed25519Sig.yout 254))

/-- **The chain relations** of `N` copies: copy `0` takes `init`, each copy takes the previous copy's
output, and copy `N - 1` gives `fin`. `Succinct.chain_claim` proves the honest prover's claim from
these; `chained_of_chainClaim` recovers them from the claim the verifier checks. -/
structure Chained (N : Nat) (cin cout : Nat → Aff) (init fin : Aff) : Prop where
  first : cin 0 = init
  link : ∀ c, c + 1 < N → cin (c + 1) = cout c
  last : cout (N - 1) = fin

open Dsig.Sidecar.Succinct (lsum) in
/-- **The verifier's chain claim** (`sidecar.rs`, `ChainPin`) over `M` blocks at the chain challenge
`ω` (the Rust's `sigma`, drawn after the commitment), for both coordinates of the running point:
`Σ_{c<M} ω^c in_c - ω Σ_{c<M} ω^c out_c = init - ω^M fin`. -/
structure ChainClaim (M : Nat) (ω : F) (cin cout : Nat → Aff) (init fin : Aff) : Prop where
  x : lsum (List.range M) (fun c => ω ^ c * (cin c).1) - ω * lsum (List.range M) (fun c => ω ^ c * (cout c).1) =
    init.1 - ω ^ M * fin.1
  y : lsum (List.range M) (fun c => ω ^ c * (cin c).2) - ω * lsum (List.range M) (fun c => ω ^ c * (cout c).2) =
    init.2 - ω ^ M * fin.2

open Dsig.Sidecar.ChainSound (rootSet chainGap) in
/-- **The chain challenge's event**: for one coordinate, `ω` is one of the at most `M` field elements
at which that coordinate's `chainGap` vanishes, a set fixed by the committed copies and the public
`init`, `fin` before `ω` is drawn. -/
abbrev ChainRoot (M : Nat) (ω : F) (cin cout : Nat → Aff) (init fin : Aff) : Prop :=
  (ω ∈ rootSet (List.finRange p) (chainGap init.1 fin.1 (fun c => (cin c).1) (fun c => (cout c).1) M) ∧
    (rootSet (List.finRange p) (chainGap init.1 fin.1 (fun c => (cin c).1) (fun c => (cout c).1) M)).length ≤ M) ∨
  (ω ∈ rootSet (List.finRange p) (chainGap init.2 fin.2 (fun c => (cin c).2) (fun c => (cout c).2) M) ∧
    (rootSet (List.finRange p) (chainGap init.2 fin.2 (fun c => (cin c).2) (fun c => (cout c).2) M)).length ≤ M)

/-- **The first `N` copies are chained**, from the verifier's chain claim over `M ≥ N` blocks and
the single-copy pin on copy `N - 1` (`ChainSound.chained_of_claim` per coordinate, over
`GF(2^255 - 19)`), or the chain challenge's event. -/
theorem chained_of_chainClaim (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (ω : F) (cin cout : Nat → Aff)
    (init fin : Aff) (hcl : ChainClaim M ω cin cout init fin) (hpin : cout (N - 1) = fin) :
    Chained N cin cout init fin ∨ ChainRoot M ω cin cout init fin := by
  have hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0 := fun _ _ h => Prime.fin_mul_eq_zero Prime.p25519_prime h
  rcases ChainSound.chained_of_claim hdom (List.finRange p) (List.nodup_finRange p) ω (List.mem_finRange ω)
    init.1 fin.1 (fun c => (cin c).1) (fun c => (cout c).1) N M hN hNM hcl.x (by rw [hpin]) with
    ⟨x0, xl, _⟩ | hx
  · rcases ChainSound.chained_of_claim hdom (List.finRange p) (List.nodup_finRange p) ω (List.mem_finRange ω)
      init.2 fin.2 (fun c => (cin c).2) (fun c => (cout c).2) N M hN hNM hcl.y (by rw [hpin]) with
      ⟨y0, yl, _⟩ | hy
    · exact Or.inl ⟨Prod.ext x0 y0, fun c hc => Prod.ext (xl c hc) (yl c hc), hpin⟩
    · exact Or.inr (Or.inr hy)
  · exact Or.inr (Or.inl hx)

/-- The tie's value at index `x = 8 j + 4 a + b` on the key proof: key row `j`'s `C_{ab}`. -/
def keyTie (inK : Nat → F) (x : Nat) : F :=
  keyBlk inK (x / 8 / 2) (Ed25519Key.cSlot (x / 8 % 2) (x % 8 / 4) (x % 4))

/-- The tie's value at `x = 8 j + 4 a + b` on the signature proof:
`Σ_{i < n, key i = j} z_{i,a} Σ_t 2^t k_{i, 64 b + t}`, a linear form in the `k`-bit slots whose
coefficients the verifier computes from the public `z`. -/
def sigTie (inS : Nat → F) (zv key : Nat → Nat) (n x : Nat) : F :=
  fbucket (fun i => Fin.ofNat p (zLimb (zv i) (x % 8 / 4)) *
    packField (sigBlk lam inS (i / 2)) (kPart (i % 2) (x % 4))) key (x / 8) n

/-- **The coefficients' event**: `Σ_i [z_i] T_i = O`, and for some `j < n`, `z_j` is, given the
other coefficients, the only value below `ℓ` at which the combination vanishes. -/
abbrev ZUnique (zv : Nat → Nat) (T : Nat → Aff) (n : Nat) : Prop :=
  wsum zv T n = zero ∧ ∃ j, j < n ∧ ∀ z' : Nat → Nat, (∀ i, i ≠ j → z' i = zv i) → z' j < ellNat →
    wsum z' T n = zero → z' j = zv j

/-- **The tie's event**: for some entry `x < K`, `ρ_x` is, given the others, the only value at which
`Σ ρ u = Σ ρ v`. -/
abbrev RhoUnique (ρ u v : Nat → F) (K : Nat) : Prop :=
  ∃ x, x < K ∧ ∀ ρ' : Nat → F, (∀ y, y ≠ x → ρ' y = ρ y) → dot ρ' u K = dot ρ' v K → ρ' x = ρ x

/-- **The signature proof's chain.** `Ns` copies hold with every slot `0` one, the `z` bits of
signature `i < 2 Ns` are the verifier's `zv i` (`0` past `n`), and the chain runs from `O` to `P`:
then every row decodes with its facts, and `P = Σ_{i < n} [z_i] R_i`. -/
theorem sig_side (hG : GroupLaw) (hl2 : 2 ≤ lam) (hev : lam % 2 = 0) (Ns n : Nat) (hNs : 0 < Ns)
    (hn : n ≤ 2 * Ns) (inS : Nat → F)
    (hS : (stack Ns (Ed25519Sig.circuit lam) (Ed25519Sig.circuit lam).lgStride).Holds inS)
    (hones : ∀ c, c < Ns → inS (stackIdx ((Ed25519Sig.circuit lam).lgStride 0) c 0) = 1)
    (zv : Nat → Nat) (hz : ∀ i, i < 2 * Ns → bitsVal (sigBlk lam inS (i / 2)) (Ed25519Sig.zS lam (i % 2)) = zv i)
    (hzpad : ∀ i, n ≤ i → zv i = 0) (P : Aff) (hch : Chained Ns (sigIn lam inS) (sigOut lam inS) zero P) :
    (∀ i, i < 2 * Ns → PtOk (sigEnc lam inS i) (sigR lam inS i) ∧
      Bits (sigBlk lam inS (i / 2)) (Ed25519Sig.kS (i % 2)) ∧ zv i < 2 ^ lam) ∧
    P = gsum (fun i => nsmul (zv i) (sigR lam inS i)) n := by
  have hc := (stack_holds Ns hNs _ _ (lgStride_spec _) inS).1 ⟨hS, hones⟩
  have pr := fun c (h : c < Ns) => Ed25519Sig.pair_sound (lam := lam) hG hl2 hev (hc c h)
  have row : ∀ i, i < 2 * Ns → Ed25519Sig.RowOk lam (sigBlk lam inS (i / 2)) (i % 2) := by
    intro i hi
    have := pr (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
    · exact this.1
    · exact this.2.1
  have ok : ∀ i, i < 2 * Ns → PtOk (sigEnc lam inS i) (sigR lam inS i) :=
    fun i hi => ⟨(row i hi).dec, (row i hi).wit, (row i hi).small⟩
  refine ⟨fun i hi => ⟨ok i hi, (row i hi).kBits, ?_⟩, ?_⟩
  · rw [← hz i hi]
    have := bitsVal_lt (row i hi).zBits
    simpa [Ed25519Sig.zS, Ed25519.slots] using this
  let R' : Nat → Aff := fun i => if i < 2 * Ns then sigR lam inS i else zero
  have onR' : ∀ i, onC (R' i) := fun i => by
    by_cases hi : i < 2 * Ns
    · simp only [R', hi, ite_true]; exact (ok i hi).on
    · simp only [R', hi, ite_false]; exact zero_on
  let f : Nat → Aff := fun i => nsmul (zv i) (R' i)
  have hf : ∀ i, onC (f i) := fun i => nsmul_on hG _ (onR' i)
  have hstep : ∀ c, c < Ns → onC (sigIn lam inS c) →
      sigOut lam inS c = add (sigIn lam inS c) (add (f (2 * c)) (f (2 * c + 1))) := by
    intro c hc' hon
    have e0 : 2 * c / 2 = c := by omega
    have m0 : 2 * c % 2 = 0 := by omega
    have e1 : (2 * c + 1) / 2 = c := by omega
    have m1 : (2 * c + 1) % 2 = 1 := by omega
    simp only [f, R', show 2 * c < 2 * Ns by omega, show 2 * c + 1 < 2 * Ns by omega, ite_true, sigR,
      ← hz (2 * c) (by omega), ← hz (2 * c + 1) (by omega), e0, m0, e1, m1, sigIn, sigOut]
    exact (pr c hc').2.2 hon
  obtain ⟨_, hend⟩ := chain_pairs hG f hf (sigIn lam inS) (sigOut lam inS) zero zero_on Ns hch.first hch.link
    hstep (Ns - 1) (by omega)
  rw [hch.last, show Ns - 1 + 1 = Ns by omega, hG.zero_add _ (gsum_on hG hf _),
    gsum_tail hG hf n (2 * Ns) hn fun i h1 _ => by simp only [f, hzpad i h1]; rfl] at hend
  rw [hend]
  exact gsum_congr n fun i hi => by simp only [f, R', show i < 2 * Ns by omega, ite_true]

/-- **The key proof's chain.** `Nk` copies hold with every slot `0` one and the chain runs from `P`
(on the curve) to `Q`: every key row decodes with its facts and its limb check, and
`Q = P + Σ_{j < 2 Nk} [r_j] A_j`. -/
theorem key_side (hG : GroupLaw) (Nk : Nat) (hNk : 0 < Nk) (inK : Nat → F)
    (hK : (stack Nk Ed25519Key.circuit Ed25519Key.circuit.lgStride).Holds inK)
    (hones : ∀ d, d < Nk → inK (stackIdx (Ed25519Key.circuit.lgStride 0) d 0) = 1)
    (P Q : Aff) (hP : onC P) (hch : Chained Nk (keyIn inK) (keyOut inK) P Q) :
    (∀ j, j < 2 * Nk → PtOk (keyEnc inK j) (keyA inK j) ∧
      ((∀ a b, a < 2 → b < 4 → (keyBlk inK (j / 2) (Ed25519Key.cSlot (j % 2) a b)).val < 2 ^ 140) →
        Ed25519Key.cVal (keyBlk inK (j / 2)) (j % 2) % ellNat = keyR inK j % ellNat)) ∧
    Q = add P (gsum (fun j => nsmul (keyR inK j) (keyA inK j)) (2 * Nk)) := by
  have hc := (stack_holds Nk hNk _ _ (lgStride_spec _) inK).1 ⟨hK, hones⟩
  have kr := fun d (h : d < Nk) => Ed25519Key.key_sound hG (hc d h)
  have row : ∀ j, j < 2 * Nk → Ed25519Sig.RowOk 254 (keyBlk inK (j / 2)) (j % 2) := by
    intro j hj
    have := kr (j / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> rw [e]
    · exact this.1
    · exact this.2.1
  have ok : ∀ j, j < 2 * Nk → PtOk (keyEnc inK j) (keyA inK j) :=
    fun j hj => ⟨(row j hj).dec, (row j hj).wit, (row j hj).small⟩
  refine ⟨fun j hj => ⟨ok j hj, fun hC => (kr (j / 2) (by omega)).2.2.2 (j % 2) (by omega) hC⟩, ?_⟩
  let A' : Nat → Aff := fun j => if j < 2 * Nk then keyA inK j else zero
  have onA' : ∀ j, onC (A' j) := fun j => by
    by_cases hj : j < 2 * Nk
    · simp only [A', hj, ite_true]; exact (ok j hj).on
    · simp only [A', hj, ite_false]; exact zero_on
  let f : Nat → Aff := fun j => nsmul (keyR inK j) (A' j)
  have hf : ∀ j, onC (f j) := fun j => nsmul_on hG _ (onA' j)
  have hstep : ∀ d, d < Nk → onC (keyIn inK d) →
      keyOut inK d = add (keyIn inK d) (add (f (2 * d)) (f (2 * d + 1))) := by
    intro d hd hon
    have e0 : 2 * d / 2 = d := by omega
    have m0 : 2 * d % 2 = 0 := by omega
    have e1 : (2 * d + 1) / 2 = d := by omega
    have m1 : (2 * d + 1) % 2 = 1 := by omega
    simp only [f, A', show 2 * d < 2 * Nk by omega, show 2 * d + 1 < 2 * Nk by omega, ite_true, keyA, keyR,
      e0, m0, e1, m1, keyIn, keyOut]
    exact (kr d hd).2.2.1 hon
  obtain ⟨_, hend⟩ := chain_pairs hG f hf (keyIn inK) (keyOut inK) P hP Nk hch.first hch.link
    hstep (Nk - 1) (by omega)
  rw [hch.last, show Nk - 1 + 1 = Nk by omega] at hend
  rw [hend, gsum_congr (2 * Nk) (f := f) (g := fun j => nsmul (keyR inK j) (keyA inK j))
    fun j hj => by simp only [f, A', hj, ite_true]]

/-- **The tie.** The two proofs' tie values agree at a drawn `ρ` (`8 · 2 Nk` entries, drawn after both
commitments): then every key row's `C_{ab}` is the field image of `Σ_{key i = j} z_{i,a} k_{i,b}`, or
some entry `x` of `ρ` is, given the others, the only value at which they agree. -/
theorem tie_side (Nk n : Nat) (inS inK : Nat → F) (zv key : Nat → Nat) (ρ : Nat → F)
    (htie : dot ρ (keyTie inK) (8 * (2 * Nk)) = dot ρ (sigTie lam inS zv key n) (8 * (2 * Nk))) :
    (∀ j, j < 2 * Nk → ∀ a b, a < 2 → b < 4 → keyBlk inK (j / 2) (Ed25519Key.cSlot (j % 2) a b) =
      Fin.ofNat p (bucket (fun i => zLimb (zv i) a * bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b)) key j n)) ∨
    ∃ x, x < 8 * (2 * Nk) ∧ ∀ ρ' : Nat → F, (∀ y, y ≠ x → ρ' y = ρ y) →
      dot ρ' (keyTie inK) (8 * (2 * Nk)) = dot ρ' (sigTie lam inS zv key n) (8 * (2 * Nk)) → ρ' x = ρ x := by
  rcases tie_sound Prime.p25519_prime (keyTie inK) (sigTie lam inS zv key n) (8 * (2 * Nk)) with h | ⟨x, hx, H⟩
  · left
    intro j hj a b ha hb
    have e := h (8 * j + 4 * a + b) (by omega)
    have d1 : (8 * j + 4 * a + b) / 8 = j := by omega
    have d2 : (8 * j + 4 * a + b) % 8 / 4 = a := by omega
    have d3 : (8 * j + 4 * a + b) % 4 = b := by omega
    simp only [keyTie, sigTie, d1, d2, d3] at e
    rw [e, ← fbucket_ofNat]
    apply fbucket_congr
    intro i _
    rw [ofNat_mul']
    congr 1
    exact Fin.ext (by rw [packField_val, Fin.val_ofNat])
  · exact Or.inr ⟨x, hx, fun ρ' hρ' h' => (H ρ ρ' (fun y hy => (hρ' y hy).symm) htie h').symm⟩

/-- Key row `j`'s limb combination, from limb sums that are the signatures' limb products. -/
theorem cVal_bucket (blk : Nat → F) (r : Nat) (inS : Nat → F) (zv key : Nat → Nat) (n j : Nat)
    (hC : ∀ a b, a < 2 → b < 4 → (blk (Ed25519Key.cSlot r a b)).val =
      bucket (fun i => zLimb (zv i) a * bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b)) key j n) :
    Ed25519Key.cVal blk r = bucket (fun i => zv i * sigK lam inS i) key j n := by
  unfold Ed25519Key.cVal
  rw [hC 0 0 (by decide) (by decide), hC 0 1 (by decide) (by decide), hC 0 2 (by decide) (by decide),
    hC 0 3 (by decide) (by decide), hC 1 0 (by decide) (by decide), hC 1 1 (by decide) (by decide),
    hC 1 2 (by decide) (by decide), hC 1 3 (by decide) (by decide), ← bucket_limbs]
  apply bucket_congr
  intro i _
  simp only [sigK]
  rw [bitsVal_parts _ (Ed25519Sig.kS (i % 2)) (by simp [Ed25519Sig.kS, Ed25519.slots]), mul_limbs]
  simp only [kPart, Nat.mul_zero, Nat.mul_one]

/-- **A slot's Ed25519 signatures from the two batch proofs.** `n ≤ 4096` signatures in `Ns` pair
copies of `Ed25519Sig.circuit lam` (`lam` even, `2 ≤ lam ≤ 128`), `2 Nk` key rows in `Nk` copies of
`Ed25519Key.circuit`, signature `i` signed by key row `key i`. If both stacked proofs hold with every
copy's slot `0` one, the signatures' `z` bits are the verifier's `zv` (`0` past `n`), the signature
chain runs `O → P` and the key chain `P → [σ] B` with `σ = Σ_i z_i s_i mod ℓ` for the verifier's
scalars `sv i < ℓ`, and the two tie values agree at the verifier's `ρ`, then one of:

* every signature satisfies `Core` of its key row's `A_enc`, its `R_enc`, its `k` and `s`;
* `Σ_i [z_i] T_i = O`, and for some `j`, `z_j` is, given the other coefficients, the only value below
  `ℓ` at which the combination vanishes: `T_i` depends only on the encodings, `s_i` and `k_i`
  (`decodes_unique`), which `z` hashes, so over `z_j` uniform on `2^lam` values this has
  probability at most `2^-lam`;
* for some entry `x` of `ρ`, `ρ_x` is, given the others, the only value at which the tie values
  agree: both proofs commit before `ρ` is drawn, so probability at most `1/p`;
* the signature proof's chain challenge `ωS` is in one coordinate's root set of at most `MS`
  elements (`ChainRoot`), fixed before `ωS` is drawn: probability at most `2 MS / p`; likewise the key
  proof's `ωK` and `MK`.

Who discharges each hypothesis: `hG` `DsigReal.EdGroup.groupLaw`; `hS`, `hSones`, `hK`, `hKones` the two
proofs' GKR and slot-`0` pins (`stack_holds`), up to their soundness error; `hz` the public-bit pin
(packed chunks, `bitsVal_of_packField`); `hclS`, `hclK` the chain terms of each proof's opening over
its `MS`, `MK` (`= 2^k`) blocks (`Succinct.chain_weight_placed`), and `hpinS`, `hpinK` its single-copy
pin on copy `Ns - 1`, `Nk - 1` (`chained_of_chainClaim` turns them into `Chained`); `htie` the two
proofs' openings of the tie's linear claims (`keyTie` on the `C` slots, `sigTie` on the `k` bits);
`hzpad`, `hs`, `hkey`, `hn`, `hn4`, `hMS`, `hMK` the verifier. -/
theorem slot_batch_sound (hG : GroupLaw) (hl2 : 2 ≤ lam) (hev : lam % 2 = 0) (hl : lam ≤ 128)
    (n Ns Nk : Nat) (hNs : 0 < Ns) (hNk : 0 < Nk) (hn : n ≤ 2 * Ns) (hn4 : n ≤ 4096)
    (inS inK : Nat → F)
    (hS : (stack Ns (Ed25519Sig.circuit lam) (Ed25519Sig.circuit lam).lgStride).Holds inS)
    (hSones : ∀ c, c < Ns → inS (stackIdx ((Ed25519Sig.circuit lam).lgStride 0) c 0) = 1)
    (hK : (stack Nk Ed25519Key.circuit Ed25519Key.circuit.lgStride).Holds inK)
    (hKones : ∀ d, d < Nk → inK (stackIdx (Ed25519Key.circuit.lgStride 0) d 0) = 1)
    (zv sv key : Nat → Nat)
    (hz : ∀ i, i < 2 * Ns → bitsVal (sigBlk lam inS (i / 2)) (Ed25519Sig.zS lam (i % 2)) = zv i)
    (hzpad : ∀ i, n ≤ i → zv i = 0) (hs : ∀ i, i < n → sv i < ellNat)
    (hkey : ∀ i, i < n → key i < 2 * Nk) (P : Aff)
    (MS : Nat) (hMS : Ns ≤ MS) (ωS : F) (hclS : ChainClaim MS ωS (sigIn lam inS) (sigOut lam inS) zero P)
    (hpinS : sigOut lam inS (Ns - 1) = P)
    (MK : Nat) (hMK : Nk ≤ MK) (ωK : F)
    (hclK : ChainClaim MK ωK (keyIn inK) (keyOut inK) P (nsmul (natSum (fun i => zv i * sv i) n % ellNat) Baff))
    (hpinK : keyOut inK (Nk - 1) = nsmul (natSum (fun i => zv i * sv i) n % ellNat) Baff)
    (ρ : Nat → F)
    (htie : dot ρ (keyTie inK) (8 * (2 * Nk)) = dot ρ (sigTie lam inS zv key n) (8 * (2 * Nk))) :
    (∀ i, i < n → Core (keyEnc inK (key i)) (sigEnc lam inS i) (sigK lam inS i) (sv i)) ∨
    ZUnique zv (fun i => tOf (keyA inK (key i)) (sigR lam inS i) (sv i) (sigK lam inS i)) n ∨
    RhoUnique ρ (keyTie inK) (sigTie lam inS zv key n) (8 * (2 * Nk)) ∨
    ChainRoot MS ωS (sigIn lam inS) (sigOut lam inS) zero P ∨
    ChainRoot MK ωK (keyIn inK) (keyOut inK) P (nsmul (natSum (fun i => zv i * sv i) n % ellNat) Baff) := by
  refine (chained_of_chainClaim Ns MS hNs hMS ωS _ _ _ _ hclS hpinS).elim (fun hchS => ?_)
    fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  refine (chained_of_chainClaim Nk MK hNk hMK ωK _ _ _ _ hclK hpinK).elim (fun hchK => ?_)
    fun h => Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨sigOk, hP⟩ := sig_side lam hG hl2 hev Ns n hNs hn inS hS hSones zv hz hzpad P hchS
  have hzl : ∀ i, i < n → zv i < 2 ^ 128 := fun i hi =>
    Nat.lt_of_lt_of_le (sigOk i (by omega)).2.2 (Nat.pow_le_pow_right (by decide) hl)
  have onP : onC P := by
    rw [hP]; exact gsum_on_lt hG n fun i hi => nsmul_on hG _ (sigOk i (by omega)).1.on
  obtain ⟨keyOk, hQ⟩ := key_side hG Nk hNk inK hK hKones P _ onP hchK
  rcases tie_side lam Nk n inS inK zv key ρ htie with ht | hbad
  · have hx : ∀ a b, a < 2 → b < 4 → ∀ i, i < n →
        zLimb (zv i) a * bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b) < 2 ^ 128 := by
      intro a b _ _ i hi
      have hzL : zLimb (zv i) a < 2 ^ 64 := by
        have := hzl i hi
        unfold zLimb; split
        · exact Nat.mod_lt _ (by decide)
        · omega
      have hkL : bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (bitsVal_lt ((sigOk i (by omega)).2.1.mono fun x hx =>
          List.mem_of_mem_drop (List.mem_of_mem_take hx)))
          (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hzL hkL) (by decide)
    have hr : ∀ j, j < 2 * Nk →
        keyR inK j % ellNat = bucket (fun i => zv i * sigK lam inS i) key j n % ellNat := by
      intro j hj
      have hb : ∀ a b, a < 2 → b < 4 → bucket (fun i => zLimb (zv i) a *
          bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b)) key j n < 2 ^ 140 := fun a b ha hb' =>
        Nat.lt_of_le_of_lt (bucket_le key j (2 ^ 128 - 1) n fun i hi => by have := hx a b ha hb' i hi; omega)
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn4) (by decide))
      have hv : ∀ a b, a < 2 → b < 4 → (keyBlk inK (j / 2) (Ed25519Key.cSlot (j % 2) a b)).val =
          bucket (fun i => zLimb (zv i) a * bitsVal (sigBlk lam inS (i / 2)) (kPart (i % 2) b)) key j n :=
        fun a b ha hb' => by
          rw [ht j hj a b ha hb', Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hb a b ha hb') (by decide))]
      rw [← cVal_bucket lam _ _ inS zv key n j hv]
      exact ((keyOk j hj).2 fun a b ha hb' => by rw [hv a b ha hb']; exact hb a b ha hb').symm
    have hk : ∀ i, i < n → sigK lam inS i < 2 ^ 256 := fun i hi => by
      have := bitsVal_lt (sigOk i (by omega)).2.1
      simpa [sigK, Ed25519Sig.kS, Ed25519.slots] using this
    obtain ⟨hW, hc⟩ := slot_core hG n (2 * Nk) (sigEnc lam inS) (keyEnc inK) (sigK lam inS) zv sv (keyR inK) key
      (sigR lam inS) (keyA inK) (fun i hi => (sigOk i (by omega)).1) hk (fun j hj => (keyOk j hj).1) hkey hs
      (fun i hi => Nat.lt_trans (hzl i hi) (by decide)) P hP hQ hr
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hW, h⟩)
  · exact Or.inr (Or.inr (Or.inl hbad))


/-- `S` of signature `i` as an integer. -/
def sOf (sigs : List (List UInt8 × List UInt8 × List UInt8)) (i : Nat) : Nat :=
  Spec.leNat ((sigs.getD i ([], [], [])).2.2.drop 32)

/-- **A slot's Ed25519 signatures satisfy `verify_strict`.** For signatures `(msg, key, sig)` (32-byte
keys, 64-byte signatures), the two batch proofs as in `slot_batch_sound` with the verifier's `S`
(`sOf`): if each signature's committed `R_enc` and `k` are its own `R` bytes and
`SHA-512(R ‖ A ‖ msg) mod L`, and its key row's `A_enc` is its key's bytes, then every signature
satisfies `Spec.VerifyStrict` on its exact bytes, or one of the counted events of
`slot_batch_sound` holds.

Who discharges each hypothesis, beyond those of `slot_batch_sound`: `hR`, `hk` the parity link of the
signature copies' slots `1 .. 1024` (`R_enc | k` of both rows) to the binary hash circuit's words
(`HashCircuit.sat_bytes`); `hA` the parity link of the key copies' slots `1 .. 512` to the binary
side's key table row, together with the binary side's check that the `A_enc` each signature hashes is
the row `key i` it is given (`hashco`); `hs` the verifier, from the signatures' bytes.

What the receiver supplies and what links bind (for the slot fold, which consumes this statement):
* bound to the binary side by the parity link (`Ed25519SlotLink`): every signature's `R_enc` and `k`
  (the binary hash proof binds them to the messages the block commits), and every key row's `A_enc`
  (the binary side's key table);
* supplied by the receiver today, one value per signature: `S` (`sOf`, in `σ` and `hs`) and the
  coefficients `zv`, a hash of the bound data; and per slot: the revealed point `P`, the challenges
  `ρ` and the chain challenges.
To reach a receiver that holds only the block's commitment and the epoch key table's root, `S` is to
be linked like `k`, and `σ = Σ z_i s_i` carried by a base-point row of the key proof with the same tie
as the key rows; `z` drawn from one transcript seed. -/
theorem ed25519_slot_verifyStrict (hG : GroupLaw) (hl2 : 2 ≤ lam) (hev : lam % 2 = 0) (hl : lam ≤ 128)
    (sigs : List (List UInt8 × List UInt8 × List UInt8))
    (hlen : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 64)
    (Ns Nk : Nat) (hNs : 0 < Ns) (hNk : 0 < Nk) (hn : sigs.length ≤ 2 * Ns) (hn4 : sigs.length ≤ 4096)
    (inS inK : Nat → F)
    (hS : (stack Ns (Ed25519Sig.circuit lam) (Ed25519Sig.circuit lam).lgStride).Holds inS)
    (hSones : ∀ c, c < Ns → inS (stackIdx ((Ed25519Sig.circuit lam).lgStride 0) c 0) = 1)
    (hK : (stack Nk Ed25519Key.circuit Ed25519Key.circuit.lgStride).Holds inK)
    (hKones : ∀ d, d < Nk → inK (stackIdx (Ed25519Key.circuit.lgStride 0) d 0) = 1)
    (zv key : Nat → Nat)
    (hz : ∀ i, i < 2 * Ns → bitsVal (sigBlk lam inS (i / 2)) (Ed25519Sig.zS lam (i % 2)) = zv i)
    (hzpad : ∀ i, sigs.length ≤ i → zv i = 0) (hs : ∀ i, i < sigs.length → sOf sigs i < ellNat)
    (hkey : ∀ i, i < sigs.length → key i < 2 * Nk) (P : Aff)
    (MS : Nat) (hMS : Ns ≤ MS) (ωS : F) (hclS : ChainClaim MS ωS (sigIn lam inS) (sigOut lam inS) zero P)
    (hpinS : sigOut lam inS (Ns - 1) = P)
    (MK : Nat) (hMK : Nk ≤ MK) (ωK : F)
    (hclK : ChainClaim MK ωK (keyIn inK) (keyOut inK) P
      (nsmul (natSum (fun i => zv i * sOf sigs i) sigs.length % ellNat) Baff))
    (hpinK : keyOut inK (Nk - 1) = nsmul (natSum (fun i => zv i * sOf sigs i) sigs.length % ellNat) Baff)
    (ρ : Nat → F)
    (htie : dot ρ (keyTie inK) (8 * (2 * Nk)) = dot ρ (sigTie lam inS zv key sigs.length) (8 * (2 * Nk)))
    (hR : ∀ i (hi : i < sigs.length), sigEnc lam inS i = Spec.leNat (sigs[i].2.2.take 32))
    (hk : ∀ i (hi : i < sigs.length), sigK lam inS i = Spec.challenge sigs[i].1 sigs[i].2.1 sigs[i].2.2)
    (hA : ∀ i (hi : i < sigs.length), keyEnc inK (key i) = Spec.leNat sigs[i].2.1) :
    (∀ i (hi : i < sigs.length), Spec.VerifyStrict sigs[i].1 sigs[i].2.1 sigs[i].2.2) ∨
    ZUnique zv (fun i => tOf (keyA inK (key i)) (sigR lam inS i) (sOf sigs i) (sigK lam inS i)) sigs.length ∨
    RhoUnique ρ (keyTie inK) (sigTie lam inS zv key sigs.length) (8 * (2 * Nk)) ∨
    ChainRoot MS ωS (sigIn lam inS) (sigOut lam inS) zero P ∨
    ChainRoot MK ωK (keyIn inK) (keyOut inK) P
      (nsmul (natSum (fun i => zv i * sOf sigs i) sigs.length % ellNat) Baff) := by
  rcases slot_batch_sound lam hG hl2 hev hl sigs.length Ns Nk hNs hNk hn hn4 inS inK hS hSones hK hKones zv
    (sOf sigs) key hz hzpad hs hkey P MS hMS ωS hclS hpinS MK hMK ωK hclK hpinK ρ htie with h | h | h
  · refine Or.inl fun i hi => ?_
    obtain ⟨hk32, hs64⟩ := hlen _ (List.getElem_mem hi)
    have c := h i hi
    rw [hA i hi, hR i hi, hk i hi, sOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at c
    exact ⟨hk32, hs64, c⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Stacked


end Dsig.Sidecar.Ed25519Slot


