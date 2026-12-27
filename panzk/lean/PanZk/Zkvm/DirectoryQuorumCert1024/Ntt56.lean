-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Ring
import Dsig.Emit.MlDsa.NttMul

/-!
# The transform of the certificate's ring

`qC = 2^56 - 2^35 + 2^30 + 1`, `psi56 = 5^((qC - 1) / 512) mod qC`, `zeta56 m = psi56^BitRev8(m) mod qC`: the
table `quorum_sig.rs::zetas` holds. `ntt56` and `invNtt56` are the layers of FIPS 204's Algorithms 41 and
42 over this field, which `quorum_sig.rs::{ntt, intt}` run in place.

* `ntt56_negacyclic`: coefficient `k` of `ntt56 (a ⋆ b)` is `ntt56 a k · ntt56 b k mod qC`, for `⋆` the
  product modulo `X^256 + 1` (`Dsig.Emit.MlDsa.negacyclicZ`).
* `invNtt56_ntt56`, `ntt56_invNtt56`: the two round trips. `ntt56_eq_imp`: a canonical polynomial whose
  transform is congruent to `X` is `invNtt56 X`.
* `ntt56_eval`: coefficient `k` of `ntt56 a` is `a(ω_k) mod qC` for `ω_k = rootOf56 k`, and every `ω_k`
  is a root of `X^256 + 1` (`rootOf56_pow_256`).
* `psi56_is_rust_root`: `psi56` is `powMod qC 47 5 ((qC - 1) / 512)`, and `powMod_eq` says `powMod` is the
  power modulo `q`. `psi56_order`: `psi56^512 = 1` and no smaller positive power is `1`.

The proofs are those of `Dsig.Emit.MlDsa.{Ntt, NttMul}` for `q = 8380417`. That development fixes its
prime as a constant (`unfold q; omega` on the literal in the butterfly algebra, `decide` over its table),
so the congruence (`Cong56`), the two transforms and the layer theorems are restated here over `qC` and
`zeta56`; the index arithmetic of a butterfly, the layer constants, the finite sums, `evalZ` and
`negacyclicZ` do not mention the prime and are imported. The three facts about the table
(`zeta56_pair`, `root56_pow`, `root56_pow_256`) are evaluated by the kernel.
-/

namespace PanZk.Zkvm.QuorumCert

open Dsig.Emit.MlDsa (Poly tab tab_getD bitRev8 sumZ negacyclicZ evalZ sumZ_ext sumZ_add sumZ_sub
  sumZ_mul_left sumZ_mul_right sumZ_split sumZ_two sumZ_one sumZ_comm idx_lo idx_hi idx_lo_lt blk_lt
  layer_len layer_LM layer_inv_idx layer_len_pos layer_consts block_lt half_block)

set_option autoImplicit false

/-! ## The root and the table -/

theorem qC_pos : 0 < qC := by decide

/-- `a ^ e mod q` by squaring, over `fuel` bits of `e`. -/
def powMod (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % q
  | fuel + 1, a, e =>
    if e = 0 then 1 % q
    else if e % 2 = 1 then a * powMod q fuel (a * a % q) (e / 2) % q
    else powMod q fuel (a * a % q) (e / 2)

theorem powMod_succ (q fuel a e : Nat) : powMod q (fuel + 1) a e =
    if e = 0 then 1 % q
    else if e % 2 = 1 then a * powMod q fuel (a * a % q) (e / 2) % q
    else powMod q fuel (a * a % q) (e / 2) := rfl

/-- `powMod` is the power modulo `q`, for an exponent of at most `fuel` bits. -/
theorem powMod_eq (q : Nat) : ∀ (fuel a e : Nat), e < 2 ^ fuel → powMod q fuel a e = a ^ e % q
  | 0, a, e, h => by
    have h1 : e < 1 := h
    have he : e = 0 := by omega
    subst he
    rfl
  | fuel + 1, a, e, h => by
    rw [powMod_succ]
    by_cases h0 : e = 0
    · rw [ite_eq_left h0, h0, Nat.pow_zero]
    · rw [ite_eq_right h0]
      have hlt : e / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by rw [Nat.pow_succ]
        omega
      have ih := powMod_eq q fuel (a * a % q) (e / 2) hlt
      have hsq : (a * a % q) ^ (e / 2) % q = a ^ (2 * (e / 2)) % q := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      by_cases h1 : e % 2 = 1
      · rw [ite_eq_left h1, ih, hsq]
        have he : 2 * (e / 2) + 1 = e := by omega
        have hpow : a ^ e = a * a ^ (2 * (e / 2)) := by
          have h2 : a ^ (2 * (e / 2) + 1) = a ^ (2 * (e / 2)) * a := by rw [Nat.pow_succ]
          rw [he] at h2
          rw [h2, Nat.mul_comm]
        rw [hpow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · rw [ite_eq_right h1, ih, hsq]
        have he : 2 * (e / 2) = e := by omega
        rw [he]

/-- A root of `X^256 + 1` modulo `qC`. -/
def psi56 : Nat := 27052943967158448

/-- `psi56 = 5^((qC - 1) / 512) mod qC`, as `quorum_sig.rs::zetas` computes it: the exponent has 47 bits. -/
theorem psi56_is_rust_root : psi56 = powMod qC 47 5 ((qC - 1) / 512) := by decide +kernel

theorem psi56_exponent : (qC - 1) % 512 = 0 ∧ (qC - 1) / 512 < 2 ^ 47 := by decide

theorem psi56_pow_256 : psi56 ^ 256 % qC = qC - 1 := by decide +kernel

/-- **The root has order exactly 512.** -/
theorem psi56_order : psi56 ^ 512 % qC = 1 ∧ ∀ d, d < 511 → psi56 ^ (d + 1) % qC ≠ 1 := by
  decide +kernel

/-- `zetas[m] = psi56^BitRev8(m) mod qC`. -/
def zeta56 (m : Nat) : Nat := psi56 ^ bitRev8 m % qC

theorem zeta56_lt (m : Nat) : zeta56 m < qC := Nat.mod_lt _ qC_pos

/-- `zetas[1]² = -1`, which `quorum_sig_field_and_transform` asserts of the Rust table. -/
theorem zeta56_one_sq : zeta56 1 * zeta56 1 % qC = qC - 1 := by decide +kernel

/-! ## The two transforms (FIPS 204 Algorithms 41 and 42 over `qC`) -/

/-- Coefficient `j` after layer `l` of the forward transform (`len = 128 / 2^l`, root index
    `2^l + j / (2 len)`), from the coefficients `f` before it. -/
def ntt56Step (l : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  let len := 128 >>> l
  let z := zeta56 (2 ^ l + j / (2 * len))
  if j % (2 * len) < len then (f j + z * f (j + len)) % qC
  else (f (j - len) + (qC - z * f j % qC)) % qC

def ntt56Layer (l : Nat) (a : Poly) : Poly := tab (ntt56Step l fun j => a.getD j 0)

/-- The first `n` layers. -/
def ntt56UpTo : Nat → Poly → Poly
  | 0, a => a
  | l + 1, a => ntt56Layer l (ntt56UpTo l a)

/-- The forward transform. -/
def ntt56 (a : Poly) : Poly := ntt56UpTo 8 a

/-- Coefficient `j` after layer `l` of the inverse transform (`len = 2^l`, root index
    `256 / len - 1 - j / (2 len)`, multiplier minus that root). -/
def invNtt56Step (l : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  let len := 1 <<< l
  let z := qC - zeta56 (256 / len - 1 - j / (2 * len))
  if j % (2 * len) < len then (f j + f (j + len)) % qC
  else z * ((f (j - len) + (qC - f j % qC)) % qC) % qC

def invNtt56Layer (l : Nat) (a : Poly) : Poly := tab (invNtt56Step l fun j => a.getD j 0)

def invNtt56UpTo : Nat → Poly → Poly
  | 0, a => a
  | l + 1, a => invNtt56Layer l (invNtt56UpTo l a)

/-- The inverse transform, with `256⁻¹ = 71776085905244161`. -/
def invNtt56 (a : Poly) : Poly :=
  let b := invNtt56UpTo 8 a
  tab fun j => 71776085905244161 * b.getD j 0 % qC

#guard 71776085905244161 * 256 % qC == 1
#guard invNtt56 (ntt56 (tab fun i => (i * 7919 + 3) % qC)) == tab fun j => (j * 7919 + 3) % qC

/-- The zetas of a forward butterfly of layer `7 - k` and of the inverse butterfly of layer `k`
    on the same block multiply to `-1 mod qC`. -/
theorem zeta56_pair : ∀ k, k < 8 → ∀ blk, blk < 2 ^ (7 - k) →
    zeta56 (2 * 2 ^ (7 - k) - 1 - blk) * zeta56 (2 ^ (7 - k) + blk) % qC = qC - 1 := by decide +kernel

/-! ## Modular algebra of the butterflies -/

theorem bf56_sum (a P : Nat) : ((a + P) % qC + (a + (qC - P % qC)) % qC) % qC = 2 * a % qC := by
  unfold qC; omega

theorem bf56_diff (a P : Nat) :
    ((a + P) % qC + (qC - (a + (qC - P % qC)) % qC % qC)) % qC = 2 * P % qC := by
  unfold qC; omega

theorem bf56_inv (b z z' : Nat) (hz' : z' < qC) (hzz : z' * z % qC = qC - 1) (D : Nat)
    (hD : D % qC = 2 * (z * b) % qC) : (qC - z') * D % qC = 2 * b % qC := by
  have h1 : (qC - z') * D % qC = (qC - z') * (2 * (z * b)) % qC := by
    rw [Nat.mul_mod, hD, ← Nat.mul_mod]
  have hle : z' * z ≤ qC * z := Nat.mul_le_mul_right _ (Nat.le_of_lt hz')
  have h2 : (qC - z') * (2 * (z * b)) = 2 * b * (qC * z - z' * z) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    congr 1 <;> ac_rfl
  have h3 : (qC * z - z' * z) % qC = 1 := by
    generalize z' * z = Z at hzz hle
    have : qC * z % qC = 0 := Nat.mul_mod_right qC z
    unfold qC at *; omega
  rw [h1, h2, Nat.mul_mod, h3, Nat.mul_one, Nat.mod_mod]

/-! ## One layer of each transform -/

theorem ntt56Step_lo (l : Nat) (f : Nat → Nat) (j : Nat) (h : j % (2 * (128 >>> l)) < 128 >>> l) :
    ntt56Step l f j = (f j + zeta56 (2 ^ l + j / (2 * (128 >>> l))) * f (j + (128 >>> l))) % qC := by
  simp only [ntt56Step, h, ite_true]

theorem ntt56Step_hi (l : Nat) (f : Nat → Nat) (j : Nat)
    (h : ¬ j % (2 * (128 >>> l)) < 128 >>> l) :
    ntt56Step l f j = (f (j - (128 >>> l)) +
      (qC - zeta56 (2 ^ l + j / (2 * (128 >>> l))) * f j % qC)) % qC := by
  simp only [ntt56Step, h, ite_false]

theorem invNtt56Step_lo (l : Nat) (f : Nat → Nat) (j : Nat) (h : j % (2 * (1 <<< l)) < 1 <<< l) :
    invNtt56Step l f j = (f j + f (j + (1 <<< l))) % qC := by
  simp only [invNtt56Step, h, ite_true]

theorem invNtt56Step_hi (l : Nat) (f : Nat → Nat) (j : Nat) (h : ¬ j % (2 * (1 <<< l)) < 1 <<< l) :
    invNtt56Step l f j = (qC - zeta56 (256 / (1 <<< l) - 1 - j / (2 * (1 <<< l)))) *
      ((f (j - (1 <<< l)) + (qC - f j % qC)) % qC) % qC := by
  simp only [invNtt56Step, h, ite_false]

/-- **The butterfly identity.** Layer `k` of the inverse after layer `7 - k` of the forward
    transform doubles every coefficient. -/
theorem invNtt56Step_ntt56Step (k : Nat) (hk : k < 8) (g : Nat → Nat) (j : Nat) (hj : j < 256) :
    invNtt56Step k (ntt56Step (7 - k) g) j = 2 * g j % qC := by
  have hL := layer_len k hk
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  have hinv := layer_inv_idx k hk
  generalize hlen : 1 <<< k = len at hL hLM hpos hinv
  generalize hM : 2 ^ (7 - k) = M at hLM hinv
  have hpair := zeta56_pair k hk
  rw [hM] at hpair
  by_cases hr : j % (2 * len) < len
  · obtain ⟨h1, h2⟩ := idx_lo hpos hr
    have hjl := idx_lo_lt hpos hLM hj hr
    rw [invNtt56Step_lo _ _ _ (by rw [hlen]; exact hr), hlen]
    rw [ntt56Step_lo _ _ _ (by rw [hL]; exact hr),
      ntt56Step_hi _ _ _ (by rw [hL, h1]; omega)]
    rw [hL, h2, show j + len - len = j by omega]
    exact bf56_sum _ _
  · obtain ⟨h1, h2, h3⟩ := idx_hi (j := j) hpos (by omega)
    have hb := blk_lt hpos hLM hj (j := j)
    have hm := Nat.mod_lt j (show 0 < 2 * len by omega)
    rw [invNtt56Step_hi _ _ _ (by rw [hlen]; exact hr), hlen, hinv]
    rw [ntt56Step_lo (7 - k) g (j - len) (by rw [hL, h1]; omega),
      ntt56Step_hi (7 - k) g j (by rw [hL]; omega)]
    rw [hL, h2, show j - len + len = j by omega]
    have hp := hpair (j / (2 * len)) hb
    rw [hM]
    exact bf56_inv _ _ _ (zeta56_lt _) hp _ (by rw [Nat.mod_mod]; exact bf56_diff _ _)

/-! ## Congruence and scaling -/

theorem ntt56Step_congr (l : Nat) (hl : l < 8) (f f' : Nat → Nat)
    (h : ∀ i, i < 256 → f i % qC = f' i % qC) (j : Nat) (hj : j < 256) :
    ntt56Step l f j = ntt56Step l f' j := by
  have hl' : 7 - (7 - l) = l := by omega
  have hL := layer_len (7 - l) (by omega)
  have hLM := layer_LM (7 - l) (by omega)
  have hpos := layer_len_pos (7 - l) (by omega)
  rw [hl'] at hL
  generalize 1 <<< (7 - l) = len at hL hLM hpos
  generalize 2 ^ (7 - (7 - l)) = M at hLM
  by_cases hr : j % (2 * len) < len
  · have hjl := idx_lo_lt hpos hLM hj hr
    rw [ntt56Step_lo _ _ _ (by rw [hL]; exact hr), ntt56Step_lo _ _ _ (by rw [hL]; exact hr), hL,
      Nat.add_mod, h j hj, Nat.mul_mod, h _ hjl, ← Nat.mul_mod, ← Nat.add_mod]
  · have ⟨_, _, h3⟩ := idx_hi hpos (by omega) (j := j)
    rw [ntt56Step_hi _ _ _ (by rw [hL]; exact hr), ntt56Step_hi _ _ _ (by rw [hL]; exact hr), hL,
      Nat.add_mod, h (j - len) (by omega), ← Nat.add_mod, Nat.mul_mod, h j hj, ← Nat.mul_mod]

theorem invNtt56Step_congr (k : Nat) (hk : k < 8) (f f' : Nat → Nat)
    (h : ∀ i, i < 256 → f i % qC = f' i % qC) (j : Nat) (hj : j < 256) :
    invNtt56Step k f j = invNtt56Step k f' j := by
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  generalize hlen : 1 <<< k = len at hLM hpos
  generalize 2 ^ (7 - k) = M at hLM
  by_cases hr : j % (2 * len) < len
  · have hjl := idx_lo_lt hpos hLM hj hr
    rw [← hlen] at hr
    rw [invNtt56Step_lo _ _ _ hr, invNtt56Step_lo _ _ _ hr, hlen, Nat.add_mod, h j hj, h _ hjl,
      ← Nat.add_mod]
  · have ⟨_, _, h3⟩ := idx_hi hpos (by omega) (j := j)
    rw [← hlen] at hr
    rw [invNtt56Step_hi _ _ _ hr, invNtt56Step_hi _ _ _ hr, hlen, h j hj, Nat.add_mod,
      h (j - len) (by omega), ← Nat.add_mod]

theorem mul_mod_inner56 (c x : Nat) : c * (x % qC) % qC = c * x % qC := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem invNtt56Step_scale (k : Nat) (c : Nat) (f : Nat → Nat) (j : Nat) :
    invNtt56Step k (fun i => c * f i % qC) j = c * invNtt56Step k f j % qC := by
  by_cases hr : j % (2 * (1 <<< k)) < 1 <<< k
  · rw [invNtt56Step_lo _ _ _ hr, invNtt56Step_lo _ _ _ hr, mul_mod_inner56, Nat.mul_add,
      Nat.add_mod (c * f j)]
  · rw [invNtt56Step_hi _ _ _ hr, invNtt56Step_hi _ _ _ hr]
    generalize qC - zeta56 (256 / (1 <<< k) - 1 - j / (2 * (1 <<< k))) = z
    generalize f (j - (1 <<< k)) = a
    generalize f j = b
    -- `(c a + (qC - c b)) ≡ c (a + (qC - b))`
    have key : (c * a % qC + (qC - c * b % qC % qC)) % qC = c * ((a + (qC - b % qC)) % qC) % qC := by
      have e1 : c * ((a + (qC - b % qC)) % qC) % qC = c * (a + (qC - b % qC)) % qC := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [e1, Nat.mul_add, Nat.mul_sub]
      have hb : b % qC < qC := Nat.mod_lt _ qC_pos
      have hle : c * (b % qC) ≤ c * qC := Nat.mul_le_mul_left _ (Nat.le_of_lt hb)
      have hcb : c * b % qC = c * (b % qC) % qC := (mul_mod_inner56 c b).symm
      rw [hcb]
      generalize c * a = A
      generalize c * (b % qC) = B at hle
      have hcq : c * qC % qC = 0 := Nat.mul_mod_left c qC
      generalize c * qC = C at hle hcq
      unfold qC at *; omega
    rw [key, mul_mod_inner56, mul_mod_inner56, Nat.mul_left_comm z c]

/-! ## The round trip -/

theorem ntt56Step_lt (l : Nat) (f : Nat → Nat) (j : Nat) : ntt56Step l f j < qC := by
  by_cases h : j % (2 * (128 >>> l)) < 128 >>> l
  · rw [ntt56Step_lo l f j h]
    exact Nat.mod_lt _ qC_pos
  · rw [ntt56Step_hi l f j h]
    exact Nat.mod_lt _ qC_pos

theorem ntt56UpTo_lt (a : Poly) (l : Nat) (j : Nat) (hl : 0 < l) (hj : j < 256) :
    (ntt56UpTo l a).getD j 0 < qC := by
  cases l with
  | zero => exact absurd hl (Nat.lt_irrefl 0)
  | succ l =>
    show (tab (ntt56Step l fun i => (ntt56UpTo l a).getD i 0)).getD j 0 < qC
    rw [tab_getD _ hj]
    exact ntt56Step_lt l _ j

theorem invNtt56UpTo_ntt56 (a : Poly) : ∀ k, k ≤ 8 → ∀ j, j < 256 →
    (invNtt56UpTo k (ntt56 a)).getD j 0 = 2 ^ k * (ntt56UpTo (8 - k) a).getD j 0 % qC
  | 0, _, j, hj => by
    simp only [invNtt56UpTo, ntt56, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact (Nat.mod_eq_of_lt (ntt56UpTo_lt a 8 j (by decide) hj)).symm
  | k + 1, hk, j, hj => by
    have ih := invNtt56UpTo_ntt56 a k (by omega)
    simp only [invNtt56UpTo, invNtt56Layer]
    rw [tab_getD _ hj]
    have e1 : invNtt56Step k (fun i => (invNtt56UpTo k (ntt56 a)).getD i 0) j =
        invNtt56Step k (fun i => 2 ^ k * (ntt56UpTo (8 - k) a).getD i 0 % qC) j :=
      invNtt56Step_congr k (by omega) _ _ (fun i hi => by rw [ih i hi]) j hj
    rw [e1, invNtt56Step_scale k]
    have e2 : 8 - k = (7 - k) + 1 := by omega
    have e3 : invNtt56Step k (fun i => (ntt56UpTo (8 - k) a).getD i 0) j =
        invNtt56Step k (ntt56Step (7 - k) fun i => (ntt56UpTo (7 - k) a).getD i 0) j := by
      refine invNtt56Step_congr k (by omega) _ _ (fun i hi => ?_) j hj
      rw [e2]
      simp only [ntt56UpTo, ntt56Layer]
      rw [tab_getD _ hi]
    rw [e3, invNtt56Step_ntt56Step k (by omega) _ j hj, show 8 - (k + 1) = 7 - k by omega,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]

/-- **`NTT^{-1}(NTT(a)) = a`** for a polynomial with coefficients in `[0, qC)`. -/
theorem invNtt56_ntt56 (a : Poly) (j : Nat) (hj : j < 256) :
    (invNtt56 (ntt56 a)).getD j 0 = a.getD j 0 % qC := by
  simp only [invNtt56]
  rw [tab_getD _ hj, invNtt56UpTo_ntt56 a 8 (Nat.le_refl _) j hj]
  simp only [Nat.sub_self, ntt56UpTo]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod]
  have : 71776085905244161 * 2 ^ 8 % qC = 1 := by decide
  rw [this, Nat.one_mul, Nat.mod_mod]

theorem invNtt56UpTo_congr (X Y : Poly) (h : ∀ j, j < 256 → X.getD j 0 % qC = Y.getD j 0 % qC) :
    ∀ k, k ≤ 8 → ∀ j, j < 256 → (invNtt56UpTo k X).getD j 0 % qC = (invNtt56UpTo k Y).getD j 0 % qC
  | 0, _, j, hj => h j hj
  | k + 1, hk, j, hj => by
    simp only [invNtt56UpTo, invNtt56Layer]
    rw [tab_getD _ hj, tab_getD _ hj,
      invNtt56Step_congr k (by omega) _ _ (invNtt56UpTo_congr X Y h k (by omega)) j hj]

theorem invNtt56_congr (X Y : Poly) (h : ∀ j, j < 256 → X.getD j 0 % qC = Y.getD j 0 % qC)
    (j : Nat) (hj : j < 256) : (invNtt56 X).getD j 0 = (invNtt56 Y).getD j 0 := by
  simp only [invNtt56]
  rw [tab_getD _ hj, tab_getD _ hj, Nat.mul_mod,
    invNtt56UpTo_congr X Y h 8 (Nat.le_refl _) j hj, ← Nat.mul_mod]

/-- A polynomial with coefficients in `[0, qC)` whose `NTT` is congruent to `X` is `NTT^{-1}(X)`. -/
theorem ntt56_eq_imp (w X : Poly) (hw : ∀ j, j < 256 → w.getD j 0 < qC)
    (h : ∀ j, j < 256 → (ntt56 w).getD j 0 % qC = X.getD j 0 % qC) (j : Nat) (hj : j < 256) :
    w.getD j 0 = (invNtt56 X).getD j 0 := by
  rw [← invNtt56_congr _ _ h j hj, invNtt56_ntt56 w j hj, Nat.mod_eq_of_lt (hw j hj)]

theorem ntt56UpTo_congr (a b : Poly) (h : ∀ j, j < 256 → a.getD j 0 % qC = b.getD j 0 % qC) :
    ∀ l, l ≤ 8 → ∀ j, j < 256 → (ntt56UpTo l a).getD j 0 % qC = (ntt56UpTo l b).getD j 0 % qC
  | 0, _, j, hj => h j hj
  | l + 1, hl, j, hj => by
    simp only [ntt56UpTo, ntt56Layer]
    rw [tab_getD _ hj, tab_getD _ hj,
      ntt56Step_congr l (by omega) _ _ (ntt56UpTo_congr a b h l (by omega)) j hj]

/-- `x + (qC - z) y ≡ x - z y`, the subtracting butterfly of the circuit against Algorithm 41. -/
theorem sub_mul_mod56 (x y z : Nat) (hz : z ≤ qC) : (x + (qC - z) * y) % qC = (x + (qC - z * y % qC)) % qC := by
  rw [Nat.sub_mul]
  have hle : z * y ≤ qC * y := Nat.mul_le_mul_right _ hz
  have h0 : qC * y % qC = 0 := Nat.mul_mod_right qC y
  generalize z * y = P at hle
  generalize qC * y = Q at hle h0
  unfold qC at *; omega




/-! ## Congruence mod `qC` over `Int` -/

/-- `x ≡ y (mod qC)`. -/
def Cong56 (x y : Int) : Prop := (qC : Int) ∣ x - y

namespace Cong56

theorem refl (x : Int) : Cong56 x x := by
  unfold Cong56; rw [Int.sub_self]; exact Int.dvd_zero _

theorem of_eq {x y : Int} (h : x = y) : Cong56 x y := h ▸ refl x

theorem symm {x y : Int} (h : Cong56 x y) : Cong56 y x := by
  unfold Cong56 at *
  have := Int.dvd_neg.mpr h
  rwa [Int.neg_sub] at this

theorem trans {x y z : Int} (h1 : Cong56 x y) (h2 : Cong56 y z) : Cong56 x z := by
  unfold Cong56 at *
  have := Int.dvd_add h1 h2
  rwa [show x - y + (y - z) = x - z by omega] at this

theorem add {a b c d : Int} (h1 : Cong56 a b) (h2 : Cong56 c d) : Cong56 (a + c) (b + d) := by
  unfold Cong56 at *
  have := Int.dvd_add h1 h2
  rwa [show a - b + (c - d) = a + c - (b + d) by omega] at this

theorem sub {a b c d : Int} (h1 : Cong56 a b) (h2 : Cong56 c d) : Cong56 (a - c) (b - d) := by
  unfold Cong56 at *
  have := Int.dvd_sub h1 h2
  rwa [show a - b - (c - d) = a - c - (b - d) by omega] at this

theorem neg {a b : Int} (h : Cong56 a b) : Cong56 (-a) (-b) := by
  unfold Cong56 at *
  rw [show -a - -b = -(a - b) by omega]
  exact Int.dvd_neg.mpr h

theorem mul {a b c d : Int} (h1 : Cong56 a b) (h2 : Cong56 c d) : Cong56 (a * c) (b * d) := by
  unfold Cong56 at *
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by grind]
  exact Int.dvd_add (Int.dvd_trans h1 (Int.dvd_mul_right _ _))
    (Int.dvd_trans h2 (Int.dvd_mul_left _ _))

theorem pow {a b : Int} (h : Cong56 a b) : ∀ n : Nat, Cong56 (a ^ n) (b ^ n)
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact refl _
  | n + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact mul (pow h n) h

theorem q_zero : Cong56 (qC : Int) 0 := by
  unfold Cong56; rw [Int.sub_zero]; exact Int.dvd_refl _

theorem emod (x : Int) : Cong56 (x % (qC : Int)) x := by
  unfold Cong56
  rw [Int.emod_def, show x - (qC : Int) * (x / qC) - x = -((qC : Int) * (x / qC)) by omega]
  exact Int.dvd_neg.mpr (Int.dvd_mul_right _ _)

theorem natCast_mod (n : Nat) : Cong56 ((n % qC : Nat) : Int) n := by
  rw [Int.natCast_emod]; exact emod _

theorem toNat_emod (x : Int) : Cong56 (((x % (qC : Int)).toNat : Nat) : Int) x := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; exact emod _

theorem natCast_sub_of_le {z : Nat} (h : z ≤ qC) : Cong56 ((qC - z : Nat) : Int) (-(z : Int)) := by
  rw [Int.ofNat_sub h]
  exact (sub q_zero (refl _)).trans (of_eq (by omega))

theorem natCast_sub_mod (a : Nat) : Cong56 ((qC - a % qC : Nat) : Int) (-(a : Int)) :=
  (natCast_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ qC_pos))).trans (neg (natCast_mod a))

/-- On naturals, the congruence is equality of residues. -/
theorem nat_iff (a b : Nat) : Cong56 a b ↔ a % qC = b % qC := by
  unfold Cong56
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_emod,
    ← Int.natCast_emod]
  exact Int.ofNat_inj

theorem eq_of_lt {a b : Nat} (h : Cong56 a b) (ha : a < qC) (hb : b < qC) : a = b := by
  have := (nat_iff a b).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

end Cong56

/-! ## Evaluation -/

theorem sumZ_congr56 {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → Cong56 (f i) (g i)) :
    Cong56 (sumZ n f) (sumZ n g) := by
  induction n with
  | zero => exact Cong56.refl _
  | succ n ih => exact Cong56.add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem evalZ_congr56 {f g : Nat → Int} (w : Int) (h : ∀ i, i < 256 → Cong56 (f i) (g i)) :
    Cong56 (evalZ f w) (evalZ g w) :=
  sumZ_congr56 fun i hi => Cong56.mul (h i hi) (Cong56.refl _)

/-- Evaluation at a root of `X^256 + 1` takes the negacyclic product to the product. -/
theorem evalZ_negacyclic56 (a b : Nat → Int) (w : Int) (hw : Cong56 (w ^ 256) (-1)) :
    Cong56 (evalZ (negacyclicZ a b) w) (evalZ a w * evalZ b w) := by
  have lhs : evalZ (negacyclicZ a b) w = sumZ 256 fun i => sumZ 256 fun j =>
      (if i ≤ j then a i * b (j - i) else -(a i * b (256 + j - i))) * w ^ j := by
    unfold evalZ negacyclicZ
    rw [sumZ_comm]
    exact sumZ_ext fun j _ => (sumZ_mul_right _ _ _).symm
  have rhs : evalZ a w * evalZ b w =
      sumZ 256 fun i => sumZ 256 fun m => a i * w ^ i * (b m * w ^ m) := by
    unfold evalZ
    rw [← sumZ_mul_right]
    exact sumZ_ext fun i _ => (sumZ_mul_left _ _ _).symm
  rw [lhs, rhs]
  refine sumZ_congr56 fun i hi => ?_
  rw [sumZ_split 256 i (by omega), sumZ_split 256 (256 - i) (by omega),
    show 256 - (256 - i) = i by omega, Int.add_comm (sumZ (256 - i) _)]
  refine Cong56.add (sumZ_congr56 fun v hv => ?_) (Cong56.of_eq (sumZ_ext fun u _ => ?_))
  · -- the wrapped terms: `w^(256 + v) ≡ -w^v`
    rw [ite_eq_right (by omega), show 256 + v - i = 256 - i + v by omega]
    have hp : w ^ i * w ^ (256 - i + v) = w ^ 256 * w ^ v := by
      rw [← Int.pow_add, ← Int.pow_add, show i + (256 - i + v) = 256 + v by omega]
    have e : a i * w ^ i * (b (256 - i + v) * w ^ (256 - i + v)) =
        a i * b (256 - i + v) * (w ^ 256 * w ^ v) := by
      rw [← hp]; ac_rfl
    rw [e]
    refine Cong56.trans ?_ (Cong56.mul (Cong56.refl _) (Cong56.mul hw (Cong56.refl _))).symm
    exact Cong56.of_eq (by grind)
  · rw [ite_eq_left (by omega), show i + u - i = u by omega, Int.pow_add]
    grind

/-! ## The roots -/

/-- The root of `X^256 + 1` at which coefficient `k` of `NTT(a)` evaluates `a`. -/
def rootOf56 (k : Nat) : Nat := if k % 2 = 0 then zeta56 (128 + k / 2) else qC - zeta56 (128 + k / 2)

/-- `ω_k^(L/2) ≡ ±ζ` for the root `ζ` that splits the block of length `L` containing `k` at
    layer `l`, with sign `+` on the lower half. -/
theorem root56_pow : ∀ l, l < 8 → ∀ k, k < 256 → rootOf56 k ^ (128 >>> l) % qC =
    if k % (2 * (128 >>> l)) < 128 >>> l then zeta56 (2 ^ l + k / (2 * (128 >>> l)))
    else qC - zeta56 (2 ^ l + k / (2 * (128 >>> l))) := by decide +kernel

theorem root56_pow_256 : ∀ k, k < 256 → rootOf56 k ^ 256 % qC = qC - 1 := by decide +kernel

theorem root56_pow_lo (l : Nat) (hl : l < 8) (k : Nat) (hk : k < 256)
    (h : k % (2 * (128 >>> l)) < 128 >>> l) :
    Cong56 ((rootOf56 k : Int) ^ (128 >>> l)) (zeta56 (2 ^ l + k / (2 * (128 >>> l)))) := by
  have e := root56_pow l hl k hk
  rw [ite_eq_left h] at e
  rw [← Int.natCast_pow, ← e]
  exact (Cong56.natCast_mod _).symm

theorem root56_pow_hi (l : Nat) (hl : l < 8) (k : Nat) (hk : k < 256)
    (h : ¬ k % (2 * (128 >>> l)) < 128 >>> l) :
    Cong56 ((rootOf56 k : Int) ^ (128 >>> l)) (-(zeta56 (2 ^ l + k / (2 * (128 >>> l))) : Int)) := by
  have e := root56_pow l hl k hk
  rw [ite_eq_right h] at e
  rw [← Int.natCast_pow]
  exact (Cong56.natCast_mod _).symm.trans (e ▸ Cong56.natCast_sub_of_le (Nat.le_of_lt (zeta56_lt _)))

/-- Each `ω_k` is a root of `X^256 + 1` mod `qC`. -/
theorem rootOf56_pow_256 (k : Nat) (hk : k < 256) : Cong56 ((rootOf56 k : Int) ^ 256) (-1) := by
  rw [← Int.natCast_pow]
  refine (Cong56.natCast_mod _).symm.trans ?_
  rw [root56_pow_256 k hk]
  exact Cong56.natCast_sub_of_le (by decide)

/-! ## One forward layer as a congruence -/

theorem ntt56Step_lo_cong (l L : Nat) (hL : 128 >>> l = L) (hpos : 0 < L) (F : Nat → Nat)
    (b t : Nat) (ht : t < L) :
    Cong56 (ntt56Step l F (2 * L * b + t))
      ((F (2 * L * b + t) : Int) + (zeta56 (2 ^ l + b) : Int) * F (2 * L * b + t + L)) := by
  have hm : (2 * L * b + t) % (2 * L) = t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : (2 * L * b + t) / (2 * L) = b := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [ntt56Step_lo l F _ (by rw [hL, hm]; exact ht), hL, hd]
  exact (Cong56.natCast_mod _).trans (Cong56.of_eq (by push_cast; rfl))

theorem ntt56Step_hi_cong (l L : Nat) (hL : 128 >>> l = L) (hpos : 0 < L) (F : Nat → Nat)
    (b t : Nat) (ht : t < L) :
    Cong56 (ntt56Step l F (2 * L * b + (L + t)))
      ((F (2 * L * b + t) : Int) - (zeta56 (2 ^ l + b) : Int) * F (2 * L * b + (L + t))) := by
  have hm : (2 * L * b + (L + t)) % (2 * L) = L + t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : (2 * L * b + (L + t)) / (2 * L) = b := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [ntt56Step_hi l F _ (by rw [hL, hm]; omega), hL, hd,
    show 2 * L * b + (L + t) - L = 2 * L * b + t by omega]
  refine (Cong56.natCast_mod _).trans ?_
  rw [Int.natCast_add]
  refine (Cong56.add (Cong56.refl _) (Cong56.natCast_sub_mod _)).trans (Cong56.of_eq ?_)
  push_cast; omega

/-- `(x + z y) ω ≡ x ω + y (u ω)` when `u ≡ z`: one half of a butterfly, evaluated. -/
theorem butterfly56_eval (x y z u ω : Int) (h : Cong56 u z) :
    Cong56 ((x + z * y) * ω) (x * ω + y * (u * ω)) := by
  refine (Cong56.of_eq (by grind : (x + z * y) * ω = x * ω + y * (z * ω))).trans ?_
  exact Cong56.add (Cong56.refl _) (Cong56.mul (Cong56.refl _) (Cong56.mul h (Cong56.refl _))).symm

/-- One layer, evaluated at `ω_k`: the half block containing `k` after layer `l` evaluates like
    the whole block before it. -/
theorem layer56_eval (l : Nat) (hl : l < 8) (F G : Nat → Nat)
    (hG : ∀ p, p < 256 → G p = ntt56Step l F p) (k : Nat) (hk : k < 256) :
    Cong56 (sumZ (128 >>> l) fun t => (G ((128 >>> l) * (k / (128 >>> l)) + t) : Int) *
        (rootOf56 k : Int) ^ t)
      (sumZ (2 * (128 >>> l)) fun t => (F (2 * (128 >>> l) * (k / (2 * (128 >>> l))) + t) : Int) *
        (rootOf56 k : Int) ^ t) := by
  obtain ⟨-, -, hpos, hLM⟩ := layer_consts l hl
  have hb := blk_lt hpos hLM hk
  have hhb := half_block (k := k) hpos
  by_cases hr : k % (2 * (128 >>> l)) < 128 >>> l
  · have hω := root56_pow_lo l hl k hk hr
    rw [ite_eq_left hr, Nat.add_zero] at hhb
    rw [hhb]
    generalize hL : 128 >>> l = L at *
    generalize k / (2 * L) = b at *
    rw [sumZ_two, ← sumZ_add]
    refine sumZ_congr56 fun t ht => ?_
    rw [hG _ (block_lt hLM hb (by omega)), Int.pow_add]
    refine (Cong56.mul (ntt56Step_lo_cong l L hL hpos F b t ht) (Cong56.refl _)).trans ?_
    rw [show 2 * L * b + t + L = 2 * L * b + (L + t) by omega]
    exact butterfly56_eval _ _ _ _ _ hω
  · have hω := root56_pow_hi l hl k hk hr
    rw [ite_eq_right hr] at hhb
    rw [hhb]
    generalize hL : 128 >>> l = L at *
    generalize k / (2 * L) = b at *
    rw [sumZ_two, ← sumZ_add]
    refine sumZ_congr56 fun t ht => ?_
    rw [Nat.add_assoc, hG _ (block_lt hLM hb (by omega)), Int.pow_add]
    refine (Cong56.mul (ntt56Step_hi_cong l L hL hpos F b t ht) (Cong56.refl _)).trans ?_
    rw [Int.sub_eq_add_neg, ← Int.neg_mul]
    exact butterfly56_eval _ _ _ _ _ hω

/-- **The Cooley-Tukey invariant.** After `l` layers, the block of length `256 >>> l` containing
    `k` evaluates at `ω_k` to `a(ω_k)`. -/
theorem ntt56UpTo_eval (a : Poly) (k : Nat) (hk : k < 256) : ∀ l, l ≤ 8 →
    Cong56 (sumZ (256 >>> l) fun t =>
        ((ntt56UpTo l a).getD ((256 >>> l) * (k / (256 >>> l)) + t) 0 : Int) * (rootOf56 k : Int) ^ t)
      (evalZ (fun i => (a.getD i 0 : Int)) (rootOf56 k))
  | 0, _ => by
    apply Cong56.of_eq
    simp only [Nat.shiftRight_zero, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.zero_add, ntt56UpTo,
      evalZ]
  | l + 1, hl => by
    have ih := ntt56UpTo_eval a k hk l (by omega)
    obtain ⟨h1, h2, -, -⟩ := layer_consts l (by omega)
    rw [h1] at ih
    rw [h2]
    refine Cong56.trans ?_ ih
    refine layer56_eval l (by omega) (fun i => (ntt56UpTo l a).getD i 0)
      (fun i => (ntt56UpTo (l + 1) a).getD i 0) (fun p hp => ?_) k hk
    simp only [ntt56UpTo, ntt56Layer]
    rw [tab_getD _ hp]

/-- **The NTT evaluates at the roots of `X^256 + 1`.** Coefficient `k` of `NTT(a)` is
    `a(ω_k) mod qC`. -/
theorem ntt56_eval (a : Poly) (k : Nat) (hk : k < 256) :
    Cong56 ((ntt56 a).getD k 0) (evalZ (fun i => (a.getD i 0 : Int)) (rootOf56 k)) := by
  have h := ntt56UpTo_eval a k hk 8 (Nat.le_refl _)
  rw [show (256 >>> 8 : Nat) = 1 from rfl, sumZ_one, Nat.div_one, Nat.one_mul, Nat.add_zero,
    Int.pow_zero, Int.mul_one] at h
  exact h

theorem ntt56_tabNat_eval (f : Nat → Nat) (k : Nat) (hk : k < 256) :
    Cong56 ((ntt56 (tab f)).getD k 0) (evalZ (fun i => (f i : Int)) (rootOf56 k)) :=
  (ntt56_eval _ k hk).trans (Cong56.of_eq (sumZ_ext fun i hi => by dsimp only; rw [tab_getD _ hi]))

theorem ntt56_tab_eval (f : Nat → Int) (k : Nat) (hk : k < 256) :
    Cong56 ((ntt56 (tab fun j => (f j % (qC : Int)).toNat)).getD k 0) (evalZ f (rootOf56 k)) :=
  (ntt56_tabNat_eval _ k hk).trans (evalZ_congr56 _ fun _ _ => Cong56.toNat_emod _)

/-! ## Linearity and multiplicativity -/

/-- **The NTT is linear mod `qC`.** -/
theorem ntt56_linear (c d : Int) (f g : Nat → Int) (k : Nat) (hk : k < 256) :
    Cong56 ((ntt56 (tab fun j => ((c * f j + d * g j) % (qC : Int)).toNat)).getD k 0)
      (c * (ntt56 (tab fun j => (f j % (qC : Int)).toNat)).getD k 0 +
        d * (ntt56 (tab fun j => (g j % (qC : Int)).toNat)).getD k 0) := by
  refine (ntt56_tab_eval _ k hk).trans ?_
  refine Cong56.trans (Cong56.of_eq ?_)
    (Cong56.add (Cong56.mul (Cong56.refl c) (ntt56_tab_eval f k hk).symm)
      (Cong56.mul (Cong56.refl d) (ntt56_tab_eval g k hk).symm))
  unfold evalZ
  rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_add]
  exact sumZ_ext fun i _ => by grind

/-- `NTT(f + g) = NTT(f) + NTT(g)` on residues. -/
theorem ntt56_add_mod (f g : Nat → Nat) (k : Nat) (hk : k < 256) :
    (ntt56 (tab fun j => (f j + g j) % qC)).getD k 0 % qC =
      ((ntt56 (tab f)).getD k 0 + (ntt56 (tab g)).getD k 0) % qC := by
  refine (Cong56.nat_iff _ _).mp ((ntt56_tabNat_eval _ k hk).trans ?_)
  refine Cong56.trans ?_ (Cong56.of_eq (Int.natCast_add _ _)).symm
  refine Cong56.trans ?_ (Cong56.add (ntt56_tabNat_eval f k hk) (ntt56_tabNat_eval g k hk)).symm
  refine (evalZ_congr56 _ fun i _ => Cong56.natCast_mod _).trans (Cong56.of_eq ?_)
  unfold evalZ
  rw [← sumZ_add]
  exact sumZ_ext fun i _ => by push_cast; grind

/-- **The NTT turns negacyclic products into pointwise products.** -/
theorem ntt56_negacyclic (a b : Nat → Int) (k : Nat) (hk : k < 256) :
    (ntt56 (tab fun j => (negacyclicZ a b j % (qC : Int)).toNat)).getD k 0 % qC =
      (ntt56 (tab fun j => (a j % (qC : Int)).toNat)).getD k 0 *
        (ntt56 (tab fun j => (b j % (qC : Int)).toNat)).getD k 0 % qC := by
  refine (Cong56.nat_iff _ _).mp ((ntt56_tab_eval _ k hk).trans ?_)
  rw [Int.natCast_mul]
  exact (evalZ_negacyclic56 a b _ (rootOf56_pow_256 k hk)).trans
    (Cong56.mul (ntt56_tab_eval a k hk).symm (ntt56_tab_eval b k hk).symm)

/-! ## `NTT ∘ NTT^{-1} = id` -/

/-- Algorithm 41 layer `l` as a congruence, on both halves. -/
theorem ntt56Step_cong (l : Nat) (f : Nat → Nat) (j : Nat) :
    Cong56 (ntt56Step l f j)
      (if j % (2 * (128 >>> l)) < 128 >>> l then
        (f j : Int) + zeta56 (2 ^ l + j / (2 * (128 >>> l))) * f (j + (128 >>> l))
      else (f (j - (128 >>> l)) : Int) - zeta56 (2 ^ l + j / (2 * (128 >>> l))) * f j) := by
  by_cases hr : j % (2 * (128 >>> l)) < 128 >>> l
  · rw [ntt56Step_lo l f j hr, ite_eq_left hr]
    exact (Cong56.natCast_mod _).trans (Cong56.of_eq (by push_cast; rfl))
  · rw [ntt56Step_hi l f j hr, ite_eq_right hr]
    refine (Cong56.natCast_mod _).trans ?_
    rw [Int.natCast_add]
    refine (Cong56.add (Cong56.refl _) (Cong56.natCast_sub_mod _)).trans (Cong56.of_eq ?_)
    push_cast; omega

theorem ntt56Step_scale (l : Nat) (c : Nat) (f : Nat → Nat) (j : Nat) :
    Cong56 (ntt56Step l (fun i => c * f i % qC) j) (c * ntt56Step l f j) := by
  refine (ntt56Step_cong l _ j).trans ?_
  refine Cong56.trans ?_ (Cong56.mul (Cong56.refl c) (ntt56Step_cong l f j)).symm
  split
  · refine (Cong56.add (Cong56.natCast_mod _)
      (Cong56.mul (Cong56.refl _) (Cong56.natCast_mod _))).trans (Cong56.of_eq ?_)
    push_cast; grind
  · refine (Cong56.sub (Cong56.natCast_mod _)
      (Cong56.mul (Cong56.refl _) (Cong56.natCast_mod _))).trans (Cong56.of_eq ?_)
    push_cast; grind

/-- The inverse butterfly as a congruence: `(qC - z') (a + (qC - b)) ≡ -z' (a - b)`. -/
theorem invBf56_cong (z a b : Nat) (hz : z ≤ qC) :
    Cong56 (((qC - z) * ((a + (qC - b % qC)) % qC) % qC : Nat) : Int) (-(z : Int) * (a - b)) := by
  refine (Cong56.natCast_mod _).trans ?_
  rw [Int.natCast_mul]
  refine Cong56.mul (Cong56.natCast_sub_of_le hz) ((Cong56.natCast_mod _).trans ?_)
  rw [Int.natCast_add]
  exact (Cong56.add (Cong56.refl _) (Cong56.natCast_sub_mod _)).trans (Cong56.of_eq (by omega))

/-- **The forward-after-inverse butterfly identity.** Layer `7 - k` of Algorithm 41 after
    layer `k` of Algorithm 42 doubles every coefficient. -/
theorem ntt56Step_invNtt56Step (k : Nat) (hk : k < 8) (g : Nat → Nat) (j : Nat) (hj : j < 256) :
    Cong56 (ntt56Step (7 - k) (invNtt56Step k g) j) (2 * (g j : Int)) := by
  have hL := layer_len k hk
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  have hinv := layer_inv_idx k hk
  have hpair := zeta56_pair k hk
  generalize hlen : 1 <<< k = len at hL hLM hpos hinv
  generalize hM : 2 ^ (7 - k) = M at hLM hinv hpair
  have hb := blk_lt hpos hLM hj
  -- `ζ' ζ ≡ -1` for the two zetas of the block
  have hzz : Cong56 ((zeta56 (2 * M - 1 - j / (2 * len)) : Int) * zeta56 (2 ^ (7 - k) + j / (2 * len)))
      (-1) := by
    rw [hM, ← Int.natCast_mul]
    refine (Cong56.natCast_mod _).symm.trans ?_
    rw [hpair _ hb]
    exact Cong56.natCast_sub_of_le (by decide)
  have key : ∀ x y : Int, Cong56 ((zeta56 (2 ^ (7 - k) + j / (2 * len)) : Int) *
      (-(zeta56 (2 * M - 1 - j / (2 * len)) : Int) * (x - y))) (x - y) := by
    intro x y
    refine (Cong56.of_eq (by grind)).trans
      ((Cong56.mul (Cong56.neg hzz) (Cong56.refl (x - y))).trans (Cong56.of_eq (by omega)))
  refine (ntt56Step_cong _ _ j).trans ?_
  rw [hL]
  by_cases hr : j % (2 * len) < len
  · obtain ⟨h1, h2⟩ := idx_lo hpos hr
    rw [ite_eq_left hr]
    have e1 : invNtt56Step k g j = (g j + g (j + len)) % qC := by
      rw [invNtt56Step_lo _ _ _ (by rw [hlen]; exact hr), hlen]
    have e2 : invNtt56Step k g (j + len) = (qC - zeta56 (2 * M - 1 - j / (2 * len))) *
        ((g j + (qC - g (j + len) % qC)) % qC) % qC := by
      rw [invNtt56Step_hi _ _ _ (by rw [hlen, h1]; omega), hlen, hinv, h2,
        show j + len - len = j by omega]
    rw [e1, e2]
    refine (Cong56.add (Cong56.natCast_mod _) (Cong56.mul (Cong56.refl _)
      (invBf56_cong _ _ _ (Nat.le_of_lt (zeta56_lt _))))).trans ?_
    refine (Cong56.add (Cong56.refl _) (key _ _)).trans (Cong56.of_eq ?_)
    push_cast; omega
  · obtain ⟨h1, h2, h3⟩ := idx_hi (j := j) hpos (by omega)
    have hm := Nat.mod_lt j (show 0 < 2 * len by omega)
    rw [ite_eq_right hr]
    have e1 : invNtt56Step k g (j - len) = (g (j - len) + g j) % qC := by
      rw [invNtt56Step_lo _ _ _ (by rw [hlen, h1]; omega), hlen, show j - len + len = j by omega]
    have e2 : invNtt56Step k g j = (qC - zeta56 (2 * M - 1 - j / (2 * len))) *
        ((g (j - len) + (qC - g j % qC)) % qC) % qC := by
      rw [invNtt56Step_hi _ _ _ (by rw [hlen]; exact hr), hlen, hinv]
    rw [e1, e2]
    refine (Cong56.sub (Cong56.natCast_mod _) (Cong56.mul (Cong56.refl _)
      (invBf56_cong _ _ _ (Nat.le_of_lt (zeta56_lt _))))).trans ?_
    refine (Cong56.sub (Cong56.refl _) (key _ _)).trans (Cong56.of_eq ?_)
    push_cast; omega

theorem ntt56UpTo_invNtt56 (X : Poly) : ∀ l, l ≤ 8 → ∀ j, j < 256 →
    Cong56 ((ntt56UpTo l (invNtt56 X)).getD j 0)
      (2 ^ l * 71776085905244161 * ((invNtt56UpTo (8 - l) X).getD j 0 : Int))
  | 0, _, j, hj => by
    show Cong56 (((tab fun j => 71776085905244161 * (invNtt56UpTo 8 X).getD j 0 % qC).getD j 0 : Nat) : Int)
      (2 ^ 0 * 71776085905244161 * ((invNtt56UpTo (8 - 0) X).getD j 0 : Int))
    rw [tab_getD _ hj]
    refine (Cong56.natCast_mod _).trans (Cong56.of_eq ?_)
    rw [Int.natCast_mul, Int.pow_zero, Int.one_mul]; rfl
  | l + 1, hl, j, hj => by
    have ih := ntt56UpTo_invNtt56 X l (by omega)
    simp only [ntt56UpTo, ntt56Layer]
    rw [tab_getD _ hj]
    -- the previous layer is `2^l s` times the inverse layer `7 - l`
    have e1 : ntt56Step l (fun i => (ntt56UpTo l (invNtt56 X)).getD i 0) j =
        ntt56Step l (fun i => 2 ^ l * 71776085905244161 * (invNtt56UpTo (8 - l) X).getD i 0 % qC) j := by
      refine ntt56Step_congr l (by omega) _ _ (fun i hi => ?_) j hj
      rw [Nat.mod_mod]
      refine (Cong56.nat_iff _ _).mp ((ih i hi).trans ?_)
      refine Cong56.of_eq ?_
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; rfl
    have e2 : ntt56Step l (fun i => (invNtt56UpTo (8 - l) X).getD i 0) j =
        ntt56Step (7 - (7 - l)) (invNtt56Step (7 - l) fun i => (invNtt56UpTo (7 - l) X).getD i 0) j := by
      rw [show 7 - (7 - l) = l by omega]
      refine ntt56Step_congr l (by omega) _ _ (fun i hi => ?_) j hj
      rw [show 8 - l = (7 - l) + 1 by omega]
      simp only [invNtt56UpTo, invNtt56Layer]
      rw [tab_getD _ hi]
    rw [e1]
    refine (ntt56Step_scale l (2 ^ l * 71776085905244161) _ j).trans ?_
    rw [e2]
    refine (Cong56.mul (Cong56.refl _) (ntt56Step_invNtt56Step (7 - l) (by omega) _ j hj)).trans
      (Cong56.of_eq ?_)
    rw [show 8 - (l + 1) = 7 - l by omega, Int.natCast_mul, Int.natCast_pow, Int.pow_succ]
    generalize ((invNtt56UpTo (7 - l) X).getD j 0 : Int) = x
    generalize (2 : Int) ^ l = y
    grind

/-- **`NTT(NTT^{-1}(X)) = X`** for `X` with coefficients in `[0, qC)`. -/
theorem ntt56_invNtt56 (X : Poly) (hX : ∀ j, j < 256 → X.getD j 0 < qC) (k : Nat) (hk : k < 256) :
    (ntt56 (invNtt56 X)).getD k 0 = X.getD k 0 := by
  refine Cong56.eq_of_lt ?_ (ntt56UpTo_lt _ 8 k (by decide) hk) (hX k hk)
  refine (ntt56UpTo_invNtt56 X 8 (Nat.le_refl _) k hk).trans ?_
  simp only [Nat.sub_self, invNtt56UpTo]
  refine (Cong56.mul (Cong56.of_eq (by decide : (2 ^ 8 * 71776085905244161 : Int) = 1 + qC * 255))
    (Cong56.refl _)).trans ?_
  refine Cong56.trans (Cong56.mul (Cong56.add (Cong56.refl 1)
    (Cong56.mul Cong56.q_zero (Cong56.refl _))) (Cong56.refl _)) (Cong56.of_eq ?_)
  simp

/-! ## The premises, inhabited; and what the statements refuse -/

/-- The premise of `ntt56_invNtt56` holds of a transformed polynomial. -/
theorem ntt56_canonical (a : Poly) (j : Nat) (hj : j < 256) : (ntt56 a).getD j 0 < qC :=
  ntt56UpTo_lt a 8 j (by decide) hj

/-- Both round trips on one polynomial: `ntt56 (invNtt56 (ntt56 a)) = ntt56 a`, coefficient by
coefficient. -/
theorem ntt56_round_trip (a : Poly) (k : Nat) (hk : k < 256) :
    (ntt56 (invNtt56 (ntt56 a))).getD k 0 = (ntt56 a).getD k 0 :=
  ntt56_invNtt56 (ntt56 a) (fun j hj => ntt56_canonical a j hj) k hk

-- `X · X^255 = -1` modulo `X^256 + 1`: the product's constant coefficient, and all 256 coefficients of
-- its transform against the transforms' products.
#guard
  let x : Nat → Int := fun i => if i = 1 then 1 else 0
  let y : Nat → Int := fun i => if i = 255 then 1 else 0
  let p := ntt56 (tab fun j => (negacyclicZ x y j % (qC : Int)).toNat)
  let a := ntt56 (tab fun j => (x j % (qC : Int)).toNat)
  let b := ntt56 (tab fun j => (y j % (qC : Int)).toNat)
  negacyclicZ x y 0 == -1 &&
    (List.range 256).all fun k => p.getD k 0 % qC == a.getD k 0 * b.getD k 0 % qC

/-- The cyclic product is not what the transform multiplies: with `+` for the wrapped terms the
constant coefficient of `X · X^255` would be `1`, and the transforms' products give `qC - 1`. -/
#tooth tooth_not_cyclic : psi56 ^ 256 % qC ≠ 1 ∧ psi56 ^ 256 % qC = qC - 1 := by decide +kernel

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.ntt56_negacyclic PanZk.Zkvm.QuorumCert.invNtt56_ntt56
  PanZk.Zkvm.QuorumCert.ntt56_invNtt56 PanZk.Zkvm.QuorumCert.ntt56_eq_imp
  PanZk.Zkvm.QuorumCert.ntt56_eval PanZk.Zkvm.QuorumCert.ntt56_linear
  PanZk.Zkvm.QuorumCert.rootOf56_pow_256 PanZk.Zkvm.QuorumCert.psi56_is_rust_root
  PanZk.Zkvm.QuorumCert.powMod_eq PanZk.Zkvm.QuorumCert.psi56_order
  PanZk.Zkvm.QuorumCert.ntt56_round_trip PanZk.Zkvm.QuorumCert.tooth_not_cyclic
