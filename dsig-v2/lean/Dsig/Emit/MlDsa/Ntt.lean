import Dsig.Emit.MlDsa.Spec

/-! # `NTT^{-1} ∘ NTT = id` on `Z_q^256`

Layer `k` of Algorithm 42 undoes layer `7 - k` of Algorithm 41 up to a factor `2`
(`invNttStep_nttStep`: the two butterflies pair the same indices, and their zetas multiply to
`-1 mod q`, `zeta_pair`), all layers respect congruence mod `q` and scaling, so
`invNttUpTo 8 ∘ ntt` is multiplication by `256`, which `invNtt` divides out
(`invNtt_ntt`). With `invNtt_congr` this gives `ntt_eq_imp`: a canonical `w` whose `NTT` is
congruent to `X` is `NTT^{-1}(X)`.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

theorem q_pos : 0 < q := by decide

/-! ## Index arithmetic of one butterfly -/

theorem idx_lo {len j : Nat} (hlen : 0 < len) (hr : j % (2 * len) < len) :
    (j + len) % (2 * len) = j % (2 * len) + len ∧ (j + len) / (2 * len) = j / (2 * len) := by
  have hD : 0 < 2 * len := by omega
  have hj := Nat.mod_add_div j (2 * len)
  have e : j + len = (j % (2 * len) + len) + 2 * len * (j / (2 * len)) := by omega
  have hlt : j % (2 * len) + len < 2 * len := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hD,
    Nat.div_eq_of_lt hlt]
  omega

theorem idx_hi {len j : Nat} (hlen : 0 < len) (hr : len ≤ j % (2 * len)) :
    (j - len) % (2 * len) = j % (2 * len) - len ∧ (j - len) / (2 * len) = j / (2 * len) ∧
      len ≤ j := by
  have hD : 0 < 2 * len := by omega
  have hj := Nat.mod_add_div j (2 * len)
  have hm := Nat.mod_lt j hD
  have e : j - len = (j % (2 * len) - len) + 2 * len * (j / (2 * len)) := by omega
  have hlt : j % (2 * len) - len < 2 * len := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hD,
    Nat.div_eq_of_lt hlt]
  omega

theorem idx_lo_lt {len M j : Nat} (hlen : 0 < len) (hLM : 2 * len * M = 256) (hj : j < 256)
    (hr : j % (2 * len) < len) : j + len < 256 := by
  have hD : 0 < 2 * len := by omega
  have hj' := Nat.mod_add_div j (2 * len)
  have ht : j / (2 * len) < M := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    rw [Nat.mul_comm]; omega
  have h1 : 2 * len * (j / (2 * len) + 1) ≤ 2 * len * M := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

theorem blk_lt {len M j : Nat} (hlen : 0 < len) (hLM : 2 * len * M = 256) (hj : j < 256) :
    j / (2 * len) < M := by
  have hD : 0 < 2 * len := by omega
  apply (Nat.div_lt_iff_lt_mul hD).mpr
  rw [Nat.mul_comm]; omega

/-! ## Layer constants -/

theorem layer_len : ∀ k, k < 8 → 128 >>> (7 - k) = 1 <<< k := by decide

theorem layer_LM : ∀ k, k < 8 → 2 * (1 <<< k) * 2 ^ (7 - k) = 256 := by decide

theorem layer_inv_idx : ∀ k, k < 8 → 256 / (1 <<< k) = 2 * 2 ^ (7 - k) := by decide

theorem layer_len_pos : ∀ k, k < 8 → 0 < 1 <<< k := by decide

set_option maxRecDepth 20000 in
/-- The zetas of a forward butterfly of layer `7 - k` and of the inverse butterfly of layer `k`
    on the same block multiply to `-1 mod q`. -/
theorem zeta_pair : ∀ k, k < 8 → ∀ blk, blk < 2 ^ (7 - k) →
    zeta (2 * 2 ^ (7 - k) - 1 - blk) * zeta (2 ^ (7 - k) + blk) % q = q - 1 := by decide

/-! ## Modular algebra of the butterflies -/

theorem bf_sum (a P : Nat) : ((a + P) % q + (a + (q - P % q)) % q) % q = 2 * a % q := by
  unfold q; omega

theorem bf_diff (a P : Nat) :
    ((a + P) % q + (q - (a + (q - P % q)) % q % q)) % q = 2 * P % q := by
  unfold q; omega

theorem bf_inv (b z z' : Nat) (hz' : z' < q) (hzz : z' * z % q = q - 1) (D : Nat)
    (hD : D % q = 2 * (z * b) % q) : (q - z') * D % q = 2 * b % q := by
  have h1 : (q - z') * D % q = (q - z') * (2 * (z * b)) % q := by
    rw [Nat.mul_mod, hD, ← Nat.mul_mod]
  have hle : z' * z ≤ q * z := Nat.mul_le_mul_right _ (Nat.le_of_lt hz')
  have h2 : (q - z') * (2 * (z * b)) = 2 * b * (q * z - z' * z) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    congr 1 <;> ac_rfl
  have h3 : (q * z - z' * z) % q = 1 := by
    generalize z' * z = Z at hzz hle
    have : q * z % q = 0 := Nat.mul_mod_right q z
    unfold q at *; omega
  rw [h1, h2, Nat.mul_mod, h3, Nat.mul_one, Nat.mod_mod]

/-! ## One layer of each transform -/

theorem nttStep_lo (l : Nat) (f : Nat → Nat) (j : Nat) (h : j % (2 * (128 >>> l)) < 128 >>> l) :
    nttStep l f j = (f j + zeta (2 ^ l + j / (2 * (128 >>> l))) * f (j + (128 >>> l))) % q := by
  simp only [nttStep, h, ite_true]

theorem nttStep_hi (l : Nat) (f : Nat → Nat) (j : Nat)
    (h : ¬ j % (2 * (128 >>> l)) < 128 >>> l) :
    nttStep l f j = (f (j - (128 >>> l)) +
      (q - zeta (2 ^ l + j / (2 * (128 >>> l))) * f j % q)) % q := by
  simp only [nttStep, h, ite_false]

theorem invNttStep_lo (l : Nat) (f : Nat → Nat) (j : Nat) (h : j % (2 * (1 <<< l)) < 1 <<< l) :
    invNttStep l f j = (f j + f (j + (1 <<< l))) % q := by
  simp only [invNttStep, h, ite_true]

theorem invNttStep_hi (l : Nat) (f : Nat → Nat) (j : Nat) (h : ¬ j % (2 * (1 <<< l)) < 1 <<< l) :
    invNttStep l f j = (q - zeta (256 / (1 <<< l) - 1 - j / (2 * (1 <<< l)))) *
      ((f (j - (1 <<< l)) + (q - f j % q)) % q) % q := by
  simp only [invNttStep, h, ite_false]

/-- **The butterfly identity.** Layer `k` of the inverse after layer `7 - k` of the forward
    transform doubles every coefficient. -/
theorem invNttStep_nttStep (k : Nat) (hk : k < 8) (g : Nat → Nat) (j : Nat) (hj : j < 256) :
    invNttStep k (nttStep (7 - k) g) j = 2 * g j % q := by
  have hL := layer_len k hk
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  have hinv := layer_inv_idx k hk
  generalize hlen : 1 <<< k = len at hL hLM hpos hinv
  generalize hM : 2 ^ (7 - k) = M at hLM hinv
  have hpair := zeta_pair k hk
  rw [hM] at hpair
  by_cases hr : j % (2 * len) < len
  · obtain ⟨h1, h2⟩ := idx_lo hpos hr
    have hjl := idx_lo_lt hpos hLM hj hr
    rw [invNttStep_lo _ _ _ (by rw [hlen]; exact hr), hlen]
    rw [nttStep_lo _ _ _ (by rw [hL]; exact hr),
      nttStep_hi _ _ _ (by rw [hL, h1]; omega)]
    rw [hL, h2, show j + len - len = j by omega]
    exact bf_sum _ _
  · obtain ⟨h1, h2, h3⟩ := idx_hi (j := j) hpos (by omega)
    have hb := blk_lt hpos hLM hj (j := j)
    have hm := Nat.mod_lt j (show 0 < 2 * len by omega)
    rw [invNttStep_hi _ _ _ (by rw [hlen]; exact hr), hlen, hinv]
    rw [nttStep_lo (7 - k) g (j - len) (by rw [hL, h1]; omega),
      nttStep_hi (7 - k) g j (by rw [hL]; omega)]
    rw [hL, h2, show j - len + len = j by omega]
    have hp := hpair (j / (2 * len)) hb
    rw [hM]
    exact bf_inv _ _ _ (zeta_lt _) hp _ (by rw [Nat.mod_mod]; exact bf_diff _ _)

/-! ## Congruence and scaling -/

theorem nttStep_congr (l : Nat) (hl : l < 8) (f f' : Nat → Nat)
    (h : ∀ i, i < 256 → f i % q = f' i % q) (j : Nat) (hj : j < 256) :
    nttStep l f j = nttStep l f' j := by
  have hl' : 7 - (7 - l) = l := by omega
  have hL := layer_len (7 - l) (by omega)
  have hLM := layer_LM (7 - l) (by omega)
  have hpos := layer_len_pos (7 - l) (by omega)
  rw [hl'] at hL
  generalize 1 <<< (7 - l) = len at hL hLM hpos
  generalize 2 ^ (7 - (7 - l)) = M at hLM
  by_cases hr : j % (2 * len) < len
  · have hjl := idx_lo_lt hpos hLM hj hr
    rw [nttStep_lo _ _ _ (by rw [hL]; exact hr), nttStep_lo _ _ _ (by rw [hL]; exact hr), hL,
      Nat.add_mod, h j hj, Nat.mul_mod, h _ hjl, ← Nat.mul_mod, ← Nat.add_mod]
  · have ⟨_, _, h3⟩ := idx_hi hpos (by omega) (j := j)
    rw [nttStep_hi _ _ _ (by rw [hL]; exact hr), nttStep_hi _ _ _ (by rw [hL]; exact hr), hL,
      Nat.add_mod, h (j - len) (by omega), ← Nat.add_mod, Nat.mul_mod, h j hj, ← Nat.mul_mod]

theorem invNttStep_congr (k : Nat) (hk : k < 8) (f f' : Nat → Nat)
    (h : ∀ i, i < 256 → f i % q = f' i % q) (j : Nat) (hj : j < 256) :
    invNttStep k f j = invNttStep k f' j := by
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  generalize hlen : 1 <<< k = len at hLM hpos
  generalize 2 ^ (7 - k) = M at hLM
  by_cases hr : j % (2 * len) < len
  · have hjl := idx_lo_lt hpos hLM hj hr
    rw [← hlen] at hr
    rw [invNttStep_lo _ _ _ hr, invNttStep_lo _ _ _ hr, hlen, Nat.add_mod, h j hj, h _ hjl,
      ← Nat.add_mod]
  · have ⟨_, _, h3⟩ := idx_hi hpos (by omega) (j := j)
    rw [← hlen] at hr
    rw [invNttStep_hi _ _ _ hr, invNttStep_hi _ _ _ hr, hlen, h j hj, Nat.add_mod,
      h (j - len) (by omega), ← Nat.add_mod]

theorem mul_mod_inner (c x : Nat) : c * (x % q) % q = c * x % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem invNttStep_scale (k : Nat) (c : Nat) (f : Nat → Nat) (j : Nat) :
    invNttStep k (fun i => c * f i % q) j = c * invNttStep k f j % q := by
  by_cases hr : j % (2 * (1 <<< k)) < 1 <<< k
  · rw [invNttStep_lo _ _ _ hr, invNttStep_lo _ _ _ hr, mul_mod_inner, Nat.mul_add,
      Nat.add_mod (c * f j)]
  · rw [invNttStep_hi _ _ _ hr, invNttStep_hi _ _ _ hr]
    generalize q - zeta (256 / (1 <<< k) - 1 - j / (2 * (1 <<< k))) = z
    generalize f (j - (1 <<< k)) = a
    generalize f j = b
    -- `(c a + (q - c b)) ≡ c (a + (q - b))`
    have key : (c * a % q + (q - c * b % q % q)) % q = c * ((a + (q - b % q)) % q) % q := by
      have e1 : c * ((a + (q - b % q)) % q) % q = c * (a + (q - b % q)) % q := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [e1, Nat.mul_add, Nat.mul_sub]
      have hb : b % q < q := Nat.mod_lt _ q_pos
      have hle : c * (b % q) ≤ c * q := Nat.mul_le_mul_left _ (Nat.le_of_lt hb)
      have hcb : c * b % q = c * (b % q) % q := (mul_mod_inner c b).symm
      rw [hcb]
      generalize c * a = A
      generalize c * (b % q) = B at hle
      have hcq : c * q % q = 0 := Nat.mul_mod_left c q
      generalize c * q = C at hle hcq
      unfold q at *; omega
    rw [key, mul_mod_inner, mul_mod_inner, Nat.mul_left_comm z c]

/-! ## The round trip -/

theorem nttUpTo_lt (a : Poly) (l : Nat) (j : Nat) (hl : 0 < l) : (nttUpTo l a).getD j 0 < q := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  simp only [nttUpTo, nttLayer, tab]
  by_cases hj : j < 256
  · simp [Array.getD, hj, nttStep]
    split <;> exact Nat.mod_lt _ q_pos
  · simp [Array.getD, hj, q_pos]

theorem invNttUpTo_ntt (a : Poly) : ∀ k, k ≤ 8 → ∀ j, j < 256 →
    (invNttUpTo k (ntt a)).getD j 0 = 2 ^ k * (nttUpTo (8 - k) a).getD j 0 % q
  | 0, _, j, _ => by
    simp only [invNttUpTo, ntt, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact (Nat.mod_eq_of_lt (nttUpTo_lt a 8 j (by decide))).symm
  | k + 1, hk, j, hj => by
    have ih := invNttUpTo_ntt a k (by omega)
    simp only [invNttUpTo, invNttLayer]
    rw [tab_getD _ hj]
    have e1 : invNttStep k (fun i => (invNttUpTo k (ntt a)).getD i 0) j =
        invNttStep k (fun i => 2 ^ k * (nttUpTo (8 - k) a).getD i 0 % q) j :=
      invNttStep_congr k (by omega) _ _ (fun i hi => by rw [ih i hi]) j hj
    rw [e1, invNttStep_scale k]
    have e2 : 8 - k = (7 - k) + 1 := by omega
    have e3 : invNttStep k (fun i => (nttUpTo (8 - k) a).getD i 0) j =
        invNttStep k (nttStep (7 - k) fun i => (nttUpTo (7 - k) a).getD i 0) j := by
      refine invNttStep_congr k (by omega) _ _ (fun i hi => ?_) j hj
      rw [e2]
      simp only [nttUpTo, nttLayer]
      rw [tab_getD _ hi]
    rw [e3, invNttStep_nttStep k (by omega) _ j hj, show 8 - (k + 1) = 7 - k by omega,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]

/-- **`NTT^{-1}(NTT(a)) = a`** for a polynomial with coefficients in `[0, q)`. -/
theorem invNtt_ntt (a : Poly) (j : Nat) (hj : j < 256) :
    (invNtt (ntt a)).getD j 0 = a.getD j 0 % q := by
  simp only [invNtt]
  rw [tab_getD _ hj, invNttUpTo_ntt a 8 (Nat.le_refl _) j hj]
  simp only [Nat.sub_self, nttUpTo]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod]
  have : 8347681 * 2 ^ 8 % q = 1 := by decide
  rw [this, Nat.one_mul, Nat.mod_mod]

theorem invNttUpTo_congr (X Y : Poly) (h : ∀ j, j < 256 → X.getD j 0 % q = Y.getD j 0 % q) :
    ∀ k, k ≤ 8 → ∀ j, j < 256 → (invNttUpTo k X).getD j 0 % q = (invNttUpTo k Y).getD j 0 % q
  | 0, _, j, hj => h j hj
  | k + 1, hk, j, hj => by
    simp only [invNttUpTo, invNttLayer]
    rw [tab_getD _ hj, tab_getD _ hj,
      invNttStep_congr k (by omega) _ _ (invNttUpTo_congr X Y h k (by omega)) j hj]

theorem invNtt_congr (X Y : Poly) (h : ∀ j, j < 256 → X.getD j 0 % q = Y.getD j 0 % q)
    (j : Nat) (hj : j < 256) : (invNtt X).getD j 0 = (invNtt Y).getD j 0 := by
  simp only [invNtt]
  rw [tab_getD _ hj, tab_getD _ hj, Nat.mul_mod,
    invNttUpTo_congr X Y h 8 (Nat.le_refl _) j hj, ← Nat.mul_mod]

/-- A polynomial with coefficients in `[0, q)` whose `NTT` is congruent to `X` is `NTT^{-1}(X)`. -/
theorem ntt_eq_imp (w X : Poly) (hw : ∀ j, j < 256 → w.getD j 0 < q)
    (h : ∀ j, j < 256 → (ntt w).getD j 0 % q = X.getD j 0 % q) (j : Nat) (hj : j < 256) :
    w.getD j 0 = (invNtt X).getD j 0 := by
  rw [← invNtt_congr _ _ h j hj, invNtt_ntt w j hj, Nat.mod_eq_of_lt (hw j hj)]

theorem nttUpTo_congr (a b : Poly) (h : ∀ j, j < 256 → a.getD j 0 % q = b.getD j 0 % q) :
    ∀ l, l ≤ 8 → ∀ j, j < 256 → (nttUpTo l a).getD j 0 % q = (nttUpTo l b).getD j 0 % q
  | 0, _, j, hj => h j hj
  | l + 1, hl, j, hj => by
    simp only [nttUpTo, nttLayer]
    rw [tab_getD _ hj, tab_getD _ hj,
      nttStep_congr l (by omega) _ _ (nttUpTo_congr a b h l (by omega)) j hj]

/-- `x + (q - z) y ≡ x - z y`, the subtracting butterfly of the circuit against Algorithm 41. -/
theorem sub_mul_mod (x y z : Nat) (hz : z ≤ q) : (x + (q - z) * y) % q = (x + (q - z * y % q)) % q := by
  rw [Nat.sub_mul]
  have hle : z * y ≤ q * y := Nat.mul_le_mul_right _ hz
  have h0 : q * y % q = 0 := Nat.mul_mod_right q y
  generalize z * y = P at hle
  generalize q * y = Q at hle h0
  unfold q at *; omega

end Dsig.Emit.MlDsa
