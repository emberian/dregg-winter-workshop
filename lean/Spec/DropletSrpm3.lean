import Spec.Prelude
import Spec.StreamReinsPire
import Spec.PreDecryptSketch

/-!
# Droplet Routing Privacy, Non-Vacuous Post-Commit `SRPM3` Soundness (`M31`), & Sticky Cohort / Coded `(K, N)` Onion Guarantees

Formalizes:
1. **Mersenne Prime Field `𝔽_{M31}` (`M31 = 2^31 - 1 = 2,147,483,647`, `m31_is_prime`):**
   Kernel-verified Pocklington primality proof (`F = 31 · 151 · 331 > √M31`) and constructive
   Euclidean `FieldOps (Fin M31)` + `FiniteFieldEnum (Fin M31) M31` (zero `Classical.choice`).
2. **Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`):**
   Sending `K + T` evaluations of a degree-`(K + T - 1)` ramp polynomial to a single worker uniquely
   determines all `K` secret inputs.
3. **Negative Floor 4b (`precommit_gamma_forgery_floor`):**
   Knowing `γ` before response commitment lets `1` worker forge `y + δ` (`δ ≠ 0`, `⟨γ, δ⟩ = 0`), and
   lets colluding workers forge `SRPM3 Obs. 1` monic polynomials vanishing on all honest points AND at `γ₀`.
4. **Positive Theorems 3a & 3a' (`disjoint_routing_t_privacy`, `cauchy_ramp_disjoint_t_privacy`):**
   Both Shamir ramp and exact `dragons-breath-core/src/spray.rs` systematic/LT + Cauchy-mask droplets
   give an explicit two-sided uniform mask bijection on `F^T` for any `m ≤ T` observed droplets.
5. **Non-Vacuous Post-Commit `SRPM3` Freivalds Soundness (`postcommit_freivalds_soundness`, `_m31`):**
   Models a Phase-1 adversary committing strip vector `y ∈ 𝔽_p^w` **before** challenge `γ ∈ 𝔽_p^w`
   is sampled:
   - **Honest Completeness (`0` false positives):** `y = XW ⟹ ∀ γ, ⟨γ, y⟩ = ⟨X, W γ⟩` (proved from
     `bilinear_spark_associativity`, zero `P → P` circularity!).
   - **Exact Schwartz–Zippel Cardinality:** `∀ y ≠ XW`, `|{γ ∈ 𝔽_p^w | ⟨γ, y⟩ = ⟨X, W γ⟩}| = p^{w - 1}`
     out of `p^w` (`1 / p` cheat rate per probe) and `(p^{w - 1})^k` out of `(p^w)^k` (`1 / p^k`
     across `k` independent probes), instantiated concretely over `𝔽_{M31}`!
6. **Cohort-Intersection Separation & Coded `(K, N)` Circuit Recovery
   (`cohort_intersection_random_vs_sticky_separation`, `coded_kn_stripe_exact_recovery`):**
   Separates naive per-turn random `B`-of-`U` relay/cohort re-sampling (`1 + (B - 1) · ((B - 1)/(U - 1))^m`,
   `< 2` survivors at `T = 3` for `B = 128, U = 4097`) from `EpochDirectory` sticky cohort pinning
   (`= B` intra-epoch, `≥ B - e · d_max` across `e` bounded-churn epochs), and proves `1`-tick `0`-retry
   Lagrange stripe recovery across `N` `3`-hop relay-disjoint circuits under `≤ N - K` relay drops/faults!
-/

namespace Spec.DropletSrpm3

open Spec.Prelude
open Spec.StreamReinsPire
open Spec.PreDecryptSketch

set_option autoImplicit false

/-! ## 1. Mersenne Prime `M31 = 2^31 - 1` (`m31_is_prime`) & Constructive `FieldOps (Fin M31)` -/

/-- Canonical `DragonsBreath` Mersenne modulus `M31 = 2^31 - 1 = 2,147,483,647`. -/
def M31 : Nat := (1 <<< 31) - 1

theorem m31_decimal : M31 = 2147483647 := by decide

private theorem powMod_self_mod (b e m : Nat) :
    (powModSpec b e m) % m = powModSpec b e m := by
  cases e with
  | zero => exact Nat.mod_mod 1 m
  | succ k => exact Nat.mod_mod _ m

private theorem powMod_lt {b e m : Nat} (hm : 0 < m) : powModSpec b e m < m := by
  cases e with
  | zero => exact Nat.mod_lt 1 hm
  | succ k => exact Nat.mod_lt _ hm

private theorem powMod_add (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ + e₂) m = (powModSpec b e₁ m * powModSpec b e₂ m) % m
  | 0, m => by
    simp only [Nat.add_zero, powModSpec, Nat.mul_mod_mod, Nat.mul_one]
    exact (powMod_self_mod b e₁ m).symm
  | k + 1, m => by
    rw [← Nat.add_assoc, powModSpec, powModSpec, powMod_add b e₁ k m,
        Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]

private theorem powMod_mul (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ * e₂) m = powModSpec (powModSpec b e₁ m) e₂ m
  | 0, _ => rfl
  | k + 1, m => by
    rw [Nat.mul_succ, powMod_add, powMod_mul b e₁ k m, powModSpec,
        powMod_self_mod, Nat.mul_comm]

private theorem powMod_one_base : ∀ (e m : Nat), powModSpec 1 e m = 1 % m
  | 0, _ => rfl
  | k + 1, m => by rw [powModSpec, powMod_one_base k m, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]

private theorem powMod_mod_of_dvd {b e p q : Nat} (hdvd : q ∣ p) :
    powModSpec b e p % q = powModSpec (b % q) e q := by
  rcases hdvd with ⟨k, hp⟩
  rw [Nat.mul_comm] at hp
  subst hp
  induction e with
  | zero => exact Nat.mod_mul_left_mod 1 k q
  | succ n ih =>
    simp only [powModSpec]
    rw [Nat.mod_mul_left_mod, Nat.mul_mod (powModSpec b n (k * q)), ih,
        Nat.mod_mul_left_mod b k q, Nat.mod_mod]

private theorem noDivisorIn_sound_local (n : Nat) :
    ∀ (count lo d : Nat), noDivisorIn n lo count = true → lo ≤ d → d < lo + count → ¬ (d ∣ n)
  | 0, _, _, _, hlo, hlt => by omega
  | count + 1, lo, d, hok, hlo, hlt => by
    unfold noDivisorIn at hok
    cases hrem : Nat.beq (n % lo) 0 with
    | true => rw [hrem] at hok; cases hok
    | false =>
      rw [hrem] at hok
      by_cases hdeq : d = lo
      · subst hdeq
        intro hdvd
        rw [Nat.mod_eq_zero_of_dvd hdvd] at hrem
        cases hrem
      · exact noDivisorIn_sound_local n count (lo + 1) d hok (by omega) (by omega)

private theorem isPrime_of_trial_div_local (n bound : Nat)
    (hn : 2 ≤ n) (hb : 2 ≤ bound) (hsq : n < bound * bound)
    (hchk : noDivisorIn n 2 (bound - 2) = true) : IsPrime n := by
  refine ⟨hn, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdn : d = n
  · exact Or.inr hdn
  exfalso
  rcases hd with ⟨e, he⟩
  have hdPos : 0 < d := by
    by_cases hd0 : d = 0
    · subst hd0; simp at he; omega
    · omega
  have heGt1 : 1 < e := by
    by_cases he0 : e = 0
    · subst he0; simp at he; omega
    by_cases he1 : e = 1
    · subst he1; simp at he; exact absurd he.symm hdn
    omega
  by_cases hdLt : d < bound
  · exact noDivisorIn_sound_local n (bound - 2) 2 d hchk (by omega) (by omega) ⟨e, he⟩
  · have heLt : e < bound := by
      by_cases hge : bound ≤ e
      · have := Nat.mul_le_mul (show bound ≤ d by omega) hge; omega
      · omega
    exact noDivisorIn_sound_local n (bound - 2) 2 e hchk (by omega) (by omega)
      ⟨d, by rw [Nat.mul_comm]; exact he⟩

private theorem prime_dvd_of_dvd_mul_prime {d m p : Nat}
    (hp : IsPrime p) (hdvd : d ∣ m * p) (hnot : ¬ (d ∣ m)) : p ∣ d := by
  have hgDvdP : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  rcases hp.2 (Nat.gcd d p) hgDvdP with hg1 | hgp
  · exact False.elim (hnot (Nat.Coprime.dvd_of_dvd_mul_right hg1 hdvd))
  · exact hgp ▸ Nat.gcd_dvd_left d p

private theorem bezout_not_one_mod_q {q c x y N : Nat}
    (hqGt1 : 1 < q) (hqDvdN : q ∣ N) (hcGe1 : 1 ≤ c)
    (hBez : x * (c - 1) = y * N + 1) : c % q ≠ 1 := by
  intro hc1
  have hqDvdC : q ∣ (c - 1) := ⟨c / q, by have := Nat.div_add_mod c q; omega⟩
  rcases hqDvdC with ⟨u, hu⟩
  rcases hqDvdN with ⟨v, hv⟩
  have hqDvd1 : q ∣ 1 := by
    have h1 : x * (q * u) = y * (q * v) + 1 := by rw [← hu, ← hv]; exact hBez
    have h2 : q * (x * u) = q * (y * v) + 1 := by
      have ha : x * (q * u) = q * (x * u) := by rw [← Nat.mul_assoc, Nat.mul_comm x q, Nat.mul_assoc]
      have hb : y * (q * v) = q * (y * v) := by rw [← Nat.mul_assoc, Nat.mul_comm y q, Nat.mul_assoc]
      omega
    refine ⟨x * u - y * v, ?_⟩
    rw [Nat.mul_sub]
    omega
  have := Nat.le_of_dvd (by decide) hqDvd1
  omega

private theorem exists_min_nat_m31 {P : Nat → Prop} [DecidablePred P] :
    ∀ (n : Nat), P n → ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases hfilt : (List.range n).filter (fun x => decide (P x)) with
    | nil =>
      refine ⟨n, Nat.le_refl n, hn, fun k hk hkP => ?_⟩
      have hmem : k ∈ (List.range n).filter (fun x => decide (P x)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hkP⟩
      rw [hfilt] at hmem; cases hmem
    | cons k _ =>
      have hkMem : k ∈ (List.range n).filter (fun x => decide (P x)) :=
        hfilt ▸ List.mem_cons_self
      rw [List.mem_filter] at hkMem
      obtain ⟨m, _, hmP, hmMin⟩ := ih k (List.mem_range.mp hkMem.1) (of_decide_eq_true hkMem.2)
      exact ⟨m, by have := List.mem_range.mp hkMem.1; omega, hmP, hmMin⟩

private theorem perm_extract_m31 {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun h => he (eq_of_beq h))]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

private theorem nodup_sublist_len_le_m31 {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha := hsub a List.mem_cons_self
    have hperm := perm_extract_m31 ha
    have hlen_er : (l₂.erase a).length = l₂.length - 1 := by
      have := hperm.length_eq; simp only [List.length_cons] at this; omega
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    have hle := nodup_sublist_len_le_m31 as (l₂.erase a) hnd.2 (fun z hz => by
      have hz2 := hsub z (List.mem_cons_of_mem a hz)
      have hne : z ≠ a := fun heq => by subst heq; exact hnd.1 hz
      simpa [hne] using (hperm.mem_iff (a := z)).mp hz2)
    simp only [List.length_cons]; omega

private theorem pairwise_lt_range_m31 : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range_m31 n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb; exact List.mem_range.mp ha

private theorem nodup_map_of_lt_inj_m31 {β : Type} (f : Nat → β) :
    ∀ (l : List Nat), l.Pairwise (· < ·) → (∀ i ∈ l, ∀ j ∈ l, i < j → f i ≠ f j) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hpw, hinj => by
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hfy⟩ => hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hpw.1 y hy) hfy.symm,
      nodup_map_of_lt_inj_m31 f xs hpw.2 (fun i hi j hj =>
        hinj i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj))⟩

/-- **Kernel-Verified Pocklington Primality Proof of `M31 = 2^31 - 1` (`m31_is_prime`):**
    Uses smooth factored divisor `F = 31 · 151 · 331 = 1,549,411` (`M31 < F^2`) of `M31 - 1 = 1386 · F`
    at primitive-root base `7` (`0` `Classical.choice`, `0` `native_decide`)! -/
theorem m31_is_prime : IsPrime M31 := by
  have hp31 : IsPrime 31 := isPrime_of_trial_div_local 31 6 (by decide) (by decide) (by decide) (by decide)
  have hp151 : IsPrime 151 := isPrime_of_trial_div_local 151 13 (by decide) (by decide) (by decide) (by decide)
  have hp331 : IsPrime 331 := isPrime_of_trial_div_local 331 19 (by decide) (by decide) (by decide) (by decide)
  have h1 : powModSpec 7 (M31 - 1) M31 = 1 := by
    rw [← modPowFuel_eq_powModSpec 7 M31 31 (M31 - 1) (by decide)]; decide
  have hc31 : powModSpec 7 ((M31 - 1) / 31) M31 = 512 := by
    rw [← modPowFuel_eq_powModSpec 7 M31 31 ((M31 - 1) / 31) (by decide)]; decide
  have hc151 : powModSpec 7 ((M31 - 1) / 151) M31 = 535044134 := by
    rw [← modPowFuel_eq_powModSpec 7 M31 31 ((M31 - 1) / 151) (by decide)]; decide
  have hc331 : powModSpec 7 ((M31 - 1) / 331) M31 = 1761855083 := by
    rw [← modPowFuel_eq_powModSpec 7 M31 31 ((M31 - 1) / 331) (by decide)]; decide
  refine ⟨by decide, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdM : d = M31
  · exact Or.inr hdM
  exfalso
  let F : Nat := 31 * 151 * 331
  let R : Nat := 1386
  rcases hd with ⟨e, he⟩
  have hdPos : 0 < d := by by_cases h0 : d = 0; subst h0; unfold M31 at he; omega; omega
  have heGt1 : 1 < e := by
    by_cases he0 : e = 0; subst he0; unfold M31 at he; omega
    by_cases he1 : e = 1; subst he1; simp at he; exact absurd he.symm hdM
    omega
  have hSmall : ∃ q, 1 < q ∧ q < F ∧ q ∣ M31 := by
    by_cases hdSmall : d < F
    · exact ⟨d, by omega, hdSmall, ⟨e, he⟩⟩
    · refine ⟨e, heGt1, Decidable.byContradiction fun heBig => ?_, ⟨d, by rw [Nat.mul_comm]; exact he⟩⟩
      have hge := Nat.mul_le_mul (show F ≤ d by omega) (show F ≤ e by omega)
      have hLt : M31 < F * F := by decide
      omega
  rcases hSmall with ⟨q, hqGt1, hqLtF, hqDvd⟩
  let b : Nat := powModSpec 7 R M31
  let g : Nat := b % q
  have hgFull : powModSpec g F q = 1 := by
    dsimp only [g, b]
    rw [← powMod_mod_of_dvd hqDvd, ← powMod_mul, show R * F = M31 - 1 by decide,
        h1, Nat.mod_eq_of_lt hqGt1]
  have hgNot31 : powModSpec g (151 * 331) q ≠ 1 := by
    dsimp only [g, b]
    rw [← powMod_mod_of_dvd hqDvd, ← powMod_mul, show R * (151 * 331) = (M31 - 1) / 31 by decide, hc31]
    exact bezout_not_one_mod_q hqGt1 hqDvd (by decide)
      (by decide : 142885409 * (512 - 1) = 34 * M31 + 1)
  have hgNot151 : powModSpec g (31 * 331) q ≠ 1 := by
    dsimp only [g, b]
    rw [← powMod_mod_of_dvd hqDvd, ← powMod_mul, show R * (31 * 331) = (M31 - 1) / 151 by decide, hc151]
    exact bezout_not_one_mod_q hqGt1 hqDvd (by decide)
      (by decide : 1648395377 * (535044134 - 1) = 410696620 * M31 + 1)
  have hgNot331 : powModSpec g (31 * 151) q ≠ 1 := by
    dsimp only [g, b]
    rw [← powMod_mod_of_dvd hqDvd, ← powMod_mul, show R * (31 * 151) = (M31 - 1) / 331 by decide, hc331]
    exact bezout_not_one_mod_q hqGt1 hqDvd (by decide)
      (by decide : 1924809196 * (1761855083 - 1) = 1579166793 * M31 + 1)
  obtain ⟨d₀, _, ⟨hd₀Pos, hd₀Eq1⟩, hd₀Min⟩ :=
    exists_min_nat_m31 (P := fun k => 0 < k ∧ powModSpec g k q = 1) F ⟨by decide, hgFull⟩
  have hd₀DvdF : d₀ ∣ F := by
    refine ⟨F / d₀, ?_⟩
    by_cases hrem0 : F % d₀ = 0
    · have := Nat.div_add_mod F d₀; omega
    · exfalso
      have hfull := hgFull
      rw [(Nat.div_add_mod F d₀).symm, powMod_add, powMod_mul, hd₀Eq1,
          powMod_one_base, Nat.mod_eq_of_lt hqGt1, Nat.one_mul,
          Nat.mod_eq_of_lt (powMod_lt (by omega))] at hfull
      exact hd₀Min (F % d₀) (Nat.mod_lt _ hd₀Pos) ⟨Nat.pos_of_ne_zero hrem0, hfull⟩
  have hNotDvd_31 : ¬ (d₀ ∣ 151 * 331) := fun ⟨k, hk⟩ => hgNot31 (by
    rw [hk, powMod_mul, hd₀Eq1, powMod_one_base, Nat.mod_eq_of_lt hqGt1])
  have hNotDvd_151 : ¬ (d₀ ∣ 31 * 331) := fun ⟨k, hk⟩ => hgNot151 (by
    rw [hk, powMod_mul, hd₀Eq1, powMod_one_base, Nat.mod_eq_of_lt hqGt1])
  have hNotDvd_331 : ¬ (d₀ ∣ 31 * 151) := fun ⟨k, hk⟩ => hgNot331 (by
    rw [hk, powMod_mul, hd₀Eq1, powMod_one_base, Nat.mod_eq_of_lt hqGt1])
  have h331_dvd : 331 ∣ d₀ :=
    prime_dvd_of_dvd_mul_prime hp331 (show d₀ ∣ (31 * 151) * 331 from hd₀DvdF) hNotDvd_331
  have h151_dvd : 151 ∣ d₀ :=
    prime_dvd_of_dvd_mul_prime hp151
      (show d₀ ∣ (31 * 331) * 151 by rw [show (31 * 331) * 151 = F by decide]; exact hd₀DvdF)
      hNotDvd_151
  have h31_dvd : 31 ∣ d₀ :=
    prime_dvd_of_dvd_mul_prime hp31
      (show d₀ ∣ (151 * 331) * 31 by rw [show (151 * 331) * 31 = F by decide]; exact hd₀DvdF)
      hNotDvd_31
  rcases h31_dvd with ⟨k1, hk1⟩
  have h151_k1 : 151 ∣ k1 :=
    (by decide : Nat.Coprime 151 31).dvd_of_dvd_mul_left (show 151 ∣ 31 * k1 by rw [← hk1]; exact h151_dvd)
  rcases h151_k1 with ⟨k2, hk2⟩
  have h331_k2 : 331 ∣ k2 :=
    (by decide : Nat.Coprime 331 (31 * 151)).dvd_of_dvd_mul_left
      (show 331 ∣ (31 * 151) * k2 by rw [Nat.mul_assoc, ← hk2, ← hk1]; exact h331_dvd)
  have hFDvd_d₀ : F ∣ d₀ := by
    rcases h331_k2 with ⟨k3, hk3⟩
    refine ⟨k3, ?_⟩
    dsimp only [F]
    rw [hk1, hk2, hk3]
    omega
  have hd₀GeF : F ≤ d₀ := Nat.le_of_dvd hd₀Pos hFDvd_d₀
  let orb := (List.range F).map (fun i => powModSpec g i q)
  have horbNodup : orb.Nodup := by
    apply nodup_map_of_lt_inj_m31 _ (List.range F) (pairwise_lt_range_m31 _)
    intro i hi j hj hij hEq
    rw [List.mem_range] at hi hj
    have hmul : (powModSpec g i q * powModSpec g (F - j) q) % q =
        (powModSpec g j q * powModSpec g (F - j) q) % q := by rw [hEq]
    rw [← powMod_add, ← powMod_add, show j + (F - j) = F by omega, hgFull] at hmul
    exact hd₀Min (i + (F - j)) (by omega) ⟨by omega, hmul⟩
  have horbBounds : ∀ y ∈ orb, y ∈ (List.range q).erase 0 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hne0 : powModSpec g i q ≠ 0 := fun hz => by
      have hf1 : powModSpec g (i + (F - i)) q = 1 := by rw [show i + (F - i) = F by omega, hgFull]
      rw [powMod_add, hz, Nat.zero_mul, Nat.zero_mod] at hf1
      omega
    have hperm := perm_extract_m31 (a := 0) (List.mem_range.mpr (show 0 < q by omega))
    rcases List.mem_cons.mp ((hperm.mem_iff (a := powModSpec g i q)).mp (List.mem_range.mpr (powMod_lt (by omega)))) with h0 | hIn
    · exact absurd h0 hne0
    · exact hIn
  have hLenLe := nodup_sublist_len_le_m31 orb ((List.range q).erase 0) horbNodup horbBounds
  have hErLen : ((List.range q).erase 0).length = q - 1 := by
    have := (perm_extract_m31 (a := 0) (List.mem_range.mpr (show 0 < q by omega))).length_eq
    simp only [List.length_cons, List.length_range] at this; omega
  rw [hErLen] at hLenLe
  simp only [orb, List.length_map, List.length_range] at hLenLe
  omega

/-- Constructive Euclidean `FieldOps` instance on `Fin M31 = ℤ/(2^31 - 1)ℤ` (`0` `Classical.choice`). -/
instance : FieldOps (Fin M31) := primeFieldOps M31 m31_is_prime

/-- Finite-field enumeration witness of exact cardinality `p` (satisfied constructively by `Fin p`). -/
structure FiniteFieldEnum (F : Type) [FieldOps F] (p : Nat) where
  elems : List F
  nodup : elems.Nodup
  length_eq : elems.length = p
  complete : ∀ x : F, x ∈ elems

/-- Canonical constructive enumeration `List.finRange p` for any prime field `Fin p`. -/
def finPrimeFieldEnum (p : Nat) (hp : IsPrime p) :
    @FiniteFieldEnum (Fin p) (primeFieldOps p hp) p :=
  letI : FieldOps (Fin p) := primeFieldOps p hp
  { elems := List.finRange p
    nodup := List.nodup_finRange p
    length_eq := List.length_finRange
    complete := List.mem_finRange }

/-- Concrete enumeration of `𝔽_{M31}` (`|𝔽_{M31}| = 2^31 - 1`). -/
def m31FieldEnum : FiniteFieldEnum (Fin M31) M31 :=
  finPrimeFieldEnum M31 m31_is_prime

/-! ## 2. Ramp Fountain Encoding & Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`) -/

section RampFloors
variable {F : Type} [D : DomainOps F]

/-- Degree-`(K + T - 1)` ramp polynomial encoding secret `x ∈ F^K` and random mask `r ∈ F^T`:
    `P_{x, r}(Z) = ∑_{j=0}^{K-1} x_j Z^j + Z^K ∑_{t=0}^{T-1} r_t Z^t`. -/
def rampPoly {K T : Nat} (x : Fin K → F) (r : Fin T → F) : List F :=
  vecToList x ++ vecToList r

omit D in
theorem rampPoly_length {K T : Nat} (x : Fin K → F) (r : Fin T → F) :
    (rampPoly x r).length = K + T := by
  unfold rampPoly
  rw [List.length_append, vecToList_length, vecToList_length]

theorem evalPoly_rampPoly {K T : Nat} (x : Fin K → F) (r : Fin T → F) (z : F) :
    evalPoly (rampPoly x r) z =
      D.add (evalPoly (vecToList x) z) (D.mul (powF z K) (evalPoly (vecToList r) z)) := by
  unfold rampPoly
  rw [evalPoly_append, vecToList_length]

private theorem append_inj_of_eq_len {α : Type} :
    ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = a₂.length → a₁ ++ b₁ = a₂ ++ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], b₁, [], b₂, _, h => ⟨rfl, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | x :: xs, b₁, y :: ys, b₂, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, List.cons.injEq] at h
    rcases append_inj_of_eq_len xs b₁ ys b₂ hlen h.2 with ⟨hxs, hb⟩
    exact ⟨by rw [h.1, hxs], hb⟩

/-- **Negative Floor 4a (`broadcast_all_droplets_breaks_ramp_privacy`):**
    Sending `M ≥ K + T` evaluations of a degree-`(K + T - 1)` ramp polynomial at distinct points
    `pts` to a single worker uniquely determines **all `K` secret inputs `x`** (and all `T` masks `r`)! -/
theorem broadcast_all_droplets_breaks_ramp_privacy
    {K T : Nat} (pts : List F)
    (hnd : pts.Nodup) (hlen : K + T ≤ pts.length)
    (x₁ x₂ : Fin K → F) (r₁ r₂ : Fin T → F)
    (heval : ∀ β ∈ pts, evalPoly (rampPoly x₁ r₁) β = evalPoly (rampPoly x₂ r₂) β) :
    x₁ = x₂ ∧ r₁ = r₂ := by
  have hp_eq : rampPoly x₁ r₁ = rampPoly x₂ r₂ := by
    apply poly_eq_of_eval_eq_on_length (rampPoly x₁ r₁) (rampPoly x₂ r₂) pts
    · rw [rampPoly_length, rampPoly_length]
    · exact hnd
    · rw [rampPoly_length]; exact hlen
    · exact heval
  unfold rampPoly at hp_eq
  have hsplit := append_inj_of_eq_len (vecToList x₁) (vecToList r₁) (vecToList x₂) (vecToList r₂)
    (by rw [vecToList_length, vecToList_length]) hp_eq
  exact ⟨vecToList_injective x₁ x₂ hsplit.1, vecToList_injective r₁ r₂ hsplit.2⟩

/-! ## 3. Negative Floor 4b (`precommit_gamma_forgery_floor`) -/

/-- Pad a 2-element prefix `(d0, d1)` with zeros across coordinates `2 .. w - 1`. -/
def pad2 {w : Nat} (d0 d1 : F) : Fin w → F :=
  fun j =>
    if j.val = 0 then d0
    else if j.val = 1 then d1
    else D.zero

theorem domDot_pad2 {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) (d0 d1 : F) :
    domDot γ (pad2 d0 d1) =
      D.add (D.mul (γ ⟨0, by omega⟩) d0) (D.mul (γ ⟨1, by omega⟩) d1) := by
  unfold domDot
  have htail : ∀ k, 2 ≤ k → k ≤ w →
      domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (pad2 d0 d1 ⟨j, hj⟩) else D.zero) =
      domSum 2 (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (pad2 d0 d1 ⟨j, hj⟩) else D.zero) := by
    intro k hk2 hkw
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkeq : k = 1
      · subst hkeq; rfl
      · have hk2' : 2 ≤ k := by omega
        have hk_lt : k < w := hkw
        rw [domSum, ih hk2' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
        have hp0 : pad2 (w := w) d0 d1 ⟨k, hk_lt⟩ = D.zero := by
          unfold pad2
          have : k ≠ 0 := by omega
          have : k ≠ 1 := by omega
          simp [*]
        rw [hp0, D.mul_zero, D.add_zero]
  rw [htail w hw (Nat.le_refl w)]
  have h0 : 0 < w := by omega
  have h1 : 1 < w := by omega
  simp only [domSum, dite_pos h0, dite_pos h1, D.zero_add]
  rfl

/-- Explicit single-worker pre-commit forgery vector `δ ≠ 0` satisfying `⟨γ, δ⟩ = 0` for any `γ ∈ F^w` (`w ≥ 2`). -/
def constructPrecommitDelta [DecidableEq F] {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) : Fin w → F :=
  let g0 := γ ⟨0, by omega⟩
  let g1 := γ ⟨1, by omega⟩
  if g0 ≠ D.zero ∨ g1 ≠ D.zero then
    pad2 (D.neg g1) g0
  else
    pad2 D.one D.zero

/-- **Negative Floor 4b (`precommit_gamma_forgery_floor`):**
    If challenge `γ` is known BEFORE workers commit their responses:
    1. A **single worker** (`w ≥ 2`) constructs nonzero `δ = constructPrecommitDelta hw γ` (`∃ j, δ j ≠ 0`)
       such that `⟨γ, δ⟩ = 0` and `⟨γ, y + δ⟩ = ⟨γ, y⟩` (`100%` undetected single-worker forgery!), AND
    2. Under `SRPM3 Obs. 1`, knowing scalar evaluation point `γ₀` lets colluding workers construct a
       monic nonzero polynomial `e(Z) = vanishPolyList (γ₀ :: honestPts)` vanishing at `γ₀` AND at every
       honest point `β ∈ honestPts`! -/
theorem precommit_gamma_forgery_floor
    [DecidableEq F] {w : Nat} (hw : 2 ≤ w)
    (γ y : Fin w → F) (γ₀ : F) (honestPts : List F) :
    let δ := constructPrecommitDelta hw γ
    let ePoly := vanishPolyList (γ₀ :: honestPts)
    (∃ j : Fin w, δ j ≠ D.zero) ∧
    domDot γ δ = D.zero ∧
    domDot γ (fun j => D.add (y j) (δ j)) = domDot γ y ∧
    coeffAt ePoly (honestPts.length + 1) = D.one ∧
    evalPoly ePoly γ₀ = D.zero ∧
    (∀ β ∈ honestPts, evalPoly ePoly β = D.zero) := by
  intro δ ePoly
  have hδ : (∃ j : Fin w, δ j ≠ D.zero) ∧ domDot γ δ = D.zero := by
    dsimp only [δ, constructPrecommitDelta]
    let g0 := γ ⟨0, by omega⟩
    let g1 := γ ⟨1, by omega⟩
    by_cases hg : g0 ≠ D.zero ∨ g1 ≠ D.zero
    · rw [ite_pos hg]
      refine ⟨?_, ?_⟩
      · rcases hg with hg0 | hg1
        · exact ⟨⟨1, by omega⟩, by simp only [pad2, ↓reduceIte]; exact hg0⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [pad2, ↓reduceIte]
          intro hneg
          have h1 : D.add g1 (D.neg g1) = D.zero := D.add_neg_cancel g1
          rw [hneg, D.add_zero] at h1
          exact hg1 h1
      · rw [domDot_pad2 hw, D.mul_neg, D.mul_comm g0 g1, D.add_comm, D.add_neg_cancel]
    · rw [ite_neg hg]
      have hg0 : g0 = D.zero := by
        by_cases h : g0 = D.zero; exact h; exact False.elim (hg (Or.inl h))
      refine ⟨⟨⟨0, by omega⟩, by simp [pad2, Ne.symm D.zero_ne_one]⟩, ?_⟩
      dsimp only [g0] at hg0
      rw [domDot_pad2 hw, hg0, D.zero_mul, D.mul_zero, D.add_zero]
  refine ⟨hδ.1, hδ.2, ?_, ?_, ?_, ?_⟩
  · rw [domDot_add_right, hδ.2, D.add_zero]
  · exact (vanishPolyList_top_one (γ₀ :: honestPts)).2
  · exact vanishPolyList_vanishes (γ₀ :: honestPts) γ₀ List.mem_cons_self
  · intro β hβ
    exact vanishPolyList_vanishes (γ₀ :: honestPts) β (List.mem_cons_of_mem _ hβ)

end RampFloors

/-! ## 4. Positive Theorems 3a (`disjoint_routing_t_privacy`) & 3a' (`cauchy_ramp_disjoint_t_privacy`) -/

section FieldPositiveTheorems
variable {F : Type} [K_F : FieldOps F]

/-- Explicit mask shift `Δr ∈ F^T` translating secret `x₁` into secret `x₂` on any `m ≤ T`
    distinct nonzero worker evaluation points `β : Fin m → F`. -/
def maskShiftVec {K T m : Nat} (_hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F) : Fin T → F :=
  let target : Fin m → F := fun i =>
    K_F.mul (K_F.sub (evalPoly (vecToList x₁) (β i)) (evalPoly (vecToList x₂) (β i)))
            (K_F.inv (powF (β i) K))
  let p := lagrangeInterp β target
  fun t => coeffAt p t.val

/-- Forward mask bijection `r ↦ r + Δr(β, x₁, x₂)`. -/
def maskBijectionFwd {K T m : Nat} (hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F)
    (r : Fin T → F) : Fin T → F :=
  let Δr := maskShiftVec hm β x₁ x₂
  fun t => K_F.add (r t) (Δr t)

/-- Inverse mask bijection `r' ↦ r' - Δr(β, x₁, x₂)`. -/
def maskBijectionInv {K T m : Nat} (hm : m ≤ T) (β : Fin m → F) (x₁ x₂ : Fin K → F)
    (r' : Fin T → F) : Fin T → F :=
  let Δr := maskShiftVec hm β x₁ x₂
  fun t => K_F.sub (r' t) (Δr t)

/-- **Positive Theorem 3a (`disjoint_routing_t_privacy`):**
    Under disjoint cluster-to-worker routing, any worker observing `m ≤ T` (`< T + 1`) evaluations
    at distinct nonzero points `β : Fin m → F` (`∀ i, β i ≠ 0`, `Function.Injective β`) sees an
    **exact uniform bijection** (`LeftInverse` + `RightInverse` on `F^T`) between **every** pair of
    secret input assignments `x₁, x₂ ∈ F^K`, preserving all `m` observed droplet values identically! -/
theorem disjoint_routing_t_privacy
    {K T m : Nat} (hm : m ≤ T)
    (β : Fin m → F) (hβ_nz : ∀ i : Fin m, β i ≠ K_F.zero) (hβ_inj : Function.Injective β)
    (x₁ x₂ : Fin K → F) :
    Function.LeftInverse (maskBijectionInv hm β x₁ x₂) (maskBijectionFwd hm β x₁ x₂) ∧
    Function.RightInverse (maskBijectionInv hm β x₁ x₂) (maskBijectionFwd hm β x₁ x₂) ∧
    (∀ (r : Fin T → F) (i : Fin m),
      evalPoly (rampPoly x₂ (maskBijectionFwd hm β x₁ x₂ r)) (β i) =
      evalPoly (rampPoly x₁ r) (β i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; funext t
    simp only [maskBijectionFwd, maskBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc,
               K_F.add_neg_cancel, K_F.add_zero]
  · intro r'; funext t
    simp only [maskBijectionFwd, maskBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc]
    rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel, K_F.add_zero]
  · intro r i
    rw [evalPoly_rampPoly, evalPoly_rampPoly]
    unfold maskBijectionFwd
    rw [evalPoly_vecToList_add]
    let target : Fin m → F := fun j =>
      K_F.mul (K_F.sub (evalPoly (vecToList x₁) (β j)) (evalPoly (vecToList x₂) (β j)))
              (K_F.inv (powF (β j) K))
    have hp_len : (lagrangeInterp β target).length ≤ T :=
      Nat.le_trans (lagrangeInterp_length_le β target) hm
    have heval_shift : evalPoly (vecToList (maskShiftVec hm β x₁ x₂)) (β i) = target i := by
      unfold maskShiftVec
      rw [evalPoly_vecToList_of_length_le (lagrangeInterp β target) hp_len (β i)]
      exact evalPoly_lagrangeInterp β target hβ_inj i
    rw [heval_shift, K_F.mul_add]
    have hpow_ne : powF (β i) K ≠ K_F.zero := powF_ne_zero (β i) (hβ_nz i) K
    have hcancel : K_F.mul (powF (β i) K) (target i) =
        K_F.sub (evalPoly (vecToList x₁) (β i)) (evalPoly (vecToList x₂) (β i)) := by
      dsimp only [target]
      rw [K_F.mul_comm (powF (β i) K) _, K_F.mul_assoc,
          K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ hpow_ne, K_F.mul_one]
    rw [hcancel]
    generalize evalPoly (vecToList x₁) (β i) = X1
    generalize evalPoly (vecToList x₂) (β i) = X2
    generalize K_F.mul (powF (β i) K) (evalPoly (vecToList r) (β i)) = R1
    rw [K_F.sub_eq_add_neg]
    calc
      K_F.add X2 (K_F.add R1 (K_F.add X1 (K_F.neg X2)))
        = K_F.add R1 (K_F.add X1 (K_F.add X2 (K_F.neg X2))) := by
            rw [K_F.add_comm X2 _, K_F.add_assoc, K_F.add_assoc, K_F.add_comm (K_F.neg X2) X2]
      _ = K_F.add X1 R1 := by
            rw [K_F.add_neg_cancel, K_F.add_zero, K_F.add_comm]

/-- Full product `∏_{l < k} (z - α_l)` over `m` mask poles `α_lo : Fin m → F`. -/
def fullScalarProd {m : Nat} (α_lo : Fin m → F) (z : F) : Nat → F
  | 0 => K_F.one
  | k + 1 =>
    if hk : k < m then K_F.mul (K_F.sub z (α_lo ⟨k, hk⟩)) (fullScalarProd α_lo z k)
    else fullScalarProd α_lo z k

private theorem fullScalarProd_eq_mul_lagrange {m : Nat} (α_lo : Fin m → F) (j : Fin m) (z : F) :
    fullScalarProd α_lo z m =
      K_F.mul (K_F.sub z (α_lo j)) (lagrangeScalarProd α_lo j.val z m) := by
  suffices ∀ k ≤ m,
      fullScalarProd α_lo z k =
        if j.val < k then K_F.mul (K_F.sub z (α_lo j)) (lagrangeScalarProd α_lo j.val z k)
        else lagrangeScalarProd α_lo j.val z k by
    have hm := this m (Nat.le_refl m)
    rwa [ite_pos j.isLt] at hm
  intro k hkm
  induction k with
  | zero => simp [fullScalarProd, lagrangeScalarProd]
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [fullScalarProd, lagrangeScalarProd, dite_pos hk_lt, ih (Nat.le_of_lt hk_lt)]
    by_cases hkj : k = j.val
    · have hj_eq : (⟨k, hk_lt⟩ : Fin m) = j := Fin.ext hkj
      have hlt_false : ¬ (j.val < k) := by omega
      have hlt_true : j.val < k + 1 := by omega
      rw [ite_pos hkj, ite_neg hlt_false, ite_pos hlt_true, hj_eq]
    · by_cases hlt : j.val < k
      · have hlt1 : j.val < k + 1 := by omega
        rw [ite_neg hkj, ite_pos hlt, ite_pos hlt1]
        rw [← K_F.mul_assoc, K_F.mul_comm (K_F.sub z (α_lo ⟨k, hk_lt⟩)) (K_F.sub z (α_lo j)), K_F.mul_assoc]
      · have hlt1 : ¬ (j.val < k + 1) := by omega
        rw [ite_neg hkj, ite_neg hlt, ite_neg hlt1]

private theorem fullScalarProd_ne_zero {m : Nat} (α_lo : Fin m → F) (z : F)
    (hne : ∀ j : Fin m, z ≠ α_lo j) :
    fullScalarProd α_lo z m ≠ K_F.zero := by
  suffices ∀ k ≤ m, fullScalarProd α_lo z k ≠ K_F.zero by exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => exact Ne.symm K_F.zero_ne_one
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [fullScalarProd, dite_pos hk_lt]
    intro hmul
    rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with hsub | hrest
    · exact hne ⟨k, hk_lt⟩ (dom_sub_eq_zero_eq _ _ hsub)
    · exact ih (Nat.le_of_lt hk_lt) hrest

/-- Cauchy mask row `((β - α_0)⁻¹, ..., (β - α_{T-1})⁻¹)` from `dragons-breath-core/src/spray.rs:351–352`. -/
def cauchyMaskRow {T : Nat} (α : Fin T → F) (β : F) : Fin T → F :=
  fun t => K_F.inv (K_F.sub β (α t))

/-- Exact `spray.rs` systematic/LT + Cauchy-mask droplet value:
    `⟨dataRow, x⟩ + ∑_{t=0}^{T-1} (β - α_t)⁻¹ · R_t`. -/
def cauchySprayedDroplet {K T : Nat} (α : Fin T → F) (dataRow : Fin K → F) (β : F)
    (x : Fin K → F) (R : Fin T → F) : F :=
  K_F.add (domDot dataRow x) (domDot (cauchyMaskRow α β) R)

/-- Explicit Cauchy mask shift `ΔR ∈ F^T` translating secret `x₁` to `x₂` across any `m ≤ T`
    observed droplets (`dataRows`, `β`) via rational partial-fraction Lagrange interpolation! -/
def cauchyMaskShift {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) : Fin T → F :=
  let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let δ : Fin m → F := fun i => K_F.sub (domDot (dataRows i) x₁) (domDot (dataRows i) x₂)
  let P := lagrangeInterp β (fun i => K_F.mul (δ i) (fullScalarProd α_lo (β i) m))
  fun t =>
    if ht : t.val < m then
      let j : Fin m := ⟨t.val, ht⟩
      K_F.mul (evalPoly P (α_lo j)) (K_F.inv (lagrangeScalarProd α_lo j.val (α_lo j) m))
    else
      K_F.zero

def cauchyBijectionFwd {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => K_F.add (R t) (ΔR t)

def cauchyBijectionInv {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R' : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => K_F.sub (R' t) (ΔR t)

/-- **Positive Theorem 3a' (`cauchy_ramp_disjoint_t_privacy` — Exact `spray.rs` Encoder):**
    For the actual `dragons-breath-core/src/spray.rs` systematic/LT + Cauchy-mask encoder
    `q_i = ⟨dataRows i, x⟩ + ∑_{t < T} (β_i - α_t)⁻¹ R_t`, any coalition observing `m ≤ T` droplets
    at distinct evaluation points `β : Fin m → F` (`Function.Injective β`, disjoint from distinct
    mask poles `α : Fin T → F`) sees an **exact two-sided uniform mask bijection** on `F^T` between
    every pair of secret inputs `x₁, x₂ ∈ F^K`! -/
theorem cauchy_ramp_disjoint_t_privacy
    {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (hα_inj : Function.Injective α)
    (dataRows : Fin m → Fin K → F)
    (β : Fin m → F) (hβ_inj : Function.Injective β)
    (hDisjoint : ∀ (i : Fin m) (t : Fin T), β i ≠ α t)
    (x₁ x₂ : Fin K → F) :
    Function.LeftInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    Function.RightInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    (∀ (R : Fin T → F) (i : Fin m),
      cauchySprayedDroplet α (dataRows i) (β i) x₂ (cauchyBijectionFwd hm α dataRows β x₁ x₂ R) =
      cauchySprayedDroplet α (dataRows i) (β i) x₁ R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R; funext t
    simp only [cauchyBijectionFwd, cauchyBijectionInv, K_F.sub_eq_add_neg,
               K_F.add_assoc, K_F.add_neg_cancel, K_F.add_zero]
  · intro R'; funext t
    simp only [cauchyBijectionFwd, cauchyBijectionInv, K_F.sub_eq_add_neg, K_F.add_assoc]
    rw [K_F.add_comm (K_F.neg _) _, K_F.add_neg_cancel, K_F.add_zero]
  · intro R i
    unfold cauchySprayedDroplet cauchyBijectionFwd
    rw [domDot_add_right]
    let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hα_lo_inj : Function.Injective α_lo := fun j₁ j₂ heq =>
      Fin.ext (congrArg (@Fin.val T) (hα_inj heq))
    let δ : Fin m → F := fun l => K_F.sub (domDot (dataRows l) x₁) (domDot (dataRows l) x₂)
    let P := lagrangeInterp β (fun l => K_F.mul (δ l) (fullScalarProd α_lo (β l) m))
    have hPlen : P.length ≤ m := lagrangeInterp_length_le β _
    have hA_ne : fullScalarProd α_lo (β i) m ≠ K_F.zero :=
      fullScalarProd_ne_zero α_lo (β i) (fun j => hDisjoint i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
    have hDotShift : domDot (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) = δ i := by
      have hTrunc : domDot (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) =
          domSum m (fun j =>
            if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
            else K_F.zero) := by
        unfold domDot
        have hHighZero : ∀ k, m ≤ k → k ≤ T →
            domSum k (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) =
            domSum m (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) := by
          intro k hmk hkT
          induction k with
          | zero =>
            have hm0 : m = 0 := by omega
            exact (congrArg (fun u => domSum u _) hm0).symm
          | succ k ih =>
            by_cases hkeq : k + 1 = m
            · subst hkeq; rfl
            · have hmk' : m ≤ k := by omega
              have hnot_lt : ¬ (k < m) := by omega
              have hk_lt : k < T := hkT
              rw [domSum, ih hmk' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
              have hshift0 : cauchyMaskShift hm α dataRows β x₁ x₂ ⟨k, hk_lt⟩ = K_F.zero := by
                unfold cauchyMaskShift; exact dite_neg hnot_lt
              rw [hshift0, K_F.mul_zero, K_F.add_zero]
        rw [hHighZero T hm (Nat.le_refl T)]
        suffices ∀ k ≤ m,
            domSum k (fun t => if ht : t < T then
              K_F.mul (cauchyMaskRow α (β i) ⟨t, ht⟩)
                      (cauchyMaskShift hm α dataRows β x₁ x₂ ⟨t, ht⟩) else K_F.zero) =
            domSum k (fun j => if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
              else K_F.zero) by
          exact this m (Nat.le_refl m)
        intro k hkm
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_m : k < m := hkm
          have hk_T : k < T := Nat.lt_of_lt_of_le hk_m hm
          rw [domSum, domSum, ih (Nat.le_of_lt hk_m), dite_pos hk_T, dite_pos hk_m]
          unfold cauchyMaskShift; simp only [dite_pos hk_m]; rfl
      rw [hTrunc]
      have hTermEq : ∀ j (hj : j < m),
          K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                  (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                           (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m))) =
          K_F.mul (K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                    (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                           (lagrangeScalarProd α_lo j (β i) m))
                  (K_F.inv (fullScalarProd α_lo (β i) m)) := by
        intro j hj
        let sub_ij := K_F.sub (β i) (α_lo ⟨j, hj⟩)
        let B_ij := lagrangeScalarProd α_lo j (β i) m
        let A_i := fullScalarProd α_lo (β i) m
        have hsub_ne : sub_ij ≠ K_F.zero := fun h0 =>
          hDisjoint i ⟨j, Nat.lt_of_lt_of_le hj hm⟩ (dom_sub_eq_zero_eq _ _ h0)
        have hAB : A_i = K_F.mul sub_ij B_ij := fullScalarProd_eq_mul_lagrange α_lo ⟨j, hj⟩ (β i)
        have hInvRel : K_F.inv sub_ij = K_F.mul B_ij (K_F.inv A_i) := by
          have h1 : K_F.mul (K_F.inv sub_ij) A_i = B_ij := by
            rw [hAB, ← K_F.mul_assoc, K_F.mul_comm (K_F.inv sub_ij) sub_ij,
                K_F.mul_inv_cancel _ hsub_ne, K_F.one_mul]
          calc
            K_F.inv sub_ij = K_F.mul (K_F.inv sub_ij) K_F.one := (K_F.mul_one _).symm
            _ = K_F.mul (K_F.inv sub_ij) (K_F.mul A_i (K_F.inv A_i)) := by
                  rw [K_F.mul_inv_cancel _ hA_ne]
            _ = K_F.mul (K_F.mul (K_F.inv sub_ij) A_i) (K_F.inv A_i) := (K_F.mul_assoc _ _ _).symm
            _ = K_F.mul B_ij (K_F.inv A_i) := by rw [h1]
        unfold cauchyMaskRow
        change K_F.mul (K_F.inv sub_ij) _ = _
        rw [hInvRel]
        let w_j := K_F.mul (evalPoly P (α_lo ⟨j, hj⟩)) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m))
        change K_F.mul (K_F.mul B_ij (K_F.inv A_i)) w_j = K_F.mul (K_F.mul w_j B_ij) (K_F.inv A_i)
        rw [K_F.mul_comm (K_F.mul B_ij (K_F.inv A_i)) w_j, ← K_F.mul_assoc]
      have hSumRewrite :
          domSum m (fun j =>
            if hj : j < m then
              K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                      (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
            else K_F.zero) =
          domSum m (fun j =>
            K_F.mul (if hj : j < m then
              K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                               (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                      (lagrangeScalarProd α_lo j (β i) m)
              else K_F.zero) (K_F.inv (fullScalarProd α_lo (β i) m))) := by
        suffices ∀ k ≤ m,
            domSum k (fun j =>
              if hj : j < m then
                K_F.mul (cauchyMaskRow α (β i) ⟨j, Nat.lt_of_lt_of_le hj hm⟩)
                        (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                 (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
              else K_F.zero) =
            domSum k (fun j =>
              K_F.mul (if hj : j < m then
                K_F.mul (K_F.mul (evalPoly P (α_lo ⟨j, hj⟩))
                                 (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                        (lagrangeScalarProd α_lo j (β i) m)
                else K_F.zero) (K_F.inv (fullScalarProd α_lo (β i) m))) by
          exact this m (Nat.le_refl m)
        intro k hkm
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk_m : k < m := hkm
          rw [domSum, domSum, ih (Nat.le_of_lt hk_m), dite_pos hk_m, dite_pos hk_m, hTermEq k hk_m]
      rw [hSumRewrite, ← domSum_mul_right,
          ← evalPoly_lagrangeInterp_eq_domSum α_lo (fun j => evalPoly P (α_lo j)) (β i),
          ← lagrangeInterp_reconstructs_poly_eval α_lo hα_lo_inj P hPlen (β i)]
      have hP_eval : evalPoly P (β i) = K_F.mul (δ i) (fullScalarProd α_lo (β i) m) :=
        evalPoly_lagrangeInterp β _ hβ_inj i
      rw [hP_eval, K_F.mul_assoc, K_F.mul_inv_cancel _ hA_ne, K_F.mul_one]
    rw [hDotShift]
    dsimp only [δ]
    generalize domDot (dataRows i) x₁ = D1
    generalize domDot (dataRows i) x₂ = D2
    generalize domDot (cauchyMaskRow α (β i)) R = MR
    rw [K_F.sub_eq_add_neg]
    calc
      K_F.add D2 (K_F.add MR (K_F.add D1 (K_F.neg D2)))
        = K_F.add MR (K_F.add D1 (K_F.add D2 (K_F.neg D2))) := by
            rw [K_F.add_comm D2 _, K_F.add_assoc, K_F.add_assoc, K_F.add_comm (K_F.neg D2) D2]
      _ = K_F.add D1 MR := by
            rw [K_F.add_neg_cancel, K_F.add_zero, K_F.add_comm]

/-! ## 5. Bilinear Spark Associativity & Non-Vacuous Post-Commit Schwartz–Zippel Freivalds Soundness -/

/-- Honest worker response `y = X · W ∈ F^w` for query vector `X ∈ F^K` and strip `W ∈ F^{K × w}`. -/
def honestStripResponse {K w : Nat} (X : Fin K → F) (W : Fin K → Fin w → F) : Fin w → F :=
  fun col => domDot X (fun row => W row col)

/-- Precomputed client spark probe image `u = W · γ ∈ F^K` for probe `γ ∈ F^w`. -/
def clientSparkHint {K w : Nat} (W : Fin K → Fin w → F) (γ : Fin w → F) : Fin K → F :=
  fun row => domDot (W row) γ

/-- **Genuine Bilinear Spark Associativity (`(X · W) · γ = X · (W · γ)`):**
    Proved by double-sum Fubini exchange over `Fin K × Fin w` (zero `P → P` circularity!). -/
theorem bilinear_spark_associativity {K w : Nat}
    (X : Fin K → F) (W : Fin K → Fin w → F) (γ : Fin w → F) :
    domDot (honestStripResponse X W) γ = domDot X (clientSparkHint W γ) := by
  unfold honestStripResponse clientSparkHint domDot
  have hSwap : ∀ (a b : Nat) (H : Nat → Nat → F),
      domSum a (fun i => domSum b (fun j => H i j)) =
      domSum b (fun j => domSum a (fun i => H i j)) := by
    intro a b H
    induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ihb => rw [domSum, domSum, ← ihb]; simp [domSum, K_F.add_zero]
    | succ a iha => simp only [domSum, iha, domSum_add_pointwise]
  have hLHS :
      domSum w (fun col =>
        if hcol : col < w then
          K_F.mul (domSum K (fun row => if hrow : row < K then K_F.mul (X ⟨row, hrow⟩) (W ⟨row, hrow⟩ ⟨col, hcol⟩) else K_F.zero))
                  (γ ⟨col, hcol⟩)
        else K_F.zero) =
      domSum w (fun col =>
        domSum K (fun row =>
          if hcol : col < w then
            if hrow : row < K then
              K_F.mul (X ⟨row, hrow⟩) (K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩))
            else K_F.zero
          else K_F.zero)) := by
    suffices ∀ kw ≤ w,
        domSum kw (fun col =>
          if hcol : col < w then
            K_F.mul (domSum K (fun row => if hrow : row < K then K_F.mul (X ⟨row, hrow⟩) (W ⟨row, hrow⟩ ⟨col, hcol⟩) else K_F.zero))
                    (γ ⟨col, hcol⟩)
          else K_F.zero) =
        domSum kw (fun col =>
          domSum K (fun row =>
            if hcol : col < w then
              if hrow : row < K then
                K_F.mul (X ⟨row, hrow⟩) (K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero)) by
      exact this w (Nat.le_refl w)
    intro kw hkw
    induction kw with
    | zero => rfl
    | succ kw ih =>
      have hlt : kw < w := hkw
      rw [domSum, domSum, ih (Nat.le_of_lt hlt), dite_pos hlt, domSum_mul_right]
      have hInner : ∀ kr ≤ K,
          domSum kr (fun row =>
            K_F.mul (if hrow : row < K then K_F.mul (X ⟨row, hrow⟩) (W ⟨row, hrow⟩ ⟨kw, hlt⟩) else K_F.zero)
                    (γ ⟨kw, hlt⟩)) =
          domSum kr (fun row =>
            if hcol : kw < w then
              if hrow : row < K then
                K_F.mul (X ⟨row, hrow⟩) (K_F.mul (W ⟨row, hrow⟩ ⟨kw, hcol⟩) (γ ⟨kw, hcol⟩))
              else K_F.zero
            else K_F.zero) := by
        intro kr hkr
        induction kr with
        | zero => rfl
        | succ kr ihr =>
          have hr_lt : kr < K := hkr
          rw [domSum, domSum, ihr (Nat.le_of_lt hr_lt), dite_pos hr_lt, dite_pos hlt, dite_pos hr_lt, K_F.mul_assoc]
      rw [hInner K (Nat.le_refl K)]
  have hRHS :
      domSum K (fun row =>
        if hrow : row < K then
          K_F.mul (X ⟨row, hrow⟩)
                  (domSum w (fun col => if hcol : col < w then K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩) else K_F.zero))
        else K_F.zero) =
      domSum K (fun row =>
        domSum w (fun col =>
          if hcol : col < w then
            if hrow : row < K then
              K_F.mul (X ⟨row, hrow⟩) (K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩))
            else K_F.zero
          else K_F.zero)) := by
    suffices ∀ kr ≤ K,
        domSum kr (fun row =>
          if hrow : row < K then
            K_F.mul (X ⟨row, hrow⟩)
                    (domSum w (fun col => if hcol : col < w then K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩) else K_F.zero))
          else K_F.zero) =
        domSum kr (fun row =>
          domSum w (fun col =>
            if hcol : col < w then
              if hrow : row < K then
                K_F.mul (X ⟨row, hrow⟩) (K_F.mul (W ⟨row, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero)) by
      exact this K (Nat.le_refl K)
    intro kr hkr
    induction kr with
    | zero => rfl
    | succ kr ihr =>
      have hr_lt : kr < K := hkr
      rw [domSum, domSum, ihr (Nat.le_of_lt hr_lt), dite_pos hr_lt, domSum_mul_left]
      have hInner : ∀ kw ≤ w,
          domSum kw (fun col =>
            K_F.mul (X ⟨kr, hr_lt⟩)
                    (if hcol : col < w then K_F.mul (W ⟨kr, hr_lt⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩) else K_F.zero)) =
          domSum kw (fun col =>
            if hcol : col < w then
              if hrow : kr < K then
                K_F.mul (X ⟨kr, hrow⟩) (K_F.mul (W ⟨kr, hrow⟩ ⟨col, hcol⟩) (γ ⟨col, hcol⟩))
              else K_F.zero
            else K_F.zero) := by
        intro kw hkw
        induction kw with
        | zero => rfl
        | succ kw ihw =>
          have hc_lt : kw < w := hkw
          rw [domSum, domSum, ihw (Nat.le_of_lt hc_lt), dite_pos hc_lt, dite_pos hc_lt, dite_pos hr_lt]
      rw [hInner w (Nat.le_refl w)]
  rw [hLHS, hRHS, hSwap]

/-- Phase-1 adversary in the post-commitment game: commits `y := adv X W ∈ F^w` strictly BEFORE
    any challenge vector `γ ∈ F^w` is sampled! -/
abbrev PostCommitProver (F : Type) (K w : Nat) :=
  (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F)

/-- Post-commitment Freivalds check: `⟨γ, y⟩ == ⟨X, W · γ⟩`. -/
def freivaldsAccepts {K w : Nat} (X : Fin K → F) (W : Fin K → Fin w → F)
    (y : Fin w → F) (γ : Fin w → F) : Prop :=
  domDot γ y = domDot X (clientSparkHint W γ)

instance [DecidableEq F] {K w : Nat} (X : Fin K → F) (W : Fin K → Fin w → F)
    (y γ : Fin w → F) : Decidable (freivaldsAccepts X W y γ) := by
  unfold freivaldsAccepts; infer_instance

/-- Two-phase post-commitment verification game:
    1. Commit phase: `adv` commits `y := adv X W` with **zero** access to `γ`.
    2. Challenge phase: verifier samples `γ ∈ F^w` uniformly AFTER commit and checks `freivaldsAccepts`. -/
def postCommitGameAccepts {K w : Nat} (adv : PostCommitProver F K w)
    (X : Fin K → F) (W : Fin K → Fin w → F) (γ : Fin w → F) : Prop :=
  freivaldsAccepts X W (adv X W) γ

instance [DecidableEq F] {K w : Nat} (adv : PostCommitProver F K w)
    (X : Fin K → F) (W : Fin K → Fin w → F) (γ : Fin w → F) :
    Decidable (postCommitGameAccepts adv X W γ) := by
  unfold postCommitGameAccepts; infer_instance

/-- Append `last : α` to `init : Fin n → α`, forming `Fin (n + 1) → α`. -/
def vecSnoc {α : Type} {n : Nat} (init : Fin n → α) (last : α) : Fin (n + 1) → α :=
  fun j => if hj : j.val < n then init ⟨j.val, hj⟩ else last

/-- Self-contained flatMap avoiding stdlib version differences. -/
def flatMapList {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

/-- Exact enumeration of all `|base|^n` tuples `Fin n → α`. -/
def allTuples {α : Type} (base : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => flatMapList (fun init => base.map (fun last => vecSnoc init last)) (allTuples base n)

/-- Exact enumeration of `F^w` (`|F|^w` challenge vectors). -/
abbrev allVecs {α : Type} (elems : List α) (w : Nat) : List (Fin w → α) :=
  allTuples elems w

/-- Computable `k`-probe conjunction checking `P (Γ r)` across all `r : Fin k`. -/
def tupleAll {α : Type} (P : α → Bool) : {k : Nat} → (Fin k → α) → Bool
  | 0, _ => true
  | k + 1, Γ =>
      tupleAll P (fun r : Fin k => Γ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) &&
      P (Γ ⟨k, Nat.lt_succ_self k⟩)

omit K_F in
theorem tupleAll_eq_true_iff {α : Type} (P : α → Bool) :
    ∀ {k : Nat} (Γ : Fin k → α), tupleAll P Γ = true ↔ ∀ r : Fin k, P (Γ r) = true
  | 0, _ => ⟨fun _ r => Fin.elim0 r, fun _ => rfl⟩
  | k + 1, Γ => by
    simp only [tupleAll, Bool.and_eq_true, tupleAll_eq_true_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ r
      by_cases hr : r.val < k
      · have heq : r = ⟨r.val, Nat.lt_succ_of_lt hr⟩ := Fin.ext rfl
        rw [heq]; exact hinit ⟨r.val, hr⟩
      · have heq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
        rw [heq]; exact hlast
    · intro hall
      exact ⟨fun r => hall ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, hall ⟨k, Nat.lt_succ_self k⟩⟩

omit K_F in
private theorem tupleAll_vecSnoc {α : Type} (P : α → Bool) {k : Nat}
    (init : Fin k → α) (last : α) :
    tupleAll P (vecSnoc init last) = (tupleAll P init && P last) := by
  simp only [tupleAll]
  have hinit : (fun r : Fin k => vecSnoc init last ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) = init := by
    funext r; simp [vecSnoc, r.isLt]
  have hlast : vecSnoc init last ⟨k, Nat.lt_succ_self k⟩ = last := by
    simp [vecSnoc]
  rw [hinit, hlast]

omit K_F in
private theorem flatMapList_length_const {α β : Type} (f : α → List β) (m : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = m) → (flatMapList f xs).length = xs.length * m
  | [], _ => by simp [flatMapList]
  | x :: xs, h => by
    simp only [flatMapList, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self, flatMapList_length_const f m xs (fun y hy => h y (List.mem_cons_of_mem x hy)),
        Nat.succ_mul, Nat.add_comm]

omit K_F in
theorem allTuples_length {α : Type} (base : List α) :
    ∀ n : Nat, (allTuples base n).length = base.length ^ n
  | 0 => rfl
  | n + 1 => by
    unfold allTuples
    rw [flatMapList_length_const _ base.length _ (fun _ _ => List.length_map _),
        allTuples_length base n, Nat.pow_succ]

omit K_F in
private theorem filter_map_len {α β : Type} (g : α → β) (p : β → Bool) :
    ∀ l : List α, ((l.map g).filter p).length = (l.filter (fun x => p (g x))).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases hp : p (g x) <;> simp [filter_map_len g p xs]

omit K_F in
private theorem filter_flatMap_const_len {α β : Type} (f : α → List β) (p : β → Bool) (m : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, ((f x).filter p).length = m) →
      ((flatMapList f xs).filter p).length = xs.length * m
  | [], _ => by simp [flatMapList]
  | x :: xs, h => by
    simp only [flatMapList, List.filter_append, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self,
        filter_flatMap_const_len f p m xs (fun y hy => h y (List.mem_cons_of_mem x hy)),
        Nat.succ_mul, Nat.add_comm]

omit K_F in
private theorem filter_const_bool_len {α : Type} (l : List α) (b : Bool) :
    (l.filter (fun _ => b)).length = if b = true then l.length else 0 := by
  induction l with
  | nil => cases b <;> rfl
  | cons _ xs ih => cases b <;> simp [ih]

omit K_F in
private theorem filter_flatMap_and_len {α β γ : Type} (base : List β)
    (mk : α → β → γ) (Q : α → Bool) (P : β → Bool) (p : γ → Bool)
    (hp : ∀ a b, p (mk a b) = (Q a && P b)) :
    ∀ xs : List α,
      ((flatMapList (fun a => base.map (mk a)) xs).filter p).length =
        (xs.filter Q).length * (base.filter P).length
  | [] => by simp [flatMapList]
  | a :: xs => by
    simp only [flatMapList, List.filter_append, List.length_append, List.filter_cons]
    rw [filter_map_len (mk a) p base,
        filter_flatMap_and_len base mk Q P p hp xs]
    have hcongr : base.filter (fun b => p (mk a b)) = base.filter (fun b => Q a && P b) :=
      List.filter_congr (fun b _ => hp a b)
    rw [hcongr]
    cases hQ : Q a
    · have h0 : (base.filter (fun _ => false)).length = 0 := by simp [filter_const_bool_len]
      have hite : (if false = true then a :: xs.filter Q else xs.filter Q) = xs.filter Q :=
        ite_neg (by decide)
      simp only [Bool.false_and]
      rw [h0, hite, Nat.zero_add]
    · have hP_eq : base.filter (fun b => true && P b) = base.filter P :=
        List.filter_congr (fun b _ => Bool.true_and (P b))
      simp only [↓reduceIte]
      rw [hP_eq, List.length_cons, Nat.succ_mul, Nat.add_comm]

omit K_F in
theorem allTuples_filter_tupleAll_length {α : Type} (base : List α) (P : α → Bool) :
    ∀ k : Nat, ((allTuples base k).filter (tupleAll P)).length = (base.filter P).length ^ k
  | 0 => rfl
  | k + 1 => by
    unfold allTuples
    rw [filter_flatMap_and_len base vecSnoc (tupleAll P) P (tupleAll P) (tupleAll_vecSnoc P),
        allTuples_filter_tupleAll_length base P k, Nat.pow_succ]

omit K_F in
private theorem nodup_filter_singleton_len {α : Type} [DecidableEq α] :
    ∀ (l : List α) (target : α), l.Nodup → target ∈ l →
      (l.filter (fun z => decide (z = target))).length = 1
  | [], _, _, hmem => by cases hmem
  | a :: as, target, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a = target
    · subst ha
      have hnone : as.filter (fun z => decide (z = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz hdec
        exact hnd.1 ((of_decide_eq_true hdec) ▸ hz)
      simp [hnone]
    · rcases List.mem_cons.mp hmem with rfl | hmem_as
      · exact absurd rfl ha
      · simp [ha, nodup_filter_singleton_len as target hnd.2 hmem_as]

private theorem domDot_vecSnoc {w : Nat} (init : Fin w → F) (last : F) (v : Fin (w + 1) → F) :
    domDot (vecSnoc init last) v =
      K_F.add (domDot init (fun j : Fin w => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
              (K_F.mul last (v ⟨w, Nat.lt_succ_self w⟩)) := by
  unfold domDot
  rw [domSum, dite_pos (Nat.lt_succ_self w)]
  have hlast : vecSnoc init last ⟨w, Nat.lt_succ_self w⟩ = last := by simp [vecSnoc]
  rw [hlast]
  have hprefix : ∀ k ≤ w,
      domSum k (fun j => if hj : j < w + 1 then K_F.mul (vecSnoc init last ⟨j, hj⟩) (v ⟨j, hj⟩) else K_F.zero) =
      domSum k (fun j => if hj : j < w then K_F.mul (init ⟨j, hj⟩) (v ⟨j, Nat.lt_succ_of_lt hj⟩) else K_F.zero) := by
    intro k hkw
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_w : k < w := hkw
      have hk_w1 : k < w + 1 := Nat.lt_succ_of_lt hk_w
      rw [domSum, domSum, ih (Nat.le_of_lt hk_w), dite_pos hk_w1, dite_pos hk_w]
      have hsnoc : vecSnoc init last ⟨k, hk_w1⟩ = init ⟨k, hk_w⟩ := by simp [vecSnoc, hk_w]
      rw [hsnoc]
  rw [hprefix w (Nat.le_refl w)]

private theorem linear_eq_zero_unique_root (d b x : F) (hd : d ≠ K_F.zero) :
    K_F.add b (K_F.mul x d) = K_F.zero ↔ x = K_F.mul (K_F.neg b) (K_F.inv d) := by
  constructor
  · intro h0
    have hxd : K_F.mul x d = K_F.neg b := by
      calc
        K_F.mul x d = K_F.add K_F.zero (K_F.mul x d) := (K_F.zero_add _).symm
        _ = K_F.add (K_F.add (K_F.neg b) b) (K_F.mul x d) := by
              rw [K_F.add_comm (K_F.neg b) b, K_F.add_neg_cancel]
        _ = K_F.add (K_F.neg b) (K_F.add b (K_F.mul x d)) := K_F.add_assoc _ _ _
        _ = K_F.neg b := by rw [h0, K_F.add_zero]
    calc
      x = K_F.mul x K_F.one := (K_F.mul_one x).symm
      _ = K_F.mul x (K_F.mul d (K_F.inv d)) := by rw [K_F.mul_inv_cancel d hd]
      _ = K_F.mul (K_F.mul x d) (K_F.inv d) := (K_F.mul_assoc _ _ _).symm
      _ = K_F.mul (K_F.neg b) (K_F.inv d) := by rw [hxd]
  · intro hx
    subst hx
    rw [K_F.mul_assoc, K_F.mul_comm (K_F.inv d) d, K_F.mul_inv_cancel d hd,
        K_F.mul_one, K_F.add_neg_cancel]

/-- **Exact Affine Hyperplane Cardinality over `𝔽_p^w` (`affine_hyperplane_card`):**
    For every nonzero `Δy ∈ F^w` (`∃ j, Δy j ≠ 0`) and every shift `c ∈ F`, the affine hyperplane
    `{γ ∈ F^w | ⟨γ, Δy⟩ + c = 0}` has **exact** cardinality `p ^ (w - 1)`! -/
theorem affine_hyperplane_card [DecidableEq F] {p : Nat} (E : FiniteFieldEnum F p) :
    ∀ (w : Nat) (Δy : Fin w → F) (c : F),
      (∃ j : Fin w, Δy j ≠ K_F.zero) →
      ((allVecs E.elems w).filter (fun γ => decide (K_F.add (domDot γ Δy) c = K_F.zero))).length =
        p ^ (w - 1)
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | w + 1, Δy, c, ⟨j₀, hj₀⟩ => by
    simp only [Nat.add_sub_cancel]
    let Δy_init : Fin w → F := fun j => Δy ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let d_last : F := Δy ⟨w, Nat.lt_succ_self w⟩
    have hRew : ∀ (init : Fin w → F) (last : F),
        K_F.add (domDot (vecSnoc init last) Δy) c =
          K_F.add (K_F.add (domDot init Δy_init) c) (K_F.mul last d_last) := by
      intro init last
      rw [domDot_vecSnoc, K_F.add_assoc, K_F.add_comm (K_F.mul last d_last) c, ← K_F.add_assoc]
    by_cases hd : d_last ≠ K_F.zero
    · -- Nonzero last coordinate: exactly `1` root `last ∈ E.elems` for each of `p^w` prefixes!
      unfold allVecs allTuples
      rw [filter_flatMap_const_len _ _ 1 _ (fun init _ => ?_),
          allTuples_length, E.length_eq, Nat.mul_one]
      rw [filter_map_len]
      let b := K_F.add (domDot init Δy_init) c
      let root := K_F.mul (K_F.neg b) (K_F.inv d_last)
      have hcongr : E.elems.filter (fun last => decide (K_F.add (domDot (vecSnoc init last) Δy) c = K_F.zero)) =
          E.elems.filter (fun last => decide (last = root)) := by
        apply List.filter_congr
        intro last _
        rw [hRew]
        exact decide_eq_decide.mpr (linear_eq_zero_unique_root d_last b last hd)
      rw [hcongr]
      exact nodup_filter_singleton_len E.elems root E.nodup (E.complete root)
    · -- Zero last coordinate: `Δy_init` is nonzero (`1 ≤ w`), each of `p^(w-1)` prefix solutions lifts `p` ways!
      have hd0 : d_last = K_F.zero := Decidable.byContradiction (fun h => hd h)
      have hj_lt_w : j₀.val < w := by
        by_cases hlt : j₀.val < w
        · exact hlt
        · exfalso
          have heq : j₀ = ⟨w, Nat.lt_succ_self w⟩ := Fin.ext (by dsimp; have := j₀.isLt; omega)
          rw [heq] at hj₀
          exact hj₀ hd0
      have hInitNz : ∃ j : Fin w, Δy_init j ≠ K_F.zero := ⟨⟨j₀.val, hj_lt_w⟩, by
        have heq : (⟨j₀.val, Nat.lt_succ_of_lt hj_lt_w⟩ : Fin (w + 1)) = j₀ := Fin.ext rfl
        change Δy ⟨j₀.val, Nat.lt_succ_of_lt hj_lt_w⟩ ≠ K_F.zero
        rwa [heq]⟩
      have hw_pos : 1 ≤ w := by omega
      unfold allVecs allTuples
      let Q_init : (Fin w → F) → Bool := fun init => decide (K_F.add (domDot init Δy_init) c = K_F.zero)
      have hAnd : ∀ (init : Fin w → F) (last : F),
          decide (K_F.add (domDot (vecSnoc init last) Δy) c = K_F.zero) = (Q_init init && true) := by
        intro init last
        rw [hRew, hd0, K_F.mul_zero, K_F.add_zero, Bool.and_true]
      rw [filter_flatMap_and_len E.elems vecSnoc Q_init (fun _ => true) _ hAnd]
      simp only [filter_const_bool_len, ↓reduceIte, E.length_eq]
      have ih := affine_hyperplane_card E w Δy_init c hInitNz
      dsimp only [allVecs] at ih
      have hw_sub : (w - 1) + 1 = w := by omega
      rw [ih, ← Nat.pow_succ, Nat.succ_eq_add_one, hw_sub]

private theorem freivaldsAccepts_iff_dot_diff_zero {K w : Nat}
    (X : Fin K → F) (W : Fin K → Fin w → F) (y γ : Fin w → F) :
    freivaldsAccepts X W y γ ↔
      domDot γ (fun j => K_F.sub (y j) (honestStripResponse X W j)) = K_F.zero := by
  unfold freivaldsAccepts
  rw [← bilinear_spark_associativity X W γ, domDot_comm (honestStripResponse X W) γ]
  constructor
  · intro hEq
    calc
      domDot γ (fun j => K_F.sub (y j) (honestStripResponse X W j))
        = domDot (fun j => K_F.sub (y j) (honestStripResponse X W j)) γ := domDot_comm _ _
      _ = K_F.sub (domDot y γ) (domDot (honestStripResponse X W) γ) := domDot_sub_left _ _ _
      _ = K_F.zero := by
            rw [domDot_comm y γ, domDot_comm (honestStripResponse X W) γ, hEq,
                K_F.sub_eq_add_neg, K_F.add_neg_cancel]
  · intro h0
    have hsub : K_F.sub (domDot γ y) (domDot γ (honestStripResponse X W)) = K_F.zero := by
      rw [domDot_comm γ y, domDot_comm γ (honestStripResponse X W), ← domDot_sub_left, domDot_comm]
      exact h0
    exact dom_sub_eq_zero_eq _ _ hsub

private theorem pow_mul_pow_eq (a b k : Nat) : (a ^ k) * (b ^ k) = (a * b) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ← ih]
    calc
      (a ^ k * a) * (b ^ k * b) = a ^ k * (a * (b ^ k * b)) := Nat.mul_assoc _ _ _
      _ = a ^ k * (b ^ k * (a * b)) := by rw [← Nat.mul_assoc a (b ^ k) b, Nat.mul_comm a (b ^ k), Nat.mul_assoc]
      _ = (a ^ k * b ^ k) * (a * b) := (Nat.mul_assoc _ _ _).symm

/-- **Positive Theorem 3b (`postcommit_freivalds_soundness` — Non-Vacuous Post-Commit Schwartz–Zippel):**
    Models a Phase-1 adversary `adv : PostCommitProver F K w` who commits strip response
    `y := adv X W ∈ F^w` **before** challenge `γ ∈ F^w` (or `k`-probe schedule `Γ : Fin k → Fin w → F`)
    is sampled uniformly from `𝔽_p^w`:
    1. **Zero Honest False-Positives (`0%` framing, zero `P → P`):**
       Whenever `y = honestStripResponse X W` (in particular for `adv = honestStripResponse`),
       `freivaldsAccepts X W y γ` holds for **every** `γ ∈ F^w` and **every** `k`-probe schedule `Γ`!
    2. **Exact 1-Probe Schwartz–Zippel Soundness (`cheat rate = 1 / p`):**
       Whenever `adv X W ≠ honestStripResponse X W`, **exactly `p ^ (w - 1)`** out of all `p ^ w`
       challenges `γ ∈ allVecs E.elems w` accept (`acceptCount * p = totalChallenges = p ^ w`)!
    3. **Exact `k`-Probe Soundness (`cheat rate = 1 / p^k`):**
       Across `k` independent probes `Γ ∈ allTuples (allVecs E.elems w) k`, **exactly `(p ^ (w - 1)) ^ k`**
       out of `(p ^ w) ^ k` schedules accept (`acceptScheduleCount * p^k = totalSchedules = (p ^ w) ^ k`)! -/
theorem postcommit_freivalds_soundness
    [DecidableEq F] {p K w : Nat} (E : FiniteFieldEnum F p)
    (adv : PostCommitProver F K w)
    (X : Fin K → F) (W : Fin K → Fin w → F) (k : Nat) :
    let y := adv X W
    let honestY := honestStripResponse X W
    let accept1 := (allVecs E.elems w).filter (fun γ => decide (postCommitGameAccepts adv X W γ))
    let acceptK := (allTuples (allVecs E.elems w) k).filter
      (tupleAll (fun γ => decide (postCommitGameAccepts adv X W γ)))
    (∀ γ : Fin w → F, postCommitGameAccepts honestStripResponse X W γ) ∧
    (y = honestY → ∀ γ : Fin w → F, freivaldsAccepts X W y γ) ∧
    (allVecs E.elems w).length = p ^ w ∧
    (allTuples (allVecs E.elems w) k).length = (p ^ w) ^ k ∧
    (y ≠ honestY →
      accept1.length = p ^ (w - 1) ∧
      accept1.length * p = (allVecs E.elems w).length ∧
      acceptK.length = (p ^ (w - 1)) ^ k ∧
      acceptK.length * (p ^ k) = (allTuples (allVecs E.elems w) k).length) := by
  intro y honestY accept1 acceptK
  have hHon : ∀ γ : Fin w → F, postCommitGameAccepts honestStripResponse X W γ := fun γ => by
    unfold postCommitGameAccepts freivaldsAccepts
    rw [domDot_comm, bilinear_spark_associativity]
  have hLen1 : (allVecs E.elems w).length = p ^ w := by
    rw [allTuples_length, E.length_eq]
  have hLenK : (allTuples (allVecs E.elems w) k).length = (p ^ w) ^ k := by
    rw [allTuples_length, hLen1]
  refine ⟨hHon, fun hy γ => hy ▸ hHon γ, hLen1, hLenK, ?_⟩
  intro hNe
  have hex_diff : ∃ j : Fin w, K_F.sub (y j) (honestY j) ≠ K_F.zero := by
    apply Decidable.byContradiction
    intro hno
    apply hNe
    funext j
    apply dom_sub_eq_zero_eq
    apply Decidable.byContradiction
    intro hj
    exact hno ⟨j, hj⟩
  rcases hex_diff with ⟨j₀, hj₀⟩
  have hw_pos : 1 ≤ w := by have := j₀.isLt; omega
  let Δy : Fin w → F := fun j => K_F.sub (y j) (honestY j)
  have hFilterEq : accept1 =
      (allVecs E.elems w).filter (fun γ => decide (K_F.add (domDot γ Δy) K_F.zero = K_F.zero)) := by
    apply List.filter_congr
    intro γ _
    rw [K_F.add_zero]
    exact decide_eq_decide.mpr (freivaldsAccepts_iff_dot_diff_zero X W y γ)
  have hAcc1 : accept1.length = p ^ (w - 1) := by
    rw [hFilterEq]
    exact affine_hyperplane_card E w Δy K_F.zero ⟨j₀, hj₀⟩
  have hMul1 : p ^ (w - 1) * p = p ^ w := by
    have hw_sub : (w - 1) + 1 = w := by omega
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, hw_sub]
  have hAccK : acceptK.length = (p ^ (w - 1)) ^ k := by
    dsimp only [acceptK]
    rw [allTuples_filter_tupleAll_length]
    change accept1.length ^ k = (p ^ (w - 1)) ^ k
    rw [hAcc1]
  refine ⟨hAcc1, by rw [hAcc1, hMul1, hLen1], hAccK, ?_⟩
  rw [hAccK, pow_mul_pow_eq, hMul1, hLenK]

/-- Concrete instantiation of `postcommit_freivalds_soundness` over `𝔽_{M31}` (`p = 2^31 - 1`). -/
theorem postcommit_freivalds_soundness_m31
    {K w : Nat} (adv : PostCommitProver (Fin M31) K w)
    (X : Fin K → Fin M31) (W : Fin K → Fin w → Fin M31) (k : Nat) :
    let accept1 := (allVecs m31FieldEnum.elems w).filter (fun γ => decide (postCommitGameAccepts adv X W γ))
    let acceptK := (allTuples (allVecs m31FieldEnum.elems w) k).filter
      (tupleAll (fun γ => decide (postCommitGameAccepts adv X W γ)))
    (∀ γ : Fin w → Fin M31, postCommitGameAccepts honestStripResponse X W γ) ∧
    (adv X W ≠ honestStripResponse X W →
      accept1.length = M31 ^ (w - 1) ∧
      accept1.length * M31 = M31 ^ w ∧
      acceptK.length = (M31 ^ (w - 1)) ^ k ∧
      acceptK.length * (M31 ^ k) = (M31 ^ w) ^ k) := by
  rcases postcommit_freivalds_soundness m31FieldEnum adv X W k with ⟨hHon, _, hL1, hLK, hCheat⟩
  refine ⟨hHon, fun hNe => ?_⟩
  rcases hCheat hNe with ⟨h1, hm1, hk, hmk⟩
  exact ⟨h1, by rwa [hL1] at hm1, hk, by rwa [hLK] at hmk⟩

end FieldPositiveTheorems

/-! ## 6. Cohort-Intersection De-Anonymization Separation & Coded `(K, N)` Relay-Disjoint Recovery -/

/-- Scaled expected survivor count `(U - 1)^m + (B - 1) · (B - 1)^m` when re-sampling a random
    size-`B` anonymity cohort out of `U` users across `m` transitions (`m + 1` turns):
    dividing by `(U - 1)^m` equals `1 + (B - 1) · ((B - 1) / (U - 1))^m`. -/
def randomCohortScaledNumerator (B U m : Nat) : Nat :=
  (U - 1) ^ m + (B - 1) * ((B - 1) ^ m)

/-- Scaled survivor count `B · (U - 1)^m` of an intra-epoch sticky `EpochDirectory` cohort (`= B`). -/
def stickyIntraEpochScaledNumerator (B U m : Nat) : Nat :=
  B * ((U - 1) ^ m)

/-- Deterministic cohort intersection size `|C_0 ∩ C_1 ∩ ... ∩ C_e|` across `e` epoch transitions. -/
def cohortIntersectionList {α : Type} [DecidableEq α] (c0 : List α) (epochs : List (List α)) : List α :=
  c0.filter (fun u => epochs.all (fun ci => decide (u ∈ ci)))

private theorem filter_epochs_drop_bound {α : Type} [DecidableEq α] (l : List α) :
    ∀ (epochs : List (List α)) (d : Nat),
      (∀ ci ∈ epochs, (l.filter (fun x => !decide (x ∈ ci))).length ≤ d) →
      l.length ≤ (l.filter (fun x => epochs.all (fun ci => decide (x ∈ ci)))).length + epochs.length * d
  | [], d, _ => by simp [filter_const_bool_len]
  | ci :: rest, d, hdrop => by
    have hp := hdrop ci List.mem_cons_self
    have ih := filter_epochs_drop_bound l rest d (fun cj hcj => hdrop cj (List.mem_cons_of_mem ci hcj))
    have hsplit : ∀ xs : List α,
        xs.length ≤ (xs.filter (fun x => decide (x ∈ ci) && rest.all (fun cj => decide (x ∈ cj)))).length +
                    (xs.filter (fun x => !decide (x ∈ ci))).length +
                    (xs.filter (fun x => !(rest.all (fun cj => decide (x ∈ cj))))).length := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs' ihr =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (x ∈ ci) <;> cases rest.all (fun cj => decide (x ∈ cj)) <;> simp_all <;> omega
    have hcompl : ∀ xs : List α,
        (xs.filter (fun x => rest.all (fun cj => decide (x ∈ cj)))).length +
        (xs.filter (fun x => !(rest.all (fun cj => decide (x ∈ cj))))).length = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs' ihr =>
        simp only [List.filter_cons, List.length_cons]
        cases rest.all (fun cj => decide (x ∈ cj)) <;> simp_all <;> omega
    have h1 := hsplit l
    have h2 := hcompl l
    simp only [List.all_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **Cohort-Intersection De-Anonymization Separation (`cohort_intersection_random_vs_sticky_separation`):**
    Models `onion/crates/dregg-onion/src/conveyor.rs` (`CohortSize`, `StickyCohortGuard`):
    1. **Strict Separation (`2 ≤ B < U`, `1 ≤ m`):** Naive per-turn random re-sampling shrinks strictly
       below sticky `EpochDirectory` cohort pinning on **every** multi-turn conversation:
       `randomCohortScaledNumerator B U m < stickyIntraEpochScaledNumerator B U m`.
    2. **Bounded-Churn Multi-Epoch Floor:** If initial cohort `c0` (`c0.length = B`) loses at most
       `d_max` members relative to `c0` in each of `epochs.length = e` epoch transitions,
       `|⋂_{t=0}^e C_t| ≥ B - e · d_max` (at `d_max = 0` intra-epoch, `|⋂ C_t| = B`!).
    3. **Deployed `CohortSize::B128` (`B = 128, U = 4097, c ≤ 1/20, d_max = 6`):**
       After `T = 3` turns (`m = 2`), naive random re-sampling collapses to `< 2` expected members
       (`random < 2 · (U - 1)^2`), pinning the sender up to `< 1` decoy, whereas sticky `EpochDirectory`
       retains all `128` members intra-epoch and `≥ 116` members across `2` epoch boundaries! -/
theorem cohort_intersection_random_vs_sticky_separation
    {α : Type} [DecidableEq α]
    (B U m d_max : Nat) (hB : 2 ≤ B) (hBU : B < U) (hm : 1 ≤ m)
    (c0 : List α) (hc0 : c0.length = B) (epochs : List (List α))
    (hChurn : ∀ ci ∈ epochs, (c0.filter (fun u => !decide (u ∈ ci))).length ≤ d_max) :
    randomCohortScaledNumerator B U m < stickyIntraEpochScaledNumerator B U m ∧
    B - epochs.length * d_max ≤ (cohortIntersectionList c0 epochs).length ∧
    randomCohortScaledNumerator 128 4097 2 < 2 * ((4097 - 1) ^ 2) ∧
    128 - 2 * 6 = 116 := by
  have hPowLt : (B - 1) ^ m < (U - 1) ^ m := by
    have hbase : B - 1 < U - 1 := by omega
    cases m with
    | zero => omega
    | succ m' =>
      clear hm
      induction m' with
      | zero => simpa using hbase
      | succ k ih =>
        rw [Nat.pow_succ (B - 1), Nat.pow_succ (U - 1)]
        have hpos : 0 < (U - 1) ^ (k + 1) := Nat.pow_pos (by omega)
        calc
          (B - 1) ^ (k + 1) * (B - 1) ≤ (B - 1) ^ (k + 1) * (U - 1) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt hbase)
          _ < (U - 1) ^ (k + 1) * (U - 1) :=
            (Nat.mul_lt_mul_right (by omega)).mpr ih
  have hStrict : randomCohortScaledNumerator B U m < stickyIntraEpochScaledNumerator B U m := by
    unfold randomCohortScaledNumerator stickyIntraEpochScaledNumerator
    have hmul : (B - 1) * ((B - 1) ^ m) < (B - 1) * ((U - 1) ^ m) :=
      (Nat.mul_lt_mul_left (by omega)).mpr hPowLt
    have hsplit : B * ((U - 1) ^ m) = (U - 1) ^ m + (B - 1) * ((U - 1) ^ m) := by
      have hB1 : B = 1 + (B - 1) := by omega
      conv => lhs; rw [hB1, Nat.add_mul, Nat.one_mul]
    omega
  have hFloor : B - epochs.length * d_max ≤ (cohortIntersectionList c0 epochs).length := by
    unfold cohortIntersectionList
    have hbound := filter_epochs_drop_bound c0 epochs d_max hChurn
    rw [hc0] at hbound
    omega
  exact ⟨hStrict, hFloor, by decide, by decide⟩

/-- **Coded `(K, N)` Relay-Disjoint Stripe Recovery (`coded_kn_stripe_exact_recovery`):**
    Models `onion/crates/dregg-onion/src/coded.rs` (`DRGCODE1` `(K, N)` stripe across `N` `3`-hop
    relay-disjoint circuits in `EpochDirectory`):
    1. When `relayAt : Fin N → Fin 3 → RelayId` is injective (`3 · N` distinct relays across all `N`
       circuits), any faulty/dropping relay list `faultyRelays` of size `≤ N - K` touches **at most
       `faultyRelays.length ≤ N - K` circuits**, leaving `≥ K` intact circuits!
    2. From any `K` surviving shard evaluations `y_surv : Fin K → F` at distinct nonzero points
       `α_surv : Fin K → F` (`y_surv j = evalPoly (vecToList msg) (α_surv j)`), `lagrangeInterp`
       uniquely recovers **every** message word `msg t = coeffAt (lagrangeInterp α_surv y_surv) t.val`
       in `1` tick with `0` retries! -/
theorem coded_kn_stripe_exact_recovery
    {F RelayId : Type} [K_F : FieldOps F] [DecidableEq RelayId]
    {K N : Nat} (hKN : K ≤ N)
    (relayAt : Fin N → Fin 3 → RelayId)
    (hDisjoint : ∀ c₁ h₁ c₂ h₂, relayAt c₁ h₁ = relayAt c₂ h₂ → c₁ = c₂ ∧ h₁ = h₂)
    (faultyRelays : List RelayId) (hFaults : faultyRelays.length ≤ N - K)
    (msg : Fin K → F)
    (α_surv : Fin K → F) (hα_inj : Function.Injective α_surv) :
    let hitCircuit : Fin N → Bool := fun c =>
      decide (relayAt c ⟨0, by decide⟩ ∈ faultyRelays ∨
              relayAt c ⟨1, by decide⟩ ∈ faultyRelays ∨
              relayAt c ⟨2, by decide⟩ ∈ faultyRelays)
    let badCircuits := (List.finRange N).filter hitCircuit
    let goodCircuits := (List.finRange N).filter (fun c => !hitCircuit c)
    let y_surv : Fin K → F := fun j => evalPoly (vecToList msg) (α_surv j)
    let recovered : Fin K → F := fun t => coeffAt (lagrangeInterp α_surv y_surv) t.val
    badCircuits.length ≤ faultyRelays.length ∧
    K ≤ goodCircuits.length ∧
    recovered = msg := by
  intro hitCircuit badCircuits goodCircuits y_surv recovered
  -- Map each hit circuit `c` to the witness relay `witnessRelay c ∈ faultyRelays`:
  let witnessRelay : Fin N → RelayId := fun c =>
    if relayAt c ⟨0, by decide⟩ ∈ faultyRelays then relayAt c ⟨0, by decide⟩
    else if relayAt c ⟨1, by decide⟩ ∈ faultyRelays then relayAt c ⟨1, by decide⟩
    else relayAt c ⟨2, by decide⟩
  have hwit_inj : Function.Injective witnessRelay := by
    intro c₁ c₂ heq
    dsimp only [witnessRelay] at heq
    split at heq <;> split at heq
    all_goals try exact (hDisjoint _ _ _ _ heq).1
    all_goals (
      split at heq
      all_goals try exact (hDisjoint _ _ _ _ heq).1
      all_goals (split at heq <;> exact (hDisjoint _ _ _ _ heq).1))
  have hwit_mem : ∀ r ∈ badCircuits.map witnessRelay, r ∈ faultyRelays := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
    have hhit : relayAt c ⟨0, by decide⟩ ∈ faultyRelays ∨
                relayAt c ⟨1, by decide⟩ ∈ faultyRelays ∨
                relayAt c ⟨2, by decide⟩ ∈ faultyRelays :=
      of_decide_eq_true (List.mem_filter.mp hc).2
    dsimp only [witnessRelay]
    rcases hhit with h0 | h1 | h2
    · rw [ite_pos h0]; exact h0
    · by_cases h0 : relayAt c ⟨0, by decide⟩ ∈ faultyRelays
      · rw [ite_pos h0]; exact h0
      · rw [ite_neg h0, ite_pos h1]; exact h1
    · by_cases h0 : relayAt c ⟨0, by decide⟩ ∈ faultyRelays
      · rw [ite_pos h0]; exact h0
      · by_cases h1 : relayAt c ⟨1, by decide⟩ ∈ faultyRelays
        · rw [ite_neg h0, ite_pos h1]; exact h1
        · rw [ite_neg h0, ite_neg h1]; exact h2
  have hMapNodup : (badCircuits.map witnessRelay).Nodup := by
    have hbn : badCircuits.Nodup := (List.nodup_finRange N).filter _
    clear hwit_mem
    generalize badCircuits = bc at hbn ⊢
    induction bc with
    | nil => exact List.nodup_nil
    | cons c cs ih =>
      rw [List.nodup_cons] at hbn
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨fun ⟨x, hx, hwx⟩ => hbn.1 (hwit_inj hwx ▸ hx), ih hbn.2⟩
  have hBadLe : badCircuits.length ≤ faultyRelays.length := by
    have hle := nodup_sublist_len_le_m31 (badCircuits.map witnessRelay) faultyRelays hMapNodup hwit_mem
    simpa only [List.length_map] using hle
  have hPart : badCircuits.length + goodCircuits.length = N := by
    dsimp only [badCircuits, goodCircuits]
    have hsum : ∀ xs : List (Fin N),
        (xs.filter hitCircuit).length + (xs.filter (fun c => !hitCircuit c)).length = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, List.length_cons]
        cases hitCircuit x <;> simp_all <;> omega
    rw [hsum, List.length_finRange]
  have hGoodGe : K ≤ goodCircuits.length := by omega
  -- Exact polynomial recovery of `msg : Fin K → F`:
  have hRecEq : vecToList recovered = vecToList msg := by
    let Q := lagrangeInterp α_surv y_surv
    have hQlen : Q.length ≤ K := lagrangeInterp_length_le α_surv y_surv
    apply poly_eq_of_eval_eq_on_length (vecToList recovered) (vecToList msg) (vecToList α_surv)
    · rw [vecToList_length, vecToList_length]
    · exact vecToList_nodup_of_injective α_surv hα_inj
    · rw [vecToList_length, vecToList_length]; exact Nat.le_refl K
    · intro z hz
      rcases mem_vecToList_exists α_surv z hz with ⟨j, rfl⟩
      dsimp only [recovered, Q]
      rw [evalPoly_vecToList_of_length_le Q hQlen (α_surv j),
          evalPoly_lagrangeInterp α_surv y_surv hα_inj j]
  exact ⟨hBadLe, hGoodGe, vecToList_injective recovered msg hRecEq⟩

end Spec.DropletSrpm3
