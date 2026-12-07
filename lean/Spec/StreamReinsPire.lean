import Spec.Prelude

/-!
# StreamReinsPIRe Negacyclic Shared-`A` Break Floor & `Δ`-Aligned Split-Key Rounding Invariant

Formalizes:
1. **Canonical 58-bit `Δ`-Aligned NTT Prime `Q_STREAM = 2^58 - 9 * 2^28 + 1`**:
   - `q_stream_aligned_pow2`: `Q_STREAM ≡ 1 (mod 2^d)` for all `1 ≤ d ≤ 28`,
   - `q_stream_pm1_factorization`: complete prime factorization `Q_STREAM - 1 = 2^28 * 5 * 6553 * 32771`
     with kernel-checked primality of every prime factor (`2, 5, 6553, 32771`),
   - `q_stream_lucas_base7_cert`: kernel-checked Lucas primitive-root witness at base `a = 7`,
   - `q_stream_is_prime`: full kernel-checked Pocklington primality proof `IsPrime Q_STREAM`
     (`2 ≤ Q_STREAM ∧ ∀ d, d ∣ Q_STREAM → d = 1 ∨ d = Q_STREAM`) with zero `sorry`!
2. **Genuine Block-Negacyclic Ring Arithmetic in `ℤ[X]/(X^n + 1)`** (`negacyclicMul`, `negShift`),
   **Negative Floor 1 (`sharedA_negacyclic_leaks_plaintext_diff`)**, and **Positive Companion
   (`distinctA_blocks_rotation_cancellation`)** showing fresh per-query `A_p ≠ A_0` retains the
   secret-dependent LWE mask `(A_0 - A_p) · X^p s`.
3. **Negative Floor 2 (`unaligned_modulus_flips_wrapped_decrypt`)** vs
   **Positive Theorem (`delta_aligned_rQ_eq_one_exact_split_decrypt` + `m_share_lagrange_wrap_le_one_exact_decrypt`)**:
   proving exact wrap-around rounding invariance for `Q_STREAM` and deriving the `k ∈ {0, 1}`
   modular wrap bound directly from an arbitrary `m`-party Shamir Lagrange / additive combination
   `u = (∑_{i=0}^{m-1} λ_i u_i) mod Q_STREAM ∈ [0, Q_STREAM)` under bounded RLWE noise `|e| < Δ / 2 - 1`
   with **zero** wrap-count hypotheses!
-/

namespace Spec.StreamReinsPire

open Spec.Prelude

set_option autoImplicit false

/-! ## 1. Canonical 58-Bit `Δ`-Aligned NTT Prime `Q_STREAM` & Kernel-Checked Primality Proof -/

/-- Canonical 58-bit `Δ`-aligned NTT prime `Q_STREAM = 2^58 - 9 * 2^28 + 1 = 288_230_373_735_792_641`.
    Note `Q_STREAM - 1 = 2^28 * 5 * 6553 * 32771`, so `2^28 ∣ (Q_STREAM - 1)`. -/
def Q_STREAM : Nat := (1 <<< 58) - 9 * (1 <<< 28) + 1

/-- Bit-width of `Q_STREAM`. -/
def STREAM_Q_BITS : Nat := 58

/-- `Δ`-aligned NTT folding constant `2^58 - Q_STREAM = 9 * 2^28 - 1 = 2_415_919_103`. -/
def STREAM_Q_FOLD : Nat := 9 * (1 <<< 28) - 1

/-- Odd cofactor `d = (Q_STREAM - 1) / 2^28 = 2^30 - 9 = 1_073_741_815 = 5 * 6553 * 32771`. -/
def Q_STREAM_ODD_COFACTOR : Nat := (1 <<< 30) - 9

theorem q_stream_decimal : Q_STREAM = 288230373735792641 := by decide

theorem q_stream_fold_identity : (1 <<< 58) - Q_STREAM = STREAM_Q_FOLD := by decide

/-- `Q_STREAM ≡ 1 (mod 2^d)` for every scaling exponent `1 ≤ d ≤ 28`. -/
theorem q_stream_aligned_pow2 : ∀ d : Fin 29, 1 ≤ d.val → Q_STREAM % (2 ^ d.val) = 1 := by decide

/-- Exact `2`-adic factorization `Q_STREAM - 1 = 2^28 * Q_STREAM_ODD_COFACTOR` with odd cofactor. -/
theorem q_stream_two_adic_decomp :
    Q_STREAM - 1 = (2 ^ 28) * Q_STREAM_ODD_COFACTOR ∧ Q_STREAM_ODD_COFACTOR % 2 = 1 := by
  decide

/-- Elementary kernel-native primality predicate on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Reference modular exponentiation specification `b^e mod m`. -/
def powModSpec (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (powModSpec b e m * (b % m)) % m

private theorem powModSpec_lt {b : Nat} : ∀ {e m : Nat}, 0 < m → powModSpec b e m < m
  | 0, _, hm => Nat.mod_lt 1 hm
  | _ + 1, _, hm => Nat.mod_lt _ hm

private theorem powModSpec_self_mod (b : Nat) : ∀ (e m : Nat), powModSpec b e m % m = powModSpec b e m
  | 0, m => Nat.mod_mod 1 m
  | _ + 1, m => Nat.mod_mod _ m

private theorem powModSpec_add (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ + e₂) m = (powModSpec b e₁ m * powModSpec b e₂ m) % m
  | 0, m => by
    rw [Nat.add_zero, powModSpec, Nat.mul_mod_mod, Nat.mul_one]
    exact (powModSpec_self_mod b e₁ m).symm
  | k + 1, m => by
    rw [← Nat.add_assoc, powModSpec, powModSpec, powModSpec_add b e₁ k m,
        Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]

private theorem powModSpec_mul (b e₁ : Nat) :
    ∀ (e₂ m : Nat), powModSpec b (e₁ * e₂) m = powModSpec (powModSpec b e₁ m) e₂ m
  | 0, _ => rfl
  | k + 1, m => by
    rw [Nat.mul_succ, powModSpec_add, powModSpec_mul b e₁ k m, powModSpec,
        powModSpec_self_mod, Nat.mul_comm]

private theorem powModSpec_one_base : ∀ (e m : Nat), powModSpec 1 e m = 1 % m
  | 0, _ => rfl
  | k + 1, m => by rw [powModSpec, powModSpec_one_base k m, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]

private theorem powModSpec_mod_base (b e m : Nat) : powModSpec (b % m) e m = powModSpec b e m := by
  induction e with
  | zero => rfl
  | succ k ih => simp [powModSpec, ih]

private theorem powModSpec_mod_of_dvd {b e p q : Nat} (hdvd : q ∣ p) :
    powModSpec b e p % q = powModSpec (b % q) e q := by
  rcases hdvd with ⟨k, hp⟩
  rw [Nat.mul_comm] at hp
  subst hp
  induction e with
  | zero =>
    simp only [powModSpec]
    exact Nat.mod_mul_left_mod 1 k q
  | succ n ih =>
    simp only [powModSpec]
    rw [Nat.mod_mul_left_mod, Nat.mul_mod (powModSpec b n (k * q)), ih,
        Nat.mod_mul_left_mod b k q, Nat.mod_mod]

/-- Fuel-bounded binary modular exponentiation `base ^ exp mod m` using kernel `Nat.beq` primitives. -/
def modPowFuel (base exp m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
    match Nat.beq exp 0 with
    | true => 1 % m
    | false =>
      let half := modPowFuel base (exp / 2) m fuel
      let sq := (half * half) % m
      match Nat.beq (exp % 2) 1 with
      | true => (sq * (base % m)) % m
      | false => sq

/-- Exact equivalence between fast binary `modPowFuel` and specification `powModSpec` for `exp < 2^fuel`. -/
theorem modPowFuel_eq_powModSpec (base m : Nat) :
    ∀ (fuel exp : Nat), exp < 2 ^ fuel → modPowFuel base exp m fuel = powModSpec base exp m
  | 0, exp, hexp => by
    have h0 : exp = 0 := by omega
    subst h0; rfl
  | fuel + 1, exp, hexp => by
    unfold modPowFuel
    by_cases he0 : exp = 0
    · subst he0; rfl
    · have hbeq0 : Nat.beq exp 0 = false := by
        cases h : Nat.beq exp 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) he0
      rw [hbeq0]
      dsimp only
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      have ih := modPowFuel_eq_powModSpec base m fuel (exp / 2) hhalf_lt
      rw [ih]
      have hsq : (powModSpec base (exp / 2) m * powModSpec base (exp / 2) m) % m =
          powModSpec base (exp / 2 + exp / 2) m := (powModSpec_add base (exp / 2) (exp / 2) m).symm
      by_cases hodd : exp % 2 = 1
      · have hbeq1 : Nat.beq (exp % 2) 1 = true := by rw [hodd]; rfl
        rw [hbeq1]
        dsimp only
        rw [hsq]
        have hexp_eq : exp = (exp / 2 + exp / 2) + 1 := by omega
        conv => rhs; rw [hexp_eq]
        rfl
      · have hbeq1 : Nat.beq (exp % 2) 1 = false := by
          cases h : Nat.beq (exp % 2) 1 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hodd
        rw [hbeq1]
        dsimp only
        rw [hsq]
        have hexp_eq : exp = exp / 2 + exp / 2 := by omega
        rw [← hexp_eq]

/-- Bounded trial-division primality checker for small prime factors of `Q_STREAM - 1`. -/
def noDivisorIn (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, count + 1 =>
    match Nat.beq (n % lo) 0 with
    | true => false
    | false => noDivisorIn n (lo + 1) count

private theorem noDivisorIn_sound (n : Nat) :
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
        have hzero : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hzero] at hrem
        cases hrem
      · exact noDivisorIn_sound n count (lo + 1) d hok (by omega) (by omega)

private theorem isPrime_of_trial_div (n bound : Nat)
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
  · exact noDivisorIn_sound n (bound - 2) 2 d hchk (by omega) (by omega) ⟨e, he⟩
  · have heLt : e < bound := by
      by_cases hge : bound ≤ e
      · have := Nat.mul_le_mul (show bound ≤ d by omega) hge
        omega
      · omega
    exact noDivisorIn_sound n (bound - 2) 2 e hchk (by omega) (by omega) ⟨d, by rw [Nat.mul_comm]; exact he⟩

/-- Complete prime factorization `Q_STREAM - 1 = 2^28 * 5 * 6553 * 32771`, with every factor
    proved prime in the Lean kernel! -/
theorem q_stream_pm1_factorization :
    Q_STREAM - 1 = (2 ^ 28) * 5 * 6553 * 32771 ∧
    IsPrime 2 ∧ IsPrime 5 ∧ IsPrime 6553 ∧ IsPrime 32771 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact isPrime_of_trial_div 2 2 (by decide) (by decide) (by decide) (by decide)
  · exact isPrime_of_trial_div 5 3 (by decide) (by decide) (by decide) (by decide)
  · exact isPrime_of_trial_div 6553 82 (by decide) (by decide) (by decide) (by decide)
  · exact isPrime_of_trial_div 32771 182 (by decide) (by decide) (by decide) (by decide)

/-- Helper evaluating `powModSpec base (e1 * e2) m` via two `≤ 31`-bit `modPowFuel` calls. -/
private theorem powModSpec_mul_via_fuel (base e1 e2 m mid out : Nat)
    (he1 : e1 < 2 ^ 31) (he2 : e2 < 2 ^ 31)
    (h1 : modPowFuel base e1 m 31 = mid)
    (h2 : modPowFuel mid e2 m 31 = out) :
    powModSpec base (e1 * e2) m = out := by
  rw [powModSpec_mul, ← modPowFuel_eq_powModSpec base m 31 e1 he1, h1,
      ← modPowFuel_eq_powModSpec mid m 31 e2 he2, h2]

/-- Kernel-checked full Lucas primitive-root certificate for `Q_STREAM` at base `a = 7` across
    all four prime factors `{2, 5, 6553, 32771}` of `Q_STREAM - 1`! -/
theorem q_stream_lucas_base7_cert :
    powModSpec 7 (Q_STREAM - 1) Q_STREAM = 1 ∧
    powModSpec 7 ((Q_STREAM - 1) / 2) Q_STREAM = Q_STREAM - 1 ∧
    powModSpec 7 ((Q_STREAM - 1) / 5) Q_STREAM = 286171851907966726 ∧
    powModSpec 7 ((Q_STREAM - 1) / 6553) Q_STREAM = 229428852182109838 ∧
    powModSpec 7 ((Q_STREAM - 1) / 32771) Q_STREAM = 199170714807488422 ∧
    powModSpec 7 ((Q_STREAM - 1) / 2) Q_STREAM ≠ 1 ∧
    powModSpec 7 ((Q_STREAM - 1) / 5) Q_STREAM ≠ 1 ∧
    powModSpec 7 ((Q_STREAM - 1) / 6553) Q_STREAM ≠ 1 ∧
    powModSpec 7 ((Q_STREAM - 1) / 32771) Q_STREAM ≠ 1 := by
  have h1 : powModSpec 7 (Q_STREAM - 1) Q_STREAM = 1 := by
    rw [show Q_STREAM - 1 = Q_STREAM_ODD_COFACTOR * (2 ^ 28) by decide]
    exact powModSpec_mul_via_fuel 7 Q_STREAM_ODD_COFACTOR (2 ^ 28) Q_STREAM
      28599938244377814 1 (by decide) (by decide) (by decide) (by decide)
  have h2 : powModSpec 7 ((Q_STREAM - 1) / 2) Q_STREAM = Q_STREAM - 1 := by
    rw [show (Q_STREAM - 1) / 2 = Q_STREAM_ODD_COFACTOR * (2 ^ 27) by decide]
    exact powModSpec_mul_via_fuel 7 Q_STREAM_ODD_COFACTOR (2 ^ 27) Q_STREAM
      28599938244377814 (Q_STREAM - 1) (by decide) (by decide) (by decide) (by decide)
  have h5 : powModSpec 7 ((Q_STREAM - 1) / 5) Q_STREAM = 286171851907966726 := by
    rw [show (Q_STREAM - 1) / 5 = (6553 * 32771) * (2 ^ 28) by decide]
    exact powModSpec_mul_via_fuel 7 (6553 * 32771) (2 ^ 28) Q_STREAM
      42846907088125647 286171851907966726 (by decide) (by decide) (by decide) (by decide)
  have h6553 : powModSpec 7 ((Q_STREAM - 1) / 6553) Q_STREAM = 229428852182109838 := by
    rw [show (Q_STREAM - 1) / 6553 = (5 * 32771) * (2 ^ 28) by decide]
    exact powModSpec_mul_via_fuel 7 (5 * 32771) (2 ^ 28) Q_STREAM
      154292272388259760 229428852182109838 (by decide) (by decide) (by decide) (by decide)
  have h32771 : powModSpec 7 ((Q_STREAM - 1) / 32771) Q_STREAM = 199170714807488422 := by
    rw [show (Q_STREAM - 1) / 32771 = (5 * 6553) * (2 ^ 28) by decide]
    exact powModSpec_mul_via_fuel 7 (5 * 6553) (2 ^ 28) Q_STREAM
      101049409513675924 199170714807488422 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h1, h2, h5, h6553, h32771, ?_, ?_, ?_, ?_⟩
  · rw [h2]; decide
  · rw [h5]; decide
  · rw [h6553]; decide
  · rw [h32771]; decide

private theorem dvd_two_pow_dichotomy {d : Nat} :
    ∀ n : Nat, d ∣ 2 ^ (n + 1) → d = 2 ^ (n + 1) ∨ d ∣ 2 ^ n
  | 0, ⟨k, hk⟩ => by
    match d with
    | 0 => simp at hk
    | 1 => exact .inr ⟨1, rfl⟩
    | 2 => exact .inl rfl
    | d' + 3 =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        have : 3 ≤ (d' + 3) * (k' + 1) := by rw [Nat.mul_succ]; omega
        simp at hk; omega
  | n + 1, hd => by
    have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases heven : d % 2 = 0
    · have hdEq : d = 2 * (d / 2) := by have := Nat.div_add_mod d 2; omega
      have hd' : (d / 2) ∣ 2 ^ (n + 1) := by
        rcases hd with ⟨k, hk⟩
        rw [hpow2, hdEq, Nat.mul_assoc] at hk
        exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩
      rcases dvd_two_pow_dichotomy n hd' with hEq | ⟨m, hm⟩
      · left; rw [hdEq, hEq, ← hpow2]
      · right; exact ⟨m, by rw [hpow1, hdEq, hm, Nat.mul_assoc]⟩
    · right
      have hcop : Nat.Coprime d 2 := by
        unfold Nat.Coprime
        have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right d 2)
        have := Nat.gcd_pos_of_pos_right d (by decide : 0 < 2)
        have : Nat.gcd d 2 ≠ 2 := fun h2 => by
          rcases (h2 ▸ Nat.gcd_dvd_left d 2 : 2 ∣ d) with ⟨_, rfl⟩; omega
        omega
      exact hcop.dvd_of_dvd_mul_right (show d ∣ 2 ^ (n + 1) * 2 from hd)

private theorem five_dvd_of_dvd_mul_five_not_dvd {d m : Nat}
    (hdvd : d ∣ m * 5) (hnot : ¬ (d ∣ m)) : 5 ∣ d := by
  have hgDvd5 : Nat.gcd d 5 ∣ 5 := Nat.gcd_dvd_right d 5
  have hgPos : 0 < Nat.gcd d 5 := Nat.gcd_pos_of_pos_right d (by decide)
  have hgLe5 : Nat.gcd d 5 ≤ 5 := Nat.le_of_dvd (by decide) hgDvd5
  have hgCases : Nat.gcd d 5 = 1 ∨ Nat.gcd d 5 = 5 := by
    have hrem : 5 % Nat.gcd d 5 = 0 := Nat.mod_eq_zero_of_dvd hgDvd5
    have hne2 : Nat.gcd d 5 ≠ 2 := fun h => by rw [h] at hrem; cases hrem
    have hne3 : Nat.gcd d 5 ≠ 3 := fun h => by rw [h] at hrem; cases hrem
    have hne4 : Nat.gcd d 5 ≠ 4 := fun h => by rw [h] at hrem; cases hrem
    omega
  rcases hgCases with h1 | h5
  · exact False.elim (hnot (Nat.Coprime.dvd_of_dvd_mul_right h1 hdvd))
  · exact h5 ▸ Nat.gcd_dvd_left d 5

private theorem perm_extract_sp {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun h => he (eq_of_beq h))]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

private theorem mem_erase_other_sp {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (ne : a ≠ b) : a ∈ l.erase b ↔ a ∈ l := by
  by_cases hb : b ∈ l
  · have h := (perm_extract_sp hb).mem_iff (a := a)
    simpa only [List.mem_cons, ne, false_or] using h.symm
  · rw [List.erase_of_not_mem hb]

private theorem length_erase_member_sp {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : (l.erase a).length = l.length - 1 := by
  have h := (perm_extract_sp hm).length_eq
  simp only [List.length_cons] at h
  omega

private theorem nodup_sublist_len_le_sp {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha := hsub a List.mem_cons_self
    have hle := nodup_sublist_len_le_sp as (l₂.erase a) hnd.2 fun z hz =>
      (mem_erase_other_sp (fun heq => by subst heq; exact hnd.1 hz)).mpr
        (hsub z (List.mem_cons_of_mem a hz))
    have := length_erase_member_sp ha
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem exists_min_nat_sp {P : Nat → Prop} [DecidablePred P] :
    ∀ (n : Nat), P n → ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases hfilt : (List.range n).filter (fun k => decide (P k)) with
    | nil =>
      refine ⟨n, Nat.le_refl n, hn, fun k hk hkP => ?_⟩
      have hmem : k ∈ (List.range n).filter (fun x => decide (P x)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hkP⟩
      rw [hfilt] at hmem
      cases hmem
    | cons k _ =>
      have hkMem : k ∈ (List.range n).filter (fun x => decide (P x)) := by
        rw [hfilt]; exact List.mem_cons_self
      rw [List.mem_filter] at hkMem
      obtain ⟨m, hmk, hmP, hmMin⟩ := ih k (List.mem_range.mp hkMem.1) (of_decide_eq_true hkMem.2)
      exact ⟨m, by have := List.mem_range.mp hkMem.1; omega, hmP, hmMin⟩

private theorem nodup_map_of_lt_inj_sp {β : Type} (f : Nat → β) :
    ∀ (l : List Nat), l.Pairwise (· < ·) → (∀ i ∈ l, ∀ j ∈ l, i < j → f i ≠ f j) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hpw, hinj => by
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hfy⟩ => hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hpw.1 y hy) hfy.symm,
      nodup_map_of_lt_inj_sp f xs hpw.2 (fun i hi j hj =>
        hinj i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj))⟩

private theorem pairwise_lt_range_sp : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range_sp n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact List.mem_range.mp ha

/-- **Kernel-Checked Pocklington Primality Theorem for `Q_STREAM` (`2^58 - 9 * 2^28 + 1`):**
    Using the completely factored smooth prefix `F = 2^28 * 5 > √Q_STREAM` (`Q_STREAM < F^2`) and the
    verified primitive-root base `a = 7` (`q_stream_lucas_base7_cert`), proves `IsPrime Q_STREAM`
    with zero `sorry` and zero non-kernel axioms! -/
theorem q_stream_is_prime : IsPrime Q_STREAM := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hQPos : 0 < Q_STREAM := by decide
  have _hdPos : 0 < d := Nat.pos_of_dvd_of_pos hd hQPos
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdQ : d = Q_STREAM
  · exact Or.inr hdQ
  exfalso
  -- Let `F = 2^28 * 5 = 1_342_177_280` (`Q_STREAM < F * F`). Any composite `Q_STREAM` has a divisor `1 < q < F`.
  let F : Nat := (2 ^ 28) * 5
  let R : Nat := 6553 * 32771
  rcases hd with ⟨e, he⟩
  have heGt1 : 1 < e := by
    by_cases he0 : e = 0
    · subst he0; unfold Q_STREAM at he; omega
    by_cases he1 : e = 1
    · subst he1; simp at he; exact absurd he.symm hdQ
    omega
  have hSmall : ∃ q, 1 < q ∧ q < F ∧ q ∣ Q_STREAM := by
    by_cases hdSmall : d < F
    · exact ⟨d, by omega, hdSmall, ⟨e, he⟩⟩
    · refine ⟨e, heGt1, Decidable.byContradiction fun heBig => ?_, ⟨d, by rw [Nat.mul_comm]; exact he⟩⟩
      have hge := Nat.mul_le_mul (show F ≤ d by omega) (show F ≤ e by omega)
      have hQLt : Q_STREAM < F * F := by decide
      omega
  rcases hSmall with ⟨q, hqGt1, hqLtF, hqDvd⟩
  have hqGe3 : 3 ≤ q := by
    by_cases hq2 : q = 2
    · subst hq2
      rcases hqDvd with ⟨m, hm⟩
      have hodd : Q_STREAM % 2 = 1 := by decide
      rw [hm, Nat.mul_mod_right] at hodd
      cases hodd
    · omega
  -- Consider `g = 7^R mod q`, where `R * F = Q_STREAM - 1`.
  let b : Nat := powModSpec 7 R Q_STREAM
  let g : Nat := b % q
  have hCert := q_stream_lucas_base7_cert
  have hFullQ : powModSpec b F Q_STREAM = 1 := by
    dsimp only [b]
    rw [← powModSpec_mul, show R * F = Q_STREAM - 1 by decide]
    exact hCert.1
  have hHalfQ : powModSpec b ((2 ^ 27) * 5) Q_STREAM = Q_STREAM - 1 := by
    dsimp only [b]
    rw [← powModSpec_mul, show R * ((2 ^ 27) * 5) = (Q_STREAM - 1) / 2 by decide]
    exact hCert.2.1
  have hFifthQ : powModSpec b (2 ^ 28) Q_STREAM = 286171851907966726 := by
    dsimp only [b]
    rw [← powModSpec_mul, show R * (2 ^ 28) = (Q_STREAM - 1) / 5 by decide]
    exact hCert.2.2.1
  have hgFull : powModSpec g F q = 1 := by
    dsimp only [g]
    rw [← powModSpec_mod_of_dvd hqDvd, hFullQ, Nat.mod_eq_of_lt hqGt1]
  have hgHalf : powModSpec g ((2 ^ 27) * 5) q = q - 1 := by
    dsimp only [g]
    rw [← powModSpec_mod_of_dvd hqDvd, hHalfQ]
    rcases hqDvd with ⟨m, hm⟩
    have _hmPos : 0 < m := by
      by_cases hm0 : m = 0
      · subst hm0; unfold Q_STREAM at hm; omega
      · omega
    have hRewrite : Q_STREAM - 1 = (q - 1) + q * (m - 1) := by
      have hqm : q * m = q * 1 + q * (m - 1) := by
        rw [← Nat.mul_add]
        exact congrArg (q * ·) (by omega)
      omega
    rw [hRewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hgFifthNe1 : powModSpec g (2 ^ 28) q ≠ 1 := by
    dsimp only [g]
    rw [← powModSpec_mod_of_dvd hqDvd, hFifthQ]
    intro hc1
    have hqDvdC : q ∣ (286171851907966726 - 1) := by
      refine ⟨286171851907966726 / q, ?_⟩
      have hdiv := Nat.div_add_mod 286171851907966726 q
      omega
    -- Explicit Bezout coprimality witness `x * (c - 1) = y * Q_STREAM + 1` (zero recursion!).
    have hBezout : 248411067738237109 * (286171851907966726 - 1) =
        246636932699709064 * Q_STREAM + 1 := by decide
    rcases hqDvdC with ⟨u, hu⟩
    rcases hqDvd with ⟨v, hv⟩
    have hqDvd1 : q ∣ 1 := by
      have h1 : 248411067738237109 * (q * u) = 246636932699709064 * (q * v) + 1 := by
        rw [← hu, ← hv]; exact hBezout
      have h2 : q * (248411067738237109 * u) = q * (246636932699709064 * v) + 1 := by
        have ha : 248411067738237109 * (q * u) = q * (248411067738237109 * u) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 248411067738237109 q, Nat.mul_assoc]
        have hb : 246636932699709064 * (q * v) = q * (246636932699709064 * v) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 246636932699709064 q, Nat.mul_assoc]
        omega
      refine ⟨248411067738237109 * u - 246636932699709064 * v, ?_⟩
      rw [Nat.mul_sub]
      omega
    have := Nat.le_of_dvd (by decide) hqDvd1
    omega
  -- Let `d₀` be the exact multiplicative order of `g` modulo `q`.
  obtain ⟨d₀, _, ⟨hd₀Pos, hd₀Eq1⟩, hd₀Min⟩ :=
    exists_min_nat_sp (P := fun k => 0 < k ∧ powModSpec g k q = 1) F ⟨by decide, hgFull⟩
  have hd₀DvdF : d₀ ∣ F := by
    refine ⟨F / d₀, ?_⟩
    by_cases hrem0 : F % d₀ = 0
    · have := Nat.div_add_mod F d₀; omega
    · exfalso
      have h1 := hgFull
      rw [(Nat.div_add_mod F d₀).symm, powModSpec_add, powModSpec_mul, hd₀Eq1,
          powModSpec_one_base, Nat.mod_eq_of_lt hqGt1, Nat.one_mul,
          Nat.mod_eq_of_lt (powModSpec_lt (by omega))] at h1
      exact hd₀Min (F % d₀) (Nat.mod_lt _ hd₀Pos) ⟨Nat.pos_of_ne_zero hrem0, h1⟩
  have hNotDvdHalf : ¬ (d₀ ∣ (2 ^ 27) * 5) := by
    intro ⟨k, hk⟩
    have h1 : powModSpec g ((2 ^ 27) * 5) q = 1 := by
      rw [hk, powModSpec_mul, hd₀Eq1, powModSpec_one_base, Nat.mod_eq_of_lt hqGt1]
    rw [hgHalf] at h1
    omega
  have hNotDvdFifth : ¬ (d₀ ∣ 2 ^ 28) := by
    intro ⟨k, hk⟩
    have h1 : powModSpec g (2 ^ 28) q = 1 := by
      rw [hk, powModSpec_mul, hd₀Eq1, powModSpec_one_base, Nat.mod_eq_of_lt hqGt1]
    exact hgFifthNe1 h1
  have hFiveDvd : 5 ∣ d₀ := five_dvd_of_dvd_mul_five_not_dvd hd₀DvdF hNotDvdFifth
  rcases hFiveDvd with ⟨k, hkEq⟩
  have hkDvd28 : k ∣ 2 ^ 28 := by
    rcases hd₀DvdF with ⟨t, ht⟩
    rw [hkEq] at ht
    refine ⟨t, ?_⟩
    have hmul : 5 * (2 ^ 28) = 5 * (k * t) := by
      have : (2 ^ 28) * 5 = 5 * (2 ^ 28) := Nat.mul_comm _ _
      have : 5 * k * t = 5 * (k * t) := Nat.mul_assoc 5 k t
      omega
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hmul
  have hd₀EqF : d₀ = F := by
    rcases dvd_two_pow_dichotomy 27 hkDvd28 with hkEq28 | ⟨m, hm⟩
    · dsimp only [F]; rw [hkEq, hkEq28, Nat.mul_comm]
    · exfalso
      apply hNotDvdHalf
      refine ⟨m, ?_⟩
      rw [hkEq]
      have h1 : (2 ^ 27) * 5 = 5 * (2 ^ 27) := Nat.mul_comm _ _
      have h2 : 5 * k * m = 5 * (k * m) := Nat.mul_assoc 5 k m
      rw [h1, hm, h2]
  -- All `F` powers `g^0, ..., g^(F-1) mod q` are distinct nonzero elements of `{1, ..., q - 1}`!
  let orb := (List.range F).map (fun i => powModSpec g i q)
  have horbNodup : orb.Nodup := by
    apply nodup_map_of_lt_inj_sp _ (List.range F) (pairwise_lt_range_sp _)
    intro i hi j hj _hij hEq
    rw [List.mem_range] at hi hj
    have hmul : (powModSpec g i q * powModSpec g (F - j) q) % q =
        (powModSpec g j q * powModSpec g (F - j) q) % q := by rw [hEq]
    rw [← powModSpec_add, ← powModSpec_add, show j + (F - j) = F by omega, hgFull] at hmul
    exact hd₀Min (i + (F - j)) (by omega) ⟨by omega, hmul⟩
  have horbBounds : ∀ y ∈ orb, y ∈ (List.range q).erase 0 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hne0 : powModSpec g i q ≠ 0 := fun hz => by
      have h1 : powModSpec g (i + (F - i)) q = 1 := by
        rw [show i + (F - i) = F by omega, hgFull]
      rw [powModSpec_add, hz, Nat.zero_mul, Nat.zero_mod] at h1
      omega
    exact (mem_erase_other_sp hne0).mpr (List.mem_range.mpr (powModSpec_lt (by omega)))
  have hLenLe := nodup_sublist_len_le_sp orb ((List.range q).erase 0) horbNodup horbBounds
  rw [length_erase_member_sp (List.mem_range.mpr (by omega)), List.length_range] at hLenLe
  simp only [orb, List.length_map, List.length_range] at hLenLe
  omega

/-- Miller-Rabin squaring chain checking whether `x, x^2, ..., x^(2^steps)` hits `n - 1 (mod n)`. -/
def mrSquareChain (n : Nat) (x : Nat) : Nat → Bool
  | 0 => false
  | s + 1 =>
    let x' := (x * x) % n
    match Nat.beq x' (n - 1) with
    | true => true
    | false => mrSquareChain n x' s

/-- Strong probable-prime witness test for `n - 1 = 2^r * d_odd` (`d_odd < 2^31`) at base `a`. -/
def strongProbablePrime (n r d_odd a : Nat) : Bool :=
  let x0 := modPowFuel a d_odd n 31
  match Bool.or (Nat.beq x0 1) (Nat.beq x0 (n - 1)) with
  | true => true
  | false => mrSquareChain n x0 (r - 1)

/-- Deterministic `< 2^64` Miller-Rabin base set (Sinclair / Sorenson-Webster 12-prime basis `[2..37]`)
    cross-checked on `Q_STREAM < 2^58 < 2^64` alongside our kernel proof `q_stream_is_prime`. -/
theorem q_stream_miller_rabin_64 :
    Q_STREAM < (1 <<< 64) ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all
      (strongProbablePrime Q_STREAM 28 Q_STREAM_ODD_COFACTOR)) = true := by
  decide

/-! ## 2. Block-Negacyclic Ring `ℤ[X]/(X^n + 1)`, Shared-`A` Leak Floor & Fresh-`A` Guard -/

/-- Coefficient vector of a degree-`< n` polynomial in `ℤ[X]/(X^n + 1)`. -/
abbrev Poly (n : Nat) := Fin n → Int

def polyZero (n : Nat) : Poly n := fun _ => 0

def polyAdd {n : Nat} (f g : Poly n) : Poly n := fun i => f i + g i

def polySub {n : Nat} (f g : Poly n) : Poly n := fun i => f i - g i

def polyNeg {n : Nat} (f : Poly n) : Poly n := fun i => -(f i)

def polySmul {n : Nat} (c : Int) (f : Poly n) : Poly n := fun i => c * f i

def polyModQ {n : Nat} (Q : Int) (f : Poly n) : Poly n := fun i => (f i) % Q

/-- Multiplicative identity `1` in `ℤ[X]/(X^n + 1)`. -/
def polyOne (n : Nat) : Poly n := fun i => if i.val = 0 then 1 else 0

/-- Negacyclic multiplication by `X` in `ℤ[X]/(X^n + 1)`: `(X · f)_0 = -f_{n-1}`, `(X · f)_{k+1} = f_k`. -/
def negMono (n : Nat) (hn : 0 < n) (f : Poly n) : Poly n :=
  fun k =>
    if _hk : k.val = 0 then
      -(f ⟨n - 1, Nat.sub_lt hn (by decide)⟩)
    else
      f ⟨k.val - 1, by omega⟩

/-- Negacyclic rotation `X^p · f mod (X^n + 1)`. -/
def negShift (n : Nat) (hn : 0 < n) : Nat → Poly n → Poly n
  | 0, f => f
  | p + 1, f => negMono n hn (negShift n hn p f)

theorem negMono_add {n : Nat} (hn : 0 < n) (f g : Poly n) :
    negMono n hn (polyAdd f g) = polyAdd (negMono n hn f) (negMono n hn g) := by
  funext k
  simp only [negMono, polyAdd]
  split <;> omega

theorem negMono_sub {n : Nat} (hn : 0 < n) (f g : Poly n) :
    negMono n hn (polySub f g) = polySub (negMono n hn f) (negMono n hn g) := by
  funext k
  simp only [negMono, polySub]
  split <;> omega

theorem negMono_neg {n : Nat} (hn : 0 < n) (f : Poly n) :
    negMono n hn (polyNeg f) = polyNeg (negMono n hn f) := by
  funext k
  simp only [negMono, polyNeg]
  split <;> omega

theorem negMono_smul {n : Nat} (hn : 0 < n) (c : Int) (f : Poly n) :
    negMono n hn (polySmul c f) = polySmul c (negMono n hn f) := by
  funext k
  simp only [negMono, polySmul]
  split
  · exact (Int.mul_neg c _).symm
  · rfl

theorem negShift_add {n : Nat} (hn : 0 < n) (p : Nat) (f g : Poly n) :
    negShift n hn p (polyAdd f g) = polyAdd (negShift n hn p f) (negShift n hn p g) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [negShift, ih, negMono_add]

theorem negShift_sub {n : Nat} (hn : 0 < n) (p : Nat) (f g : Poly n) :
    negShift n hn p (polySub f g) = polySub (negShift n hn p f) (negShift n hn p g) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [negShift, ih, negMono_sub]

theorem negShift_neg {n : Nat} (hn : 0 < n) (p : Nat) (f : Poly n) :
    negShift n hn p (polyNeg f) = polyNeg (negShift n hn p f) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [negShift, ih, negMono_neg]

theorem negShift_smul {n : Nat} (hn : 0 < n) (p : Nat) (c : Int) (f : Poly n) :
    negShift n hn p (polySmul c f) = polySmul c (negShift n hn p f) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [negShift, ih, negMono_smul]

/-- Closed-form coefficient formula for `X^p · f mod (X^n + 1)` when `p ≤ n`. -/
theorem negShift_coeff_le {n : Nat} (hn : 0 < n) (p : Nat) (hp : p ≤ n) (f : Poly n) (k : Fin n) :
    negShift n hn p f k =
      if _hk : k.val < p then
        -(f ⟨n + k.val - p, by omega⟩)
      else
        f ⟨k.val - p, by omega⟩ := by
  induction p generalizing k with
  | zero =>
    simp [negShift]
  | succ p ih =>
    have hp_lt : p < n := by omega
    have ih' := ih (Nat.le_of_lt hp_lt)
    simp only [negShift, negMono]
    by_cases hk0 : k.val = 0
    · rw [dite_pos hk0]
      have hlt : k.val < p + 1 := by omega
      rw [dite_pos hlt]
      have ih_last := ih' ⟨n - 1, Nat.sub_lt hn (by decide)⟩
      have hnot : ¬ (n - 1 < p) := by omega
      rw [dite_neg hnot] at ih_last
      rw [ih_last]
      have hidx : (⟨n - 1 - p, by omega⟩ : Fin n) = ⟨n + k.val - (p + 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
    · rw [dite_neg hk0]
      have ih_prev := ih' ⟨k.val - 1, by omega⟩
      rw [ih_prev]
      by_cases hlt : k.val < p + 1
      · have hlt' : k.val - 1 < p := by omega
        rw [dite_pos hlt', dite_pos hlt]
        have hidx : (⟨n + (k.val - 1) - p, by omega⟩ : Fin n) = ⟨n + k.val - (p + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]
      · have hlt' : ¬ (k.val - 1 < p) := by omega
        rw [dite_neg hlt', dite_neg hlt]
        have hidx : (⟨k.val - 1 - p, by omega⟩ : Fin n) = ⟨k.val - (p + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]

/-- Fundamental negacyclic relation `X^n · f = -f` in `ℤ[X]/(X^n + 1)`. -/
theorem negShift_n_eq_neg {n : Nat} (hn : 0 < n) (f : Poly n) :
    negShift n hn n f = polyNeg f := by
  funext k
  rw [negShift_coeff_le hn n (Nat.le_refl n) f k]
  rw [dite_pos k.isLt]
  simp only [polyNeg]
  have hidx : (⟨n + k.val - n, by omega⟩ : Fin n) = k := by
    apply Fin.ext; dsimp; omega
  rw [hidx]

/-- Finite sum `∑_{j=0}^{m-1} F(j)` in `Poly n`. -/
def polySum {n : Nat} : Nat → (Nat → Poly n) → Poly n
  | 0, _ => polyZero n
  | m + 1, F => polyAdd (polySum m F) (F m)

theorem negMono_polySum {n : Nat} (hn : 0 < n) (m : Nat) (F : Nat → Poly n) :
    negMono n hn (polySum m F) = polySum m (fun j => negMono n hn (F j)) := by
  induction m with
  | zero =>
    funext k
    simp only [polySum, polyZero, negMono]
    split <;> rfl
  | succ m ih =>
    simp only [polySum, negMono_add, ih]

/-- Exact polynomial multiplication `a * s = ∑_{j=0}^{n-1} s_j · (X^j a)` in `ℤ[X]/(X^n + 1)`. -/
def negacyclicMul (n : Nat) (hn : 0 < n) (a s : Poly n) : Poly n :=
  polySum n (fun j =>
    if hj : j < n then polySmul (s ⟨j, hj⟩) (negShift n hn j a) else polyZero n)

theorem negacyclicMul_sub_left {n : Nat} (hn : 0 < n) (a₁ a₂ s : Poly n) :
    polySub (negacyclicMul n hn a₁ s) (negacyclicMul n hn a₂ s) =
      negacyclicMul n hn (polySub a₁ a₂) s := by
  unfold negacyclicMul
  suffices ∀ m ≤ n,
      polySub
        (polySum m (fun j => if hj : j < n then polySmul (s ⟨j, hj⟩) (negShift n hn j a₁) else polyZero n))
        (polySum m (fun j => if hj : j < n then polySmul (s ⟨j, hj⟩) (negShift n hn j a₂) else polyZero n))
      = polySum m (fun j => if hj : j < n then polySmul (s ⟨j, hj⟩) (negShift n hn j (polySub a₁ a₂)) else polyZero n) by
    exact this n (Nat.le_refl n)
  intro m hmn
  induction m with
  | zero =>
    funext k; simp [polySum, polyZero, polySub]
  | succ m ih =>
    have hm_lt : m < n := hmn
    rw [polySum, polySum, polySum]
    have ihm := ih (Nat.le_of_lt hm_lt)
    funext k
    have hk := congrFun ihm k
    simp only [dite_pos hm_lt, negShift_sub, polyAdd, polySub, polySmul] at hk ⊢
    have hdist : s ⟨m, hm_lt⟩ * negShift n hn m a₁ k - s ⟨m, hm_lt⟩ * negShift n hn m a₂ k =
        s ⟨m, hm_lt⟩ * (negShift n hn m a₁ k - negShift n hn m a₂ k) :=
      (Int.mul_sub _ _ _).symm
    omega

/-- Shifting the index of `polySum`: `F 0 + ∑_{j=0}^{m-1} F (j + 1) = ∑_{j=0}^{m} F j`. -/
private theorem polySum_shift_head {n : Nat} (m : Nat) (F : Nat → Poly n) :
    polyAdd (F 0) (polySum m (fun j => F (j + 1))) = polySum (m + 1) F := by
  induction m with
  | zero =>
    funext k
    simp [polySum, polyZero, polyAdd]
  | succ m ih =>
    funext k
    have hk := congrFun ih k
    simp only [polySum, polyAdd] at hk ⊢
    omega

/-- Multiplication by `X` commutes with `negacyclicMul`: `a * (X · s) = X · (a * s) mod (X^n + 1)`. -/
theorem negacyclicMul_negMono_right {n : Nat} (hn : 0 < n) (a s : Poly n) :
    negacyclicMul n hn a (negMono n hn s) = negMono n hn (negacyclicMul n hn a s) := by
  cases n with
  | zero => omega
  | succ m =>
    let F : Nat → Poly (m + 1) := fun j =>
      if hj : j < m + 1 then
        polySmul (negMono (m + 1) hn s ⟨j, hj⟩) (negShift (m + 1) hn j a)
      else
        polyZero (m + 1)
    change polySum (m + 1) F = negMono (m + 1) hn (negacyclicMul (m + 1) hn a s)
    rw [← polySum_shift_head m F]
    unfold negacyclicMul
    rw [polySum, negMono_add, negMono_polySum]
    have hF0 : F 0 =
        negMono (m + 1) hn
          (if hm : m < m + 1 then polySmul (s ⟨m, hm⟩) (negShift (m + 1) hn m a) else polyZero (m + 1)) := by
      have hm : m < m + 1 := Nat.lt_succ_self m
      rw [dite_pos hm, negMono_smul]
      change (if hj : 0 < m + 1 then polySmul (negMono (m + 1) hn s ⟨0, hj⟩) (negShift (m + 1) hn 0 a) else polyZero (m + 1)) =
        polySmul (s ⟨m, hm⟩) (negShift (m + 1) hn (m + 1) a)
      rw [dite_pos hn, negShift_n_eq_neg hn a]
      funext k
      simp only [negMono, ↓reduceDIte, polySmul, negShift, polyNeg]
      have hidx : (⟨m + 1 - 1, Nat.sub_lt hn (by decide)⟩ : Fin (m + 1)) = ⟨m, hm⟩ := Fin.ext rfl
      rw [hidx, Int.neg_mul, ← Int.mul_neg]
    have hRest : polySum m (fun j => F (j + 1)) =
        polySum m (fun j =>
          negMono (m + 1) hn
            (if hj : j < m + 1 then polySmul (s ⟨j, hj⟩) (negShift (m + 1) hn j a) else polyZero (m + 1))) := by
      have hterm : ∀ j, j < m →
          F (j + 1) =
            negMono (m + 1) hn
              (if hj : j < m + 1 then polySmul (s ⟨j, hj⟩) (negShift (m + 1) hn j a) else polyZero (m + 1)) := by
        intro j hj_lt
        have hj1 : j + 1 < m + 1 := by omega
        have hj0 : j < m + 1 := by omega
        dsimp only [F]
        rw [dite_pos hj1, dite_pos hj0, negMono_smul]
        have hsm : negMono (m + 1) hn s ⟨j + 1, hj1⟩ = s ⟨j, hj0⟩ := by
          simp [negMono]
        rw [hsm]
        rfl
      let G1 := fun j => F (j + 1)
      let G2 := fun j =>
        negMono (m + 1) hn
          (if hj : j < m + 1 then polySmul (s ⟨j, hj⟩) (negShift (m + 1) hn j a) else polyZero (m + 1))
      have hSumEq : ∀ k ≤ m, polySum k G1 = polySum k G2 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [polySum, polySum, ih (Nat.le_of_lt hk)]
          exact congrArg (polyAdd (polySum k G2)) (hterm k (Nat.lt_of_succ_le hk))
      exact hSumEq m (Nat.le_refl m)
    rw [hF0, hRest]
    funext k
    simp only [polyAdd]
    omega

/-- Bilinearity of negacyclic shift: `a * (X^p · s) = X^p · (a * s)` for all `p : Nat` in `ℤ[X]/(X^n + 1)`. -/
theorem negacyclicMul_negShift_right {n : Nat} (hn : 0 < n) (p : Nat) (a s : Poly n) :
    negacyclicMul n hn a (negShift n hn p s) = negShift n hn p (negacyclicMul n hn a s) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [negShift, negacyclicMul_negMono_right, ih]

private theorem neg_emod_emod (x Q : Int) : (-(x % Q)) % Q = (-x) % Q := by
  have hz1 : -(x % Q) = 0 - x % Q := by omega
  have hz2 : -x = 0 - x := by omega
  rw [hz1, hz2, Int.sub_emod 0 (x % Q) Q, Int.emod_emod_of_dvd x (Int.dvd_refl Q), ← Int.sub_emod 0 x Q]

/-- Modular compatibility of `negMono`: `(X · (f mod Q)) mod Q = (X · f) mod Q`. -/
theorem negMono_modQ {n : Nat} (hn : 0 < n) (Q : Int) (f : Poly n) :
    polyModQ Q (negMono n hn (polyModQ Q f)) = polyModQ Q (negMono n hn f) := by
  funext k
  simp only [polyModQ, negMono]
  split
  · exact neg_emod_emod (f _) Q
  · exact Int.emod_emod_of_dvd (f _) (Int.dvd_refl Q)

/-- Modular compatibility of `negShift`: `(X^p · (f mod Q)) mod Q = (X^p · f) mod Q`. -/
theorem negShift_modQ {n : Nat} (hn : 0 < n) (Q : Int) (p : Nat) (f : Poly n) :
    polyModQ Q (negShift n hn p (polyModQ Q f)) = polyModQ Q (negShift n hn p f) := by
  induction p with
  | zero =>
    funext k
    simp only [negShift, polyModQ]
    exact Int.emod_emod_of_dvd (f k) (Int.dvd_refl Q)
  | succ p ih =>
    calc
      polyModQ Q (negShift n hn (p + 1) (polyModQ Q f))
        = polyModQ Q (negMono n hn (polyModQ Q (negShift n hn p (polyModQ Q f)))) := by
            simp only [negShift]; exact (negMono_modQ hn Q _).symm
      _ = polyModQ Q (negMono n hn (polyModQ Q (negShift n hn p f))) := by rw [ih]
      _ = polyModQ Q (negShift n hn (p + 1) f) := by
            simp only [negShift]; exact negMono_modQ hn Q _

/-- Block-negacyclic RLWE / `StreamReinsPIRe` query ciphertext `b = (-a * s + Δ x + e) mod Q`. -/
def rlweQueryEncrypt (n : Nat) (hn : 0 < n) (Q : Int) (a s : Poly n) (Δ : Int) (x e : Poly n) : Poly n :=
  polyModQ Q (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a s)) (polySmul Δ x)) e)

/-- Key-free public linear combination `b_p - X^p · b_0 (mod Q)` computed by an untrusted server. -/
def sharedAPublicDiff (n : Nat) (hn : 0 < n) (Q : Int) (p : Nat) (b0 bp : Poly n) : Poly n :=
  polyModQ Q (polySub bp (negShift n hn p b0))

/-- **Negative Floor 1 (`sharedA_negacyclic_leaks_plaintext_diff`):**
    If public block-negacyclic `a` is reused across secret `s` and rotated secret `X^p s`
    (`EpochPIR`, ePrint 2026/3025), the public linear combination `b_p - X^p b_0 (mod Q)` cancels
    `-a * s` identically with **zero knowledge of `s`**, yielding
    `Δ (x_p - X^p x_0) + (e_p - X^p e_0) (mod Q)` for every secret `s`! -/
theorem sharedA_negacyclic_leaks_plaintext_diff
    {n : Nat} (hn : 0 < n) (Q : Int) (p : Nat)
    (a s : Poly n) (Δ : Int) (x0 xp e0 ep : Poly n) :
    sharedAPublicDiff n hn Q p
      (rlweQueryEncrypt n hn Q a s Δ x0 e0)
      (rlweQueryEncrypt n hn Q a (negShift n hn p s) Δ xp ep)
    = polyModQ Q (polyAdd (polySmul Δ (polySub xp (negShift n hn p x0)))
                          (polySub ep (negShift n hn p e0))) := by
  unfold sharedAPublicDiff rlweQueryEncrypt
  have hrot := negacyclicMul_negShift_right hn p a s
  have hmod_shift := negShift_modQ hn Q p
    (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a s)) (polySmul Δ x0)) e0)
  funext k
  have hms_k := congrFun hmod_shift k
  have hcancel :
      (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a (negShift n hn p s))) (polySmul Δ xp)) ep) k -
      negShift n hn p (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a s)) (polySmul Δ x0)) e0) k
      = (polyAdd (polySmul Δ (polySub xp (negShift n hn p x0))) (polySub ep (negShift n hn p e0))) k := by
    rw [hrot, negShift_add, negShift_add, negShift_neg, negShift_smul]
    simp only [polyAdd, polySub, polyNeg, polySmul]
    have hdist : Δ * xp k - Δ * negShift n hn p x0 k = Δ * (xp k - negShift n hn p x0 k) :=
      (Int.mul_sub Δ (xp k) (negShift n hn p x0 k)).symm
    omega
  simp only [polyModQ, polySub] at hms_k ⊢
  let X := (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a (negShift n hn p s))) (polySmul Δ xp)) ep) k
  let Y_mod := negShift n hn p (polyModQ Q (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a s)) (polySmul Δ x0)) e0)) k
  let Y := negShift n hn p (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a s)) (polySmul Δ x0)) e0) k
  change (X % Q - Y_mod) % Q = _
  rw [Int.sub_emod (X % Q) Y_mod Q, Int.emod_emod_of_dvd X (Int.dvd_refl Q), hms_k, ← Int.sub_emod X Y Q, hcancel]

/-- Direct corollary: the shared-`A` difference depends strictly on `(x0, xp, e0, ep)` and leaks zero
    dependence on `s` (`attack(s₁) = attack(s₂)` for any two secrets `s₁, s₂`). -/
theorem sharedA_attack_secret_independent
    {n : Nat} (hn : 0 < n) (Q : Int) (p : Nat)
    (a s₁ s₂ : Poly n) (Δ : Int) (x0 xp e0 ep : Poly n) :
    sharedAPublicDiff n hn Q p
      (rlweQueryEncrypt n hn Q a s₁ Δ x0 e0)
      (rlweQueryEncrypt n hn Q a (negShift n hn p s₁) Δ xp ep)
    = sharedAPublicDiff n hn Q p
      (rlweQueryEncrypt n hn Q a s₂ Δ x0 e0)
      (rlweQueryEncrypt n hn Q a (negShift n hn p s₂) Δ xp ep) := by
  rw [sharedA_negacyclic_leaks_plaintext_diff, sharedA_negacyclic_leaks_plaintext_diff]

/-- **Positive Companion (`distinctA_blocks_rotation_cancellation`):**
    When each query uses a distinct public polynomial `ap` rather than reusing `a0` (or enforces
    rotation-disjoint secrets), the `sharedAPublicDiff` linear combination retains the exact
    secret-dependent ring mask `(a0 - ap) * (X^p s) (mod Q)`! -/
theorem distinctA_blocks_rotation_cancellation
    {n : Nat} (hn : 0 < n) (Q : Int) (p : Nat)
    (a0 ap s : Poly n) (Δ : Int) (x0 xp e0 ep : Poly n) :
    sharedAPublicDiff n hn Q p
      (rlweQueryEncrypt n hn Q a0 s Δ x0 e0)
      (rlweQueryEncrypt n hn Q ap (negShift n hn p s) Δ xp ep)
    = polyModQ Q (polyAdd (negacyclicMul n hn (polySub a0 ap) (negShift n hn p s))
                    (polyAdd (polySmul Δ (polySub xp (negShift n hn p x0)))
                             (polySub ep (negShift n hn p e0)))) := by
  unfold sharedAPublicDiff rlweQueryEncrypt
  have hrot := (negacyclicMul_negShift_right hn p a0 s).symm
  have hsub_mul := negacyclicMul_sub_left hn a0 ap (negShift n hn p s)
  have hmod_shift := negShift_modQ hn Q p
    (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a0 s)) (polySmul Δ x0)) e0)
  funext k
  have hms_k := congrFun hmod_shift k
  have hsm_k := congrFun hsub_mul k
  have hrem :
      (polyAdd (polyAdd (polyNeg (negacyclicMul n hn ap (negShift n hn p s))) (polySmul Δ xp)) ep) k -
      negShift n hn p (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a0 s)) (polySmul Δ x0)) e0) k
      = (polyAdd (negacyclicMul n hn (polySub a0 ap) (negShift n hn p s))
          (polyAdd (polySmul Δ (polySub xp (negShift n hn p x0))) (polySub ep (negShift n hn p e0)))) k := by
    rw [negShift_add, negShift_add, negShift_neg, negShift_smul, hrot]
    simp only [polyAdd, polySub, polyNeg, polySmul] at hsm_k ⊢
    have hdist : Δ * xp k - Δ * negShift n hn p x0 k = Δ * (xp k - negShift n hn p x0 k) :=
      (Int.mul_sub Δ (xp k) (negShift n hn p x0 k)).symm
    omega
  simp only [polyModQ, polySub] at hms_k ⊢
  let X := (polyAdd (polyAdd (polyNeg (negacyclicMul n hn ap (negShift n hn p s))) (polySmul Δ xp)) ep) k
  let Y_mod := negShift n hn p (polyModQ Q (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a0 s)) (polySmul Δ x0)) e0)) k
  let Y := negShift n hn p (polyAdd (polyAdd (polyNeg (negacyclicMul n hn a0 s)) (polySmul Δ x0)) e0) k
  change (X % Q - Y_mod) % Q = _
  rw [Int.sub_emod (X % Q) Y_mod Q, Int.emod_emod_of_dvd X (Int.dvd_refl Q), hms_k, ← Int.sub_emod X Y Q, hrem]

/-! ## 3. Split-Key Wrap-Around Rounding: `r_Q = Δ - 1` Flip Floor vs `r_Q = 1` Exactness -/

/-- Nearest-integer scaling `⌊z / Δ⌉ = ⌊(z + Δ / 2) / Δ⌋` for even scaling factor `Δ ≥ 2`. -/
def roundDiv (Δ z : Int) : Int := (z + Δ / 2) / Δ

/-- **Negative Floor 2 (`unaligned_modulus_flips_wrapped_decrypt`):**
    When `Q ≡ Δ - 1 (mod Δ)` (`r_Q = Δ - 1`, i.e., `Q = q_floor * Δ + (Δ - 1)` for even `Δ ≥ 4`):
    1. Relative to floor shift `k * (Q / Δ)`: even at **zero LWE noise `e = 0`** and `1 ≤ k ≤ Δ / 2`,
       wrapping by `k * Q` shifts `roundDiv Δ` by `+k` ULPs (`≠ m + k * (Q / Δ)`).
    2. Relative to nearest-integer shift `k * ((Q + 1) / Δ)`: any valid negative LWE noise in
       `[-Δ / 2, -Δ / 2 + k)` (`k ≥ 1`) shifts `roundDiv Δ` by **`-1` ULP**! -/
theorem unaligned_modulus_flips_wrapped_decrypt
    (Δ Q m e k : Int)
    (hΔ_pos : 4 ≤ Δ)
    (hΔ_even : Δ % 2 = 0)
    (hrQ : Q % Δ = Δ - 1)
    (hk_pos : 1 ≤ k)
    (hk_hi : k ≤ Δ / 2)
    (he_lo : -(Δ / 2) ≤ e)
    (he_hi : e < -(Δ / 2) + k) :
    roundDiv Δ (Δ * m + 0 + k * Q) = m + k * (Q / Δ) + k ∧
    roundDiv Δ (Δ * m + 0 + k * Q) ≠ m + k * (Q / Δ) ∧
    roundDiv Δ (Δ * m + e + k * Q) = m + k * ((Q + 1) / Δ) - 1 := by
  have hΔ_ne : Δ ≠ 0 := by omega
  have hQ_decomp : Q = Δ * (Q / Δ) + (Δ - 1) := by
    have := Int.emod_def Q Δ
    omega
  have hQ1_div : (Q + 1) / Δ = Q / Δ + 1 := by
    have hQ1 : Q + 1 = (Q / Δ + 1) * Δ := by
      have hmul : Δ * (Q / Δ) + Δ = (Q / Δ + 1) * Δ := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm]
      omega
    rw [hQ1, Int.mul_ediv_cancel _ hΔ_ne]
  have hkQ_expand : k * Q = k * (Q / Δ) * Δ + k * Δ - k := by
    calc
      k * Q = k * (Δ * (Q / Δ) + (Δ - 1)) := by rw [← hQ_decomp]
      _ = k * (Δ * (Q / Δ)) + k * (Δ - 1) := Int.mul_add _ _ _
      _ = k * (Q / Δ) * Δ + (k * Δ - k * 1) := by
            rw [Int.mul_comm Δ (Q / Δ), Int.mul_assoc, Int.mul_sub]
      _ = k * (Q / Δ) * Δ + k * Δ - k := by omega
  have hzero_expand : Δ * m + 0 + k * Q + Δ / 2 = (Δ / 2 - k) + (m + k * (Q / Δ) + k) * Δ := by
    have h3 : (m + k * (Q / Δ) + k) * Δ = Δ * m + k * (Q / Δ) * Δ + k * Δ := by
      rw [Int.add_mul, Int.add_mul, Int.mul_comm m Δ]
    omega
  have hzero_rem : (Δ / 2 - k) / Δ = 0 := by
    apply Int.ediv_eq_zero_of_lt <;> omega
  constructor
  · unfold roundDiv
    rw [hzero_expand, Int.add_mul_ediv_right _ _ hΔ_ne, hzero_rem]
    omega
  constructor
  · unfold roundDiv
    rw [hzero_expand, Int.add_mul_ediv_right _ _ hΔ_ne, hzero_rem]
    omega
  · unfold roundDiv
    rw [hQ1_div]
    have hexpand : Δ * m + e + k * Q + Δ / 2 = (e - k + Δ / 2 + Δ) + (m + k * (Q / Δ + 1) - 1) * Δ := by
      have h3 : (m + k * (Q / Δ + 1) - 1) * Δ = Δ * m + k * (Q / Δ) * Δ + k * Δ - Δ := by
        calc
          (m + k * (Q / Δ + 1) - 1) * Δ
            = (m + (k * (Q / Δ) + k * 1) - 1) * Δ := by rw [Int.mul_add]
          _ = (m + (k * (Q / Δ) + k * 1)) * Δ - 1 * Δ := Int.sub_mul _ _ _
          _ = m * Δ + (k * (Q / Δ) + k * 1) * Δ - 1 * Δ := by rw [Int.add_mul]
          _ = m * Δ + (k * (Q / Δ) * Δ + k * 1 * Δ) - 1 * Δ := by rw [Int.add_mul]
          _ = Δ * m + k * (Q / Δ) * Δ + k * Δ - Δ := by
                rw [Int.mul_comm m Δ, Int.mul_one, Int.one_mul]
                omega
      omega
    rw [hexpand, Int.add_mul_ediv_right _ _ hΔ_ne]
    have hrem : (e - k + Δ / 2 + Δ) / Δ = 0 := by
      apply Int.ediv_eq_zero_of_lt <;> omega
    omega

private theorem q_stream_int_pow2_props :
    ∀ d : Fin 29, 1 ≤ d.val →
      (2 : Int) ≤ (2 : Int) ^ d.val ∧
      ((2 : Int) ^ d.val) % 2 = 0 ∧
      ((Int.ofNat Q_STREAM - 1) / ((2 : Int) ^ d.val)) * ((2 : Int) ^ d.val) + 1 = Int.ofNat Q_STREAM := by
  decide

private theorem q_stream_int_quot_dvd_ring :
    ∀ d r : Fin 29, d.val + r.val ≤ 28 →
      (((Int.ofNat Q_STREAM - 1) / ((2 : Int) ^ d.val)) / ((2 : Int) ^ r.val)) * ((2 : Int) ^ r.val)
      = (Int.ofNat Q_STREAM - 1) / ((2 : Int) ^ d.val) := by
  decide

/-- **Positive Theorem (`delta_aligned_rQ_eq_one_exact_split_decrypt`):**
    When `Q ≡ 1 (mod Δ)` (`r_Q = 1`), specifically for the `Δ`-aligned NTT prime
    `Q = Q_STREAM = 2^58 - 9 * 2^28 + 1` (`2^28 ∣ (Q_STREAM - 1)`) and `Δ = 2^d` with `1 ≤ d ≤ 28`,
    wrapping partial decryptions by `k · Q` shifts `⌊· / Δ⌉` by the exact integer multiple
    `k · (Q - 1) / Δ` with **zero fractional `r_Q / Δ` bias** for every `m, k, e` satisfying
    `-Δ / 2 ≤ e + k < Δ / 2`! -/
theorem delta_aligned_rQ_eq_one_exact_split_decrypt
    (d : Fin 29) (hd : 1 ≤ d.val)
    (m e k : Int)
    (he_lo : -(((2 : Int) ^ d.val) / 2) ≤ e + k)
    (he_hi : e + k < ((2 : Int) ^ d.val) / 2) :
    let Δ : Int := (2 : Int) ^ d.val
    let Q : Int := Int.ofNat Q_STREAM
    roundDiv Δ (Δ * m + e + k * Q) = m + k * ((Q - 1) / Δ) := by
  intro Δ Q
  rcases q_stream_int_pow2_props d hd with ⟨hΔ_pos, _hΔ_even, hQ_eq⟩
  have hΔ_ne : Δ ≠ 0 := by dsimp [Δ]; omega
  have hQ_decomp : Q = ((Q - 1) / Δ) * Δ + 1 := hQ_eq.symm
  unfold roundDiv
  have hexpand : Δ * m + e + k * Q + Δ / 2 = (e + k + Δ / 2) + (m + k * ((Q - 1) / Δ)) * Δ := by
    have hkQ : k * Q = k * (((Q - 1) / Δ) * Δ + 1) := congrArg (k * ·) hQ_decomp
    have hkQ2 : k * (((Q - 1) / Δ) * Δ + 1) = k * ((Q - 1) / Δ) * Δ + k := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have hmul : (m + k * ((Q - 1) / Δ)) * Δ = Δ * m + k * ((Q - 1) / Δ) * Δ := by
      rw [Int.add_mul, Int.mul_comm m Δ]
    omega
  rw [hexpand, Int.add_mul_ediv_right _ _ hΔ_ne]
  have hrem : (e + k + Δ / 2) / Δ = 0 := by
    apply Int.ediv_eq_zero_of_lt
    · dsimp [Δ] at *; omega
    · dsimp [Δ] at *; omega
  omega

/-- Ring-modulus corollary: when `d + r ≤ 28`, `(Q_STREAM - 1) / 2^d` is an exact multiple of `2^r`,
    so reducing `delta_aligned_rQ_eq_one_exact_split_decrypt` modulo `2^r` yields `m % 2^r` directly! -/
theorem delta_aligned_wrap_vanishes_mod_ring
    (d r : Fin 29) (hd : 1 ≤ d.val) (hdr : d.val + r.val ≤ 28)
    (m e k : Int)
    (he_lo : -(((2 : Int) ^ d.val) / 2) ≤ e + k)
    (he_hi : e + k < ((2 : Int) ^ d.val) / 2) :
    (roundDiv ((2 : Int) ^ d.val) (((2 : Int) ^ d.val) * m + e + k * Int.ofNat Q_STREAM)) % ((2 : Int) ^ r.val)
    = m % ((2 : Int) ^ r.val) := by
  rw [delta_aligned_rQ_eq_one_exact_split_decrypt d hd m e k he_lo he_hi]
  have hquot := (q_stream_int_quot_dvd_ring d r hdr).symm
  rw [hquot, ← Int.mul_assoc, Int.add_mul_emod_self_right]

/-- Finite integer sum `∑_{i=0}^{m-1} f(i)` for arbitrary `m`-party Lagrange / additive combinations. -/
def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => intSum k f + f k

/-- Arbitrary `m`-party Shamir Lagrange / additive modular combination
    `u = (∑_{i=0}^{m-1} λ_i · u_i) mod Q_STREAM ∈ [0, Q_STREAM)`,
    matching `enclave_quorum.rs::interpolate_at_zero` (`dot_column(lambda, ys)`). -/
def lagrangeModCombine (m : Nat) (lam u_share : Fin m → Int) : Int :=
  (intSum m (fun i => if hi : i < m then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0)) % Int.ofNat Q_STREAM

/-- Canonical modular decryption phase `(b_star - u) mod Q_STREAM ∈ [0, Q_STREAM)`,
    matching `sub_q(b_star, u)` in `stream_reinspire.rs` / `enclave_quorum.rs`. -/
def streamPhaseModQ (b_star u : Int) : Int :=
  (b_star - u) % Int.ofNat Q_STREAM

private theorem q_stream_int_scale_ring_bounds :
    ∀ d r : Fin 29, 1 ≤ d.val → d.val + r.val ≤ 28 →
      (2 : Int) ≤ (2 : Int) ^ d.val ∧
      (1 : Int) ≤ (2 : Int) ^ r.val ∧
      ((2 : Int) ^ d.val) * ((2 : Int) ^ r.val) ≤ (2 : Int) ^ 28 ∧
      (2 : Int) ^ 28 < Int.ofNat Q_STREAM := by
  decide

/-- **End-to-End `m`-Party Shamir/Additive Modular Wrap & Exact Split-Decrypt Theorem
    (`m_share_lagrange_wrap_le_one_exact_decrypt`):**
    For **any** party count `numParties : Nat`, **any** Lagrange/additive weights `lam : Fin numParties → Int`,
    and **any** shard unmask replies `u_share : Fin numParties → Int`, reducing
    `u = (∑_{i=0}^{numParties-1} λ_i · u_i) mod Q_STREAM ∈ [0, Q_STREAM)` before computing
    `phase = (b_star - u) mod Q_STREAM ∈ [0, Q_STREAM)` guarantees:
    1. `0 ≤ u < Q_STREAM` and `0 ≤ phase < Q_STREAM`,
    2. **At most `1` modular wrap (`k = 0 ∨ k = 1`)** — derived unconditionally from canonical
       plaintext `m_pt ∈ [0, 2^r)` (`d + r ≤ 28`) and bounded RLWE noise `|e| < Δ / 2 - 1`
       with **zero** wrap-count hypothesis `k` in the theorem signature!
    3. Exact `Δ`-aligned split decryption `(roundDiv Δ phase) % 2^r = m_pt` (and `= m_pt % 2^r`)! -/
theorem m_share_lagrange_wrap_le_one_exact_decrypt
    (d r : Fin 29) (hd : 1 ≤ d.val) (hdr : d.val + r.val ≤ 28)
    (numParties : Nat) (lam u_share : Fin numParties → Int)
    (b_star m_pt e : Int)
    (hm_pt : 0 ≤ m_pt ∧ m_pt < (2 : Int) ^ r.val)
    (hcipher :
      b_star % Int.ofNat Q_STREAM =
        (intSum numParties (fun i => if hi : i < numParties then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0) +
         ((2 : Int) ^ d.val) * m_pt + e) % Int.ofNat Q_STREAM)
    (he_abs : Int.ofNat e.natAbs < ((2 : Int) ^ d.val) / 2 - 1) :
    let Q := Int.ofNat Q_STREAM
    let Δ := (2 : Int) ^ d.val
    let M_ring := (2 : Int) ^ r.val
    let u := lagrangeModCombine numParties lam u_share
    let phase := streamPhaseModQ b_star u
    0 ≤ u ∧ u < Q ∧
    0 ≤ phase ∧ phase < Q ∧
    ∃ k : Int,
      (k = 0 ∨ k = 1) ∧
      phase = Δ * m_pt + e + k * Q ∧
      (roundDiv Δ phase) % M_ring = m_pt % M_ring ∧
      (roundDiv Δ phase) % M_ring = m_pt := by
  intro Q Δ M_ring u phase
  have hQ_pos : 0 < Q := by dsimp [Q]; decide
  rcases q_stream_int_scale_ring_bounds d r hd hdr with ⟨hΔ_ge2, _hM_ge1, hProd_le, h28_lt_Q⟩
  have hu_lo : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hu_hi : u < Q := Int.emod_lt_of_pos _ hQ_pos
  have hph_lo : 0 ≤ phase := Int.emod_nonneg _ (by omega)
  have hph_hi : phase < Q := Int.emod_lt_of_pos _ hQ_pos
  -- Step 1: Cancel the arbitrary `m`-term Lagrange sum `S` modulo `Q`:
  let S := intSum numParties (fun i => if hi : i < numParties then lam ⟨i, hi⟩ * u_share ⟨i, hi⟩ else 0)
  let v := Δ * m_pt + e
  have hphase_eq_vmod : phase = v % Q := by
    dsimp only [phase, streamPhaseModQ, u, lagrangeModCombine, S, v, Q, Δ]
    rw [Int.sub_emod b_star (S % Int.ofNat Q_STREAM) (Int.ofNat Q_STREAM),
        Int.emod_emod_of_dvd S (Int.dvd_refl (Int.ofNat Q_STREAM)),
        hcipher]
    have hsum_split : S + (((2 : Int) ^ d.val) * m_pt + e) = S + ((2 : Int) ^ d.val) * m_pt + e := by omega
    rw [← hsum_split, ← Int.sub_emod (S + (((2 : Int) ^ d.val) * m_pt + e)) S (Int.ofNat Q_STREAM)]
    have hcancel : S + (((2 : Int) ^ d.val) * m_pt + e) - S = ((2 : Int) ^ d.val) * m_pt + e := by omega
    rw [hcancel]
  -- Step 2: Bound `v = Δ * m_pt + e ∈ (-Q, Q)`:
  have hm_le : m_pt ≤ M_ring - 1 := by dsimp [M_ring]; omega
  have hΔm_lo : 0 ≤ Δ * m_pt := Int.mul_nonneg (by dsimp [Δ] at *; omega) hm_pt.1
  have hΔm_hi : Δ * m_pt ≤ Δ * M_ring - Δ := by
    have hmul : Δ * m_pt ≤ Δ * (M_ring - 1) :=
      Int.mul_le_mul_of_nonneg_left hm_le (by dsimp [Δ] at *; omega)
    have hsub : Δ * (M_ring - 1) = Δ * M_ring - Δ := by rw [Int.mul_sub, Int.mul_one]
    omega
  have hv_lo : -Q < v := by
    dsimp [v, Δ, M_ring, Q] at *
    omega
  have hv_hi : v < Q := by
    dsimp [v, Δ, M_ring, Q] at *
    omega
  -- Step 3: Derive `k ∈ {0, 1}` directly from the sign of `v = Δ * m_pt + e`:
  have hm_mod : m_pt % M_ring = m_pt := Int.emod_eq_of_lt hm_pt.1 hm_pt.2
  refine ⟨hu_lo, hu_hi, hph_lo, hph_hi, ?_⟩
  by_cases hv_nonneg : 0 ≤ v
  · refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      rw [hphase_eq_vmod, hv_mod]
      dsimp [v]; omega
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      have hph0 : phase = Δ * m_pt + e + 0 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph0]
      exact delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 0
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega)
    · have hv_mod : v % Q = v := Int.emod_eq_of_lt hv_nonneg hv_hi
      have hph0 : phase = Δ * m_pt + e + 0 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph0, delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 0
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega), hm_mod]
  · refine ⟨1, Or.inr rfl, ?_, ?_, ?_⟩
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]
        exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      rw [hphase_eq_vmod, hv_mod]
      dsimp [v]; omega
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]
        exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      have hph1 : phase = Δ * m_pt + e + 1 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph1]
      exact delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 1
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega)
    · have hvQ_lo : 0 ≤ v + Q := by omega
      have hvQ_hi : v + Q < Q := by omega
      have hv_mod : v % Q = v + Q := by
        rw [← Int.add_emod_right v Q]
        exact Int.emod_eq_of_lt hvQ_lo hvQ_hi
      have hph1 : phase = Δ * m_pt + e + 1 * Q := by rw [hphase_eq_vmod, hv_mod]; dsimp [v]; omega
      rw [hph1, delta_aligned_wrap_vanishes_mod_ring d r hd hdr m_pt e 1
        (by dsimp [Δ] at *; omega) (by dsimp [Δ] at *; omega), hm_mod]

/-- Concrete non-vacuity witness on `Everyday80` (`d = 20, r = 8, z_bits = 8`) with a `5`-party
    Lagrange combination whose unreduced integer sum exceeds `3 * Q_STREAM` and negative RLWE noise
    `e = -100` where the `k = 1` wrap branch actively fires yet recovers `m_pt = 0` exactly! -/
theorem m_share_lagrange_wrap_everyday80_witness :
    let d : Fin 29 := ⟨20, by decide⟩
    let r : Fin 29 := ⟨8, by decide⟩
    let lam : Fin 5 → Int := fun i => Int.ofNat (i.val + 2)
    let u_sh : Fin 5 → Int := fun _ => Int.ofNat (Q_STREAM - 7)
    let S := intSum 5 (fun i => if hi : i < 5 then lam ⟨i, hi⟩ * u_sh ⟨i, hi⟩ else 0)
    let m_pt : Int := 0
    let e : Int := -100
    let b_star : Int := (S + ((2 : Int) ^ d.val) * m_pt + e) % Int.ofNat Q_STREAM
    let u := lagrangeModCombine 5 lam u_sh
    let phase := streamPhaseModQ b_star u
    3 * Int.ofNat Q_STREAM < S ∧
    phase = e + 1 * Int.ofNat Q_STREAM ∧
    (roundDiv ((2 : Int) ^ d.val) phase) % ((2 : Int) ^ r.val) = m_pt := by
  decide

end Spec.StreamReinsPire
