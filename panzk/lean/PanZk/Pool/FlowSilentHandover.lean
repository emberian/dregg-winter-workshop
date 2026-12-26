-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowCurve
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.MultiVenueSuperposition
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Cyclotomic Galois Multi-Venue `FlowEpochKey` Expansion & Asynchronous Pre-`ROLL` Handover

Mechanization of zero-ceremony multi-venue key derivation and zero-downtime dynamic roster
handover over `R_q = ℤ_q[X]/(X^256 + 1)` (`Q0 * Q1` 122-bit 2-prime NTT CRT, matching
`panzk-zkvm`, `solana_squared::flow_handover`):

1. **Cyclotomic Galois Automorphisms (`galoisAutoInt`, `galoisAutoMod`, `galoisAutoCrt`)**:
   - Every odd exponent `k ∈ (ℤ/512ℤ)×` (in particular `k_v = 5^v mod 512`, order-128 injective
     subgroup derived deterministically from `venue_id`) induces `σ_k(f)(X) = f(X^k) mod (X^256 + 1)`
     as a signed monomial permutation of the 256 coefficients.
   - `automorphism_ring_hom`: `σ_k` respects sums and products of `R_{Q0} × R_{Q1}`, and `σ_{k⁻¹}`
     undoes it on canonical residues; `galoisAutoInt_add`, `galoisAutoInt_mul`, `galoisAutoInt_one`
     and `galoisAutoInt_inv` say so over `ℤ[X]/(X^256 + 1)`.
   - `venue_automorphisms_distinct`: the 128 venue exponents act differently, already on `X`.
   - `automorphism_preserves_norm_bound`: `σ_k` preserves both `ℓ_∞` shortness bounds
     (`IntNormLe B (σ_k e) ↔ IntNormLe B e`) and exact `ℓ_2^2` norm (`l2NormSqInt (σ_k e) = l2NormSqInt e`).
2. **Exact NTT Intertwining & Multi-Venue `FlowEpochKey` Derivation**:
   - `ntt256_eq_polyEval`: universal evaluation characterization of the 8-stage radix-2
     Cooley–Tukey negacyclic NTT `FlowCurve.ntt256` at roots `ψ^{2 · bitrev8(j) + 1}`.
   - `crtNtt256_galoisAuto` / `crtIntt256_galoisNtt`: `σ_k` in coefficient space equals the pure
     NTT slot permutation `galoisNttPerm k` (`π_k(j) = bitrev8((((2·bitrev8(j)+1)·k) % 512) / 2)`).
   - `venue_key_derivation_sound`: from ONE standing epoch dealing `(A, b = Aᵀ s + e_pk)`, every
     venue `v` locally derives `(A_v, b_v) = (σ_{k_v}(A), σ_{k_v}(b))` and each seat derives
     `s_{i,v} = σ_{k_v}(s_i)` with `0` extra dealing rounds, `0` L1 bytes, preserved shortness,
     Shamir equivariance (`galoisNtt_shamir_commutes`), and exact Hint-MLWE decryption.
3. **Asynchronous Pre-`ROLL` Delta Handover & Proactive Zero-Sum Share Refresh**:
   - `delta_handover_key_homomorphism`: across dynamic roster transitions `R_e → R_{e+1}`
     (`R_e = C ⊔ X`, `R_{e+1} = C ⊔ E`), continuing seats `C` carry their V3S-verified `b_c`
     forward with zero interaction, entering seats `E` post asynchronous V3S deals before `ROLL`,
     and exiting seats `X` subtract out (`b_{e+1} = b_e + ∑_{j ∈ E} b_j - ∑_{k ∈ X} b_k = Aᵀ s_{e+1} + e_{e+1}`).
   - `proactive_zero_sum_refresh_preserves_key`: adding any list of zero-constant degree-`d`
     refresh polynomials `Z_r(X)` (`Z_r(0) = 0`) preserves the aggregate secret `S(0)` and adds
     `∑_r Z_r(α)` to the share at `α`.
   - `zero_downtime_under_offline_continuing_seats`: with complete pre-ROLL delivery and
     first-slot quorum replies, a batch decodable under the target key clears at a
     volume-maximizing tick in that first slot, even with other continuing dealers offline.
   - `handover_2f_collusion_hiding_preserved`: a bijection on the dealers' coins preserves
     both the packets received by up to 2f new seats and their refreshed aggregate shares.
-/

namespace PanZk.Pool.FlowSilentHandover

open PanZk.Pool.FlowCurve
open PanZk.Pool.Pool5Spend (note5Commit)

set_option autoImplicit false

/-! ## 1. Finite Sums, Permutation Invariance & `(ℤ/512ℤ)×` Galois Exponents -/

/-- Sum of `Int` values over `Fin n`. -/
def sumFinInt (n : Nat) (f : Fin n → Int) : Int :=
  ((List.finRange n).map f).sum

/-- Sum of `Nat` values over `Fin n`. -/
def sumFinNat (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

private theorem perm_sum_int : ∀ {l1 l2 : List Int}, l1.Perm l2 → l1.sum = l2.sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp [perm_sum_int h]
  | _, _, .swap x y l => by simp only [List.sum_cons]; omega
  | _, _, .trans h1 h2 => (perm_sum_int h1).trans (perm_sum_int h2)

private theorem perm_sum_nat : ∀ {l1 l2 : List Nat}, l1.Perm l2 → l1.sum = l2.sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp [perm_sum_nat h]
  | _, _, .swap x y l => by simp only [List.sum_cons]; omega
  | _, _, .trans h1 h2 => (perm_sum_nat h1).trans (perm_sum_nat h2)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact h.1 ((hinj hfb) ▸ hb)

private theorem finRange_perm_of_bijection {n : Nat} (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) :
    ((List.finRange n).map p).Perm (List.finRange n) := by
  have hinj : Function.Injective p := fun a b hab => by
    have := congrArg q hab
    rw [hqp a, hqp b] at this
    exact this
  have hnd1 : ((List.finRange n).map p).Nodup :=
    nodup_map_inj hinj (List.nodup_finRange n)
  have hnd2 : (List.finRange n).Nodup := List.nodup_finRange n
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro x
  constructor
  · intro _; exact List.mem_finRange x
  · intro _
    exact List.mem_map.mpr ⟨q x, List.mem_finRange (q x), hpq x⟩

theorem sumFinInt_perm {n : Nat} (f : Fin n → Int) (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) :
    sumFinInt n (fun i => f (p i)) = sumFinInt n f := by
  unfold sumFinInt
  have hcomp : (List.finRange n).map (fun i => f (p i)) = ((List.finRange n).map p).map f := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact perm_sum_int ((finRange_perm_of_bijection p q hpq hqp).map f)

theorem sumFinNat_perm {n : Nat} (f : Fin n → Nat) (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) :
    sumFinNat n (fun i => f (p i)) = sumFinNat n f := by
  unfold sumFinNat
  have hcomp : (List.finRange n).map (fun i => f (p i)) = ((List.finRange n).map p).map f := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact perm_sum_nat ((finRange_perm_of_bijection p q hpq hqp).map f)

private theorem sum_map_int_mul_left {α : Type} (c : Int) : ∀ (l : List α) (f : α → Int),
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum
  | [], _ => by simp
  | x :: xs, f => by
    simp only [List.map_cons, List.sum_cons, Int.mul_add, sum_map_int_mul_left c xs f]

private theorem sum_map_int_congr {α : Type} : ∀ {l : List α} {f g : α → Int},
    (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self, sum_map_int_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem sum_map_nat_mod_congr {α : Type} (q : Nat) : ∀ {l : List α} {f g : α → Nat},
    (∀ x ∈ l, f x % q = g x % q) → (l.map f).sum % q = (l.map g).sum % q
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod (f x), h x List.mem_cons_self,
        sum_map_nat_mod_congr q (fun y hy => h y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]

private theorem mod_512_mod_2 (x : Nat) : x % 512 % 2 = x % 2 := by omega
private theorem mod_512_mod_256 (x : Nat) : x % 512 % 256 = x % 256 := by omega
private theorem add_mul_mod_right (a b c q : Nat) :
    (a + b * (c % q)) % q = (a + b * c) % q := by
  rw [Nat.add_mod a, Nat.mul_mod_mod, ← Nat.add_mod]

/-- Modular inverse in `(ℤ/512ℤ)×` (`k^{127} mod 512` since `exp((ℤ/512ℤ)×) = 128`). -/
def galoisInv512 (k : Nat) : Nat :=
  powModFuel 8 (k % 512) 127 512

private theorem galoisInv512_odd256 :
    (List.range 256).all (fun m =>
      let r := 2 * m + 1
      ((r * galoisInv512 r) % 512 == 1) && (galoisInv512 (galoisInv512 r) == r)) = true := by
  decide +kernel

theorem galoisInv512_mod_left (k : Nat) : galoisInv512 (k % 512) = galoisInv512 k := by
  unfold galoisInv512
  rw [Nat.mod_mod]

theorem galoisInv512_spec (k : Nat) (hodd : k % 2 = 1) :
    (k * galoisInv512 k) % 512 = 1 := by
  have hmod : (k * galoisInv512 k) % 512 = ((k % 512) * galoisInv512 (k % 512)) % 512 := by
    rw [galoisInv512_mod_left, Nat.mod_mul_mod]
  rw [hmod]
  let r := k % 512
  have hr_lt : r < 512 := Nat.mod_lt k (by decide)
  have hr_odd : r % 2 = 1 := by
    dsimp only [r]; rw [mod_512_mod_2]; exact hodd
  let m := r / 2
  have hm_lt : m < 256 := by omega
  have hr_eq : r = 2 * m + 1 := by omega
  have hall := List.all_eq_true.mp galoisInv512_odd256 m (List.mem_range.mpr hm_lt)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  change (r * galoisInv512 r) % 512 = 1
  rw [hr_eq]
  exact hall.1

theorem galoisInv512_odd (k : Nat) (hodd : k % 2 = 1) :
    galoisInv512 k % 2 = 1 := by
  have h1 := galoisInv512_spec k hodd
  have h2 : (k * galoisInv512 k) % 2 = 1 := by
    have := congrArg (· % 2) h1
    rw [mod_512_mod_2] at this
    exact this
  rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod] at h2
  exact h2

theorem galoisInv512_invol (k : Nat) (hodd : k % 2 = 1) :
    galoisInv512 (galoisInv512 k) = k % 512 := by
  rw [← galoisInv512_mod_left k]
  let r := k % 512
  have hr_lt : r < 512 := Nat.mod_lt k (by decide)
  have hr_odd : r % 2 = 1 := by
    dsimp only [r]; rw [mod_512_mod_2]; exact hodd
  let m := r / 2
  have hm_lt : m < 256 := by omega
  have hr_eq : r = 2 * m + 1 := by omega
  have hall := List.all_eq_true.mp galoisInv512_odd256 m (List.mem_range.mpr hm_lt)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  change galoisInv512 (galoisInv512 r) = r
  rw [hr_eq]
  exact hall.2

/-- Deterministic order-128 cyclotomic venue exponent `k_v = 5^(v % 128) mod 512`. -/
def venueGaloisExp (v : Nat) : Nat :=
  powModFuel 8 5 (v % 128) 512

/-- Discrete-log search inverse for `5^v mod 512` over `v < 128` (proves injectivity in 128 steps). -/
def venueGaloisLog5 (x : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | n + 1 => if venueGaloisExp n == x then n else go n
  go 128

private theorem venueGaloisExp_table_valid :
    (List.range 128).all (fun v =>
      let e := venueGaloisExp v
      (e % 2 == 1) && (e < 512) && (venueGaloisLog5 e == v)) = true := by
  decide +kernel

theorem venueGaloisExp_odd (v : Nat) : venueGaloisExp v % 2 = 1 := by
  have hm : v % 128 < 128 := Nat.mod_lt v (by decide)
  have h := List.all_eq_true.mp venueGaloisExp_table_valid (v % 128) (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hmod : venueGaloisExp (v % 128) = venueGaloisExp v := by
    unfold venueGaloisExp; rw [Nat.mod_mod]
  rw [← hmod]
  exact h.1.1

theorem venueGaloisExp_lt (v : Nat) : venueGaloisExp v < 512 := by
  have hm : v % 128 < 128 := Nat.mod_lt v (by decide)
  have h := List.all_eq_true.mp venueGaloisExp_table_valid (v % 128) (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hmod : venueGaloisExp (v % 128) = venueGaloisExp v := by
    unfold venueGaloisExp; rw [Nat.mod_mod]
  rw [← hmod]
  exact h.1.2

theorem venueGaloisExp_mul_inv (v : Nat) :
    (venueGaloisExp v * galoisInv512 (venueGaloisExp v)) % 512 = 1 :=
  galoisInv512_spec _ (venueGaloisExp_odd v)

/-- The 128 venue exponents `5^0, 5^1, …, 5^127 mod 512` are pairwise distinct. -/
theorem venueGaloisExp_inj_128 (v1 v2 : Fin 128)
    (heq : venueGaloisExp v1.val = venueGaloisExp v2.val) : v1 = v2 := by
  have h1 := List.all_eq_true.mp venueGaloisExp_table_valid v1.val (List.mem_range.mpr v1.isLt)
  have h2 := List.all_eq_true.mp venueGaloisExp_table_valid v2.val (List.mem_range.mpr v2.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  apply Fin.ext
  rw [← h1.2, heq, h2.2]

/-! ## 2. Exact Negacyclic Ring `ℤ[X]/(X^256 + 1)`, Automorphism `σ_k` & Isometry -/

/-- Signed monomial index pull-back `(i · k⁻¹) mod 256`. -/
def galoisIdx (kInv : Nat) (i : Fin 256) : Fin 256 :=
  ⟨(i.val * kInv) % 256, Nat.mod_lt _ (by decide)⟩

/-- Signed monomial negation sign `(-1)^{⌊((i · k⁻¹) mod 512) / 256⌋}`. -/
def galoisSign (kInv i : Nat) : Int :=
  if (i * kInv) % 512 < 256 then 1 else -1

/-- Cyclotomic Galois automorphism `σ_k(f)(X) = f(X^k) mod (X^256 + 1)` over `ℤ[X]/(X^256 + 1)`. -/
def galoisAutoInt (k : Nat) (f : Fin 256 → Int) : Fin 256 → Int :=
  let kInv := galoisInv512 k
  fun i => galoisSign kInv i.val * f (galoisIdx kInv i)

def polyAddInt (a b : Fin 256 → Int) : Fin 256 → Int := fun i => a i + b i
def polyOneInt : Fin 256 → Int := fun i => if i.val = 0 then 1 else 0

/-- Exact negacyclic product `(a ⋆ b)(X) = a(X) · b(X) mod (X^256 + 1)` over `ℤ`. -/
def negacyclicMulInt (a b : Fin 256 → Int) : Fin 256 → Int :=
  fun i =>
    sumFinInt 256 fun u =>
      let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
      let sgn : Int := if u.val ≤ i.val then 1 else -1
      sgn * (a u * b v)

/-- Exact squared Euclidean norm `‖e‖_2^2 = ∑_{i=0}^{255} e[i]^2`. -/
def l2NormSqInt (e : Fin 256 → Int) : Int :=
  sumFinInt 256 fun i => e i * e i

private theorem galoisIdx_mul_inv (k : Nat) (hodd : k % 2 = 1) (i : Fin 256) :
    galoisIdx k (galoisIdx (galoisInv512 k) i) = i ∧
    galoisIdx (galoisInv512 k) (galoisIdx k i) = i := by
  have h512 : (k * galoisInv512 k) % 512 = 1 := galoisInv512_spec k hodd
  have h256 : (k * galoisInv512 k) % 256 = 1 := by
    have := congrArg (· % 256) h512
    rw [mod_512_mod_256] at this
    exact this
  constructor <;> apply Fin.ext <;> unfold galoisIdx <;> dsimp only
  · rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (galoisInv512 k) k,
        Nat.mul_mod i.val, h256, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  · rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod i.val, h256,
        Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

private theorem galoisSign_inv_eq (k : Nat) (hodd : k % 2 = 1) (j : Fin 256) :
    let kInv := galoisInv512 k
    let i := galoisIdx k j
    ((i.val * kInv) % 512 < 256 ↔ (j.val * k) % 512 < 256) := by
  intro kInv i
  have hspec : (k * kInv) % 512 = 1 := galoisInv512_spec k hodd
  have hoddInv : kInv % 2 = 1 := galoisInv512_odd k hodd
  have hi_def : i.val = (j.val * k) % 256 := rfl
  let q := (j.val * k) / 256
  have hdecomp : j.val * k = 256 * q + i.val := (Nat.div_add_mod (j.val * k) 256).symm
  have hcong : (j.val * k * kInv) % 512 = j.val := by
    rw [Nat.mul_assoc, Nat.mul_mod j.val, hspec, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : j.val < 512)]
  have h256_kInv : (256 * kInv) % 512 = 256 := by
    have hk2 : kInv = 2 * (kInv / 2) + 1 := by omega
    rw [hk2, Nat.mul_add, Nat.mul_one]
    have hmul : 256 * (2 * (kInv / 2)) = 512 * (kInv / 2) := by omega
    rw [hmul, Nat.mul_add_mod]
  have h256q : (256 * q * kInv) % 512 = (256 * (q % 2)) % 512 := by
    have h1 : 256 * q * kInv = q * (256 * kInv) := by
      rw [Nat.mul_comm 256 q, Nat.mul_assoc]
    have hrew : q * 256 = 512 * (q / 2) + 256 * (q % 2) := by omega
    rw [h1, Nat.mul_mod q (256 * kInv) 512, h256_kInv, Nat.mod_mul_mod, hrew, Nat.mul_add_mod]
  have hsum : (256 * (q % 2) + (i.val * kInv) % 512) % 512 = j.val := by
    have hsplit : j.val * k * kInv = 256 * q * kInv + i.val * kInv := by
      rw [hdecomp, Nat.add_mul]
    rw [hsplit, Nat.add_mod, h256q, Nat.mod_add_mod] at hcong
    exact hcong
  have hjk_mod : (j.val * k) % 512 = 256 * (q % 2) + i.val := by
    have hrew : j.val * k = 512 * (q / 2) + (256 * (q % 2) + i.val) := by omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hik_lt : (i.val * kInv) % 512 < 512 := Nat.mod_lt _ (by decide)
  have hj_lt : j.val < 256 := j.isLt
  have hi_lt : i.val < 256 := i.isLt
  have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hq2 with h0 | h1
  · rw [h0] at hsum hjk_mod
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mod_mod] at hsum hjk_mod
    rw [hsum, hjk_mod]
    constructor <;> intro _ <;> omega
  · rw [h1] at hsum hjk_mod
    simp only [Nat.mul_one] at hsum hjk_mod
    rw [hjk_mod]
    have hge : 256 ≤ (i.val * kInv) % 512 := by
      by_cases hlt : 256 ≤ (i.val * kInv) % 512
      · exact hlt
      · have hsmall : 256 + (i.val * kInv) % 512 < 512 := by omega
        rw [Nat.mod_eq_of_lt hsmall] at hsum
        omega
    constructor <;> intro h <;> omega

/-- Sanity check: `σ_k(X^j) = (-1)^{⌊((j·k) mod 512)/256⌋} · X^{(j·k) mod 256}`. -/
theorem galoisAutoInt_monomial (k : Nat) (hodd : k % 2 = 1) (j : Fin 256) :
    let mono : Fin 256 → Int := fun u => if u = j then 1 else 0
    galoisAutoInt k mono = fun i =>
      if i = galoisIdx k j then (if (j.val * k) % 512 < 256 then 1 else -1) else 0 := by
  intro mono
  funext i
  unfold galoisAutoInt galoisSign
  dsimp only [mono]
  have hbij := galoisIdx_mul_inv k hodd
  by_cases h : i = galoisIdx k j
  · subst h
    rw [(hbij j).2]
    simp only [ite_true, Int.mul_one]
    have hs := galoisSign_inv_eq k hodd j
    by_cases hlt : (j.val * k) % 512 < 256
    · simp [hlt, hs.mpr hlt]
    · have hlt' : ¬ (((galoisIdx k j).val * galoisInv512 k) % 512 < 256) := fun hc => hlt (hs.mp hc)
      simp [hlt, hlt']
  · have hne : galoisIdx (galoisInv512 k) i ≠ j := by
      intro heq
      apply h
      rw [← heq, (hbij i).1]
    simp [h, hne]

theorem galoisAutoInt_add (k : Nat) (a b : Fin 256 → Int) :
    galoisAutoInt k (polyAddInt a b) = polyAddInt (galoisAutoInt k a) (galoisAutoInt k b) := by
  funext i
  unfold galoisAutoInt polyAddInt
  exact Int.mul_add _ _ _

theorem galoisAutoInt_one (k : Nat) (hodd : k % 2 = 1) :
    galoisAutoInt k polyOneInt = polyOneInt := by
  funext i
  unfold galoisAutoInt galoisSign polyOneInt galoisIdx
  dsimp only
  have hbij := galoisIdx_mul_inv k hodd
  by_cases hi : i.val = 0
  · simp [hi]
  · have hnz : (i.val * galoisInv512 k) % 256 ≠ 0 := by
      intro hz
      have h0 : galoisIdx (galoisInv512 k) i = ⟨0, by decide⟩ := Fin.ext hz
      have := congrArg (galoisIdx k) h0
      rw [(hbij i).1] at this
      have : i.val = 0 := by simpa [galoisIdx] using congrArg Fin.val this
      exact hi this
    simp [hi, hnz]

private theorem galoisSign_mul_pair_identity (kInv : Nat) (hodd : kInv % 2 = 1)
    (i u : Fin 256) :
    let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
    let j : Fin 256 := galoisIdx kInv i
    let u' : Fin 256 := galoisIdx kInv u
    let v' : Fin 256 := galoisIdx kInv v
    v'.val = (j.val + 256 - u'.val) % 256 ∧
    (if u.val ≤ i.val then (1 : Int) else -1) * galoisSign kInv u.val * galoisSign kInv v.val =
      galoisSign kInv i.val * (if u'.val ≤ j.val then (1 : Int) else -1) := by
  intro v j u' v'
  have huv_eq : u.val + v.val = i.val + if u.val ≤ i.val then 0 else 256 := by
    dsimp only [v]
    split <;> omega
  have hv'_eq : v'.val = (j.val + 256 - u'.val) % 256 := by
    have hmod256 : (u'.val + v'.val) % 256 = j.val := by
      dsimp only [u', v', j, galoisIdx]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_mul, huv_eq]
      split
      · simp [Nat.add_zero]
      · rw [Nat.add_mul, Nat.add_mul_mod_self_left]
    have hu'lt : u'.val < 256 := u'.isLt
    have hv'lt : v'.val < 256 := v'.isLt
    have hjlt : j.val < 256 := j.isLt
    by_cases hle : u'.val ≤ j.val
    · have : v'.val = j.val - u'.val := by omega
      omega
    · have : v'.val = j.val + 256 - u'.val := by omega
      omega
  refine ⟨hv'_eq, ?_⟩
  have hu'v'_eq : u'.val + v'.val = j.val + if u'.val ≤ j.val then 0 else 256 := by
    rw [hv'_eq]
    have hu'lt : u'.val < 256 := u'.isLt
    have hjlt : j.val < 256 := j.isLt
    split <;> omega
  -- Compare bit 8 (multiples of 256 mod 512) of (u + v) * kInv = (i + 256 * [u > i]) * kInv
  have h256k : (256 * kInv) % 512 = 256 := by
    have hk : kInv = 2 * (kInv / 2) + 1 := by omega
    rw [hk, Nat.mul_add, Nat.mul_one]
    have hmul : 256 * (2 * (kInv / 2)) = 512 * (kInv / 2) := by omega
    rw [hmul, Nat.mul_add_mod]
  let bu := if (u.val * kInv) % 512 < 256 then 0 else 1
  let bv := if (v.val * kInv) % 512 < 256 then 0 else 1
  let bi := if (i.val * kInv) % 512 < 256 then 0 else 1
  have hu_mod : (u.val * kInv) % 512 = 256 * bu + u'.val := by
    dsimp only [bu, u', galoisIdx]
    have hlt := Nat.mod_lt (u.val * kInv) (by decide : 0 < 512)
    have hm : ((u.val * kInv) % 512) % 256 = (u.val * kInv) % 256 := mod_512_mod_256 _
    rw [← hm]; split <;> omega
  have hv_mod : (v.val * kInv) % 512 = 256 * bv + v'.val := by
    dsimp only [bv, v', galoisIdx]
    have hlt := Nat.mod_lt (v.val * kInv) (by decide : 0 < 512)
    have hm : ((v.val * kInv) % 512) % 256 = (v.val * kInv) % 256 := mod_512_mod_256 _
    rw [← hm]; split <;> omega
  have hi_mod : (i.val * kInv) % 512 = 256 * bi + j.val := by
    dsimp only [bi, j, galoisIdx]
    have hlt := Nat.mod_lt (i.val * kInv) (by decide : 0 < 512)
    have hm : ((i.val * kInv) % 512) % 256 = (i.val * kInv) % 256 := mod_512_mod_256 _
    rw [← hm]; split <;> omega
  have h512_eq : ((u.val * kInv) % 512 + (v.val * kInv) % 512) % 512 =
      ((i.val * kInv) % 512 + (if u.val ≤ i.val then 0 else 256)) % 512 := by
    rw [← Nat.add_mod, ← Nat.add_mul, huv_eq]
    split
    · simp [Nat.add_zero]
    · rw [Nat.add_mul, Nat.add_mod, h256k, Nat.mod_add_mod]
  rw [hu_mod, hv_mod, hi_mod] at h512_eq
  have hparity : (bu + bv + (if u'.val ≤ j.val then 0 else 1)) % 2 =
      (bi + (if u.val ≤ i.val then 0 else 1)) % 2 := by
    have h1 : 256 * bu + u'.val + (256 * bv + v'.val) =
        256 * (bu + bv + if u'.val ≤ j.val then 0 else 1) + j.val := by
      by_cases h : u'.val ≤ j.val
      · simp only [h, ite_true] at hu'v'_eq ⊢; omega
      · simp only [h, ite_false] at hu'v'_eq ⊢; omega
    have h2 : 256 * bi + j.val + (if u.val ≤ i.val then 0 else 256) =
        256 * (bi + if u.val ≤ i.val then 0 else 1) + j.val := by
      split <;> omega
    rw [h1, h2] at h512_eq
    have hj_lt : j.val < 256 := j.isLt
    have hstep : ∀ x : Nat, (256 * x + j.val) % 512 = 256 * (x % 2) + j.val := by
      intro x
      have hx : 256 * x + j.val = 512 * (x / 2) + (256 * (x % 2) + j.val) := by omega
      rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hstep, hstep] at h512_eq
    omega
  unfold galoisSign
  dsimp only [bu, bv, bi] at hparity
  by_cases h1 : u.val ≤ i.val <;>
  by_cases h2 : (u.val * kInv) % 512 < 256 <;>
  by_cases h3 : (v.val * kInv) % 512 < 256 <;>
  by_cases h4 : (i.val * kInv) % 512 < 256 <;>
  by_cases h5 : u'.val ≤ j.val <;>
  simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at hparity ⊢ <;>
  omega

private theorem int_mul_rearr5 (s0 s1 s2 a b : Int) :
    s0 * s1 * s2 * (a * b) = s0 * (s1 * a * (s2 * b)) := by
  rw [Int.mul_assoc s0, Int.mul_assoc s0, Int.mul_assoc s1, ← Int.mul_assoc s2 a b,
      Int.mul_comm s2 a, Int.mul_assoc a s2 b, ← Int.mul_assoc s1 a (s2 * b)]

theorem galoisAutoInt_mul (k : Nat) (hodd : k % 2 = 1) (a b : Fin 256 → Int) :
    galoisAutoInt k (negacyclicMulInt a b) =
      negacyclicMulInt (galoisAutoInt k a) (galoisAutoInt k b) := by
  funext i
  let kInv := galoisInv512 k
  have hoddInv : kInv % 2 = 1 := galoisInv512_odd k hodd
  have hbij := galoisIdx_mul_inv k hodd
  unfold galoisAutoInt negacyclicMulInt
  dsimp only [sumFinInt]
  rw [sum_map_int_mul_left]
  -- Reindex RHS via u ↦ galoisIdx kInv u (bijection on Fin 256)
  have hperm := sumFinInt_perm
    (fun u' : Fin 256 =>
      galoisSign kInv i.val *
        ((if u'.val ≤ (galoisIdx kInv i).val then (1 : Int) else -1) *
         (a u' * b ⟨((galoisIdx kInv i).val + 256 - u'.val) % 256, Nat.mod_lt _ (by decide)⟩)))
    (galoisIdx kInv) (galoisIdx k) (fun x => (hbij x).2) (fun x => (hbij x).1)
  change sumFinInt 256 (fun u' : Fin 256 =>
      galoisSign kInv i.val *
        ((if u'.val ≤ (galoisIdx kInv i).val then (1 : Int) else -1) *
         (a u' * b ⟨((galoisIdx kInv i).val + 256 - u'.val) % 256, Nat.mod_lt _ (by decide)⟩))) = _
  rw [← hperm]
  unfold sumFinInt
  apply sum_map_int_congr
  intro u _
  obtain ⟨hv', hsgn⟩ := galoisSign_mul_pair_identity kInv hoddInv i u
  have hv_fin : galoisIdx kInv ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩ =
      ⟨((galoisIdx kInv i).val + 256 - (galoisIdx kInv u).val) % 256, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext hv'
  change galoisSign kInv i.val *
      ((if (galoisIdx kInv u).val ≤ (galoisIdx kInv i).val then (1 : Int) else -1) *
       (a (galoisIdx kInv u) *
        b ⟨((galoisIdx kInv i).val + 256 - (galoisIdx kInv u).val) % 256, Nat.mod_lt _ (by decide)⟩)) =
    (if u.val ≤ i.val then (1 : Int) else -1) *
      (galoisSign kInv u.val * a (galoisIdx kInv u) *
       (galoisSign kInv ((i.val + 256 - u.val) % 256) *
        b (galoisIdx kInv ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩)))
  rw [hv_fin, ← Int.mul_assoc (galoisSign kInv i.val), ← hsgn]
  exact int_mul_rearr5 _ _ _ _ _

/-- Two-sided bijectivity of `σ_k`: `σ_{k⁻¹}(σ_k(f)) = f` and `σ_k(σ_{k⁻¹}(f)) = f`. -/
theorem galoisAutoInt_inv (k : Nat) (hodd : k % 2 = 1) (f : Fin 256 → Int) :
    galoisAutoInt (galoisInv512 k) (galoisAutoInt k f) = f ∧
    galoisAutoInt k (galoisAutoInt (galoisInv512 k) f) = f := by
  have hoddInv : galoisInv512 k % 2 = 1 := galoisInv512_odd k hodd
  have hinvol : galoisInv512 (galoisInv512 k) = k % 512 := galoisInv512_invol k hodd
  have hbij := galoisIdx_mul_inv k hodd
  have hstep : ∀ (a : Nat), a % 2 = 1 → ∀ g : Fin 256 → Int,
      galoisAutoInt (galoisInv512 a) (galoisAutoInt a g) = g := by
    intro a ha g
    funext i
    unfold galoisAutoInt galoisSign
    rw [galoisInv512_invol a ha]
    have haIdx : galoisIdx (a % 512) i = galoisIdx a i := by
      apply Fin.ext; unfold galoisIdx; dsimp only
      rw [Nat.mul_mod i.val (a % 512), mod_512_mod_256, ← Nat.mul_mod]
    have haSign : (i.val * (a % 512)) % 512 = (i.val * a) % 512 := by
      rw [Nat.mul_mod_mod]
    rw [haIdx, haSign, (galoisIdx_mul_inv a ha i).2]
    have hiff := galoisSign_inv_eq a ha i
    by_cases hlt : (i.val * a) % 512 < 256
    · simp [hlt, hiff.mpr hlt]
    · have hlt' : ¬ (((galoisIdx a i).val * galoisInv512 a) % 512 < 256) := fun hc => hlt (hiff.mp hc)
      simp [hlt, hlt']
  refine ⟨hstep k hodd f, ?_⟩
  have h2 := hstep (galoisInv512 k) hoddInv f
  rw [hinvol] at h2
  have hmod : galoisAutoInt (k % 512) = galoisAutoInt k := by
    funext g i; unfold galoisAutoInt; rw [galoisInv512_mod_left]
  rw [hmod] at h2
  exact h2

/-- **Norm-Bound & Euclidean Isometry Preservation (`automorphism_preserves_norm_bound`)**:
    For every odd `k ∈ (ℤ/512ℤ)×` and polynomial `e : Fin 256 → Int`:
    1. `IntNormLe B (σ_k e) ↔ IntNormLe B e` (exact `ℓ_∞` shortness bound preservation).
    2. `l2NormSqInt (σ_k e) = l2NormSqInt e` (exact `ℓ_2^2` norm isometry). -/
theorem automorphism_preserves_norm_bound (k : Nat) (hodd : k % 2 = 1)
    (B : Nat) (e : Fin 256 → Int) :
    (IntNormLe B (galoisAutoInt k e) ↔ IntNormLe B e) ∧
    l2NormSqInt (galoisAutoInt k e) = l2NormSqInt e := by
  have hbij := galoisIdx_mul_inv k hodd
  have habs : ∀ i : Fin 256,
      (galoisAutoInt k e i).natAbs = (e (galoisIdx (galoisInv512 k) i)).natAbs := by
    intro i
    unfold galoisAutoInt galoisSign
    split <;> simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h i
    have h1 := h (galoisIdx k i)
    rw [habs, (hbij i).2] at h1
    exact h1
  · intro h i
    rw [habs]
    exact h (galoisIdx (galoisInv512 k) i)
  · unfold l2NormSqInt
    have hsq : (fun i : Fin 256 => galoisAutoInt k e i * galoisAutoInt k e i) =
        (fun i : Fin 256 => e (galoisIdx (galoisInv512 k) i) * e (galoisIdx (galoisInv512 k) i)) := by
      funext i
      unfold galoisAutoInt galoisSign
      split
      · simp
      · simp [Int.neg_mul_neg]
    rw [hsq]
    exact sumFinInt_perm (fun j => e j * e j) (galoisIdx (galoisInv512 k)) (galoisIdx k)
      (fun x => (hbij x).2) (fun x => (hbij x).1)

/-! ## 3. Modular & Two-Prime CRT Automorphism, NTT Evaluation & Exact Intertwining -/

/-- Cyclotomic automorphism `σ_k` modulo `q` in coefficient representation. -/
def galoisAutoMod (q k : Nat) (a : Fin 256 → Nat) : Fin 256 → Nat :=
  let kInv := galoisInv512 k
  fun i =>
    let v := a (galoisIdx kInv i) % q
    if (i.val * kInv) % 512 < 256 then v else (q - v) % q

/-- Cyclotomic automorphism `σ_k` over `R_{Q0} × R_{Q1}` in coefficient representation. -/
def galoisAutoCrt (k : Nat) (p : CrtPoly) : CrtPoly :=
  fun i => (galoisAutoMod q0 k (fun u => (p u).1) i, galoisAutoMod q1 k (fun u => (p u).2) i)

/-- Exact negacyclic product modulo `q` in coefficient domain. -/
def negacyclicMulMod (q : Nat) (a b : Fin 256 → Nat) : Fin 256 → Nat :=
  fun i =>
    (sumFinNat 256 fun u =>
      let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
      let p := (a u * b v) % q
      if u.val ≤ i.val then p else (q - p) % q) % q

/-- Exact negacyclic product over `R_{Q0} × R_{Q1}` in coefficient domain. -/
def negacyclicMulCrt (a b : CrtPoly) : CrtPoly :=
  fun i =>
    (negacyclicMulMod q0 (fun u => (a u).1) (fun u => (b u).1) i,
     negacyclicMulMod q1 (fun u => (a u).2) (fun u => (b u).2) i)

private theorem int_neg_emod_toNat {q : Nat} (hq : 0 < q) (x : Int) :
    ((-x) % (q : Int)).toNat = (q - (x % (q : Int)).toNat) % q := by
  have hqI : (0 : Int) < (q : Int) := by omega
  have hr_nn : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have hr_lt : x % (q : Int) < (q : Int) := Int.emod_lt_of_pos x hqI
  have hnr_nn : 0 ≤ (-x) % (q : Int) := Int.emod_nonneg (-x) (by omega)
  have hnr_lt : (-x) % (q : Int) < (q : Int) := Int.emod_lt_of_pos (-x) hqI
  have hsum : (x % (q : Int) + (-x) % (q : Int)) % (q : Int) = 0 := by
    have h0 : x + -x = 0 := by omega
    rw [← Int.add_emod, h0, Int.zero_emod]
  by_cases h0 : x % (q : Int) = 0
  · rw [h0, Int.zero_add, Int.emod_eq_of_lt hnr_nn hnr_lt] at hsum
    rw [h0, hsum]
    simp
  · have hpos : 0 < x % (q : Int) := by omega
    have hsum_eq : x % (q : Int) + (-x) % (q : Int) = (q : Int) := by
      by_cases hlt : x % (q : Int) + (-x) % (q : Int) < (q : Int)
      · rw [Int.emod_eq_of_lt (by omega) hlt] at hsum; omega
      · have hge : (q : Int) ≤ x % (q : Int) + (-x) % (q : Int) := by omega
        have hsub : (x % (q : Int) + (-x) % (q : Int) - (q : Int)) % (q : Int) = 0 := by
          rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
          exact hsum
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub
        omega
    have hto : (q - (x % (q : Int)).toNat) < q := by omega
    rw [Nat.mod_eq_of_lt hto]
    omega

/-- Encoding a signed polynomial commutes with `σ_k`: `encodeIntPoly (σ_k e) = σ_k (encodeIntPoly e)`. -/
theorem encodeIntPoly_galoisAuto (k : Nat) (e : Fin 256 → Int) :
    encodeIntPoly (galoisAutoInt k e) = galoisAutoCrt k (encodeIntPoly e) := by
  funext i
  unfold encodeIntPoly galoisAutoInt galoisSign galoisAutoCrt galoisAutoMod
  dsimp only
  have hq0 : 0 < q0 := by unfold q0; omega
  have hq1 : 0 < q1 := by unfold q1; omega
  split
  · apply Prod.ext <;> dsimp only
    · rw [Int.one_mul, Nat.mod_eq_of_lt]
      have hlt : e (galoisIdx (galoisInv512 k) i) % (q0 : Int) < (q0 : Int) :=
        Int.emod_lt_of_pos _ (by omega)
      omega
    · rw [Int.one_mul, Nat.mod_eq_of_lt]
      have hlt : e (galoisIdx (galoisInv512 k) i) % (q1 : Int) < (q1 : Int) :=
        Int.emod_lt_of_pos _ (by omega)
      omega
  · apply Prod.ext <;> dsimp only
    · have hlt : (e (galoisIdx (galoisInv512 k) i) % (q0 : Int)).toNat < q0 := by
        have := Int.emod_lt_of_pos (e (galoisIdx (galoisInv512 k) i)) (by omega : (0 : Int) < q0)
        omega
      rw [Int.neg_one_mul, Nat.mod_eq_of_lt hlt, int_neg_emod_toNat hq0]
    · have hlt : (e (galoisIdx (galoisInv512 k) i) % (q1 : Int)).toNat < q1 := by
        have := Int.emod_lt_of_pos (e (galoisIdx (galoisInv512 k) i)) (by omega : (0 : Int) < q1)
        omega
      rw [Int.neg_one_mul, Nat.mod_eq_of_lt hlt, int_neg_emod_toNat hq1]

/-- Pure NTT slot permutation `π_k(j) = bitrev8((((2 · bitrev8(j) + 1) · k) % 512) / 2)`. -/
def galoisNttPerm (k : Nat) (j : Fin 256) : Fin 256 :=
  let e := ((2 * bitrev8 j.val + 1) * k) % 512
  ⟨bitrev8 (e / 2) % 256, Nat.mod_lt _ (by decide)⟩

/-- NTT-domain Galois action on `CrtPoly`: pure slot permutation `pHat ∘ π_k`. -/
def galoisNttPoly (k : Nat) (pHat : CrtPoly) : CrtPoly :=
  fun j => pHat (galoisNttPerm k j)

def galoisNttVec {rk : Nat} (k : Nat) (v : CrtVec rk) : CrtVec rk :=
  fun r => galoisNttPoly k (v r)

def galoisNttMat {rk : Nat} (k : Nat) (A : Fin rk → CrtVec rk) : Fin rk → CrtVec rk :=
  fun r c => galoisNttPoly k (A r c)

private theorem bitrev8_table_valid :
    (List.range 256).all (fun x => (bitrev8 x < 256) && (bitrev8 (bitrev8 x) == x)) = true := by
  decide +kernel

private theorem bitrev8_lt {x : Nat} (hx : x < 256) : bitrev8 x < 256 := by
  have h := List.all_eq_true.mp bitrev8_table_valid x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem bitrev8_invol {x : Nat} (hx : x < 256) : bitrev8 (bitrev8 x) = x := by
  have h := List.all_eq_true.mp bitrev8_table_valid x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem galoisNttPerm_exp (k : Nat) (hodd : k % 2 = 1) (j : Fin 256) :
    2 * bitrev8 (galoisNttPerm k j).val + 1 = ((2 * bitrev8 j.val + 1) * k) % 512 := by
  unfold galoisNttPerm
  dsimp only
  let e := ((2 * bitrev8 j.val + 1) * k) % 512
  have he_lt : e < 512 := Nat.mod_lt _ (by decide)
  have he_odd : e % 2 = 1 := by
    dsimp only [e]
    rw [mod_512_mod_2, Nat.mul_mod, hodd]
    omega
  have hbr_lt : bitrev8 (e / 2) < 256 := bitrev8_lt (by omega)
  rw [Nat.mod_eq_of_lt hbr_lt, bitrev8_invol (by omega)]
  omega

/-- Linear modular exponentiation `base^e mod m` (matches `FlowCurve.powMod` for all `e`). -/
def npowMod (base : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (base * npowMod base e m) % m

private theorem npowMod_lt {q : Nat} (hq : 0 < q) (b : Nat) : ∀ e : Nat, npowMod b e q < q
  | 0 => Nat.mod_lt _ hq
  | _ + 1 => Nat.mod_lt _ hq

private theorem npowMod_mod_base (b e q : Nat) : npowMod (b % q) e q = npowMod b e q := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [npowMod, ih, Nat.mod_mul_mod]

private theorem npowMod_add (b e1 e2 q : Nat) :
    npowMod b (e1 + e2) q = (npowMod b e1 q * npowMod b e2 q) % q := by
  induction e1 with
  | zero =>
    rw [Nat.zero_add]
    cases e2 with
    | zero => simp [npowMod]
    | succ e2 => simp only [npowMod, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_mod]
  | succ e1 ih =>
    rw [Nat.succ_add, npowMod, ih, npowMod, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

private theorem npowMod_mul (b e1 e2 q : Nat) :
    npowMod b (e1 * e2) q = npowMod (npowMod b e1 q) e2 q := by
  induction e2 with
  | zero => simp [npowMod]
  | succ e2 ih =>
    rw [Nat.mul_succ, Nat.add_comm, npowMod_add, ih, npowMod]

private theorem powModFuel_eq_npowMod : ∀ (fuel base exp m : Nat), exp ≤ fuel →
    powModFuel fuel base exp m = npowMod base exp m
  | 0, _, exp, _, hle => by
    have h0 : exp = 0 := by omega
    subst h0; rfl
  | fuel + 1, base, exp, m, hle => by
    unfold powModFuel
    by_cases h0 : exp = 0
    · subst h0; simp [npowMod]
    · simp only [h0, ite_false]
      have hhalf_le : exp / 2 ≤ fuel := by omega
      rw [powModFuel_eq_npowMod fuel ((base * base) % m) (exp / 2) m hhalf_le,
          npowMod_mod_base]
      have hsq : npowMod (base * base) (exp / 2) m = npowMod base (2 * (exp / 2)) m := by
        have h2 : npowMod base 2 m = (base * base) % m := by
          simp only [npowMod, Nat.mul_mod_mod, Nat.mul_one]
        rw [npowMod_mul, h2, npowMod_mod_base]
      rw [hsq]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ite_true]
        have heq : exp = 2 * (exp / 2) + 1 := by omega
        have hrhs : npowMod base exp m = npowMod base (2 * (exp / 2) + 1) m :=
          congrArg (fun e => npowMod base e m) heq
        rw [hrhs]
        rfl
      · simp only [hodd, ite_false]
        have heq : 2 * (exp / 2) = exp := by omega
        rw [heq]

private theorem powMod_eq_npowMod (base exp m : Nat) :
    powMod base exp m = npowMod base exp m :=
  powModFuel_eq_npowMod exp base exp m (Nat.le_refl _)

private theorem npowMod_mod512 {q psi : Nat} (hq : 1 < q)
    (h512 : powMod psi 512 q = 1) (e : Nat) :
    npowMod psi (e % 512) q = npowMod psi e q := by
  have h512' : npowMod psi 512 q = 1 := by rw [← powMod_eq_npowMod]; exact h512
  have h1pow : ∀ n : Nat, npowMod 1 n q = 1 := by
    intro n; induction n with
    | zero => exact Nat.mod_eq_of_lt hq
    | succ n ih => simp [npowMod, ih, Nat.mod_eq_of_lt hq]
  have hdecomp : e = 512 * (e / 512) + e % 512 := (Nat.div_add_mod e 512).symm
  have hrhs : npowMod psi e q = npowMod psi (512 * (e / 512) + e % 512) q :=
    congrArg (fun x => npowMod psi x q) hdecomp
  rw [hrhs, npowMod_add, npowMod_mul, h512', h1pow, Nat.one_mul,
      Nat.mod_eq_of_lt (npowMod_lt (by omega) psi (e % 512))]

private theorem neg_mul_mod {q x : Nat} (hq : 0 < q) :
    ((q - 1) * x) % q = (q - x % q) % q := by
  rw [← Nat.mul_mod_mod]
  let r := x % q
  have hr : r < q := Nat.mod_lt x hq
  change ((q - 1) * r) % q = (q - r) % q
  by_cases h0 : r = 0
  · rw [h0, Nat.mul_zero, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · have h1 : (q - 1) * r + r = q * r := by
      have ha : (q - 1) * r + 1 * r = ((q - 1) + 1) * r := (Nat.add_mul (q - 1) 1 r).symm
      rw [Nat.one_mul, Nat.sub_add_cancel hq] at ha
      exact ha
    have h2 : (r - 1) * q + q = r * q := by
      have hb : (r - 1) * q + 1 * q = ((r - 1) + 1) * q := (Nat.add_mul (r - 1) 1 q).symm
      rw [Nat.one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)] at hb
      exact hb
    have hrew : (q - 1) * r = (q - r) + (r - 1) * q := by
      rw [Nat.mul_comm q r] at h1
      omega
    rw [hrew, Nat.add_mul_mod_self_right]

private theorem npowMod_add256 {q psi : Nat} (hq : 1 < q)
    (h256 : powMod psi 256 q = q - 1) (e : Nat) :
    npowMod psi (e + 256) q = (q - npowMod psi e q) % q := by
  have h256' : npowMod psi 256 q = q - 1 := by rw [← powMod_eq_npowMod]; exact h256
  rw [Nat.add_comm, npowMod_add, h256', neg_mul_mod (by omega),
      Nat.mod_eq_of_lt (npowMod_lt (by omega) psi e)]

/-- Block polynomial evaluation `∑_{r < len} arr[base + r] · ω^r (mod q)`. -/
def blockEval (q ω : Nat) (arr : Fin 256 → Nat) (base : Nat) :
    (len : Nat) → (h : base + len ≤ 256) → Nat
  | 0, _ => 0
  | n + 1, h =>
    (blockEval q ω arr base n (by omega) +
     (arr ⟨base + n, by omega⟩ % q) * npowMod ω n q) % q

private theorem blockEval_succ (q ω : Nat) (arr : Fin 256 → Nat) (base n : Nat)
    (h : base + (n + 1) ≤ 256) :
    blockEval q ω arr base (n + 1) h =
      (blockEval q ω arr base n (by omega) +
       (arr ⟨base + n, by omega⟩ % q) * npowMod ω n q) % q := rfl

private theorem blockEval_one {q ω : Nat} (hq : 1 < q) (arr : Fin 256 → Nat) (base : Nat)
    (h : base + 1 ≤ 256) :
    blockEval q ω arr base 1 h = arr ⟨base, by omega⟩ % q := by
  rw [blockEval_succ]
  have h0 : blockEval q ω arr base 0 (by omega) = 0 := rfl
  have hf : (⟨base + 0, by omega⟩ : Fin 256) = ⟨base, by omega⟩ := Fin.ext rfl
  rw [h0, hf, npowMod, Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.zero_add, Nat.mod_mod]

private theorem blockEval_base_congr {q ω : Nat} {arr : Fin 256 → Nat} {b1 b2 len : Nat}
    (heq : b1 = b2) (h1 : b1 + len ≤ 256) (h2 : b2 + len ≤ 256) :
    blockEval q ω arr b1 len h1 = blockEval q ω arr b2 len h2 := by
  subst heq; rfl

private theorem blockEval_lt {q ω : Nat} (hq : 0 < q) (arr : Fin 256 → Nat)
    (base : Nat) : ∀ (len : Nat) (h : base + len ≤ 256), blockEval q ω arr base len h < q
  | 0, _ => hq
  | _ + 1, _ => Nat.mod_lt _ hq

private theorem blockEval_add {q ω : Nat} (hq : 0 < q) (arr : Fin 256 → Nat)
    (base len : Nat) : ∀ (n : Nat) (h : base + (len + n) ≤ 256),
    blockEval q ω arr base (len + n) h =
      (blockEval q ω arr base len (by omega) +
       npowMod ω len q * blockEval q ω arr (base + len) n (by omega)) % q
  | 0, h => by
    simp [blockEval, Nat.mod_eq_of_lt (blockEval_lt hq arr base len (by omega))]
  | n + 1, h => by
    change (blockEval q ω arr base (len + n) (by omega) +
      (arr ⟨base + (len + n), by omega⟩ % q) * npowMod ω (len + n) q) % q = _
    rw [blockEval_add hq arr base len n (by omega), blockEval_succ]
    have hidx : (⟨base + (len + n), by omega⟩ : Fin 256) = ⟨base + len + n, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, npowMod_add ω len n q, Nat.mod_add_mod, add_mul_mod_right, add_mul_mod_right]
    rw [Nat.mul_add]
    congr 1
    have hcomm : (arr ⟨base + len + n, by omega⟩ % q) * (npowMod ω len q * npowMod ω n q) =
        npowMod ω len q * ((arr ⟨base + len + n, by omega⟩ % q) * npowMod ω n q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (arr ⟨base + len + n, by omega⟩ % q), Nat.mul_assoc]
    rw [hcomm, Nat.add_assoc]

private theorem sub_mod_eq_add_neg_mul {q u z v : Nat} (hq : 0 < q) (hu : u < q) :
    (u + q - (z * v) % q) % q = (u + ((q - z % q) % q) * v) % q := by
  have hz : z % q < q := Nat.mod_lt z hq
  have hzv : (z * v) % q < q := Nat.mod_lt _ hq
  have h1 : (((u + q - (z * v) % q) % q) + (z * v) % q) % q = u := by
    rw [Nat.mod_add_mod]
    have : u + q - (z * v) % q + (z * v) % q = u + q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  have h2 : (((u + ((q - z % q) % q) * v) % q) + (z * v) % q) % q = u := by
    have hzero : (((q - z % q) % q) * v + (z * v) % q) % q = 0 := by
      rw [Nat.add_mod_mod, Nat.add_mod ((q - z % q) % q * v), Nat.mod_mul_mod,
          ← Nat.mod_mul_mod z v q, ← Nat.add_mod, ← Nat.add_mul]
      have hqeq : (q - z % q) + z % q = q := by omega
      rw [hqeq, Nat.mul_mod_right]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod u, hzero, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt hu]
  have hA : (u + q - (z * v) % q) % q < q := Nat.mod_lt _ hq
  have hB : (u + ((q - z % q) % q) * v) % q < q := Nat.mod_lt _ hq
  have hstep : ∀ a : Nat, a < q → ((a + (z * v) % q) % q = u) →
      (a + (z * v) % q = u ∨ a + (z * v) % q = u + q) := by
    intro a ha heq
    by_cases hlt : a + (z * v) % q < q
    · left; rw [Nat.mod_eq_of_lt hlt] at heq; exact heq
    · right
      have hge : q ≤ a + (z * v) % q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at heq
      omega
  rcases hstep _ hA h1 with e1 | e1 <;> rcases hstep _ hB h2 with e2 | e2 <;> omega

private theorem blockEval_linear_combine {q ω z : Nat} (hq : 0 < q)
    (arr arr' : Fin 256 → Nat) (base base' shift : Nat) :
    ∀ (n : Nat) (h1 : base + n ≤ 256) (h2 : base + shift + n ≤ 256) (h3 : base' + n ≤ 256),
    (∀ r : Nat, (hr : r < n) →
      arr' ⟨base' + r, by omega⟩ % q =
        ((arr ⟨base + r, by omega⟩ % q) + z * (arr ⟨base + shift + r, by omega⟩ % q)) % q) →
    blockEval q ω arr' base' n h3 =
      (blockEval q ω arr base n h1 + z * blockEval q ω arr (base + shift) n h2) % q
  | 0, _, _, _, _ => by simp [blockEval]
  | n + 1, h1, h2, h3, hrel => by
    rw [blockEval_succ, blockEval_succ, blockEval_succ,
        blockEval_linear_combine hq arr arr' base base' shift n (by omega) (by omega) (by omega)
          (fun r hr => hrel r (by omega)),
        hrel n (Nat.lt_succ_self n)]
    generalize blockEval q ω arr base n (by omega) = A
    generalize blockEval q ω arr (base + shift) n (by omega) = B
    generalize arr ⟨base + n, by omega⟩ % q = x
    generalize arr ⟨base + shift + n, by omega⟩ % q = y
    generalize npowMod ω n q = w
    rw [Nat.mod_add_mod, Nat.add_mod (A + z * B), Nat.mod_mul_mod, ← Nat.add_mod,
        Nat.mod_add_mod, add_mul_mod_right, Nat.add_mul, Nat.mul_add]
    congr 1
    rw [Nat.mul_assoc z y w]
    omega

private def checkStageRootExps : Bool :=
  [128, 64, 32, 16, 8, 4, 2, 1].all fun len =>
    (List.range 256).all fun j =>
      let k := 128 / len + j / (2 * len)
      let lhs := (len * (2 * bitrev8 j + 1)) % 512
      if j % (2 * len) < len then lhs == bitrev8 k
      else lhs == bitrev8 k + 256

private theorem stageRootExps_valid : checkStageRootExps = true := by decide +kernel

private theorem extract_stageRootExp {len : Nat}
    (hlen : len ∈ [128, 64, 32, 16, 8, 4, 2, 1]) (j : Fin 256) :
    let k := 128 / len + j.val / (2 * len)
    let lhs := (len * (2 * bitrev8 j.val + 1)) % 512
    if j.val % (2 * len) < len then lhs = bitrev8 k else lhs = bitrev8 k + 256 := by
  have h1 := List.all_eq_true.mp stageRootExps_valid len hlen
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  dsimp only at h2 ⊢
  by_cases h : j.val % (2 * len) < len
  · simp only [h, ite_true] at h2 ⊢; exact beq_iff_eq.mp h2
  · simp only [h, ite_false] at h2 ⊢; exact beq_iff_eq.mp h2

private theorem ctStage_blockEval_invariant {q psi len : Nat}
    (hq : 1 < q) (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (hlen : len ∈ [128, 64, 32, 16, 8, 4, 2, 1])
    (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (arr : Fin 256 → Nat) (j : Fin 256) :
    let ω := npowMod psi (2 * bitrev8 j.val + 1) q
    let bChild := j.val / len
    let bParent := j.val / (2 * len)
    blockEval q ω (ctStage q psi len hdiv hpos arr) (bChild * len) len
      (by
        rcases hdiv with ⟨m, hm⟩
        have hmul : len * (2 * m) = 256 := by
          calc len * (2 * m) = (2 * len) * m := by
                rw [← Nat.mul_assoc, Nat.mul_comm len 2, Nat.mul_assoc]
            _ = 256 := hm.symm
        have hjlt : j.val / len < 2 * m := Nat.div_lt_of_lt_mul (by omega)
        have hle : (j.val / len + 1) * len ≤ (2 * m) * len := Nat.mul_le_mul_right len hjlt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * m) len, hmul] at hle
        exact hle) =
    blockEval q ω arr (bParent * (2 * len)) (2 * len)
      (by
        rcases hdiv with ⟨m, hm⟩
        have hjlt : j.val / (2 * len) < m := Nat.div_lt_of_lt_mul (by omega)
        have hle : (j.val / (2 * len) + 1) * (2 * len) ≤ m * (2 * len) := Nat.mul_le_mul_right _ hjlt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (2 * len), ← hm] at hle
        exact hle) := by
  intro ω bChild bParent
  have hqp : 0 < q := by omega
  let k := 128 / len + bParent
  let z := zetaAt q psi k
  have hexp := extract_stageRootExp hlen j
  have hω_pow : npowMod ω len q = npowMod psi ((len * (2 * bitrev8 j.val + 1)) % 512) q := by
    dsimp only [ω]
    rw [← npowMod_mul, Nat.mul_comm (2 * bitrev8 j.val + 1) len, npowMod_mod512 hq h512]
  have h2len : 2 * len = len + len := by omega
  rcases hdiv with ⟨m, hm⟩
  have hpar_le : bParent * (2 * len) + (len + len) ≤ 256 := by
    have hjlt : bParent < m := Nat.div_lt_of_lt_mul (by omega)
    have hle : (bParent + 1) * (2 * len) ≤ m * (2 * len) := Nat.mul_le_mul_right _ hjlt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (2 * len), ← hm] at hle
    omega
  have hdiv_decomp : j.val = (2 * len) * bParent + j.val % (2 * len) :=
    (Nat.div_add_mod j.val (2 * len)).symm
  have hmul_2bp : (2 * len) * bParent = len * (2 * bParent) := by
    rw [Nat.mul_comm 2 len, Nat.mul_assoc, Nat.mul_comm 2 bParent]
  have hmul_bcomm : bParent * (2 * len) = (2 * len) * bParent := Nat.mul_comm _ _
  by_cases hlt : j.val % (2 * len) < len
  · simp only [hlt, ite_true] at hexp
    have hchild_eq : bChild * len = bParent * (2 * len) := by
      have hb : bChild = 2 * bParent := by
        dsimp only [bChild]
        have hrew : j.val = j.val % (2 * len) + len * (2 * bParent) := by
          rw [← hmul_2bp]; omega
        rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hb, Nat.mul_comm (2 * bParent) len, ← hmul_2bp, hmul_bcomm]
    have hωz : npowMod ω len q = z := by
      rw [hω_pow, hexp]; exact (powMod_eq_npowMod psi (bitrev8 k) q).symm
    have hrel : ∀ r : Nat, (hr : r < len) →
        ctStage q psi len ⟨m, hm⟩ hpos arr ⟨bChild * len + r, by omega⟩ % q =
          ((arr ⟨bParent * (2 * len) + r, by omega⟩ % q) +
           z * (arr ⟨bParent * (2 * len) + len + r, by omega⟩ % q)) % q := by
      intro r hr
      unfold ctStage
      dsimp only
      have hidx_eq : bChild * len + r = r + (2 * len) * bParent := by
        rw [hchild_eq, hmul_bcomm]; omega
      have hidx_div : (bChild * len + r) / (2 * len) = bParent := by
        rw [hidx_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hidx_mod : (bChild * len + r) % (2 * len) = r := by
        rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hbr : (bChild * len + r) % (2 * len) < len := by rw [hidx_mod]; exact hr
      rw [dite_eq_left hbr, hidx_div, Nat.mod_mod, Nat.add_mod_mod]
      have ha1 : arr ⟨bChild * len + r, by omega⟩ = arr ⟨bParent * (2 * len) + r, by omega⟩ :=
        congrArg arr (Fin.ext (by dsimp; omega))
      have ha2 : arr ⟨bChild * len + r + len, by omega⟩ =
          arr ⟨bParent * (2 * len) + len + r, by omega⟩ :=
        congrArg arr (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
    rw [blockEval_linear_combine hqp arr _ (bParent * (2 * len)) (bChild * len) len len
          (by omega) (by omega) (by omega) hrel, ← hωz]
    have hsplit := blockEval_add (ω := ω) hqp arr (bParent * (2 * len)) len len hpar_le
    simpa only [← h2len] using hsplit.symm
  · simp only [hlt, ite_false] at hexp
    have hchild_eq : bChild * len = bParent * (2 * len) + len := by
      have hb : bChild = 2 * bParent + 1 := by
        dsimp only [bChild]
        have hrm : j.val % (2 * len) < 2 * len := Nat.mod_lt _ (by omega)
        have hrew : j.val = (j.val % (2 * len) - len) + len * (2 * bParent + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← hmul_2bp]; omega
        rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hb, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * bParent) len, ← hmul_2bp, hmul_bcomm]
    have hωz : npowMod ω len q = (q - z % q) % q := by
      rw [hω_pow, hexp, npowMod_add256 hq h256]
      have hz_eq : z = npowMod psi (bitrev8 k) q := powMod_eq_npowMod psi (bitrev8 k) q
      rw [hz_eq, Nat.mod_eq_of_lt (npowMod_lt hqp psi (bitrev8 k))]
    have hrel : ∀ r : Nat, (hr : r < len) →
        ctStage q psi len ⟨m, hm⟩ hpos arr ⟨bChild * len + r, by omega⟩ % q =
          ((arr ⟨bParent * (2 * len) + r, by omega⟩ % q) +
           ((q - z % q) % q) * (arr ⟨bParent * (2 * len) + len + r, by omega⟩ % q)) % q := by
      intro r hr
      unfold ctStage
      dsimp only
      have hidx_eq : bChild * len + r = (len + r) + (2 * len) * bParent := by
        rw [hchild_eq, hmul_bcomm]; omega
      have hidx_div : (bChild * len + r) / (2 * len) = bParent := by
        rw [hidx_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hidx_mod : (bChild * len + r) % (2 * len) = len + r := by
        rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hbr : ¬ ((bChild * len + r) % (2 * len) < len) := by rw [hidx_mod]; omega
      rw [dite_eq_right hbr, hidx_div, Nat.mod_mod]
      have ha1 : arr ⟨bChild * len + r - len, by omega⟩ = arr ⟨bParent * (2 * len) + r, by omega⟩ :=
        congrArg arr (Fin.ext (by dsimp; omega))
      have ha2 : arr ⟨bChild * len + r, by omega⟩ =
          arr ⟨bParent * (2 * len) + len + r, by omega⟩ :=
        congrArg arr (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
      exact sub_mod_eq_add_neg_mul hqp (Nat.mod_lt _ hqp)
    rw [blockEval_linear_combine hqp arr _ (bParent * (2 * len)) (bChild * len) len len
          (by omega) (by omega) (by omega) hrel, ← hωz]
    have hsplit := blockEval_add (ω := ω) hqp arr (bParent * (2 * len)) len len hpar_le
    simpa only [← h2len] using hsplit.symm

private theorem ctStage_lt {q psi len : Nat} (hq : 0 < q)
    (hdiv : (2 * len) ∣ 256) (hpos : 0 < len) (a : Fin 256 → Nat) (j : Fin 256) :
    ctStage q psi len hdiv hpos a j < q := by
  unfold ctStage; dsimp only; split <;> exact Nat.mod_lt _ hq

/-- Universal evaluation theorem for the 256-point radix-2 negacyclic NTT `FlowCurve.ntt256`:
    slot `j` evaluates `a(X)` at `ω_j = ψ^{2 · bitrev8(j) + 1} (mod q)`. -/
theorem ntt256_eq_polyEval {q psi : Nat} (hq : 1 < q)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (a : Fin 256 → Nat) (j : Fin 256) :
    ntt256 q psi a j =
      blockEval q (npowMod psi (2 * bitrev8 j.val + 1) q) a 0 256 (by decide) := by
  have hqp : 0 < q := by omega
  let ω := npowMod psi (2 * bitrev8 j.val + 1) q
  have h1 : ntt256 q psi a j = blockEval q ω (ntt256 q psi a) (j.val / 1 * 1) 1 (by omega) := by
    rw [blockEval_one hq]
    have hmod : ntt256 q psi a j < q := ctStage_lt hqp ⟨128, rfl⟩ (by decide) _ j
    have ha : ntt256 q psi a ⟨j.val / 1 * 1, by omega⟩ = ntt256 q psi a j :=
      congrArg (ntt256 q psi a) (Fin.ext (by dsimp; omega))
    rw [ha, Nat.mod_eq_of_lt hmod]
  rw [h1]
  unfold ntt256
  dsimp only
  rw [ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨128, rfl⟩ (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨64, rfl⟩  (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨32, rfl⟩  (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨16, rfl⟩  (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨8, rfl⟩   (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨4, rfl⟩   (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨2, rfl⟩   (by decide),
      ctStage_blockEval_invariant hq h256 h512 (by decide) ⟨1, rfl⟩   (by decide)]
  exact blockEval_base_congr (by omega) _ _

private theorem blockEval_eq_sumFinNat {q ω : Nat} (hq : 0 < q) (a : Fin 256 → Nat) :
    ∀ (n : Nat) (hn : n ≤ 256),
      blockEval q ω a 0 n (by omega) =
        (((List.finRange 256).take n).map fun i => (a i % q) * npowMod ω i.val q).sum % q
  | 0, _ => by simp [blockEval]
  | n + 1, hn => by
    rw [blockEval_succ, blockEval_eq_sumFinNat hq a n (by omega)]
    have htake : (List.finRange 256).take (n + 1) =
        (List.finRange 256).take n ++ [⟨n, by omega⟩] := by
      have hlen : n < (List.finRange 256).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.mod_add_mod]
    have hfin : (⟨0 + n, by omega⟩ : Fin 256) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]

private theorem blockEval256_eq_sumFinNat {q ω : Nat} (hq : 0 < q) (a : Fin 256 → Nat) :
    blockEval q ω a 0 256 (by decide) =
      (sumFinNat 256 fun i => (a i % q) * npowMod ω i.val q) % q := by
  have h := blockEval_eq_sumFinNat (q := q) (ω := ω) hq a 256 (Nat.le_refl 256)
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- **Exact NTT-Galois Intertwining modulo `q`**:
    Applying `σ_k` in coefficient space equals permuting NTT slots by `galoisNttPerm k`. -/
theorem ntt256_galoisAuto {q psi : Nat} (hq : 1 < q)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (k : Nat) (hodd : k % 2 = 1) (a : Fin 256 → Nat) :
    ntt256 q psi (galoisAutoMod q k a) = fun j => ntt256 q psi a (galoisNttPerm k j) := by
  funext j
  have hqp : 0 < q := by omega
  rw [ntt256_eq_polyEval hq h256 h512, ntt256_eq_polyEval hq h256 h512,
      blockEval256_eq_sumFinNat hqp, blockEval256_eq_sumFinNat hqp]
  let ω := npowMod psi (2 * bitrev8 j.val + 1) q
  let ω' := npowMod psi (2 * bitrev8 (galoisNttPerm k j).val + 1) q
  have hω'_eq : ω' = npowMod ω k q := by
    dsimp only [ω, ω']
    rw [galoisNttPerm_exp k hodd j, npowMod_mod512 hq h512, npowMod_mul]
  have hbij := galoisIdx_mul_inv k hodd
  rw [← sumFinNat_perm (fun u => (a u % q) * npowMod ω' u.val q)
        (galoisIdx (galoisInv512 k)) (galoisIdx k) (fun x => (hbij x).2) (fun x => (hbij x).1)]
  unfold sumFinNat
  apply sum_map_nat_mod_congr q
  intro i _
  let u := galoisIdx (galoisInv512 k) i
  have hi_eq : i = galoisIdx k u := (hbij i).1.symm
  have hiff := galoisSign_inv_eq k hodd u
  rw [← hi_eq] at hiff
  have hω'u : npowMod ω' u.val q = npowMod psi ((2 * bitrev8 j.val + 1) * ((u.val * k) % 512)) q := by
    rw [hω'_eq]
    dsimp only [ω]
    rw [← npowMod_mul, ← npowMod_mul, Nat.mul_comm k u.val,
        ← npowMod_mod512 hq h512, ← Nat.mul_mod_mod, npowMod_mod512 hq h512]
  have hωi : npowMod ω i.val q = npowMod psi ((2 * bitrev8 j.val + 1) * i.val) q := by
    dsimp only [ω]; rw [← npowMod_mul]
  have hu_lt : (u.val * k) % 512 < 512 := Nat.mod_lt _ (by decide)
  have huk_mod256 : ((u.val * k) % 512) % 256 = i.val := by
    rw [mod_512_mod_256]; exact congrArg Fin.val hi_eq.symm
  unfold galoisAutoMod
  dsimp only [u]
  by_cases hs : (i.val * galoisInv512 k) % 512 < 256
  · have huk_lt : (u.val * k) % 512 < 256 := hiff.mp hs
    have huk_eq : (u.val * k) % 512 = i.val := by rw [← huk_mod256, Nat.mod_eq_of_lt huk_lt]
    simp only [hs, ite_true, Nat.mod_mod]
    rw [hω'u, huk_eq, ← hωi]
  · have huk_ge : 256 ≤ (u.val * k) % 512 := by
      by_cases hc : 256 ≤ (u.val * k) % 512
      · exact hc
      · exact False.elim (hs (hiff.mpr (by omega)))
    have huk_eq : (u.val * k) % 512 = i.val + 256 := by omega
    simp only [hs, ite_false, Nat.mod_mod]
    have hpow_neg : npowMod psi ((2 * bitrev8 j.val + 1) * i.val + (2 * bitrev8 j.val + 1) * 256) q =
        (q - npowMod ω i.val q) % q := by
      have h256_odd : (2 * bitrev8 j.val + 1) * 256 = 512 * bitrev8 j.val + 256 := by omega
      have hrew : ((2 * bitrev8 j.val + 1) * i.val + (512 * bitrev8 j.val + 256)) % 512 =
          ((2 * bitrev8 j.val + 1) * i.val + 256) % 512 := by
        have : (2 * bitrev8 j.val + 1) * i.val + (512 * bitrev8 j.val + 256) =
            ((2 * bitrev8 j.val + 1) * i.val + 256) + 512 * bitrev8 j.val := by omega
        rw [this, Nat.add_mul_mod_self_left]
      rw [h256_odd, ← npowMod_mod512 hq h512, hrew, npowMod_mod512 hq h512,
          npowMod_add256 hq h256, ← hωi]
    rw [hω'u, huk_eq, Nat.mul_add, hpow_neg]
    have hneg_swap : ∀ (x y : Nat),
        (((q - x % q) % q) * (y % q)) % q = ((x % q) * ((q - y % q) % q)) % q := by
      intro x y
      rw [← neg_mul_mod hqp, ← neg_mul_mod hqp, Nat.mod_mul_mod, Nat.mul_mod_mod,
          Nat.mul_mod_mod, Nat.mod_mul_mod]
      congr 1
      rw [Nat.mul_comm (q - 1) x, Nat.mul_assoc]
    have hωi_lt : npowMod ω i.val q < q := npowMod_lt hqp ω i.val
    have hs1 := hneg_swap (a u) (npowMod ω i.val q)
    rw [Nat.mod_eq_of_lt hωi_lt] at hs1
    exact hs1

/-- Exact 2-prime CRT NTT intertwining: `crtNtt256 (σ_k p) = π_k (crtNtt256 p)`. -/
theorem crtNtt256_galoisAuto (k : Nat) (hodd : k % 2 = 1) (p : CrtPoly) :
    crtNtt256 (galoisAutoCrt k p) = galoisNttPoly k (crtNtt256 p) := by
  have h0 := ntt256_galoisAuto (q := q0) (psi := psi0) (by unfold q0; omega)
    psi0_root512_spec.1 psi0_root512_spec.2 k hodd (fun i => (p i).1)
  have h1 := ntt256_galoisAuto (q := q1) (psi := psi1) (by unfold q1; omega)
    psi1_root512_spec.1 psi1_root512_spec.2 k hodd (fun i => (p i).2)
  funext j
  unfold crtNtt256 ntt256Q0 ntt256Q1 galoisNttPoly galoisAutoCrt
  dsimp only
  exact Prod.ext (congrFun h0 j) (congrFun h1 j)

theorem galoisAutoCrt_canonical (k : Nat) (p : CrtPoly) : (galoisAutoCrt k p).Canonical := by
  intro i
  unfold galoisAutoCrt galoisAutoMod
  dsimp only
  have hq0 : 0 < q0 := by unfold q0; omega
  have hq1 : 0 < q1 := by unfold q1; omega
  constructor <;> split <;> exact Nat.mod_lt _ (by assumption)

private theorem crtNtt256_injective {a b : CrtPoly} (ha : a.Canonical) (hb : b.Canonical)
    (h : crtNtt256 a = crtNtt256 b) : a = b := by
  have h1 := congrArg crtIntt256 h
  rw [crtIntt256_crtNtt256 a ha, crtIntt256_crtNtt256 b hb] at h1
  exact h1

/-- Exact inverse-NTT intertwining: `crtIntt256 (π_k pHat) = σ_k (crtIntt256 pHat)`. -/
theorem crtIntt256_galoisNtt (k : Nat) (hodd : k % 2 = 1) (pHat : CrtPoly)
    (hp : pHat.Canonical) :
    crtIntt256 (galoisNttPoly k pHat) = galoisAutoCrt k (crtIntt256 pHat) := by
  have h1 : crtNtt256 (galoisAutoCrt k (crtIntt256 pHat)) = galoisNttPoly k pHat := by
    rw [crtNtt256_galoisAuto k hodd (crtIntt256 pHat), crtNtt256_crtIntt256 pHat hp]
  calc
    crtIntt256 (galoisNttPoly k pHat)
      = crtIntt256 (crtNtt256 (galoisAutoCrt k (crtIntt256 pHat))) := congrArg crtIntt256 h1.symm
    _ = galoisAutoCrt k (crtIntt256 pHat) :=
        crtIntt256_crtNtt256 (galoisAutoCrt k (crtIntt256 pHat)) (galoisAutoCrt_canonical k _)

/-- Negacyclic convolution theorem for `FlowCurve.ntt256` modulo `q`. -/
theorem ntt256_negacyclicMul {q psi : Nat} (hq : 1 < q)
    (h256 : powMod psi 256 q = q - 1) (h512 : powMod psi 512 q = 1)
    (a b : Fin 256 → Nat) (j : Fin 256) :
    ntt256 q psi (negacyclicMulMod q a b) j = (ntt256 q psi a j * ntt256 q psi b j) % q := by
  have hqp : 0 < q := by omega
  rw [ntt256_eq_polyEval hq h256 h512, ntt256_eq_polyEval hq h256 h512,
      ntt256_eq_polyEval hq h256 h512,
      blockEval256_eq_sumFinNat hqp, blockEval256_eq_sumFinNat hqp, blockEval256_eq_sumFinNat hqp]
  have hω256 : npowMod (npowMod psi (2 * bitrev8 j.val + 1) q) 256 q = q - 1 := by
    rw [← npowMod_mul, ← npowMod_mod512 hq h512]
    have hrew : ((2 * bitrev8 j.val + 1) * 256) % 512 = 256 := by
      have : (2 * bitrev8 j.val + 1) * 256 = 512 * bitrev8 j.val + 256 := by omega
      rw [this, Nat.mul_add_mod]
    rw [hrew, ← powMod_eq_npowMod, h256]
  generalize npowMod psi (2 * bitrev8 j.val + 1) q = ω at hω256 ⊢
  have hsum_mul_r : ∀ (l : List (Fin 256)) (f : Fin 256 → Nat) (c : Nat),
      ((l.map f).sum * c) % q = (l.map fun x => (f x * c) % q).sum % q := by
    intro l f c; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      rw [Nat.add_mod (f x * c), ih, Nat.add_mod_mod]
  have hsum_mul_l : ∀ (l : List (Fin 256)) (f : Fin 256 → Nat) (c : Nat),
      (c * (l.map f).sum) % q = (l.map fun x => (c * f x) % q).sum % q := by
    intro l f c
    rw [Nat.mul_comm, hsum_mul_r]
    apply sum_map_nat_mod_congr q
    intro x _; rw [Nat.mul_comm]
  have hsum_swap : ∀ (l1 l2 : List (Fin 256)) (g : Fin 256 → Fin 256 → Nat),
      (l1.map fun x => (l2.map fun y => g x y).sum).sum =
      (l2.map fun y => (l1.map fun x => g x y).sum).sum := by
    intro l1 l2 g
    induction l1 with
    | nil =>
      rw [List.map_nil, List.sum_nil]
      induction l2 with
      | nil => rfl
      | cons y ys ih2 =>
        rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add, ← ih2]
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      clear ih
      induction l2 with
      | nil => rfl
      | cons y ys ih2 =>
        simp only [List.map_cons, List.sum_cons] at ih2 ⊢
        omega
  unfold sumFinNat
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
  have hlhs : ((List.finRange 256).map fun i => (negacyclicMulMod q a b i % q) * npowMod ω i.val q).sum % q =
      ((List.finRange 256).map fun u =>
        ((List.finRange 256).map fun i =>
          let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
          let p := (a u * b v) % q
          ((if u.val ≤ i.val then p else (q - p) % q) * npowMod ω i.val q) % q).sum).sum % q := by
    have hstep1 : ((List.finRange 256).map fun i => (negacyclicMulMod q a b i % q) * npowMod ω i.val q).sum % q =
        ((List.finRange 256).map fun i =>
          ((List.finRange 256).map fun u =>
            let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
            let p := (a u * b v) % q
            ((if u.val ≤ i.val then p else (q - p) % q) * npowMod ω i.val q) % q).sum).sum % q := by
      apply sum_map_nat_mod_congr q
      intro i _
      unfold negacyclicMulMod sumFinNat
      rw [Nat.mod_mod, Nat.mod_mul_mod, hsum_mul_r]
    rw [hstep1, hsum_swap]
  have hrhs : (((List.finRange 256).map fun u => (a u % q) * npowMod ω u.val q).sum *
               ((List.finRange 256).map fun v => (b v % q) * npowMod ω v.val q).sum) % q =
      ((List.finRange 256).map fun u =>
        ((List.finRange 256).map fun v =>
          (((a u % q) * npowMod ω u.val q) * ((b v % q) * npowMod ω v.val q)) % q).sum).sum % q := by
    rw [hsum_mul_r]
    apply sum_map_nat_mod_congr q
    intro u _
    rw [Nat.mod_mod, hsum_mul_l]
  rw [hlhs, hrhs]
  apply sum_map_nat_mod_congr q
  intro u _
  let pFwd : Fin 256 → Fin 256 := fun i => ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
  let pBwd : Fin 256 → Fin 256 := fun v => ⟨(u.val + v.val) % 256, Nat.mod_lt _ (by decide)⟩
  have hfb : ∀ v : Fin 256, pFwd (pBwd v) = v := by
    intro v; apply Fin.ext; dsimp only [pFwd, pBwd]
    have hu := u.isLt; have hv := v.isLt
    by_cases h : u.val + v.val < 256
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : (u.val + v.val) % 256 = u.val + v.val - 256 := by omega
      rw [this]; omega
  have hbf : ∀ i : Fin 256, pBwd (pFwd i) = i := by
    intro i; apply Fin.ext; dsimp only [pFwd, pBwd]
    have hu := u.isLt; have hi := i.isLt
    by_cases h : u.val ≤ i.val
    · have : (i.val + 256 - u.val) % 256 = i.val - u.val := by omega
      rw [this]; omega
    · have : (i.val + 256 - u.val) % 256 = i.val + 256 - u.val := by omega
      rw [this]; omega
  have hperm := sumFinNat_perm
    (fun v : Fin 256 => (((a u % q) * npowMod ω u.val q) * ((b v % q) * npowMod ω v.val q)) % q)
    pFwd pBwd hfb hbf
  unfold sumFinNat at hperm
  rw [← hperm]
  apply sum_map_nat_mod_congr q
  intro i _
  dsimp only [pFwd]
  let v : Fin 256 := ⟨(i.val + 256 - u.val) % 256, Nat.mod_lt _ (by decide)⟩
  have hprod_eq : (((a u % q) * npowMod ω u.val q) * ((b v % q) * npowMod ω v.val q)) % q =
      (((a u * b v) % q) * npowMod ω (u.val + v.val) q) % q := by
    rw [npowMod_add, Nat.mul_mod_mod, Nat.mod_mul_mod]
    have hrearr : (a u % q) * npowMod ω u.val q * ((b v % q) * npowMod ω v.val q) =
        ((a u % q) * (b v % q)) * (npowMod ω u.val q * npowMod ω v.val q) := by
      have h1 : (a u % q) * npowMod ω u.val q * ((b v % q) * npowMod ω v.val q) =
          (a u % q) * (npowMod ω u.val q * ((b v % q) * npowMod ω v.val q)) := Nat.mul_assoc _ _ _
      have h2 : npowMod ω u.val q * ((b v % q) * npowMod ω v.val q) =
          (b v % q) * (npowMod ω u.val q * npowMod ω v.val q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (npowMod ω u.val q) (b v % q), Nat.mul_assoc]
      rw [h1, h2, ← Nat.mul_assoc]
    rw [hrearr, Nat.mul_mod ((a u % q) * (b v % q)), ← Nat.mul_mod (a u) (b v) q, ← Nat.mul_mod]
  rw [Nat.mod_mod, Nat.mod_mod, hprod_eq]
  have hu := u.isLt; have hi := i.isLt
  by_cases hle : u.val ≤ i.val
  · simp only [hle, ite_true]
    have huv : u.val + v.val = i.val := by dsimp only [v]; omega
    rw [huv]
  · simp only [hle, ite_false]
    have huv : u.val + v.val = i.val + 256 := by dsimp only [v]; omega
    rw [huv, npowMod_add, hω256, Nat.mul_mod_mod, Nat.mul_comm (npowMod ω i.val q) (q - 1),
        ← Nat.mul_assoc, Nat.mul_comm ((a u * b v) % q) (q - 1),
        ← Nat.mod_mul_mod ((q - 1) * ((a u * b v) % q)) (npowMod ω i.val q) q,
        neg_mul_mod hqp, Nat.mod_mod]

/-- **Cyclotomic Automorphism Ring Homomorphism (`automorphism_ring_hom`)**:
    For every odd `k` (`k % 2 = 1`, covering all `2m + 1` and all `5^v mod 512`), `σ_k` is a
    bijective ring automorphism of `R_{Q0} × R_{Q1}` preserving addition, exact negacyclic
    multiplication, and intertwining with `crtNtt256` / `crtIntt256`. -/
theorem automorphism_ring_hom (k : Nat) (hodd : k % 2 = 1) (a b : CrtPoly) :
    galoisAutoCrt k (crtAdd a b) = crtAdd (galoisAutoCrt k a) (galoisAutoCrt k b) ∧
    galoisAutoCrt k (negacyclicMulCrt a b) = negacyclicMulCrt (galoisAutoCrt k a) (galoisAutoCrt k b) ∧
    (a.Canonical → galoisAutoCrt (galoisInv512 k) (galoisAutoCrt k a) = a) ∧
    crtNtt256 (galoisAutoCrt k a) = galoisNttPoly k (crtNtt256 a) := by
  have hq0 : 1 < q0 := by unfold q0; omega
  have hq1 : 1 < q1 := by unfold q1; omega
  have hntt_add : crtNtt256 (galoisAutoCrt k (crtAdd a b)) =
      crtNtt256 (crtAdd (galoisAutoCrt k a) (galoisAutoCrt k b)) := by
    rw [crtNtt256_galoisAuto k hodd, crtNtt256_add, crtNtt256_add,
        crtNtt256_galoisAuto k hodd, crtNtt256_galoisAuto k hodd]
    rfl
  have hadd_eq : galoisAutoCrt k (crtAdd a b) = crtAdd (galoisAutoCrt k a) (galoisAutoCrt k b) := by
    have hc2 : (crtAdd (galoisAutoCrt k a) (galoisAutoCrt k b)).Canonical := fun i =>
      ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    exact crtNtt256_injective (galoisAutoCrt_canonical k _) hc2 hntt_add
  have hntt_mul_crt : ∀ x y : CrtPoly,
      crtNtt256 (negacyclicMulCrt x y) = crtPointwiseMul (crtNtt256 x) (crtNtt256 y) := by
    intro x y; funext j
    exact Prod.ext
      (ntt256_negacyclicMul hq0 psi0_root512_spec.1 psi0_root512_spec.2
        (fun i => (x i).1) (fun i => (y i).1) j)
      (ntt256_negacyclicMul hq1 psi1_root512_spec.1 psi1_root512_spec.2
        (fun i => (x i).2) (fun i => (y i).2) j)
  have hmul_eq : galoisAutoCrt k (negacyclicMulCrt a b) =
      negacyclicMulCrt (galoisAutoCrt k a) (galoisAutoCrt k b) := by
    have hntt : crtNtt256 (galoisAutoCrt k (negacyclicMulCrt a b)) =
        crtNtt256 (negacyclicMulCrt (galoisAutoCrt k a) (galoisAutoCrt k b)) := by
      rw [crtNtt256_galoisAuto k hodd, hntt_mul_crt, hntt_mul_crt,
          crtNtt256_galoisAuto k hodd, crtNtt256_galoisAuto k hodd]
      rfl
    have hc2 : (negacyclicMulCrt (galoisAutoCrt k a) (galoisAutoCrt k b)).Canonical := fun i =>
      ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    exact crtNtt256_injective (galoisAutoCrt_canonical k _) hc2 hntt
  have hinv_eq : a.Canonical → galoisAutoCrt (galoisInv512 k) (galoisAutoCrt k a) = a := by
    intro ha
    have hoddInv := galoisInv512_odd k hodd
    have hperm_id : ∀ j : Fin 256, galoisNttPerm k (galoisNttPerm (galoisInv512 k) j) = j := by
      intro j
      have he1 := galoisNttPerm_exp k hodd (galoisNttPerm (galoisInv512 k) j)
      rw [galoisNttPerm_exp (galoisInv512 k) hoddInv j, Nat.mod_mul_mod, Nat.mul_assoc,
          Nat.mul_comm (galoisInv512 k) k, Nat.mul_mod (2 * bitrev8 j.val + 1),
          galoisInv512_spec k hodd, Nat.mul_one, Nat.mod_mod] at he1
      have hbrj : bitrev8 j.val < 256 := bitrev8_lt j.isLt
      rw [Nat.mod_eq_of_lt (by omega : 2 * bitrev8 j.val + 1 < 512)] at he1
      have hbr_eq : bitrev8 (galoisNttPerm k (galoisNttPerm (galoisInv512 k) j)).val = bitrev8 j.val := by
        omega
      have := congrArg bitrev8 hbr_eq
      rw [bitrev8_invol (galoisNttPerm k (galoisNttPerm (galoisInv512 k) j)).isLt,
          bitrev8_invol j.isLt] at this
      exact Fin.ext this
    have hntt : crtNtt256 (galoisAutoCrt (galoisInv512 k) (galoisAutoCrt k a)) = crtNtt256 a := by
      rw [crtNtt256_galoisAuto _ hoddInv, crtNtt256_galoisAuto k hodd]
      funext j
      unfold galoisNttPoly
      rw [hperm_id j]
    exact crtNtt256_injective (galoisAutoCrt_canonical _ _) ha hntt
  exact ⟨hadd_eq, hmul_eq, hinv_eq, crtNtt256_galoisAuto k hodd a⟩

/-! ## 4. Zero-Ceremony Multi-Venue `FlowEpochKey` & Share Derivation -/

/-- Applying `galoisNttPoly k` to every seat's Shamir share preserves the degree-`d` polynomial
    relation with constant term `galoisNttPoly k sHat`. -/
theorem galoisNtt_shamir_commutes (k d : Nat)
    (sHat : CrtPoly)
    (rand0 : Fin 256 → Fin d → Fin q0)
    (rand1 : Fin 256 → Fin d → Fin q1)
    (alpha : Nat) :
    let shareOf : CrtPoly := fun slot =>
      (shamirShareMod q0 d (sHat slot).1 (rand0 slot) alpha,
       shamirShareMod q1 d (sHat slot).2 (rand1 slot) alpha)
    galoisNttPoly k shareOf = fun slot =>
      let src := galoisNttPerm k slot
      (shamirShareMod q0 d (galoisNttPoly k sHat slot).1 (rand0 src) alpha,
       shamirShareMod q1 d (galoisNttPoly k sHat slot).2 (rand1 src) alpha) :=
  rfl

/-- **Multi-Venue `FlowEpochKey` Derivation Soundness (`venue_key_derivation_sound`)**:
    From ONE standing epoch dealing `(A, b = Aᵀ s + e_pk)` with `‖s‖_∞ ≤ 4` and `‖e_pk‖_∞ ≤ 4`,
    for ANY odd venue exponent `k` (in particular `k = venueGaloisExp v = 5^v mod 512`), deriving
    `(A_v, b_v, s_v, e_v) = (σ_k(A), σ_k(b), σ_k(s), σ_k(e_pk))` locally with **0 rounds** and
    **0 L1 bytes**:
    1. Preserves the exact Hint-MLWE public-key identity `b_v = A_vᵀ s_v + e_v` in NTT domain,
    2. Preserves exact `ℓ_∞ ≤ 4` shortness and `ℓ_2^2` norm for both `s_v` and `e_v`, and
    3. Implies every order passing `FlowOrderNttSat` under `(A_v, b_v)` satisfies the exact
       `flowOrderNttSat_sound` decryption equation under `s_v`! -/
theorem venue_key_derivation_sound
    (k : Nat) (hodd : k % 2 = 1)
    (aHat : Fin flowRank → CrtVecFlow)
    (sRaw ePkRaw : Fin flowRank → Fin 256 → Int)
    (hsShort : ∀ r : Fin flowRank, IntNormLe 4 (sRaw r))
    (heShort : ∀ r : Fin flowRank, IntNormLe 4 (ePkRaw r)) :
    let sHat : CrtVecFlow := fun r => crtNtt256 (encodeIntPoly (sRaw r))
    let ePkHat : CrtVecFlow := fun r => crtNtt256 (encodeIntPoly (ePkRaw r))
    let bHat : CrtVecFlow := fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j)
    let aVenueHat := galoisNttMat k aHat
    let bVenueHat := galoisNttVec k bHat
    let sVenueHat := galoisNttVec k sHat
    let eVenueHat := galoisNttVec k ePkHat
    (∀ r : Fin flowRank,
      sVenueHat r = crtNtt256 (encodeIntPoly (galoisAutoInt k (sRaw r))) ∧
      eVenueHat r = crtNtt256 (encodeIntPoly (galoisAutoInt k (ePkRaw r))) ∧
      IntNormLe 4 (galoisAutoInt k (sRaw r)) ∧
      IntNormLe 4 (galoisAutoInt k (ePkRaw r)) ∧
      l2NormSqInt (galoisAutoInt k (sRaw r)) = l2NormSqInt (sRaw r) ∧
      l2NormSqInt (galoisAutoInt k (ePkRaw r)) = l2NormSqInt (ePkRaw r)) ∧
    (∀ j : Fin flowRank,
      bVenueHat j = crtAdd (crtMatTransposeVec aVenueHat sVenueHat j) (eVenueHat j)) ∧
    (∀ (collateralPerLot : Nat)
       (expectedAppTag : FlowStepSchedule → List (BitVec 64))
       (escrowCm : List (BitVec 64))
       (uDecomp : CrtVecFlow) (wDecomp : CrtPoly)
       (rRaw e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
       (sched : FlowStepSchedule) (note : EscrowNoteOpening),
       FlowOrderNttSat aVenueHat bVenueHat collateralPerLot expectedAppTag escrowCm
         uDecomp wDecomp rRaw e1Tilde e2Tilde sched note →
       let rHat : CrtVecFlow := fun r => crtNtt256 (encodeIntPoly (rRaw r))
       let e1Hat : CrtVecFlow := fun r => crtNtt256 (encodeIntPoly (e1Tilde r))
       let uHat : CrtVecFlow := fun r => crtNtt256 (uDecomp r)
       crtAdd wDecomp (crtIntt256 (crtDot sVenueHat e1Hat)) =
         crtAdd (crtIntt256 (crtDot sVenueHat uHat))
                (crtAdd (crtAdd (crtIntt256 (crtDot eVenueHat rHat)) (encodeIntPoly e2Tilde))
                        (encodeScaledSchedule sched))) := by
  intro sHat ePkHat bHat aVenueHat bVenueHat sVenueHat eVenueHat
  have hb_eq : ∀ j : Fin flowRank,
      bVenueHat j = crtAdd (crtMatTransposeVec aVenueHat sVenueHat j) (eVenueHat j) := by
    intro j; rfl
  refine ⟨?_, hb_eq, ?_⟩
  · intro r
    obtain ⟨hsN, hsL2⟩ := automorphism_preserves_norm_bound k hodd 4 (sRaw r)
    obtain ⟨heN, heL2⟩ := automorphism_preserves_norm_bound k hodd 4 (ePkRaw r)
    refine ⟨?_, ?_, hsN.mpr (hsShort r), heN.mpr (heShort r), hsL2, heL2⟩
    · dsimp only [sVenueHat, sHat, galoisNttVec]
      rw [encodeIntPoly_galoisAuto, crtNtt256_galoisAuto k hodd]
    · dsimp only [eVenueHat, ePkHat, galoisNttVec]
      rw [encodeIntPoly_galoisAuto, crtNtt256_galoisAuto k hodd]
  · intro collateralPerLot expectedAppTag escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde
          sched note hsat
    have hsound := flowOrderNttSat_sound aVenueHat sVenueHat eVenueHat
      collateralPerLot expectedAppTag escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde
      sched note hsat
    exact hsound.2.2.2

/-! ## 5. Asynchronous Pre-`ROLL` Delta Handover & Proactive Zero-Sum Share Refresh -/

/-- Stable cross-epoch validator identity. -/
abbrev SeatId := Nat

def crtVecZero {rk : Nat} : CrtVec rk := fun _ => crtZero
def crtVecAdd {rk : Nat} (u v : CrtVec rk) : CrtVec rk := fun r => crtAdd (u r) (v r)
def crtVecSub {rk : Nat} (u v : CrtVec rk) : CrtVec rk := fun r => crtSub (u r) (v r)

def sumVecList {rk : Nat} : List (CrtVec rk) → CrtVec rk
  | [] => crtVecZero
  | v :: vs => crtVecAdd v (sumVecList vs)

def aggVec {rk : Nat} (f : SeatId → CrtVec rk) (seats : List SeatId) : CrtVec rk :=
  sumVecList (seats.map f)

/-- Asynchronous pre-`ROLL` delta update of the aggregate public key:
    `b_{e+1} = b_e + ∑_{j ∈ entering} b_j - ∑_{k ∈ exiting} b_k`. -/
def applyEpochHandoverPubKey {rk : Nat} (bPrev : CrtVec rk) (bOf : SeatId → CrtVec rk)
    (entering exiting : List SeatId) : CrtVec rk :=
  crtVecSub (crtVecAdd bPrev (aggVec bOf entering)) (aggVec bOf exiting)

private theorem crtAdd_comm (a b : CrtPoly) : crtAdd a b = crtAdd b a := by
  funext i; unfold crtAdd; apply Prod.ext <;> dsimp only <;> rw [Nat.add_comm]

private theorem crtAdd_assoc (a b c : CrtPoly) :
    crtAdd (crtAdd a b) c = crtAdd a (crtAdd b c) := by
  funext i; unfold crtAdd
  apply Prod.ext <;> dsimp only <;> simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem crtAdd_zero_right (a : CrtPoly) (ha : a.Canonical) :
    crtAdd a crtZero = a := by
  funext i; unfold crtAdd crtZero
  apply Prod.ext <;> dsimp only
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (ha i).1]
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (ha i).2]

private theorem crtSub_add_cancel_right (a b : CrtPoly) (ha : a.Canonical) :
    crtSub (crtAdd a b) b = a := by
  funext i; unfold crtSub crtAdd
  have hstep : ∀ (q x y : Nat), 0 < q → x < q →
      (((x + y) % q) % q + q - y % q) % q = x := by
    intro q x y hq hx
    have hy : y % q < q := Nat.mod_lt y hq
    rw [Nat.mod_mod, Nat.add_mod x y q, Nat.mod_eq_of_lt hx]
    by_cases hlt : x + y % q < q
    · rw [Nat.mod_eq_of_lt hlt]
      have : x + y % q + q - y % q = x + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hge : q ≤ x + y % q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (a := x + y % q - q) (by omega)]
      have : x + y % q - q + q - y % q = x := by omega
      rw [this, Nat.mod_eq_of_lt hx]
  exact Prod.ext (hstep q0 (a i).1 (b i).1 (by unfold q0; omega) (ha i).1)
                 (hstep q1 (a i).2 (b i).2 (by unfold q1; omega) (ha i).2)

private theorem crtVecAdd_comm {rk : Nat} (u v : CrtVec rk) : crtVecAdd u v = crtVecAdd v u := by
  funext r; exact crtAdd_comm (u r) (v r)

private theorem crtVecAdd_assoc {rk : Nat} (u v w : CrtVec rk) :
    crtVecAdd (crtVecAdd u v) w = crtVecAdd u (crtVecAdd v w) := by
  funext r; exact crtAdd_assoc (u r) (v r) (w r)

private theorem sumVecList_canonical {rk : Nat} (l : List (CrtVec rk)) :
    ∀ r : Fin rk, (sumVecList l r).Canonical := by
  intro r i
  cases l with
  | nil =>
    unfold sumVecList crtVecZero crtZero
    exact ⟨by unfold q0; omega, by unfold q1; omega⟩
  | cons _ _ =>
    unfold sumVecList crtVecAdd crtAdd
    exact ⟨Nat.mod_lt _ (by unfold q0; omega), Nat.mod_lt _ (by unfold q1; omega)⟩

private theorem sumVecList_append {rk : Nat} (l1 l2 : List (CrtVec rk)) :
    sumVecList (l1 ++ l2) = crtVecAdd (sumVecList l1) (sumVecList l2) := by
  induction l1 with
  | nil =>
    funext r i
    have hc := sumVecList_canonical l2 r i
    change sumVecList l2 r i = ((0 + (sumVecList l2 r i).1) % q0, (0 + (sumVecList l2 r i).2) % q1)
    apply Prod.ext <;> dsimp only
    · rw [Nat.zero_add, Nat.mod_eq_of_lt hc.1]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt hc.2]
  | cons v vs ih =>
    simp only [List.cons_append, sumVecList, ih, crtVecAdd_assoc]

private theorem sumVecList_perm {rk : Nat} : ∀ {l1 l2 : List (CrtVec rk)},
    l1.Perm l2 → sumVecList l1 = sumVecList l2
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp only [sumVecList, sumVecList_perm h]
  | _, _, .swap x y l => by
    simp only [sumVecList, ← crtVecAdd_assoc]
    rw [crtVecAdd_comm y x]
  | _, _, .trans h1 h2 => (sumVecList_perm h1).trans (sumVecList_perm h2)

private theorem sumFinMod_zero_local (q : Nat) : ∀ n : Nat, sumFinMod q n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFinMod, sumFinMod_zero_local q n]

private theorem crtMatTransposeVec_zero {rk : Nat} (aHat : Fin rk → CrtVec rk) :
    crtMatTransposeVec aHat crtVecZero = crtVecZero := by
  funext j idx
  unfold crtMatTransposeVec crtDot dotMod crtVecZero crtZero
  dsimp only
  simp only [Nat.mul_zero]
  exact Prod.ext (sumFinMod_zero_local q0 rk) (sumFinMod_zero_local q1 rk)

private theorem crtMatTransposeVec_add {rk : Nat} (aHat : Fin rk → CrtVec rk) (s1 s2 : CrtVec rk) :
    crtMatTransposeVec aHat (crtVecAdd s1 s2) =
      crtVecAdd (crtMatTransposeVec aHat s1) (crtMatTransposeVec aHat s2) := by
  funext j
  exact crtDot_add_right (fun i => aHat i j) s1 s2

private theorem aggVec_linear_mlwe {rk : Nat} (aHat : Fin rk → CrtVec rk)
    (sAdd eAdd bOf : SeatId → CrtVec rk) :
    ∀ seats : List SeatId,
      (∀ m ∈ seats, bOf m = crtVecAdd (crtMatTransposeVec aHat (sAdd m)) (eAdd m)) →
      aggVec bOf seats =
        crtVecAdd (crtMatTransposeVec aHat (aggVec sAdd seats)) (aggVec eAdd seats)
  | [], _ => by
    change crtVecZero = crtVecAdd (crtMatTransposeVec aHat crtVecZero) crtVecZero
    rw [crtMatTransposeVec_zero]
    funext j idx
    unfold crtVecAdd crtAdd crtVecZero crtZero
    exact Prod.ext (by simp) (by simp)
  | m :: ms, h => by
    have hm := h m List.mem_cons_self
    have ih := aggVec_linear_mlwe aHat sAdd eAdd bOf ms (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold aggVec at ih ⊢
    simp only [List.map_cons, sumVecList, hm, ih, crtMatTransposeVec_add]
    rw [crtVecAdd_assoc, crtVecAdd_assoc]
    congr 1
    rw [← crtVecAdd_assoc, crtVecAdd_comm (eAdd m), crtVecAdd_assoc]

/-- **Asynchronous Pre-`ROLL` Delta Handover Homomorphism (`delta_handover_key_homomorphism`)**:
    Across any roster turnover `R_e → R_{e+1}` partitioned into continuing seats `C`, exiting seats
    `X`, and entering seats `E` (`R_e.Perm (C ++ X)` and `R_{e+1}.Perm (C ++ E)`), at arbitrary
    module rank `rk` (in particular `rk = flowRank = 25`):
    1. `applyEpochHandoverPubKey (aggVec bOf R_e) bOf E X = aggVec bOf R_{e+1}` — continuing
       seats carry their V3S-verified `b_c` forward with zero interaction, exiting seats subtract
       out publicly, and entering seats add in asynchronously before `ROLL`.
    2. The updated aggregate key satisfies the exact Hint-MLWE equation
       `b_{e+1} = Âᵀ · (∑_{m ∈ R_{e+1}} s_m) + (∑_{m ∈ R_{e+1}} e_m)`!
    3. Applying any cyclotomic venue automorphism `galoisNttVec k` commutes identically with
       `applyEpochHandoverPubKey`. -/
theorem delta_handover_key_homomorphism {rk : Nat}
    (aHat : Fin rk → CrtVec rk)
    (sAdd eAdd bOf : SeatId → CrtVec rk)
    (rosterPrev rosterNext continuing exiting entering : List SeatId)
    (hPrev : rosterPrev.Perm (continuing ++ exiting))
    (hNext : rosterNext.Perm (continuing ++ entering))
    (hb : ∀ m ∈ continuing ++ entering,
      bOf m = crtVecAdd (crtMatTransposeVec aHat (sAdd m)) (eAdd m))
    (k : Nat) :
    applyEpochHandoverPubKey (aggVec bOf rosterPrev) bOf entering exiting =
      aggVec bOf rosterNext ∧
    aggVec bOf rosterNext =
      crtVecAdd (crtMatTransposeVec aHat (aggVec sAdd rosterNext)) (aggVec eAdd rosterNext) ∧
    galoisNttVec k (applyEpochHandoverPubKey (aggVec bOf rosterPrev) bOf entering exiting) =
      applyEpochHandoverPubKey
        (aggVec (fun m => galoisNttVec k (bOf m)) rosterPrev)
        (fun m => galoisNttVec k (bOf m)) entering exiting := by
  have hprev_eq : aggVec bOf rosterPrev =
      crtVecAdd (aggVec bOf continuing) (aggVec bOf exiting) := by
    unfold aggVec
    rw [sumVecList_perm (hPrev.map bOf), List.map_append, sumVecList_append]
  have hnext_eq : aggVec bOf rosterNext =
      crtVecAdd (aggVec bOf continuing) (aggVec bOf entering) := by
    unfold aggVec
    rw [sumVecList_perm (hNext.map bOf), List.map_append, sumVecList_append]
  have hdelta : applyEpochHandoverPubKey (aggVec bOf rosterPrev) bOf entering exiting =
      aggVec bOf rosterNext := by
    unfold applyEpochHandoverPubKey
    rw [hprev_eq, hnext_eq]
    have hrearr :
        crtVecAdd (crtVecAdd (aggVec bOf continuing) (aggVec bOf exiting)) (aggVec bOf entering) =
        crtVecAdd (crtVecAdd (aggVec bOf continuing) (aggVec bOf entering)) (aggVec bOf exiting) := by
      rw [crtVecAdd_assoc, crtVecAdd_comm (aggVec bOf exiting), ← crtVecAdd_assoc]
    rw [hrearr]
    funext r
    have hcan : (crtVecAdd (aggVec bOf continuing) (aggVec bOf entering) r).Canonical := fun idx =>
      ⟨Nat.mod_lt _ (by unfold q0; omega), Nat.mod_lt _ (by unfold q1; omega)⟩
    exact crtSub_add_cancel_right _ _ hcan
  have hmlwe : aggVec bOf rosterNext =
      crtVecAdd (crtMatTransposeVec aHat (aggVec sAdd rosterNext)) (aggVec eAdd rosterNext) := by
    apply aggVec_linear_mlwe
    intro m hm
    exact hb m (hNext.subset hm)
  have hgalois : galoisNttVec k (applyEpochHandoverPubKey (aggVec bOf rosterPrev) bOf entering exiting) =
      applyEpochHandoverPubKey
        (aggVec (fun m => galoisNttVec k (bOf m)) rosterPrev)
        (fun m => galoisNttVec k (bOf m)) entering exiting := by
    have hsum_galois : ∀ (l : List SeatId),
        galoisNttVec k (aggVec bOf l) = aggVec (fun m => galoisNttVec k (bOf m)) l := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        unfold aggVec at ih ⊢
        simp only [List.map_cons, sumVecList]
        rw [← ih]; rfl
    unfold applyEpochHandoverPubKey
    rw [← hsum_galois rosterPrev, ← hsum_galois entering, ← hsum_galois exiting]
    rfl
  exact ⟨hdelta, hmlwe, hgalois⟩

/-! ### Proactive Zero-Sum Degree-`d` Share Refresh -/

/-- Add two degree-`d` Shamir randomness vectors coordinatewise modulo `q`. -/
def addShamirRand (q : Nat) (hq : 0 < q) {d : Nat}
    (r1 r2 : Fin d → Fin q) : Fin d → Fin q :=
  fun j => ⟨((r1 j).val + (r2 j).val) % q, Nat.mod_lt _ hq⟩

/-- Fold a list of zero-constant proactive refresh randomness vectors into `rand`. -/
def refreshShamirRand (q : Nat) (hq : 0 < q) {d : Nat}
    (rand : Fin d → Fin q) : List (Fin d → Fin q) → Fin d → Fin q
  | [] => rand
  | z :: zs => refreshShamirRand q hq (addShamirRand q hq rand z) zs

private theorem evalMod_finVals_add {q : Nat} (hq : 0 < q) (x : Nat) :
    ∀ (d : Nat) (r1 r2 : Fin d → Fin q),
      evalMod q (finVals d (addShamirRand q hq r1 r2)) x =
        (evalMod q (finVals d r1) x + evalMod q (finVals d r2) x) % q
  | 0, _, _ => by simp [finVals, evalMod]
  | d + 1, r1, r2 => by
    simp only [finVals, evalMod, addShamirRand]
    have ih := evalMod_finVals_add hq x d (fun j => r1 j.succ) (fun j => r2 j.succ)
    change (((r1 ⟨0, Nat.zero_lt_succ d⟩).val + (r2 ⟨0, Nat.zero_lt_succ d⟩).val) % q +
      x * evalMod q (finVals d (addShamirRand q hq (fun j => r1 j.succ) (fun j => r2 j.succ))) x) % q = _
    rw [ih, Nat.mod_add_mod, add_mul_mod_right, Nat.mul_add]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega

theorem shamirShareMod_add {q : Nat} (hq : 0 < q) (d s1 s2 : Nat)
    (r1 r2 : Fin d → Fin q) (alpha : Nat) :
    shamirShareMod q d (s1 + s2) (addShamirRand q hq r1 r2) alpha =
      (shamirShareMod q d s1 r1 alpha + shamirShareMod q d s2 r2 alpha) % q := by
  unfold shamirShareMod evalMod
  rw [evalMod_finVals_add hq alpha d r1 r2,
      Nat.mod_add_mod, add_mul_mod_right, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  have hrhs_rearr :
      s1 % q + alpha * evalMod q (finVals d r1) alpha +
        (s2 % q + alpha * evalMod q (finVals d r2) alpha) =
      s1 % q + (s2 % q + (alpha * evalMod q (finVals d r1) alpha +
        alpha * evalMod q (finVals d r2) alpha)) := by omega
  rw [hrhs_rearr, Nat.mod_add_mod s1, Nat.add_mod s1, Nat.mod_add_mod s2, ← Nat.add_mod]
  congr 1
  omega

/-- **Proactive Zero-Sum Share Refresh Preserves Aggregate Key (`proactive_zero_sum_refresh_preserves_key`)**:
    Adding any list of zero-constant degree-`d` (`2f`) refresh polynomials `Z_r(X)` (`Z_r(0) = 0`)
    to a Shamir sharing of `s`:
    1. Leaves the secret at `α = 0` identically `s % q`, and
    2. Adds `∑_{r} Z_r(α)` to every seat `α`'s share modulo `q`. -/
theorem proactive_zero_sum_refresh_preserves_key
    {q : Nat} (hq : 1 < q) (d s : Nat)
    (rand : Fin d → Fin q)
    (refreshes : List (Fin d → Fin q)) :
    let rand' := refreshShamirRand q (by omega) rand refreshes
    shamirShareMod q d s rand' 0 = s % q ∧
    (∀ alpha : Nat,
      shamirShareMod q d s rand' alpha =
        (shamirShareMod q d s rand alpha +
          (refreshes.map (fun z => shamirShareMod q d 0 z alpha)).sum) % q) := by
  have hqp : 0 < q := by omega
  constructor
  · unfold shamirShareMod evalMod
    simp [Nat.zero_mul, Nat.add_zero]
  · intro alpha
    induction refreshes generalizing rand with
    | nil =>
      unfold refreshShamirRand
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      unfold shamirShareMod evalMod
      rw [Nat.mod_mod]
    | cons z zs ih =>
      unfold refreshShamirRand
      rw [ih (addShamirRand q hqp rand z)]
      have hadd := shamirShareMod_add hqp d s 0 rand z alpha
      rw [Nat.add_zero] at hadd
      rw [hadd, List.map_cons, List.sum_cons, Nat.mod_add_mod, Nat.add_assoc]

/-! ### Lagrange Degree-Change Resharing & Zero-Downtime Handover Under Offline Continuing Seats -/

/-- Exact Vandermonde Lagrange moment equations at `X = 0` for abscissas `alphas` and weights
    `lambdas` up to degree `d`:
    - `∑_m λ_m ≡ 1 (mod q)`,
    - `∑_m λ_m · α_m^e ≡ 0 (mod q)` for all `1 ≤ e ≤ d`. -/
structure LagrangeMomentsAtZero (q d : Nat) (pairs : List (Nat × Nat)) : Prop where
  sum_weights : (pairs.map (fun p => p.2)).sum % q = 1 % q
  vanish_powers : ∀ e : Nat, 1 ≤ e → e ≤ d →
    (pairs.map (fun p => (p.2 * npowMod p.1 e q) % q)).sum % q = 0

/-- Three seats at `1, 2, 3` and sharing of degree 2: `P(0) = 3 P(1) - 3 P(2) + P(3)`. -/
theorem three_seats_have_moments : LagrangeMomentsAtZero q0 2 [(1, 3), (2, q0 - 3), (3, 1)] where
  sum_weights := by decide +kernel
  vanish_powers e lo hi := by
    rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;> decide +kernel

private theorem mem_zipIdx_bounds : ∀ (l : List Nat) (k : Nat) (ic : Nat × Nat),
    ic ∈ l.zipIdx k → k ≤ ic.2 ∧ ic.2 < k + l.length
  | [], _, _, h => by simp at h
  | c :: cs, k, ic, h => by
    rw [List.zipIdx_cons] at h
    rcases List.mem_cons.mp h with rfl | hrest
    · simp
    · obtain ⟨hlo, hhi⟩ := mem_zipIdx_bounds cs (k + 1) ic hrest
      simp only [List.length_cons]; omega

private theorem sum_weighted_evalMod_eq {q : Nat} (hq : 0 < q)
    (pairs : List (Nat × Nat)) :
    ∀ (cs : List Nat) (k : Nat),
      (pairs.map fun p => (p.2 * (npowMod p.1 k q * evalMod q cs p.1)) % q).sum % q =
      ((cs.zipIdx k).map fun ic =>
        (ic.1 * (pairs.map fun p => (p.2 * npowMod p.1 ic.2 q) % q).sum) % q).sum % q
  | [], k => by
    simp only [evalMod, Nat.mul_zero, Nat.zero_mod, List.zipIdx_nil, List.map_nil, List.sum_nil]
    induction pairs with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | c :: cs, k => by
    have ih := sum_weighted_evalMod_eq hq pairs cs (k + 1)
    have hhead : (pairs.map fun p =>
        (p.2 * (npowMod p.1 k q * ((c + p.1 * evalMod q cs p.1) % q))) % q).sum % q =
        ((c * (pairs.map fun p => (p.2 * npowMod p.1 k q) % q).sum) % q +
         (pairs.map fun p => (p.2 * (npowMod p.1 (k + 1) q * evalMod q cs p.1)) % q).sum % q) % q := by
      have hsplit : ∀ (ps : List (Nat × Nat)),
          (ps.map fun p => (p.2 * (npowMod p.1 k q * ((c + p.1 * evalMod q cs p.1) % q))) % q).sum % q =
          ((c * (ps.map fun p => (p.2 * npowMod p.1 k q) % q).sum) % q +
           (ps.map fun p => (p.2 * (npowMod p.1 (k + 1) q * evalMod q cs p.1)) % q).sum % q) % q := by
        intro ps; induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.map_cons, List.sum_cons]
          have hfirst : (p.2 * (npowMod p.1 k q * ((c + p.1 * evalMod q cs p.1) % q))) % q =
              ((c * ((p.2 * npowMod p.1 k q) % q)) % q +
               (p.2 * (npowMod p.1 (k + 1) q * evalMod q cs p.1)) % q) % q := by
            rw [← Nat.mul_mod_mod p.2, Nat.mul_mod_mod (npowMod p.1 k q), Nat.mul_mod_mod p.2,
                Nat.mul_add (npowMod p.1 k q), Nat.mul_add p.2, Nat.add_mod]
            have hpow1 : (p.2 * (npowMod p.1 k q * (p.1 * evalMod q cs p.1))) % q =
                (p.2 * (npowMod p.1 (k + 1) q * evalMod q cs p.1)) % q := by
              have h1 : npowMod p.1 (k + 1) q = (p.1 * npowMod p.1 k q) % q := rfl
              rw [h1, ← Nat.mul_mod_mod p.2 ((p.1 * npowMod p.1 k q) % q * evalMod q cs p.1) q,
                  Nat.mod_mul_mod, Nat.mul_mod_mod]
              congr 1
              rw [← Nat.mul_assoc (npowMod p.1 k q), Nat.mul_comm (npowMod p.1 k q) p.1, Nat.mul_assoc]
            have hterm1 : (p.2 * (npowMod p.1 k q * c)) % q = (c * ((p.2 * npowMod p.1 k q) % q)) % q := by
              rw [Nat.mul_mod_mod]
              congr 1
              rw [← Nat.mul_assoc p.2, Nat.mul_comm (p.2 * npowMod p.1 k q) c]
            rw [hterm1, hpow1]
          rw [Nat.add_mod ((p.2 * _) % q), Nat.mod_mod, hfirst, ihp, Nat.mul_add]
          simp only [Nat.add_mod_mod, Nat.mod_add_mod]
          congr 1
          omega
      exact hsplit pairs
    change (pairs.map fun p =>
      (p.2 * (npowMod p.1 k q * ((c + p.1 * evalMod q cs p.1) % q))) % q).sum % q = _
    rw [hhead, ih, List.zipIdx_cons, List.map_cons, List.sum_cons]
    dsimp only
    rw [Nat.add_mod_mod]

private theorem finVals_length {q : Nat} : ∀ (d : Nat) (r : Fin d → Fin q),
    (finVals d r).length = d
  | 0, _ => rfl
  | d + 1, r => by simp [finVals, finVals_length d]

/-- Exact Lagrange reconstruction at `X = 0` from Vandermonde moment equations:
    for ANY degree-`≤ d` Shamir polynomial, `∑_{(α, λ) ∈ pairs} λ · P(α) ≡ P(0) (mod q)`. -/
theorem lagrange_reconstruct_shamir {q : Nat} (hq : 1 < q) (d s : Nat)
    (rand : Fin d → Fin q) (pairs : List (Nat × Nat))
    (hmom : LagrangeMomentsAtZero q d pairs) :
    (pairs.map fun p => (p.2 * shamirShareMod q d s rand p.1) % q).sum % q = s % q := by
  have hqp : 0 < q := by omega
  have hrew : (pairs.map fun p => (p.2 * shamirShareMod q d s rand p.1) % q).sum % q =
      (pairs.map fun p => (p.2 * (npowMod p.1 0 q * evalMod q (s % q :: finVals d rand) p.1)) % q).sum % q := by
    apply sum_map_nat_mod_congr q
    intro p _
    unfold shamirShareMod
    rw [npowMod, Nat.mod_eq_of_lt hq, Nat.one_mul]
  rw [hrew, sum_weighted_evalMod_eq hqp pairs (s % q :: finVals d rand) 0,
      List.zipIdx_cons, List.map_cons, List.sum_cons]
  have htail0 : (((finVals d rand).zipIdx 1).map fun ic =>
      (ic.1 * (pairs.map fun p => (p.2 * npowMod p.1 ic.2 q) % q).sum) % q).sum % q = 0 := by
    have hall0 : ∀ ic ∈ (finVals d rand).zipIdx 1,
        (ic.1 * (pairs.map fun p => (p.2 * npowMod p.1 ic.2 q) % q).sum) % q = 0 := by
      intro ic hic
      obtain ⟨hlo, hhi⟩ := mem_zipIdx_bounds (finVals d rand) 1 ic hic
      rw [finVals_length] at hhi
      rw [Nat.mul_mod, hmom.vanish_powers ic.2 hlo (by omega), Nat.mul_zero, Nat.zero_mod]
    suffices ∀ (l : List (Nat × Nat)),
        (∀ x ∈ l, (x.1 * (pairs.map fun p => (p.2 * npowMod p.1 x.2 q) % q).sum) % q = 0) →
        (l.map fun x => (x.1 * (pairs.map fun p => (p.2 * npowMod p.1 x.2 q) % q).sum) % q).sum % q = 0 from
      this _ hall0
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hl x List.mem_cons_self, Nat.zero_add]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  rw [Nat.add_mod, htail0, Nat.add_zero, Nat.mod_mod]
  have hhead_sum : (pairs.map fun p => (p.2 * npowMod p.1 0 q) % q).sum % q = 1 % q := by
    have h1 : (pairs.map fun p => (p.2 * npowMod p.1 0 q) % q).sum % q =
        (pairs.map fun p => p.2).sum % q := by
      apply sum_map_nat_mod_congr q
      intro p _
      rw [npowMod, Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.mod_mod]
    rw [h1]
    exact hmom.sum_weights
  rw [Nat.mul_mod (s % q), hhead_sum, Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.mod_mod, Nat.mod_mod,
      Nat.mod_mod]

/-- Fold a list of degree-`d` Shamir polynomials `(s_m, r_m)` into a single degree-`d` polynomial
    whose secret is `∑_m s_m` and whose randomness is `∑_m r_m`. -/
def sumShamirRand (q : Nat) (hq : 0 < q) (d : Nat) :
    List (Fin d → Fin q) → Fin d → Fin q
  | [] => fun _ => ⟨0, hq⟩
  | r :: rs => addShamirRand q hq r (sumShamirRand q hq d rs)

theorem shamirShareMod_sum_list {q : Nat} (hq : 0 < q) (d : Nat)
    (items : List (Nat × (Fin d → Fin q))) (alpha : Nat) :
    shamirShareMod q d (items.map Prod.fst).sum
      (sumShamirRand q hq d (items.map Prod.snd)) alpha =
    (items.map fun it => shamirShareMod q d it.1 it.2 alpha).sum % q := by
  induction items with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sumShamirRand]
    unfold shamirShareMod evalMod
    have hz : ∀ n : Nat, evalMod q (finVals n (fun _ : Fin n => (⟨0, hq⟩ : Fin q))) alpha = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [finVals, evalMod, ih]
    rw [hz d, Nat.mul_zero, Nat.add_zero, Nat.zero_mod, Nat.zero_mod]
  | cons it rest ih =>
    simp only [List.map_cons, List.sum_cons, sumShamirRand]
    rw [shamirShareMod_add hq d it.1 (rest.map Prod.fst).sum it.2 (sumShamirRand q hq d (rest.map Prod.snd)) alpha,
        ih, Nat.add_mod_mod]

/-- Reconstruction from the old and new quorums.
    Suppose the committee transitions from epoch `e` (degree `d_old`, threshold `t_old = d_old + 1`)
    to epoch `e + 1` (degree `d_new`, threshold `t_new = d_new + 1`):
    - An old quorum `quorumOld`, abscissas and weights with `LagrangeMomentsAtZero q d_old quorumOld`,
      holds old backup shares `P_c^{(e)}(α_m)` of EVERY continuing seat `c ∈ continuing`.
    - Each old seat `m ∈ quorumOld` deals a degree-`d_new` resharing polynomial
      `H_{c,m}(X)` with constant term `λ_m · P_c^{(e)}(α_m)` and randomness `reshareRand c m`.
    - Each entering seat `j ∈ entering` asynchronously posts a degree-`d_new` backup polynomial
      with secret `sOf j` and randomness `enterRand j`.
    - Any list of zero-sum proactive refresh polynomials `refreshes` (`Z_r(0) = 0`) is folded in.

    Then:
    1. `newShareAt α'`, the sum of the resharings, entering posts and refreshes that seat `α'` got, is
       its share in a degree-`d_new` Shamir sharing of the next epoch's secret
       `s_{e+1} = ∑_{c ∈ continuing} s_c + ∑_{j ∈ entering} s_j`. Its formula has old shares at the
       abscissas of `quorumOld` alone: a seat outside of it, continuing or exiting, sends nothing.
    2. Any `quorumNew` with `LagrangeMomentsAtZero q d_new quorumNew` reconstructs `s_{e+1} mod q`,
       whichever new seats are offline. -/
theorem handover_reconstructs
    {q : Nat} (hq : 1 < q) (dOld dNew : Nat)
    (sOf : SeatId → Nat)
    (oldBackupRand : SeatId → Fin dOld → Fin q)
    (continuing entering : List SeatId)
    (quorumOld : List (Nat × Nat))
    (hOldMom : LagrangeMomentsAtZero q dOld quorumOld)
    (reshareRand : SeatId → (Nat × Nat) → Fin dNew → Fin q)
    (enterRand : SeatId → Fin dNew → Fin q)
    (refreshes : List (Fin dNew → Fin q))
    (quorumNew : List (Nat × Nat))
    (hNewMom : LagrangeMomentsAtZero q dNew quorumNew) :
    let hqp : 0 < q := by omega
    let newSecret := (continuing.map sOf).sum + (entering.map sOf).sum
    let contReshareItems : List (Nat × (Fin dNew → Fin q)) :=
      continuing.flatMap fun c =>
        quorumOld.map fun p =>
          ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q, reshareRand c p)
    let enterItems : List (Nat × (Fin dNew → Fin q)) :=
      entering.map fun j => (sOf j, enterRand j)
    let aggRandBase : Fin dNew → Fin q :=
      sumShamirRand q hqp dNew ((contReshareItems ++ enterItems).map Prod.snd)
    let aggRandRefreshed : Fin dNew → Fin q :=
      refreshShamirRand q hqp aggRandBase refreshes
    let newShareAt (alpha' : Nat) : Nat :=
      ((continuing.map fun c =>
          (quorumOld.map fun p =>
            shamirShareMod q dNew
              ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q)
              (reshareRand c p) alpha').sum % q).sum +
       (entering.map fun j => shamirShareMod q dNew (sOf j) (enterRand j) alpha').sum +
       (refreshes.map fun z => shamirShareMod q dNew 0 z alpha').sum) % q
    (∀ alpha' : Nat, newShareAt alpha' = shamirShareMod q dNew newSecret aggRandRefreshed alpha') ∧
    (quorumNew.map fun p => (p.2 * newShareAt p.1) % q).sum % q = newSecret % q := by
  intro hqp newSecret contReshareItems enterItems aggRandBase aggRandRefreshed newShareAt
  have hcont_secret : (contReshareItems.map Prod.fst).sum % q = (continuing.map sOf).sum % q := by
    dsimp only [contReshareItems]
    induction continuing with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                 List.map_map]
      have hfst : (Prod.fst ∘ fun p : Nat × Nat =>
          ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q, reshareRand c p)) =
          (fun p : Nat × Nat => (p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q) := rfl
      rw [hfst, Nat.add_mod, ih,
          lagrange_reconstruct_shamir hq dOld (sOf c) (oldBackupRand c) quorumOld hOldMom,
          ← Nat.add_mod]
  have hbase_secret : ((contReshareItems ++ enterItems).map Prod.fst).sum % q = newSecret % q := by
    dsimp only [newSecret, enterItems]
    rw [List.map_append, List.sum_append, List.map_map, Nat.add_mod, hcont_secret, ← Nat.add_mod]
    rfl
  have hshare_eq : ∀ alpha' : Nat,
      newShareAt alpha' = shamirShareMod q dNew newSecret aggRandRefreshed alpha' := by
    intro alpha'
    have href := (proactive_zero_sum_refresh_preserves_key hq dNew newSecret aggRandBase refreshes).2 alpha'
    rw [href]
    have hmod_s : shamirShareMod q dNew newSecret aggRandBase alpha' =
        shamirShareMod q dNew ((contReshareItems ++ enterItems).map Prod.fst).sum aggRandBase alpha' := by
      unfold shamirShareMod evalMod
      rw [hbase_secret]
    rw [hmod_s]
    have hsum := shamirShareMod_sum_list hqp dNew (contReshareItems ++ enterItems) alpha'
    dsimp only [aggRandBase]
    rw [hsum, List.map_append, List.sum_append]
    have hcont_share :
        (contReshareItems.map fun it => shamirShareMod q dNew it.1 it.2 alpha').sum % q =
        (continuing.map fun c =>
          (quorumOld.map fun p =>
            shamirShareMod q dNew
              ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q)
              (reshareRand c p) alpha').sum % q).sum % q := by
      suffices hgen : ∀ l : List SeatId,
          ((l.flatMap fun c =>
              quorumOld.map fun p =>
                ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q, reshareRand c p)).map
            fun it => shamirShareMod q dNew it.1 it.2 alpha').sum % q =
          (l.map fun c =>
            (quorumOld.map fun p =>
              shamirShareMod q dNew
                ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q)
                (reshareRand c p) alpha').sum % q).sum % q from
        hgen continuing
      intro l
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                   List.map_map]
        have hcomp : ((fun it : Nat × (Fin dNew → Fin q) => shamirShareMod q dNew it.1 it.2 alpha') ∘
            fun p : Nat × Nat => ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q, reshareRand c p)) =
            (fun p : Nat × Nat =>
              shamirShareMod q dNew
                ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q)
                (reshareRand c p) alpha') := rfl
        rw [hcomp, Nat.add_mod, ih, Nat.add_mod_mod]
    have henter_share :
        (enterItems.map fun it => shamirShareMod q dNew it.1 it.2 alpha').sum =
        (entering.map fun j => shamirShareMod q dNew (sOf j) (enterRand j) alpha').sum := by
      dsimp only [enterItems]; rw [List.map_map]; rfl
    dsimp only [newShareAt]
    rw [henter_share]
    generalize (continuing.map fun c =>
          (quorumOld.map fun p =>
            shamirShareMod q dNew
              ((p.2 * shamirShareMod q dOld (sOf c) (oldBackupRand c) p.1) % q)
              (reshareRand c p) alpha').sum % q).sum = C_sum at hcont_share ⊢
    generalize (contReshareItems.map fun it => shamirShareMod q dNew it.1 it.2 alpha').sum = R_sum at hcont_share ⊢
    generalize (entering.map fun j => shamirShareMod q dNew (sOf j) (enterRand j) alpha').sum = E_sum
    generalize (refreshes.map fun z => shamirShareMod q dNew 0 z alpha').sum = Z_sum
    rw [Nat.mod_add_mod, Nat.add_mod (C_sum + E_sum), Nat.add_mod C_sum E_sum, ← hcont_share,
        ← Nat.add_mod R_sum E_sum, ← Nat.add_mod (R_sum + E_sum)]
  refine ⟨hshare_eq, ?_⟩
  have hcongr : (quorumNew.map fun p => (p.2 * newShareAt p.1) % q).sum % q =
      (quorumNew.map fun p => (p.2 * shamirShareMod q dNew newSecret aggRandRefreshed p.1) % q).sum % q := by
    apply sum_map_nat_mod_congr q
    intro p _; rw [hshare_eq p.1]
  rw [hcongr]
  exact lagrange_reconstruct_shamir hq dNew newSecret aggRandRefreshed quorumNew hNewMom

/-! ### Delivery at the epoch boundary and opening the first batch -/

/-- Seat numbers here are evaluation points. The old and new quorums may differ
and need not include all continuing seats. -/
structure Rotation (dOld dNew : Nat) where
  continuing : List SeatId
  exiting : List SeatId
  entering : List SeatId
  old : List SeatId
  next : List SeatId
  oldMembers : ∀ i ∈ old, i ∈ continuing ++ exiting
  newMembers : ∀ i ∈ next, i ∈ continuing ++ entering
  oldDistinct : old.Nodup
  newDistinct : next.Nodup
  oldSize : old.length = dOld + 1
  newSize : next.length = dNew + 1

variable {dOld dNew q : Nat} {r : Rotation dOld dNew}

/-- The polynomials newly sampled for one CRT limb at one NTT coordinate. -/
@[ext] structure DealerCoins (q d : Nat) where
  reshare : SeatId → (Nat × Nat) → Fin d → Fin q
  entrant : SeatId → Fin d → Fin q

/-- Fixed backup and refresh coins. The same quorum members have different
interpolation weights in the two CRT limbs. -/
structure Handover (r : Rotation dOld dNew) (q : Nat) where
  oldWeight : SeatId → Nat
  newWeight : SeatId → Nat
  oldMom : LagrangeMomentsAtZero q dOld (r.old.map fun i => (i, oldWeight i))
  newMom : LagrangeMomentsAtZero q dNew (r.next.map fun i => (i, newWeight i))
  backup : SeatId → Fin dOld → Fin q
  refresh : List (Fin dNew → Fin q)

def Rotation.secret (r : Rotation dOld dNew) (s : SeatId → Nat) : Nat :=
  (r.continuing.map s).sum + (r.entering.map s).sum

def Handover.weighted (h : Handover r q) (s : SeatId → Nat) (c : SeatId) (p : Nat × Nat) : Nat :=
  (p.2 * shamirShareMod q dOld (s c) (h.backup c) p.1) % q

/-- What the new seat at α receives from each member of the old quorum
for each continuing dealer, even those who do not post a packet themselves. -/
def Handover.packets (h : Handover r q) (s : SeatId → Nat) (coins : DealerCoins q dNew)
    (α : Nat) (c : SeatId) : List Nat :=
  (r.old.map fun i => (i, h.oldWeight i)).map fun p =>
    shamirShareMod q dNew (h.weighted s c p) (coins.reshare c p) α

def Rotation.deals (r : Rotation dOld dNew) (s : SeatId → Nat) (coins : DealerCoins q dNew)
    (α : Nat) : List Nat :=
  r.entering.map fun j => shamirShareMod q dNew (s j) (coins.entrant j) α

/-- The new share is assembled from the received evaluations, never from
a supplied aggregate polynomial. -/
def Handover.shareAt (h : Handover r q) (s : SeatId → Nat) (coins : DealerCoins q dNew) (α : Nat) : Nat :=
  ((r.continuing.map fun c => (h.packets s coins α c).sum % q).sum +
    (r.deals s coins α).sum +
    (h.refresh.map fun z => shamirShareMod q dNew 0 z α).sum) % q

def Handover.recover (h : Handover r q) (s : SeatId → Nat) (coins : DealerCoins q dNew) : Nat :=
  ((r.next.map fun i => (i, h.newWeight i)).map fun p => (p.2 * h.shareAt s coins p.1) % q).sum % q

theorem Handover.recover_eq (h : Handover r q) (hq : 1 < q) (s : SeatId → Nat)
    (coins : DealerCoins q dNew) : h.recover s coins = r.secret s % q :=
  (handover_reconstructs hq dOld dNew s h.backup r.continuing r.entering _ h.oldMom
    coins.reshare coins.entrant h.refresh _ h.newMom).2

/-- Receipt times of complete pre-ROLL packets (including refreshes) and
of the first batch replies. Missing packets have no receipt time. -/
structure Delivery where
  roll : Nat
  offline : List SeatId
  posted : SeatId → Option Nat
  replied : SeatId → Option Nat

def Rotation.senders (r : Rotation dOld dNew) : List SeatId := r.old ++ r.entering

def Rotation.ready (r : Rotation dOld dNew) (d : Delivery) : Bool :=
  (r.senders.all fun i => !(d.offline.contains i) && (d.posted i).any (· < d.roll)) &&
  (r.next.all fun i => !(d.offline.contains i) && d.replied i == some (d.roll + 1))

theorem Rotation.ready_iff (r : Rotation dOld dNew) (d : Delivery) :
    r.ready d = true ↔
    (∀ i ∈ r.senders, i ∉ d.offline ∧ ∃ t, d.posted i = some t ∧ t < d.roll) ∧
    (∀ i ∈ r.next, i ∉ d.offline ∧ d.replied i = some (d.roll + 1)) := by
  have post (i : SeatId) : ((d.posted i).any (· < d.roll)) = true ↔
      ∃ t, d.posted i = some t ∧ t < d.roll := by
    cases d.posted i <;> simp
  simp [Rotation.ready, List.all_eq_true, post]

/-- All 25 × 256 coordinates use the same roster and delivery schedule. -/
structure Limb (r : Rotation dOld dNew) (q : Nat) where
  handover : Handover r q
  secrets : SeatId → Nat
  coins : DealerCoins q dNew

structure RotationKeys (r : Rotation dOld dNew) where
  lo : Fin flowRank → Fin 256 → Limb r q0
  hi : Fin flowRank → Fin 256 → Limb r q1

/-- Two descriptions of the key used in the decryption equation. Both are
proof quantities. The batch step uses the sum of partial decryptions. -/
def RotationKeys.target (k : RotationKeys r) : CrtVecFlow := fun i j =>
  (r.secret (k.lo i j).secrets % q0, r.secret (k.hi i j).secrets % q1)

def RotationKeys.quorumSum (k : RotationKeys r) : CrtVecFlow := fun i j =>
  ((k.lo i j).handover.recover (k.lo i j).secrets (k.lo i j).coins,
   (k.hi i j).handover.recover (k.hi i j).secrets (k.hi i j).coins)

theorem RotationKeys.quorumSum_eq (k : RotationKeys r) : k.quorumSum = k.target := by
  funext i j
  exact Prod.ext ((k.lo i j).handover.recover_eq (by decide) _ _)
    ((k.hi i j).handover.recover_eq (by decide) _ _)

open MultiVenueSuperposition (SuperpositionOrder VenueCount Narrow venueSchedules noiseSum
  keyMask crtVecSumBatch decodeAggregate extractVenue slotOf flowMaxAggregateLots
  superposition_extracts_exact_per_venue_excess_demand)

/-- Multiply one new seat's actual refreshed share by its interpolation weight. -/
def Limb.weightedShare (x : Limb r q) (a : SeatId) : Nat :=
  (x.handover.newWeight a * x.handover.shareAt x.secrets x.coins a) % q

def RotationKeys.weightedShare (k : RotationKeys r) (a : SeatId) : CrtVecFlow := fun i j =>
  ((k.lo i j).weightedShare a, (k.hi i j).weightedShare a)

private theorem sum_at (f : SeatId → CrtVecFlow) (l : List SeatId) (i : Fin flowRank) (j : Fin 256) :
    sumVecList (l.map f) i j =
      ((l.map fun a => (f a i j).1).sum % q0, (l.map fun a => (f a i j).2).sum % q1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, sumVecList, crtVecAdd, crtAdd, ih, Nat.add_mod_mod]

private theorem weighted_sum (k : RotationKeys r) :
    sumVecList (r.next.map k.weightedShare) = k.quorumSum := by
  funext i j
  rw [sum_at]
  simp only [RotationKeys.quorumSum, Handover.recover, List.map_map, Function.comp_def] <;> rfl

private theorem keyMask_sum_left (u : CrtVecFlow) : ∀ l : List CrtVecFlow,
    crtSumBatch (l.map fun x => keyMask x u) = keyMask (sumVecList l) u := by
  have add (x y : CrtVecFlow) :
      keyMask (crtVecAdd x y) u = crtAdd (keyMask x u) (keyMask y u) := by
    unfold keyMask crtVecAdd
    rw [crtDot_add_left, crtIntt256_add]
  intro l
  induction l with
  | nil =>
    let z : CrtVecFlow := crtVecZero
    let a := keyMask z u
    have canon := MultiVenueSuperposition.keyMask_canonical z u
    have eq : crtAdd crtZero a = crtAdd a a := by
      rw [crtAdd_comm crtZero, crtAdd_zero_right a canon]
      exact add z z
    change crtZero = a
    rw [← crtSub_add_cancel_right crtZero a (by intro i; show 0 < q0 ∧ 0 < q1; decide),
      eq, crtSub_add_cancel_right a a canon]
  | cons x l ih => rw [List.map_cons, crtSumBatch, ih, sumVecList, add]

/-- Each seat's reply is a partial decryption of the aggregate. The combiner
adds those replies, without reading any individual share or recovering the key. -/
def RotationKeys.combined (k : RotationKeys r) (u : CrtVecFlow) : CrtPoly :=
  crtSumBatch (r.next.map fun a => keyMask (k.weightedShare a) u)

theorem RotationKeys.combined_eq (k : RotationKeys r) (u : CrtVecFlow) :
    k.combined u = keyMask k.target u := by
  have folded := keyMask_sum_left u (r.next.map k.weightedShare)
  rw [weighted_sum, k.quorumSum_eq, List.map_map] at folded
  exact folded

/-- Both limbs of one dealer's contribution at every matrix coordinate. -/
def RotationKeys.contribution (k : RotationKeys r) (a : SeatId) : CrtVecFlow := fun i j =>
  ((k.lo i j).secrets a, (k.hi i j).secrets a)

/-- The public delta update and the partial decryptions use the same key.
The subtraction removes the exiting list's contributions. The old quorum
can still use backups held by those seats to reshare continuing dealers. -/
theorem RotationKeys.public_transition (k : RotationKeys r)
    (aHat : Fin flowRank → CrtVecFlow) (e b : SeatId → CrtVecFlow)
    (posted : ∀ a ∈ r.continuing ++ r.entering,
      b a = crtVecAdd (crtMatTransposeVec aHat (k.contribution a)) (e a)) :
    applyEpochHandoverPubKey (aggVec b (r.continuing ++ r.exiting)) b r.entering r.exiting =
      crtVecAdd (crtMatTransposeVec aHat k.quorumSum) (aggVec e (r.continuing ++ r.entering)) ∧
    ∀ u, k.combined u = keyMask k.quorumSum u := by
  have agree : aggVec k.contribution (r.continuing ++ r.entering) = k.target := by
    funext i j
    rw [aggVec, sum_at]
    simp only [RotationKeys.target, Rotation.secret, RotationKeys.contribution, List.map_append, List.sum_append]
  obtain ⟨delta, law, _⟩ := delta_handover_key_homomorphism aHat k.contribution e b
    _ _ r.continuing r.exiting r.entering (.refl _) (.refl _) posted 1
  rw [agree] at law
  rw [k.quorumSum_eq]
  exact ⟨delta.trans law, k.combined_eq⟩

/-- The public aggregate of ciphertexts, together with the combined flood
used in the committee's partial decryption. -/
structure FirstBatch where
  u : CrtVecFlow
  w : CrtPoly
  flood : Fin 256 → Int

def FirstBatch.ofOrders {V : Nat} (orders : List (SuperpositionOrder V))
    (flood : Fin 256 → Int) : FirstBatch :=
  ⟨crtVecSumBatch (orders.map (·.u)), crtSumBatch (orders.map (·.w)), flood⟩

/-- The combiner uses only the replies of the available quorum. A missing
reply blocks it even if the timing record says the seat answered. -/
def FirstBatch.openReplies (b : FirstBatch) (r : Rotation dOld dNew) (d : Delivery)
    (slot : Nat) (reply : SeatId → Option CrtPoly) : Option FlowStepSchedule := do
  if slot = d.roll + 1 ∧ r.ready d = true then
    let masks ← r.next.mapM reply
    return decodeAggregate (crtSub b.w (crtAdd (crtSumBatch masks) (encodeIntPoly b.flood)))
  else none

/-- The ideal opening for correctly computed partial decryptions. -/
def FirstBatch.openAt (b : FirstBatch) (k : RotationKeys r) (d : Delivery) (slot : Nat) :
    Option FlowStepSchedule :=
  if slot = d.roll + 1 ∧ r.ready d = true then
    some (decodeAggregate (crtSub b.w (crtAdd (k.combined b.u) (encodeIntPoly b.flood))))
  else none

theorem FirstBatch.replies_eq (b : FirstBatch) (k : RotationKeys r) (d : Delivery) (slot : Nat)
    (reply : SeatId → Option CrtPoly)
    (valid : ∀ a ∈ r.next, reply a = some (keyMask (k.weightedShare a) b.u)) :
    b.openReplies r d slot reply = b.openAt k d slot := by
  have collect : ∀ l : List SeatId, (∀ a ∈ l, reply a = some (keyMask (k.weightedShare a) b.u)) →
      l.mapM reply = some (l.map fun a => keyMask (k.weightedShare a) b.u) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.mapM_cons, h a List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      rfl
  unfold FirstBatch.openReplies FirstBatch.openAt
  rw [collect r.next valid]
  split <;> rfl

/-- At this slot the aggregate opens, the venue extracts exactly its own
schedule, and the tick clears that schedule. -/
def FirstBatch.ClearedAt {V : Nat} (b : FirstBatch) (k : RotationKeys r) (d : Delivery)
    (slot : Nat) (v : Fin V) (agg : FlowStepSchedule) (tick : Fin 128) : Prop :=
  (b.openAt k d slot).map (extractVenue V v.val) = some agg ∧ FlowKeeperSettle.Clears agg tick

/-- Pre-ROLL delivery by the old quorum and entrants, followed by the new
quorum's first-slot replies, suffices to open the batch and clear each venue
in the first slot. No response by another continuing seat is needed.
The hypotheses on ciphertexts, lots and noise are those of the batch decoder. -/
theorem zero_downtime_under_offline_continuing_seats
    (k : RotationKeys r) (d : Delivery)
    (posted : ∀ i ∈ r.senders, i ∉ d.offline ∧ ∃ t, d.posted i = some t ∧ t < d.roll)
    (replied : ∀ i ∈ r.next, i ∉ d.offline ∧ d.replied i = some (d.roll + 1))
    {V : Nat} (hv : VenueCount V) (orders : List (SuperpositionOrder V)) (flood : Fin 256 → Int)
    (narrow : ∀ o ∈ orders, Narrow V o.sched)
    (decrypts : ∀ o ∈ orders, o.Decrypts k.target)
    (volume : ∀ i, slotOf (sumSchedules (orders.map (·.wide))) i ≤ flowMaxAggregateLots)
    (noise : ∀ i, -((flowDelta / 2 : Nat) : Int) ≤ noiseSum orders i - flood i ∧
      noiseSum orders i - flood i < ((flowDelta / 2 : Nat) : Int)) :
    let batch := FirstBatch.ofOrders orders flood
    k.quorumSum = k.target ∧
    (∀ reply : SeatId → Option CrtPoly,
      (∀ a ∈ r.next, reply a = some (keyMask (k.weightedShare a) batch.u)) →
      batch.openReplies r d (d.roll + 1) reply = some (sumSchedules (orders.map (·.wide)))) ∧
    batch.openAt k d (d.roll + 1) = some (sumSchedules (orders.map (·.wide))) ∧
    ∀ v : Fin V,
      let agg := sumSchedules (venueSchedules v orders)
      ∃ tick, batch.ClearedAt k d (d.roll + 1) v agg tick ∧
        ∀ u, min (buyDemandByTick agg u) (sellSupplyByTick agg u) ≤
          min (buyDemandByTick agg tick) (sellSupplyByTick agg tick) := by
  intro batch
  have decoded := superposition_extracts_exact_per_venue_excess_demand hv k.target orders
    narrow decrypts flood volume noise
  have first : batch.openAt k d (d.roll + 1) = some (sumSchedules (orders.map (·.wide))) := by
    unfold FirstBatch.openAt
    rw [if_pos ⟨rfl, (r.ready_iff d).mpr ⟨posted, replied⟩⟩, k.combined_eq]
    exact congrArg some decoded.1
  refine ⟨k.quorumSum_eq, fun reply valid => (batch.replies_eq k d _ reply valid).trans first, first, ?_⟩
  intro v agg
  obtain ⟨tick, clear⟩ := FlowKeeperSettle.clearing_tick_exists agg
  refine ⟨tick, ⟨?_, clear⟩, FlowKeeperSettle.clears_most (l := venueSchedules v orders) clear⟩
  rw [first, Option.map_some]
  exact congrArg some ((congrArg (extractVenue V v.val) decoded.1.symm).trans (decoded.2 v).1)

/-- Shift each independently drawn polynomial according to *its* two
constant terms, including those obtained by weighting the old backups. -/
def Handover.shift (h : Handover r q) (hq : 1 < q) (invs : List Nat) (s₀ s₁ : SeatId → Nat)
    (coins : DealerCoins q dNew) : DealerCoins q dNew where
  reshare c p := shiftShamirRand q hq invs (h.weighted s₀ c p) (h.weighted s₁ c p) (coins.reshare c p)
  entrant i := shiftShamirRand q hq invs (s₀ i) (s₁ i) (coins.entrant i)

/-- The bijection acts on the coins of the actual resharing packets and
entering deals. For a coalition of at most 2f new recipients, every received
evaluation and the refreshed output share agree, while the two quorums
reconstruct their respective next secrets. The fixed backup and refresh
coins may be arbitrary. This describes recipient views in the new epoch. -/
theorem handover_2f_collusion_hiding_preserved
    {fNew : Nat} {rot : Rotation dOld (2 * fNew)} (h : Handover rot q)
    (hq : 1 < q) (alphas invs : List Nat)
    (hlen : alphas.length = invs.length) (size : invs.length ≤ 2 * fNew)
    (units : ∀ p ∈ alphas.zip invs, (p.2 * p.1) % q = 1)
    (s₀ s₁ : SeatId → Nat) :
    let fwd := h.shift hq invs s₀ s₁
    let bwd := h.shift hq invs s₁ s₀
    Function.LeftInverse bwd fwd ∧ Function.RightInverse bwd fwd ∧
    ∀ coins, h.recover s₀ coins = rot.secret s₀ % q ∧
      h.recover s₁ (fwd coins) = rot.secret s₁ % q ∧
      ∀ α ∈ alphas,
        (∀ c ∈ rot.continuing, h.packets s₁ (fwd coins) α c = h.packets s₀ coins α c) ∧
        rot.deals s₁ (fwd coins) α = rot.deals s₀ coins α ∧
        h.shareAt s₁ (fwd coins) α = h.shareAt s₀ coins α := by
  intro fwd bwd
  have shift := flow_2f_collusion_view_hiding_bijection hq fNew alphas invs hlen size units
  refine ⟨?_, ?_, fun coins => ⟨h.recover_eq hq _ _, h.recover_eq hq _ _, ?_⟩⟩
  · intro coins
    apply DealerCoins.ext
    · funext c p
      exact (shift (h.weighted s₀ c p) (h.weighted s₁ c p)).1 _
    · funext i
      exact (shift (s₀ i) (s₁ i)).1 _
  · intro coins
    apply DealerCoins.ext
    · funext c p
      exact (shift (h.weighted s₀ c p) (h.weighted s₁ c p)).2.1 _
    · funext i
      exact (shift (s₀ i) (s₁ i)).2.1 _
  · intro α ha
    have packets : h.packets s₁ (fwd coins) α = h.packets s₀ coins α := by
      funext c
      apply List.map_congr_left
      intro p _
      exact (shift (h.weighted s₀ c p) (h.weighted s₁ c p)).2.2 _ α ha
    have deals : rot.deals s₁ (fwd coins) α = rot.deals s₀ coins α := by
      apply List.map_congr_left
      intro i _
      exact (shift (s₀ i) (s₁ i)).2.2 _ α ha
    refine ⟨fun c _ => congrFun packets c, deals, ?_⟩
    simp only [Handover.shareAt, packets, deals]

namespace RotationExample

/-- Seat 4 stays offline. Seat 5 enters and seat 6 exits. -/
def rot : Rotation 2 2 where
  continuing := [1, 2, 3, 4]
  exiting := [6]
  entering := [5]
  old := [1, 2, 3]
  next := [1, 2, 3]
  oldMembers := by simp
  newMembers := by simp
  oldDistinct := by decide
  newDistinct := by decide
  oldSize := rfl
  newSize := rfl

def times (arrival : Nat) : Delivery where
  roll := 10
  offline := [4]
  posted := fun i => if i = 4 then none else some (if i = 5 then arrival else 8)
  replied := fun i => if i = 4 then none else some 11

/-- The continuing dealer's absence is harmless. Moving the entering packet
from the preceding slot to ROLL prevents every first-slot clearing. -/
#tooth late_packet_blocks_first_batch :
    rot.ready (times 9) = true ∧
    ∀ (k : RotationKeys rot) (b : FirstBatch), b.openAt k (times 10) 11 = none := by
  refine ⟨by decide, fun k b => ?_⟩
  have no : rot.ready (times 10) = false := by decide
  simp [FirstBatch.openAt, no]

/-- Even at a ready slot, replies from other seats cannot replace seat 2. -/
#tooth missing_reply_blocks_opening :
    ∀ (b : FirstBatch) (reply : SeatId → Option CrtPoly), reply 2 = none →
      b.openReplies rot (times 9) 11 reply = none := by
  intro b reply missing
  have ready : rot.ready (times 9) = true := by decide
  unfold FirstBatch.openReplies
  rw [if_pos ⟨rfl, ready⟩]
  change (do
    let masks ← [1, 2, 3].mapM reply
    pure (decodeAggregate (crtSub b.w (crtAdd (crtSumBatch masks) (encodeIntPoly b.flood))))) = none
  rw [List.mapM_cons, List.mapM_cons, missing]
  cases reply 1 <;> rfl

private def limb (hq : 1 < q)
    (mom : LagrangeMomentsAtZero q 2 [(1, 3), (2, q - 3), (3, 1)]) : Limb rot q where
  handover := {
    oldWeight := fun i => if i = 1 then 3 else if i = 2 then q - 3 else 1
    newWeight := fun i => if i = 1 then 3 else if i = 2 then q - 3 else 1
    oldMom := mom
    newMom := mom
    backup := fun _ _ => ⟨0, by omega⟩
    refresh := [fun _ => ⟨1, hq⟩] }
  secrets i := if i = 4 then 1 else 0
  coins := ⟨fun _ _ _ => ⟨0, by omega⟩, fun _ _ => ⟨0, by omega⟩⟩

def keys : RotationKeys rot where
  lo _ _ := limb (by decide) three_seats_have_moments
  hi _ _ := limb (by decide) {
    sum_weights := by decide
    vanish_powers := by
      intro e lo hi
      rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;> decide }

def order : SuperpositionOrder 1 :=
  let sched : FlowStepSchedule := ⟨fun _ => 1, fun _ => 1⟩
  let u : CrtVecFlow := fun _ _ => (1, 1)
  ⟨0, sched, u, crtAdd (crtAdd (keyMask keys.target u) (encodeIntPoly (fun _ => 0)))
    (encodeScaledSchedule (MultiVenueSuperposition.embedVenue 1 0 sched)), fun _ => 0⟩

/-- With only the offline dealer contributing a nonzero secret, an actual
nonempty ciphertext batch still opens in the first slot and clears. -/
#tooth offline_dealer_first_slot :
    ∃ tick, (FirstBatch.ofOrders [order] (fun _ => 0)).ClearedAt keys (times 9) 11
      (0 : Fin 1) (sumSchedules (venueSchedules 0 [order])) tick := by
  have sent := (rot.ready_iff (times 9)).mp (by decide)
  have narrow : ∀ o ∈ [order], Narrow 1 o.sched := by
    intro o _
    constructor <;> intro j hj <;> change 128 ≤ j.val at hj <;> omega
  have decrypts : ∀ o ∈ [order], o.Decrypts keys.target := by
    intro o ho
    obtain rfl := List.mem_singleton.mp ho
    rfl
  have volume : ∀ i, slotOf (sumSchedules ([order].map (·.wide))) i ≤ flowMaxAggregateLots := by
    intro i
    simp only [List.map_cons, List.map_nil, slotOf, sumSchedules, SuperpositionOrder.wide,
      MultiVenueSuperposition.embedVenue, MultiVenueSuperposition.embedSteps, order, flowMaxAggregateLots]
    split <;> split <;> decide
  have noise : ∀ i, -((flowDelta / 2 : Nat) : Int) ≤ noiseSum [order] i - 0 ∧
      noiseSum [order] i - 0 < ((flowDelta / 2 : Nat) : Int) := by
    intro i
    change -((flowDelta / 2 : Nat) : Int) ≤ 0 ∧ (0 : Int) < ((flowDelta / 2 : Nat) : Int)
    decide
  obtain ⟨tick, step, _⟩ := (zero_downtime_under_offline_continuing_seats keys (times 9)
    sent.1 sent.2 (V := 1) (.inl rfl) [order] (fun _ => 0) narrow decrypts volume noise).2.2.2 0
  exact ⟨tick, step⟩

private theorem moments : LagrangeMomentsAtZero 7 2 [(1, 3), (2, 4), (3, 1)] where
  sum_weights := by decide
  vanish_powers e lo hi := by
    rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;> decide

def transition : Handover rot 7 := (limb (by decide) moments).handover

/-- Change only the offline dealer's secret. Its contribution reaches the
new quorum, and omitting the coin shift changes the observed share. -/
#tooth offline_contribution_needs_resharing_shift :
    let x : SeatId → Nat := fun _ => 0
    let y : SeatId → Nat := fun i => if i = 4 then 1 else 0
    let coins : DealerCoins 7 2 := ⟨fun _ _ _ => 0, fun _ _ => 0⟩
    let shifted := transition.shift (by decide) [1, 4] x y coins
    transition.recover x coins = 0 ∧ transition.recover y shifted = 1 ∧
    transition.shareAt y coins 1 ≠ transition.shareAt x coins 1 ∧
    transition.shareAt y shifted 1 = transition.shareAt x coins 1 := by
  intro x y coins shifted
  have hide := handover_2f_collusion_hiding_preserved (fNew := 1) transition (by decide)
    [1, 2] [1, 4] rfl (by decide) (by simp) x y
  obtain ⟨zero, one, view⟩ := hide.2.2 coins
  refine ⟨zero, one, ?_, (view 1 (by simp)).2.2⟩
  unfold x y coins
  decide +kernel

end RotationExample

/-! ## 6. Concrete Rust-Lean KATs & `#tooth` Refusal Theorems -/

/-- Exact Rust-Lean Galois KAT pinned against `flow_handover::tests::galois_automorphism_homomorphism_norm_and_ntt_intertwining_kat`. -/
theorem rust_galois_kat_agreement :
    venueGaloisExp 0 = 1 ∧
    venueGaloisExp 1 = 5 ∧
    venueGaloisExp 2 = 25 ∧
    venueGaloisExp 3 = 125 ∧
    venueGaloisExp 4 = 113 ∧
    galoisInv512 5 = 205 ∧
    galoisInv512 25 = 41 ∧
    (galoisNttPerm 5 ⟨0, by decide⟩).val = 64 ∧
    (galoisNttPerm 5 ⟨1, by decide⟩).val = 65 := by
  decide

/-- No two of the 128 venue exponents give the same automorphism: they differ on the monomial `X`. -/
theorem venue_automorphisms_distinct (v1 v2 : Fin 128)
    (h : galoisAutoInt (venueGaloisExp v1.val) (fun u => if u = ⟨1, by decide⟩ then 1 else 0) =
      galoisAutoInt (venueGaloisExp v2.val) (fun u => if u = ⟨1, by decide⟩ then 1 else 0)) : v1 = v2 := by
  apply venueGaloisExp_inj_128
  have h1 := galoisAutoInt_monomial (venueGaloisExp v1.val) (venueGaloisExp_odd _) ⟨1, by decide⟩
  have h2 := galoisAutoInt_monomial (venueGaloisExp v2.val) (venueGaloisExp_odd _) ⟨1, by decide⟩
  have lt1 := venueGaloisExp_lt v1.val
  have lt2 := venueGaloisExp_lt v2.val
  have hx := congrFun (h1.symm.trans (h.trans h2)) (galoisIdx (venueGaloisExp v1.val) ⟨1, by decide⟩)
  generalize venueGaloisExp v1.val = a at hx lt1 ⊢
  generalize venueGaloisExp v2.val = b at hx lt2 ⊢
  by_cases he : galoisIdx a ⟨1, by decide⟩ = galoisIdx b ⟨1, by decide⟩
  · have hm : (1 * a) % 256 = (1 * b) % 256 := congrArg Fin.val he
    by_cases ha : (1 * a) % 512 < 256 <;> by_cases hb : (1 * b) % 512 < 256 <;>
      simp only [he, ha, hb, ite_true, ite_false] at hx <;> omega
  · simp only [he, ite_true, ite_false] at hx
    split at hx <;> omega

/-- `#tooth` theorem: omitting an exiting seat's nonzero contribution `b_exit` from
    `applyEpochHandoverPubKey` produces a strictly different epoch key (no vacuous no-op handover). -/
theorem tooth_omitting_exiting_subtraction_changes_key :
    let b0 : CrtPoly := fun _ => (1, 1)
    let bExit : CrtVecFlow := fun _ => b0
    let bOf : SeatId → CrtVecFlow := fun _ => bExit
    applyEpochHandoverPubKey (aggVec bOf [0, 1]) bOf [] [1] ≠ aggVec bOf [0, 1] := by
  intro b0 bExit bOf h
  have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
  have hne : (applyEpochHandoverPubKey (aggVec bOf [0, 1]) bOf [] [1] ⟨0, by decide⟩ ⟨0, by decide⟩).1 ≠
      (aggVec bOf [0, 1] ⟨0, by decide⟩ ⟨0, by decide⟩).1 := by
    decide
  exact hne (congrArg Prod.fst h00)

/-- The dimension of the actual handover types, with the same transform on
    all 25 components of the secret and of every matrix row. -/
theorem handover_rank_and_dimension (A : Fin flowRank → CrtVecFlow) (s : CrtVecFlow) (k : Nat) :
    flowRank = 25 ∧ flowRank * 256 = 6400 ∧
    galoisNttVec k (crtMatTransposeVec A s) =
      crtMatTransposeVec (galoisNttMat k A) (galoisNttVec k s) :=
  ⟨rfl, rfl, rfl⟩

#assert_std_axioms
  galoisInv512_spec
  galoisInv512_odd
  galoisInv512_invol
  venueGaloisExp_odd
  venueGaloisExp_lt
  venueGaloisExp_mul_inv
  venueGaloisExp_inj_128
  galoisAutoInt_monomial
  galoisAutoInt_add
  galoisAutoInt_one
  galoisAutoInt_mul
  galoisAutoInt_inv
  automorphism_preserves_norm_bound
  encodeIntPoly_galoisAuto
  ntt256_eq_polyEval
  ntt256_galoisAuto
  crtNtt256_galoisAuto
  crtIntt256_galoisNtt
  ntt256_negacyclicMul
  automorphism_ring_hom
  galoisNtt_shamir_commutes
  venue_key_derivation_sound
  delta_handover_key_homomorphism
  proactive_zero_sum_refresh_preserves_key
  lagrange_reconstruct_shamir
  handover_reconstructs
  Handover.recover_eq
  Rotation.ready_iff
  RotationKeys.quorumSum_eq
  RotationKeys.combined_eq
  RotationKeys.public_transition FirstBatch.replies_eq RotationExample.missing_reply_blocks_opening
  RotationExample.offline_dealer_first_slot
  RotationExample.late_packet_blocks_first_batch
  RotationExample.offline_contribution_needs_resharing_shift
  zero_downtime_under_offline_continuing_seats
  handover_2f_collusion_hiding_preserved
  rust_galois_kat_agreement
  venue_automorphisms_distinct
  three_seats_have_moments
  tooth_omitting_exiting_subtraction_changes_key
  handover_rank_and_dimension

end PanZk.Pool.FlowSilentHandover
