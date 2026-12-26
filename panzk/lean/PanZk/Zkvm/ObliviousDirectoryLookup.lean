-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import PanZk.Zkvm.ObliviousDirectoryAccount

/-!
# What a reader of the directory of names does: derive the key, fetch the record, resolve the name

The account and its steps are `PanZk.Zkvm.ObliviousDirectoryAccount`. This module is Pillars II, III and V.1 of
`docs/design/oblivious-naming-and-custody.md`: models over `Nat` and `Int` of what a client does around that account.
The Rust prototypes are `oblivious_naming::{toprf, vpir, living}`; nothing here is yet a refinement of that code.

1. **The key of a low-entropy handle** comes from a `(t, N)` lattice TOPRF with short reconstruction weights.
   - `Request.admitted_request_sound` gives the bounded relation under an explicit extraction obligation.
   - `Request.two_accepted_roundings` checks the margin at the observed residues for the actual odd q.
   - `short_coeff_toprf_noise_bounded_no_wrap` covers the special case of equally spaced exact centres.
   - `tooth_naive_shamir_lagrange_overflows_q61`: modular Lagrange weights turn one unit of error into `2^60 + 1`.
   - `tooth_naive_shamir_lwr_codeword_decodes_in_one_release`: without smudging, the rounded shares of one evaluation
     by eight seats name the key exactly; by four seats they leave five candidates.
2. **The record is fetched by `vPIR`** and the response is checked before it is decrypted.
   - `vpirPreDecryptVerify_completeness`: `wᵀ (M · q) ≡ (wᵀ M) · q (mod q)`, so an honest response passes.
   - `vpir_secret_probe_exact` and `vpir_deviation_accepted_iff` count acceptance for every fixed nonzero deviation.
   - `vpir_active_mirror_zero_selective_failure`: the accept bit is a function of the query ciphertext, so a mirror
     learns from it no more than from the ciphertext.
   - `tooth_post_decrypt_merkle_check_leaks_selective_failure_bit`: checking after decryption tells the mirror
     whether its corrupted row was the one asked for.
3. **The name resolves** through a `LivingPrincipalRecord` in the order local petname, edge name, directory name,
   direct key.
   - `local_petname_immune_to_directory_rename`, `tooth_directory_rename_spoof_blocked_by_local_petname`.
   - `subDirectoryMount_attenuates_opsMask`: a path of mounts never widens the rights of its root.
-/

namespace PanZk.Zkvm.ObliviousDirectoryLookup

open Dsig
open Dsig.Prelude.CountingGame (natAbsDiff)
open Dsig.Prelude.ProbabilisticRelationalHoare (Dist)
open PanZk.Zkvm.ObliviousDirectoryAccount (PrincipalPin)

set_option autoImplicit false

/-! ## 1. Deriving the key: short-coefficient lattice TOPRF algebra and rounding exactness -/

/-- Exact integer LWR rounding `⌊(p / q) · z⌉ mod p` implemented via `((2 * p * z + q) / (2 * q)) % p`. -/
def roundModP (q p z : Nat) : Nat :=
  ((2 * p * z + q) / (2 * q)) % p

/-- Sum of integer-weighted terms `∑_{i ∈ T} f i`. -/
def sumQuorum {α : Type} (T : List α) (f : α → Int) : Int :=
  T.foldr (fun i acc => f i + acc) 0

/-- Triangle / bounded-term inequality for `sumQuorum`: if `|f i| ≤ B` for every `i ∈ T`,
then `|∑_{i ∈ T} f i| ≤ |T| · B`. -/
theorem natAbs_sumQuorum_le {α : Type} (T : List α) (f : α → Int) (B : Nat)
    (hB : ∀ i ∈ T, (f i).natAbs ≤ B) :
    (sumQuorum T f).natAbs ≤ T.length * B := by
  induction T with
  | nil => simp [sumQuorum]
  | cons x xs ih =>
    have hx := hB x List.mem_cons_self
    have hxs := ih (fun i hi => hB i (List.mem_cons_of_mem _ hi))
    have hTri : (f x + sumQuorum xs f).natAbs ≤ (f x).natAbs + (sumQuorum xs f).natAbs :=
      Int.natAbs_add_le (f x) (sumQuorum xs f)
    show (f x + sumQuorum xs f).natAbs ≤ (xs.length + 1) * B
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Signed product bound: `|λ_i| ≤ B_λ` and `|e_i| ≤ B_err` imply `|λ_i · e_i| ≤ B_λ · B_err`. -/
theorem natAbs_mul_le {lam err : Int} {bLam bErr : Nat}
    (hL : lam.natAbs ≤ bLam) (hE : err.natAbs ≤ bErr) :
    (lam * err).natAbs ≤ bLam * bErr := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hL hE

/-- Embed a signed perturbation `δ` around an interior residue `center ∈ [0, q)` into `[0, q)`. -/
def addSignedModQ (q center : Nat) (delta : Int) : Nat :=
  (((center : Int) + delta) % (q : Int)).toNat

private theorem addSignedModQ_of_nonneg {q c : Nat} {e : Int}
    (h0 : 0 ≤ (c : Int) + e) (hq : (c : Int) + e < (q : Int)) :
    ((addSignedModQ q c e : Nat) : Int) = (c : Int) + e := by
  unfold addSignedModQ
  rw [Int.emod_eq_of_lt h0 hq]
  exact Int.toNat_of_nonneg h0

private theorem addSignedModQ_of_neg {q c : Nat} {e : Int}
    (h0 : (c : Int) + e < 0) (hq : 0 ≤ (c : Int) + e + (q : Int)) :
    ((addSignedModQ q c e : Nat) : Int) = (c : Int) + e + (q : Int) := by
  unfold addSignedModQ
  have hShift : ((c : Int) + e) % (q : Int) = ((c : Int) + e + 1 * (q : Int)) % (q : Int) :=
    (Int.add_mul_emod_self_right _ 1 _).symm
  have hlt : (c : Int) + e + (q : Int) < (q : Int) := by omega
  rw [hShift, Int.one_mul, Int.emod_eq_of_lt hq hlt]
  exact Int.toNat_of_nonneg hq

/-- A centre `m · Δ` moved up by `a < Δ / 2` stays below `q = p · Δ`: no wrap. -/
private theorem addSignedModQ_center_pos {p delta m a : Nat} (hm : m < p) (ha : a < delta / 2) :
    addSignedModQ (p * delta) (m * delta) (a : Int) = m * delta + a := by
  have hmd : (m + 1) * delta ≤ p * delta := Nat.mul_le_mul_right delta (Nat.succ_le_of_lt hm)
  have hsucc : (m + 1) * delta = m * delta + delta := by rw [Nat.add_mul, Nat.one_mul]
  have hnn : (0 : Int) ≤ ((m * delta : Nat) : Int) := Int.natCast_nonneg _
  have h0 : (0 : Int) ≤ ((m * delta : Nat) : Int) + (a : Int) := by omega
  have hlt : ((m * delta : Nat) : Int) + (a : Int) < ((p * delta : Nat) : Int) := by omega
  have hz := addSignedModQ_of_nonneg h0 hlt
  omega

/-- A centre `m · Δ` moved down by `a < Δ / 2` stays at or above `0`, or `m = 0` and it wraps once
to `q - a`. -/
private theorem addSignedModQ_center_neg {p delta m a : Nat} (hp : 0 < p) (hm : m < p)
    (ha : a < delta / 2) :
    addSignedModQ (p * delta) (m * delta) (-(a : Int)) + a = m * delta ∨
      (m = 0 ∧ addSignedModQ (p * delta) (m * delta) (-(a : Int)) + a = p * delta) := by
  have hmd : (m + 1) * delta ≤ p * delta := Nat.mul_le_mul_right delta (Nat.succ_le_of_lt hm)
  have hsucc : (m + 1) * delta = m * delta + delta := by rw [Nat.add_mul, Nat.one_mul]
  have hnn : (0 : Int) ≤ ((m * delta : Nat) : Int) := Int.natCast_nonneg _
  by_cases hge : a ≤ m * delta
  · left
    have h0 : (0 : Int) ≤ ((m * delta : Nat) : Int) + -(a : Int) := by omega
    have hlt : ((m * delta : Nat) : Int) + -(a : Int) < ((p * delta : Nat) : Int) := by omega
    have hz := addSignedModQ_of_nonneg h0 hlt
    omega
  · right
    have hm0 : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        have hle : delta ≤ m * delta := Nat.le_mul_of_pos_left delta h
        omega
    have hpd : delta ≤ p * delta := Nat.le_mul_of_pos_left delta hp
    have hmz : m * delta = 0 := by rw [hm0, Nat.zero_mul]
    have h0 : ((m * delta : Nat) : Int) + -(a : Int) < 0 := by omega
    have hq : (0 : Int) ≤ ((m * delta : Nat) : Int) + -(a : Int) + ((p * delta : Nat) : Int) := by
      omega
    have hz := addSignedModQ_of_neg h0 hq
    exact ⟨hm0, by omega⟩

/-- Rounding the three places a centre `m · Δ` can land after a move of `a < Δ / 2`: above it, below
it, or (for `m = 0`) wrapped to `q - a`. Each rounds to `m`. -/
private theorem roundModP_of_center {p delta m a z : Nat} (hm : m < p)
    (ha : a < delta / 2)
    (hz : z = m * delta + a ∨ z + a = m * delta ∨ (m = 0 ∧ z + a = p * delta)) :
    roundModP (p * delta) p z = m := by
  unfold roundModP
  have hpa : 2 * (p * a) + 2 * p ≤ p * delta := by
    have h1 : p * (2 * a + 2) ≤ p * delta := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (2 * a + 2) = 2 * (p * a) + 2 * p := by
      rw [Nat.mul_add, Nat.mul_left_comm p 2 a, Nat.mul_comm p 2]
    omega
  have hq : 0 < 2 * (p * delta) := by omega
  have e2 : ∀ n : Nat, 2 * p * (n * delta) = 2 * (p * delta) * n := by
    intro n
    rw [Nat.mul_assoc 2 p (n * delta), Nat.mul_left_comm p n delta, Nat.mul_comm n (p * delta),
      Nat.mul_assoc 2 (p * delta) n]
  have e3 : 2 * p * a = 2 * (p * a) := Nat.mul_assoc 2 p a
  rcases hz with hz | hz | ⟨hm0, hz⟩
  · have e1 : 2 * p * z = 2 * p * (m * delta) + 2 * p * a := by rw [hz, Nat.mul_add]
    have e : 2 * p * z + p * delta = (2 * (p * a) + p * delta) + 2 * (p * delta) * m := by
      have := e2 m
      omega
    have hr : 2 * (p * a) + p * delta < 2 * (p * delta) := by omega
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt hm]
  · have e1 : 2 * p * z + 2 * p * a = 2 * p * (m * delta) := by rw [← Nat.mul_add, hz]
    have e : 2 * p * z + p * delta = (p * delta - 2 * (p * a)) + 2 * (p * delta) * m := by
      have := e2 m
      omega
    have hr : p * delta - 2 * (p * a) < 2 * (p * delta) := by omega
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt hm]
  · have e1 : 2 * p * z + 2 * p * a = 2 * p * (p * delta) := by rw [← Nat.mul_add, hz]
    have e4 : 2 * p * (p * delta) = 2 * (p * delta) * p := by
      rw [Nat.mul_assoc 2 p (p * delta), Nat.mul_comm p (p * delta), Nat.mul_assoc 2 (p * delta) p]
    have e : 2 * p * z + p * delta = (p * delta - 2 * (p * a)) + 2 * (p * delta) * p := by omega
    have hr : p * delta - 2 * (p * a) < 2 * (p * delta) := by omega
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_self]
    exact hm0.symm

/-- **Pillar II Short-Coefficient TOPRF Exact Rounding Theorem (`short_coeff_toprf_noise_bounded_no_wrap`):**
Let `q = p · Δ` (`p > 0`, `Δ ≥ 2`) with bucket center `v* = m · Δ` (`m < p`) after unblinding `r⁻¹`.
Suppose an active quorum `T` combines partial evaluations `y_i` with short linear reconstruction
weights `λ_{T,i} ∈ [-B_λ, B_λ]` such that the unblinded sum differs from `v*` by
`E_T = ∑_{i ∈ T} λ_{T,i} · e_i` with per-seat smudging/LWE error `|e_i| ≤ B_err`.
Whenever `|T| · B_λ · B_err < ⌊q / (2 p)⌋`:
1. `|E_T| ≤ |T| · B_λ · B_err < ⌊q / (2 p)⌋` (strictly inside half a bucket width, zero wrap-around
   for every interior bucket `1 ≤ m < p`, and exact modular wrap to `m = 0` for `m = 0`);
2. `roundModP q p (addSignedModQ q (m * Δ) E_T) = m` for **every** `m < p` and **every** active
   quorum `T`! Two distinct quorums `T₁, T₂` therefore derive identical `(name_key, K_enc)`. -/
theorem short_coeff_toprf_noise_bounded_no_wrap
    {p delta m : Nat} (hp : 0 < p) (hm : m < p)
    (T : List Nat) (lam err : Nat → Int) (bLam bErr : Nat)
    (hLam : ∀ i ∈ T, (lam i).natAbs ≤ bLam)
    (hErr : ∀ i ∈ T, (err i).natAbs ≤ bErr)
    (hBound : T.length * (bLam * bErr) < (p * delta) / (2 * p)) :
    let q := p * delta
    let errTot := sumQuorum T (fun i => lam i * err i)
    errTot.natAbs ≤ T.length * (bLam * bErr) ∧
    roundModP q p (addSignedModQ q (m * delta) errTot) = m := by
  intro q errTot
  have hAbs : errTot.natAbs ≤ T.length * (bLam * bErr) :=
    natAbs_sumQuorum_le T (fun i => lam i * err i) (bLam * bErr)
      (fun i hi => natAbs_mul_le (hLam i hi) (hErr i hi))
  have hHalfEq : (p * delta) / (2 * p) = delta / 2 := by
    rw [Nat.mul_comm 2 p, ← Nat.div_div_eq_div_mul, Nat.mul_div_right delta hp]
  have hErrLtHalf : errTot.natAbs < delta / 2 := by omega
  refine ⟨hAbs, ?_⟩
  show roundModP (p * delta) p (addSignedModQ (p * delta) (m * delta) errTot) = m
  rcases Int.natAbs_eq errTot with hE | hE
  · rw [hE]
    exact roundModP_of_center hm hErrLtHalf (.inl (addSignedModQ_center_pos hm hErrLtHalf))
  · rw [hE]
    exact roundModP_of_center hm hErrLtHalf (.inr (addSignedModQ_center_neg hp hm hErrLtHalf))

/-! ### Rank-three requests and the margin at the actual residue

The input encoder is a parameter. The proof system and the hash are outside the
integer model. The extraction obligation below makes that boundary explicit.
Each of the two blocks has three rows, each row containing three ring elements.
-/

namespace Request

abbrev Coeff := Fin 256
abbrev Poly := Coeff → Int
abbrev Vec3 := Fin 3 → Poly
abbrev Pair := Bool → Vec3
abbrev Matrices := Bool → Fin 3 → Vec3

def q : Nat := 288230373735792641
def inputBound : Nat := 1048575

def short (p : Poly) (b : Nat) : Prop := ∀ i, (p i).natAbs ≤ b

/-- The term at index i comes from j and (i-j) mod 256. Crossing 256 changes the sign. -/
def twist (p : Poly) (j i : Coeff) : Int :=
  let a := p (i - j)
  if j.val ≤ i.val then a else -a

def product (a b : Poly) (i : Coeff) : Int :=
  sumQuorum (List.finRange 256) fun j => a j * twist b j i

def row (a r : Vec3) (i : Coeff) : Int :=
  sumQuorum (List.finRange 3) fun j => product (a j) (r j) i

def monomial (p : Poly) (shift : Coeff) (neg : Bool) (i : Coeff) : Int :=
  if neg then -twist p shift i else twist p shift i

theorem monomial_short {p : Poly} {b : Nat} (hp : short p b) (j : Coeff) (s : Bool) :
    short (monomial p j s) b := by
  intro i
  have h := hp (i - j)
  unfold monomial twist
  dsimp only
  split <;> split <;> simp_all only [Int.natAbs_neg]

structure Opening (X : Type) where
  x : X
  shift : Coeff
  neg : Bool
  r : Vec3
  e : Pair

def masked {X : Type} (H : X → Pair) (w : Opening X) : Pair :=
  fun b k => monomial (H w.x b k) w.shift w.neg

/-- Both blocks share the input, the signed rotation and the entire blinding vector. -/
def equations {X : Type} (A : Matrices) (H : X → Pair) (B : Pair) (w : Opening X) : Prop :=
  ∀ b k i, B b k i =
    (row (A b k) w.r i + masked H w b k i + w.e b k i) % (q : Int)

def valid {X : Type} (A : Matrices) (H : X → Pair) (B : Pair) (w : Opening X) : Prop :=
  (∀ k, short (w.r k) 1) ∧ (∀ b k, short (w.e b k) 1) ∧
  (∀ b k, short (masked H w b k) inputBound) ∧ equations A H B w

/-- The integer representatives of two checked bit wires encode one ternary coefficient. -/
def bitDifference (z : Int) : Prop :=
  ∃ a b : Int, a * (a-1) = 0 ∧ b * (b-1) = 0 ∧ z = a - b

theorem bitDifference_short {z : Int} (h : bitDifference z) : z.natAbs ≤ 1 := by
  obtain ⟨a,b,ha,hb,hz⟩ := h
  have := Int.mul_eq_zero.mp ha
  have := Int.mul_eq_zero.mp hb
  omega

/-- H maps each output bit to one of the two signed endpoints. -/
def signEncoding {X : Type} (bits : X → Bool → Fin 3 → Coeff → Bool) (x : X) : Pair :=
  fun b k i => if bits x b k i then -(inputBound : Int) else (inputBound : Int)

theorem signEncoding_short {X : Type} (bits : X → Bool → Fin 3 → Coeff → Bool) (x : X)
    (b : Bool) (k : Fin 3) : short (signEncoding bits x b k) inputBound := by
  intro i
  unfold signEncoding
  split <;> simp

/-- The arithmetic checks on an extracted witness. A proof of this implication for
the Fiat-Shamir transcript itself would additionally require cryptographic assumptions. -/
structure Checked {X : Type} (A : Matrices) (H : X → Pair) (B : Pair) (w : Opening X) : Prop where
  r : ∀ k i, bitDifference (w.r k i)
  e : ∀ b k i, bitDifference (w.e b k i)
  linear : equations A H B w

theorem checked_sound {X : Type} {A : Matrices} {H : X → Pair} {B : Pair} {w : Opening X}
    (hh : ∀ x b k, short (H x b k) inputBound) (h : Checked A H B w) : valid A H B w := by
  refine ⟨?_, ?_, fun b k => monomial_short (hh _ b k) _ _, h.linear⟩
  · intro k i
    exact bitDifference_short (h.r k i)
  · intro b k i
    exact bitDifference_short (h.e b k i)

def admit {P : Type} (pinned ticket : Bool) (verify : Pair → P → Bool)
    (B : Pair) (proof : P) : Bool := pinned && ticket && verify B proof

theorem admitted_request_sound {P X : Type} {A : Matrices} {H : X → Pair}
    {verify : Pair → P → Bool} {pinned ticket : Bool} {B : Pair} {proof : P}
    (hh : ∀ x b k, short (H x b k) inputBound)
    (extract : ∀ B p, verify B p = true → ∃ w, Checked A H B w)
    (h : admit pinned ticket verify B proof = true) :
    pinned = true ∧ ticket = true ∧ ∃ w, valid A H B w := by
  simp only [admit, Bool.and_eq_true] at h
  obtain ⟨w, hw⟩ := extract B proof h.2
  exact ⟨h.1.1, h.1.2, w, checked_sound hh hw⟩

theorem no_large_mask {X : Type} {A : Matrices} {H : X → Pair} {B : Pair} {w : Opening X}
    (h : valid A H B w) (b : Bool) (k : Fin 3) (i : Coeff) :
    (masked H w b k i).natAbs < 2^20 := by
  exact Nat.lt_succ_of_le (h.2.2.1 b k i)

open Dsig.Prelude.CountingGame (qsum qsum_congr countFin count)
open Dsig.Prelude.ProbabilisticRelationalHoare (qsum_mul_prod qsum_mul_left qsum_mul_right
  finProdSplit_join)

/-- With the public transcript fixed, take the product of private reader coins and
independent local entropy. Every joint event on the reader and the derived seat mask
has exactly the product mass. No uniformity premise on the mask function is needed. -/
theorem seat_masks_independent {R S M : Type} {n m : Nat}
    (reader : Dist n R) (localCoins : Dist m S) (derive : S → M)
    (readerTest : R → Bool) (maskTest : M → Bool) :
    (reader.bind fun r => localCoins.map fun s => (r, derive s)).mass
        (fun rs => readerTest rs.1 && maskTest rs.2) =
      reader.mass readerTest * (localCoins.map derive).mass maskTest := by
  unfold Dist.mass countFin count
  rw [qsum_mul_prod, ← qsum_mul_right]
  apply qsum_congr
  intro i
  rw [← qsum_mul_left]
  apply qsum_congr
  intro j
  simp only [id, Dist.bind, Dist.map, finProdSplit_join]
  have both : ∀ a b : Bool, (if a && b then 1 else 0 : Nat) =
      (if a then 1 else 0) * (if b then 1 else 0) := by decide
  exact both _ _

/-- q is odd. In numerator units a positive move to the right boundary changes
the quotient, whereas the left boundary itself still belongs to this bucket. -/
def margin (z radius : Nat) : Prop :=
  let rem := (8*z + q) % (2*q)
  8*radius ≤ rem ∧ rem + 8*radius < 2*q

theorem margin_rounds_exactly {z radius : Nat} {d : Int} (hz : z < q)
    (hm : margin z radius) (hd : d.natAbs ≤ radius) :
    roundModP q 4 (addSignedModQ q z d) = roundModP q 4 z := by
  let n := (8*z + q) / (2*q)
  let y := addSignedModQ q z d
  have key : ∀ (a : Nat) (j : Nat),
      (2*q)*j ≤ 8*a + q → 8*a + q < (2*q)*(j+1) →
      roundModP q 4 a = j % 4 := by
    intro a j h₁ h₂
    rw [Nat.mul_comm (2*q)] at h₁ h₂
    exact congrArg (· % 4) (Nat.div_eq_of_lt_le h₁ h₂)
  have bounds : 8*radius + (2*q)*n ≤ 8*z+q ∧ 8*z+q+8*radius < (2*q)*(n+1) := by
    have eq := Nat.mod_add_div (8*z+q) (2*q)
    change (8*z+q) % (2*q) + (2*q)*n = 8*z+q at eq
    unfold margin at hm
    rw [Nat.mul_add, Nat.mul_one]
    omega
  show roundModP q 4 y = n % 4
  have hy : (y : Int) = ((z : Int) + d) % (q : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [q] at bounds hz hy
  by_cases lo : (z : Int) + d < 0
  · have t : (y : Int) = z + d + 288230373735792641 := by omega
    have eq := key y (n+4) (by unfold q; omega) (by unfold q; omega)
    rw [eq, Nat.add_mod_right]
  · by_cases hi : (z : Int) + d < 288230373735792641
    · have t : (y : Int) = z + d := by omega
      exact key y n (by unfold q; omega) (by unfold q; omega)
    · have t : (y : Int) = z + d - 288230373735792641 := by omega
      have nn : n = 4 := by omega
      rw [key y 0 (by simp) (by unfold q; omega), nn]

/-- Per CNF subset, six half-weight secret polynomials and three public-key
error polynomials contribute at most 6*128 + 3*256. Sign and rotation cost
nothing. The public gain scales the perturbation before the check. -/
def radius (subsets seats gain : Nat) : Nat :=
  (subsets * (6*128 + 3*256) + seats * 4096) * gain

theorem scaled_error_le_radius (n t g : Nat) (a b : Int)
    (ha : a.natAbs ≤ n * (6*128 + 3*256)) (hb : b.natAbs ≤ t * 4096) :
    ((a + b) * (g : Int)).natAbs ≤ radius n t g := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right g (Nat.le_trans (Int.natAbs_add_le a b) (Nat.add_le_add ha hb))

theorem two_accepted_roundings {a b center ra rb : Nat} {da db : Int}
    (ha : a < q) (hb : b < q) (ma : margin a ra) (mb : margin b rb)
    (ea : da.natAbs ≤ ra) (eb : db.natAbs ≤ rb)
    (ca : addSignedModQ q a da = center) (cb : addSignedModQ q b db = center) :
    roundModP q 4 a = roundModP q 4 b := by
  rw [← margin_rounds_exactly ha ma ea, ← margin_rounds_exactly hb mb eb, ca, cb]

/-- The largest honest CNF envelope is still below half the spacing
of the unscaled integer signal. The actual check uses the residue after gain. -/
theorem concrete_radius :
    2 * radius 252 10 1 < inputBound ∧
    8 * radius 252 10 (q / (4 * 31 * inputBound)) < q := by decide

/-- A secret subshare has six half-weight key polynomials and three
ternary errors in its public key. -/
def weight (p : Poly) : Nat :=
  (List.finRange 256).foldr (fun j total => (p j).natAbs + total) 0

structure Subshare where
  key : Pair
  err : Vec3
  keyWeight : ∀ b k, weight (key b k) ≤ 128
  errShort : ∀ k, short (err k) 1

theorem product_short_right (a : Poly) {b : Poly} (h : short b 1) (i : Coeff) :
    (product a b i).natAbs ≤ weight a := by
  have aux (l : List Coeff) :
      (sumQuorum l fun j => a j * twist b j i).natAbs ≤
        l.foldr (fun j total => (a j).natAbs + total) (0 : Nat) := by
    induction l with
    | nil => simp [sumQuorum]
    | cons j l ih =>
      have ht : (twist b j i).natAbs ≤ 1 := by
        unfold twist
        dsimp only
        split <;> try rw [Int.natAbs_neg]
        all_goals exact h _
      have hp := natAbs_mul_le (Nat.le_refl (a j).natAbs) ht
      rw [Nat.mul_one] at hp
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hp ih)
  exact aux _

/-- kᵀe - e_vkᵀr is the error left by cancelling the common matrix product. -/
def subsetNoise {X : Type} (w : Opening X) (s : Subshare) (i : Coeff) : Int :=
  row (s.key false) (w.e false) i + row (s.key true) (w.e true) i - row s.err w.r i

theorem subset_noise_bound {X : Type} {A : Matrices} {H : X → Pair} {B : Pair} {w : Opening X}
    (hw : valid A H B w) (s : Subshare) (i : Coeff) :
    (subsetNoise w s i).natAbs ≤ 6*128 + 3*256 := by
  have block (b : Bool) : (row (s.key b) (w.e b) i).natAbs ≤ 3*128 := by
    unfold row
    apply Nat.le_trans (natAbs_sumQuorum_le _ _ 128 ?_)
    · simp
    · intro j _
      exact Nat.le_trans (product_short_right _ (hw.2.1 b j) i) (s.keyWeight b j)
  have err : (row s.err w.r i).natAbs ≤ 3*256 := by
    unfold row
    apply Nat.le_trans (natAbs_sumQuorum_le _ _ 256 ?_)
    · simp
    · intro j _
      unfold product
      apply Nat.le_trans (natAbs_sumQuorum_le _ _ 1 ?_)
      · simp
      · intro k _
        have ht : (twist (w.r j) k i).natAbs ≤ 1 := by
          unfold twist
          dsimp only
          split <;> try rw [Int.natAbs_neg]
          all_goals exact hw.1 j _
        exact natAbs_mul_le (s.errShort j k) ht
  unfold subsetNoise
  rw [Int.sub_eq_add_neg]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_neg]
  have both := Nat.add_le_add (block false) (block true)
  have first := Nat.le_trans (Int.natAbs_add_le _ _) both
  exact Nat.add_le_add first err

def noise {X : Type} (w : Opening X) (ss : List Subshare) (smudges : List Poly) : Poly :=
  fun i => (sumQuorum ss fun s => subsetNoise w s i) + (sumQuorum smudges fun p => p i)

/-- For an admitted witness and honest shares, the runtime guard accounts for
every term in the error, including the inverse rotation and output gain. -/
theorem honest_rounding {X : Type} {A : Matrices} {H : X → Pair} {B : Pair} {w : Opening X}
    (hw : valid A H B w) (ss : List Subshare) (smudges : List Poly)
    (hs : ∀ p ∈ smudges, short p 4096) (shift i : Coeff) (neg : Bool) (gain z : Nat)
    (hz : z < q) (hm : margin z (radius ss.length smudges.length gain)) :
    roundModP q 4 (addSignedModQ q z
      (-(monomial (noise w ss smudges) shift neg i * (gain : Int)))) = roundModP q 4 z := by
  have h : short (noise w ss smudges) (radius ss.length smudges.length 1) := by
    intro j
    have hu := natAbs_sumQuorum_le ss (fun s => subsetNoise w s j) (6*128 + 3*256)
      (fun s _ => subset_noise_bound hw s j)
    have hv := natAbs_sumQuorum_le smudges (fun p => p j) 4096 (fun p hp => hs p hp j)
    unfold radius
    rw [Nat.mul_one]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hu hv)
  apply margin_rounds_exactly hz hm
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have hrot := monomial_short h shift neg i
  unfold radius at hrot
  rw [Nat.mul_one] at hrot
  exact Nat.mul_le_mul_right gain hrot

end Request

/-- 61-bit Mersenne modulus `q₆₁ = 2^61 - 1` for naive Shamir Lagrange overflow counterexample. -/
def q61 : Nat := 2 ^ 61 - 1

/-- Naive modular Shamir Lagrange coefficient `λ_{T, 1}` for quorum `T = {1, 3}` in `ℤ_{q₆₁}`:
`λ_{{1,3}, 1} = -3 / (1 - 3) = 3 · 2⁻¹ ≡ 3 · 2^60 ≡ 2^60 + 1 (mod 2^61 - 1)`. -/
def naiveShamirLagrange13_at1 : Nat := 2 ^ 60 + 1
def naiveShamirLagrange13_at3 : Nat := 2 ^ 60 - 1

/-- Factorial `n!` representing the Shamir Vandermonde denominator factor for `t = n + 1` consecutive seats. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- **Negative Tooth (`tooth_naive_shamir_lagrange_overflows_q61`):**
1. Over `q₆₁ = 2^61 - 1` with `p = 4` and quorum `T = {1, 3}`, `(λ₁, λ₃) = (2^60 + 1, 2^60 - 1)`
   is the exact Shamir Lagrange reconstruction pair (`(1 · λ₁ + 3 · λ₃) % q₆₁ = 0` and
   `(λ₁ + λ₃) % q₆₁ = 1`), yet adding a **single unit of LWE/rounding error** `e₁ = 1, e₃ = 0`
   to zero shares `(y₁ = 1, y₃ = 0)` shifts the reconstructed sum by `2^60 + 1`, flipping
   `roundModP q61 4` from `0` to `2`!
2. Clearing denominators over `ℤ` for a `t = 22` quorum multiplies noise by `21! > q₆₁`! -/
#tooth tooth_naive_shamir_lagrange_overflows_q61 :
    (naiveShamirLagrange13_at1 + naiveShamirLagrange13_at3) % q61 = 1 ∧
    (1 * naiveShamirLagrange13_at1 + 3 * naiveShamirLagrange13_at3) % q61 = 0 ∧
    roundModP q61 4 0 = 0 ∧
    roundModP q61 4 ((naiveShamirLagrange13_at1 * 1 + naiveShamirLagrange13_at3 * 0) % q61) = 2 ∧
    q61 < factNat 21 := by
  decide

/-- Naive unsmudged Shamir-LWR single-release transcript over `(t = 2, q = 257, p = 64)` with `n`
seats: seat `i ∈ {1, …, n}` evaluates `f(i) = (k + a₁ · i) mod 257` and releases `y_i = ⌊f(i) / 4⌋`,
dropping the two low bits of its share. -/
def naiveShamirLwrRelease (n k a1 : Nat) : List Nat :=
  (List.range n).map fun i => ((k + a1 * (i + 1)) % 257) / 4

/-- Every degree-1 polynomial `(k', a₁')` over `q = 257` whose release is `rel`. The 16 residual
offsets `(r₁, r₂) ∈ [0, 4) × [0, 4)` at seats `(1, 2)` name every pair of shares those two seats can
have held, each pair is one polynomial, and it is kept when it reproduces every seat of `rel`. -/
def bddConsistentPolys (rel : List Nat) : List (Nat × Nat) :=
  match rel with
  | y1 :: y2 :: _ =>
    ((List.range 4).flatMap fun r1 => (List.range 4).map fun r2 => (r1, r2)).filterMap fun r =>
      let v1 := 4 * y1 + r.1
      let v2 := 4 * y2 + r.2
      let a1 := (v2 + 257 - v1) % 257
      let k := (v1 + 257 - a1) % 257
      if v1 < 257 && v2 < 257 && naiveShamirLwrRelease rel.length k a1 == rel then some (k, a1)
      else none
  | _ => []

/-- Bounded-distance decoder of one release: the secret, when exactly one polynomial is consistent
with it. -/
def bddDecodeShamirSecret (rel : List Nat) : Option Nat :=
  match bddConsistentPolys rel with
  | [(k, _)] => some k
  | _ => none

/-- **Negative Tooth (`tooth_naive_shamir_lwr_codeword_decodes_in_one_release`):**
In naive Shamir-shared LWR without smudging (`t = 2, q = 257, p = 64`), the rounded shares of **one**
evaluation are a low-noise Reed–Solomon codeword. With `N = 8` seats, six past the threshold, exactly
one polynomial is consistent with the release and `bddDecodeShamirSecret` returns the **exact secret
PRF key `k`**: for three concrete `(k, a₁)` and for all 257 keys at slope `a₁ = 137`. The last
conjunct is what the redundancy buys: at `N = 4` the release of `(173, 89)` still leaves five
polynomials, so there one release narrows the key and does not yet name it. -/
#tooth tooth_naive_shamir_lwr_codeword_decodes_in_one_release :
    bddDecodeShamirSecret (naiveShamirLwrRelease 8 173 89) = some 173 ∧
    bddDecodeShamirSecret (naiveShamirLwrRelease 8 42 211) = some 42 ∧
    bddDecodeShamirSecret (naiveShamirLwrRelease 8 256 17) = some 256 ∧
    ((List.range 257).all
      (fun k => bddDecodeShamirSecret (naiveShamirLwrRelease 8 k 137) == some k)) = true ∧
    (bddConsistentPolys (naiveShamirLwrRelease 4 173 89)).length = 5 := by
  decide +kernel

/-! ## 2. Fetching the record: the pre-decrypt ring-linear check of an active `vPIR` mirror -/

/-- Dot product modulo `q` over equal-length vectors (`∑_i a_i · b_i mod q`). -/
def dotModQ (q : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => (a * b + dotModQ q as bs) % q
  | _, _ => 0

/-- Matrix-vector product `(M · v) mod q` where `M` is a list of rows. -/
def matVecModQ (q : Nat) (M : List (List Nat)) (v : List Nat) : List Nat :=
  M.map (fun row => dotModQ q row v)

/-- Vector-matrix row combination `(wᵀ · M) mod q`. -/
def vecMatModQ (q : Nat) (w : List Nat) (M : List (List Nat)) (numCols : Nat) : List Nat :=
  (List.range numCols).map fun j =>
    dotModQ q w (M.map fun row => row.getD j 0)

/-- Client-private epoch sketch for an authenticated matrix. It holds modulus `q`, secret probe `w`,
and precomputed authenticated row-combination `s = wᵀ M mod q`. -/
structure VpirEpochSketch where
  q : Nat
  numRows : Nat
  numCols : Nat
  probeW : List Nat
  sketchS : List Nat
  deriving DecidableEq, Repr

/-- Build the canonical `VpirEpochSketch` for matrix `M`. -/
def buildVpirEpochSketch (q : Nat) (probeW : List Nat) (M : List (List Nat)) (numCols : Nat) :
    VpirEpochSketch :=
  { q := q
    numRows := M.length
    numCols := numCols
    probeW := probeW
    sketchS := vecMatModQ q probeW M numCols }

/-- **Pre-Decrypt Ring-Linear Verification (`vpirPreDecryptVerify`):**
Checks `wᵀ r ≡ s · q_ct (mod q)` on public ciphertexts using the private sketch
— completely independent of `clientSk` and `targetIdx`! -/
def vpirPreDecryptVerify (sketch : VpirEpochSketch) (queryCt respCt : List Nat) : Bool :=
  (queryCt.length == sketch.numCols) &&
  (respCt.length == sketch.numRows) &&
  (dotModQ sketch.q sketch.probeW respCt == dotModQ sketch.q sketch.sketchS queryCt)

private theorem dotModQ_add_right (q : Nat) (hq : 0 < q) :
    ∀ (w u v : List Nat),
      u.length = v.length →
      dotModQ q w (List.zipWith (fun a b => (a + b) % q) u v) =
        (dotModQ q w u + dotModQ q w v) % q
  | [], _, _, _ => by simp [dotModQ, Nat.zero_mod]
  | _ :: _, [], [], _ => by simp [dotModQ, Nat.zero_mod]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: xs, a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    have ih := dotModQ_add_right q hq xs as bs hlen
    simp only [List.zipWith_cons_cons, dotModQ]
    rw [ih, ← Nat.add_mod (x * a + dotModQ q xs as) (x * b + dotModQ q xs bs) q,
      Nat.add_mod (x * ((a + b) % q)) ((dotModQ q xs as + dotModQ q xs bs) % q) q,
      Nat.mul_mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    rw [Nat.mul_add]
    omega

private theorem dotModQ_comm (q : Nat) : ∀ (u v : List Nat), dotModQ q u v = dotModQ q v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [dotModQ, Nat.mul_comm x y, dotModQ_comm q xs ys]

private theorem dotModQ_zeros_left (q : Nat) :
    ∀ (l v : List Nat), (∀ x ∈ l, x = 0) → dotModQ q l v = 0
  | [], _, _ => by simp [dotModQ]
  | _ :: _, [], _ => by simp [dotModQ]
  | a :: as, b :: bs, h => by
    have ha : a = 0 := h a List.mem_cons_self
    have ih := dotModQ_zeros_left q as bs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [dotModQ, ha, ih]

private theorem dotModQ_scale_left (q wh : Nat) :
    ∀ (u v : List Nat),
      dotModQ q (u.map fun rj => (wh * rj) % q) v = (wh * dotModQ q u v) % q
  | [], _ => by simp [dotModQ]
  | _ :: _, [] => by simp [dotModQ]
  | a :: as, b :: bs => by
    simp only [List.map_cons, dotModQ, dotModQ_scale_left q wh as bs]
    rw [Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_assoc,
      ← Nat.mul_add]

/-- Bilinear associativity `wᵀ (M · v) ≡ (wᵀ M) · v (mod q)` over rows of one width. -/
private theorem dotModQ_matVec_assoc (q : Nat) (hq : 0 < q) {cols : Nat} (qVec : List Nat) :
    ∀ (wVec : List Nat) (mat : List (List Nat)),
      wVec.length = mat.length →
      (∀ r ∈ mat, r.length = cols) →
      dotModQ q wVec (mat.map fun row => dotModQ q row qVec) =
        dotModQ q (vecMatModQ q wVec mat cols) qVec
  | [], mat, _, _ => by
    have hz : ∀ x ∈ vecMatModQ q [] mat cols, x = 0 := by
      intro x hx
      unfold vecMatModQ at hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp [dotModQ]
    rw [dotModQ_zeros_left q _ qVec hz]
    simp [dotModQ]
  | _ :: _, [], hw, _ => by simp at hw
  | wh :: wt, rh :: rt, hw, hMat => by
    have hwt : wt.length = rt.length := by simpa using hw
    have hrh : rh.length = cols := hMat rh List.mem_cons_self
    have hrt : ∀ r ∈ rt, r.length = cols := fun r hr => hMat r (List.mem_cons_of_mem _ hr)
    have ih := dotModQ_matVec_assoc q hq qVec wt rt hwt hrt
    -- Column `j` of `wᵀ M` is `wh · rh[j]` plus column `j` of the rows below.
    have hVecStep :
        vecMatModQ q (wh :: wt) (rh :: rt) cols =
          List.zipWith (fun a b => (a + b) % q) (rh.map fun rj => (wh * rj) % q)
            (vecMatModQ q wt rt cols) := by
      unfold vecMatModQ
      apply List.ext_getElem
      · simp [hrh]
      · intro j hj1 hj2
        have hj : j < rh.length := by
          rw [hrh]
          simpa using hj1
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, List.map_cons,
          dotModQ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact (Nat.mod_add_mod _ _ _).symm
    have hLen : (rh.map fun rj => (wh * rj) % q).length = (vecMatModQ q wt rt cols).length := by
      simp [vecMatModQ, hrh]
    have hR :
        dotModQ q
            (List.zipWith (fun a b => (a + b) % q) (rh.map fun rj => (wh * rj) % q)
              (vecMatModQ q wt rt cols)) qVec =
          ((wh * dotModQ q rh qVec) % q + dotModQ q (vecMatModQ q wt rt cols) qVec) % q := by
      rw [dotModQ_comm q _ qVec, dotModQ_add_right q hq qVec _ _ hLen,
        dotModQ_comm q qVec (rh.map fun rj => (wh * rj) % q),
        dotModQ_comm q qVec (vecMatModQ q wt rt cols), dotModQ_scale_left]
    simp only [List.map_cons, dotModQ]
    rw [ih, hVecStep, hR, Nat.mod_add_mod]

/-- Bilinear associativity `wᵀ (M · q_ct) ≡ (wᵀ M) · q_ct (mod q)`: every honest homomorphic
response `respCt = matVecModQ q M queryCt` is unconditionally accepted pre-decrypt! -/
theorem vpirPreDecryptVerify_completeness (q : Nat) (hq : 0 < q) (probeW : List Nat)
    (M : List (List Nat)) (numCols : Nat) (queryCt : List Nat)
    (hW : probeW.length = M.length)
    (hRows : ∀ row ∈ M, row.length = numCols)
    (hQ : queryCt.length = numCols) :
    vpirPreDecryptVerify (buildVpirEpochSketch q probeW M numCols) queryCt (matVecModQ q M queryCt) = true := by
  unfold vpirPreDecryptVerify buildVpirEpochSketch
  simp only [hQ, matVecModQ, List.length_map, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  exact dotModQ_matVec_assoc q hq queryCt probeW M hW hRows

/-- Freivalds 1-of-`q` uniqueness: if coordinate `δ ≠ 0 (mod q)` is invertible (`(δ * invDelta) % q = 1`),
at most **one** probe coordinate `w₀ < q` satisfies `(w₀ * δ + rest) % q = target % q`! -/
theorem vpir_freivalds_unique_bad_challenge {q delta invDelta rest target w₁ w₂ : Nat}
    (hq : 0 < q)
    (hInv : (delta * invDelta) % q = 1 % q)
    (hw₁ : w₁ < q) (hw₂ : w₂ < q)
    (hEq₁ : (w₁ * delta + rest) % q = target % q)
    (hEq₂ : (w₂ * delta + rest) % q = target % q) :
    w₁ = w₂ := by
  by_cases hq1 : q = 1
  · subst hq1; omega
  · have h1Mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1Mod] at hInv
    -- Assume `w₁ ≤ w₂` WLOG by symmetry
    have cancelLe : ∀ {a b : Nat}, a ≤ b → b < q →
        (a * delta + rest) % q = (b * delta + rest) % q → a = b := by
      intro a b hab hbq heq
      let d := b - a
      have hbEq : b = a + d := by omega
      have hMul : b * delta + rest = (a * delta + rest) + d * delta := by
        rw [hbEq, Nat.add_mul]; omega
      -- `((a * delta + rest) + d * delta) % q = (a * delta + rest) % q` implies `(d * delta) % q = 0`!
      have hModDiff : (d * delta) % q = 0 := by
        have hA := Nat.div_add_mod (a * delta + rest) q
        have hB := Nat.div_add_mod (b * delta + rest) q
        rw [← heq] at hB
        -- `b * delta + rest - (a * delta + rest) = d * delta` is a multiple of `q`!
        have hMult : d * delta = q * ((b * delta + rest) / q - (a * delta + rest) / q) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [hMult, Nat.mul_mod_right]
      have hZero : d % q = 0 := by
        have h1 : (d * (delta * invDelta)) % q = ((d * delta) % q * (invDelta % q)) % q := by
          rw [← Nat.mul_assoc, Nat.mul_mod]
        have h2 : (d * (delta * invDelta)) % q = (d % q * ((delta * invDelta) % q)) % q :=
          Nat.mul_mod d (delta * invDelta) q
        rw [hModDiff, Nat.zero_mul, Nat.zero_mod] at h1
        rw [hInv, Nat.mul_one, Nat.mod_mod] at h2
        exact h2.symm.trans h1
      have hdLt : d < q := by omega
      rw [Nat.mod_eq_of_lt hdLt] at hZero
      omega
    by_cases hle : w₁ ≤ w₂
    · exact cancelLe hle hw₂ (hEq₁.trans hEq₂.symm)
    · exact (cancelLe (by omega) hw₁ (hEq₂.trans hEq₁.symm)).symm

/-! ### Counting independent, private projection challenges

Fix the public transcript, including the mirror's response, before sampling
the independent verifier coins. A vector of length R has exactly q^R equally
likely outcomes. We count outcomes directly, so probability statements use
cross multiplication and involve no rounding. -/

open Dsig.Prelude.CountingGame (qsum qsum_const qsum_succ)
open Dsig.Prelude.ProbabilisticRelationalHoare (qsum_mul_left qsum_perm)

/-- Sum a weight over the Cartesian power of the field. Each coordinate
ranges over Fin q once, including the zero vector in the sample space. -/
def vpirProbeMass (q : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | n + 1, f => vpirProbeMass q n (fun tail => qsum q (fun x => f (x.val :: tail)))

theorem vpirProbeMass_one (q n : Nat) :
    vpirProbeMass q n (fun _ => 1) = q ^ n := by
  suffices h : ∀ c, vpirProbeMass q n (fun _ => c) = q ^ n * c by
    simpa using h 1
  induction n with
  | zero => intro c; simp [vpirProbeMass]
  | succ n ih =>
    intro c
    simp only [vpirProbeMass, qsum_const, ih, Nat.pow_succ, Nat.mul_assoc]

theorem vpirProbeMass_mul (q c n : Nat) (f : List Nat → Nat) :
    vpirProbeMass q n (fun r => c * f r) = c * vpirProbeMass q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [vpirProbeMass, qsum_mul_left]
    exact ih _

theorem vpir_affine_zero_count {q a b : Nat} (hq : 0 < q)
    (inv : (a * b) % q = 1 % q) (rest : Nat) :
    qsum q (fun x => if (x.val * a + rest) % q = 0 then 1 else 0) = 1 := by
  let shift : Fin q → Fin q := fun x => ⟨(x.val * a + rest) % q, Nat.mod_lt _ hq⟩
  have inj : Function.Injective shift := by
    intro x y h
    have e : (x.val * a + rest) % q = (y.val * a + rest) % q := congrArg Fin.val h
    exact Fin.ext (vpir_freivalds_unique_bad_challenge (rest := rest)
      (target := y.val * a + rest) hq inv x.isLt y.isLt e rfl)
  have zero : ∀ n, qsum (n+1) (fun i => if i.val = 0 then 1 else 0) = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [qsum_succ]
      change qsum (n + 1) (fun i => if i.val = 0 then 1 else 0) +
        (if n + 1 = 0 then 1 else 0) = 1
      rw [ih]
      rfl
  refine (qsum_perm q (fun i => if i.val = 0 then 1 else 0) shift inj).trans ?_
  cases q with
  | zero => omega
  | succ n => exact zero n

theorem vpir_dot_lt (q : Nat) (hq : 0 < q) (r d : List Nat) : dotModQ q r d < q := by
  cases r <;> cases d <;> simp only [dotModQ]
  all_goals first | exact hq | exact Nat.mod_lt _ hq

/-- For any nonzero deviation fixed independently of the probe, exactly
one in q probes satisfies the erroneous relation. The field hypothesis
is the inverse law on canonical nonzero residues. -/
theorem vpir_secret_probe_exact {q : Nat} (hq : 1 < q)
    (field : ∀ a : Nat, 0 < a → a < q → ∃ b, (a * b) % q = 1 % q)
    (d : List Nat) (canonical : ∀ a ∈ d, a < q) (nonzero : ∃ a ∈ d, a ≠ 0) :
    q * vpirProbeMass q d.length (fun r => if dotModQ q r d = 0 then 1 else 0) =
      q ^ d.length := by
  have pos : 0 < q := by omega
  induction d with
  | nil => simp at nonzero
  | cons a ds ih =>
    simp only [List.length_cons, vpirProbeMass, dotModQ]
    by_cases ha : a = 0
    · subst a
      have nz : ∃ x ∈ ds, x ≠ 0 := by
        obtain ⟨x, hx, hn⟩ := nonzero
        exact ⟨x, (List.mem_cons.mp hx).resolve_left hn, hn⟩
      have h := ih (fun x hx => canonical x (List.mem_cons_of_mem _ hx)) nz
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (vpir_dot_lt q pos _ _),
        qsum_const, vpirProbeMass_mul, h, Nat.pow_succ]
      exact Nat.mul_comm _ _
    · obtain ⟨b, inv⟩ := field a (by omega) (canonical a List.mem_cons_self)
      have counts : (fun tail : List Nat => qsum q (fun x =>
          if (x.val * a + dotModQ q tail ds) % q = 0 then 1 else 0)) = (fun _ => 1) := by
        funext tail
        exact vpir_affine_zero_count pos inv (dotModQ q tail ds)
      refine (congrArg (fun f => q * vpirProbeMass q ds.length f) counts).trans ?_
      rw [vpirProbeMass_one, Nat.pow_succ]
      exact Nat.mul_comm _ _

/-- The event counted above is exactly acceptance by the model verifier
when the mirror adds d to the correct answer, component by component. -/
theorem vpir_deviation_accepted_iff {q cols : Nat} (hq : 0 < q)
    (M : List (List Nat)) (query d r : List Nat) (hr : r.length = M.length)
    (hd : d.length = M.length) (rows : ∀ row ∈ M, row.length = cols)
    (width : query.length = cols) :
    vpirPreDecryptVerify (buildVpirEpochSketch q r M cols) query
      (List.zipWith (fun a b => (a + b) % q) (matVecModQ q M query) d) = true ↔
      dotModQ q r d = 0 := by
  have len : (matVecModQ q M query).length = d.length := by simp [matVecModQ, hd]
  have honest : dotModQ q r (matVecModQ q M query) =
      dotModQ q (vecMatModQ q r M cols) query := dotModQ_matVec_assoc q hq query r M hr rows
  simp only [vpirPreDecryptVerify, buildVpirEpochSketch, width, List.length_zipWith,
    len, hd, Nat.min_self, beq_self_eq_true, Bool.true_and, beq_iff_eq,
    dotModQ_add_right q hq r _ _ len, ← honest]
  let x := dotModQ q r (matVecModQ q M query)
  let y := dotModQ q r d
  have hx : x < q := vpir_dot_lt q hq _ _
  have hy : y < q := vpir_dot_lt q hq _ _
  change (x + y) % q = x ↔ y = 0
  constructor
  · intro e
    by_cases h : x + y < q
    · rw [Nat.mod_eq_of_lt h] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x + y), Nat.mod_eq_of_lt (by omega : x + y - q < q)] at e
      omega
  · intro e
    rw [e, Nat.add_zero, Nat.mod_eq_of_lt hx]

/-- Independent repetitions are a Cartesian product of the accepting
sets. The exact ratio after tau repetitions is 1 / q^tau. -/
theorem vpir_secret_probes_exact {q : Nat} (hq : 1 < q)
    (field : ∀ a : Nat, 0 < a → a < q → ∃ b, (a * b) % q = 1 % q)
    (d : List Nat) (canonical : ∀ a ∈ d, a < q) (nonzero : ∃ a ∈ d, a ≠ 0) (tau : Nat) :
    q ^ tau * (vpirProbeMass q d.length (fun r => if dotModQ q r d = 0 then 1 else 0)) ^ tau =
      (q ^ d.length) ^ tau := by
  rw [← Nat.mul_pow, vpir_secret_probe_exact hq field d canonical nonzero]

/-- Sum over tuples of independent uniform probes, including all choices
of earlier probes for every choice of the next probe. -/
def vpirTupleMass (q n : Nat) : Nat → (List (List Nat) → Nat) → Nat
  | 0, f => f []
  | k + 1, f => vpirTupleMass q n k (fun rs => vpirProbeMass q n (fun r => f (r :: rs)))

/-- The indicator that every probe passes a fixed test. -/
def vpirAllPass (test : List Nat → Bool) (rs : List (List Nat)) : Nat :=
  if rs.all test then 1 else 0

theorem vpirTupleMass_mul (q n k c : Nat) (f : List (List Nat) → Nat) :
    vpirTupleMass q n k (fun rs => c * f rs) = c * vpirTupleMass q n k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [vpirTupleMass, vpirProbeMass_mul]
    exact ih _

theorem vpirTupleMass_one (q n k : Nat) :
    vpirTupleMass q n k (fun _ => 1) = (q ^ n) ^ k := by
  induction k with
  | zero => simp [vpirTupleMass]
  | succ k ih =>
    simp only [vpirTupleMass, vpirProbeMass_one]
    have h := vpirTupleMass_mul q n k (q ^ n) (fun _ => 1)
    simpa only [Nat.mul_one, ih, Nat.pow_succ, Nat.mul_comm] using h

theorem vpirTupleMass_all (q n k : Nat) (test : List Nat → Bool) :
    vpirTupleMass q n k (vpirAllPass test) =
      (vpirProbeMass q n (fun r => if test r then 1 else 0)) ^ k := by
  induction k with
  | zero => simp [vpirTupleMass, vpirAllPass]
  | succ k ih =>
    have step : ∀ rs r, vpirAllPass test (r :: rs) =
        vpirAllPass test rs * (if test r then 1 else 0) := by
      intro rs r
      cases e : test r <;> simp [vpirAllPass, e]
    rw [vpirTupleMass]
    simp only [step, vpirProbeMass_mul]
    let m := vpirProbeMass q n (fun r => if test r then 1 else 0)
    change vpirTupleMass q n k (fun rs => vpirAllPass test rs * m) = m ^ (k + 1)
    simp only [Nat.mul_comm _ m, vpirTupleMass_mul, ih, Nat.pow_succ]
    rfl

/-- Exact joint probability on the full product space, with one fixed
deviation and a fresh coordinate vector for every check. -/
theorem vpir_independent_probes_exact {q : Nat} (hq : 1 < q)
    (field : ∀ a : Nat, 0 < a → a < q → ∃ b, (a * b) % q = 1 % q)
    (d : List Nat) (canonical : ∀ a ∈ d, a < q) (nonzero : ∃ a ∈ d, a ≠ 0) (tau : Nat) :
    q ^ tau * vpirTupleMass q d.length tau (vpirAllPass (fun r => dotModQ q r d == 0)) =
      vpirTupleMass q d.length tau (fun _ => 1) := by
  rw [vpirTupleMass_all, vpirTupleMass_one]
  simp only [beq_iff_eq]
  exact vpir_secret_probes_exact hq field d canonical nonzero tau

/-- Three probes reach 174 bits when the field has at least 2^58 elements. -/
theorem vpir_three_probes_174 {q : Nat} (hq : 2 ^ 58 ≤ q) :
    2 ^ 174 ≤ q ^ 3 := by
  exact Nat.pow_le_pow_left hq 3

/-- Q_STREAM is smaller. Three probes give strictly between 173 and 174
bits. Four meet the target even with three tables and 2^40 lookups
at the requested 134-bit lifetime bound. -/
theorem vpir_stream_bounds :
    let q : Nat := 288230373735792641
    2 ^ 173 < q ^ 3 ∧ q ^ 3 < 2 ^ 174 ∧
    2 ^ 174 < q ^ 4 ∧ 3 * 2 ^ 40 * 2 ^ 134 < q ^ 4 := by
  decide

theorem vpirProbeMass_congr (q n : Nat) (f g : List Nat → Nat)
    (h : ∀ r, r.length = n → f r = g r) :
    vpirProbeMass q n f = vpirProbeMass q n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [vpirProbeMass]
    apply ih
    intro tail len
    apply Dsig.Prelude.CountingGame.qsum_congr
    intro x
    exact h _ (by simp [len])

/-- A mirror may choose its additive error from the entire public query.
The probe stays inside the counting experiment. For a wrong response the
model verifier accepts exactly one in q challenges. -/
theorem vpir_secret_verifier_exact {q cols : Nat} (hq : 1 < q)
    (field : ∀ a : Nat, 0 < a → a < q → ∃ b, (a * b) % q = 1 % q)
    (M : List (List Nat)) (query : List Nat) (deviation : List Nat → List Nat)
    (rows : ∀ row ∈ M, row.length = cols) (width : query.length = cols)
    (len : (deviation query).length = M.length)
    (canonical : ∀ a ∈ deviation query, a < q)
    (nonzero : ∃ a ∈ deviation query, a ≠ 0) :
    let reply := List.zipWith (fun a b => (a + b) % q) (matVecModQ q M query) (deviation query)
    q * vpirProbeMass q M.length (fun r =>
      if vpirPreDecryptVerify (buildVpirEpochSketch q r M cols) query reply then 1 else 0) =
      q ^ M.length := by
  intro reply
  have mass := vpir_secret_probe_exact hq field (deviation query) canonical nonzero
  rw [len] at mass
  refine Eq.trans ?_ mass
  apply congrArg (q * ·)
  apply vpirProbeMass_congr
  intro r hr
  have e : vpirPreDecryptVerify (buildVpirEpochSketch q r M cols) query reply = true ↔
      dotModQ q r (deviation query) = 0 :=
    vpir_deviation_accepted_iff (by omega : 0 < q) M query (deviation query) r hr len rows width
  simp only [e]

/-- Postprocessing query distributions by a fixed acceptance predicate
preserves their statistical bound. This concerns the acceptance bit alone. -/
theorem vpir_active_mirror_zero_selective_failure {n : Nat}
    (sketch : VpirEpochSketch)
    (encQuery : Nat → Dist n (List Nat))
    (advMirror : List Nat → List Nat)
    (idx₀ idx₁ eps : Nat)
    (hIndCpa : ∀ P : List Nat → Bool,
      natAbsDiff ((encQuery idx₀).mass P) ((encQuery idx₁).mass P) ≤ eps) :
    let acceptPred : List Nat → Bool := fun qCt => vpirPreDecryptVerify sketch qCt (advMirror qCt)
    natAbsDiff ((encQuery idx₀).mass acceptPred) ((encQuery idx₁).mass acceptPred) ≤ eps ∧
    (eps = 0 → (encQuery idx₀).mass acceptPred = (encQuery idx₁).mass acceptPred) := by
  intro acceptPred
  have hB := hIndCpa acceptPred
  refine ⟨hB, ?_⟩
  intro h0
  subst h0
  have hEq0 : natAbsDiff ((encQuery idx₀).mass acceptPred) ((encQuery idx₁).mass acceptPred) = 0 := by
    omega
  exact (Dsig.Prelude.CountingGame.natAbsDiff_eq_zero_iff _ _).mp hEq0

/-- Legacy post-decrypt Merkle verifier: decrypts `respCt` using `(clientSk, targetIdx)` to recover
the mirror's row for `targetIdx` and checks whether it matches the honest Merkle-authenticated row
`honestRow targetIdx`. -/
def legacyPostDecryptMerkleCheck (decryptRow : List Nat → Nat → Nat)
    (honestRow : Nat → Nat) (targetIdx : Nat) (respCt : List Nat) : Bool :=
  decide (decryptRow respCt targetIdx = honestRow targetIdx)

/-- **Negative Tooth (`tooth_post_decrypt_merkle_check_leaks_selective_failure_bit`):**
Consider a 2-row directory `M = [[10, 0], [0, 20]]` mod `q = 17` with probe `w = [3, 5]`.
An active mirror corrupts targeted row `j* = 0` to `M' = [[11, 0], [0, 20]]` while leaving row `1`
intact (`M'[1] = M[1]`).
1. Under legacy post-decrypt Merkle verification (even with perfectly uniform masking!), querying
   `j* = 0` aborts (`mass = 0`) while querying `k = 1` succeeds (`mass = 1`), leaking a **1-bit
   selective-failure oracle**!
2. Under pre-decrypt `vpirPreDecryptVerify`, a masked query `qCt = [7, 12]` (whose ciphertext
   coordinates are non-zero mod 17 regardless of whether it encrypts `idx = 0` or `idx = 1`) causes
   `M' · qCt` to be **rejected BEFORE decryption (`false`) for BOTH `idx = 0` and `idx = 1`**! -/
#tooth tooth_post_decrypt_merkle_check_leaks_selective_failure_bit :
    let M : List (List Nat) := [[10, 0], [0, 20]]
    let Mbad : List (List Nat) := [[11, 0], [0, 20]]
    let sketch := buildVpirEpochSketch 17 [3, 5] M 2
    let qMasked : List Nat := [7, 12]
    -- Legacy post-decrypt check on decrypted row `idx` of `Mbad`:
    let decryptFromMbad : List Nat → Nat → Nat := fun _ idx => if idx == 0 then 11 else 20
    let honestVal : Nat → Nat := fun idx => if idx == 0 then 10 else 20
    let postDist0 : Dist 1 (List Nat) := fun _ => matVecModQ 17 Mbad qMasked
    let postDist1 : Dist 1 (List Nat) := fun _ => matVecModQ 17 Mbad qMasked
    postDist0.mass (legacyPostDecryptMerkleCheck decryptFromMbad honestVal 0) = 0 ∧
    postDist1.mass (legacyPostDecryptMerkleCheck decryptFromMbad honestVal 1) = 1 ∧
    -- Pre-decrypt ring-linear check catches `Mbad` BEFORE decryption on `qMasked` (independent of targetIdx)
    -- while accepting honest `M`:
    vpirPreDecryptVerify sketch qMasked (matVecModQ 17 M qMasked) = true ∧
    vpirPreDecryptVerify sketch qMasked (matVecModQ 17 Mbad qMasked) = false := by
  decide

/-! ## 3. Resolving the name: `LivingPrincipalRecord`, `RoutedCapSlot` and Zooko routing -/

/-- Typed routed capability slots inside an encrypted `LivingPrincipalRecord`. -/
inductive RoutedCapSlot where
  | shieldedPay
      (mlkem1024EkDigest : BitVec 256)
      (fmdDetectTag : BitVec 256)
      (poolHome : BitVec 256)
  | walletAuthority
      (charterHome : BitVec 256)
      (charterDigest : BitVec 256)
  | externalChainVoucher
      (chainId : BitVec 64)
      (schemeTag : UInt8)
      (externalAddr : BitVec 256)
      (vkDigest : BitVec 256)
  | agentSoonPort
      (agentHome : BitVec 256)
      (constraintBookVk : Digest50)
      (opsMask : BitVec 64)
  | anonymousGuardianSchedule
      (commitmentBytes : List UInt8)
  | subDirectoryMount
      (segment : List UInt8)
      (childOwnerRoot : PrincipalPin)
      (attenuatedOpsMask : BitVec 64)
  deriving DecidableEq, Repr

/-- Decrypted versioned capability directory router for a named principal. -/
structure LivingPrincipalRecord where
  recordSeq : Nat
  principalPin : PrincipalPin
  edgeLabel : Option (List UInt8)
  slots : List RoutedCapSlot
  deriving DecidableEq, Repr

/-- Priority tier from which `zookoResolve` answered a human query (`LocalPetname > EdgeName > DirectoryName > Direct`). -/
inductive ZookoResolved where
  | fromLocalPetname (pin : PrincipalPin)
  | fromEdgeName (pin : PrincipalPin)
  | fromDirectoryName (pin : PrincipalPin)
  | fromDirectKey (pin : PrincipalPin)
  deriving DecidableEq, Repr

/-- Client-side Zooko resolution book inside the isolated Cipherclerk worker. -/
structure ZookoResolverBook where
  localPetnames : List (List UInt8 × PrincipalPin)
  edgeNames : List (List UInt8 × PrincipalPin)
  directoryNames : List (List UInt8 × LivingPrincipalRecord)
  deriving DecidableEq, Repr

def lookupAssocPin (label : List UInt8) : List (List UInt8 × PrincipalPin) → Option PrincipalPin
  | [] => none
  | (k, v) :: rest => if k == label then some v else lookupAssocPin label rest

def lookupDirRecord (label : List UInt8) :
    List (List UInt8 × LivingPrincipalRecord) → Option LivingPrincipalRecord
  | [] => none
  | (k, r) :: rest => if k == label then some r else lookupDirRecord label rest

/-- Deterministic Zooko resolution enforcing strict priority:
`LocalPetname > EdgeName > DirectoryName > Direct`. -/
def zookoResolve (book : ZookoResolverBook) (label : List UInt8)
    (directFallback : Option PrincipalPin := none) : Option ZookoResolved :=
  match lookupAssocPin label book.localPetnames with
  | some pin => some (.fromLocalPetname pin)
  | none =>
    match lookupAssocPin label book.edgeNames with
    | some pin => some (.fromEdgeName pin)
    | none =>
      match lookupDirRecord label book.directoryNames with
      | some rec => some (.fromDirectoryName rec.principalPin)
      | none =>
        match directFallback with
        | some pin => some (.fromDirectKey pin)
        | none => none

/-- Look up a `SubDirectoryMount` slot matching `seg` inside `rec.slots`. -/
def findSubMount? (seg : List UInt8) : List RoutedCapSlot → Option (PrincipalPin × BitVec 64)
  | [] => none
  | .subDirectoryMount s childRoot mask :: rest =>
    if s == seg then some (childRoot, mask) else findSubMount? seg rest
  | _ :: rest => findSubMount? seg rest

/-- Traverse a hierarchical `@owner/sub₁/sub₂/...` SDSI mount path, narrowing `effectiveOpsMask`
at each `SubDirectoryMount` hop via bitwise `&&&`. -/
def resolveDelegatedMountPath (fetchChild : PrincipalPin → List UInt8 → Option LivingPrincipalRecord) :
    LivingPrincipalRecord → BitVec 64 → List (List UInt8) → Option (LivingPrincipalRecord × BitVec 64)
  | cur, mask, [] => some (cur, mask)
  | cur, mask, seg :: rest =>
    match findSubMount? seg cur.slots with
    | none => none
    | some (childRoot, childMask) =>
      match fetchChild childRoot seg with
      | none => none
      | some childRec =>
        if childRec.principalPin == childRoot then
          resolveDelegatedMountPath fetchChild childRec (mask &&& childMask) rest
        else none

/-- **Pillar V.1 Anti-Phishing Theorem (`local_petname_immune_to_directory_rename`):**
Once `label` is locally pinned in `book.localPetnames` to `pinnedPin`, **no** mutation, registration,
hijack, or self-asserted `edgeLabel` in `edgeNames`, `directoryNames`, or `directFallback` can ever
redirect `zookoResolve` away from `.fromLocalPetname pinnedPin`! -/
theorem local_petname_immune_to_directory_rename
    (localPets : List (List UInt8 × PrincipalPin))
    (edge₁ edge₂ : List (List UInt8 × PrincipalPin))
    (dir₁ dir₂ : List (List UInt8 × LivingPrincipalRecord))
    (fb₁ fb₂ : Option PrincipalPin)
    (label : List UInt8) (pinnedPin : PrincipalPin)
    (hPinned : lookupAssocPin label localPets = some pinnedPin) :
    zookoResolve ⟨localPets, edge₁, dir₁⟩ label fb₁ = some (.fromLocalPetname pinnedPin) ∧
    zookoResolve ⟨localPets, edge₂, dir₂⟩ label fb₂ = some (.fromLocalPetname pinnedPin) := by
  simp [zookoResolve, hPinned]

/-- **Hierarchical Mount Attenuation (`subDirectoryMount_attenuates_opsMask`):**
Any multi-hop `@owner/sub₁/...` path resolved through `resolveDelegatedMountPath` yields an
`effectiveMask` whose permitted bits are a subset of the root `initialMask`
(`effectiveMask &&& initialMask = effectiveMask` — a child mount never widens authority!). -/
theorem subDirectoryMount_attenuates_opsMask
    (fetchChild : PrincipalPin → List UInt8 → Option LivingPrincipalRecord) :
    ∀ (segs : List (List UInt8)) (rootRec leafRec : LivingPrincipalRecord)
      (initialMask effectiveMask : BitVec 64),
      resolveDelegatedMountPath fetchChild rootRec initialMask segs = some (leafRec, effectiveMask) →
      effectiveMask &&& initialMask = effectiveMask
  | [], _, _, initialMask, effectiveMask, h => by
    simp only [resolveDelegatedMountPath, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2, BitVec.and_self]
  | seg :: rest, rootRec, leafRec, initialMask, effectiveMask, h => by
    unfold resolveDelegatedMountPath at h
    cases hM : findSubMount? seg rootRec.slots with
    | none => rw [hM] at h; cases h
    | some pair =>
      obtain ⟨childRoot, childMask⟩ := pair
      rw [hM] at h
      dsimp only at h
      cases hC : fetchChild childRoot seg with
      | none => rw [hC] at h; cases h
      | some childRec =>
        rw [hC] at h
        dsimp only at h
        split at h
        · have ih := subDirectoryMount_attenuates_opsMask fetchChild rest childRec leafRec
            (initialMask &&& childMask) effectiveMask h
          -- `effectiveMask &&& (initialMask &&& childMask) = effectiveMask` implies `effectiveMask &&& initialMask = effectiveMask`!
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          have hBit := congrArg (fun x : BitVec 64 => x.getLsbD i) ih
          simp only [BitVec.getLsbD_and] at hBit ⊢
          revert hBit
          cases effectiveMask.getLsbD i <;> cases initialMask.getLsbD i <;>
            cases childMask.getLsbD i <;> decide
        · cases h

/-- **Negative Tooth (`tooth_directory_rename_spoof_blocked_by_local_petname`):**
An attacker registers `"alice"` (`[0x61, 0x6C, 0x69, 0x63, 0x65]`) in the global directory AND
injects `"alice"` into `edgeNames` under `attackerPin = 9999#256`, while the user locally pinned
`"alice"` to `honestAlicePin = 1001#256`.
Without the local petname, resolution falls through to `attackerPin`; WITH the local petname,
`zookoResolve` unconditionally returns `.fromLocalPetname 1001#256`! -/
#tooth tooth_directory_rename_spoof_blocked_by_local_petname :
    let aliceBytes : List UInt8 := [0x61, 0x6C, 0x69, 0x63, 0x65]
    let honestPin : PrincipalPin := 1001#256
    let attackerPin : PrincipalPin := 9999#256
    let attackerRec : LivingPrincipalRecord := ⟨1, attackerPin, some aliceBytes, []⟩
    let unpinnedBook : ZookoResolverBook := ⟨[], [(aliceBytes, attackerPin)], [(aliceBytes, attackerRec)]⟩
    let pinnedBook : ZookoResolverBook := ⟨[(aliceBytes, honestPin)], [(aliceBytes, attackerPin)], [(aliceBytes, attackerRec)]⟩
    zookoResolve unpinnedBook aliceBytes none = some (.fromEdgeName attackerPin) ∧
    zookoResolve pinnedBook aliceBytes (some attackerPin) = some (.fromLocalPetname honestPin) := by
  decide

end PanZk.Zkvm.ObliviousDirectoryLookup

#assert_std_axioms
  PanZk.Zkvm.ObliviousDirectoryLookup.natAbs_sumQuorum_le
  PanZk.Zkvm.ObliviousDirectoryLookup.natAbs_mul_le
  PanZk.Zkvm.ObliviousDirectoryLookup.short_coeff_toprf_noise_bounded_no_wrap
  PanZk.Zkvm.ObliviousDirectoryLookup.tooth_naive_shamir_lagrange_overflows_q61
  PanZk.Zkvm.ObliviousDirectoryLookup.tooth_naive_shamir_lwr_codeword_decodes_in_one_release
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirPreDecryptVerify_completeness
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_freivalds_unique_bad_challenge
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirProbeMass_one
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirProbeMass_mul
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_affine_zero_count
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_dot_lt
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_secret_probe_exact
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_deviation_accepted_iff
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_secret_probes_exact
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirTupleMass_mul
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirTupleMass_one
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirTupleMass_all
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_independent_probes_exact
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_three_probes_174
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_stream_bounds
  PanZk.Zkvm.ObliviousDirectoryLookup.vpirProbeMass_congr
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_secret_verifier_exact
  PanZk.Zkvm.ObliviousDirectoryLookup.vpir_active_mirror_zero_selective_failure
  PanZk.Zkvm.ObliviousDirectoryLookup.tooth_post_decrypt_merkle_check_leaks_selective_failure_bit
  PanZk.Zkvm.ObliviousDirectoryLookup.local_petname_immune_to_directory_rename
  PanZk.Zkvm.ObliviousDirectoryLookup.subDirectoryMount_attenuates_opsMask
  PanZk.Zkvm.ObliviousDirectoryLookup.tooth_directory_rename_spoof_blocked_by_local_petname
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.monomial_short
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.checked_sound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.admitted_request_sound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.no_large_mask
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.seat_masks_independent
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.margin_rounds_exactly
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.scaled_error_le_radius
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.two_accepted_roundings
  PanZk.Zkvm.ObliviousDirectoryLookup.addSignedModQ_of_nonneg
  PanZk.Zkvm.ObliviousDirectoryLookup.addSignedModQ_of_neg
  PanZk.Zkvm.ObliviousDirectoryLookup.addSignedModQ_center_pos
  PanZk.Zkvm.ObliviousDirectoryLookup.addSignedModQ_center_neg
  PanZk.Zkvm.ObliviousDirectoryLookup.roundModP_of_center
  PanZk.Zkvm.ObliviousDirectoryLookup.dotModQ_add_right
  PanZk.Zkvm.ObliviousDirectoryLookup.dotModQ_comm
  PanZk.Zkvm.ObliviousDirectoryLookup.dotModQ_zeros_left
  PanZk.Zkvm.ObliviousDirectoryLookup.dotModQ_scale_left
  PanZk.Zkvm.ObliviousDirectoryLookup.dotModQ_matVec_assoc
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.bitDifference_short
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.signEncoding_short
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.concrete_radius
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_short_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.subset_noise_bound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.honest_rounding
