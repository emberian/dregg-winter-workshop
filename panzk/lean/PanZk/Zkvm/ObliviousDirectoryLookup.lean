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
The Rust prototypes are `oblivious_naming::{toprf::v4, vpir, living}`; nothing here is yet a refinement of that code.

1. **The key of a low-entropy handle** comes from a `(t, N)` lattice TOPRF of rank 12 over
   `Z_{2^64}[X]/(X^256 + 1)` with replicated ternary keys, rounded to one bit on each of 256 coefficients.
   - `Request.admitted_request_sound` gives the request relation `B = A r + e + H x` with ternary `r`, `e` under an
     explicit extraction obligation.
   - `Request.clear_rounds_exactly`, `Request.clear_transfers`, `Request.two_accepted_roundings`: a coefficient
     that is clear of both rounding boundaries rounds alike for every view within the radius.
   - `Request.noise_bound`, `Request.honest_rounding`: honest subshares and smudges stay within `Request.radius`,
     so the bit the runtime guard accepts is the bit of the value with the noise taken off.
   - `Request.unblind_identity`, `Request.lookup_correct`: products modulo `X^256 + 1` commute and associate, so
     the reader's unblinded value is `⟨H x, k⟩` plus that noise, and a coefficient the guard accepts is the bit of
     the noiseless function `Request.prf`.
   - `Request.lift_probe_mass_le`: the request proof's one projection lifted to `2^192` passes for at most one
     challenge in `2^128` when a committed coordinate is nonzero modulo `2^64`.
   - `Request.OneMoreGame`, `Request.directoryGame`: the one-more game of the metered service, as definitions.
   - `Request.tooth_short_unwrapped_hash_gives_exact_key_equations`: a short hash that never wraps hands the
     reader exact equations in the key.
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

/-! ### Rank-twelve requests modulo `2^64`, and one-bit rounding with a clear margin

The function is `oblivious_naming::toprf::v4`: a module of rank 12 over `Z_q[X]/(X^256 + 1)` with
`q = 2^64`. A request is `B = A r + e + H x` for ternary `r` and `e`. The seats return `⟨B, K⟩` plus
noise, the reader takes off `⟨r, pk⟩` and rounds each of the 256 coefficients to one bit, refusing a
coefficient that the noise bound could move across a rounding boundary.

The hash `H` is a parameter: its uniformity is a property of the hash and is not stated here. The
proof system is outside the integer model; the extraction obligation of `admitted_request_sound` is
that boundary. The lattice estimates behind rank 12 are not a Lean statement.
-/

namespace Request

abbrev Coeff := Fin 256
abbrev Poly := Coeff → Int
/-- Twelve ring elements: 3072 coordinates. -/
abbrev Vec := Fin 12 → Poly
abbrev Mat := Fin 12 → Fin 12 → Poly

def q : Nat := 2 ^ 64

def short (p : Poly) (b : Nat) : Prop := ∀ i, (p i).natAbs ≤ b

/-- The term at index i comes from j and (i-j) mod 256. Crossing 256 changes the sign. -/
def twist (p : Poly) (j i : Coeff) : Int :=
  let a := p (i - j)
  if j.val ≤ i.val then a else -a

def product (a b : Poly) (i : Coeff) : Int :=
  sumQuorum (List.finRange 256) fun j => a j * twist b j i

/-- `(A r)[i] = Σ_j A i j ⋆ r j`. -/
def apply (A : Mat) (r : Vec) (i : Fin 12) : Poly :=
  fun c => sumQuorum (List.finRange 12) fun j => product (A i j) (r j) c

/-- `⟨u, v⟩ = Σ_i u i ⋆ v i`. -/
def inner (u v : Vec) : Poly :=
  fun c => sumQuorum (List.finRange 12) fun i => product (u i) (v i) c

structure Opening (X : Type) where
  x : X
  r : Vec
  e : Vec

/-- `B = A r + e + H x` coefficient by coefficient modulo `2^64`. `H` is any function: its
uniformity is a property of the hash, outside this relation. -/
def equations {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X) : Prop :=
  ∀ i c, B i c = (apply A w.r i c + w.e i c + H w.x i c) % (q : Int)

/-- The canonical request, with each coefficient represented in [0,q). -/
def render {X : Type} (A : Mat) (H : X → Vec) (w : Opening X) : Vec :=
  fun i c => (apply A w.r i c + w.e i c + H w.x i c) % (q : Int)

/-- Compare the received representatives at all 12 × 256 coordinates.
The shortness checks on the opening are separate. -/
def checkCoeffs {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 256).all fun c => decide (B i c = render A H w i c)

theorem equations_of_check {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (h : checkCoeffs A H B w = true) : equations A H B w := by
  intro i c
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row c (List.mem_finRange c))

theorem checkCoeffs_iff {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X) :
    checkCoeffs A H B w = true ↔ B = render A H w := by
  constructor
  · intro h
    funext i c
    exact equations_of_check h i c
  · rintro rfl
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun c _ => decide_eq_true rfl

/-- Changing even the final coefficient prevents acceptance. -/
#tooth tooth_last_coefficient : ∀ {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X),
    B 11 255 ≠ render A H w 11 255 → checkCoeffs A H B w = false := by
  intro X A H B w diff
  exact Bool.eq_false_iff.mpr fun h => diff (equations_of_check h 11 255)

#assert_std_axioms equations_of_check checkCoeffs_iff tooth_last_coefficient

def valid {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X) : Prop :=
  (∀ j, short (w.r j) 1) ∧ (∀ i, short (w.e i) 1) ∧ equations A H B w

/-- The integer representatives of two checked bit wires encode one ternary coefficient. -/
def bitDifference (z : Int) : Prop :=
  ∃ a b : Int, a * (a-1) = 0 ∧ b * (b-1) = 0 ∧ z = a - b

theorem bitDifference_short {z : Int} (h : bitDifference z) : z.natAbs ≤ 1 := by
  obtain ⟨a,b,ha,hb,hz⟩ := h
  have := Int.mul_eq_zero.mp ha
  have := Int.mul_eq_zero.mp hb
  omega

/-- The arithmetic checks on an extracted witness. A proof of this implication for
the Fiat-Shamir transcript itself would additionally require cryptographic assumptions. -/
structure Checked {X : Type} (A : Mat) (H : X → Vec) (B : Vec) (w : Opening X) : Prop where
  r : ∀ j c, bitDifference (w.r j c)
  e : ∀ i c, bitDifference (w.e i c)
  linear : equations A H B w

theorem checked_sound {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (h : Checked A H B w) : valid A H B w := by
  refine ⟨?_, ?_, h.linear⟩
  · intro j c
    exact bitDifference_short (h.r j c)
  · intro i c
    exact bitDifference_short (h.e i c)

def admit {P : Type} (pinned ticket : Bool) (verify : Vec → P → Bool)
    (B : Vec) (proof : P) : Bool := pinned && ticket && verify B proof

theorem admitted_request_sound {P X : Type} {A : Mat} {H : X → Vec}
    {verify : Vec → P → Bool} {pinned ticket : Bool} {B : Vec} {proof : P}
    (extract : ∀ B p, verify B p = true → ∃ w, Checked A H B w)
    (h : admit pinned ticket verify B proof = true) :
    pinned = true ∧ ticket = true ∧ ∃ w, valid A H B w := by
  simp only [admit, Bool.and_eq_true] at h
  obtain ⟨w, hw⟩ := extract B proof h.2
  exact ⟨h.1.1, h.1.2, w, checked_sound hw⟩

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

/-! #### Rounding one coefficient to one bit -/

/-- `1` iff the nearest multiple of `2^63` is odd: the residue modulo `2^64` lies in
`[2^62, 3 · 2^62)`. -/
def roundBit (z : Nat) : Bool := decide (2 ^ 62 ≤ z % 2 ^ 64 ∧ z % 2 ^ 64 < 3 * 2 ^ 62)

/-- `z` is at distance at least `radius` from both rounding boundaries (`2^62` and `3 · 2^62`),
cyclically. This is the guard of the Rust `round`. -/
def clear (z radius : Nat) : Prop :=
  let u := (z + 2 ^ 62) % 2 ^ 63
  radius ≤ u ∧ u + radius < 2 ^ 63

theorem clear_def (z radius : Nat) :
    clear z radius ↔
      radius ≤ (z + 2 ^ 62) % 2 ^ 63 ∧ (z + 2 ^ 62) % 2 ^ 63 + radius < 2 ^ 63 :=
  Iff.rfl

/-- The rounded bit is the top bit of `z + 2^62` modulo `2^64`, which is how the Rust computes it. -/
theorem roundBit_eq_top_bit (z : Nat) :
    roundBit z = decide (2 ^ 63 ≤ (z + 2 ^ 62) % 2 ^ 64) := by
  unfold roundBit
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

/-- `addSignedModQ q z d` is the residue of `z + d` modulo `2^64`. -/
theorem addSignedModQ_q (z : Nat) (d : Int) :
    ((addSignedModQ q z d : Nat) : Int) = ((z : Int) + d) % ((2 ^ 64 : Nat) : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

/-- A clear coefficient rounds the same after any move of at most `radius`. -/
theorem clear_rounds_exactly {z radius : Nat} {d : Int}
    (hc : clear z radius) (hd : d.natAbs ≤ radius) :
    roundBit (addSignedModQ q z d) = roundBit z := by
  have hy := addSignedModQ_q z d
  have hu := (clear_def z radius).mp hc
  unfold roundBit
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

/-- Two views of one value `c`, off by at most `ra` and `rb`. If the first is clear at radius
`ra + 2 * rb`, the second is clear at `rb`: the views differ by at most `ra + rb`, and `rb` more
is the margin the second needs. A registrant who sees that margin knows every reader within `rb`
accepts. -/
theorem clear_transfers {c ra rb : Nat} {da db : Int}
    (hda : da.natAbs ≤ ra) (hdb : db.natAbs ≤ rb)
    (h : clear (addSignedModQ q c da) (ra + 2 * rb)) :
    clear (addSignedModQ q c db) rb := by
  have ha := addSignedModQ_q c da
  have hb := addSignedModQ_q c db
  have hu := (clear_def _ _).mp h
  apply (clear_def _ _).mpr
  omega

/-- Two noisy views of one centre, each clear at its own radius, round alike. -/
theorem two_accepted_roundings {a b center ra rb : Nat} {da db : Int}
    (ma : clear a ra) (mb : clear b rb)
    (ea : da.natAbs ≤ ra) (eb : db.natAbs ≤ rb)
    (ca : addSignedModQ q a da = center) (cb : addSignedModQ q b db = center) :
    roundBit a = roundBit b := by
  rw [← clear_rounds_exactly ma ea, ← clear_rounds_exactly mb eb, ca, cb]

/-! #### The honest noise and the runtime guard -/

/-- The sum of the absolute values of the coefficients. -/
def weight (p : Poly) : Nat :=
  (List.finRange 256).foldr (fun j total => (p j).natAbs + total) 0

theorem twist_short {p : Poly} {b : Nat} (h : short p b) (j i : Coeff) :
    (twist p j i).natAbs ≤ b := by
  unfold twist
  dsimp only
  split <;> try rw [Int.natAbs_neg]
  all_goals exact h _

theorem product_short_right (a : Poly) {b : Poly} (h : short b 1) (i : Coeff) :
    (product a b i).natAbs ≤ weight a := by
  have aux (l : List Coeff) :
      (sumQuorum l fun j => a j * twist b j i).natAbs ≤
        l.foldr (fun j total => (a j).natAbs + total) (0 : Nat) := by
    induction l with
    | nil => simp [sumQuorum]
    | cons j l ih =>
      have hp := natAbs_mul_le (Nat.le_refl (a j).natAbs) (twist_short h j i)
      rw [Nat.mul_one] at hp
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hp ih)
  exact aux _

/-- A product of two ternary polynomials: 256 terms of absolute value at most one. -/
theorem product_short_both {a b : Poly} (ha : short a 1) (hb : short b 1) (c : Coeff) :
    (product a b c).natAbs ≤ 256 := by
  unfold product
  apply Nat.le_trans (natAbs_sumQuorum_le _ _ 1 ?_)
  · simp
  · intro j _
    exact natAbs_mul_le (ha j) (twist_short hb j c)

theorem inner_short_both {u v : Vec} (hu : ∀ i, short (u i) 1) (hv : ∀ i, short (v i) 1)
    (c : Coeff) : (inner u v c).natAbs ≤ 3072 := by
  show (sumQuorum (List.finRange 12) fun i => product (u i) (v i) c).natAbs ≤ 3072
  apply Nat.le_trans (natAbs_sumQuorum_le _ _ 256 ?_)
  · simp
  · intro i _
    exact product_short_both (hu i) (hv i) c

/-- One subset of the replicated sharing: a ternary key and the ternary error of its public key
`vk = Aᵀ key + err`. -/
structure Subshare where
  key : Vec
  err : Vec
  keyShort : ∀ i, short (key i) 1
  errShort : ∀ j, short (err j) 1

/-- What is left after `⟨r, pk⟩` is taken off: `⟨e, k⟩ − ⟨r, e_vk⟩`. -/
def subsetNoise {X : Type} (w : Opening X) (s : Subshare) : Poly :=
  fun c => inner w.e s.key c - inner w.r s.err c

theorem subset_noise_bound {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : valid A H B w) (s : Subshare) (c : Coeff) :
    (subsetNoise w s c).natAbs ≤ 6144 := by
  have h1 := inner_short_both hw.2.1 s.keyShort c
  have h2 := inner_short_both hw.1 s.errShort c
  have tri := Int.natAbs_sub_le (inner w.e s.key c) (inner w.r s.err c)
  show (inner w.e s.key c - inner w.r s.err c).natAbs ≤ 6144
  omega

/-- The Rust `radius`: 6144 per subset and `2^30` per seat (four draws on `[-2^28, 2^28]`). -/
def radius (subsets seats : Nat) : Nat := subsets * 6144 + seats * 2 ^ 30

def noise {X : Type} (w : Opening X) (ss : List Subshare) (smudges : List Poly) : Poly :=
  fun c => (sumQuorum ss fun s => subsetNoise w s c) + (sumQuorum smudges fun p => p c)

/-- The noise of an honest lookup stays within `radius`. -/
theorem noise_bound {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : valid A H B w) (ss : List Subshare) (smudges : List Poly)
    (hs : ∀ p ∈ smudges, short p (2 ^ 30)) (c : Coeff) :
    (noise w ss smudges c).natAbs ≤ radius ss.length smudges.length := by
  have hu := natAbs_sumQuorum_le ss (fun s => subsetNoise w s c) 6144
    (fun s _ => subset_noise_bound hw s c)
  have hv := natAbs_sumQuorum_le smudges (fun p => p c) (2 ^ 30) (fun p hp => hs p hp c)
  unfold radius
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hu hv)

/-- For a valid opening and honest shares, a coefficient `z` that the runtime guard accepts
rounds to the same bit as `z` with the noise taken off. -/
theorem honest_rounding {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : valid A H B w) (ss : List Subshare) (smudges : List Poly)
    (hs : ∀ p ∈ smudges, short p (2 ^ 30)) (c : Coeff) (z : Nat)
    (hc : clear z (radius ss.length smudges.length)) :
    roundBit (addSignedModQ q z (-(noise w ss smudges c))) = roundBit z := by
  apply clear_rounds_exactly hc
  rw [Int.natAbs_neg]
  exact noise_bound hw ss smudges hs c

/-- How often the guard refuses. A coefficient is refused on `4 * radius` of its `2^64` values
and there are 256 coefficients. For the largest committee (252 subsets, 10 seats) that is between
`2^43` and `2^44` of `2^64`: below `2^-20` per lookup. For two of three seats it is between `2^41`
and `2^42`. -/
theorem concrete_radius :
    2 ^ 43 ≤ 256 * 4 * radius 252 10 ∧ 256 * 4 * radius 252 10 < 2 ^ 44 ∧
    2 ^ 41 ≤ 256 * 4 * radius 3 2 ∧ 256 * 4 * radius 3 2 < 2 ^ 42 := by decide

/-! #### The unblinding identity and the lookup end to end

Products modulo `X^256 + 1` are commutative and associative, so `⟨A r, k⟩ = ⟨r, Aᵀ k⟩`, and what the
reader holds after taking `⟨r, pk⟩` off the seats' sum is `⟨H x, k⟩` plus the noise bounded above.
The two laws are proved on the extension of a polynomial to all exponents, where `X^256 = −1`, as
sums over one period. -/

theorem sumQuorum_zero {α : Type} (l : List α) : sumQuorum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (0 : Int) + sumQuorum xs (fun _ => 0) = 0
    omega

theorem sumQuorum_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumQuorum (l₁ ++ l₂) f = sumQuorum l₁ f + sumQuorum l₂ f := by
  induction l₁ with
  | nil =>
    show sumQuorum l₂ f = 0 + sumQuorum l₂ f
    omega
  | cons x xs ih =>
    show f x + sumQuorum (xs ++ l₂) f = f x + sumQuorum xs f + sumQuorum l₂ f
    omega

theorem sumQuorum_map {α β : Type} (g : α → β) (l : List α) (f : β → Int) :
    sumQuorum (l.map g) f = sumQuorum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show f (g x) + sumQuorum (xs.map g) f = f (g x) + sumQuorum xs (fun a => f (g a))
    omega

theorem sumQuorum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a = g a) :
    sumQuorum l f = sumQuorum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    show f x + sumQuorum xs f = g x + sumQuorum xs g
    omega

theorem sumQuorum_add {α : Type} (l : List α) (f g : α → Int) :
    sumQuorum l (fun a => f a + g a) = sumQuorum l f + sumQuorum l g := by
  induction l with
  | nil =>
    show (0 : Int) = 0 + 0
    omega
  | cons x xs ih =>
    show f x + g x + sumQuorum xs (fun a => f a + g a) =
      f x + sumQuorum xs f + (g x + sumQuorum xs g)
    omega

theorem sumQuorum_neg {α : Type} (l : List α) (f : α → Int) :
    sumQuorum l (fun a => -f a) = -sumQuorum l f := by
  induction l with
  | nil =>
    show (0 : Int) = -0
    omega
  | cons x xs ih =>
    show -f x + sumQuorum xs (fun a => -f a) = -(f x + sumQuorum xs f)
    omega

theorem sumQuorum_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumQuorum l (fun a => f a * c) = sumQuorum l f * c := by
  induction l with
  | nil =>
    show (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | cons x xs ih =>
    show f x * c + sumQuorum xs (fun a => f a * c) = (f x + sumQuorum xs f) * c
    rw [ih, Int.add_mul]

theorem sumQuorum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumQuorum l₁ (fun a => sumQuorum l₂ (fun b => f a b)) =
      sumQuorum l₂ (fun b => sumQuorum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    show (0 : Int) = sumQuorum l₂ (fun _ => 0)
    rw [sumQuorum_zero]
  | cons x xs ih =>
    show sumQuorum l₂ (fun b => f x b) + sumQuorum xs (fun a => sumQuorum l₂ (fun b => f a b)) =
      sumQuorum l₂ (fun b => f x b + sumQuorum xs (fun a => f a b))
    rw [sumQuorum_add l₂ (fun b => f x b) (fun b => sumQuorum xs (fun a => f a b)), ih]

theorem sumQuorum_emod_congr {α : Type} (m : Int) (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, f a % m = g a % m) : sumQuorum l f % m = sumQuorum l g % m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    show (f x + sumQuorum xs f) % m = (g x + sumQuorum xs g) % m
    rw [Int.add_emod, hx, hxs, ← Int.add_emod]

/-- `Σ_{j < n} f j`. -/
def rsum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => rsum n f + f n

theorem rsum_zero (n : Nat) : rsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show rsum n (fun _ => 0) + 0 = 0
    omega

theorem rsum_congr (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j = g j) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hlt := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    show rsum n f + f n = rsum n g + g n
    omega

theorem rsum_add (n : Nat) (f g : Nat → Int) :
    rsum n (fun j => f j + g j) = rsum n f + rsum n g := by
  induction n with
  | zero =>
    show (0 : Int) = 0 + 0
    omega
  | succ n ih =>
    show rsum n (fun j => f j + g j) + (f n + g n) = rsum n f + f n + (rsum n g + g n)
    omega

theorem rsum_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    rsum n (fun j => c * f j) = c * rsum n f := by
  induction n with
  | zero =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ n ih =>
    show rsum n (fun j => c * f j) + c * f n = c * (rsum n f + f n)
    rw [ih, Int.mul_add]

theorem rsum_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    rsum n (fun j => f j * c) = rsum n f * c := by
  induction n with
  | zero =>
    show (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ n ih =>
    show rsum n (fun j => f j * c) + f n * c = (rsum n f + f n) * c
    rw [ih, Int.add_mul]

theorem rsum_swap (n m : Nat) (f : Nat → Nat → Int) :
    rsum n (fun i => rsum m (fun j => f i j)) = rsum m (fun j => rsum n (fun i => f i j)) := by
  induction n with
  | zero =>
    show (0 : Int) = rsum m (fun _ => 0)
    rw [rsum_zero]
  | succ n ih =>
    show rsum n (fun i => rsum m (fun j => f i j)) + rsum m (fun j => f n j) =
      rsum m (fun j => rsum n (fun i => f i j) + f n j)
    rw [rsum_add m (fun j => rsum n (fun i => f i j)) (fun j => f n j), ih]

/-- Moving the window of a sum by one. -/
theorem rsum_shift_one (n : Nat) (h : Nat → Int) :
    rsum n (fun j => h (j + 1)) + h 0 = rsum n h + h n := by
  induction n with
  | zero =>
    show (0 : Int) + h 0 = 0 + h 0
    omega
  | succ n ih =>
    show rsum n (fun j => h (j + 1)) + h (n + 1) + h 0 = rsum n h + h n + h (n + 1)
    omega

/-- A sum over one period does not depend on where the period starts. -/
theorem rsum_shift (n : Nat) (h : Nat → Int) :
    ∀ (l : Nat), (∀ t, t < l → h (t + n) = h t) → rsum n (fun j => h (j + l)) = rsum n h
  | 0, _ => rfl
  | l + 1, per => by
    have ih : rsum n (fun j => h (j + l)) = rsum n h :=
      rsum_shift n h l (fun t ht => per t (Nat.lt_succ_of_lt ht))
    have moved : rsum n (fun j => h (j + 1 + l)) + h (0 + l) =
        rsum n (fun j => h (j + l)) + h (n + l) := rsum_shift_one n (fun j => h (j + l))
    have e0 : h (0 + l) = h l := congrArg h (Nat.zero_add l)
    have en : h (n + l) = h l := (congrArg h (Nat.add_comm n l)).trans (per l (Nat.lt_succ_self l))
    have cg : rsum n (fun j => h (j + (l + 1))) = rsum n (fun j => h (j + 1 + l)) :=
      rsum_congr n _ _ (fun j _ => congrArg h (by omega : j + (l + 1) = j + 1 + l))
    omega

/-- A sum read backwards. -/
theorem rsum_reflect : ∀ (n : Nat) (h : Nat → Int), rsum n (fun j => h (n - 1 - j)) = rsum n h
  | 0, _ => rfl
  | n + 1, h => by
    have ih : rsum n (fun j => h (n - 1 - j + 1)) = rsum n (fun j => h (j + 1)) :=
      rsum_reflect n (fun j => h (j + 1))
    have moved := rsum_shift_one n h
    have cg : rsum n (fun j => h (n + 1 - 1 - j)) = rsum n (fun j => h (n - 1 - j + 1)) :=
      rsum_congr n _ _ (fun j hj => congrArg h (by omega : n + 1 - 1 - j = n - 1 - j + 1))
    have e0 : h (n + 1 - 1 - n) = h 0 := congrArg h (by omega : n + 1 - 1 - n = 0)
    show rsum n (fun j => h (n + 1 - 1 - j)) + h (n + 1 - 1 - n) = rsum n h + h n
    omega

/-- A sum over `Fin n` as a sum over the naturals below `n`. -/
theorem sumQuorum_finRange : ∀ (n : Nat) (F : Fin n → Int) (G : Nat → Int),
    (∀ i : Fin n, G i.val = F i) → sumQuorum (List.finRange n) F = rsum n G
  | 0, _, _, _ => by simp [sumQuorum, rsum]
  | n + 1, F, G, h => by
    have ih := sumQuorum_finRange n (fun i => F i.castSucc) G (fun i => h i.castSucc)
    have hl : G n = F (Fin.last n) := h (Fin.last n)
    rw [List.finRange_succ_last, sumQuorum_append, sumQuorum_map, ih]
    show rsum n G + (F (Fin.last n) + 0) = rsum n G + G n
    omega

/-- The coefficient of `X^n` for any exponent `n`, with `X^256 = −1`. -/
def wrap (p : Poly) (n : Nat) : Int :=
  if n / 256 % 2 = 0 then p ⟨n % 256, Nat.mod_lt n (by decide)⟩
  else -p ⟨n % 256, Nat.mod_lt n (by decide)⟩

theorem wrap_val (p : Poly) (j : Coeff) : wrap p j.val = p j := by
  have hj := j.isLt
  have e : (⟨j.val % 256, Nat.mod_lt j.val (by decide)⟩ : Coeff) = j :=
    Fin.ext (Nat.mod_eq_of_lt hj)
  unfold wrap
  rw [e]
  split <;> omega

theorem wrap_anti (p : Poly) (n : Nat) : wrap p (n + 256) = -wrap p n := by
  have e : (⟨(n + 256) % 256, Nat.mod_lt (n + 256) (by decide)⟩ : Coeff) =
      ⟨n % 256, Nat.mod_lt n (by decide)⟩ :=
    Fin.ext (by show (n + 256) % 256 = n % 256; omega)
  unfold wrap
  rw [e]
  split <;> split <;> omega

theorem twist_eq_wrap (b : Poly) (j i : Coeff) : twist b j i = wrap b (i.val + 512 - j.val) := by
  have hj := j.isLt
  have hi := i.isLt
  have hv : (i - j).val = (256 - j.val + i.val) % 256 := Fin.val_sub i j
  have e : (⟨(i.val + 512 - j.val) % 256,
      Nat.mod_lt (i.val + 512 - j.val) (by decide)⟩ : Coeff) = i - j :=
    Fin.ext (by show (i.val + 512 - j.val) % 256 = (i - j).val; omega)
  unfold twist wrap
  dsimp only
  rw [e]
  split <;> split <;> omega

/-- One period of the product of two sequences. Exponents are offset by `512` so that no
subtraction is cut off at zero. -/
def convolve (f g : Nat → Int) (n : Nat) : Int := rsum 256 fun j => f j * g (n + 512 - j)

theorem product_eq_convolve (a b : Poly) (i : Coeff) :
    product a b i = convolve (wrap a) (wrap b) i.val :=
  sumQuorum_finRange 256 (fun j => a j * twist b j i)
    (fun j => wrap a j * wrap b (i.val + 512 - j)) (fun j => by
      show wrap a j.val * wrap b (i.val + 512 - j.val) = a j * twist b j i
      rw [wrap_val, twist_eq_wrap])

/-- Two sequences with `X^256 = −1` that agree on one period agree everywhere. -/
theorem anti_determined {F G : Nat → Int} (hF : ∀ n, F (n + 256) = -F n)
    (hG : ∀ n, G (n + 256) = -G n) (h : ∀ n, n < 256 → F n = G n) :
    ∀ (k n : Nat), n < 256 * (k + 1) → F n = G n
  | 0, n, hn => h n (by omega)
  | k + 1, n, hn => by
    by_cases hlt : n < 256
    · exact h n hlt
    · have ih := anti_determined hF hG h k (n - 256) (by omega)
      have e : n = n - 256 + 256 := by omega
      have f1 : F n = -F (n - 256) := (congrArg F e).trans (hF (n - 256))
      have g1 : G n = -G (n - 256) := (congrArg G e).trans (hG (n - 256))
      omega

theorem convolve_anti (f : Nat → Int) {g : Nat → Int} (hg : ∀ n, g (n + 256) = -g n)
    (n : Nat) : convolve f g (n + 256) = -convolve f g n := by
  have cg : rsum 256 (fun j => f j * g (n + 256 + 512 - j)) =
      rsum 256 (fun j => -(f j * g (n + 512 - j))) := by
    apply rsum_congr
    intro j hj
    show f j * g (n + 256 + 512 - j) = -(f j * g (n + 512 - j))
    have e : n + 256 + 512 - j = n + 512 - j + 256 := by omega
    have g1 : g (n + 256 + 512 - j) = -g (n + 512 - j) :=
      (congrArg g e).trans (hg (n + 512 - j))
    rw [g1, Int.mul_neg]
  have ng : rsum 256 (fun j => -(f j * g (n + 512 - j))) =
      -rsum 256 (fun j => f j * g (n + 512 - j)) := by
    have m := rsum_mul_left (-1) 256 (fun j => f j * g (n + 512 - j))
    have cg2 : rsum 256 (fun j => -(f j * g (n + 512 - j))) =
        rsum 256 (fun j => -1 * (f j * g (n + 512 - j))) :=
      rsum_congr 256 _ _ (fun j _ => (Int.neg_one_mul _).symm)
    rw [cg2, m, Int.neg_one_mul]
  exact cg.trans ng

theorem wrap_product (a b : Poly) (n : Nat) :
    wrap (product a b) n = convolve (wrap a) (wrap b) n :=
  anti_determined (F := wrap (product a b)) (G := convolve (wrap a) (wrap b))
    (wrap_anti (product a b)) (convolve_anti (wrap a) (g := wrap b) (wrap_anti b))
    (fun m hm => (wrap_val (product a b) ⟨m, hm⟩).trans (product_eq_convolve a b ⟨m, hm⟩))
    n n (by omega)

/-- A sequence with `X^256 = −1` has period `512`. -/
theorem anti_period {g : Nat → Int} (hg : ∀ n, g (n + 256) = -g n) (n : Nat) :
    g (n + 512) = g n := by
  have h1 := hg (n + 256)
  have h2 := hg n
  have e : g (n + 512) = g (n + 256 + 256) := congrArg g (by omega : n + 512 = n + 256 + 256)
  omega

theorem convolve_comm {f g : Nat → Int} (hf : ∀ n, f (n + 256) = -f n)
    (hg : ∀ n, g (n + 256) = -g n) (n : Nat) : convolve f g n = convolve g f n := by
  -- The summand `f t * g (n + 1024 - t)` has period 256 in `t` while `t ≤ n + 768`.
  have per : ∀ t, t < n + 257 →
      f (t + 256) * g (n + 1024 - (t + 256)) = f t * g (n + 1024 - t) := by
    intro t ht
    have e : n + 1024 - t = n + 1024 - (t + 256) + 256 := by omega
    have g1 : g (n + 1024 - t) = -g (n + 1024 - (t + 256)) :=
      (congrArg g e).trans (hg (n + 1024 - (t + 256)))
    rw [hf t, g1, Int.neg_mul, Int.mul_neg]
  have s1 : convolve f g n = rsum 256 (fun t => f t * g (n + 1024 - t)) := by
    show rsum 256 (fun j => f j * g (n + 512 - j)) = rsum 256 (fun t => f t * g (n + 1024 - t))
    apply rsum_congr
    intro j hj
    show f j * g (n + 512 - j) = f j * g (n + 1024 - j)
    have e : n + 1024 - j = n + 512 - j + 512 := by omega
    have g1 : g (n + 1024 - j) = g (n + 512 - j) :=
      (congrArg g e).trans (anti_period hg (n + 512 - j))
    rw [g1]
  have s2 : rsum 256 (fun j => f (j + (n + 257)) * g (n + 1024 - (j + (n + 257)))) =
      rsum 256 (fun t => f t * g (n + 1024 - t)) :=
    rsum_shift 256 (fun t => f t * g (n + 1024 - t)) (n + 257) per
  have s3 : rsum 256 (fun j => g (256 - 1 - j) * f (n + 512 - (256 - 1 - j))) =
      rsum 256 (fun j => f (j + (n + 257)) * g (n + 1024 - (j + (n + 257)))) := by
    apply rsum_congr
    intro j hj
    show g (256 - 1 - j) * f (n + 512 - (256 - 1 - j)) =
      f (j + (n + 257)) * g (n + 1024 - (j + (n + 257)))
    have e1 : n + 512 - (256 - 1 - j) = j + (n + 257) := by omega
    have e2 : n + 1024 - (j + (n + 257)) = 256 - 1 - j + 512 := by omega
    have f1 : f (n + 512 - (256 - 1 - j)) = f (j + (n + 257)) := congrArg f e1
    have g1 : g (n + 1024 - (j + (n + 257))) = g (256 - 1 - j) :=
      (congrArg g e2).trans (anti_period hg (256 - 1 - j))
    rw [f1, g1, Int.mul_comm]
  have s4 : rsum 256 (fun j => g (256 - 1 - j) * f (n + 512 - (256 - 1 - j))) =
      convolve g f n := rsum_reflect 256 (fun t => g t * f (n + 512 - t))
  exact s1.trans (s2.symm.trans (s3.symm.trans s4))

theorem convolve_assoc (f : Nat → Int) {g h : Nat → Int} (hg : ∀ n, g (n + 256) = -g n)
    (hh : ∀ n, h (n + 256) = -h n) (n : Nat) :
    convolve (convolve f g) h n = convolve f (convolve g h) n := by
  have window : ∀ l, l < 256 →
      rsum 256 (fun j => g (j + 512 - l) * h (n + 512 - j)) = convolve g h (n + 512 - l) := by
    intro l hl
    have per : ∀ t, t < 512 - l →
        g (t + 256) * h (n + 1024 - l - (t + 256)) = g t * h (n + 1024 - l - t) := by
      intro t ht
      have e : n + 1024 - l - t = n + 1024 - l - (t + 256) + 256 := by omega
      have h1 : h (n + 1024 - l - t) = -h (n + 1024 - l - (t + 256)) :=
        (congrArg h e).trans (hh (n + 1024 - l - (t + 256)))
      rw [hg t, h1, Int.neg_mul, Int.mul_neg]
    have sh : rsum 256 (fun j => g (j + (512 - l)) * h (n + 1024 - l - (j + (512 - l)))) =
        rsum 256 (fun t => g t * h (n + 1024 - l - t)) :=
      rsum_shift 256 (fun t => g t * h (n + 1024 - l - t)) (512 - l) per
    have lhs : rsum 256 (fun j => g (j + 512 - l) * h (n + 512 - j)) =
        rsum 256 (fun j => g (j + (512 - l)) * h (n + 1024 - l - (j + (512 - l)))) := by
      apply rsum_congr
      intro j hj
      show g (j + 512 - l) * h (n + 512 - j) =
        g (j + (512 - l)) * h (n + 1024 - l - (j + (512 - l)))
      have e1 : j + 512 - l = j + (512 - l) := by omega
      have e2 : n + 512 - j = n + 1024 - l - (j + (512 - l)) := by omega
      rw [e1, e2]
    have rhs : convolve g h (n + 512 - l) = rsum 256 (fun t => g t * h (n + 1024 - l - t)) := by
      show rsum 256 (fun j => g j * h (n + 512 - l + 512 - j)) =
        rsum 256 (fun t => g t * h (n + 1024 - l - t))
      apply rsum_congr
      intro j hj
      show g j * h (n + 512 - l + 512 - j) = g j * h (n + 1024 - l - j)
      have e : n + 512 - l + 512 - j = n + 1024 - l - j := by omega
      rw [e]
    exact lhs.trans (sh.trans rhs.symm)
  have step1 :
      rsum 256 (fun j => rsum 256 (fun l => f l * g (j + 512 - l)) * h (n + 512 - j)) =
      rsum 256 (fun j => rsum 256 (fun l => f l * (g (j + 512 - l) * h (n + 512 - j)))) := by
    apply rsum_congr
    intro j _
    show rsum 256 (fun l => f l * g (j + 512 - l)) * h (n + 512 - j) =
      rsum 256 (fun l => f l * (g (j + 512 - l) * h (n + 512 - j)))
    have m := rsum_mul_right (h (n + 512 - j)) 256 (fun l => f l * g (j + 512 - l))
    have cg : rsum 256 (fun l => f l * g (j + 512 - l) * h (n + 512 - j)) =
        rsum 256 (fun l => f l * (g (j + 512 - l) * h (n + 512 - j))) :=
      rsum_congr 256 _ _ (fun l _ => Int.mul_assoc _ _ _)
    exact m.symm.trans cg
  have step2 :
      rsum 256 (fun l => rsum 256 (fun j => f l * (g (j + 512 - l) * h (n + 512 - j)))) =
      rsum 256 (fun l => f l * convolve g h (n + 512 - l)) := by
    apply rsum_congr
    intro l hl
    show rsum 256 (fun j => f l * (g (j + 512 - l) * h (n + 512 - j))) =
      f l * convolve g h (n + 512 - l)
    rw [rsum_mul_left (f l) 256 (fun j => g (j + 512 - l) * h (n + 512 - j)), window l hl]
  show rsum 256 (fun j => rsum 256 (fun l => f l * g (j + 512 - l)) * h (n + 512 - j)) =
    rsum 256 (fun l => f l * convolve g h (n + 512 - l))
  exact step1.trans
    ((rsum_swap 256 256 (fun j l => f l * (g (j + 512 - l) * h (n + 512 - j)))).trans step2)

theorem product_comm (a b : Poly) (i : Coeff) : product a b i = product b a i :=
  (product_eq_convolve a b i).trans
    ((convolve_comm (f := wrap a) (g := wrap b) (wrap_anti a) (wrap_anti b) i.val).trans
      (product_eq_convolve b a i).symm)

theorem product_assoc (a b c : Poly) (i : Coeff) :
    product (product a b) c i = product a (product b c) i := by
  have e1 : wrap (product a b) = convolve (wrap a) (wrap b) := funext (wrap_product a b)
  have e2 : wrap (product b c) = convolve (wrap b) (wrap c) := funext (wrap_product b c)
  have s1 := product_eq_convolve (product a b) c i
  have s2 := product_eq_convolve a (product b c) i
  rw [e1] at s1
  rw [e2] at s2
  exact s1.trans
    ((convolve_assoc (wrap a) (g := wrap b) (h := wrap c) (wrap_anti b) (wrap_anti c) i.val).trans
      s2.symm)

/-- `(a r) k = r (a k)`: the step from `⟨A r, k⟩` to `⟨r, Aᵀ k⟩`. -/
theorem product_rotate (a r k : Poly) (i : Coeff) :
    product (product a r) k i = product r (product a k) i := by
  have e : product a r = product r a := funext (product_comm a r)
  rw [e]
  exact product_assoc r a k i

theorem product_add_left (a a' b : Poly) (i : Coeff) :
    product (fun j => a j + a' j) b i = product a b i + product a' b i := by
  show sumQuorum (List.finRange 256) (fun j => (a j + a' j) * twist b j i) =
    sumQuorum (List.finRange 256) (fun j => a j * twist b j i) +
      sumQuorum (List.finRange 256) (fun j => a' j * twist b j i)
  rw [← sumQuorum_add]
  exact sumQuorum_congr _ _ _ (fun j _ => Int.add_mul _ _ _)

theorem product_add_right (a b b' : Poly) (i : Coeff) :
    product a (fun j => b j + b' j) i = product a b i + product a b' i := by
  have h1 := product_comm a (fun j => b j + b' j) i
  have h2 := product_add_left b b' a i
  have h3 := product_comm b a i
  have h4 := product_comm b' a i
  omega

/-- A sum of polynomials as the left factor. -/
theorem product_sum_left {α : Type} (T : List α) (g : α → Poly) (b : Poly) (i : Coeff) :
    product (fun c => sumQuorum T (fun t => g t c)) b i =
      sumQuorum T (fun t => product (g t) b i) := by
  show sumQuorum (List.finRange 256) (fun j => sumQuorum T (fun t => g t j) * twist b j i) =
    sumQuorum T (fun t => sumQuorum (List.finRange 256) (fun j => g t j * twist b j i))
  rw [sumQuorum_swap T (List.finRange 256) (fun t j => g t j * twist b j i)]
  exact sumQuorum_congr _ _ _
    (fun j _ => (sumQuorum_mul_right (twist b j i) T (fun t => g t j)).symm)

/-- A sum of polynomials as the right factor. -/
theorem product_sum_right {α : Type} (T : List α) (a : Poly) (g : α → Poly) (i : Coeff) :
    product a (fun c => sumQuorum T (fun t => g t c)) i =
      sumQuorum T (fun t => product a (g t) i) := by
  have h1 := product_comm a (fun c => sumQuorum T (fun t => g t c)) i
  have h2 := product_sum_left T g a i
  have h3 : sumQuorum T (fun t => product (g t) a i) = sumQuorum T (fun t => product a (g t) i) :=
    sumQuorum_congr _ _ _ (fun t _ => product_comm (g t) a i)
  omega

/-- Reducing the left factor modulo `m` does not change the product modulo `m`. -/
theorem product_emod_left (m : Int) (a a' b : Poly) (h : ∀ j, a j % m = a' j % m) (i : Coeff) :
    product a b i % m = product a' b i % m := by
  show sumQuorum (List.finRange 256) (fun j => a j * twist b j i) % m =
    sumQuorum (List.finRange 256) (fun j => a' j * twist b j i) % m
  apply sumQuorum_emod_congr
  intro j _
  show a j * twist b j i % m = a' j * twist b j i % m
  rw [Int.mul_emod, h j, ← Int.mul_emod]

theorem product_emod_right (m : Int) (a b b' : Poly) (h : ∀ j, b j % m = b' j % m) (i : Coeff) :
    product a b i % m = product a b' i % m := by
  rw [product_comm a b i, product_comm a b' i]
  exact product_emod_left m b b' a h i

/-- `⟨A r, k⟩ = ⟨r, Aᵀ k⟩`. -/
theorem inner_apply (A : Mat) (r k : Vec) (c : Coeff) :
    inner (apply A r) k c =
      inner r (fun j c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c := by
  have lhs : ∀ i, product
      (fun c' => sumQuorum (List.finRange 12) fun j => product (A i j) (r j) c') (k i) c =
      sumQuorum (List.finRange 12) (fun j => product (r j) (product (A i j) (k i)) c) := by
    intro i
    rw [product_sum_left (List.finRange 12) (fun j => product (A i j) (r j)) (k i) c]
    exact sumQuorum_congr _ _ _ (fun j _ => product_rotate (A i j) (r j) (k i) c)
  have rhs : ∀ j, product (r j)
      (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c =
      sumQuorum (List.finRange 12) (fun i => product (r j) (product (A i j) (k i)) c) := by
    intro j
    exact product_sum_right (List.finRange 12) (r j) (fun i => product (A i j) (k i)) c
  have e1 : sumQuorum (List.finRange 12) (fun i => product
      (fun c' => sumQuorum (List.finRange 12) fun j => product (A i j) (r j) c') (k i) c) =
      sumQuorum (List.finRange 12) (fun i =>
        sumQuorum (List.finRange 12) (fun j => product (r j) (product (A i j) (k i)) c)) :=
    sumQuorum_congr _ _ _ (fun i _ => lhs i)
  have e2 : sumQuorum (List.finRange 12) (fun j => product (r j)
      (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c) =
      sumQuorum (List.finRange 12) (fun j =>
        sumQuorum (List.finRange 12) (fun i => product (r j) (product (A i j) (k i)) c)) :=
    sumQuorum_congr _ _ _ (fun j _ => rhs j)
  show sumQuorum (List.finRange 12) (fun i => product
      (fun c' => sumQuorum (List.finRange 12) fun j => product (A i j) (r j) c') (k i) c) =
    sumQuorum (List.finRange 12) (fun j => product (r j)
      (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c)
  exact e1.trans
    ((sumQuorum_swap (List.finRange 12) (List.finRange 12)
      (fun i j => product (r j) (product (A i j) (k i)) c)).trans e2.symm)

/-- A sum of vectors as the right factor of an inner product. -/
theorem inner_sum_right {α : Type} (T : List α) (u : Vec) (g : α → Vec) (c : Coeff) :
    inner u (fun i c' => sumQuorum T (fun t => g t i c')) c =
      sumQuorum T (fun t => inner u (g t) c) := by
  have each : ∀ i, product (u i) (fun c' => sumQuorum T (fun t => g t i c')) c =
      sumQuorum T (fun t => product (u i) (g t i) c) := by
    intro i
    exact product_sum_right T (u i) (fun t => g t i) c
  have e1 : sumQuorum (List.finRange 12)
      (fun i => product (u i) (fun c' => sumQuorum T (fun t => g t i c')) c) =
      sumQuorum (List.finRange 12) (fun i => sumQuorum T (fun t => product (u i) (g t i) c)) :=
    sumQuorum_congr _ _ _ (fun i _ => each i)
  show sumQuorum (List.finRange 12)
      (fun i => product (u i) (fun c' => sumQuorum T (fun t => g t i c')) c) =
    sumQuorum T (fun t => sumQuorum (List.finRange 12) (fun i => product (u i) (g t i) c))
  exact e1.trans (sumQuorum_swap (List.finRange 12) T (fun i t => product (u i) (g t i) c))

/-- What the reader computes. For a request that satisfies the request relation and a public key
that is `Aᵀ k + ek` modulo `2^64`, the seats' noiseless sum `⟨B, k⟩` with `⟨r, pk⟩` taken off is
`⟨H x, k⟩ + ⟨e, k⟩ − ⟨r, ek⟩` modulo `2^64`. -/
theorem unblind_identity {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : equations A H B w) (k ek pk : Vec)
    (hpk : ∀ j c, pk j c % (q : Int) =
      ((sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c) + ek j c) % (q : Int))
    (c : Coeff) :
    (inner B k c - inner w.r pk c) % (q : Int) =
      (inner (H w.x) k c + inner w.e k c - inner w.r ek c) % (q : Int) := by
  -- The request and the public key before reduction.
  have hRequest : inner B k c % (q : Int) =
      inner (fun i c' => apply A w.r i c' + w.e i c' + H w.x i c') k c % (q : Int) := by
    show sumQuorum (List.finRange 12) (fun i => product (B i) (k i) c) % (q : Int) =
      sumQuorum (List.finRange 12) (fun i =>
        product (fun c' => apply A w.r i c' + w.e i c' + H w.x i c') (k i) c) % (q : Int)
    apply sumQuorum_emod_congr
    intro i _
    show product (B i) (k i) c % (q : Int) =
      product (fun c' => apply A w.r i c' + w.e i c' + H w.x i c') (k i) c % (q : Int)
    apply product_emod_left
    intro j
    show B i j % (q : Int) = (apply A w.r i j + w.e i j + H w.x i j) % (q : Int)
    rw [hw i j, Int.emod_emod]
  have hKey : inner w.r pk c % (q : Int) =
      inner w.r (fun j c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c %
        (q : Int) := by
    show sumQuorum (List.finRange 12) (fun j => product (w.r j) (pk j) c) % (q : Int) =
      sumQuorum (List.finRange 12) (fun j => product (w.r j) (fun c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c) % (q : Int)
    apply sumQuorum_emod_congr
    intro j _
    show product (w.r j) (pk j) c % (q : Int) = product (w.r j) (fun c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c % (q : Int)
    exact product_emod_right (q : Int) (w.r j) (pk j) _ (fun c' => hpk j c') c
  have hSplit : inner (fun i c' => apply A w.r i c' + w.e i c' + H w.x i c') k c =
      inner (apply A w.r) k c + inner w.e k c + inner (H w.x) k c := by
    have a1 : sumQuorum (List.finRange 12)
        (fun i => product (apply A w.r i) (k i) c + product (w.e i) (k i) c) =
        sumQuorum (List.finRange 12) (fun i => product (apply A w.r i) (k i) c) +
          sumQuorum (List.finRange 12) (fun i => product (w.e i) (k i) c) :=
      sumQuorum_add _ _ _
    have a2 : sumQuorum (List.finRange 12) (fun i =>
        product (apply A w.r i) (k i) c + product (w.e i) (k i) c + product (H w.x i) (k i) c) =
        sumQuorum (List.finRange 12)
          (fun i => product (apply A w.r i) (k i) c + product (w.e i) (k i) c) +
          sumQuorum (List.finRange 12) (fun i => product (H w.x i) (k i) c) :=
      sumQuorum_add (List.finRange 12)
        (fun i => product (apply A w.r i) (k i) c + product (w.e i) (k i) c)
        (fun i => product (H w.x i) (k i) c)
    have cg : sumQuorum (List.finRange 12) (fun i =>
        product (fun c' => apply A w.r i c' + w.e i c' + H w.x i c') (k i) c) =
        sumQuorum (List.finRange 12) (fun i =>
          product (apply A w.r i) (k i) c + product (w.e i) (k i) c + product (H w.x i) (k i) c) :=
      sumQuorum_congr _ _ _ (fun i _ => by
        show product (fun c' => apply A w.r i c' + w.e i c' + H w.x i c') (k i) c =
          product (apply A w.r i) (k i) c + product (w.e i) (k i) c + product (H w.x i) (k i) c
        rw [product_add_left (fun c' => apply A w.r i c' + w.e i c') (H w.x i) (k i) c,
          product_add_left (apply A w.r i) (w.e i) (k i) c])
    show sumQuorum (List.finRange 12) (fun i =>
        product (fun c' => apply A w.r i c' + w.e i c' + H w.x i c') (k i) c) =
      sumQuorum (List.finRange 12) (fun i => product (apply A w.r i) (k i) c) +
        sumQuorum (List.finRange 12) (fun i => product (w.e i) (k i) c) +
        sumQuorum (List.finRange 12) (fun i => product (H w.x i) (k i) c)
    omega
  have hPk : inner w.r (fun j c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c =
      inner w.r (fun j c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c +
        inner w.r ek c := by
    have a1 : sumQuorum (List.finRange 12) (fun j =>
        product (w.r j)
          (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c +
          product (w.r j) (ek j) c) =
        sumQuorum (List.finRange 12) (fun j => product (w.r j)
          (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c) +
          sumQuorum (List.finRange 12) (fun j => product (w.r j) (ek j) c) :=
      sumQuorum_add (List.finRange 12)
        (fun j => product (w.r j)
          (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c)
        (fun j => product (w.r j) (ek j) c)
    have cg : sumQuorum (List.finRange 12) (fun j => product (w.r j) (fun c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c) =
        sumQuorum (List.finRange 12) (fun j =>
          product (w.r j)
            (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c +
            product (w.r j) (ek j) c) :=
      sumQuorum_congr _ _ _ (fun j _ => product_add_right (w.r j)
        (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') (ek j) c)
    show sumQuorum (List.finRange 12) (fun j => product (w.r j) (fun c' =>
        (sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') + ek j c') c) =
      sumQuorum (List.finRange 12) (fun j => product (w.r j)
        (fun c' => sumQuorum (List.finRange 12) fun i => product (A i j) (k i) c') c) +
        sumQuorum (List.finRange 12) (fun j => product (w.r j) (ek j) c)
    omega
  have hMove := inner_apply A w.r k c
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  rw [hq] at hRequest hKey ⊢
  omega

/-- The sum of the subset keys, and of the errors of their public keys. -/
def keySum (ss : List Subshare) : Vec := fun i c => sumQuorum ss (fun s => s.key i c)

def errSum (ss : List Subshare) : Vec := fun j c => sumQuorum ss (fun s => s.err j c)

/-- The noise of the subsets is the noise of their sums. -/
theorem noise_eq {X : Type} (w : Opening X) (ss : List Subshare) (smudges : List Poly)
    (c : Coeff) :
    noise w ss smudges c =
      inner w.e (keySum ss) c - inner w.r (errSum ss) c + (sumQuorum smudges fun p => p c) := by
  have ke : inner w.e (keySum ss) c = sumQuorum ss (fun s => inner w.e s.key c) :=
    inner_sum_right ss w.e (fun s => s.key) c
  have er : inner w.r (errSum ss) c = sumQuorum ss (fun s => inner w.r s.err c) :=
    inner_sum_right ss w.r (fun s => s.err) c
  have ng : sumQuorum ss (fun s => -inner w.r s.err c) =
      -sumQuorum ss (fun s => inner w.r s.err c) :=
    sumQuorum_neg ss (fun s => inner w.r s.err c)
  have ad : sumQuorum ss (fun s => inner w.e s.key c + -inner w.r s.err c) =
      sumQuorum ss (fun s => inner w.e s.key c) + sumQuorum ss (fun s => -inner w.r s.err c) :=
    sumQuorum_add ss (fun s => inner w.e s.key c) (fun s => -inner w.r s.err c)
  have cg : sumQuorum ss (fun s => subsetNoise w s c) =
      sumQuorum ss (fun s => inner w.e s.key c + -inner w.r s.err c) :=
    sumQuorum_congr _ _ _ (fun s _ =>
      show inner w.e s.key c - inner w.r s.err c = inner w.e s.key c + -inner w.r s.err c from
        Int.sub_eq_add_neg)
  show sumQuorum ss (fun s => subsetNoise w s c) + sumQuorum smudges (fun p => p c) =
    inner w.e (keySum ss) c - inner w.r (errSum ss) c + sumQuorum smudges (fun p => p c)
  omega

/-- The noiseless function of key `k`: bit `c` rounds coefficient `c` of `⟨H x, k⟩` modulo `2^64`. -/
def prf {X : Type} (H : X → Vec) (k : Vec) (x : X) (c : Coeff) : Bool :=
  roundBit ((inner (H x) k c % (q : Int)).toNat)

/-- The lookup end to end. The reader holds a valid request. The public key is `Aᵀ k + ek` modulo
`2^64` for the sum `k` of the subset keys and the sum `ek` of their errors. The seats' shares sum
to `⟨B, k⟩` plus their smudges, and `u` is that sum with `⟨r, pk⟩` taken off, modulo `2^64`. Then
a coefficient that the runtime guard accepts rounds to the bit of the noiseless function. -/
theorem lookup_correct {X : Type} {A : Mat} {H : X → Vec} {B : Vec} {w : Opening X}
    (hw : valid A H B w) (ss : List Subshare) (smudges : List Poly)
    (hs : ∀ p ∈ smudges, short p (2 ^ 30)) (pk : Vec)
    (hpk : ∀ j c, pk j c % (q : Int) =
      ((sumQuorum (List.finRange 12) fun i => product (A i j) (keySum ss i) c) +
        errSum ss j c) % (q : Int))
    (c : Coeff) (u : Nat)
    (hu : (u : Int) =
      (inner B (keySum ss) c + (sumQuorum smudges fun p => p c) - inner w.r pk c) % (q : Int))
    (hc : clear u (radius ss.length smudges.length)) :
    roundBit u = prf H (keySum ss) w.x c := by
  have ident := unblind_identity hw.2.2 (keySum ss) (errSum ss) pk hpk c
  have nz := noise_eq w ss smudges c
  have hr := honest_rounding hw ss smudges hs c u hc
  have cast := addSignedModQ_q u (-(noise w ss smudges c))
  have hq : (q : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  have nn : (0 : Int) ≤ inner (H w.x) (keySum ss) c % ((2 ^ 64 : Nat) : Int) :=
    Int.emod_nonneg _ (by decide)
  have tn := Int.toNat_of_nonneg nn
  have same : addSignedModQ q u (-(noise w ss smudges c)) =
      (inner (H w.x) (keySum ss) c % (q : Int)).toNat := by
    rw [hq] at ident hu ⊢
    omega
  show roundBit u = roundBit ((inner (H w.x) (keySum ss) c % (q : Int)).toNat)
  rw [← hr, same]

/-! #### The metered service and the one-more game

Definitions only: no security statement about them is proved in Lean. A lookup hands the reader
the seats' unrounded shares, not the rounded output, so the reader's view of one lookup is its own
request together with `⟨B, K⟩ + E` for each seat of the quorum, `K` that seat's part of the key.
-/

/-- What one metered lookup hands the reader: its own request and the shares of the quorum's
seats, unrounded. -/
structure LookupView where
  request : Vec
  shares : List Poly

/-- A reader of the metered service. It asks a quorum with a request and its proof and goes on
from the shares (`none` when the request was not admitted), or it stops and names inputs with the
256 output bits it claims for each. -/
inductive Reader (X P Qm : Type) where
  | ask (quorum : Qm) (request : Vec) (proof : P) (next : Option (List Poly) → Reader X P Qm)
  | stop (guesses : List (X × (Coeff → Bool)))

/-- What a run leaves: the lookups spent, the views of the admitted lookups in order, and the
guesses. -/
structure Outcome (X : Type) where
  lookups : Nat
  views : List LookupView
  guesses : List (X × (Coeff → Bool))

/-- Run a reader from lookup number `i`. Every `ask` spends a lookup, admitted or not: a seat
spends the ticket before it verifies the proof. -/
def Reader.run {X P Qm : Type} (verify : Vec → P → Bool)
    (answer : Nat → Qm → Vec → List Poly) : Reader X P Qm → Nat → Outcome X
  | .stop guesses, i => ⟨i, [], guesses⟩
  | .ask quorum request proof next, i =>
    if verify request proof then
      let rest := (next (some (answer i quorum request))).run verify answer (i + 1)
      ⟨rest.lookups, (⟨request, answer i quorum request⟩ : LookupView) :: rest.views,
        rest.guesses⟩
    else (next none).run verify answer (i + 1)

/-- One-more unpredictability against a reader of a metered service whose noiseless function
is `F`. -/
structure OneMoreGame (X P Qm : Type) where
  F : X → Coeff → Bool
  verify : Vec → P → Bool
  answer : Nat → Qm → Vec → List Poly
  reader : Reader X P Qm

def OneMoreGame.outcome {X P Qm : Type} (g : OneMoreGame X P Qm) : Outcome X :=
  g.reader.run g.verify g.answer 0

/-- The reader wins when it names more distinct inputs, each with all 256 bits right, than it
spent lookups. -/
def OneMoreGame.wins {X P Qm : Type} (g : OneMoreGame X P Qm) : Prop :=
  g.outcome.lookups < g.outcome.guesses.length ∧
  (g.outcome.guesses.map Prod.fst).Nodup ∧
  ∀ p ∈ g.outcome.guesses, p.2 = g.F p.1

/-- A key in parts: for every quorum, the parts its seats answer with sum to the key. -/
structure Committee (Qm : Type) where
  key : Vec
  parts : Qm → List Vec
  sums : ∀ quorum i c, sumQuorum (parts quorum) (fun part => part i c) = key i c

/-- The seats' shares of a request: the seat numbered `seat` holds the first part, and each
returns `⟨B, K⟩ + E` modulo `2^64` for its part `K` and its fresh noise `E`. -/
def serveFrom (B : Vec) (smudge : Nat → Poly) : List Vec → Nat → List Poly
  | [], _ => []
  | part :: rest, seat =>
    (fun c => (inner B part c + smudge seat c) % (q : Int)) ::
      serveFrom B smudge rest (seat + 1)

/-- The game of the directory function: hash `H`, a committee's key and parts, and the noise
`smudge n seat` of seat `seat` in lookup `n`. Its statement of security quantifies over the
key, the noise and the reader; the count of lookups is the meter's. -/
def directoryGame {X P Qm : Type} (H : X → Vec) (cm : Committee Qm)
    (smudge : Nat → Nat → Poly) (verify : Vec → P → Bool) (reader : Reader X P Qm) :
    OneMoreGame X P Qm :=
  { F := prf H cm.key
    verify := verify
    answer := fun n quorum B => serveFrom B (smudge n) (cm.parts quorum) 0
    reader := reader }

/-- A request that is not admitted still spends its lookup and leaves no view; an admitted one
spends one lookup and leaves one view. -/
#tooth tooth_lookup_spent_before_verification :
    let reader : Reader Unit Unit Unit := .ask () (fun _ _ => 0) () (fun _ => .stop [])
    let answer : Nat → Unit → Vec → List Poly := fun _ _ _ => []
    (reader.run (fun _ _ => false) answer 0).lookups = 1 ∧
    (reader.run (fun _ _ => false) answer 0).views.length = 0 ∧
    (reader.run (fun _ _ => true) answer 0).lookups = 1 ∧
    (reader.run (fun _ _ => true) answer 0).views.length = 1 := by
  decide

/-- Why the hash must be uniform modulo `2^64`. With a short input scale `h` and noise below
`h / 2`, nothing wraps, and dividing the unblinded value by `h` returns the key combination `s`
exactly, on either side: every lookup is an exact linear equation in the key. With a multiplier
that is a uniform 64-bit word the product wraps and the same division returns something else. -/
#tooth tooth_short_unwrapped_hash_gives_exact_key_equations :
    let h : Nat := 1048575
    let s : Nat := 37
    let noise : Nat := 428032
    let wide : Nat := 0x9E3779B97F4A7C15
    2 * noise < h ∧
    (h * s + noise + h / 2) / h = s ∧ (h * s - noise + h / 2) / h = s ∧
    wide < 2 ^ 64 ∧ ((wide * s + noise) % 2 ^ 64 + wide / 2) / wide ≠ s := by
  decide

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

/-! ### The request proof: one projection lifted to `2^192`

The request circuit of the directory function (section 1) checks its linear relation once: for a
challenge `λ ∈ [0, 2^128)^n` drawn after the vector `v` is committed, `Σ λ_i · v_i ≡ target` modulo
`2^192`. If some `v_i` is nonzero modulo `2^64`, at most one challenge in `2^128` passes. The count
is over the same Cartesian power as the `vPIR` probes above.
-/

namespace Request

open Dsig.Prelude.CountingGame (qsum_congr qsum_le_qsum)

/-- `Σ λ_i v_i` over the naturals. -/
def dotNat : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dotNat as bs
  | _, _ => 0

/-- An odd factor does not help a power of two divide a product. -/
private theorem pow_two_dvd_of_odd_mul {d : Nat} (hd : d % 2 = 1) :
    ∀ (m v : Nat), 2 ^ m ∣ d * v → 2 ^ m ∣ v
  | 0, v, _ => by
    rw [Nat.pow_zero]
    exact Nat.one_dvd v
  | m + 1, v, h => by
    obtain ⟨c, hc⟩ := h
    have hc' : d * v = 2 * (2 ^ m * c) := by
      rw [hc, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    have hv : v % 2 = 0 := by
      have e := Nat.mul_mod d v 2
      rw [hc', Nat.mul_mod_right, hd] at e
      omega
    have hv2 : v = 2 * (v / 2) := by omega
    have hd2 : d * v = 2 * (d * (v / 2)) := by
      have e : d * v = d * (2 * (v / 2)) := congrArg (d * ·) hv2
      rw [e, Nat.mul_left_comm]
    have half : d * (v / 2) = 2 ^ m * c :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hd2.symm.trans hc')
    obtain ⟨t, ht⟩ := pow_two_dvd_of_odd_mul hd m (v / 2) ⟨c, half⟩
    refine ⟨t, ?_⟩
    rw [hv2, ht, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- A positive `d` below `2^k` has fewer than `k` factors of two to give. -/
private theorem pow_two_dvd_of_small_mul :
    ∀ (k n d v : Nat), 0 < d → d < 2 ^ k → 2 ^ (k + n) ∣ d * v → 2 ^ n ∣ v
  | 0, _, d, _, hd, hlt, _ => by
    rw [Nat.pow_zero] at hlt
    exact absurd hd (by omega)
  | k + 1, n, d, v, hd, hlt, h => by
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · have hd2 : d = 2 * (d / 2) := by omega
      have hpos : 0 < d / 2 := by omega
      have hlt' : d / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      have h' : 2 ^ (k + n) ∣ d / 2 * v := by
        obtain ⟨c, hc⟩ := h
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
        have e1 : 2 * (d / 2 * v) = d * v := by
          rw [← Nat.mul_assoc, ← hd2]
        have e2 : 2 ^ (k + 1 + n) = 2 * 2 ^ (k + n) := by
          rw [Nat.add_right_comm, Nat.pow_succ, Nat.mul_comm]
        rw [e1, hc, e2, Nat.mul_assoc]
      exact pow_two_dvd_of_small_mul k n (d / 2) v hpos hlt' h'
    · have h1 := pow_two_dvd_of_odd_mul ho (k + 1 + n) v h
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h1

/-- A nonzero challenge difference below `2^128` cannot supply the sixty-four factors of two that
a coordinate lacks. -/
theorem lift_cancel {d v : Nat} (hd : 0 < d) (hd' : d < 2 ^ 128) (h : 2 ^ 192 ∣ d * v) :
    2 ^ 64 ∣ v :=
  pow_two_dvd_of_small_mul 128 64 d v hd hd' h

/-- With the rest of the challenge fixed, at most one value below `2^128` at a coordinate that is
nonzero modulo `2^64` satisfies the lifted equation. -/
theorem lift_unique_challenge {v rest target a b : Nat} (hv : v % 2 ^ 64 ≠ 0)
    (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (ea : (a * v + rest) % 2 ^ 192 = target % 2 ^ 192)
    (eb : (b * v + rest) % 2 ^ 192 = target % 2 ^ 192) : a = b := by
  have step : ∀ {x y : Nat}, x ≤ y → y < 2 ^ 128 →
      (x * v + rest) % 2 ^ 192 = (y * v + rest) % 2 ^ 192 → x = y := by
    intro x y hxy hy e
    by_cases hne : x = y
    · exact hne
    · exfalso
      have hsum : y = x + (y - x) := by omega
      have hmul : y * v = x * v + (y - x) * v := by
        rw [← Nat.add_mul]
        exact congrArg (· * v) hsum
      have hsplit : y * v + rest = (x * v + rest) + (y - x) * v := by omega
      have hz := Nat.sub_mod_eq_zero_of_mod_eq e.symm
      rw [hsplit, Nat.add_sub_cancel_left] at hz
      have h64 := lift_cancel (by omega : 0 < y - x) (by omega : y - x < 2 ^ 128)
        (Nat.dvd_of_mod_eq_zero hz)
      exact hv (Nat.mod_eq_zero_of_dvd h64)
  by_cases hle : a ≤ b
  · exact step hle hb (ea.trans eb.symm)
  · exact (step (by omega) ha (eb.trans ea.symm)).symm

/-- A sum of terms that are zero or one, at most one of them nonzero, is at most one. -/
private theorem qsum_le_one_of_unique : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i, f i ≤ 1) → (∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) → qsum n f ≤ 1
  | 0, _, _, _ => Nat.zero_le 1
  | n + 1, f, h1, hu => by
    rw [qsum_succ]
    by_cases hl : f (Fin.last n) = 0
    · have ih := qsum_le_one_of_unique n (fun i => f i.castSucc) (fun i => h1 i.castSucc)
        (fun i j hi hj => Fin.castSucc_inj.mp (hu i.castSucc j.castSucc hi hj))
      omega
    · have zero : ∀ i : Fin n, f i.castSucc = 0 := by
        intro i
        by_cases hi : f i.castSucc = 0
        · exact hi
        · have e : i.val = n := congrArg Fin.val (hu i.castSucc (Fin.last n) hi hl)
          have := i.isLt
          omega
      have e := qsum_congr (f := fun i : Fin n => f i.castSucc) (g := fun _ => 0) zero
      rw [qsum_const, Nat.mul_zero] at e
      have := h1 (Fin.last n)
      omega

private theorem vpirProbeMass_mono (q n : Nat) (f g : List Nat → Nat) (h : ∀ l, f l ≤ g l) :
    vpirProbeMass q n f ≤ vpirProbeMass q n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [vpirProbeMass]
    exact ih _ _ (fun tail => qsum_le_qsum (fun x => h (x.val :: tail)))

private theorem vpirProbeMass_add (q n : Nat) (f g : List Nat → Nat) :
    vpirProbeMass q n (fun l => f l + g l) = vpirProbeMass q n f + vpirProbeMass q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [vpirProbeMass, Dsig.Prelude.CountingGame.qsum_add]
    exact ih _ _

private theorem vpirProbeMass_zero (q n : Nat) : vpirProbeMass q n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vpirProbeMass, qsum_const, Nat.mul_zero]
    exact ih

/-- The sum over challenges of a sum is the sum of the sums over challenges. -/
private theorem vpirProbeMass_qsum (q n : Nat) : ∀ (m : Nat) (g : Fin m → List Nat → Nat),
    vpirProbeMass q n (fun l => qsum m (fun x => g x l)) =
      qsum m (fun x => vpirProbeMass q n (g x))
  | 0, _ => vpirProbeMass_zero q n
  | m + 1, g => by
    have ih := vpirProbeMass_qsum q n m (fun x => g x.castSucc)
    have parts := vpirProbeMass_add q n (fun l => qsum m (fun x => g x.castSucc l))
      (g (Fin.last m))
    show vpirProbeMass q n (fun l => qsum m (fun x => g x.castSucc l) + g (Fin.last m) l) =
      qsum m (fun x => vpirProbeMass q n (g x.castSucc)) + vpirProbeMass q n (g (Fin.last m))
    rw [parts, ih]

/-- One if the challenge `l` satisfies the projection equation with `shift` added, else zero. -/
private def liftHit (M : Nat) (v : List Nat) (shift target : Nat) (l : List Nat) : Nat :=
  if (dotNat l v + shift) % M = target % M then 1 else 0

private theorem liftHit_cons (M a x shift target : Nat) (ds tail : List Nat) :
    liftHit M (a :: ds) shift target (x :: tail) = liftHit M ds (x * a + shift) target tail := by
  have e : dotNat (x :: tail) (a :: ds) + shift = dotNat tail ds + (x * a + shift) := by
    show x * a + dotNat tail ds + shift = dotNat tail ds + (x * a + shift)
    omega
  unfold liftHit
  rw [e]

private theorem liftHit_le_one (M : Nat) (v : List Nat) (shift target : Nat) (l : List Nat) :
    liftHit M v shift target l ≤ 1 := by
  unfold liftHit
  split <;> omega

private theorem liftHit_ne_zero {M : Nat} {v : List Nat} {shift target : Nat} {l : List Nat}
    (h : liftHit M v shift target l ≠ 0) : (dotNat l v + shift) % M = target % M := by
  unfold liftHit at h
  split at h
  · assumption
  · exact absurd rfl h

private theorem liftHit_zero (M : Nat) (v : List Nat) (target : Nat) :
    liftHit M v 0 target = fun l => if dotNat l v % M = target % M then 1 else 0 := by
  funext l
  unfold liftHit
  rw [Nat.add_zero]

/-- The count for any modulus `M` and challenge range `Q` in which a bad coordinate (nonzero
modulo `K`) admits at most one challenge value. The shift makes the induction go through a good
head coordinate, whose term moves into the shift. -/
private theorem probe_mass_shift_le {Q M K : Nat}
    (unique : ∀ (v rest target a b : Nat), v % K ≠ 0 → a < Q → b < Q →
      (a * v + rest) % M = target % M → (b * v + rest) % M = target % M → a = b) :
    ∀ (v : List Nat), (∃ a ∈ v, a % K ≠ 0) → ∀ (shift target : Nat),
      Q * vpirProbeMass Q v.length (liftHit M v shift target) ≤ Q ^ v.length
  | [], bad, _, _ => by
    obtain ⟨a, ha, _⟩ := bad
    exact absurd ha List.not_mem_nil
  | a :: ds, bad, shift, target => by
    simp only [List.length_cons, vpirProbeMass, liftHit_cons]
    rw [Nat.pow_succ, Nat.mul_comm (Q ^ ds.length) Q]
    by_cases ha : a % K = 0
    · have nz : ∃ x ∈ ds, x % K ≠ 0 := by
        obtain ⟨x, hx, hn⟩ := bad
        cases List.mem_cons.mp hx with
        | inl h =>
          subst h
          exact absurd ha hn
        | inr h => exact ⟨x, h, hn⟩
      have total :
          qsum Q (fun x : Fin Q =>
            Q * vpirProbeMass Q ds.length (liftHit M ds (x.val * a + shift) target)) ≤
          qsum Q (fun _ : Fin Q => Q ^ ds.length) :=
        qsum_le_qsum (fun x => probe_mass_shift_le unique ds nz (x.val * a + shift) target)
      rw [qsum_const] at total
      rw [vpirProbeMass_qsum Q ds.length Q (fun x => liftHit M ds (x.val * a + shift) target),
        ← qsum_mul_left]
      exact total
    · have one : ∀ tail : List Nat,
          qsum Q (fun x : Fin Q => liftHit M ds (x.val * a + shift) target tail) ≤ 1 := by
        intro tail
        apply qsum_le_one_of_unique
        · intro i
          exact liftHit_le_one M ds (i.val * a + shift) target tail
        · intro i j hi hj
          have pi : (dotNat tail ds + (i.val * a + shift)) % M = target % M := liftHit_ne_zero hi
          have pj : (dotNat tail ds + (j.val * a + shift)) % M = target % M := liftHit_ne_zero hj
          have ei : dotNat tail ds + (i.val * a + shift) =
              i.val * a + (dotNat tail ds + shift) := by omega
          have ej : dotNat tail ds + (j.val * a + shift) =
              j.val * a + (dotNat tail ds + shift) := by omega
          rw [ei] at pi
          rw [ej] at pj
          exact Fin.ext
            (unique a (dotNat tail ds + shift) target i.val j.val ha i.isLt j.isLt pi pj)
      have le :
          vpirProbeMass Q ds.length
              (fun tail => qsum Q (fun x : Fin Q =>
                liftHit M ds (x.val * a + shift) target tail)) ≤
            vpirProbeMass Q ds.length (fun _ => 1) :=
        vpirProbeMass_mono Q ds.length _ _ one
      rw [vpirProbeMass_one] at le
      exact Nat.mul_le_mul_left Q le

/-- For a committed vector with a coordinate that is nonzero modulo `2^64`, at most one challenge
in `2^128` satisfies the lifted projection, whatever the target. -/
theorem lift_probe_mass_le (v : List Nat) (bad : ∃ a ∈ v, a % 2 ^ 64 ≠ 0) (target : Nat) :
    2 ^ 128 * vpirProbeMass (2 ^ 128) v.length
        (fun l => if dotNat l v % 2 ^ 192 = target % 2 ^ 192 then 1 else 0) ≤
      (2 ^ 128) ^ v.length := by
  have h := probe_mass_shift_le (Q := 2 ^ 128) (M := 2 ^ 192) (K := 2 ^ 64)
    (fun _ _ _ _ _ hv ha hb ea eb => lift_unique_challenge hv ha hb ea eb) v bad 0 target
  rw [liftHit_zero] at h
  exact h

end Request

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
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.checked_sound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.admitted_request_sound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.seat_masks_independent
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
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.concrete_radius
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_short_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.subset_noise_bound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.honest_rounding
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.clear_def
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.roundBit_eq_top_bit
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.addSignedModQ_q
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.clear_rounds_exactly
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.clear_transfers
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.twist_short
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_short_both
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.inner_short_both
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.noise_bound
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.tooth_lookup_spent_before_verification
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.tooth_short_unwrapped_hash_gives_exact_key_equations
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.pow_two_dvd_of_odd_mul
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.pow_two_dvd_of_small_mul
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.lift_cancel
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.lift_unique_challenge
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.qsum_le_one_of_unique
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.vpirProbeMass_mono
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.vpirProbeMass_add
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.vpirProbeMass_zero
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.vpirProbeMass_qsum
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.liftHit_cons
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.liftHit_le_one
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.liftHit_ne_zero
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.liftHit_zero
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.probe_mass_shift_le
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.lift_probe_mass_le
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_zero
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_append
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_map
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_congr
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_add
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_neg
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_mul_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_swap
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_emod_congr
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_zero
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_congr
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_add
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_mul_left
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_mul_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_swap
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_shift_one
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_shift
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.rsum_reflect
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.sumQuorum_finRange
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.wrap_val
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.wrap_anti
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.twist_eq_wrap
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_eq_convolve
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.anti_determined
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.convolve_anti
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.wrap_product
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.anti_period
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.convolve_comm
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.convolve_assoc
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_comm
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_assoc
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_rotate
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_add_left
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_add_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_sum_left
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_sum_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_emod_left
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.product_emod_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.inner_apply
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.inner_sum_right
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.unblind_identity
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.noise_eq
  PanZk.Zkvm.ObliviousDirectoryLookup.Request.lookup_correct
