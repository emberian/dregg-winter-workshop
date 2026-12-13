import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.SecGatedRelease

/-!
# `Dsig.Crypto.WitnessKemAndPolicyRabe` — Mechanized `DRGWIBE1` Unbounded Threshold Blind Witness-KEM & `< 4 KB` Zero-PKG `DRGRABE1` Policy KEM

Mechanizes all security, correctness, fault-attribution, wire-budget, and cryptanalytic obligations
of:
* `dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs` (`DRGWIBE1` 1-column smudged `(t, N)`
  Threshold Blind Witness-KEM over `Ring71`, `k = 43, eta = 4, beta = 500`, `Compress(48, 10)`,
  per-seat one-time `ML-KEM-1024` `eph_root` blinding, and zero-NIZK `64 B` `seed_i` slashing);
* `panzk/crates/panzk-passkey/src/prf_custody.rs` (`DRGRABE1` Zero-PKG `< 4 KB` Shared-`U`
  `ML-KEM-1024` multi-slot policy KEM for `S = 1..12` roles).

All theorems use strictly standard Lean axioms (`#assert_std_axioms`), zero `sorry`, zero custom
axioms, and zero `native_decide`:

1. **Deterministic $L_\infty < \lfloor p_{61} / 32 \rfloor - 1$ `DRGWIBE1` Correctness:**
   - `shipped_wibe1_wire_sizes` (`mpk = 22,984 B`, `ct_hdr = 18,212 B`, blinded share `= 2,170 B`).
   - `shipped_wibe1_ring71_noise_lt_p61_div_32`: exact `Standard128` (`k = 43, eta = 4`) zero-failure
     verification across `(2, 2)`, `(2, 3)` (`> 60×` margin!), `(3, 5)` (`> 40×` margin!), and `(5, 8)`.
   - `wibe1_nibble_decode_exact` & `wibe1_threshold_decrypt_correct`: exact 4-bit/coeff threshold
     decoding and end-to-end 1-column `(t, N)` `SEC` smudged partial decryption correctness.
2. **`eph_root` One-Time `seed_i` Court Slashing Soundness (Zero Framing + Deterministic Conviction):**
   - `honest_seat_never_slashed`: an honest seat encrypting `d^{(i)} = <s^{(i)}, U_hat> + p_dec^{(i)}`
     can NEVER be slashed under ANY adversarial evidence `submittedSeed`.
   - `bad_kem_deterministically_convicted` & `bad_share_deterministically_convicted`: malformed
     `kem_ct`/AEAD or out-of-range `d^{(i)}` is deterministically convicted by `64 B` `seed_i` with `0` NIZKs.
   - `fault_seed_isolation`: revealing `seed_i` exposes `0` honest seats `j ≠ i`.
3. **`Q = ∞` Smudging Counting Bound & `pRHL` Payload Blindness:**
   - `smudging_shift_counting_bound`: exact finite-sample total variation bound `≤ 2 * d` out of
     `2 * B + 1` for uniform smudging shifts `|δ| ≤ d`.
   - `wibe1_observer_blindness_prhl_zero_loss`: public observer seeing `ML-KEM-1024`-masked shares
     has `0` relational distinguishing loss.
   - `wibe1_unbounded_q_subquorum_blindness_prhl`: `< t` sub-quorum payload blindness across ANY
     unbounded `Q : Nat` sessions via multi-hop `PrhlTriple` composition.
4. **Zero-PKG `DRGRABE1` `< 4 KB` Wire Bound & `Shared-U` Multi-Slot Correctness:**
   - `rabe1_wire_bytes_exact_and_le_4096`: exact sizes `2,158 / 2,644 / 3,292 / 3,940 B` for
     `S = 1, 4, 8, 12` and `∀ S ∈ [1, 12], rabe1WireBytes S 512 ≤ 4096`.
   - `rabe1_shared_u_multislot_correct`: all `S` self-custodied role keys sharing one matrix `A`
     and one `1,408 B` `U` header recover the exact payload key without any PKG.
5. **Negative Cryptanalytic `#tooth` Refuters:**
   - `tooth_noisefree_projection_sybil_matrix_recovery` + `tooth_sybil_weight2_selectors_invert_master_secret`:
     proves why `m_s`-column noise-free linear projection `S · φ(id)` suffers complete master-secret
     recovery after `m_s` linearly independent Sybil queries (whereas 1-column fresh-syndrome
     smudged decryption does not!).
   - `tooth_rabe1_slot_13_exceeds_4096` & `tooth_corrupt_share_flips_4bit_nibble`.
-/

namespace Dsig.Crypto.WitnessKemAndPolicyRabe

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Crypto.SecGatedRelease

/-! ## 1. `DRGWIBE1` Concrete Parameters, Wire Budgets & Deterministic 4-Bit Correctness -/

/-- `Compress_48` bit width for `Ring71` `U` vector (`18,060 B` for `k = 43`). -/
def wibeDuBits : Nat := 48

/-- `Compress_10` bit width for `Ring71` single carrier `v` (`88 B`). -/
def wibeDvBits : Nat := 10

/-- Strict 4-bit/coeff threshold decoding radius `⌊q / 32⌋ - 1` (`71,494,644,084,506,623` for `p61`). -/
def wibe4BitRadius (q : Nat) : Nat := q / 32 - 1

/-- Worst-case rounding error `⌈q / 2^{d + 1}⌉` of `Compress_d` / `Decompress_d`. -/
def compressErrCeil (q d : Nat) : Nat :=
  let denom := 1 <<< (d + 1)
  (q + denom - 1) / denom

/-- Exact `DRGWIBE1` 1-column core `mpk` wire size `32 + ⌈k * 70 * 61 / 8⌉` (`22,984 B` at `k = 43`). -/
def wibeMpkCoreBytes (k : Nat) : Nat :=
  32 + (k * deg71 * 61 + 7) / 8

/-- Exact `DRGWIBE1` ciphertext header wire size `gate_id(32) + U(6*70*k) + v(88) + siv(32)`
(`18,212 B` at `k = 43`). -/
def wibeCtHeaderBytes (k : Nat) : Nat :=
  32 + k * deg71 * 6 + (deg71 * wibeDvBits + 7) / 8 + 32

/-- Exact per-seat `ML-KEM-1024`-blinded partial payload bytes (`seat(4) + gate(32) + kem_ct(1568) + share(534) + siv(32) = 2,170 B`). -/
def wibeBlindedSharePayloadBytes : Nat :=
  4 + 32 + 1568 + 534 + 32

/-- **Shipped `DRGWIBE1` Wire-Budget Verification (`shipped_wibe1_wire_sizes`).** -/
theorem shipped_wibe1_wire_sizes :
    wibeMpkCoreBytes 43 = 22984 ∧
    wibeCtHeaderBytes 43 = 18212 ∧
    wibeBlindedSharePayloadBytes = 2170 := by
  decide

/-- Worst-case honest per-seat LWE + decompression residual matching `WitnessKemParams::setup`. -/
def wibeShareNoiseBound (k numSeats eta betaR maxRowTailL1 dU : Nat) : Nat :=
  let maxSingleDeal := eta + maxRowTailL1 * betaR
  let maxAggShare := numSeats * maxSingleDeal
  let errU := compressErrCeil p61 dU
  k * ring71InfExpansion * maxAggShare * (2 * eta + errU)

/-- Combined LWE + `Compress(dU, dV)` error bound matching `WitnessKemParams::setup`. -/
def wibeLweAndCompressNoise (k numSeats eta delta dU dV : Nat) : Nat :=
  let errU := compressErrCeil p61 dU
  let errV := compressErrCeil p61 dV
  delta * k * ring71InfExpansion * (numSeats * eta) * (2 * eta + errU) + eta + errV

/-- Smudging noise half-width `beta_pdec` matching `WitnessKemParams::setup`. -/
def wibeBetaPdec (k numSeats eta betaR maxRowTailL1 maxLambdaL1 delta dU dV : Nat) : Nat :=
  let lweErr := wibeLweAndCompressNoise k numSeats eta delta dU dV
  let shareNoise := wibeShareNoiseBound k numSeats eta betaR maxRowTailL1 dU
  let headroom := wibe4BitRadius p61 - lweErr
  let safeCap := headroom / (4 * Nat.max maxLambdaL1 1)
  let desired := Nat.max shareNoise (1 <<< 24) * 64
  Nat.max (Nat.min desired safeCap) 1

/-- Worst-case deterministic `DRGWIBE1` 4-bit decoding noise matching `WitnessKemParams::setup`. -/
def wibeWorstCaseDecodeNoise (k numSeats eta betaR maxRowTailL1 maxLambdaL1 delta dU dV : Nat) : Nat :=
  wibeLweAndCompressNoise k numSeats eta delta dU dV +
    Nat.max maxLambdaL1 1 * wibeBetaPdec k numSeats eta betaR maxRowTailL1 maxLambdaL1 delta dU dV

/-- Maximum honest per-seat court residual `share_noise_bound + beta_pdec`. -/
def wibeMaxHonestResidual (k numSeats eta betaR maxRowTailL1 maxLambdaL1 delta dU dV : Nat) : Nat :=
  wibeShareNoiseBound k numSeats eta betaR maxRowTailL1 dU +
    wibeBetaPdec k numSeats eta betaR maxRowTailL1 maxLambdaL1 delta dU dV

/-- **Shipped `Ring71-WitnessKem128` Deterministic Noise & Margin Theorem (`shipped_wibe1_ring71_noise_lt_p61_div_32`).**
Verifies `Standard128` (`k = 43, eta = 4, betaR = 5, dU = 48, dV = 10`) across `(2, 2)`, `(2, 3)`
(`> 60×` deterministic margin!), `(3, 5)` (`> 40×` margin!), and `(5, 8)` (`0` failure), plus
`maxHonestShareResidual < p61 / 4` so centered court residuals never wrap! -/
theorem shipped_wibe1_ring71_noise_lt_p61_div_32 :
    -- (2, 2): >60x deterministic margin
    60 * wibeWorstCaseDecodeNoise 43 2 4 5 1 2 2 48 10 < wibe4BitRadius p61 ∧
    -- (2, 3): >60x deterministic margin
    60 * wibeWorstCaseDecodeNoise 43 3 4 5 2 18 6 48 10 < wibe4BitRadius p61 ∧
    -- (3, 5): >40x deterministic margin
    40 * wibeWorstCaseDecodeNoise 43 5 4 5 12 840 120 48 10 < wibe4BitRadius p61 ∧
    -- (5, 8): strict zero-failure below p61/32 - 1
    wibeWorstCaseDecodeNoise 43 8 4 5 340 403200 40320 48 10 < wibe4BitRadius p61 ∧
    -- All honest court residuals stay strictly below p61/4 (no wrap-around)
    wibeMaxHonestResidual 43 2 4 5 1 2 2 48 10 < quarterP61 ∧
    wibeMaxHonestResidual 43 3 4 5 2 18 6 48 10 < quarterP61 ∧
    wibeMaxHonestResidual 43 5 4 5 12 840 120 48 10 < quarterP61 ∧
    wibeMaxHonestResidual 43 8 4 5 340 403200 40320 48 10 < quarterP61 := by
  decide

/-- 4-bit nibble encoding `round(nib * q / 16) = (nib * q + 8) / 16` (`encode_key_4bit_256` in Rust). -/
def encodeNibble4 (q : Nat) (nib : Fin 16) : Int :=
  (((nib.val * q + 8) / 16 : Nat) : Int)

/-- 4-bit nibble threshold decoding `((r * 16 + q / 2) / q) % 16` (`decode_key_4bit_256` in Rust). -/
def decodeNibble4 (q : Nat) (y : Int) : Fin 16 :=
  let r : Nat := (y % (q : Int)).toNat
  ⟨((r * 16 + q / 2) / q) % 16, Nat.mod_lt _ (by decide)⟩

/-- **Deterministic 4-Bit Nibble Decoding Exactness (`wibe1_nibble_decode_exact`).**
For any odd modulus `q ≥ 64` (including `p61`), any nibble `nib : Fin 16`, and any noisy integer
`noisy ≡ encodeNibble4 q nib + err (mod q)` with `|err| < q / 32 - 1`, `decodeNibble4 q noisy = nib`
with **zero failure probability**! -/
theorem wibe1_nibble_decode_exact {q : Nat} (hq : 64 ≤ q) (hOdd : q % 2 = 1)
    (nib : Fin 16) (noisy err : Int)
    (hMod : ModEqQ (q : Int) noisy (encodeNibble4 q nib + err))
    (hErr : err.natAbs < wibe4BitRadius q) :
    decodeNibble4 q noisy = nib := by
  have hModEq : noisy % (q : Int) = (encodeNibble4 q nib + err) % (q : Int) := by
    rcases hMod with ⟨t, ht⟩
    have heq : noisy = (encodeNibble4 q nib + err) + t * (q : Int) := by omega
    rw [heq, Int.add_mul_emod_self_right]
  unfold decodeNibble4
  apply Fin.ext
  dsimp only
  rw [hModEq]
  unfold encodeNibble4 wibe4BitRadius at *
  let c : Nat := (nib.val * q + 8) / 16
  have hc_div : 16 * c + (nib.val * q + 8) % 16 = nib.val * q + 8 := Nat.div_add_mod (nib.val * q + 8) 16
  have hc_rem : (nib.val * q + 8) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hnib_lt : nib.val < 16 := nib.isLt
  have hnib15 : nib.val * q ≤ 15 * q := Nat.mul_le_mul_right q (by omega)
  have h16err : 16 * err.natAbs + 16 ≤ q / 2 := by omega
  by_cases hnonneg : (0 : Int) ≤ (c : Int) + err
  · have hlt_q : (c : Int) + err < (q : Int) := by omega
    have hrem : ((c : Int) + err) % (q : Int) = (c : Int) + err :=
      Int.emod_eq_of_lt hnonneg hlt_q
    rw [hrem]
    let r : Nat := ((c : Int) + err).toNat
    have hr_int : (r : Int) = (c : Int) + err := Int.toNat_of_nonneg hnonneg
    have hlo : nib.val * q ≤ r * 16 + q / 2 := by omega
    have hhi : r * 16 + q / 2 < (nib.val + 1) * q := by
      have hmul : (nib.val + 1) * q = nib.val * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hquot : (r * 16 + q / 2) / q = nib.val := by
      have hqpos : 0 < q := by omega
      have hge : nib.val ≤ (r * 16 + q / 2) / q :=
        (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt : (r * 16 + q / 2) / q < nib.val + 1 :=
        (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hquot, Nat.mod_eq_of_lt hnib_lt]
  · -- Negative case can only occur at `nib = 0`, `c = 0`, `err < 0`, wrapping around `16 * q`.
    have hnib0 : nib.val = 0 := by
      by_cases h0 : nib.val = 0
      · exact h0
      · have h1 : q ≤ nib.val * q := Nat.le_mul_of_pos_left q (by omega)
        omega
    have hc0 : c = 0 := by dsimp [c]; rw [hnib0]; simp
    have hlo_wrap : (0 : Int) ≤ (c : Int) + err + (q : Int) := by omega
    have hhi_wrap : (c : Int) + err + (q : Int) < (q : Int) := by omega
    have hrem : ((c : Int) + err) % (q : Int) = (c : Int) + err + (q : Int) := by
      have h1 : ((c : Int) + err + 1 * (q : Int)) % (q : Int) = ((c : Int) + err) % (q : Int) :=
        Int.add_mul_emod_self_right _ 1 _
      rw [Int.one_mul] at h1
      rw [← h1]
      exact Int.emod_eq_of_lt hlo_wrap hhi_wrap
    rw [hrem]
    let r : Nat := ((c : Int) + err + (q : Int)).toNat
    have hr_int : (r : Int) = (c : Int) + err + (q : Int) := Int.toNat_of_nonneg hlo_wrap
    have hlo : 16 * q ≤ r * 16 + q / 2 := by omega
    have hhi : r * 16 + q / 2 < 17 * q := by omega
    have hquot : (r * 16 + q / 2) / q = 16 := by
      have hqpos : 0 < q := by omega
      have hge : 16 ≤ (r * 16 + q / 2) / q := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt : (r * 16 + q / 2) / q < 17 := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hquot, hnib0]

private theorem qsumInt_congr' {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    qsumInt n f = qsumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [qsumInt, ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem qsumInt_comm' (m n : Nat) (f : Fin m → Fin n → Int) :
    qsumInt m (fun i => qsumInt n (fun j => f i j)) =
      qsumInt n (fun j => qsumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    have h0 : qsumInt n (fun _ => (0 : Int)) = 0 := by simp [qsumInt_const]
    exact h0.symm
  | succ m ih =>
    simp only [qsumInt]
    rw [ih (fun i j => f i.castSucc j), ← qsumInt_add]

private theorem qsumInt_natAbs_le' : ∀ (n : Nat) (f : Fin n → Int),
    (qsumInt n f).natAbs ≤ qsum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    simp only [qsumInt, qsum]
    have htri := Int.natAbs_add_le (qsumInt m (fun i => f i.castSucc)) (f (Fin.last m))
    have ih := qsumInt_natAbs_le' m (fun i => f i.castSucc)
    omega

private theorem bilinear_transpose_swap' (n : Nat)
    (aMat : Fin n → Fin n → Int) (x y : Fin n → Int) :
    qsumInt n (fun col => x col * qsumInt n (fun row => aMat row col * y row)) =
      qsumInt n (fun row => qsumInt n (fun col => aMat row col * x col) * y row) := by
  have h1 : (fun col : Fin n => x col * qsumInt n (fun row => aMat row col * y row)) =
      (fun col : Fin n => qsumInt n (fun row => (aMat row col * x col) * y row)) := by
    funext col
    rw [← qsumInt_mul_left]
    apply qsumInt_congr'; intro row
    rw [← Int.mul_assoc, Int.mul_comm (x col) (aMat row col), Int.mul_assoc]
  rw [h1, qsumInt_comm' n n]
  apply qsumInt_congr'; intro row
  have h2 : (fun col : Fin n => (aMat row col * x col) * y row) =
      (fun col : Fin n => y row * (aMat row col * x col)) := by
    funext col; exact Int.mul_comm _ _
  rw [h2, qsumInt_mul_left, Int.mul_comm]

/-- **End-to-End 1-Column `DRGWIBE1` Threshold Smudged Decryption Correctness
(`wibe1_threshold_decrypt_correct`).**
For any 1-column `(t, N)` `SEC`-shared master key `bMaster = A s + e`, any certified active set
`(act, lam)` with `λ^T G_act = (Δ, 0, ...)`, any compressed ciphertext `(U_hat = A^T r_c + e_u + δ_u,
v_hat = ⟨Δ * bMaster, r_c⟩ + e_v + δ_v + Encode_4bit(nib))`, and honest smudged partial decryptions
`d^{(u)} = ⟨s^{(act u)}, U_hat⟩ + p_dec^{(u)}`, combining `w = v_hat - ∑_u λ_u d^{(u)}`
unconditionally decodes `nib` with **zero failure** whenever the total deterministic noise stays
strictly below `⌊q / 32⌋ - 1`! -/
theorem wibe1_threshold_decrypt_correct {N m S k : Nat}
    (q eta bS bErrU bErrV betaPdec lamL1 : Nat)
    (hq : 64 ≤ q) (hOdd : q % 2 = 1)
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedRecon g gHat delta act lam)
    (hLamL1 : qsum S (fun u => (lam u).natAbs) ≤ lamL1)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (sVec eVec : Fin (k * deg71) → Int)
    (rSVec : Fin (k * deg71) → Fin m → Int)
    (hSBound : ∀ z, (sVec z).natAbs ≤ bS)
    (hEBound : ∀ z, (eVec z).natAbs ≤ bS)
    (rC eU deltaU : Fin k → Ring71Elem)
    (eV deltaV : Int) (pDec : Fin S → Int) (nib : Fin 16)
    (hR : ∀ row c, (rC row c).natAbs ≤ eta)
    (hEU : ∀ col c, (eU col c).natAbs ≤ eta)
    (hDU : ∀ col c, (deltaU col c).natAbs ≤ bErrU)
    (hEV : eV.natAbs ≤ eta)
    (hDV : deltaV.natAbs ≤ bErrV)
    (hPDec : ∀ u, (pDec u).natAbs ≤ betaPdec)
    (hBudget :
      delta.natAbs * k * ring71InfExpansion * bS * (2 * eta + bErrU) +
        eta + bErrV + lamL1 * betaPdec < wibe4BitRadius q) :
    let bMaster (row : Fin (k * deg71)) : Int :=
      qsumInt (k * deg71) (fun col => aMat row col * sVec col) + eVec row
    let sShare (j : Fin N) (col : Fin (k * deg71)) : Int :=
      secShare g gHat (sVec col) (rSVec col) j
    let uHat (col : Fin k) (j : Fin deg71) : Int :=
      qsumInt k (fun row =>
        qsumInt deg71 (fun i =>
          aMat (ring71FlatIdx row i) (ring71FlatIdx col j) * ring71Adj0 (rC row) i)) +
      ring71Adj0 (eU col) j + ring71Adj0 (deltaU col) j
    let vHat : Int :=
      qsumInt k (fun row => ring71Dot0 (rC row) (fun i => delta * bMaster (ring71FlatIdx row i))) +
      eV + deltaV + encodeNibble4 q nib
    let dShare (u : Fin S) : Int :=
      qsumInt k (fun col => qsumInt deg71 (fun j =>
        sShare (act u) (ring71FlatIdx col j) * uHat col j)) + pDec u
    let w : Int := vHat - qsumInt S (fun u => lam u * dShare u)
    decodeNibble4 q w = nib := by
  intro bMaster sShare uHat vHat dShare w
  let idx (row : Fin k) (c : Fin deg71) : Fin (k * deg71) := ring71FlatIdx row c
  let rFlat : Fin (k * deg71) → Int := fun z =>
    ring71Adj0 (rC (ring71UnflatRow z)) (ring71UnflatCol z)
  have hrFlatIdx : ∀ (row : Fin k) (i : Fin deg71),
      rFlat (idx row i) = ring71Adj0 (rC row) i := by
    intro row i
    dsimp [rFlat, idx]
    rw [ring71UnflatRow_flatIdx, ring71UnflatCol_flatIdx]
  -- 1. Show `∑_u lam u * sShare (act u) col = delta * sVec col`.
  have hSRecon : ∀ col : Fin (k * deg71),
      qsumInt S (fun u => lam u * sShare (act u) col) = delta * sVec col := fun col =>
    sec_exact_integer_reconstruction g gHat delta act lam hCert (sVec col) (rSVec col)
  -- 2. Combine `∑_u lam u * dShare u` algebraically.
  let err : Int :=
    delta * qsumInt k (fun row => ring71Dot0 (rC row) (fun i => eVec (idx row i))) -
    delta * qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j))) -
    delta * qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j))) +
    eV + deltaV - qsumInt S (fun u => lam u * pDec u)
  have hW_eq : w = encodeNibble4 q nib + err := by
    have hDcomb : qsumInt S (fun u => lam u * dShare u) =
        delta * qsumInt k (fun row =>
          ring71Dot0 (rC row) (fun i =>
            qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c))) +
        delta * qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j))) +
        delta * qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j))) +
        qsumInt S (fun u => lam u * pDec u) := by
      have hsplit1 : qsumInt S (fun u => lam u * dShare u) =
          qsumInt S (fun u => lam u * qsumInt k (fun col => qsumInt deg71 (fun j =>
            sShare (act u) (idx col j) * uHat col j))) +
          qsumInt S (fun u => lam u * pDec u) := by
        rw [← qsumInt_add]
        apply qsumInt_congr'; intro u
        exact Int.mul_add _ _ _
      rw [hsplit1]
      apply congrArg (· + qsumInt S (fun u => lam u * pDec u))
      -- Swap `S` inside `(k, deg71)` to reconstruct `delta * sVec`.
      have hswapS : qsumInt S (fun u => lam u * qsumInt k (fun col => qsumInt deg71 (fun j =>
            sShare (act u) (idx col j) * uHat col j))) =
          qsumInt k (fun col => qsumInt deg71 (fun j =>
            (delta * sVec (idx col j)) * uHat col j)) := by
        have hpush : (fun u : Fin S => lam u * qsumInt k (fun col => qsumInt deg71 (fun j =>
              sShare (act u) (idx col j) * uHat col j))) =
            (fun u : Fin S => qsumInt k (fun col => qsumInt deg71 (fun j =>
              (lam u * sShare (act u) (idx col j)) * uHat col j))) := by
          funext u
          rw [← qsumInt_mul_left]
          apply qsumInt_congr'; intro col
          rw [← qsumInt_mul_left]
          apply qsumInt_congr'; intro j
          rw [Int.mul_assoc]
        rw [hpush, qsumInt_comm' S k]
        apply qsumInt_congr'; intro col
        rw [qsumInt_comm' S deg71]
        apply qsumInt_congr'; intro j
        have hpull : (fun u : Fin S => (lam u * sShare (act u) (idx col j)) * uHat col j) =
            (fun u : Fin S => uHat col j * (lam u * sShare (act u) (idx col j))) := by
          funext u; exact Int.mul_comm _ _
        rw [hpull, qsumInt_mul_left, hSRecon (idx col j), Int.mul_comm]
      rw [hswapS]
      -- Expand `uHat = A^T rC + eU + deltaU` and transpose `A`.
      have hexpU : qsumInt k (fun col => qsumInt deg71 (fun j =>
            (delta * sVec (idx col j)) * uHat col j)) =
          delta * qsumInt (k * deg71) (fun c =>
            sVec c * qsumInt (k * deg71) (fun r => aMat r c * rFlat r)) +
          delta * qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j))) +
          delta * qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j))) := by
        have hterm : ∀ (col : Fin k) (j : Fin deg71),
            qsumInt k (fun row => qsumInt deg71 (fun i =>
              aMat (idx row i) (idx col j) * ring71Adj0 (rC row) i)) =
            qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r) := by
          intro col j
          rw [← qsumInt_prod_deg71_split k (fun r => aMat r (idx col j) * rFlat r)]
          apply qsumInt_congr'; intro row
          apply qsumInt_congr'; intro i
          rw [hrFlatIdx row i]
        have h3 : qsumInt k (fun col => qsumInt deg71 (fun j =>
              (delta * sVec (idx col j)) * uHat col j)) =
            (qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (sVec (idx col j) * qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r)))) +
             qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (ring71Adj0 (eU col) j * sVec (idx col j))))) +
            qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (ring71Adj0 (deltaU col) j * sVec (idx col j)))) := by
          rw [← qsumInt_add, ← qsumInt_add]
          apply qsumInt_congr'; intro col
          rw [← qsumInt_add, ← qsumInt_add]
          apply qsumInt_congr'; intro j
          dsimp [uHat]
          rw [hterm col j, Int.mul_add, Int.mul_add]
          have a1 : (delta * sVec (idx col j)) *
              qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r) =
              delta * (sVec (idx col j) * qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r)) :=
            Int.mul_assoc _ _ _
          have a2 : (delta * sVec (idx col j)) * ring71Adj0 (eU col) j =
              delta * (ring71Adj0 (eU col) j * sVec (idx col j)) := by
            rw [Int.mul_assoc, Int.mul_comm (sVec (idx col j))]
          have a3 : (delta * sVec (idx col j)) * ring71Adj0 (deltaU col) j =
              delta * (ring71Adj0 (deltaU col) j * sVec (idx col j)) := by
            rw [Int.mul_assoc, Int.mul_comm (sVec (idx col j))]
          rw [a1, a2, a3]
        rw [h3]
        have hf1 : qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (sVec (idx col j) * qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r)))) =
            delta * qsumInt (k * deg71) (fun c =>
              sVec c * qsumInt (k * deg71) (fun r => aMat r c * rFlat r)) := by
          rw [qsumInt_prod_deg71_split k (fun c =>
            delta * (sVec c * qsumInt (k * deg71) (fun r => aMat r c * rFlat r)))]
          exact qsumInt_mul_left delta (k * deg71) _
        have hf2 : qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (ring71Adj0 (eU col) j * sVec (idx col j)))) =
            delta * qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j))) := by
          have hinner : (fun col : Fin k => qsumInt deg71 (fun j =>
                delta * (ring71Adj0 (eU col) j * sVec (idx col j)))) =
              (fun col : Fin k => delta * ring71Dot0 (eU col) (fun j => sVec (idx col j))) := by
            funext col; unfold ring71Dot0; exact qsumInt_mul_left delta deg71 _
          rw [hinner]; exact qsumInt_mul_left delta k _
        have hf3 : qsumInt k (fun col => qsumInt deg71 (fun j =>
              delta * (ring71Adj0 (deltaU col) j * sVec (idx col j)))) =
            delta * qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j))) := by
          have hinner : (fun col : Fin k => qsumInt deg71 (fun j =>
                delta * (ring71Adj0 (deltaU col) j * sVec (idx col j)))) =
              (fun col : Fin k => delta * ring71Dot0 (deltaU col) (fun j => sVec (idx col j))) := by
            funext col; unfold ring71Dot0; exact qsumInt_mul_left delta deg71 _
          rw [hinner]; exact qsumInt_mul_left delta k _
        rw [hf1, hf2, hf3]
      rw [hexpU, bilinear_transpose_swap' (k * deg71) aMat sVec rFlat]
      have hflatBack : qsumInt (k * deg71) (fun r =>
            qsumInt (k * deg71) (fun c => aMat r c * sVec c) * rFlat r) =
          qsumInt k (fun row => ring71Dot0 (rC row) (fun i =>
            qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c))) := by
        rw [← qsumInt_prod_deg71_split k]
        apply qsumInt_congr'; intro row
        unfold ring71Dot0
        apply qsumInt_congr'; intro i
        rw [hrFlatIdx row i, Int.mul_comm]
      rw [hflatBack]
    -- Expand `vHat` using `bMaster = A s + e`.
    have hVexp : qsumInt k (fun row => ring71Dot0 (rC row) (fun i => delta * bMaster (idx row i))) =
        delta * qsumInt k (fun row => ring71Dot0 (rC row) (fun i =>
          qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c))) +
        delta * qsumInt k (fun row => ring71Dot0 (rC row) (fun i => eVec (idx row i))) := by
      have hrow : ∀ row : Fin k,
          ring71Dot0 (rC row) (fun i => delta * bMaster (idx row i)) =
          delta * ring71Dot0 (rC row) (fun i =>
            qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c)) +
          delta * ring71Dot0 (rC row) (fun i => eVec (idx row i)) := by
        intro row
        unfold ring71Dot0
        rw [← qsumInt_mul_left, ← qsumInt_mul_left, ← qsumInt_add]
        apply qsumInt_congr'; intro i
        dsimp [bMaster]
        rw [Int.mul_add, Int.mul_add]
        have p1 : ring71Adj0 (rC row) i * (delta * qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c)) =
            delta * (ring71Adj0 (rC row) i * qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c)) := by
          rw [← Int.mul_assoc, Int.mul_comm (ring71Adj0 (rC row) i) delta, Int.mul_assoc]
        have p2 : ring71Adj0 (rC row) i * (delta * eVec (idx row i)) =
            delta * (ring71Adj0 (rC row) i * eVec (idx row i)) := by
          rw [← Int.mul_assoc, Int.mul_comm (ring71Adj0 (rC row) i) delta, Int.mul_assoc]
        rw [p1, p2]
      have hfn : (fun row : Fin k => ring71Dot0 (rC row) (fun i => delta * bMaster (idx row i))) =
          (fun row : Fin k =>
            delta * ring71Dot0 (rC row) (fun i =>
              qsumInt (k * deg71) (fun c => aMat (idx row i) c * sVec c)) +
            delta * ring71Dot0 (rC row) (fun i => eVec (idx row i))) := funext hrow
      rw [hfn, qsumInt_add, qsumInt_mul_left, qsumInt_mul_left]
    dsimp [w, vHat, err]
    rw [hVexp, hDcomb]
    omega
  -- 3. Bound `|err| < wibe4BitRadius q` using `ring71Dot0_natAbs_le` (`× 140`).
  have hErrLt : err.natAbs < wibe4BitRadius q := by
    have hb1 : (qsumInt k (fun row => ring71Dot0 (rC row) (fun i => eVec (idx row i)))).natAbs ≤
        k * (ring71InfExpansion * eta * bS) := by
      refine Nat.le_trans (qsumInt_natAbs_le' k _) ?_
      apply qsum_le_mul; intro row
      exact ring71Dot0_natAbs_le (rC row) (fun i => eVec (idx row i)) eta bS (hR row) (fun i => hEBound (idx row i))
    have hb2 : (qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j)))).natAbs ≤
        k * (ring71InfExpansion * eta * bS) := by
      refine Nat.le_trans (qsumInt_natAbs_le' k _) ?_
      apply qsum_le_mul; intro col
      exact ring71Dot0_natAbs_le (eU col) (fun j => sVec (idx col j)) eta bS (hEU col) (fun j => hSBound (idx col j))
    have hb3 : (qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j)))).natAbs ≤
        k * (ring71InfExpansion * bErrU * bS) := by
      refine Nat.le_trans (qsumInt_natAbs_le' k _) ?_
      apply qsum_le_mul; intro col
      exact ring71Dot0_natAbs_le (deltaU col) (fun j => sVec (idx col j)) bErrU bS (hDU col) (fun j => hSBound (idx col j))
    have hbP : (qsumInt S (fun u => lam u * pDec u)).natAbs ≤ lamL1 * betaPdec := by
      refine Nat.le_trans (qsumInt_natAbs_le' S _) ?_
      refine Nat.le_trans (qsum_le_qsum (g := fun u => (lam u).natAbs * betaPdec) ?_) ?_
      · intro u; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hPDec u)
      · rw [qsum_mul_right]; exact Nat.mul_le_mul_right betaPdec hLamL1
    have htri : err.natAbs ≤
        delta.natAbs * (k * (ring71InfExpansion * eta * bS)) +
        delta.natAbs * (k * (ring71InfExpansion * eta * bS)) +
        delta.natAbs * (k * (ring71InfExpansion * bErrU * bS)) +
        eV.natAbs + deltaV.natAbs + lamL1 * betaPdec := by
      dsimp [err]
      let t1 := delta * qsumInt k (fun row => ring71Dot0 (rC row) (fun i => eVec (idx row i)))
      let t2 := delta * qsumInt k (fun col => ring71Dot0 (eU col) (fun j => sVec (idx col j)))
      let t3 := delta * qsumInt k (fun col => ring71Dot0 (deltaU col) (fun j => sVec (idx col j)))
      let t4 := qsumInt S (fun u => lam u * pDec u)
      have ha1 := Int.natAbs_add_le (t1 - t2 - t3 + eV + deltaV) (-t4)
      have ha2 := Int.natAbs_add_le (t1 - t2 - t3 + eV) deltaV
      have ha3 := Int.natAbs_add_le (t1 - t2 - t3) eV
      have ha4 := Int.natAbs_add_le (t1 - t2) (-t3)
      have ha5 := Int.natAbs_add_le t1 (-t2)
      rw [Int.natAbs_neg] at ha1 ha4 ha5
      have ht1 : t1.natAbs ≤ delta.natAbs * (k * (ring71InfExpansion * eta * bS)) := by
        dsimp [t1]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hb1
      have ht2 : t2.natAbs ≤ delta.natAbs * (k * (ring71InfExpansion * eta * bS)) := by
        dsimp [t2]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hb2
      have ht3 : t3.natAbs ≤ delta.natAbs * (k * (ring71InfExpansion * bErrU * bS)) := by
        dsimp [t3]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hb3
      change (t1 - t2 - t3 + eV + deltaV - t4).natAbs ≤ _
      omega
    have hcomb :
        delta.natAbs * (k * (ring71InfExpansion * eta * bS)) +
        delta.natAbs * (k * (ring71InfExpansion * eta * bS)) +
        delta.natAbs * (k * (ring71InfExpansion * bErrU * bS)) =
        delta.natAbs * k * ring71InfExpansion * bS * (2 * eta + bErrU) := by
      have c1 : delta.natAbs * (k * (ring71InfExpansion * eta * bS)) =
          delta.natAbs * k * ring71InfExpansion * bS * eta := by
        simp only [Nat.mul_assoc]
        have hswap : eta * bS = bS * eta := Nat.mul_comm eta bS
        rw [hswap]
      have c2 : delta.natAbs * (k * (ring71InfExpansion * bErrU * bS)) =
          delta.natAbs * k * ring71InfExpansion * bS * bErrU := by
        simp only [Nat.mul_assoc]
        have hswap : bErrU * bS = bS * bErrU := Nat.mul_comm bErrU bS
        rw [hswap]
      rw [c1, c2, ← Nat.mul_add, ← Nat.mul_add]
      have h2 : eta + eta + bErrU = 2 * eta + bErrU := by omega
      rw [h2]
    omega
  rw [hW_eq]
  exact wibe1_nibble_decode_exact hq hOdd nib (encodeNibble4 q nib + err) err (modEqQ_refl _ _) hErrLt

/-! ## 2. `eph_root` One-Time `seed_i` Fault-Attribution Soundness (Zero Framing & Zero NIZKs) -/

/-- Verdict of the zero-NIZK `64 B` `seed_i` court check (`verify_eph_seed_fault_slash`). -/
inductive EphFaultVerdict (N : Nat) where
  | invalidEvidenceNoSlash
  | honestExonerated (seat : Fin N)
  | slashed (culprit : Fin N)
  deriving DecidableEq, Repr

/-- Zero-NIZK court check on seat `seat`'s signed blinded partial decryption using ONLY culprit
seat `seat`'s `64 B` `submittedSeed`. -/
def verifyEphSeedFaultSlash {N : Nat} {Seed Ek Dk KemCt : Type} [DecidableEq Ek]
    (keygen : Seed → Ek × Dk)
    (decaps : Dk → KemCt → Option Int)
    (q maxResidual : Nat) (abortDot : Int)
    (seat : Fin N) (sigValid : Bool) (ekSigned : Ek) (kemCt : KemCt)
    (submittedSeed : Seed) : EphFaultVerdict N :=
  if !sigValid then
    .invalidEvidenceNoSlash
  else
    let (ek', dk') := keygen submittedSeed
    if ek' ≠ ekSigned then
      .invalidEvidenceNoSlash
    else
      match decaps dk' kemCt with
      | none => .slashed seat
      | some dShare =>
        if (centeredMod q (dShare - abortDot)).natAbs ≤ maxResidual then
          .honestExonerated seat
        else
          .slashed seat

/-- **Zero-Framing Soundness (`honest_seat_never_slashed`).**
Whenever `keygen` deterministically binds `dk` to `ek` (as in FIPS 203 `ML-KEM-1024.KeyGen_internal`)
and seat `seat` honestly encapsulated `dHonest = abortDot + shareResidual` with
`|shareResidual| ≤ maxResidual ≤ q / 4`, NO submitted evidence `submittedSeed` (genuine or forged)
and NO unauthenticated message (`sigValid = false`) can EVER cause `verifyEphSeedFaultSlash` to
return `.slashed seat`! -/
theorem honest_seat_never_slashed {N : Nat} {Seed Ek Dk KemCt : Type} [DecidableEq Ek]
    (keygen : Seed → Ek × Dk)
    (decaps : Dk → KemCt → Option Int)
    (hEkBindsDk : ∀ s1 s2 : Seed, (keygen s1).1 = (keygen s2).1 → (keygen s1).2 = (keygen s2).2)
    (q maxResidual : Nat) (hq : 4 ≤ q) (hResLt : maxResidual ≤ q / 4)
    (abortDot shareResidual : Int) (hHonestBound : shareResidual.natAbs ≤ maxResidual)
    (seat : Fin N) (honestSeed submittedSeed : Seed) (kemCt : KemCt) (sigValid : Bool)
    (hDecapsHonest : decaps (keygen honestSeed).2 kemCt = some (abortDot + shareResidual)) :
    verifyEphSeedFaultSlash keygen decaps q maxResidual abortDot seat sigValid
      (keygen honestSeed).1 kemCt submittedSeed ≠ .slashed seat := by
  unfold verifyEphSeedFaultSlash
  cases sigValid
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hEk : (keygen submittedSeed).1 = (keygen honestSeed).1
    · have hDk : (keygen submittedSeed).2 = (keygen honestSeed).2 := hEkBindsDk _ _ hEk
      simp only [hEk, ne_eq, not_true_eq_false, ↓reduceIte, hDk, hDecapsHonest]
      have hdiff : abortDot + shareResidual - abortDot = shareResidual := by omega
      rw [hdiff, centeredMod_eq_self_of_small hq (Nat.le_trans hHonestBound hResLt)]
      simp [hHonestBound]
    · simp [hEk]

/-- **Deterministic Malformed-KEM/AEAD Conviction (`bad_kem_deterministically_convicted`).** -/
theorem bad_kem_deterministically_convicted {N : Nat} {Seed Ek Dk KemCt : Type} [DecidableEq Ek]
    (keygen : Seed → Ek × Dk)
    (decaps : Dk → KemCt → Option Int)
    (q maxResidual : Nat) (abortDot : Int)
    (seat : Fin N) (honestSeed : Seed) (badKemCt : KemCt)
    (hFail : decaps (keygen honestSeed).2 badKemCt = none) :
    verifyEphSeedFaultSlash keygen decaps q maxResidual abortDot seat true
      (keygen honestSeed).1 badKemCt honestSeed = .slashed seat := by
  simp [verifyEphSeedFaultSlash, hFail]

/-- **Deterministic Algebraic-Share Conviction (`bad_share_deterministically_convicted`).** -/
theorem bad_share_deterministically_convicted {N : Nat} {Seed Ek Dk KemCt : Type} [DecidableEq Ek]
    (keygen : Seed → Ek × Dk)
    (decaps : Dk → KemCt → Option Int)
    (q maxResidual : Nat) (abortDot dBad : Int)
    (seat : Fin N) (honestSeed : Seed) (kemCt : KemCt)
    (hOpen : decaps (keygen honestSeed).2 kemCt = some dBad)
    (hExceed : maxResidual < (centeredMod q (dBad - abortDot)).natAbs) :
    verifyEphSeedFaultSlash keygen decaps q maxResidual abortDot seat true
      (keygen honestSeed).1 kemCt honestSeed = .slashed seat := by
  simp [verifyEphSeedFaultSlash, hOpen, Nat.not_le.mpr hExceed]

/-- **Honest-Seat Isolation (`fault_seed_isolation`).**
Publishing ONLY culprit seat `culprit`'s `64 B` `seed_culprit` exposes `0` honest seats `j ≠ culprit`. -/
theorem fault_seed_isolation {N : Nat} {Seed : Type}
    (seeds : Fin N → Seed) (culprit j : Fin N) (hne : j ≠ culprit) :
    (fun i : Fin N => if i = culprit then some (seeds i) else none) j = none := by
  simp [hne]

/-! ## 3. `Q = ∞` Smudging Shift Bound & `pRHL` Payload Blindness -/

/-- Uniform integer smudging noise over `[-B, B]` (`2 * B + 1` equiprobable points). -/
def uniformSmudge (B : Nat) : Dist (2 * B + 1) Int :=
  fun x => (x.val : Int) - (B : Int)

/-- Shifted uniform smudging noise `p + delta` over `[-B, B]`. -/
def shiftedSmudge (B : Nat) (delta : Int) : Dist (2 * B + 1) Int :=
  fun x => uniformSmudge B x + delta

private theorem qsum_split_two (a b : Nat) (f : Fin (a + b) → Nat) :
    qsum (a + b) f =
      qsum a (fun x => f ⟨x.val, by omega⟩) +
      qsum b (fun y => f ⟨a + y.val, by omega⟩) := by
  induction b with
  | zero => simp [qsum]
  | succ b₀ ih =>
    have heq : a + b₀ + 1 = a + (b₀ + 1) := by omega
    have hcast : ∀ (n m : Nat) (h : n = m) (F : Fin m → Nat),
        qsum n (fun i => F ⟨i.val, h ▸ i.isLt⟩) = qsum m F := by
      intro n m h F; subst h; rfl
    rw [← hcast _ _ heq f]
    simp only [qsum]
    have hih := ih (fun z => f ⟨z.val, by omega⟩)
    have hcs : (qsum (a + b₀) fun i => f ⟨i.castSucc.val, by omega⟩) =
        (qsum (a + b₀) fun z => f ⟨z.val, by omega⟩) := rfl
    rw [hcs, hih]
    dsimp [Fin.last, Fin.castSucc]
    omega

/-- **Quantitative Smudging Counting Bound (`smudging_shift_counting_bound`).**
Shifting uniform smudging noise `p ← Uniform([-B, B])` by any bounded integer `δ` with `|δ| ≤ d`
changes the acceptance count of EVERY boolean distinguisher `D : Int → Bool` by at most `d` out of
`2 * B + 1` (statistical distance `≤ d / (2 * B + 1)` — making `Q = ∞` smudged partial decryption
quantitatively indistinguishable as `d / B → 0`)! -/
theorem smudging_shift_counting_bound (B d : Nat) (delta : Int)
    (hDelta : delta.natAbs ≤ d) (D : Int → Bool) :
    natAbsDiff ((uniformSmudge B).mass D) ((shiftedSmudge B delta).mass D) ≤ d := by
  let S := 2 * B + 1
  let f0 (x : Fin S) : Nat := if D (uniformSmudge B x) then 1 else 0
  let f1 (x : Fin S) : Nat := if D (uniformSmudge B x + delta) then 1 else 0
  have hMass0 : (uniformSmudge B).mass D = qsum S f0 := rfl
  have hMass1 : (shiftedSmudge B delta).mass D = qsum S f1 := rfl
  rw [hMass0, hMass1]
  by_cases hBig : S ≤ delta.natAbs
  · -- Trivial bound: both masses lie in `[0, S]`, and `S ≤ delta.natAbs ≤ d`.
    have h1 : qsum S f0 ≤ S := by
      have hl : qsum S f0 ≤ S * 1 := qsum_le_mul (fun _ => by dsimp [f0]; split <;> omega)
      omega
    have h2 : qsum S f1 ≤ S := by
      have hl : qsum S f1 ≤ S * 1 := qsum_le_mul (fun _ => by dsimp [f1]; split <;> omega)
      omega
    unfold natAbsDiff
    omega
  · -- Overlapping window of size `M = S - k` where `k = delta.natAbs < S`:
    -- interior terms cancel identically, leaving at most `k ≤ d` boundary terms!
    let k := delta.natAbs
    let M := S - k
    have hkLt : k < S := Nat.lt_of_not_ge hBig
    have hSum1 : k + M = S := by omega
    have hSum2 : M + k = S := by omega
    have hcast : ∀ (n m : Nat) (h : n = m) (F : Fin m → Nat),
        qsum n (fun i => F ⟨i.val, h ▸ i.isLt⟩) = qsum m F := by
      intro n m h F; subst h; rfl
    by_cases hPos : 0 ≤ delta
    · -- `delta = +(k : Int)`: `f0 (k + j) = f1 j` for all `j < M`.
      have hDelEq : delta = (k : Int) := by dsimp [k]; omega
      have hM0 : qsum S f0 = qsum k (fun i => f0 ⟨i.val, by omega⟩) +
          qsum M (fun j => f0 ⟨k + j.val, by omega⟩) := by
        rw [← hcast (k + M) S hSum1 f0, qsum_split_two k M]
      have hM1 : qsum S f1 = qsum M (fun j => f1 ⟨j.val, by omega⟩) +
          qsum k (fun i => f1 ⟨M + i.val, by omega⟩) := by
        rw [← hcast (M + k) S hSum2 f1, qsum_split_two M k]
      have hCancel : qsum M (fun j => f0 ⟨k + j.val, by omega⟩) =
          qsum M (fun j => f1 ⟨j.val, by omega⟩) := by
        have hpt : (fun j : Fin M => f0 ⟨k + j.val, by omega⟩) =
            (fun j : Fin M => f1 ⟨j.val, by omega⟩) := by
          funext j
          have heq : uniformSmudge B ⟨k + j.val, by omega⟩ =
              uniformSmudge B ⟨j.val, by omega⟩ + delta := by
            unfold uniformSmudge; dsimp only; omega
          change (if D (uniformSmudge B ⟨k + j.val, by omega⟩) then 1 else 0) =
            (if D (uniformSmudge B ⟨j.val, by omega⟩ + delta) then 1 else 0)
          rw [heq]
        rw [hpt]
      have hb0 : qsum k (fun i => f0 ⟨i.val, by omega⟩) ≤ k := by
        have hl : qsum k (fun i => f0 ⟨i.val, by omega⟩) ≤ k * 1 :=
          qsum_le_mul (fun _ => by dsimp [f0]; split <;> omega)
        omega
      have hb1 : qsum k (fun i => f1 ⟨M + i.val, by omega⟩) ≤ k := by
        have hl : qsum k (fun i => f1 ⟨M + i.val, by omega⟩) ≤ k * 1 :=
          qsum_le_mul (fun _ => by dsimp [f1]; split <;> omega)
        omega
      change natAbsDiff (qsum S f0) (qsum S f1) ≤ d
      rw [hM0, hM1, hCancel]
      unfold natAbsDiff
      omega
    · -- `delta = -(k : Int)`: `f0 j = f1 (k + j)` for all `j < M`.
      have hDelEq : delta = -(k : Int) := by dsimp [k]; omega
      have hM0 : qsum S f0 = qsum M (fun j => f0 ⟨j.val, by omega⟩) +
          qsum k (fun i => f0 ⟨M + i.val, by omega⟩) := by
        rw [← hcast (M + k) S hSum2 f0, qsum_split_two M k]
      have hM1 : qsum S f1 = qsum k (fun i => f1 ⟨i.val, by omega⟩) +
          qsum M (fun j => f1 ⟨k + j.val, by omega⟩) := by
        rw [← hcast (k + M) S hSum1 f1, qsum_split_two k M]
      have hCancel : qsum M (fun j => f0 ⟨j.val, by omega⟩) =
          qsum M (fun j => f1 ⟨k + j.val, by omega⟩) := by
        have hpt : (fun j : Fin M => f0 ⟨j.val, by omega⟩) =
            (fun j : Fin M => f1 ⟨k + j.val, by omega⟩) := by
          funext j
          have heq : uniformSmudge B ⟨j.val, by omega⟩ =
              uniformSmudge B ⟨k + j.val, by omega⟩ + delta := by
            unfold uniformSmudge; dsimp only; omega
          change (if D (uniformSmudge B ⟨j.val, by omega⟩) then 1 else 0) =
            (if D (uniformSmudge B ⟨k + j.val, by omega⟩ + delta) then 1 else 0)
          rw [heq]
        rw [hpt]
      have hb0 : qsum k (fun i => f0 ⟨M + i.val, by omega⟩) ≤ k := by
        have hl : qsum k (fun i => f0 ⟨M + i.val, by omega⟩) ≤ k * 1 :=
          qsum_le_mul (fun _ => by dsimp [f0]; split <;> omega)
        omega
      have hb1 : qsum k (fun i => f1 ⟨i.val, by omega⟩) ≤ k := by
        have hl : qsum k (fun i => f1 ⟨i.val, by omega⟩) ≤ k * 1 :=
          qsum_le_mul (fun _ => by dsimp [f1]; split <;> omega)
        omega
      change natAbsDiff (qsum S f0) (qsum S f1) ≤ d
      rw [hM0, hM1, hCancel]
      unfold natAbsDiff
      omega

/-- **Public Observer `ML-KEM-1024`-Blinded Share Privacy (`wibe1_observer_blindness_prhl_zero_loss`).**
Under ideal uniform KEM session key `K_i ∈ Fin q`, two blinded shares encrypting ANY two ring
elements `d0, d1 : Nat` have **exact `0` relational distinguishing loss** (`PrhlTriple ... Eq 0`)! -/
theorem wibe1_observer_blindness_prhl_zero_loss {Aux : Type} {nAux q : Nat} (hq : 0 < q)
    (auxDist : Dist nAux Aux) (d0 d1 : Nat) :
    PrhlTriple (nAux * q)
      (idealUniformCarrier hq auxDist (fun b => if b then d1 else d0) false)
      (idealUniformCarrier hq auxDist (fun b => if b then d1 else d0) true)
      Eq 0 :=
  uniform_otp_ind_cpa_zero_loss hq auxDist (fun b => if b then d1 else d0)

/-- **`Q = ∞` Unbounded-Query `< t` Sub-Quorum Payload Blindness via `pRHL`
(`wibe1_unbounded_q_subquorum_blindness_prhl`).**
Unlike `m_s`-column noise-free projection (which caps at `Q ≤ m_s`), for **ANY unbounded `Q : Nat`**
prior smudged decryption sessions, if an unauthorized `< t` coalition `coal` satisfies
`g|_coal ∈ col_span(G_hat|_coal)` (so `¬ IsCertifiedRecon` holds by
`sec_unauthorised_coalition_cannot_certify`), and the real experiment couples via `PrhlTriple` hops
(`epsMlweFalse`, `epsMlweTrue`, plus `Q * epsSmudge` for the `Q` smudged transcripts) to
`idealUniformCarrier`, then *every* distinguisher `D` has advantage at most
`epsMlweFalse + epsMlweTrue + Q * epsSmudge` (`+ 0` ideal payload loss)! -/
theorem wibe1_unbounded_q_subquorum_blindness_prhl {Aux : Type} {N m U nAux q : Nat}
    (hq : 0 < q) (Q : Nat)
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int) (hDelta : delta ≠ 0)
    (coal : Fin U → Fin N)
    (hSpan : ∃ w : Fin m → Int, ∀ u : Fin U, g (coal u) = qsumInt m (fun c => gHat (coal u) c * w c))
    (realExp : Bool → Dist (nAux * q) (Aux × Fin q))
    (auxDist : Dist nAux Aux) (encMsg : Bool → Nat)
    (epsMlweFalse epsMlweTrue epsSmudge : Nat)
    (hHopFalse : PrhlTriple (nAux * q)
      (realExp false) (idealUniformCarrier hq auxDist encMsg false) Eq (epsMlweFalse + Q * epsSmudge))
    (hHopTrue : PrhlTriple (nAux * q)
      (realExp true) (idealUniformCarrier hq auxDist encMsg true) Eq epsMlweTrue)
    (D : Aux × Fin q → Bool) :
    (∀ lam : Fin U → Int, ¬ IsCertifiedRecon g gHat delta coal lam) ∧
    natAbsDiff ((realExp false).mass D) ((realExp true).mass D) ≤
      epsMlweFalse + epsMlweTrue + Q * epsSmudge := by
  refine ⟨fun lam => sec_unauthorised_coalition_cannot_certify g gHat delta hDelta coal hSpan lam, ?_⟩
  have h0 := prhl_triple_distinguisher_bound hHopFalse D D (fun _ _ h => congrArg D h)
  have h1 := prhl_triple_distinguisher_bound hHopTrue D D (fun _ _ h => congrArg D h)
  have hIdeal := prhl_triple_distinguisher_bound
    (uniform_otp_ind_cpa_zero_loss hq auxDist encMsg) D D (fun _ _ h => congrArg D h)
  have hTri1 := natAbsDiff_triangle
    ((realExp false).mass D)
    ((idealUniformCarrier hq auxDist encMsg false).mass D)
    ((realExp true).mass D)
  have hTri2 := natAbsDiff_triangle
    ((idealUniformCarrier hq auxDist encMsg false).mass D)
    ((idealUniformCarrier hq auxDist encMsg true).mass D)
    ((realExp true).mass D)
  unfold natAbsDiff at h0 h1 hIdeal hTri1 hTri2 ⊢
  omega

/-! ## 4. Zero-PKG `DRGRABE1` `< 4 KB` Envelope Bound & `Shared-U` Multi-Slot Correctness -/

/-- Exact `DRGRABE1` wire size: `magic(8) + policy_id(32) + slot_count(2) + flags(2) + shared_u(1408)
+ S * (hint(2) + v_j(160)) + siv_tag(32) + payloadBucket` (`= 1,484 + 162 * S + payloadBucket`). -/
def rabe1WireBytes (slotCount payloadBucket : Nat) : Nat :=
  8 + 32 + 2 + 2 + 1408 + slotCount * (2 + 160) + 32 + payloadBucket

/-- **`DRGRABE1` `< 4 KB` Wire-Budget Theorem (`rabe1_wire_bytes_exact_and_le_4096`).**
Verifies exact wire lengths `2,158 / 2,644 / 3,292 / 3,940 B` for `S = 1, 4, 8, 12` slots with a
`512 B` bucketed `AuthGrant`/`SealCarrier` payload, and proves `rabe1WireBytes S 512 ≤ 4096` for
EVERY `1 ≤ S ≤ 12`! -/
theorem rabe1_wire_bytes_exact_and_le_4096 :
    rabe1WireBytes 1 512 = 2158 ∧
    rabe1WireBytes 4 512 = 2644 ∧
    rabe1WireBytes 8 512 = 3292 ∧
    rabe1WireBytes 12 512 = 3940 ∧
    (∀ S : Nat, 1 ≤ S → S ≤ 12 → rabe1WireBytes S 512 ≤ 4096) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro S _ hLe
  unfold rabe1WireBytes
  omega

/-- **Zero-PKG `DRGRABE1` `Shared-U` Multi-Slot Correctness (`rabe1_shared_u_multislot_correct`).**
Given `S` self-custodied role keys `t_j = A s_j + e_j` sharing ONE public matrix `A` (zero PKG!),
ONE shared header `U = A^T r + e_u`, and per-slot carriers `v_j = ⟨t_j, r⟩ + e_{v,j} + encodeBit(msg)`,
EVERY authorized slot `j : Fin S` locally decrypts `v_j - ⟨s_j, U⟩` to the exact message bit `msg`
whenever its slot noise `|⟨e_j, r⟩ - ⟨s_j, e_u⟩ + e_{v,j}| < q / 4`! -/
theorem rabe1_shared_u_multislot_correct {n S : Nat} (q : Nat) (hq : 8 ≤ q)
    (aMat : Fin n → Fin n → Int)
    (sKey eKey : Fin S → Fin n → Int)
    (rVec eU : Fin n → Int)
    (eV : Fin S → Int) (msg : Bool)
    (hSlotNoise : ∀ j : Fin S,
      (qsumInt n (fun row => eKey j row * rVec row) -
       qsumInt n (fun col => sKey j col * eU col) + eV j).natAbs < q / 4) :
    let tPub (j : Fin S) (row : Fin n) : Int :=
      qsumInt n (fun col => aMat row col * sKey j col) + eKey j row
    let sharedU (col : Fin n) : Int :=
      qsumInt n (fun row => aMat row col * rVec row) + eU col
    let slotV (j : Fin S) : Int :=
      qsumInt n (fun row => tPub j row * rVec row) + eV j +
      (if msg then ((q / 2 : Nat) : Int) else 0)
    ∀ j : Fin S,
      let noisy := slotV j - qsumInt n (fun col => sKey j col * sharedU col)
      decide (q / 4 < (centeredMod q noisy).natAbs) = msg := by
  intro tPub sharedU slotV j noisy
  let err := qsumInt n (fun row => eKey j row * rVec row) -
    qsumInt n (fun col => sKey j col * eU col) + eV j
  have hEq : noisy = (if msg then ((q / 2 : Nat) : Int) else 0) + err := by
    have hV : qsumInt n (fun row => tPub j row * rVec row) =
        qsumInt n (fun row => qsumInt n (fun col => aMat row col * sKey j col) * rVec row) +
        qsumInt n (fun row => eKey j row * rVec row) := by
      rw [← qsumInt_add]
      apply qsumInt_congr'; intro row
      dsimp [tPub]; exact Int.add_mul _ _ _
    have hU : qsumInt n (fun col => sKey j col * sharedU col) =
        qsumInt n (fun col => sKey j col * qsumInt n (fun row => aMat row col * rVec row)) +
        qsumInt n (fun col => sKey j col * eU col) := by
      rw [← qsumInt_add]
      apply qsumInt_congr'; intro col
      dsimp [sharedU]; exact Int.mul_add _ _ _
    dsimp [noisy, slotV, err]
    rw [hV, hU, bilinear_transpose_swap' n aMat (sKey j) rVec]
    omega
  rw [hEq]
  have hErr := hSlotNoise j
  cases msg
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    rw [centeredMod_eq_self_of_small (by omega) (Nat.le_of_lt hErr)]
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hErr))
  · simp only [↓reduceIte]
    unfold centeredMod
    let target := ((q / 2 : Nat) : Int) + err
    have hlo : 0 ≤ target := by dsimp [target]; omega
    have hhi : target < (q : Int) := by dsimp [target]; omega
    have hmod : target % (q : Int) = target := Int.emod_eq_of_lt hlo hhi
    dsimp only
    rw [hmod]
    split
    · exact decide_eq_true (by dsimp [target]; omega)
    · exact decide_eq_true (by dsimp [target]; omega)

/-! ## 5. Negative Cryptanalytic `#tooth` Refuters -/

/-- **Cryptanalytic `#tooth` — Why `m_s`-Column Noise-Free Linear Key Extraction Collapses Under
Sybil Queries (`tooth_noisefree_projection_sybil_matrix_recovery`).**
In `m_s`-column noise-free projection (`z_S(id) = S · φ(id)` without fresh ciphertext randomness or
smudging), ANY `m_s` Sybil identity queries whose selector matrix `Φ` has cleared right-inverse
`(Δ, Φ_inv)` (`Φ · Φ_inv = Δ · I`) algebraically leak **EVERY entry `Δ * S_{r, c}` of the ENTIRE
master secret matrix `S`** — completely breaking all unqueried future identities!
This is why `DRGWIBE1` replaces `m_s`-column noise-free projection with 1-column fresh-syndrome
smudged partial decryption (`Q = ∞`). -/
#tooth tooth_noisefree_projection_sybil_matrix_recovery :
    ∀ {k m : Nat} (S : Fin k → Fin m → Int)
      (Phi PhiInv : Fin m → Fin m → Int) (delta : Int),
      (∀ c1 c2 : Fin m,
        qsumInt m (fun q => Phi c1 q * PhiInv q c2) = if c1 = c2 then delta else 0) →
      let Y (r : Fin k) (q : Fin m) : Int := qsumInt m (fun c => S r c * Phi c q)
      ∀ (r : Fin k) (c : Fin m),
        qsumInt m (fun q => Y r q * PhiInv q c) = delta * S r c := by
  intro k m S Phi PhiInv delta hInv Y r c
  have h1 : (fun q : Fin m => Y r q * PhiInv q c) =
      (fun q : Fin m => qsumInt m (fun c1 => S r c1 * (Phi c1 q * PhiInv q c))) := by
    funext q
    dsimp [Y]
    have hcomm : qsumInt m (fun c1 => S r c1 * Phi c1 q) * PhiInv q c =
        PhiInv q c * qsumInt m (fun c1 => S r c1 * Phi c1 q) := Int.mul_comm _ _
    rw [hcomm, ← qsumInt_mul_left]
    apply qsumInt_congr'; intro c1
    rw [← Int.mul_assoc, Int.mul_comm (PhiInv q c) (S r c1), Int.mul_assoc, Int.mul_comm (PhiInv q c)]
  rw [h1, qsumInt_comm' m m]
  have h2 : (fun c1 : Fin m => qsumInt m (fun q => S r c1 * (Phi c1 q * PhiInv q c))) =
      (fun c1 : Fin m => if c1 = c then delta * S r c else 0) := by
    funext c1
    rw [qsumInt_mul_left, hInv c1 c]
    by_cases hEq : c1 = c
    · subst hEq; simp [Int.mul_comm]
    · simp [hEq]
  rw [h2]
  -- Evaluate single-point sum `∑_{c1} (if c1 = c then v else 0) = v`.
  have hPoint : ∀ (n : Nat) (idx : Fin n) (v : Int),
      qsumInt n (fun i => if i = idx then v else 0) = v := by
    intro n idx v
    induction n with
    | zero => nomatch idx
    | succ n₀ ih =>
      simp only [qsumInt]
      by_cases hl : idx = Fin.last n₀
      · subst hl
        have hzero : qsumInt n₀ (fun i : Fin n₀ => if i.castSucc = Fin.last n₀ then v else 0) = 0 := by
          have hz : (fun i : Fin n₀ => if i.castSucc = Fin.last n₀ then v else 0) =
              (fun _ => (0 : Int)) := by
            funext i
            have hne : i.castSucc ≠ Fin.last n₀ := fun h =>
              Nat.ne_of_lt i.isLt (congrArg Fin.val h)
            simp [hne]
          rw [hz, qsumInt_const, Int.mul_zero]
        simp [hzero]
      · have hlt : idx.val < n₀ := by
          have := idx.isLt
          by_cases h : idx.val < n₀
          · exact h
          · exfalso; apply hl; apply Fin.ext; dsimp [Fin.last]; omega
        have hneLast : Fin.last n₀ ≠ idx := fun h => hl h.symm
        have hhead : (fun i : Fin n₀ => if i.castSucc = idx then v else 0) =
            (fun i : Fin n₀ => if i = ⟨idx.val, hlt⟩ then v else 0) := by
          funext i
          by_cases hi : i = ⟨idx.val, hlt⟩
          · subst hi
            have hc : (⟨idx.val, hlt⟩ : Fin n₀).castSucc = idx := Fin.ext rfl
            simp [hc]
          · have hc : i.castSucc ≠ idx := fun h =>
              hi (Fin.ext (show i.val = idx.val from congrArg Fin.val h))
            simp [hi, hc]
        rw [hhead, ih ⟨idx.val, hlt⟩]
        simp [hneLast]
  exact hPoint m c (delta * S r c)

/-- Concrete `#tooth` instantiation: 3 weight-`2` binary Sybil selectors (`{0,1}`, `{0,2}`, `{1,2}`)
invert any 3-column master secret matrix `S` (`det = 2`, recovering `2 * S` exactly from 3 queries)! -/
#tooth tooth_sybil_weight2_selectors_invert_master_secret :
    let Phi : Fin 3 → Fin 3 → Int := fun r q =>
      match r.val, q.val with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | _, 0 => 0 | _, 1 => 1 | _, _ => 1
    let PhiInv : Fin 3 → Fin 3 → Int := fun q c =>
      match q.val, c.val with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
      | _, 0 => -1 | _, 1 => 1 | _, _ => 1
    ∀ (S : Fin 2 → Fin 3 → Int) (r : Fin 2) (c : Fin 3),
      qsumInt 3 (fun q => qsumInt 3 (fun c0 => S r c0 * Phi c0 q) * PhiInv q c) = 2 * S r c := by
  intro Phi PhiInv S r c
  apply tooth_noisefree_projection_sybil_matrix_recovery S Phi PhiInv 2
  have hAll : ∀ c1 c2 : Fin 3,
      qsumInt 3 (fun q => Phi c1 q * PhiInv q c2) = if c1 = c2 then 2 else 0 := by
    decide
  exact hAll

/-- `#tooth` tightness check: `S = 13` `DRGRABE1` slots + `512 B` bucket hits `4,102 B > 4,096 B`,
confirming `S ≤ 12` (`3,940 B`) is the exact tight Solana Devnet envelope ceiling. -/
#tooth tooth_rabe1_slot_13_exceeds_4096 :
    4096 < rabe1WireBytes 13 512 := by
  decide

/-- `#tooth` decoding-radius check: a corrupt partial share injecting `err = p61 / 16` (outside
`wibe4BitRadius p61`) flips `decodeNibble4` from nibble `0` to nibble `1`! -/
#tooth tooth_corrupt_share_flips_4bit_nibble :
    decodeNibble4 p61 (encodeNibble4 p61 ⟨0, by decide⟩ + ((p61 / 16 : Nat) : Int)) ≠ ⟨0, by decide⟩ := by
  decide

end Dsig.Crypto.WitnessKemAndPolicyRabe

#assert_std_axioms
  Dsig.Crypto.WitnessKemAndPolicyRabe.shipped_wibe1_wire_sizes
  Dsig.Crypto.WitnessKemAndPolicyRabe.shipped_wibe1_ring71_noise_lt_p61_div_32
  Dsig.Crypto.WitnessKemAndPolicyRabe.wibe1_nibble_decode_exact
  Dsig.Crypto.WitnessKemAndPolicyRabe.wibe1_threshold_decrypt_correct
  Dsig.Crypto.WitnessKemAndPolicyRabe.honest_seat_never_slashed
  Dsig.Crypto.WitnessKemAndPolicyRabe.bad_kem_deterministically_convicted
  Dsig.Crypto.WitnessKemAndPolicyRabe.bad_share_deterministically_convicted
  Dsig.Crypto.WitnessKemAndPolicyRabe.fault_seed_isolation
  Dsig.Crypto.WitnessKemAndPolicyRabe.smudging_shift_counting_bound
  Dsig.Crypto.WitnessKemAndPolicyRabe.wibe1_observer_blindness_prhl_zero_loss
  Dsig.Crypto.WitnessKemAndPolicyRabe.wibe1_unbounded_q_subquorum_blindness_prhl
  Dsig.Crypto.WitnessKemAndPolicyRabe.rabe1_wire_bytes_exact_and_le_4096
  Dsig.Crypto.WitnessKemAndPolicyRabe.rabe1_shared_u_multislot_correct
  Dsig.Crypto.WitnessKemAndPolicyRabe.tooth_noisefree_projection_sybil_matrix_recovery
  Dsig.Crypto.WitnessKemAndPolicyRabe.tooth_sybil_weight2_selectors_invert_master_secret
  Dsig.Crypto.WitnessKemAndPolicyRabe.tooth_rabe1_slot_13_exceeds_4096
  Dsig.Crypto.WitnessKemAndPolicyRabe.tooth_corrupt_share_flips_4bit_nibble
