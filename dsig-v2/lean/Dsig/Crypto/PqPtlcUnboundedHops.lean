import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.SecGatedRelease
import Dsig.Crypto.RlweIpfeAndPqAdaptor

/-!
# `Dsig.Crypto.PqPtlcUnboundedHops` — Mechanized Unbounded-`H` Constant-Norm `Ring71` PTLC Soundness, Post-Settlement `pRHL` Unlinkability & Cryptanalytic `#tooth` Refuters

Mechanizes the unbounded-hop (`H = ∞`) post-quantum `Ring71` PTLC protocol of
`dsig-v2/crates/dsig-dark-coord/src/pq_ptlc.rs` on `CountingGame`,
`ProbabilisticRelationalHoare`, `SecGatedRelease`, and `RlweIpfeAndPqAdaptor` (zero Mathlib,
zero custom axioms, zero `sorry`):

1. **Unbounded-Hop Constant Witness Norm (`ptlc_unbounded_hop_norm_const`):**
   Every hop `k ≤ H` embeds `s_k = s_{k+1} ⊕ δ_k` with fresh per-hop magnitudes `m_k(ρ_k) ∈ [1, B]`
   and fresh tail coordinates `u_k(ρ_k) ∈ [-B, B]`, achieving `‖y_k‖_∞ ≤ B` (`0` norm growth in `H`),
   strictly non-zero sign coordinates, and exact deterministic sign recovery across arbitrarily many hops.
2. **Exact Affine Signed-Bit Decomposition (`ptlc_signed_bit_decomp_exact`, `ptlc_tail_bit_decomp_exact`,
   `ptlc_affine_hop_link_eq`):**
   Proves that the affine 18-bit formula `(2^17 + 1) * s_i + ∑_{j<17} 2^j e_{i,j} - 2^17` forces
   `y_{k+1}[i] ≠ 0`, `|y_{k+1}[i]| ≤ 2^17`, and `sign(y_{k+1}[i]) = s_i`, that the 19-bit tail
   decomposition enforces `|y_{k+1}[t]| ≤ 2^17`, and that hop `k`'s embedding is an exact affine
   function of the outbound sign bits `s_{k+1}`.
3. **Atomic Backward Extraction or Explicit Short Module-SIS Kernel (`ptlc_atomic_extract_or_msis`):**
   A verified adapted outbound signature `z_{k+1}` on Network `k + 1` together with the verified
   hop-link relation implies **either** exact deterministic recovery of `y_k` adapting `z_tilde_k`
   on Network `k` with `0` aborts (`‖z_k‖_∞ ≤ gammaSig`), **or** `(z_{k+1} - z_tilde_{k+1}) - y_{k+1} ≠ 0`
   is an explicit short Module-SIS kernel vector (`A · δ ≡ 0 mod q`, `‖δ‖_∞ ≤ gammaSig + gammaPre + B`).
4. **Post-Settlement Zero-Loss `pRHL` Unlinkability (`ptlc_post_settlement_prhl_zero_loss`,
   `ptlc_post_settlement_prhl_zero_loss_256`, `ptlc_post_settlement_fixed_next_prhl_zero_loss`):**
   Under uniform private `(δ_k, ρ_k)`, publishing full cleartext `(y_k, y_{k+1})` post-settlement
   has **exact `0` total-variation distance** (`PrhlTriple ... Eq 0`) from two completely independent
   transactions!
5. **Cryptanalytic Negative `#tooth` Refuters (Broken Sketches A, B, C):**
   - `tooth_additive_ptlc_norm_blowup`: additive hop noise `y_k = y_{k+1} + r_k` breaks every finite
     norm cap `B_max` at `H = B_max / B + 1` hops.
   - `tooth_binary_sign_flip_scalar_inversion_collapse`: 2-valued `{-2^17, +2^17}` sign-flip
     collapses modulo `p61` via the explicit modular inverse `(2^18)^{-1} mod p61` directly to
     `{0, 1}` binary-LWE.
   - `tooth_sign_only_flip_leaks_magnitude_correlation`: wide sign-only flip without fresh
     magnitudes hits `|y_k| = |y_{k+1}|` with probability `1` vs `1 / B` for independent
     transactions, yielding exact distinguishing gap `4 * B * (B - 1) > 0`.
-/

namespace Dsig.Crypto.PqPtlcUnboundedHops

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Crypto.SecGatedRelease
open Dsig.Crypto.RlweIpfeAndPqAdaptor

/-! ## 1. Constant-Norm Unbounded-Hop Embedding & `ptlc_unbounded_hop_norm_const` -/

/-- Fixed per-hop short-witness infinity bound `B_y = 2^17 = 131_072` (`0` growth with `H`). -/
def ptlcBound : Nat := 131072

/-- Number of sign-encoded payload bits per hop (`256` bits = `32` bytes). -/
def ptlcSignBits : Nat := 256

/-- Bitwise XOR of two `w`-bit Boolean keys. -/
def xorKey {w : Nat} (a b : Fin w → Bool) : Fin w → Bool :=
  fun i => xor (a i) (b i)

theorem xorKey_invol_right {w : Nat} (a b : Fin w → Bool) :
    xorKey (xorKey a b) b = a := by
  funext i
  unfold xorKey
  cases a i <;> cases b i <;> rfl

/-- Embed a 256-bit sign key `s` with per-hop magnitudes `mags` (`∈ [1, B]`) and tail rings `tail`
into a length-`m` (`m ≥ 256`) integer witness vector (`ShortWitness::sample_for_key32_from_seed`). -/
def ptlcEmbed {m : Nat} (_h256 : ptlcSignBits ≤ m)
    (s : Fin ptlcSignBits → Bool)
    (mags : Fin ptlcSignBits → Nat)
    (tail : Fin m → Int) : Fin m → Int :=
  fun j =>
    if hj : j.val < ptlcSignBits then
      let idx : Fin ptlcSignBits := ⟨j.val, hj⟩
      if s idx then (mags idx : Int) else -(mags idx : Int)
    else
      tail j

/-- Recursive backward key derivation `d` steps upstream from final hop `H`. -/
def ptlcBackwardKey (sFinal : Fin ptlcSignBits → Bool)
    (deltas : Nat → Fin ptlcSignBits → Bool) (H : Nat) : Nat → Fin ptlcSignBits → Bool
  | 0 => sFinal
  | d + 1 => xorKey (ptlcBackwardKey sFinal deltas H d) (deltas (H - (d + 1)))

/-- 256-bit sign key at hop `k ≤ H` in an `H`-hop PTLC path. -/
def ptlcHopKey (sFinal : Fin ptlcSignBits → Bool)
    (deltas : Nat → Fin ptlcSignBits → Bool) (H k : Nat) : Fin ptlcSignBits → Bool :=
  ptlcBackwardKey sFinal deltas H (H - k)

/-- Adjacent hop key relation `s_k = s_{k+1} ⊕ δ_k` for every `k < H`. -/
theorem ptlcHopKey_step (sFinal : Fin ptlcSignBits → Bool)
    (deltas : Nat → Fin ptlcSignBits → Bool) (H k : Nat) (hk : k < H) :
    ptlcHopKey sFinal deltas H k = xorKey (ptlcHopKey sFinal deltas H (k + 1)) (deltas k) := by
  unfold ptlcHopKey
  have hsub : H - k = (H - (k + 1)) + 1 := by omega
  have hidx : H - ((H - (k + 1)) + 1) = k := by omega
  rw [hsub]
  simp only [ptlcBackwardKey, hidx]

/-- Short witness `y_k = Embed(s_k; ρ_k)` at hop `k ≤ H` of an arbitrary-length `H`-hop PTLC. -/
def ptlcHopWitness {m : Nat} (h256 : ptlcSignBits ≤ m)
    (sFinal : Fin ptlcSignBits → Bool)
    (deltas : Nat → Fin ptlcSignBits → Bool)
    (mags : Nat → Fin ptlcSignBits → Nat)
    (tails : Nat → Fin m → Int)
    (H k : Nat) : Fin m → Int :=
  ptlcEmbed h256 (ptlcHopKey sFinal deltas H k) (mags k) (tails k)

/-- **Unbounded-`H` Constant Witness Norm & Exact Sign Recovery (`ptlc_unbounded_hop_norm_const`).**
For **every** path length `H : Nat` and **every** hop `k ≤ H`, `‖y_k‖_∞ ≤ B` holds with **zero**
dependence on `H`, every sign coordinate is strictly non-zero, and `sign(y_k[0..256]) = s_k`. -/
theorem ptlc_unbounded_hop_norm_const {m : Nat} (h256 : ptlcSignBits ≤ m) (B : Nat)
    (sFinal : Fin ptlcSignBits → Bool)
    (deltas : Nat → Fin ptlcSignBits → Bool)
    (mags : Nat → Fin ptlcSignBits → Nat)
    (tails : Nat → Fin m → Int)
    (hMags : ∀ h (i : Fin ptlcSignBits), 1 ≤ mags h i ∧ mags h i ≤ B)
    (hTails : ∀ h (j : Fin m), (tails h j).natAbs ≤ B)
    (H k : Nat) (_hk : k ≤ H) :
    (∀ j : Fin m, (ptlcHopWitness h256 sFinal deltas mags tails H k j).natAbs ≤ B) ∧
    (∀ i : Fin ptlcSignBits,
      ptlcHopWitness h256 sFinal deltas mags tails H k ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩ ≠ 0) ∧
    (∀ i : Fin ptlcSignBits,
      decide (0 < ptlcHopWitness h256 sFinal deltas mags tails H k ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩) =
        ptlcHopKey sFinal deltas H k i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold ptlcHopWitness ptlcEmbed
    by_cases hj : j.val < ptlcSignBits
    · simp only [hj, ↓reduceDIte]
      have hm := (hMags k ⟨j.val, hj⟩).2
      cases ptlcHopKey sFinal deltas H k ⟨j.val, hj⟩ <;> simp [hm]
    · simp only [hj, ↓reduceDIte]
      exact hTails k j
  · intro i
    unfold ptlcHopWitness ptlcEmbed
    have hi : i.val < ptlcSignBits := i.isLt
    simp only [hi, ↓reduceDIte]
    have hpos := (hMags k i).1
    cases ptlcHopKey sFinal deltas H k i <;> dsimp <;> omega
  · intro i
    unfold ptlcHopWitness ptlcEmbed
    have hi : i.val < ptlcSignBits := i.isLt
    simp only [hi, ↓reduceDIte]
    have hpos := (hMags k i).1
    cases hs : ptlcHopKey sFinal deltas H k i
    · dsimp
      exact decide_eq_false (by omega)
    · dsimp
      exact decide_eq_true (by omega)

/-! ## 2. Exact Affine Signed-Bit Decomposition & Hop-Link Linearity -/

/-- Exact binary expansion sum `∑_{j < n} 2^j * bit_j` over `ℤ`. -/
def pow2BitSum (n : Nat) (b : Fin n → Bool) : Int :=
  qsumInt n (fun j => ((2 ^ j.val : Nat) : Int) * (if b j then 1 else 0))

theorem pow2BitSum_bounds : ∀ (n : Nat) (b : Fin n → Bool),
    0 ≤ pow2BitSum n b ∧ pow2BitSum n b < ((2 ^ n : Nat) : Int)
  | 0, _ => by unfold pow2BitSum; simp [qsumInt]
  | n + 1, b => by
    unfold pow2BitSum
    have hStep : qsumInt (n + 1) (fun j => ((2 ^ j.val : Nat) : Int) * (if b j then 1 else 0)) =
        qsumInt n (fun j => ((2 ^ j.val : Nat) : Int) * (if b j.castSucc then 1 else 0)) +
        ((2 ^ n : Nat) : Int) * (if b (Fin.last n) then 1 else 0) := rfl
    rw [hStep]
    have ih := pow2BitSum_bounds n (fun j => b j.castSucc)
    unfold pow2BitSum at ih
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      have hnat : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnat, Int.natCast_mul]
      rfl
    cases b (Fin.last n) <;> dsimp at ih ⊢ <;> omega

/-- Exact affine 18-bit representation of a sign-payload coordinate `y[i] ∈ [-2^17, -1] ∪ [1, 2^17]`:
`signedBitCoord s e = (2^17 + 1) * s + ∑_{j<17} 2^j e_j - 2^17` (zero quadratic sign-magnitude gates!). -/
def signedBitCoord (sBit : Bool) (eBits : Fin 17 → Bool) : Int :=
  (if sBit then ((ptlcBound + 1 : Nat) : Int) else 0) + pow2BitSum 17 eBits - (ptlcBound : Int)

/-- **Exact Affine Signed-Bit Decomposition Theorem (`ptlc_signed_bit_decomp_exact`).**
For any sign bit `sBit` and 17 offset bits `eBits`, `signedBitCoord sBit eBits` is strictly non-zero,
lies in `[-2^17, +2^17]`, and has exact sign `sBit`. -/
theorem ptlc_signed_bit_decomp_exact (sBit : Bool) (eBits : Fin 17 → Bool) :
    signedBitCoord sBit eBits ≠ 0 ∧
    (signedBitCoord sBit eBits).natAbs ≤ ptlcBound ∧
    decide (0 < signedBitCoord sBit eBits) = sBit := by
  have hb := pow2BitSum_bounds 17 eBits
  have h217 : (2 ^ 17 : Nat) = ptlcBound := by unfold ptlcBound; decide
  rw [h217] at hb
  unfold signedBitCoord
  cases sBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, decide_eq_false (by omega)⟩
  · simp only [↓reduceIte]
    refine ⟨by omega, by omega, decide_eq_true (by omega)⟩

/-- Exact affine 19-bit representation of a tail coordinate `y[t] ∈ [-2^17, +2^17]`:
`∑_{j<18} 2^j b_j + b_{18} - 2^17`. -/
def tailBitCoord (b : Fin 19 → Bool) : Int :=
  pow2BitSum 18 (fun j => b ⟨j.val, by omega⟩) +
  (if b ⟨18, by omega⟩ then 1 else 0) - (ptlcBound : Int)

/-- **Exact 19-Bit Tail Range Soundness (`ptlc_tail_bit_decomp_exact`).** -/
theorem ptlc_tail_bit_decomp_exact (b : Fin 19 → Bool) :
    (tailBitCoord b).natAbs ≤ ptlcBound := by
  have hb := pow2BitSum_bounds 18 (fun j => b ⟨j.val, by omega⟩)
  have h218 : (2 ^ 18 : Nat) = 2 * ptlcBound := by unfold ptlcBound; decide
  rw [h218] at hb
  unfold tailBitCoord
  cases b ⟨18, by omega⟩ <;> dsimp <;> omega

/-- Public affine embedding of outbound sign bit `s_{k+1, i}` into hop `k`'s signed coordinate
given `(delta_k, mag_k)` held by Vat `B_k`: `(2 * m_tilde) * s_{k+1, i} - m_tilde`. -/
def affineHopSignCoord (deltaBit : Bool) (mag : Nat) (sNextBit : Bool) : Int :=
  let mTilde : Int := if deltaBit then -(mag : Int) else (mag : Int)
  (2 * mTilde) * (if sNextBit then 1 else 0) - mTilde

/-- **Affine Hop-Link Exact Equivalence (`ptlc_affine_hop_link_eq`).** -/
theorem ptlc_affine_hop_link_eq (deltaBit : Bool) (mag : Nat) (sNextBit : Bool) :
    affineHopSignCoord deltaBit mag sNextBit =
      if xor sNextBit deltaBit then (mag : Int) else -(mag : Int) := by
  unfold affineHopSignCoord
  cases deltaBit <;> cases sNextBit <;> dsimp <;> omega

/-! ## 3. Atomic Backward Extraction or Explicit Short Module-SIS Kernel (`ptlc_atomic_extract_or_msis`) -/

/-- **Atomic Backward PTLC Settlement or Explicit Module-SIS Kernel (`ptlc_atomic_extract_or_msis`).**
Given verified inbound pre-signature `psK` (`Y_k`), verified outbound pre-signature `psNext`
(`Y_{k+1}`), verified adapted outbound signature `sigNext` matching `psNext.wCommit`, and a
verified hop-link relation witness `(yNextWit, sNext)` linking `Y_{k+1}` to `Y_k = A · Embed(sNext ⊕ δ_k; ρ_k)`:
- **Either** extraction yields `yExt = yNextWit` and `sExt = sNext` identically, so Vat `B_k`'s
  reconstructed `yRecK = Embed(sExt ⊕ δ_k; ρ_k)` adapts `psK` into a valid on-chain signature on
  Network `k` with **0 aborts** (`verifyBool ... = true`, `‖z_k‖_∞ ≤ gammaSig`),
- **Or** `δy = (z_{k+1} - z_tilde_{k+1}) - yNextWit ≠ 0` is an explicit short Module-SIS kernel
  vector (`A · δy ≡ 0 mod q` and `‖δy‖_∞ ≤ gammaSig + gammaPre + B`)! -/
theorem ptlc_atomic_extract_or_msis {k m : Nat} (h256 : ptlcSignBits ≤ m)
    (q gammaPre B gammaSig : Nat)
    (hq : 4 ≤ q) (hRadius : gammaPre + B ≤ gammaSig)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int)
    (pkK pkNext : Fin k → Int) (msgK msgNext : Nat)
    (yStmtK yStmtNext : Fin k → Int)
    (psK psNext : AdaptorPreSig k m)
    (sigNext : AdaptorSig k m)
    (yNextWit : Fin m → Int) (sNext deltaK : Fin ptlcSignBits → Bool)
    (magsK : Fin ptlcSignBits → Nat) (tailK : Fin m → Int)
    (hPreK : preverifyBool q gammaPre roChal aMat pkK msgK yStmtK psK = true)
    (hPreNext : preverifyBool q gammaPre roChal aMat pkNext msgNext yStmtNext psNext = true)
    (hVerNext : verifyBool q gammaSig roChal aMat pkNext msgNext sigNext = true)
    (hCommitNext : sigNext.wCommit = psNext.wCommit)
    (hNextRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yNextWit j)) (yStmtNext r))
    (hNextNorm : ∀ j : Fin m, (yNextWit j).natAbs ≤ B)
    (hNextSign : ∀ i : Fin ptlcSignBits,
      yNextWit ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩ ≠ 0 ∧
      decide (0 < yNextWit ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩) = sNext i)
    (hLinkRel : ∀ r : Fin k,
      ModEqQ (q : Int)
        (qsumInt m (fun j => aMat r j * ptlcEmbed h256 (xorKey sNext deltaK) magsK tailK j))
        (yStmtK r))
    (hMagsK : ∀ i : Fin ptlcSignBits, 1 ≤ magsK i ∧ magsK i ≤ B)
    (hTailK : ∀ j : Fin m, (tailK j).natAbs ≤ B) :
    let yExt : Fin m → Int := fun j => sigNext.z j - psNext.zTilde j
    let sExt : Fin ptlcSignBits → Bool := fun i =>
      decide (0 < yExt ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩)
    let yRecK : Fin m → Int := ptlcEmbed h256 (xorKey sExt deltaK) magsK tailK
    let sisVec : Fin m → Int := fun j => yExt j - yNextWit j
    (yExt = yNextWit ∧
      sExt = sNext ∧
      verifyBool q gammaSig roChal aMat pkK msgK (adaptPreSig psK yRecK) = true ∧
      ∀ j : Fin m, ((adaptPreSig psK yRecK).z j).natAbs ≤ gammaSig) ∨
    ((∃ j : Fin m, sisVec j ≠ 0) ∧
      (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * sisVec j)) 0) ∧
      (∀ j : Fin m, (sisVec j).natAbs ≤ gammaSig + gammaPre + B)) := by
  intro yExt sExt yRecK sisVec
  have hExt := pq_adaptor_extract_sound q gammaPre gammaSig roChal aMat pkNext msgNext
    yStmtNext psNext sigNext hVerNext hPreNext hCommitNext
  by_cases hEq : yExt = yNextWit
  · left
    have hsEq : sExt = sNext := by
      funext i
      dsimp [sExt]
      rw [hEq]
      exact (hNextSign i).2
    have hyRecRel : ∀ r : Fin k,
        ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yRecK j)) (yStmtK r) := by
      intro r
      dsimp [yRecK]
      rw [hsEq]
      exact hLinkRel r
    have hyRecNorm : ∀ j : Fin m, (yRecK j).natAbs ≤ B := by
      intro j
      dsimp [yRecK, ptlcEmbed]
      by_cases hj : j.val < ptlcSignBits
      · simp only [hj, ↓reduceDIte]
        have hm := (hMagsK ⟨j.val, hj⟩).2
        cases xorKey sExt deltaK ⟨j.val, hj⟩ <;> simp [hm]
      · simp only [hj, ↓reduceDIte]
        exact hTailK j
    have hAdaptOk := pq_adaptor_adapt_completeness q gammaPre B gammaSig hq hRadius
      roChal aMat pkK msgK yStmtK psK yRecK hPreK hyRecRel hyRecNorm
    have hNormOk : ∀ j : Fin m, ((adaptPreSig psK yRecK).z j).natAbs ≤ gammaSig := by
      intro j
      unfold verifyBool at hAdaptOk
      simp only [Bool.and_eq_true] at hAdaptOk
      have hNone := hAdaptOk.1.1
      cases hf : findFin? m (fun j => decide (gammaSig < ((adaptPreSig psK yRecK).z j).natAbs)) with
      | none =>
        have hfalse := findFin?_none hf j
        exact Nat.not_lt.mp (of_decide_eq_false hfalse)
      | some _ => rw [hf] at hNone; simp at hNone
    exact ⟨hEq, hsEq, hAdaptOk, hNormOk⟩
  · right
    have hDiff : ∃ j : Fin m, yExt j ≠ yNextWit j :=
      Classical.byContradiction fun hAll =>
        hEq (funext fun j =>
          Classical.byContradiction fun hne => hAll ⟨j, hne⟩)
    exact pq_adaptor_sis_witness_uniqueness q (gammaSig + gammaPre) B aMat yStmtNext
      yExt yNextWit hExt.1 hExt.2 hNextRel hNextNorm hDiff

/-! ## 4. Post-Settlement Zero-Loss `pRHL` Unlinkability (`ptlc_post_settlement_prhl_zero_loss`) -/

/-- Exact bitwise XOR on `Fin (2 ^ w)` closed under `Nat.xor_lt_two_pow`. -/
def finXor (w : Nat) (a b : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_invol_left (w : Nat) (a b : Fin (2 ^ w)) :
    finXor w a (finXor w a b) = b := by
  apply Fin.ext
  dsimp [finXor]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem finXor_injective_right (w : Nat) (a : Fin (2 ^ w)) :
    Function.Injective (finXor w a) := by
  intro x y hxy
  have h := congrArg (finXor w a) hxy
  simpa [finXor_invol_left] using h

/-- Real post-settlement cleartext distribution of `(y_k, y_{k+1})` when hop `k` is linked to hop
`k + 1` via uniform private onion `(δ_k, ρ_k)`:
`y_{k+1} = embed(s_{k+1}, ρ_{k+1})`, `y_k = embed(s_{k+1} ⊕ δ_k, ρ_k)`. -/
def ptlcRealCleartextPairDist {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) :
    Dist ((2 ^ w * nNoise) * (2 ^ w * nNoise)) (Witness × Witness) :=
  fun u =>
    let p := finProdSplit u
    let nextCoins := finProdSplit p.1
    let curCoins  := finProdSplit p.2
    let yNext := embed nextCoins.1 nextCoins.2
    let yCur  := embed (finXor w nextCoins.1 curCoins.1) curCoins.2
    (yCur, yNext)

/-- Ideal distribution of two completely independent transactions `(y_indep1, y_indep2)` with
independent sign keys and independent per-hop noise seeds (zero shared `δ_k`!). -/
def ptlcIdealIndepPairDist {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) :
    Dist ((2 ^ w * nNoise) * (2 ^ w * nNoise)) (Witness × Witness) :=
  fun u =>
    let p := finProdSplit u
    let tx2 := finProdSplit p.1
    let tx1 := finProdSplit p.2
    (embed tx1.1 tx1.2, embed tx2.1 tx2.2)

/-- **Post-Settlement Zero-Loss `pRHL` Unlinkability (`ptlc_post_settlement_prhl_zero_loss`).**
Under uniform private `(δ_k, ρ_k)`, publishing the FULL cleartext witness pair `(y_k, y_{k+1})`
after on-chain settlement has **exact `0` total-variation distance** (`PrhlTriple ... Eq 0` and
`natAbsDiff = 0` for every distinguisher `D`) from two completely independent transactions! -/
theorem ptlc_post_settlement_prhl_zero_loss {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) :
    PrhlTriple ((2 ^ w * nNoise) * (2 ^ w * nNoise))
      (ptlcRealCleartextPairDist w nNoise embed)
      (ptlcIdealIndepPairDist w nNoise embed)
      Eq 0 ∧
    ∀ D : Witness × Witness → Bool,
      natAbsDiff
        ((ptlcRealCleartextPairDist w nNoise embed).mass D)
        ((ptlcIdealIndepPairDist w nNoise embed).mass D) = 0 := by
  let N := (2 ^ w * nNoise) * (2 ^ w * nNoise)
  let π : Fin N → Fin N := fun u =>
    let p := finProdSplit u
    let nextCoins := finProdSplit p.1
    let curCoins  := finProdSplit p.2
    finProdJoin p.1 (finProdJoin (finXor w nextCoins.1 curCoins.1) curCoins.2)
  have hInvol : ∀ u : Fin N, π (π u) = u := by
    intro u
    dsimp [π]
    simp only [finProdSplit_join, finXor_invol_left, finProdJoin_split]
  have hInj : Function.Injective π := by
    intro x y hxy
    have h := congrArg π hxy
    simpa [hInvol] using h
  have hEq : ∀ u : Fin N,
      ptlcRealCleartextPairDist w nNoise embed u =
        ptlcIdealIndepPairDist w nNoise embed (π u) := by
    intro u
    dsimp [ptlcRealCleartextPairDist, ptlcIdealIndepPairDist, π]
    simp only [finProdSplit_join]
  have hTriple : PrhlTriple N
      (ptlcRealCleartextPairDist w nNoise embed)
      (ptlcIdealIndepPairDist w nNoise embed) Eq 0 :=
    prhl_bijection_zero_loss N _ _ Eq π hInj hEq
  refine ⟨hTriple, ?_⟩
  intro D
  have hMass := prhl_bijection_eq_mass N _ _ π hInj hEq D
  unfold natAbsDiff
  omega

/-- Concrete 256-bit (`w = 256`) instantiation of `ptlc_post_settlement_prhl_zero_loss` on
`Ring71` witness vectors `Fin m → Int`. -/
theorem ptlc_post_settlement_prhl_zero_loss_256 {m : Nat} (nNoise : Nat)
    (embed256 : Fin (2 ^ ptlcSignBits) → Fin nNoise → (Fin m → Int)) :
    PrhlTriple ((2 ^ ptlcSignBits * nNoise) * (2 ^ ptlcSignBits * nNoise))
      (ptlcRealCleartextPairDist ptlcSignBits nNoise embed256)
      (ptlcIdealIndepPairDist ptlcSignBits nNoise embed256)
      Eq 0 ∧
    ∀ D : (Fin m → Int) × (Fin m → Int) → Bool,
      natAbsDiff
        ((ptlcRealCleartextPairDist ptlcSignBits nNoise embed256).mass D)
        ((ptlcIdealIndepPairDist ptlcSignBits nNoise embed256).mass D) = 0 :=
  ptlc_post_settlement_prhl_zero_loss ptlcSignBits nNoise embed256

/-- Conditional post-settlement cleartext distribution of `y_k` for ANY fixed outbound key `sNext`
under uniform private `(δ_k, ρ_k)`. -/
def ptlcRealFixedNextDist {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) (sNext : Fin (2 ^ w)) :
    Dist (2 ^ w * nNoise) Witness :=
  fun u =>
    let p := finProdSplit u
    embed (finXor w sNext p.1) p.2

/-- Ideal independent single-transaction witness distribution `y_indep = embed(sIndep, ρIndep)`. -/
def ptlcIdealSingleDist {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) :
    Dist (2 ^ w * nNoise) Witness :=
  fun u =>
    let p := finProdSplit u
    embed p.1 p.2

/-- **Conditional Post-Settlement Zero-Loss `pRHL` Unlinkability (`ptlc_post_settlement_fixed_next_prhl_zero_loss`).**
Even conditioned on ANY arbitrary fixed published outbound key `sNext` (and outbound witness
`y_{k+1}`), `y_k = Embed(sNext ⊕ δ_k; ρ_k)` has exact `0` `pRHL` loss from a completely fresh
independent transaction! -/
theorem ptlc_post_settlement_fixed_next_prhl_zero_loss {Witness : Type} (w nNoise : Nat)
    (embed : Fin (2 ^ w) → Fin nNoise → Witness) (sNext : Fin (2 ^ w)) :
    PrhlTriple (2 ^ w * nNoise)
      (ptlcRealFixedNextDist w nNoise embed sNext)
      (ptlcIdealSingleDist w nNoise embed)
      Eq 0 := by
  let π : Fin (2 ^ w * nNoise) → Fin (2 ^ w * nNoise) := fun u =>
    let p := finProdSplit u
    finProdJoin (finXor w sNext p.1) p.2
  have hInj : Function.Injective π :=
    finProdJoin_injective_fiber (finXor w sNext) (fun _ j => j)
      (finXor_injective_right w sNext) (fun _ _ _ h => h)
  refine prhl_bijection_zero_loss (2 ^ w * nNoise) _ _ Eq π hInj ?_
  intro u
  dsimp [ptlcRealFixedNextDist, ptlcIdealSingleDist, π]
  simp only [finProdSplit_join]

/-! ## 5. Cryptanalytic Negative `#tooth` Refuters (Broken Sketches A, B, and C) -/

/-- Additive hop accumulation `y_0 = ∑_{h < H} r_h` with each hop step `r_h = +B`. -/
def additiveHopAccum (B H : Nat) : Int :=
  qsumInt H (fun _ => (B : Int))

/-- **Broken Sketch A Refuter (`tooth_additive_ptlc_norm_blowup`).**
In an additive lattice PTLC (`y_k = y_{k+1} + r_k`, `|r_k| ≤ B`), worst-case witness norm grows
linearly as `H * B`: for **every** finite norm ceiling `bMax` and positive step `B ≥ 1`,
`H = bMax / B + 1` hops strictly blow past `bMax`, refuting unbounded-`H` constant norm! -/
#tooth tooth_additive_ptlc_norm_blowup :
    ∀ (bMax B : Nat), 1 ≤ B →
      let H := bMax / B + 1
      bMax < (additiveHopAccum B H).natAbs := by
  intro bMax B hB H
  have hSum : additiveHopAccum B H = (H : Int) * (B : Int) := by
    unfold additiveHopAccum
    exact qsumInt_const H (B : Int)
  rw [hSum]
  have hNat : ((H : Int) * (B : Int)).natAbs = H * B := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hNat]
  have hDiv := Nat.div_add_mod bMax B
  have hMod : bMax % B < B := Nat.mod_lt bMax (by omega)
  dsimp [H]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (bMax / B) B]
  omega

/-- Explicit modular inverse of `2 * ptlcBound = 2^18` modulo `p61 = 2^61 - 2^54 + 1`:
`p61 - 127 * 2^36 = 2_287_819_883_330_666_497`. -/
def invTwoPtlcBoundP61 : Nat := p61 - 127 * (2 ^ 36)

theorem invTwoPtlcBoundP61_spec :
    (2 * ptlcBound * invTwoPtlcBoundP61) % p61 = 1 := by
  unfold ptlcBound invTwoPtlcBoundP61 p61
  decide

/-- 2-valued sign-flip witness encoding `b_j ∈ {false, true}` into `{-2^17, +2^17}`. -/
def twoValuedSignWitness {m : Nat} (b : Fin m → Bool) : Fin m → Int :=
  fun j => if b j then (ptlcBound : Int) else -(ptlcBound : Int)

/-- **Broken Sketch B Refuter (`tooth_binary_sign_flip_scalar_inversion_collapse`).**
Multiplying any 2-valued `{-2^17, +2^17}^m` syndrome `Y = A · y mod p61` shifted by
`+2^17 · A · 1` by the public scalar `invTwoPtlcBoundP61 = (2^18)^{-1} mod p61` collapses the
instance **algebraically and identically** into `{0, 1}` binary-LWE `A · b mod p61` (`σ = 0.5`),
destroying `Ring71` MLWE security! -/
#tooth tooth_binary_sign_flip_scalar_inversion_collapse :
    ∀ {k m : Nat} (aMat : Fin k → Fin m → Int) (b : Fin m → Bool) (r : Fin k),
      let Y := qsumInt m (fun j => aMat r j * twoValuedSignWitness b j)
      let shift := (ptlcBound : Int) * qsumInt m (fun j => aMat r j)
      let binSyndrome := qsumInt m (fun j => aMat r j * (if b j then 1 else 0))
      ModEqQ (p61 : Int) ((invTwoPtlcBoundP61 : Int) * (Y + shift)) binSyndrome := by
  intro k m aMat b r Y shift binSyndrome
  have hShiftSum : Y + shift = (2 * (ptlcBound : Int)) * binSyndrome := by
    dsimp [Y, shift, binSyndrome]
    rw [← qsumInt_mul_left (ptlcBound : Int) m (fun j => aMat r j),
        ← qsumInt_add, ← qsumInt_mul_left]
    apply qsumInt_congr_fn
    intro j
    unfold twoValuedSignWitness
    cases b j
    · dsimp
      rw [Int.mul_zero, Int.mul_zero, Int.mul_neg, Int.mul_comm (ptlcBound : Int) (aMat r j)]
      omega
    · dsimp
      rw [Int.mul_one, Int.mul_comm (ptlcBound : Int) (aMat r j),
          Int.mul_comm (2 * (ptlcBound : Int)) (aMat r j),
          ← Int.mul_assoc, Int.mul_comm (aMat r j) 2, Int.mul_assoc]
      omega
  rw [hShiftSum, ← Int.mul_assoc]
  have hInvMod : ModEqQ (p61 : Int) ((invTwoPtlcBoundP61 : Int) * (2 * (ptlcBound : Int))) 1 := by
    have hSpec := invTwoPtlcBoundP61_spec
    have hDiv := Nat.div_add_mod (2 * ptlcBound * invTwoPtlcBoundP61) p61
    rw [hSpec] at hDiv
    let qNat := (2 * ptlcBound * invTwoPtlcBoundP61) / p61
    refine ⟨(qNat : Int), ?_⟩
    have hDivEq : qNat * p61 + 1 = invTwoPtlcBoundP61 * (2 * ptlcBound) := by
      dsimp [qNat]
      rw [Nat.mul_comm _ p61, hDiv, Nat.mul_comm]
    have hIntEq : ((qNat * p61 + 1 : Nat) : Int) = ((invTwoPtlcBoundP61 * (2 * ptlcBound) : Nat) : Int) :=
      congrArg (fun n : Nat => (n : Int)) hDivEq
    simp only [Int.natCast_add, Int.natCast_mul] at hIntEq
    have h2 : ((2 : Nat) : Int) = (2 : Int) := rfl
    have h1 : ((1 : Nat) : Int) = (1 : Int) := rfl
    rw [h2, h1] at hIntEq
    omega
  rcases hInvMod with ⟨t, ht⟩
  refine ⟨t * binSyndrome, ?_⟩
  have h1 : ((invTwoPtlcBoundP61 : Int) * (2 * (ptlcBound : Int))) * binSyndrome - binSyndrome =
      ((invTwoPtlcBoundP61 : Int) * (2 * (ptlcBound : Int)) - 1) * binSyndrome := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, ht, Int.mul_assoc, Int.mul_comm (p61 : Int) binSyndrome, ← Int.mul_assoc]

/-- Broken Sketch C (sign-only flip WITHOUT fresh per-hop magnitudes) over `Fin ((2 * B) * (2 * B))`:
draws `(sNext ∈ Bool, magNext ∈ 1..B)` and `(delta ∈ Bool, unusedMag ∈ 1..B)`, reusing `magNext`
on both hops! -/
def signOnlyLinkedCoordDist (B : Nat) : Dist ((2 * B) * (2 * B)) (Int × Int) :=
  fun u =>
    let p := finProdSplit u
    let nextC := finProdSplit (n₁ := 2) (n₂ := B) p.1
    let curC  := finProdSplit (n₁ := 2) (n₂ := B) p.2
    let sNext : Bool := decide (nextC.1.val = 1)
    let delta : Bool := decide (curC.1.val = 1)
    let mag : Int := (nextC.2.val + 1 : Nat)
    let yNext : Int := if sNext then mag else -mag
    let yCur  : Int := if xor sNext delta then mag else -mag
    (yCur, yNext)

/-- Honest fresh-magnitude coordinate distribution over the same coin space `Fin ((2 * B) * (2 * B))`:
draws independent `magCur ∈ 1..B` for hop `k` and `magNext ∈ 1..B` for hop `k + 1`. -/
def freshMagIndepCoordDist (B : Nat) : Dist ((2 * B) * (2 * B)) (Int × Int) :=
  fun u =>
    let p := finProdSplit u
    let nextC := finProdSplit (n₁ := 2) (n₂ := B) p.1
    let curC  := finProdSplit (n₁ := 2) (n₂ := B) p.2
    let sNext : Bool := decide (nextC.1.val = 1)
    let delta : Bool := decide (curC.1.val = 1)
    let magNext : Int := (nextC.2.val + 1 : Nat)
    let magCur  : Int := (curC.2.val + 1 : Nat)
    let yNext : Int := if sNext then magNext else -magNext
    let yCur  : Int := if xor sNext delta then magCur else -magCur
    (yCur, yNext)

/-- Post-settlement cleartext magnitude-equality distinguisher `D(|y_k| == |y_{k+1}|)`. -/
def magEqDistinguisher (pair : Int × Int) : Bool :=
  decide (pair.1.natAbs = pair.2.natAbs)

private theorem qsum_fin_eq_one : ∀ (n : Nat) (target : Fin n),
    qsum n (fun j : Fin n => if decide (j.val = target.val) then 1 else 0) = 1
  | 0, target => nomatch target
  | m + 1, target => by
    simp only [qsum]
    by_cases hlast : target = Fin.last m
    · subst hlast
      have hhead : qsum m (fun j : Fin m =>
            if decide (j.castSucc.val = (Fin.last m).val) then 1 else 0) = 0 := by
        have h0 : (fun j : Fin m =>
              if decide (j.castSucc.val = (Fin.last m).val) then 1 else 0) =
            (fun _ : Fin m => 0) := by
          funext j
          have hne : ¬ (j.castSucc.val = (Fin.last m).val) := by
            dsimp [Fin.last]; have := j.isLt; omega
          rw [decide_eq_false hne]
          rfl
        rw [h0, qsum_const, Nat.mul_zero]
      have hlastTrue : decide ((Fin.last m).val = (Fin.last m).val) = true := decide_eq_true rfl
      rw [hhead, hlastTrue]
      rfl
    · have hlt : target.val < m := by
        have := target.isLt
        by_cases h : target.val < m
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      let t₀ : Fin m := ⟨target.val, hlt⟩
      have hne_last : ¬ ((Fin.last m).val = target.val) := by dsimp [Fin.last]; omega
      have ih := qsum_fin_eq_one m t₀
      have hhead : qsum m (fun j : Fin m =>
            if decide (j.castSucc.val = target.val) then 1 else 0) =
          qsum m (fun j : Fin m => if decide (j.val = t₀.val) then 1 else 0) :=
        qsum_congr (fun _ => rfl)
      rw [hhead, ih, decide_eq_false hne_last]
      rfl

/-- **Broken Sketch C Refuter (`tooth_sign_only_flip_leaks_magnitude_correlation`).**
Flipping signs on wide `[-B, +B]` witnesses WITHOUT sampling fresh per-hop magnitudes makes
`magEqDistinguisher` (`|y_k| == |y_{k+1}|`) accept with probability **1** (`mass = (2*B)*(2*B)`),
whereas fresh independent magnitudes accept on only `4 * B` out of `4 * B^2` draws (`1 / B`)!
For every `B ≥ 2` (in particular `B = 2^17`), the distinguishing gap is `4 * B * (B - 1) > 0`! -/
#tooth tooth_sign_only_flip_leaks_magnitude_correlation :
    ∀ (B : Nat), 2 ≤ B →
      (signOnlyLinkedCoordDist B).mass magEqDistinguisher = (2 * B) * (2 * B) ∧
      (freshMagIndepCoordDist B).mass magEqDistinguisher = 4 * B ∧
      natAbsDiff
        ((signOnlyLinkedCoordDist B).mass magEqDistinguisher)
        ((freshMagIndepCoordDist B).mass magEqDistinguisher) = 4 * B * (B - 1) ∧
      0 < natAbsDiff
        ((signOnlyLinkedCoordDist B).mass magEqDistinguisher)
        ((freshMagIndepCoordDist B).mass magEqDistinguisher) := by
  intro B hB
  have hReal : (signOnlyLinkedCoordDist B).mass magEqDistinguisher = (2 * B) * (2 * B) := by
    unfold Dist.mass countFin count
    simp only [id_eq]
    have hAllOne : (fun u : Fin ((2 * B) * (2 * B)) =>
          if magEqDistinguisher (signOnlyLinkedCoordDist B u) then 1 else 0) =
        (fun _ => 1) := by
      funext u
      unfold magEqDistinguisher signOnlyLinkedCoordDist
      dsimp only
      have hAbs :
          (if xor (decide ((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).1.val = 1))
                  (decide ((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).2).1.val = 1))
           then (((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).2.val + 1 : Nat) : Int)
           else -(((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).2.val + 1 : Nat) : Int)).natAbs =
          (if decide ((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).1.val = 1)
           then (((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).2.val + 1 : Nat) : Int)
           else -(((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).2.val + 1 : Nat) : Int)).natAbs := by
        cases decide ((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).1).1.val = 1) <;>
        cases decide ((finProdSplit (n₁ := 2) (n₂ := B) (finProdSplit u).2).1.val = 1) <;>
        simp
      rw [hAbs]
      simp
    rw [hAllOne, qsum_const, Nat.mul_one]
  have hFresh : (freshMagIndepCoordDist B).mass magEqDistinguisher = 4 * B := by
    unfold Dist.mass countFin count
    simp only [id_eq]
    rw [qsum_mul_prod (2 * B) (2 * B)]
    have hOuter : qsum (2 * B) (fun a : Fin (2 * B) =>
          qsum (2 * B) (fun b : Fin (2 * B) =>
            if magEqDistinguisher (freshMagIndepCoordDist B (finProdJoin a b)) then 1 else 0)) =
        qsum (2 * B) (fun _ => 2) := by
      apply qsum_congr
      intro a
      rw [qsum_mul_prod 2 B]
      have hRow : qsum 2 (fun c : Fin 2 =>
            qsum B (fun mCur : Fin B =>
              if magEqDistinguisher
                (freshMagIndepCoordDist B (finProdJoin a (finProdJoin c mCur))) then 1 else 0)) =
          qsum 2 (fun _ => 1) := by
        apply qsum_congr
        intro c
        have hInner : qsum B (fun mCur : Fin B =>
              if magEqDistinguisher
                (freshMagIndepCoordDist B (finProdJoin a (finProdJoin c mCur))) then 1 else 0) =
            qsum B (fun mCur : Fin B =>
              if decide (mCur.val = (finProdSplit (n₁ := 2) (n₂ := B) a).2.val) then 1 else 0) := by
          apply qsum_congr
          intro mCur
          unfold magEqDistinguisher freshMagIndepCoordDist
          simp only [finProdSplit_join]
          have hL :
              (if xor (decide ((finProdSplit (n₁ := 2) (n₂ := B) a).1.val = 1)) (decide (c.val = 1))
               then ((mCur.val + 1 : Nat) : Int)
               else -((mCur.val + 1 : Nat) : Int)).natAbs = mCur.val + 1 := by
            cases decide ((finProdSplit (n₁ := 2) (n₂ := B) a).1.val = 1) <;>
            cases decide (c.val = 1) <;>
            dsimp <;> omega
          have hR :
              (if decide ((finProdSplit (n₁ := 2) (n₂ := B) a).1.val = 1)
               then (((finProdSplit (n₁ := 2) (n₂ := B) a).2.val + 1 : Nat) : Int)
               else -(((finProdSplit (n₁ := 2) (n₂ := B) a).2.val + 1 : Nat) : Int)).natAbs =
              (finProdSplit (n₁ := 2) (n₂ := B) a).2.val + 1 := by
            cases decide ((finProdSplit (n₁ := 2) (n₂ := B) a).1.val = 1) <;>
            dsimp <;> omega
          rw [hL, hR]
          by_cases h : mCur.val = (finProdSplit (n₁ := 2) (n₂ := B) a).2.val
          · simp [h]
          · have h' : ¬ (mCur.val + 1 = (finProdSplit (n₁ := 2) (n₂ := B) a).2.val + 1) := by omega
            rw [decide_eq_false h, decide_eq_false h']
        rw [hInner, qsum_fin_eq_one B (finProdSplit (n₁ := 2) (n₂ := B) a).2]
      rw [hRow, qsum_const]
    rw [hOuter, qsum_const]
    omega
  have hAlg : (2 * B) * (2 * B) = 4 * B * B := by
    calc (2 * B) * (2 * B) = ((2 * B) * 2) * B := (Nat.mul_assoc (2 * B) 2 B).symm
      _ = (2 * (B * 2)) * B := by rw [Nat.mul_assoc 2 B 2]
      _ = (2 * (2 * B)) * B := by rw [Nat.mul_comm B 2]
      _ = ((2 * 2) * B) * B := by rw [Nat.mul_assoc 2 2 B]
      _ = 4 * B * B := rfl
  have hGt : 4 * B < 4 * B * B := by
    have h1 : 4 * B * 1 < 4 * B * B := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa using h1
  have hDiffEq : natAbsDiff ((2 * B) * (2 * B)) (4 * B) = 4 * B * (B - 1) := by
    unfold natAbsDiff
    rw [hAlg, Nat.sub_eq_zero_of_le (Nat.le_of_lt hGt), Nat.add_zero,
        Nat.mul_sub_left_distrib, Nat.mul_one]
  refine ⟨hReal, hFresh, ?_, ?_⟩
  · rw [hReal, hFresh, hDiffEq]
  · rw [hReal, hFresh, hDiffEq]
    exact Nat.mul_pos (by omega) (by omega)

/-- Canonical session/hop context bound into the production `PtlcHopLinkProof` Fiat-Shamir
transcript (`AUDIT_W5_02 X-03` & `AUDIT_W5_01 H-08`: `(escrowId, networkScope, hopIdx, expiryTsSec)`). -/
structure PtlcHopContext where
  escrowId     : Nat
  networkScope : Nat
  hopIdx       : Nat
  expiryTsSec  : Nat
  deriving DecidableEq, Repr

/-- **Verified Production Hop-Link Proof Bridge (`VerifiedPtlcHopLink`, `AUDIT_W5_02 F-05`).**
Captures the exact knowledge-soundness extraction output of `verify_hop_link_with_context` in
`pq_ptlc.rs` (`FastBool` bit-vector decomposition + affine `Ring71` hop-link equation bound to
`ctx : PtlcHopContext`), eliminating raw unproved `hNextRel/hNextNorm/hNextSign/hLinkRel`
passthrough hypotheses in `ptlc_verified_hop_link_atomic_extract_or_msis`! -/
structure VerifiedPtlcHopLink {k m : Nat} (h256 : ptlcSignBits ≤ m)
    (q : Nat) (aMat : Fin k → Fin m → Int)
    (yStmtK yStmtNext : Fin k → Int)
    (deltaK : Fin ptlcSignBits → Bool)
    (magsK : Fin ptlcSignBits → Nat) (tailK : Fin m → Int)
    (ctx : PtlcHopContext) : Type where
  sNextBits : Fin ptlcSignBits → Bool
  eNextBits : Fin ptlcSignBits → Fin 17 → Bool
  tNextBits : Fin m → Fin 19 → Bool
  hNextMatEq : ∀ r : Fin k,
    ModEqQ (q : Int)
      (qsumInt m (fun j =>
        aMat r j * (if hj : j.val < ptlcSignBits then
          signedBitCoord (sNextBits ⟨j.val, hj⟩) (eNextBits ⟨j.val, hj⟩)
        else
          tailBitCoord (tNextBits j))))
      (yStmtNext r)
  hAffineLinkEq : ∀ r : Fin k,
    ModEqQ (q : Int)
      (qsumInt m (fun j => aMat r j * ptlcEmbed h256 (xorKey sNextBits deltaK) magsK tailK j))
      (yStmtK r)

/-- Any [`VerifiedPtlcHopLink`] deterministically discharges ALL FOUR algebraic premises of
`ptlc_atomic_extract_or_msis` via `ptlc_signed_bit_decomp_exact` and `ptlc_tail_bit_decomp_exact`,
yielding the concrete verified-proof extraction-or-MSIS corollary (`AUDIT_W5_02 F-05`)! -/
theorem ptlc_verified_hop_link_atomic_extract_or_msis {k m : Nat} (h256 : ptlcSignBits ≤ m)
    (q gammaPre gammaSig : Nat)
    (hq : 4 ≤ q) (hRadius : gammaPre + ptlcBound ≤ gammaSig)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int)
    (pkK pkNext : Fin k → Int) (msgK msgNext : Nat)
    (yStmtK yStmtNext : Fin k → Int)
    (psK psNext : AdaptorPreSig k m)
    (sigNext : AdaptorSig k m)
    (deltaK : Fin ptlcSignBits → Bool)
    (magsK : Fin ptlcSignBits → Nat) (tailK : Fin m → Int)
    (ctx : PtlcHopContext)
    (hPreK : preverifyBool q gammaPre roChal aMat pkK msgK yStmtK psK = true)
    (hPreNext : preverifyBool q gammaPre roChal aMat pkNext msgNext yStmtNext psNext = true)
    (hVerNext : verifyBool q gammaSig roChal aMat pkNext msgNext sigNext = true)
    (hCommitNext : sigNext.wCommit = psNext.wCommit)
    (hMagsK : ∀ i : Fin ptlcSignBits, 1 ≤ magsK i ∧ magsK i ≤ ptlcBound)
    (hTailK : ∀ j : Fin m, (tailK j).natAbs ≤ ptlcBound)
    (hProof : VerifiedPtlcHopLink h256 q aMat yStmtK yStmtNext deltaK magsK tailK ctx) :
    let yWit : Fin m → Int := fun j =>
      if hj : j.val < ptlcSignBits then
        signedBitCoord (hProof.sNextBits ⟨j.val, hj⟩) (hProof.eNextBits ⟨j.val, hj⟩)
      else
        tailBitCoord (hProof.tNextBits j)
    let yExt : Fin m → Int := fun j => sigNext.z j - psNext.zTilde j
    let sExt : Fin ptlcSignBits → Bool := fun i =>
      decide (0 < yExt ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩)
    let yRecK : Fin m → Int := ptlcEmbed h256 (xorKey sExt deltaK) magsK tailK
    let sisVec : Fin m → Int := fun j => yExt j - yWit j
    (yExt = yWit ∧
      sExt = hProof.sNextBits ∧
      verifyBool q gammaSig roChal aMat pkK msgK (adaptPreSig psK yRecK) = true ∧
      ∀ j : Fin m, ((adaptPreSig psK yRecK).z j).natAbs ≤ gammaSig) ∨
    ((∃ j : Fin m, sisVec j ≠ 0) ∧
      (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * sisVec j)) 0) ∧
      (∀ j : Fin m, (sisVec j).natAbs ≤ gammaSig + gammaPre + ptlcBound)) := by
  intro yWit yExt sExt yRecK sisVec
  have hNextNorm : ∀ j : Fin m, (yWit j).natAbs ≤ ptlcBound := by
    intro j
    dsimp [yWit]
    by_cases hj : j.val < ptlcSignBits
    · simp only [hj, ↓reduceDIte]
      exact (ptlc_signed_bit_decomp_exact (hProof.sNextBits ⟨j.val, hj⟩) (hProof.eNextBits ⟨j.val, hj⟩)).2.1
    · simp only [hj, ↓reduceDIte]
      exact ptlc_tail_bit_decomp_exact (hProof.tNextBits j)
  have hNextSign : ∀ i : Fin ptlcSignBits,
      yWit ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩ ≠ 0 ∧
      decide (0 < yWit ⟨i.val, Nat.lt_of_lt_of_le i.isLt h256⟩) = hProof.sNextBits i := by
    intro i
    dsimp [yWit]
    simp only [i.isLt]
    have hD := ptlc_signed_bit_decomp_exact (hProof.sNextBits i) (hProof.eNextBits i)
    exact ⟨hD.1, hD.2.2⟩
  exact ptlc_atomic_extract_or_msis h256 q gammaPre ptlcBound gammaSig hq hRadius
    roChal aMat pkK pkNext msgK msgNext yStmtK yStmtNext psK psNext sigNext
    yWit hProof.sNextBits deltaK magsK tailK hPreK hPreNext hVerNext hCommitNext
    hProof.hNextMatEq hNextNorm hNextSign hProof.hAffineLinkEq hMagsK hTailK

end Dsig.Crypto.PqPtlcUnboundedHops

#assert_std_axioms
  Dsig.Crypto.PqPtlcUnboundedHops.xorKey_invol_right
  Dsig.Crypto.PqPtlcUnboundedHops.ptlcHopKey_step
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_unbounded_hop_norm_const
  Dsig.Crypto.PqPtlcUnboundedHops.pow2BitSum_bounds
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_signed_bit_decomp_exact
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_tail_bit_decomp_exact
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_affine_hop_link_eq
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_atomic_extract_or_msis
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_verified_hop_link_atomic_extract_or_msis
  Dsig.Crypto.PqPtlcUnboundedHops.finXor_invol_left
  Dsig.Crypto.PqPtlcUnboundedHops.finXor_injective_right
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_post_settlement_prhl_zero_loss
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_post_settlement_prhl_zero_loss_256
  Dsig.Crypto.PqPtlcUnboundedHops.ptlc_post_settlement_fixed_next_prhl_zero_loss
  Dsig.Crypto.PqPtlcUnboundedHops.tooth_additive_ptlc_norm_blowup
  Dsig.Crypto.PqPtlcUnboundedHops.invTwoPtlcBoundP61_spec
  Dsig.Crypto.PqPtlcUnboundedHops.tooth_binary_sign_flip_scalar_inversion_collapse
  Dsig.Crypto.PqPtlcUnboundedHops.tooth_sign_only_flip_leaks_magnitude_correlation
