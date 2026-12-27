-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabRun
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabKeccak
import PanZk.Keccak.Keccak256Slab
import PanZk.Keccak.TurboShake50Slab
import PanZk.Pool.LatticeDiversifiedKey
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap

/-!
# Studio ML-KEM-1024 delivery and canvas seal circuits

These word-only circuits use the same SLBC layout for native proofs and
the Common128 hiding receiver. Their public layouts are distinct from
the 50 public bytes of the ownership-only RV64 guest. Deployment requires
a matching descriptor and account program.

## Cryptographic Statement

**Private Inputs (`223` `u64` words, indices `0..223`):**
* `0..4`     `sk`: `DRGPOOL5` spend key (32 B)
* `4..8`     `guard`: diversified guardian root (32 B)
* `8..12`    `old_blind`: current holder tag blind (32 B)
* `12..16`   `content_key`: symmetric canvas encryption key (32 B)
* `16..17`   `trait_word`: 64-bit packed piece traits (8 B)
* `17..21`   `trait_salt`: trait commitment salt (32 B)
* `21..23`   `to_d`: recipient diversified index `d` (16 B)
* `23..215`  `to_t`: recipient ML-KEM-1024 `t_hat` (`1,536` B = `4 × 384` B)
* `215..219` `to_rho`: recipient `rho = to.owner_root()` (32 B)
* `219..223` `m`: fresh ML-KEM-1024 encapsulation randomness (32 B)

**Public I/O (`39` `u64` words):**
* `0..7`   `before_holder`: `art::holder(art::owner_root(sk, guard), old_blind)` (50 B)
* `7..14`  `before_content`: `art::key_commit(content_key)` (50 B)
* `14..21` `before_traits`: `art::trait_commit(trait_word, trait_salt)` (50 B)
* `21..28` `after_holder`: `art::holder(to_rho, new_blind)` (50 B)
* `28..35` `envelope_digest`: `digest50("solana-squared.collection.envelope/v1", [kem, body])` (50 B)
* `35..39` `recipient_hash`: `SHA3-256(to_d || to_t || to_rho)` (32 B)

## Mechanized Theorems (`#assert_std_axioms`)
* `ctMod3329_exact` & `mulBarrett36Chain_exact`: 5-row shift-add/sub chain for `20_642_679 * z` and exact Barrett mod `3329` for all `z < 41_000_000`.
* `ctMod3329_39_exact` & `mulBarrett39Chain_exact`: 6-row shift-add/sub chain for `165_141_429 * z` and exact Barrett mod `3329` for all `z < 168_000_000`.
* `compressBarrett_exact`: Barrett `Compress_d` matches FIPS 203 for all `x < 3329`, `d ∈ {5, 11}`.
* `bitSlicedLt3329_iff`: 11-gate bit-sliced `< 3329` predicate matches `c < 3329` for all 12-bit `c`.
* `swar12Lt3329_iff`: 16-bit lane underflow check enforces FIPS 203 §7.2 `c < 3329` for all 12-bit `c`.
* `monotone_compaction_layer_no_collision` & `monotone_compaction_sound`: 9-layer left-shift compaction outputs the exact first 256 valid elements in order with zero collisions.
* `move_envelope_opens_to_committed_piece`: joins deterministic ML-KEM-1024 encapsulation with `PanZk.Pool.LatticeDiversifiedKey.decaps_complete`.
-/

namespace PanZk.Zkvm.StudioMoveEnvelope

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall
open PanZk.Keccak.Keccak256Slab (absorbLinAt emitKeccakF)

set_option autoImplicit false

/-! ## 1. Cryptographic Constants & Exact Arithmetic Theorems -/

abbrev qVal : Nat := 3329
abbrev barrettM : Nat := 20642679
abbrev barrett39M : Nat := 165141429

/-- Constant-time Barrett reduction modulo `3329`, exact for `z < 41_000_000`. -/
def ctMod3329 (z : Nat) : Nat :=
  let q := (z * barrettM) / 2 ^ 36
  z - q * qVal

/-- Constant-time Barrett reduction modulo `3329` with shift 39, exact for `z < 168_000_000`
(covers 4-term lazy `BaseCaseMultiply` accumulation up to `8 * 3328^2 = 88,604,672`). -/
def ctMod3329_39 (z : Nat) : Nat :=
  let q := (z * barrett39M) / 2 ^ 39
  z - q * qVal

/-- 5-row shift-add/sub chain for `20_642_679 * x`:
`5 * (2^22 - 2^16) * x - 9 * (2^7 + 1) * x = 20_642_679 * x`. -/
theorem mulBarrett36Chain_exact (x : Nat) :
    let t5 := x + x * 4
    let t9 := x + x * 8
    (t5 * 2 ^ 22 - t5 * 2 ^ 16) - (t9 + t9 * 2 ^ 7) = x * barrettM := by
  simp only [barrettM]
  omega

/-- 6-row shift-add/sub chain for `165_141_429 * x`:
`5 * (2^25 - 2^19) * x - (9 * 2^10 + 5 * 2^4) * x + 5 * x = 165_141_429 * x`. -/
theorem mulBarrett39Chain_exact (x : Nat) :
    let t5 := x + x * 4
    let t9 := x + x * 8
    ((t5 * 2 ^ 25 - t5 * 2 ^ 19) - (t9 * 2 ^ 10 + t5 * 2 ^ 4)) + t5 = x * barrett39M := by
  simp only [barrett39M]
  omega

/-- Exact Barrett quotient/remainder for `z < 41_000_000` (shift 36). -/
theorem ctMod3329_exact (z : Nat) (hz : z < 41000000) :
    (z * barrettM) / 2 ^ 36 = z / qVal ∧ ctMod3329 z = z % qVal := by
  simp only [qVal, barrettM, ctMod3329] at *
  have hdm := Nat.div_add_mod z 3329
  have hmod := Nat.mod_lt z (by decide : 0 < 3329)
  have hq : (z * 20642679) / 2 ^ 36 = z / 3329 := by
    have hlo : (z / 3329) * 2 ^ 36 ≤ z * 20642679 := by omega
    have hhi : z * 20642679 < (z / 3329 + 1) * 2 ^ 36 := by omega
    have h1 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 36)).2 hlo
    have h2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 36)).2 hhi
    omega
  refine ⟨hq, ?_⟩
  rw [hq]
  omega

/-- Exact Barrett quotient/remainder for `z < 168_000_000` (shift 39). -/
theorem ctMod3329_39_exact (z : Nat) (hz : z < 168000000) :
    (z * barrett39M) / 2 ^ 39 = z / qVal ∧ ctMod3329_39 z = z % qVal := by
  simp only [qVal, barrett39M, ctMod3329_39] at *
  have hdm := Nat.div_add_mod z 3329
  have hmod := Nat.mod_lt z (by decide : 0 < 3329)
  have hq : (z * 165141429) / 2 ^ 39 = z / 3329 := by
    have hlo : (z / 3329) * 2 ^ 39 ≤ z * 165141429 := by omega
    have hhi : z * 165141429 < (z / 3329 + 1) * 2 ^ 39 := by omega
    have h1 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 39)).2 hlo
    have h2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 39)).2 hhi
    omega
  refine ⟨hq, ?_⟩
  rw [hq]
  omega

/-- Barrett `Compress_d(x)` matches FIPS 203 `PqTlsn.Spec.MlKem.compress d x` for all `x < 3329`
and `d ∈ {5, 11}`. -/
theorem compressBarrett_exact (d : Nat) (hd : d = 5 ∨ d = 11) (x : Nat) (hx : x < qVal) :
    (((x * 2 ^ d + 1664) * barrettM) / 2 ^ 36) % 2 ^ d =
      ((x * 2 ^ d + 1664) / qVal) % 2 ^ d := by
  simp only [qVal] at hx
  have hlt : x * 2 ^ d + 1664 < 41000000 := by
    rcases hd with rfl | rfl <;> omega
  rw [(ctMod3329_exact _ hlt).1]

/-- Bit-sliced `< 3329` predicate on 12-bit unsigned integer `c`:
`¬(b11 ∧ b10 ∧ (b9 ∨ (b8 ∧ (b7 ∨ ... ∨ b0))))`. -/
def bitSlicedLt3329 (c : Nat) : Bool :=
  let b := fun i => c.testBit i
  let low := b 0 || b 1 || b 2 || b 3 || b 4 || b 5 || b 6 || b 7
  !(b 11 && b 10 && (b 9 || (b 8 && low)))

theorem bitSlicedLt3329_table :
    (List.range 4096).all (fun c => bitSlicedLt3329 c == decide (c < qVal)) = true := by
  decide +kernel

theorem bitSlicedLt3329_iff (c : Nat) (hc : c < 4096) :
    bitSlicedLt3329 c = true ↔ c < qVal := by
  have h := bitSlicedLt3329_table
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h c hc, decide_eq_true_eq]

/-- 16-bit lane underflow check enforces FIPS 203 §7.2 `c < 3329` for all 12-bit `c < 4096`. -/
theorem swar12Lt3329_table :
    (List.range 4096).all (fun c =>
      ((((BitVec.ofNat 16 c - 3329#16) &&& 0x8000#16) == 0x8000#16) == decide (c < qVal))) = true := by
  decide +kernel

theorem swar12Lt3329_iff (c : Nat) (hc : c < 4096) :
    ((BitVec.ofNat 16 c - 3329#16) &&& 0x8000#16 = 0x8000#16) ↔ c < qVal := by
  have h := swar12Lt3329_table
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hc' := h c hc
  rw [← decide_eq_true_eq (p := (BitVec.ofNat 16 c - 3329#16) &&& 0x8000#16 = 0x8000#16)]
  change (((BitVec.ofNat 16 c - 3329#16) &&& 0x8000#16) == 0x8000#16) = true ↔ c < qVal
  rw [hc', decide_eq_true_eq]

/-! ## 2. Monotone Left-Shift Compaction Network Soundness (SampleNTT) -/

theorem monotone_compaction_layer_no_collision (j k rj rk b : Nat)
    (hjk : j < k) (hmono : rj ≤ rk) (hgap : rk - rj < k - j) (hrj : rj ≤ j) (hrk : rk ≤ k) :
    j - (rj % 2 ^ b) < k - (rk % 2 ^ b) := by
  have h1 : rj % 2 ^ b ≤ rj := Nat.mod_le _ _
  have h2 : rk % 2 ^ b ≤ rk := Nat.mod_le _ _
  have hdiv_le : rj / 2 ^ b ≤ rk / 2 ^ b := Nat.div_le_div_right hmono
  have hdm_j := Nat.div_add_mod rj (2 ^ b)
  have hdm_k := Nat.div_add_mod rk (2 ^ b)
  have hmul : 2 ^ b * (rj / 2 ^ b) ≤ 2 ^ b * (rk / 2 ^ b) := Nat.mul_le_mul_left _ hdiv_le
  omega

def compactLayer {α : Type} (b : Nat) (arr : Nat → Option (α × Nat)) (i : Nat) : Option (α × Nat) :=
  match arr (i + 2 ^ b) with
  | some (v, r) => if r.testBit b then some (v, r) else
      match arr i with
      | some (v0, r0) => if !r0.testBit b then some (v0, r0) else none
      | none => none
  | none =>
      match arr i with
      | some (v0, r0) => if !r0.testBit b then some (v0, r0) else none
      | none => none

def LayerInv {α : Type} (valid : Nat → Option (α × Nat)) (b : Nat) (arr : Nat → Option (α × Nat)) : Prop :=
  (∀ k v rk, valid k = some (v, rk) → arr (k - rk % 2 ^ b) = some (v, rk)) ∧
  (∀ i v rk, arr i = some (v, rk) → ∃ k, valid k = some (v, rk) ∧ i = k - rk % 2 ^ b)

private theorem mod_pow_succ_bit (rk b : Nat) :
    rk % 2 ^ (b + 1) = rk % 2 ^ b + (if rk.testBit b then 2 ^ b else 0) := by
  have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hdm1 := Nat.div_add_mod rk (2 ^ b)
  have hdm2 := Nat.div_add_mod (rk / 2 ^ b) 2
  have hlt1 := Nat.mod_lt rk hpos
  have hlt2 := Nat.mod_lt (rk / 2 ^ b) (by decide : 0 < 2)
  have hdecomp : rk = 2 ^ (b + 1) * (rk / 2 ^ b / 2) + (rk % 2 ^ b + (rk / 2 ^ b % 2) * 2 ^ b) := by
    rw [hpow]
    have h1 : 2 ^ b * (2 * (rk / 2 ^ b / 2) + rk / 2 ^ b % 2) + rk % 2 ^ b = rk := by
      rw [hdm2]; exact hdm1
    have h2 : 2 ^ b * (2 * (rk / 2 ^ b / 2) + rk / 2 ^ b % 2) =
        2 ^ b * 2 * (rk / 2 ^ b / 2) + (rk / 2 ^ b % 2) * 2 ^ b := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (2 ^ b) (rk / 2 ^ b % 2)]
    omega
  have hrem_lt : rk % 2 ^ b + (rk / 2 ^ b % 2) * 2 ^ b < 2 ^ (b + 1) := by
    rw [hpow]
    have : (rk / 2 ^ b % 2) * 2 ^ b ≤ 2 ^ b := by
      rcases (show rk / 2 ^ b % 2 = 0 ∨ rk / 2 ^ b % 2 = 1 by omega) with h | h <;> simp [h]
    omega
  have hmod : rk % 2 ^ (b + 1) = rk % 2 ^ b + (rk / 2 ^ b % 2) * 2 ^ b := by
    conv => lhs; rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
  rcases (show rk / 2 ^ b % 2 = 0 ∨ rk / 2 ^ b % 2 = 1 by omega) with h | h <;> simp [h]

theorem compactLayer_preserves {α : Type} (valid : Nat → Option (α × Nat))
    (hmono : ∀ j k vj vk rj rk, valid j = some (vj, rj) → valid k = some (vk, rk) →
      j < k → rj ≤ rk ∧ rk - rj < k - j)
    (hle : ∀ k v rk, valid k = some (v, rk) → rk ≤ k)
    (b : Nat) (arr : Nat → Option (α × Nat)) (hinv : LayerInv valid b arr) :
    LayerInv valid (b + 1) (compactLayer b arr) := by
  have huniq : ∀ j k vj vk rj rk, valid j = some (vj, rj) → valid k = some (vk, rk) →
      j - rj % 2 ^ (b + 1) = k - rk % 2 ^ (b + 1) → j = k := by
    intro j k vj vk rj rk hj hk heq
    by_cases hlt : j < k
    · have ⟨h1, h2⟩ := hmono j k vj vk rj rk hj hk hlt
      have := monotone_compaction_layer_no_collision j k rj rk (b + 1) hlt h1 h2 (hle j vj rj hj) (hle k vk rk hk)
      omega
    · by_cases hgt : k < j
      · have ⟨h1, h2⟩ := hmono k j vk vj rk rj hk hj hgt
        have := monotone_compaction_layer_no_collision k j rk rj (b + 1) hgt h1 h2 (hle k vk rk hk) (hle j vj rj hj)
        omega
      · omega
  constructor
  · intro k v rk hk
    have hpos := hinv.1 k v rk hk
    have hle_k := hle k v rk hk
    have hmod_le : rk % 2 ^ (b + 1) ≤ rk := Nat.mod_le _ _
    unfold compactLayer
    by_cases htb : rk.testBit b = true
    · have hmod_eq : rk % 2 ^ (b + 1) = rk % 2 ^ b + 2 ^ b := by
        rw [mod_pow_succ_bit rk b, htb]; simp
      have hstep : k - rk % 2 ^ (b + 1) + 2 ^ b = k - rk % 2 ^ b := by omega
      simp only [hstep, hpos, htb, ↓reduceIte]
    · have htb_f : rk.testBit b = false := by simpa using htb
      have hmod_eq : rk % 2 ^ (b + 1) = rk % 2 ^ b := by
        rw [mod_pow_succ_bit rk b, htb_f]; simp
      have hstep : k - rk % 2 ^ (b + 1) = k - rk % 2 ^ b := by omega
      cases hright : arr (k - rk % 2 ^ (b + 1) + 2 ^ b) with
      | none =>
        simp only [hstep, hpos, htb_f, Bool.not_false, ↓reduceIte]
      | some p =>
        obtain ⟨vr, rr⟩ := p
        by_cases htr : rr.testBit b = true
        · exfalso
          obtain ⟨kr, hkr, hposr⟩ := hinv.2 _ vr rr hright
          have hle_kr := hle kr vr rr hkr
          have hmod_r : rr % 2 ^ (b + 1) ≤ rr := Nat.mod_le _ _
          have hmod_req : rr % 2 ^ (b + 1) = rr % 2 ^ b + 2 ^ b := by
            rw [mod_pow_succ_bit rr b, htr]; simp
          have heq_pos : kr - rr % 2 ^ (b + 1) = k - rk % 2 ^ (b + 1) := by omega
          have hkr_eq := huniq kr k vr v rr rk hkr hk heq_pos
          subst hkr_eq
          rw [hk] at hkr
          cases hkr
          rw [htb_f] at htr; cases htr
        · simp [htr, hstep, hpos, htb_f]
  · intro i v rk hi
    unfold compactLayer at hi
    cases hright : arr (i + 2 ^ b) with
    | some p =>
      obtain ⟨vr, rr⟩ := p
      rw [hright] at hi
      by_cases htr : rr.testBit b = true
      · simp [htr] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨kr, hkr, hposr⟩ := hinv.2 _ vr rr hright
        have hle_kr := hle kr vr rr hkr
        have hmod_r : rr % 2 ^ (b + 1) ≤ rr := Nat.mod_le _ _
        have hmod_eq : rr % 2 ^ (b + 1) = rr % 2 ^ b + 2 ^ b := by
          rw [mod_pow_succ_bit rr b, htr]; simp
        exact ⟨kr, hkr, by omega⟩
      · simp [htr] at hi
        cases hcur : arr i with
        | none => rw [hcur] at hi; simp at hi
        | some q =>
          obtain ⟨v0, r0⟩ := q
          rw [hcur] at hi
          simp at hi
          obtain ⟨hf, rfl, rfl⟩ := hi
          obtain ⟨k0, hk0, hpos0⟩ := hinv.2 _ v0 r0 hcur
          have hmod_eq : r0 % 2 ^ (b + 1) = r0 % 2 ^ b := by
            rw [mod_pow_succ_bit r0 b, hf]; simp
          exact ⟨k0, hk0, by omega⟩
    | none =>
      rw [hright] at hi
      cases hcur : arr i with
      | none => rw [hcur] at hi; cases hi
      | some q =>
        obtain ⟨v0, r0⟩ := q
        rw [hcur] at hi
        simp at hi
        obtain ⟨hf, rfl, rfl⟩ := hi
        obtain ⟨k0, hk0, hpos0⟩ := hinv.2 _ v0 r0 hcur
        have hmod_eq : r0 % 2 ^ (b + 1) = r0 % 2 ^ b := by
          rw [mod_pow_succ_bit r0 b, hf]; simp
        exact ⟨k0, hk0, by omega⟩

def compactLayers {α : Type} : Nat → (Nat → Option (α × Nat)) → (Nat → Option (α × Nat))
  | 0, arr => arr
  | b + 1, arr => compactLayer b (compactLayers b arr)

theorem layerInv_compactLayers {α : Type} (valid : Nat → Option (α × Nat))
    (hmono : ∀ j k vj vk rj rk, valid j = some (vj, rj) → valid k = some (vk, rk) →
      j < k → rj ≤ rk ∧ rk - rj < k - j)
    (hle : ∀ k v rk, valid k = some (v, rk) → rk ≤ k) (b : Nat) :
    LayerInv valid b (compactLayers b valid) := by
  induction b with
  | zero =>
    exact ⟨fun k v rk hk => by simpa [compactLayers, Nat.mod_one] using hk,
           fun i v rk hi => ⟨i, by simpa [compactLayers] using hi, by simp [Nat.mod_one]⟩⟩
  | succ n ih => exact compactLayer_preserves valid hmono hle n _ ih

theorem monotone_compaction_sound {α : Type} (L : Nat) (valid : Nat → Option (α × Nat))
    (hmono : ∀ j k vj vk rj rk, valid j = some (vj, rj) → valid k = some (vk, rk) →
      j < k → rj ≤ rk ∧ rk - rj < k - j)
    (hle : ∀ k v rk, valid k = some (v, rk) → rk ≤ k ∧ rk < 2 ^ L) :
    ∀ k v rk, valid k = some (v, rk) → compactLayers L valid (k - rk) = some (v, rk) := by
  have hind := layerInv_compactLayers valid hmono (fun k v rk h => (hle k v rk h).1) L
  intro k v rk hk
  have h := hind.1 k v rk hk
  rwa [Nat.mod_eq_of_lt (hle k v rk hk).2] at h

/-- **FIPS 203 Diversified Decapsulation Specification Theorem** (specialization of
`PanZk.Pool.LatticeDiversifiedKey.decaps_complete` to `mlkem1024`).
This theorem proves that any valid deterministic ML-KEM-1024 diversified encapsulation
(whose arithmetic, range-check, and compaction gadgets are mechanized above, and whose concrete
circuit output is cross-checked bit-for-bit against Rust FIPS 203 KATs in
`solana_squared_collection::delivery_matches_native_sealing`)
decapsulates cleanly to `(d, K)`. It is a specification-level theorem, not a whole-circuit
refinement proof over all emitted rows of `moveEnvelopeSlab`. -/
theorem move_envelope_opens_to_committed_piece
    (hs : PanZk.Pool.LatticeDiversifiedKey.DivHashes)
    (own : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (w : PanZk.Pool.LatticeDiversifiedKey.Wallet)
    (d m : PqTlsn.Spec.MlKem.Bytes)
    (hv : PanZk.Pool.LatticeDiversifiedKey.validIndex hs w d = true)
    (hdec : PqTlsn.Spec.MlKem.kpkeDecrypt PqTlsn.Spec.MlKem.mlkem1024 w.dk
      (PanZk.Pool.LatticeDiversifiedKey.encaps PqTlsn.Spec.MlKem.mlkem1024 hs
        (PanZk.Pool.LatticeDiversifiedKey.address PqTlsn.Spec.MlKem.mlkem1024 hs own w d) m).2.c = m) :
    let addr := PanZk.Pool.LatticeDiversifiedKey.address PqTlsn.Spec.MlKem.mlkem1024 hs own w d
    let res := PanZk.Pool.LatticeDiversifiedKey.encaps PqTlsn.Spec.MlKem.mlkem1024 hs addr m
    PanZk.Pool.LatticeDiversifiedKey.decaps PqTlsn.Spec.MlKem.mlkem1024 hs own w res.2 =
      some (d, res.1) :=
  PanZk.Pool.LatticeDiversifiedKey.decaps_complete PqTlsn.Spec.MlKem.mlkem1024 hs own hv hdec

/-- Row-level soundness of `requireConst a c`: `⟨0, 0, word a ^^^ const c⟩.Sat w ↔ w a = c`. -/
theorem requireConst_row_sat (w : Nat → BitVec 64) (a : Nat) (c : BitVec 64) :
    (⟨SlabLin.zero, SlabLin.zero, (SlabLin.word a).xor (SlabLin.const c)⟩ : SlabAndRow).Sat w ↔
      w a = c := by
  simp [SlabAndRow.Sat, SlabLin.eval, SlabLin.zero, SlabLin.word, SlabLin.const, SlabLin.xor,
    SlabShiftOp.eval, BitVec.xor_eq_zero_iff]
  exact eq_comm

/-- Row-level soundness of `defMaskW a mask`: `⟨word a, const mask, word dst⟩.Sat w ↔ w dst = w a &&& mask`. -/
theorem maskRow_sat (w : Nat → BitVec 64) (a dst : Nat) (mask : BitVec 64) :
    (⟨SlabLin.word a, SlabLin.const mask, SlabLin.word dst⟩ : SlabAndRow).Sat w ↔
      w dst = w a &&& mask := by
  simp [SlabAndRow.Sat, SlabLin.eval, SlabLin.word, SlabLin.const, SlabShiftOp.eval,
    BitVec.xor_eq_zero_iff]
  exact eq_comm

private theorem bv16_and_8000_of_msb (x : BitVec 16) (h : x.getLsbD 15 = true) :
    x &&& 0x8000#16 = 0x8000#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h15 : i = 15
  · subst h15; simp [h]
  · have hf : (0x8000#16).getLsbD i = false := by
      revert i hi h15
      decide
    simp [hf]

/-- Row-level soundness of the 12-bit canonical ML-KEM-1024 `t_hat` range check used in
`emitUnpackTChecked`: if a witness satisfies the mask-and-pin rows on
`diff = (c0 - 3329) | ((c1 - 3329) << 32)` for 12-bit values `c0, c1 < 4096`, then both
coefficients strictly satisfy FIPS 203 §7.2 `c0 < 3329 ∧ c1 < 3329`. -/
theorem unpackTChecked_rows_enforce_lt_3329
    (w : Nat → BitVec 64) (diff sign : Nat) (c0 c1 : Nat) (hc0 : c0 < 4096) (hc1 : c1 < 4096)
    (hdiff : w diff =
      BitVec.zeroExtend 64 (BitVec.ofNat 16 c0 - 3329#16) |||
      (BitVec.zeroExtend 64 (BitVec.ofNat 16 c1 - 3329#16) <<< 32))
    (hmask : (⟨SlabLin.word diff, SlabLin.const 0x0000800000008000#64, SlabLin.word sign⟩ : SlabAndRow).Sat w)
    (hpin : (⟨SlabLin.zero, SlabLin.zero, (SlabLin.word sign).xor (SlabLin.const 0x0000800000008000#64)⟩ : SlabAndRow).Sat w) :
    c0 < qVal ∧ c1 < qVal := by
  have h1 := (maskRow_sat w diff sign 0x0000800000008000#64).1 hmask
  have h2 := (requireConst_row_sat w sign 0x0000800000008000#64).1 hpin
  have hcomb : w diff &&& 0x0000800000008000#64 = 0x0000800000008000#64 := h1.symm.trans h2
  rw [hdiff] at hcomb
  have hb0 : (BitVec.ofNat 16 c0 - 3329#16).getLsbD 15 = true := by
    have hb := congrArg (fun x => x.getLsbD 15) hcomb
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hb
  have hb1 : (BitVec.ofNat 16 c1 - 3329#16).getLsbD 15 = true := by
    have hb := congrArg (fun x => x.getLsbD 47) hcomb
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hb
  exact ⟨(swar12Lt3329_iff c0 hc0).1 (bv16_and_8000_of_msb _ hb0),
         (swar12Lt3329_iff c1 hc1).1 (bv16_and_8000_of_msb _ hb1)⟩

#assert_std_axioms mulBarrett36Chain_exact mulBarrett39Chain_exact ctMod3329_exact ctMod3329_39_exact
  compressBarrett_exact bitSlicedLt3329_iff swar12Lt3329_iff monotone_compaction_layer_no_collision
  monotone_compaction_sound move_envelope_opens_to_committed_piece
  requireConst_row_sat maskRow_sat unpackTChecked_rows_enforce_lt_3329

/-! ## 3. FIPS 203 ML-KEM-1024 Roots (`ZETAS`) -/

private def bitrev7 (i : Nat) : Nat :=
  let b := fun k => (i >>> k) &&& 1
  (b 0 <<< 6) ||| (b 1 <<< 5) ||| (b 2 <<< 4) ||| (b 3 <<< 3) ||| (b 4 <<< 2) ||| (b 5 <<< 1) ||| b 6

def zetas : Array Nat := Id.run do
  let mut roots := Array.replicate 128 0
  let mut x := 1
  for i in [0:128] do
    roots := roots.set! (bitrev7 i) x
    x := (x * 17) % qVal
  return roots

/-! ## 4. Fast Array-Backed Pure Word-Only `SlabCircuit` Builder (`EmitM`) -/

private inductive SchedItem where
  | flatRow (idx : Nat)
  | blockRange (blk firstInst count stride : Nat)
  deriving Repr

private structure EmitSt where
  nextWord : Nat := 0
  pubWords : Array Nat := #[]
  andRows : Array SlabAndRow := #[]
  blocks : Array UniformRowBlock := #[]
  sched : Array SchedItem := #[]
  consts : Std.HashMap (BitVec 64) Nat := {}

private abbrev EmitM := StateM EmitSt

private def allocWord : EmitM Nat := do
  let s ← get
  let i := s.nextWord
  set { s with nextWord := i + 1 }
  return i

private def allocWords (n : Nat) : EmitM (Array Nat) := do
  let s ← get
  let base := s.nextWord
  set { s with nextWord := base + n }
  return (Array.range n).map (base + ·)

private def pushRow (r : SlabAndRow) : EmitM Unit :=
  modify fun s =>
    let idx := s.andRows.size
    { s with andRows := s.andRows.push r, sched := s.sched.push (.flatRow idx) }

private def pushBlockRange (blk firstInst count stride : Nat) : EmitM Unit :=
  modify fun s => { s with sched := s.sched.push (.blockRange blk firstInst count stride) }

private def markPub (w : Nat) : EmitM Unit :=
  modify fun s => { s with pubWords := s.pubWords.push w }

private def constWord (c : BitVec 64) : EmitM Nat := do
  let s ← get
  match s.consts[c]? with
  | some w => return w
  | none =>
    let w ← allocWord
    pushRow (SlabAndRow.eqLin (SlabLin.const c) (SlabLin.word w))
    modify fun s => { s with consts := s.consts.insert c w }
    return w

private def defLin (L : SlabLin) : EmitM Nat := do
  if L.terms.isEmpty then
    constWord L.constWord
  else if L.constWord == 0#64 then
    match L.terms with
    | [(w, .id)] => return w
    | _ =>
      let dst ← allocWord
      pushRow (SlabAndRow.eqLin L (SlabLin.word dst))
      return dst
  else
    let dst ← allocWord
    pushRow (SlabAndRow.eqLin L (SlabLin.word dst))
    return dst

private def defAnd (A B : SlabLin) : EmitM Nat := do
  let dst ← allocWord
  pushRow ⟨A, B, SlabLin.word dst⟩
  return dst

private def defAndW (a b : Nat) : EmitM Nat := defAnd (SlabLin.word a) (SlabLin.word b)

private def defMaskW (a : Nat) (mask : BitVec 64) : EmitM Nat :=
  defAnd (SlabLin.word a) (SlabLin.const mask)

private def defXorW (a b : Nat) : EmitM Nat :=
  defLin ((SlabLin.word a).xor (SlabLin.word b))

private def defOrW (a b : Nat) : EmitM Nat := do
  let dst ← allocWord
  pushRow ⟨SlabLin.word a, SlabLin.word b, ((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.word dst)⟩
  return dst

private def defMuxL (sel t f : SlabLin) : EmitM Nat := do
  let dst ← allocWord
  pushRow ⟨sel, t.xor f, f.xor (SlabLin.word dst)⟩
  return dst

private def requireZero (L : SlabLin) : EmitM Unit :=
  pushRow ⟨SlabLin.zero, SlabLin.zero, L⟩

private def requireConst (a : Nat) (c : BitVec 64) : EmitM Unit :=
  requireZero ((SlabLin.word a).xor (SlabLin.const c))

private def requireEq (a b : Nat) : EmitM Unit :=
  pushRow (SlabAndRow.eqLin (SlabLin.word a) (SlabLin.word b))

/-- The transparent receiver factors word indices at seven bits. Keep
the low coordinates the same for each copy of a template. Every spare
word gets a scheduled zero equality, including the last copy's tail. -/
private def zeroTail (first count : Nat) : List SlabAndRow :=
  (List.range count).map fun i =>
    SlabAndRow.eqLin (SlabLin.const 0#64) (SlabLin.word (first + i))

/-- Emit `perInst.size` uniform instances of `buildTemplate` as one `UniformRowBlock` (`SLBC` v2).
`shared` words are read with `stride = 0` (zero copies); `perInst[r]` words are wired into instance
`r`'s local input slice via `requireEq`. Keeps `mulRows = []`, `shoutReads = []`, `calls = []` so
the emitted `SLBC` v2 works identically in `LoadedSlabCircuit` and the `TransparentMachine`. -/
private def emitUniformBank
    (shared : Array Nat)
    (perInst : Array (Array Nat))
    (buildTemplate : Array Nat → Array Nat → EmitM (Array Nat)) :
    EmitM (Array (Array Nat)) := do
  let count := perInst.size
  let nShared := shared.size
  let nPer := if count > 0 then perInst[0]!.size else 0
  let sharedLocal := Array.range nShared
  let perLocal := (Array.range nPer).map (· + nShared)
  let (outLocal, tplSt) := (buildTemplate sharedLocal perLocal).run { nextWord := nShared + nPer }
  let nLocal := tplSt.nextWord - (nShared + nPer)
  let stride := (nPer + nLocal + 127) / 128 * 128
  let st ← get
  let base := st.nextWord
  set { st with nextWord := base + count * stride }
  let refs : List BlockRef :=
    (shared.toList.map fun w => BlockRef.affine w 0) ++
    ((List.range stride).map fun k => BlockRef.affine (base + k) stride)
  let blk : UniformRowBlock := {
    count := count
    idxBase := 0
    refs := refs
    templateAndRows := tplSt.andRows.toList ++ zeroTail tplSt.nextWord (stride - nPer - nLocal)
    templateShoutReads := []
  }
  let blkIdx := (← get).blocks.size
  modify fun s => { s with blocks := s.blocks.push blk }
  let mut outs := Array.mkEmpty count
  for r in [0:count] do
    let inp := perInst[r]!
    for k in [0:nPer] do
      requireEq (base + r * stride + k) inp[k]!
    outs := outs.push (outLocal.map fun o =>
      if o < nShared then shared[o]! else base + r * stride + (o - nShared))
  pushBlockRange blkIdx 0 count stride
  return outs

/-- One-row 64-bit addition `dst = a + b` (`sumRow`, scheduled by `sumDefines`). -/
private def defAdd64 (a b : Nat) : EmitM Nat := do
  let dst ← allocWord
  let sa := SlabLin.shift a (.sll 1)
  let sb := SlabLin.shift b (.sll 1)
  let sd := SlabLin.shift dst (.sll 1)
  pushRow ⟨sb.xor sd, sa.xor sd,
    ((sa.xor sb).xor sd).xor (((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.word dst))⟩
  return dst

/-- One-row 64-bit subtraction `dst = a - b = a + (~b) + 1` (`sumRow`, scheduled by `sumDefines`). -/
private def defSub64 (a b : Nat) : EmitM Nat := do
  let dst ← allocWord
  let sa := SlabLin.shift a (.sll 1)
  let snotb := SlabLin.mk 0xFFFFFFFFFFFFFFFE#64 [(b, .sll 1)]
  let notb := (SlabLin.word b).not
  let sd := SlabLin.shift dst (.sll 1)
  pushRow ⟨snotb.xor sd, sa.xor sd,
    ((sa.xor snotb).xor sd).xor (((SlabLin.word a).xor notb).xor ((SlabLin.word dst).xor (SlabLin.const 1#64)))⟩
  return dst

/-- One-row 4×16-bit lane addition `dst = ladd16(a, b)` (`laddRow`). -/
private def defLadd16 (a b : Nat) : EmitM Nat := do
  let dst ← allocWord
  pushRow (laddRow a b 0#64 0#64 dst)
  return dst

/-- One-row 4×16-bit lane subtraction `dst = lsub16(a, b)` (`laddRow`). -/
private def defLsub16 (a b : Nat) : EmitM Nat := do
  let dst ← allocWord
  pushRow (laddRow a b (BitVec.allOnes 64) lane16Ones dst)
  return dst

/-- Emit a `count`-slot `Keccak-f[1600]` `UniformRowBlock` (`stride = 640`), returning
`(blkIdx, slotIn, slotOut)` for slots `0..count`. Zero flat permutation rows! -/
private def allocKeccakFBank (count : Nat) : EmitM (Nat × (Nat → Nat → Nat) × (Nat → Nat → Nat)) := do
  let st0 ← get
  let bankBase := st0.nextWord
  let blkIdx := st0.blocks.size
  set { st0 with nextWord := bankBase + count * 640 }
  let bankBlk : UniformRowBlock := {
    count := count
    idxBase := 0
    refs := (List.range 640).map fun k => BlockRef.affine (bankBase + k) 640
    templateAndRows := emitKeccakF 0 ++ zeroTail 625 15
    templateShoutReads := []
  }
  modify fun s => { s with blocks := s.blocks.push bankBlk }
  return (blkIdx,
          fun slot lane => bankBase + slot * 640 + lane,
          fun slot lane => bankBase + slot * 640 + 600 + lane)

/-- Emit a `count`-slot `TurboSHAKE12` `UniformRowBlock` (`stride = 384`), returning
`(blkIdx, bankBase, slotIn, slotOut)`. Zero flat permutation rows! -/
private def allocTurbo12Bank (count : Nat) : EmitM (Nat × Nat × (Nat → Nat → Nat) × (Nat → Nat → Nat)) := do
  let st0 ← get
  let bankBase := st0.nextWord
  let blkIdx := st0.blocks.size
  set { st0 with nextWord := bankBase + count * 384 }
  let bankBlk : UniformRowBlock := {
    count := count
    idxBase := 0
    refs := (List.range 384).map fun k => BlockRef.affine (bankBase + k) 384
    templateAndRows := emitTurboShake12OneBlock 0 ++ zeroTail 325 59
    templateShoutReads := []
  }
  modify fun s => { s with blocks := s.blocks.push bankBlk }
  return (blkIdx, bankBase,
          fun slot lane => bankBase + slot * 384 + lane,
          fun slot lane => bankBase + slot * 384 + 300 + lane)

/-- Inline 24-round `Keccak-f[1600]` (`600` pure `SlabAndRow`s, used inside `UniformRowBlock` templates). -/
private def defKeccakF (ins : Array Nat) : EmitM (Array Nat) := do
  let base := (← get).nextWord
  let _ ← allocWords 625
  for j in [0:25] do
    pushRow (SlabAndRow.eqLin (SlabLin.word ins[j]!) (SlabLin.word (base + j)))
  for r in emitKeccakF base do
    pushRow r
  return (Array.range 25).map (base + 600 + ·)

/-! ## 5. Keccak-f[1600] & TurboSHAKE256 Sponge Gadgets -/

private def digest50OfState (st : Array Nat) : EmitM (Array Nat) := do
  let w6 ← defMaskW st[6]! 0xFFFF#64
  return #[st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, w6]

/-- Wire a 1-block TurboSHAKE12 sponge into `slot` of a pre-allocated `TurboSHAKE12` bank. -/
private def wireTurbo12OneBlock (blkIdx : Nat) (slotIn slotOut : Nat → Nat → Nat) (slot : Nat)
    (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8) : EmitM (Array Nat) := do
  for j in [0:25] do
    let rhs := if j < 17 then absorbLinAt pfx msgWords domain 135 j else SlabLin.zero
    pushRow (SlabAndRow.eqLin rhs (SlabLin.word (slotIn slot j)))
  pushBlockRange blkIdx slot 1 384
  return (Array.range 25).map (slotOut slot ·)

/-- Wire a multi-block `TurboSHAKE256` 50-byte digest into `nBlocks` consecutive slots of a
`TurboSHAKE12` `UniformRowBlock` (`stride = 384`), matching `PanZk.Keccak.TurboShake50Slab.allRows`
bit-for-bit with ZERO flat permutation rows! -/
private def emitTurbo50MultiBank (pfx : List UInt8) (msgWords : List Nat) : EmitM (Array Nat) := do
  let len := pfx.length + 8 * msgWords.length
  let nBlocks := len / 136 + 1
  let last := 136 * (len / 136) + 135
  let (blkIdx, bankBase, slotIn, slotOut) ← allocTurbo12Bank nBlocks
  for k in [0:nBlocks] do
    let prev : Option Nat := if k == 0 then none else some (bankBase + 384 * (k - 1))
    for j in [0:25] do
      let rhs := PanZk.Keccak.TurboShake50Slab.startLin pfx [] msgWords last k prev j
      pushRow (SlabAndRow.eqLin (SlabLin.word (slotIn k j)) rhs)
    pushBlockRange blkIdx k 1 384
  let outBase := nBlocks - 1
  let w6 ← defMaskW (slotOut outBase 6) 0xFFFF#64
  return #[slotOut outBase 0, slotOut outBase 1, slotOut outBase 2, slotOut outBase 3,
           slotOut outBase 4, slotOut outBase 5, w6]

/-- Wire `SHA3-256(1584 B)` into slots `firstSlot .. firstSlot + 11` of a `Keccak-f[1600]` bank. -/
private def wireSha3_256_1584 (blkIdx : Nat) (slotIn slotOut : Nat → Nat → Nat) (firstSlot : Nat)
    (toWords : Array Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  let mut st : Array Nat := Array.replicate 25 zw
  for blk in [0:11] do
    let s := firstSlot + blk
    for j in [0:25] do
      if j < 17 then
        let x ← defXorW st[j]! toWords[17 * blk + j]!
        requireEq (slotIn s j) x
      else
        requireEq (slotIn s j) st[j]!
    pushBlockRange blkIdx s 1 640
    st := (Array.range 25).map (slotOut s ·)
  let finSlot := firstSlot + 11
  for j in [0:25] do
    let w ←
      if j < 11 then defXorW st[j]! toWords[187 + j]!
      else if j == 11 then defLin ((SlabLin.word st[11]!).xor (SlabLin.const 0x06#64))
      else if j == 16 then defLin ((SlabLin.word st[16]!).xor (SlabLin.const 0x8000000000000000#64))
      else pure st[j]!
    requireEq (slotIn finSlot j) w
  pushBlockRange blkIdx finSlot 1 640
  return #[slotOut finSlot 0, slotOut finSlot 1, slotOut finSlot 2, slotOut finSlot 3]

private def wireSha3_512_64 (blkIdx : Nat) (slotIn slotOut : Nat → Nat → Nat) (slot : Nat)
    (mWords hWords : Array Nat) : EmitM (Array Nat × Array Nat) := do
  let zw ← constWord 0#64
  let pad8 ← constWord 0x8000000000000006#64
  for i in [0:4] do requireEq (slotIn slot i) mWords[i]!
  for i in [0:4] do requireEq (slotIn slot (4 + i)) hWords[i]!
  requireEq (slotIn slot 8) pad8
  for i in [9:25] do requireEq (slotIn slot i) zw
  pushBlockRange blkIdx slot 1 640
  return (#[slotOut slot 0, slotOut slot 1, slotOut slot 2, slotOut slot 3],
          #[slotOut slot 4, slotOut slot 5, slotOut slot 6, slotOut slot 7])

private def wireShake256OneBlock (blkIdx : Nat) (slotIn slotOut : Nat → Nat → Nat) (slot : Nat)
    (pfx : List UInt8) (msgWords : List Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  for j in [0:25] do
    if j < 17 then
      let w ← defLin (absorbLinAt pfx msgWords 0x1F 135 j)
      requireEq (slotIn slot j) w
    else
      requireEq (slotIn slot j) zw
  pushBlockRange blkIdx slot 1 640
  return (Array.range 25).map (slotOut slot ·)

/-- Wire all `16 × 5 = 80` `SHAKE128` matrix `A` permutations into `5` contiguous 16-wide
waves inside the shared `Keccak-f[1600]` bank (`firstSlot .. firstSlot + 79`), eliminating the
`3,000`-row duplicated `emitShake128MatrixTag` template and emitting only 5 compact `kind = 15`
loops (`count = 16`)! -/
private def wireShake128Matrix16 (blkIdx : Nat) (slotIn slotOut : Nat → Nat → Nat) (firstSlot : Nat)
    (rho : Array Nat) : EmitM (Array (Array Nat)) := do
  let zw ← constWord 0#64
  let pad20 ← constWord 0x8000000000000000#64
  let mut outs : Array (Array Nat) := Array.replicate 16 (Array.mkEmpty 96)
  -- Wave 0 (slots firstSlot .. firstSlot + 15): absorb `(rho, i || (j << 8) || (0x1F << 16))`
  for idx in [0:16] do
    let i := idx / 4
    let j := idx % 4
    let tag4 ← constWord (BitVec.ofNat 64 (i ||| (j <<< 8) ||| (0x1F <<< 16)))
    let s := firstSlot + idx
    for k in [0:4] do requireEq (slotIn s k) rho[k]!
    requireEq (slotIn s 4) tag4
    for k in [5:20] do requireEq (slotIn s k) zw
    requireEq (slotIn s 20) pad20
    for k in [21:25] do requireEq (slotIn s k) zw
  pushBlockRange blkIdx firstSlot 16 640
  for idx in [0:16] do
    let s := firstSlot + idx
    let mut o := outs[idx]!
    for k in [0:21] do o := o.push (slotOut s k)
    outs := outs.set! idx o
  -- Waves 1..4 (each 16 parallel slots): chain state from previous wave
  for wave in [1:5] do
    let prevBase := firstSlot + 16 * (wave - 1)
    let curBase := firstSlot + 16 * wave
    for idx in [0:16] do
      for k in [0:25] do
        requireEq (slotIn (curBase + idx) k) (slotOut (prevBase + idx) k)
    pushBlockRange blkIdx curBase 16 640
    let take := if wave < 4 then 21 else 12
    for idx in [0:16] do
      let s := curBase + idx
      let mut o := outs[idx]!
      for k in [0:take] do o := o.push (slotOut s k)
      outs := outs.set! idx o
  return outs

private def emitShake128MatrixTag (rho : Array Nat) (tag4 : Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  let pad20 ← constWord 0x8000000000000000#64
  let mut inp := Array.mkEmpty 25
  for i in [0:4] do inp := inp.push rho[i]!
  inp := inp.push tag4
  for _ in [5:20] do inp := inp.push zw
  inp := inp.push pad20
  for _ in [21:25] do inp := inp.push zw
  let mut out := Array.mkEmpty 96
  let mut st := inp
  for blk in [0:5] do
    st ← defKeccakF st
    let take := if blk < 4 then 21 else 12
    for j in [0:take] do
      out := out.push st[j]!
  return out

/-! ## 6. Zero-`mulRow` 2-Lane Modular Arithmetic (`q = 3329`) -/

private def cQ2 : BitVec 64 := 0x00000D0100000D01#64
private def cSign2 : BitVec 64 := 0x0000800000008000#64

private def fqAdd2 (a b : Nat) : EmitM Nat := do
  let s ← defLadd16 a b
  let q2 ← constWord cQ2
  let diff ← defLsub16 s q2
  let u ← defMaskW diff cSign2
  let addBack ← defLin
    ((SlabLin.shift u (.srl 4)).xor
      ((SlabLin.shift u (.srl 5)).xor
        ((SlabLin.shift u (.srl 7)).xor (SlabLin.shift u (.srl 15)))))
  defLadd16 diff addBack

private def fqSub2 (a b : Nat) : EmitM Nat := do
  let diff ← defLsub16 a b
  let u ← defMaskW diff cSign2
  let addBack ← defLin
    ((SlabLin.shift u (.srl 4)).xor
      ((SlabLin.shift u (.srl 5)).xor
        ((SlabLin.shift u (.srl 7)).xor (SlabLin.shift u (.srl 15)))))
  defLadd16 diff addBack

/-- Compute `q * 3329` from `q` (`(q << 11) + (q << 10) + (q << 8) + q`). 3 `sumRow`s. -/
private def mul3329 (q : Nat) : EmitM Nat := do
  let q11 ← defLin (SlabLin.shift q (.sll 11))
  let q10 ← defLin (SlabLin.shift q (.sll 10))
  let q8  ← defLin (SlabLin.shift q (.sll 8))
  let s1 ← defAdd64 q11 q10
  let s2 ← defAdd64 s1 q8
  defAdd64 s2 q

/-- 5-row exact multiplication `z * 20_642_679` (`mulBarrett36Chain_exact`). Zero `mulRows`! -/
private def mulBarrett36 (z : Nat) : EmitM Nat := do
  let z2 ← defLin (SlabLin.shift z (.sll 2))
  let t5 ← defAdd64 z z2
  let z3 ← defLin (SlabLin.shift z (.sll 3))
  let t9 ← defAdd64 z z3
  let t5_22 ← defLin (SlabLin.shift t5 (.sll 22))
  let t5_16 ← defLin (SlabLin.shift t5 (.sll 16))
  let a ← defSub64 t5_22 t5_16
  let t9_7 ← defLin (SlabLin.shift t9 (.sll 7))
  let b ← defAdd64 t9 t9_7
  defSub64 a b

/-- 6-row exact multiplication `z * 165_141_429` (`mulBarrett39Chain_exact`). Zero `mulRows`! -/
private def mulBarrett39 (z : Nat) : EmitM Nat := do
  let z2 ← defLin (SlabLin.shift z (.sll 2))
  let t5 ← defAdd64 z z2
  let z3 ← defLin (SlabLin.shift z (.sll 3))
  let t9 ← defAdd64 z z3
  let t5_25 ← defLin (SlabLin.shift t5 (.sll 25))
  let t5_19 ← defLin (SlabLin.shift t5 (.sll 19))
  let hi ← defSub64 t5_25 t5_19
  let t9_10 ← defLin (SlabLin.shift t9 (.sll 10))
  let t5_4 ← defLin (SlabLin.shift t5 (.sll 4))
  let lo ← defAdd64 t9_10 t5_4
  let d ← defSub64 hi lo
  defAdd64 d t5

/-- Exact Barrett reduction modulo `3329` for `z < 41_000_000` (`ctMod3329_exact`). Zero `mulRows`! -/
private def barrettMod3329 (z : Nat) : EmitM Nat := do
  let prod ← mulBarrett36 z
  let q ← defLin (SlabLin.shift prod (.srl 36))
  let q3329 ← mul3329 q
  defSub64 z q3329

/-- Exact Barrett reduction modulo `3329` for `z < 168_000_000` (`ctMod3329_39_exact`). Zero `mulRows`! -/
private def barrett39Mod3329 (z : Nat) : EmitM Nat := do
  let prod ← mulBarrett39 z
  let q ← defLin (SlabLin.shift prod (.srl 39))
  let q3329 ← mul3329 q
  defSub64 z q3329

/-- Multiply a 2-lane word `w = c0 | (c1 << 32)` (`c_i < 3329`) by positive 12-bit constant `zeta < 3329`
using pure binary shift-and-add (zero cross-lane carry since `zeta * c_i < 2^24 < 2^32`). -/
private def mulConst12PairRaw (zeta : Nat) (w : Nat) : EmitM Nat := do
  let mut acc? : Option Nat := none
  for b in [0:12] do
    if ((zeta >>> b) &&& 1) != 0 then
      let term ← if b == 0 then pure w else defLin (SlabLin.shift w (.sll (UInt8.ofNat b)))
      acc? ← match acc? with
        | none => pure (some term)
        | some a => pure (some (← defAdd64 a term))
  match acc? with
  | some a => pure a
  | none => constWord 0#64

/-- Multiply a 2-lane word `w = c0 | (c1 << 32)` by scalar constant `zeta < 3329` modulo `3329`. -/
private def fqMulConst2 (zeta : Nat) (w : Nat) (lastLayer : Bool := false) : EmitM Nat := do
  let base := (← get).nextWord
  let prod ← mulConst12PairRaw zeta w
  -- A butterfly has 39 fixed reduction rows and 9 addition/subtraction
  -- rows. The final scaling has no butterfly. Keep the varying shift-and-add
  -- prefix, together with those fixed rows, a multiple of 64.
  let n := (← get).nextWord - base + (if lastLayer then 39 else 48)
  let spare := (64 - n % 64) % 64
  let first := (← get).nextWord
  let _ ← allocWords spare
  for row in zeroTail first spare do pushRow row
  let p0 ← defMaskW prod 0xFFFFFFFF#64
  let p1 ← defLin (SlabLin.shift prod (.srl 32))
  let r0 ← barrettMod3329 p0
  let r1 ← barrettMod3329 p1
  defLin ((SlabLin.word r0).xor (SlabLin.shift r1 (.sll 32)))

/-- Multiply a single 12-bit word `x < 3329` by constant `c < 3329` (no reduction, result `< 11.1M`). -/
private def mulConst12Scalar (c : Nat) (x : Nat) : EmitM Nat := mulConst12PairRaw c x

/-! ## 7. Bit-Sliced `SampleNTT` (`512` -> `256` Monotone Compaction) -/

private def extract12From3 (w0 w1 w2 : Nat) (r : Nat) : EmitM Nat := do
  let bitOff := 12 * r
  let wordIdx := bitOff / 64
  let subOff := bitOff % 64
  let wA := if wordIdx == 0 then w0 else if wordIdx == 1 then w1 else w2
  if subOff + 12 ≤ 64 then
    let sh := if subOff == 0 then SlabLin.word wA else SlabLin.shift wA (.srl (UInt8.ofNat subOff))
    defAnd sh (SlabLin.const 0xFFF#64)
  else
    let loBits := 64 - subOff
    let hiBits := 12 - loBits
    let wB := if wordIdx == 0 then w1 else w2
    let loPart ← defAnd (SlabLin.shift wA (.srl (UInt8.ofNat subOff)))
      (SlabLin.const (BitVec.ofNat 64 ((1 <<< loBits) - 1)))
    let hiPart ← defAnd (SlabLin.word wB)
      (SlabLin.const (BitVec.ofNat 64 ((1 <<< hiBits) - 1)))
    defLin ((SlabLin.word loPart).xor (SlabLin.shift hiPart (.sll (UInt8.ofNat loBits))))

private def swarTranspose16 (ws : Array Nat) : EmitM (Array Nat) := do
  let mut a := ws
  let stages : List (Nat × UInt8 × BitVec 64) := [
    (1, 1, 0x5555555555555555#64),
    (2, 2, 0x3333333333333333#64),
    (4, 4, 0x0F0F0F0F0F0F0F0F#64),
    (8, 8, 0x00FF00FF00FF00FF#64)
  ]
  for (step, shift, mask) in stages do
    let mut base := 0
    while base < 16 do
      for i in [0:step] do
        let x := a[base + i]!
        let y := a[base + i + step]!
        let t ← defAnd ((SlabLin.shift x (.srl shift)).xor (SlabLin.word y)) (SlabLin.const mask)
        let x' ← defLin ((SlabLin.word x).xor (SlabLin.shift t (.sll shift)))
        let y' ← defXorW y t
        a := a.set! (base + i) x'
        a := a.set! (base + i + step) y'
      base := base + 2 * step
  return a

private def bsAdd (a b : Array Nat) (cin : Option Nat := none) : EmitM (Array Nat × Nat) := do
  let zw ← constWord 0#64
  let mut out := Array.mkEmpty a.size
  let mut c? := cin
  for i in [0:a.size] do
    let ai := a[i]!
    let bi := b[i]!
    match c? with
    | none =>
      let s ← defXorW ai bi
      let c ← defAndW ai bi
      out := out.push s
      c? := some c
    | some c =>
      let axb ← defXorW ai bi
      let s ← defXorW axb c
      let ab ← defAndW ai bi
      let cab ← defAndW c axb
      let c' ← defOrW ab cab
      out := out.push s
      c? := some c'
  return (out, c?.getD zw)

private def bsSubConst9 (constK : Array (BitVec 64)) (b : Array Nat) : EmitM (Array Nat) := do
  let ones ← constWord (BitVec.allOnes 64)
  let mut aW := Array.mkEmpty 9
  let mut nb := Array.mkEmpty 9
  for i in [0:9] do
    aW := aW.push (← constWord constK[i]!)
    nb := nb.push (← defLin (SlabLin.word b[i]!).not)
  let (out, _) ← bsAdd aW nb (some ones)
  return out

private def constIndexPlanes (w : Nat) : Array (BitVec 64) :=
  let all1 := BitVec.allOnes 64
  #[
    0xAAAAAAAAAAAAAAAA#64,
    0xCCCCCCCCCCCCCCCC#64,
    0xF0F0F0F0F0F0F0F0#64,
    0xFF00FF00FF00FF00#64,
    0xFFFF0000FFFF0000#64,
    0xFFFFFFFF00000000#64,
    if (w &&& 1) != 0 then all1 else 0#64,
    if (w &&& 2) != 0 then all1 else 0#64,
    if (w &&& 4) != 0 then all1 else 0#64
  ]

private def exclPrefixSum512 (v : Array Nat) : EmitM (Array (Array Nat)) := do
  let zw ← constWord 0#64
  let mut wordSums : Array (Array Nat) := Array.mkEmpty 8
  let mut wordTotals : Array (Array Nat) := Array.mkEmpty 8
  for w in [0:8] do
    let x ← defLin (SlabLin.shift v[w]! (.sll 1))
    let mut cur : Array Nat := #[x]
    for d in [0:6] do
      let sh := UInt8.ofNat (1 <<< d)
      let mut shifted := Array.mkEmpty cur.size
      for p in cur do
        shifted := shifted.push (← defLin (SlabLin.shift p (.sll sh)))
      let (sum, carry) ← bsAdd cur shifted none
      cur := if sum.size < 6 then sum.push carry else sum
    let mut c ← defLin (SlabLin.shift v[w]! (.sar 63))
    let mut tot := Array.mkEmpty 7
    for i in [0:6] do
      let bi ← defLin (SlabLin.shift cur[i]! (.sar 63))
      tot := tot.push (← defXorW bi c)
      c ← defAndW bi c
    tot := tot.push c
    wordSums := wordSums.push cur
    wordTotals := wordTotals.push tot
  let mut running : Array Nat := Array.replicate 9 zw
  let mut acc : Array (Array Nat) := Array.replicate 9 (Array.replicate 8 zw)
  for w in [0:8] do
    let ws9 := wordSums[w]! ++ #[zw, zw, zw]
    let (res, _) ← bsAdd ws9 running none
    for b in [0:9] do
      acc := acc.set! b (acc[b]!.set! w res[b]!)
    if w < 7 then
      let wt9 := wordTotals[w]! ++ #[zw, zw]
      let (running', _) ← bsAdd running wt9 none
      running := running'
  return acc

private def shr512Lin (arr : Array Nat) (s : Nat) (i : Nat) : SlabLin :=
  let ws := s / 64
  let bs := s % 64
  if i + ws ≥ 8 then SlabLin.zero
  else
    let lo := if bs == 0 then SlabLin.word arr[i + ws]!
              else SlabLin.shift arr[i + ws]! (.srl (UInt8.ofNat bs))
    if bs > 0 && i + ws + 1 < 8 then
      lo.xor (SlabLin.shift arr[i + ws + 1]! (.sll (UInt8.ofNat (64 - bs))))
    else lo

/-- Small-stride (`~550` words) 12-word chunk extractor + SWAR transpose for `SampleNTT` (128 instances). -/
private def emitSampleNttExtractChunk (chunk12 : Array Nat) : EmitM (Array Nat) := do
  let mut ws16 := Array.mkEmpty 16
  for r in [0:16] do
    let x0 ← extract12From3 chunk12[0]! chunk12[1]! chunk12[2]! r
    let x1 ← extract12From3 chunk12[3]! chunk12[4]! chunk12[5]! r
    let x2 ← extract12From3 chunk12[6]! chunk12[7]! chunk12[8]! r
    let x3 ← extract12From3 chunk12[9]! chunk12[10]! chunk12[11]! r
    let packed ← defLin
      ((SlabLin.word x0).xor
        ((SlabLin.shift x1 (.sll 16)).xor
          ((SlabLin.shift x2 (.sll 32)).xor (SlabLin.shift x3 (.sll 48)))))
    ws16 := ws16.push packed
  let tr ← swarTranspose16 ws16
  return tr.extract 0 12

/-- Compact 512 bit-sliced 12-bit candidates (`96 = 12 * 8` plane words) to 256 valid `< 3329`
candidates (`48 = 12 * 4` plane words), enforcing that at least 256 valid candidates exist. -/
private def emitSampleNttCompact (planesFlat : Array Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  let planes : Array (Array Nat) := (Array.range 12).map fun p =>
    planesFlat.extract (8 * p) (8 * (p + 1))
  let mut valid := Array.mkEmpty 8
  for w in [0:8] do
    let mut low := planes[0]![w]!
    for p in [1:8] do
      low ← defOrW low planes[p]![w]!
    let b8low ← defAndW planes[8]![w]! low
    let b9or ← defOrW planes[9]![w]! b8low
    let b1011 ← defAndW planes[11]![w]! planes[10]![w]!
    let ge ← defAndW b1011 b9or
    valid := valid.push (← defLin (SlabLin.word ge).not)
  let acc ← exclPrefixSum512 valid
  let mut curV := Array.mkEmpty 8
  let mut curR : Array (Array Nat) := Array.replicate 9 (Array.replicate 8 zw)
  for w in [0:8] do
    let kv ← defAnd (SlabLin.word valid[w]!) (SlabLin.word acc[8]![w]!).not
    curV := curV.push kv
    let accW := (Array.range 9).map (fun b => acc[b]![w]!)
    let rw ← bsSubConst9 (constIndexPlanes w) accW
    for b in [0:9] do
      curR := curR.set! b (curR[b]!.set! w rw[b]!)
  let mut curP := planes
  for b in [0:9] do
    let s := 1 <<< b
    let mut take := Array.mkEmpty 8
    let mut newV := Array.mkEmpty 8
    for w in [0:8] do
      let sv := shr512Lin curV s w
      let srb := shr512Lin curR[b]! s w
      let tw ← defAnd sv srb
      let stay ← defAnd (SlabLin.word curV[w]!) (SlabLin.word curR[b]![w]!).not
      let nv ← defXorW tw stay
      take := take.push tw
      newV := newV.push nv
    let mut newP : Array (Array Nat) := Array.replicate 12 (Array.replicate 8 zw)
    for p in [0:12] do
      for w in [0:8] do
        let sp := shr512Lin curP[p]! s w
        let np ← defMuxL (SlabLin.word take[w]!) sp (SlabLin.word curP[p]![w]!)
        newP := newP.set! p (newP[p]!.set! w np)
    let mut newR := curR
    for rb in [b + 1:9] do
      for w in [0:8] do
        let sr := shr512Lin curR[rb]! s w
        let nr ← defMuxL (SlabLin.word take[w]!) sr (SlabLin.word curR[rb]![w]!)
        newR := newR.set! rb (newR[rb]!.set! w nr)
    curV := newV
    curP := newP
    curR := newR
  for w in [0:4] do
    requireConst curV[w]! (BitVec.allOnes 64)
  let mut out := Array.mkEmpty 48
  for chunk in [0:4] do
    for p in [0:12] do
      out := out.push curP[p]![chunk]!
  return out

/-- Small-stride (`~550` words) reverse SWAR transpose + pair packer for `SampleNTT` (64 instances). -/
private def emitSampleNttUnpackChunk (planes12 : Array Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  let mut pl16 := planes12
  for _ in [12:16] do pl16 := pl16.push zw
  let ws16 ← swarTranspose16 pl16
  let mut c64 := Array.replicate 64 zw
  for r in [0:16] do
    let wr := ws16[r]!
    c64 := c64.set! r        (← defMaskW wr 0xFFF#64)
    c64 := c64.set! (r + 16) (← defAnd (SlabLin.shift wr (.srl 16)) (SlabLin.const 0xFFF#64))
    c64 := c64.set! (r + 32) (← defAnd (SlabLin.shift wr (.srl 32)) (SlabLin.const 0xFFF#64))
    c64 := c64.set! (r + 48) (← defAnd (SlabLin.shift wr (.srl 48)) (SlabLin.const 0xFFF#64))
  let mut out := Array.mkEmpty 32
  for k in [0:32] do
    out := out.push (← defLin ((SlabLin.word c64[2 * k]!).xor (SlabLin.shift c64[2 * k + 1]! (.sll 32))))
  return out

/-! ## 8. `t_hat` Check, `CBD_2`, `NTT`, `InvNTT`, Precomputed `y` Dot-Product, `Compress` -/

private def emitUnpackTChecked (words48 : Array Nat) : EmitM (Array Nat) := do
  let q2 ← constWord cQ2
  let mut poly := Array.mkEmpty 128
  for grp in [0:16] do
    let w0 := words48[3 * grp]!
    let w1 := words48[3 * grp + 1]!
    let w2 := words48[3 * grp + 2]!
    for k in [0:8] do
      let c0 ← extract12From3 w0 w1 w2 (2 * k)
      let c1 ← extract12From3 w0 w1 w2 (2 * k + 1)
      let pair ← defLin ((SlabLin.word c0).xor (SlabLin.shift c1 (.sll 32)))
      let diff ← defLsub16 pair q2
      let sign ← defMaskW diff cSign2
      requireConst sign cSign2
      poly := poly.push pair
  return poly

private def emitSampleCbd2Tag (rWords : Array Nat) (tag4 : Nat) : EmitM (Array Nat) := do
  let zw ← constWord 0#64
  let pad16 ← constWord 0x8000000000000000#64
  let mut inp := Array.mkEmpty 25
  for i in [0:4] do inp := inp.push rWords[i]!
  inp := inp.push tag4
  for _ in [5:16] do inp := inp.push zw
  inp := inp.push pad16
  for _ in [17:25] do inp := inp.push zw
  let out ← defKeccakF inp
  let m1 := 0x1111111111111111#64
  let mut poly := Array.mkEmpty 128
  for wIdx in [0:16] do
    let w := out[wIdx]!
    let b0 ← defMaskW w m1
    let b1 ← defAnd (SlabLin.shift w (.srl 1)) (SlabLin.const m1)
    let b2 ← defAnd (SlabLin.shift w (.srl 2)) (SlabLin.const m1)
    let b3 ← defAnd (SlabLin.shift w (.srl 3)) (SlabLin.const m1)
    let aCarry ← defAndW b0 b1
    let bCarry ← defAndW b2 b3
    let aAll ← defLin (((SlabLin.word b0).xor (SlabLin.word b1)).xor (SlabLin.shift aCarry (.sll 1)))
    let bAll ← defLin (((SlabLin.word b2).xor (SlabLin.word b3)).xor (SlabLin.shift bCarry (.sll 1)))
    for k in [0:8] do
      let s0 := UInt8.ofNat (8 * k)
      let s1 := UInt8.ofNat (8 * k + 4)
      let a0 ← defAnd (if s0 == 0 then SlabLin.word aAll else SlabLin.shift aAll (.srl s0)) (SlabLin.const 0x3#64)
      let a1 ← defAnd (SlabLin.shift aAll (.srl s1)) (SlabLin.const 0x3#64)
      let b0' ← defAnd (if s0 == 0 then SlabLin.word bAll else SlabLin.shift bAll (.srl s0)) (SlabLin.const 0x3#64)
      let b1' ← defAnd (SlabLin.shift bAll (.srl s1)) (SlabLin.const 0x3#64)
      let aPair ← defLin ((SlabLin.word a0).xor (SlabLin.shift a1 (.sll 32)))
      let bPair ← defLin ((SlabLin.word b0').xor (SlabLin.shift b1' (.sll 32)))
      poly := poly.push (← fqSub2 aPair bPair)
  return poly

private def emitNtt (pIn : Array Nat) : EmitM (Array Nat) := do
  let _ ← constWord cQ2
  let mut p := pIn
  let mut k := 1
  for layer in [0:7] do
    let halfLen := 1 <<< (6 - layer)
    let mut start := 0
    while start < 128 do
      let zeta := zetas[k]!
      k := k + 1
      for j in [start:start + halfLen] do
        let t ← fqMulConst2 zeta p[j + halfLen]!
        let a := p[j]!
        p := p.set! (j + halfLen) (← fqSub2 a t)
        p := p.set! j (← fqAdd2 a t)
      start := start + 2 * halfLen
  return p

private def emitInvNtt (pIn : Array Nat) : EmitM (Array Nat) := do
  let _ ← constWord cQ2
  let mut p := pIn
  let mut k := 127
  for layer in [0:7] do
    let halfLen := 1 <<< layer
    let mut start := 0
    while start < 128 do
      let zeta := zetas[k]!
      k := k - 1
      for j in [start:start + halfLen] do
        let a := p[j]!
        let b := p[j + halfLen]!
        p := p.set! j (← fqAdd2 a b)
        let d ← fqSub2 b a
        p := p.set! (j + halfLen) (← fqMulConst2 zeta d)
      start := start + 2 * halfLen
  for j in [0:128] do
    p := p.set! j (← fqMulConst2 3303 p[j]! true)
  return p

/-- Multiply 2-lane word `aPair = a0 | (a1 << 32)` by 12-bit scalar given its 12 broadcast masks
`ym[0..12]`, returning `(a0 * y) | ((a1 * y) << 32)` (23 pure `SlabAndRow`s, zero `mulRows`). -/
private def mulPairByMasks (aPair : Nat) (ym : Array Nat) : EmitM Nat := do
  let mut acc ← defAndW ym[0]! aPair
  for b in [1:12] do
    let term ← defAnd (SlabLin.word ym[b]!) (SlabLin.shift aPair (.sll (UInt8.ofNat b)))
    acc ← defAdd64 acc term
  return acc

/-- Compact `128`-instance fused `BaseCaseMultiply` across all `5` inner-product rows (`A^T y` and
`t^T y`) at pair index `k ∈ 0..128`:
* `per[0..20]`  = `rows5[rIdx][j][k]` for `rIdx ∈ 0..5, j ∈ 0..4` (`20` words)
* `per[20..24]` = `yHat[j][k]` for `j ∈ 0..4` (`4` words)
* `per[24]`     = `gamma_k < 3329` (`1` word)
Computes `yMasks[0..4]` and `gammaMasks` ONCE inside the template (eliminating `~92,000` flat copy
rows!) and returns the 5 fully reduced packed pair outputs `#[dot_r0, ..., dot_r4]`. -/
private def emitDot5AtK (per : Array Nat) : EmitM (Array Nat) := do
  let mut yM0 := Array.mkEmpty 4
  let mut yM1 := Array.mkEmpty 4
  for j in [0:4] do
    let yw := per[20 + j]!
    let mut m0 := Array.mkEmpty 12
    let mut m1 := Array.mkEmpty 12
    for b in [0:12] do
      let sh0 ← defLin (SlabLin.shift yw (.sll (UInt8.ofNat (63 - b))))
      m0 := m0.push (← defLin (SlabLin.shift sh0 (.sar 63)))
      let sh1 ← defLin (SlabLin.shift yw (.sll (UInt8.ofNat (31 - b))))
      m1 := m1.push (← defLin (SlabLin.shift sh1 (.sar 63)))
    yM0 := yM0.push m0
    yM1 := yM1.push m1
  let gw := per[24]!
  let mut gm := Array.mkEmpty 12
  for b in [0:12] do
    let shg ← defLin (SlabLin.shift gw (.sll (UInt8.ofNat (63 - b))))
    gm := gm.push (← defLin (SlabLin.shift shg (.sar 63)))
  let mut out := Array.mkEmpty 5
  for rIdx in [0:5] do
    let mut p0s := Array.mkEmpty 4
    let mut p1s := Array.mkEmpty 4
    for j in [0:4] do
      let aj := per[4 * rIdx + j]!
      p0s := p0s.push (← mulPairByMasks aj yM0[j]!)
      p1s := p1s.push (← mulPairByMasks aj yM1[j]!)
    let s0_01 ← defAdd64 p0s[0]! p0s[1]!
    let s0_23 ← defAdd64 p0s[2]! p0s[3]!
    let s0Sum ← defAdd64 s0_01 s0_23
    let s1_01 ← defAdd64 p1s[0]! p1s[1]!
    let s1_23 ← defAdd64 p1s[2]! p1s[3]!
    let s1Sum ← defAdd64 s1_01 s1_23
    let sumA0Y0 ← defMaskW s0Sum 0xFFFFFFFF#64
    let sumA1Y0 ← defLin (SlabLin.shift s0Sum (.srl 32))
    let sumA0Y1 ← defMaskW s1Sum 0xFFFFFFFF#64
    let sumA1Y1 ← defLin (SlabLin.shift s1Sum (.srl 32))
    let sumP1 ← defAdd64 sumA1Y0 sumA0Y1
    let rA0Y0 ← barrett39Mod3329 sumA0Y0
    let rA1Y1 ← barrett39Mod3329 sumA1Y1
    let p1 ← barrett39Mod3329 sumP1
    let gA1Y1 ← mulPairByMasks rA1Y1 gm
    let p0Raw ← defAdd64 rA0Y0 gA1Y1
    let p0 ← barrettMod3329 p0Raw
    out := out.push (← defLin ((SlabLin.word p0).xor (SlabLin.shift p1 (.sll 32))))
  return out

private def emitDecompress1 (mWords : Array Nat) : EmitM (Array Nat) := do
  let mut poly := Array.mkEmpty 128
  for k in [0:128] do
    let mw := mWords[k / 32]!
    let s0 := UInt8.ofNat (2 * (k % 32))
    let s1 := UInt8.ofNat (2 * (k % 32) + 1)
    let b0 ← defAnd (if s0 == 0 then SlabLin.word mw else SlabLin.shift mw (.srl s0)) (SlabLin.const 1#64)
    let b1 ← defAnd (SlabLin.shift mw (.srl s1)) (SlabLin.const 1#64)
    let b ← defLin ((SlabLin.word b0).xor (SlabLin.shift b1 (.sll 32)))
    let v ← defLin
      ((SlabLin.shift b (.sll 10)).xor
        ((SlabLin.shift b (.sll 9)).xor
          ((SlabLin.shift b (.sll 7)).xor (SlabLin.word b))))
    poly := poly.push v
  return poly

/-- `ByteEncode_D(Compress_D(poly))` using 5-row `mulBarrett36` (zero `mulRows`!). -/
private def emitPackCompressed (d : Nat) (poly : Array Nat) : EmitM (Array Nat) := do
  let c1664 ← constWord 1664#64
  let dMask := BitVec.ofNat 64 ((1 <<< d) - 1)
  let dShift := UInt8.ofNat d
  let mut ys := Array.mkEmpty 256
  for k in [0:128] do
    let c0 ← defMaskW poly[k]! 0xFFF#64
    let c1 ← defAnd (SlabLin.shift poly[k]! (.srl 32)) (SlabLin.const 0xFFF#64)
    for c in [c0, c1] do
      let sh ← defLin (SlabLin.shift c (.sll dShift))
      let num ← defAdd64 sh c1664
      let prod ← mulBarrett36 num
      let y ← defAnd (SlabLin.shift prod (.srl 36)) (SlabLin.const dMask)
      ys := ys.push y
  let nOut := 4 * d
  let mut acc : Array SlabLin := Array.replicate nOut SlabLin.zero
  for i in [0:256] do
    let bitPos := i * d
    let wIdx := bitPos / 64
    let subOff := bitPos % 64
    let yi := ys[i]!
    let loTerm := if subOff == 0 then SlabLin.word yi else SlabLin.shift yi (.sll (UInt8.ofNat subOff))
    acc := acc.set! wIdx (acc[wIdx]!.xor loTerm)
    if subOff + d > 64 then
      let hiTerm := SlabLin.shift yi (.srl (UInt8.ofNat (64 - subOff)))
      acc := acc.set! (wIdx + 1) (acc[wIdx + 1]!.xor hiTerm)
  let mut out := Array.mkEmpty nOut
  for j in [0:nOut] do
    out := out.push (← defLin acc[j]!)
  return out

/-- Fused `fqAdd2(invAll[i], e1[i])` + `ByteEncode_11(Compress_11)` inside one `UniformRowBlock`. -/
private def emitAddAndPackCompressed11 (per : Array Nat) : EmitM (Array Nat) := do
  let mut added := Array.mkEmpty 128
  for k in [0:128] do
    added := added.push (← fqAdd2 per[k]! per[128 + k]!)
  emitPackCompressed 11 added

/-! ## 9. Complete Pure Word-Only `SLBC` Verifiable ML-KEM-1024 Delivery `Move` Circuit -/

def moveInputWords : Nat := 223
def movePubWords : Nat := 39

private def u64LeBytes (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n >>> (8 * i)) &&& 0xFF)

private def buildMoveEnvelopeM : EmitM Unit := do
  let sk        ← allocWords 4
  let guard     ← allocWords 4
  let oldBlind  ← allocWords 4
  let contentK  ← allocWords 4
  let traitW    ← allocWord
  let traitSalt ← allocWords 4
  let toD       ← allocWords 2
  let toT       ← allocWords 192
  let toRho     ← allocWords 4
  let mWords    ← allocWords 4
  let toAll     := toD ++ toT ++ toRho

  -- Allocate ONE 6-slot TurboSHAKE12 bank + ONE 95-slot Keccak-f[1600] bank (15 sponge + 80 matrix A!).
  let (tBlk, _, tIn, tOut) ← allocTurbo12Bank 6
  let (kBlk, kIn, kOut) ← allocKeccakFBank 95

  -- 1. Ownership of `before.holder = art::holder(art::owner_root(sk, guard), old_blind)`
  let pkSt ← wireTurbo12OneBlock tBlk tIn tOut 0 "DRGPOOL5/PK/v1".toUTF8.toList sk.toList 0x1F
  let pk := #[pkSt[0]!, pkSt[1]!, pkSt[2]!, pkSt[3]!]
  let ownSt ← wireTurbo12OneBlock tBlk tIn tOut 1 "DRGOWN/v1".toUTF8.toList (pk ++ guard).toList 0x1F
  let owner := #[ownSt[0]!, ownSt[1]!, ownSt[2]!, ownSt[3]!]
  let beforeHolderSt ← wireTurbo12OneBlock tBlk tIn tOut 2 "ART/HOLD".toUTF8.toList (owner ++ oldBlind).toList 0x4A
  let beforeHolder ← digest50OfState beforeHolderSt

  -- 2. Committed piece secrets: `before.content` & `before.traits`
  let beforeContentSt ← wireTurbo12OneBlock tBlk tIn tOut 3 "ART/CKEY".toUTF8.toList contentK.toList 0x4A
  let beforeContent ← digest50OfState beforeContentSt
  let beforeTraitsSt ← wireTurbo12OneBlock tBlk tIn tOut 4 "ART/TRTS".toUTF8.toList (traitW :: traitSalt.toList) 0x4A
  let beforeTraits ← digest50OfState beforeTraitsSt

  -- 3. `recipient_hash = SHA3-256(to)` and `(K, r) = SHA3-512(m || recipient_hash)`
  let recipientHash ← wireSha3_256_1584 kBlk kIn kOut 0 toAll
  let (kShared, rCoins) ← wireSha3_512_64 kBlk kIn kOut 12 mWords recipientHash

  -- 4. Diversified mask `masked_d = to_d ^ SHAKE256("DRG-DKEM/v1/mask" || m)[0..16]`
  let maskSt ← wireShake256OneBlock kBlk kIn kOut 13 "DRG-DKEM/v1/mask".toUTF8.toList mWords.toList
  let maskedD0 ← defXorW toD[0]! maskSt[0]!
  let maskedD1 ← defXorW toD[1]! maskSt[1]!

  -- 5. Symmetric envelope keys `(new_blind, pad) = SHAKE256("solana-squared.collection.envelope/v1" || K)`
  let envKeySt ← wireShake256OneBlock kBlk kIn kOut 14 "solana-squared.collection.envelope/v1".toUTF8.toList kShared.toList
  let newBlind := #[envKeySt[0]!, envKeySt[1]!, envKeySt[2]!, envKeySt[3]!]
  let pt := #[contentK[0]!, contentK[1]!, contentK[2]!, contentK[3]!, traitW,
              traitSalt[0]!, traitSalt[1]!, traitSalt[2]!, traitSalt[3]!]
  let mut bodyWords := Array.mkEmpty 9
  for i in [0:9] do
    bodyWords := bodyWords.push (← defXorW pt[i]! envKeySt[4 + i]!)

  -- 6. New holder tag `after.holder = art::holder(to_rho, new_blind)`
  let afterHolderSt ← wireTurbo12OneBlock tBlk tIn tOut 5 "ART/HOLD".toUTF8.toList (toRho ++ newBlind).toList 0x4A
  let afterHolder ← digest50OfState afterHolderSt

  -- 7. ML-KEM-1024 K-PKE.Encrypt (`k=4, du=11, dv=5`) using compact `SLBC` v2 `UniformRowBlock`s
  let tInputs := (Array.range 4).map fun i => toT.extract (48 * i) (48 * (i + 1))
  let tHat ← emitUniformBank #[] tInputs (fun _ per => emitUnpackTChecked per)

  let mut cbdTags := Array.mkEmpty 9
  for n in [0:9] do
    cbdTags := cbdTags.push #[← constWord (BitVec.ofNat 64 (n ||| (0x1F <<< 8)))]
  let cbdAll ← emitUniformBank rCoins cbdTags (fun sh per => emitSampleCbd2Tag sh per[0]!)
  let yRaw := cbdAll.extract 0 4
  let e1 := cbdAll.extract 4 8
  let e2 := cbdAll[8]!

  let yHat ← emitUniformBank #[] yRaw (fun _ per => emitNtt per)

  -- 5 parallel 16-wide Keccak-f[1600] waves in shared bank + 128 × Extract/Transpose + 16 × Compact512 + 64 × Unpack/Transpose
  let aRaw ← wireShake128Matrix16 kBlk kIn kOut 15 toRho
  let mut extInputs := Array.mkEmpty 128
  for idx in [0:16] do
    for chunk in [0:8] do
      extInputs := extInputs.push (aRaw[idx]!.extract (12 * chunk) (12 * (chunk + 1)))
  let extOut ← emitUniformBank #[] extInputs (fun _ per => emitSampleNttExtractChunk per)
  let mut cmpInputs := Array.mkEmpty 16
  for idx in [0:16] do
    let mut flat := Array.mkEmpty 96
    for p in [0:12] do
      for chunk in [0:8] do
        flat := flat.push extOut[8 * idx + chunk]![p]!
    cmpInputs := cmpInputs.push flat
  let cmpOut ← emitUniformBank #[] cmpInputs (fun _ per => emitSampleNttCompact per)
  let mut unpInputs := Array.mkEmpty 64
  for idx in [0:16] do
    for chunk in [0:4] do
      unpInputs := unpInputs.push (cmpOut[idx]!.extract (12 * chunk) (12 * (chunk + 1)))
  let unpOut ← emitUniformBank #[] unpInputs (fun _ per => emitSampleNttUnpackChunk per)
  let aFlat : Array (Array Nat) := (Array.range 16).map fun idx =>
    unpOut[4 * idx]! ++ unpOut[4 * idx + 1]! ++ unpOut[4 * idx + 2]! ++ unpOut[4 * idx + 3]!

  -- 128 × fused `emitDot5AtK` (`25` inputs/instance instead of `640 × 100` flat copies!)
  let rows5 : Array (Array (Array Nat)) := #[
    #[aFlat[0]!, aFlat[1]!, aFlat[2]!, aFlat[3]!],
    #[aFlat[4]!, aFlat[5]!, aFlat[6]!, aFlat[7]!],
    #[aFlat[8]!, aFlat[9]!, aFlat[10]!, aFlat[11]!],
    #[aFlat[12]!, aFlat[13]!, aFlat[14]!, aFlat[15]!],
    tHat
  ]
  let mut dot128In := Array.mkEmpty 128
  for k in [0:128] do
    let root := zetas[64 + (k >>> 1)]!
    let gamma := if (k &&& 1) == 0 then root else qVal - root
    let mut inp := Array.mkEmpty 25
    for rIdx in [0:5] do
      for j in [0:4] do
        inp := inp.push rows5[rIdx]![j]![k]!
    for j in [0:4] do
      inp := inp.push yHat[j]![k]!
    inp := inp.push (← constWord (BitVec.ofNat 64 gamma))
    dot128In := dot128In.push inp
  let dot128Out ← emitUniformBank #[] dot128In (fun _ per => emitDot5AtK per)
  let mut dotAll := Array.mkEmpty 5
  for rIdx in [0:5] do
    let mut poly := Array.mkEmpty 128
    for k in [0:128] do
      poly := poly.push dot128Out[k]![rIdx]!
    dotAll := dotAll.push poly

  let invAll ← emitUniformBank #[] dotAll (fun _ per => emitInvNtt per)

  let cuIn := (Array.range 4).map fun i => invAll[i]! ++ e1[i]!
  let cuAll ← emitUniformBank #[] cuIn (fun _ per => emitAddAndPackCompressed11 per)

  let mut kemWords := Array.mkEmpty 198
  for i in [0:4] do
    kemWords := kemWords ++ cuAll[i]!

  let mut vPoly := invAll[4]!
  let mPoly ← emitDecompress1 mWords
  for k in [0:128] do
    let t1 ← fqAdd2 vPoly[k]! e2[k]!
    vPoly := vPoly.set! k (← fqAdd2 t1 mPoly[k]!)
  let cv ← emitPackCompressed 5 vPoly
  kemWords := kemWords ++ cv
  kemWords := kemWords.push maskedD0
  kemWords := kemWords.push maskedD1

  -- 8. `envelope_digest = digest50_framed("solana-squared.collection.envelope/v1", [kem, body])`
  let lbl := "solana-squared.collection.envelope/v1".toUTF8.toList
  let envPfx := u64LeBytes lbl.length ++ lbl ++ u64LeBytes 1584
  let w72 ← constWord 72#64
  let envDigest ← emitTurbo50MultiBank envPfx (kemWords.toList ++ [w72] ++ bodyWords.toList)

  -- 9. Publish the exact 39 public I/O words
  for w in beforeHolder do markPub w
  for w in beforeContent do markPub w
  for w in beforeTraits do markPub w
  for w in afterHolder do markPub w
  for w in envDigest do markPub w
  for w in recipientHash do markPub w

/-! ## 10. Canvas encryption seal

The inputs are the 336-word original canvas and four-word content key.
The outputs are three seven-word digests for the artwork, ciphertext and key.
The custom mint book currently admits only shown canvases.
-/

def mintSealInputWords : Nat := 340
def mintSealPubWords : Nat := 21

private def tagWord8 (s : String) : BitVec 64 :=
  let bs := s.toUTF8.data
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i => acc ||| ((bs[i]?.getD 0).toNat <<< (8 * i))) 0

private def buildMintSealM : EmitM Unit := do
  let plain ← allocWords 336
  let key   ← allocWords 4
  let zw    ← constWord 0#64
  let dom   ← constWord 0x4A#64
  let pad16 ← constWord 0x8000000000000000#64
  let tagCkey ← constWord (tagWord8 "ART/CKEY")
  let tagStrm ← constWord (tagWord8 "ART/STRM")
  let tagCnvs ← constWord (tagWord8 "ART/CNVS")
  let tagCiph ← constWord (tagWord8 "ART/CIPH")

  -- Allocate ONE contiguous 61-slot `TurboSHAKE12` `UniformRowBlock` (`stride = 384`):
  -- slot 0: `key_commit`
  -- slots 1..20: `cipher` XOF stream (20 permutations -> 340 stream words; first 336 XOR `plain`)
  -- slots 21..40: `art_commit(plain)` (337 absorbed words = 19 full blocks + 14-word final block)
  -- slots 41..60: `cipher_commit(encrypted)` (same 20-block structure)
  let (bankBlkIdx, _, slotIn, slotOut) ← allocTurbo12Bank 61

  -- Helper: wire a 1-block TurboSHAKE12 sponge (`[tag, key[0..4], 0x4A, 0..0, 1<<63]`) into `slot`
  let wireOneBlock := fun (slot : Nat) (tagW : Nat) => do
    requireEq (slotIn slot 0) tagW
    for i in [0:4] do requireEq (slotIn slot (1 + i)) key[i]!
    requireEq (slotIn slot 5) dom
    for i in [6:16] do requireEq (slotIn slot i) zw
    requireEq (slotIn slot 16) pad16
    for i in [17:25] do requireEq (slotIn slot i) zw
    pushBlockRange bankBlkIdx slot 1 384

  -- 1. Slot 0: `content_digest = key_commit(key)`
  wireOneBlock 0 tagCkey
  let contentDigest ← digest50OfState ((Array.range 7).map (slotOut 0 ·))

  -- 2. Slots 1..20: `cipher` XOF stream (`ART/STRM || key`)
  wireOneBlock 1 tagStrm
  for b in [1:20] do
    for lane in [0:25] do
      requireEq (slotIn (1 + b) lane) (slotOut b lane)
    pushBlockRange bankBlkIdx (1 + b) 1 384
  let mut encrypted := Array.mkEmpty 336
  for i in [0:336] do
    let blk := i / 17
    let lane := i % 17
    encrypted := encrypted.push (← defXorW plain[i]! (slotOut (1 + blk) lane))

  -- Helper: wire a 20-block `commit(tag, words336)` sponge into slots `firstSlot .. firstSlot + 19`
  let wireCanvasCommit := fun (firstSlot : Nat) (tagW : Nat) (ws : Array Nat) => do
    -- Block 0: `[tagW, ws[0..16], 0..0]`
    requireEq (slotIn firstSlot 0) tagW
    for lane in [1:17] do requireEq (slotIn firstSlot lane) ws[lane - 1]!
    for lane in [17:25] do requireEq (slotIn firstSlot lane) zw
    pushBlockRange bankBlkIdx firstSlot 1 384
    -- Blocks 1..18 (18 full 17-word blocks: words `16 + 17*(b-1) .. 16 + 17*b`)
    for b in [1:19] do
      for lane in [0:17] do
        let x ← defXorW (slotOut (firstSlot + b - 1) lane) ws[16 + 17 * (b - 1) + lane]!
        requireEq (slotIn (firstSlot + b) lane) x
      for lane in [17:25] do
        requireEq (slotIn (firstSlot + b) lane) (slotOut (firstSlot + b - 1) lane)
      pushBlockRange bankBlkIdx (firstSlot + b) 1 384
    -- Final block 19: `14` words `ws[322..336]` at lanes `0..14`, `0x4A` at lane `14`, `1<<63` at lane `16`
    for lane in [0:14] do
      let x ← defXorW (slotOut (firstSlot + 18) lane) ws[322 + lane]!
      requireEq (slotIn (firstSlot + 19) lane) x
    let l14 ← defXorW (slotOut (firstSlot + 18) 14) dom
    requireEq (slotIn (firstSlot + 19) 14) l14
    requireEq (slotIn (firstSlot + 19) 15) (slotOut (firstSlot + 18) 15)
    let l16 ← defXorW (slotOut (firstSlot + 18) 16) pad16
    requireEq (slotIn (firstSlot + 19) 16) l16
    for lane in [17:25] do
      requireEq (slotIn (firstSlot + 19) lane) (slotOut (firstSlot + 18) lane)
    pushBlockRange bankBlkIdx (firstSlot + 19) 1 384
    digest50OfState ((Array.range 7).map (slotOut (firstSlot + 19) ·))

  -- 3. Slots 21..40: `art_digest = art_commit(plain)`
  let artDigest ← wireCanvasCommit 21 tagCnvs plain
  -- 4. Slots 41..60: `cipher_digest = cipher_commit(encrypted)`
  let cipherDigest ← wireCanvasCommit 41 tagCiph encrypted

  for w in artDigest do markPub w
  for w in cipherDigest do markPub w
  for w in contentDigest do markPub w

/-- Build the pure word-only `SLBC` v2 `SlabCircuit` (`mulRows = 0`, `shoutReads = 0`, `calls = 0`,
with small-stride `UniformRowBlock`s for fast emission and compact browser `art.wasm`). -/
private def moveEnvelopeState : EmitSt := (buildMoveEnvelopeM.run {}).2

def moveEnvelopeSlab : SlabCircuit :=
  let st := moveEnvelopeState
  {
    numWords := st.nextWord
    pubIoWords := st.pubWords.toList
    andRows := st.andRows.toList
    mulRows := []
    shoutReads := []
    blocks := st.blocks.toList
  }

/-- Wrapped as a `SlabCall.Circuit` with zero calls (for `Circuit.runOkFast` & `encodeRun`). -/
def moveEnvelopeCircuit : Circuit := ⟨moveEnvelopeSlab, []⟩

/-- Pure word-only `SLBC` v2 `StudioMintSeal` circuit (`61`-slot `TurboSHAKE12` `UniformRowBlock`). -/
private def mintSealState : EmitSt := (buildMintSealM.run {}).2

def mintSealSlab : SlabCircuit :=
  let st := mintSealState
  {
    numWords := st.nextWord
    pubIoWords := st.pubWords.toList
    andRows := st.andRows.toList
    mulRows := []
    shoutReads := []
    blocks := st.blocks.toList
  }

def mintSealCircuit : Circuit := ⟨mintSealSlab, []⟩

/-- Both emitted circuits are structurally pure word-only (`0` mul rows, `0` shout reads, `0` calls),
so both satisfy the `TransparentMachine` `Common128` receiver precondition by construction. -/
theorem moveEnvelopeSlab_pure_word_only :
    moveEnvelopeSlab.mulRows = [] ∧ moveEnvelopeSlab.shoutReads = [] ∧ moveEnvelopeCircuit.calls = [] :=
  ⟨rfl, rfl, rfl⟩

theorem mintSealSlab_pure_word_only :
    mintSealSlab.mulRows = [] ∧ mintSealSlab.shoutReads = [] ∧ mintSealCircuit.calls = [] :=
  ⟨rfl, rfl, rfl⟩

#assert_std_axioms moveEnvelopeSlab_pure_word_only mintSealSlab_pure_word_only

/-- Identify the single newly-defined word and op kind (`0`=AND/lin, `9`=ladd16, `12`=sum64) of
a row given the current `known` array. Assertion rows (0 unknown words) return `none`. -/
private def classifyRow (known : Array Bool) (r : SlabAndRow) : Option (Nat × Nat) := Id.run do
  let mut dst? : Option Nat := none
  for w in rowWords r do
    if !(known.getD w false) then
      match dst? with
      | none => dst? := some w
      | some d => if d != w then return none
  let some dst := dst? | return none
  if rowDefines dst r then
    return some (0, dst)
  else if r.a.terms.any (fun t => t.2 == SlabShiftOp.sll16 1) then
    return some (9, dst)
  else
    return some (12, dst)

/-- Fast O(1)-per-template-row instance-major schedule & compact `SLRN` v1 (`kind = 15`) encoder.
Produces BOTH:
1. The exact expanded `List Def` checked by Lean's kernel-verified `Circuit.runOkFast`; and
2. Compact `SLRN` v1 bytes using `kind = 15` multi-step uniform-block loops (`[15, blk, firstInst,
   count, stride, nSteps, (op, baseDst, row)*]`), in instance-major order. -/
private def scheduleAndEncodeCompact (st : EmitSt) (nIn : Nat) : List Def × ByteArray := Id.run do
  let pushU32 := fun (a : ByteArray) (v : Nat) =>
    a.push (UInt8.ofNat (v &&& 0xFF))
     |>.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
     |>.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
     |>.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))
  let mut known := Array.replicate st.nextWord false
  for i in [0:nIn] do
    known := known.set! i true
  let mut defs := Array.mkEmpty st.nextWord
  let mut recCount : Nat := 0
  let mut body := ByteArray.empty
  let pushW := fun (b : ByteArray) (xs : Array Nat) => xs.foldl pushU32 b
  for item in st.sched do
    match item with
    | .flatRow idx =>
      let r := st.andRows[idx]!
      if let some (op, dst) := classifyRow known r then
        known := known.set! dst true
        let d : Def := if op == 0 then .row dst idx else if op == 9 then .ladd dst idx else .sum dst idx
        defs := defs.push d
        body := pushW body #[op, dst, idx]
        recCount := recCount + 1
    | .blockRange blkIdx firstInst count stride =>
      let blk := st.blocks[blkIdx]!
      let tplRows := blk.templateAndRows.toArray
      let mut steps : Array (Nat × Nat × Nat) := Array.mkEmpty tplRows.size
      for rIdx in [0:tplRows.size] do
        let instRow := blk.instAnd firstInst tplRows[rIdx]!
        if let some (op, baseDst) := classifyRow known instRow then
          let blkOp := if op == 0 then 3 else if op == 9 then 10 else 13
          steps := steps.push (blkOp, baseDst, rIdx)
          for k in [0:count] do
            known := known.set! (baseDst + k * stride) true
      if !steps.isEmpty then
        for k in [0:count] do
          let inst := firstInst + k
          let off := k * stride
          for (blkOp, baseDst, rIdx) in steps do
            let dst := baseDst + off
            let d : Def :=
              if blkOp == 3 then .brow dst blkIdx inst rIdx
              else if blkOp == 10 then .bladd dst blkIdx inst rIdx
              else .bsum dst blkIdx inst rIdx
            defs := defs.push d
        body := pushW body #[15, blkIdx, firstInst, count, stride, steps.size]
        for (blkOp, baseDst, rIdx) in steps do
          body := pushW body #[blkOp, baseDst, rIdx]
        recCount := recCount + 1
  let mut hdr := pushU32 (pushU32 (ByteArray.mk #[0x53, 0x4C, 0x52, 0x4E]) 1) nIn
  for i in [0:nIn] do
    hdr := pushU32 (pushU32 hdr i) i
  hdr := pushU32 hdr recCount
  return (defs.toList, hdr ++ body)

/-- Emit `move_envelope.{slbc,slrn}` and `mint_seal.{slbc,slrn}` (both pure word-only `SLBC` v2). -/
def emit (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let emitOne := fun (name : String) (st : EmitSt) (c : Circuit) (nIn nPub : Nat) => do
    let t0 ← IO.monoMsNow
    let inputs := List.range nIn
    let (defs, slrn) := scheduleAndEncodeCompact st nIn
    let t1 ← IO.monoMsNow
    unless c.base.mulRows.isEmpty && c.base.shoutReads.isEmpty && c.calls.isEmpty do
      throw (IO.userError s!"{name}: expected pure word-only SLBC (0 muls, 0 reads, 0 calls)")
    unless c.runOkFast (fun _ => none) inputs defs do
      throw (IO.userError s!"{name}: fast schedule failed runOkFast!")
    unless c.base.pubIoWords.length == nPub do
      throw (IO.userError s!"{name}: expected {nPub} pub words, got {c.base.pubIoWords.length}")
    let slbc := encodeSlabCircuitSlbc c.base
    let t2 ← IO.monoMsNow
    IO.FS.writeBinFile s!"{outDir}/{name}.slbc" slbc
    IO.FS.writeBinFile s!"{outDir}/{name}.slrn" slrn
    let cost := c.cost
    IO.println s!"{name}: {cost.words} words, {cost.andRows} total AND rows ({c.base.andRows.length} flat + {c.base.blocks.length} uniform blocks), {cost.mulRows} mul rows, calls {repr cost.calls}, pubIo {c.base.pubIoWords.length}; slbc {slbc.size} B, slrn {slrn.size} B (sched+enc {t1 - t0}ms, ok+slbc {t2 - t1}ms)"
  emitOne "move_envelope" moveEnvelopeState moveEnvelopeCircuit moveInputWords movePubWords
  emitOne "mint_seal" mintSealState mintSealCircuit mintSealInputWords mintSealPubWords

end PanZk.Zkvm.StudioMoveEnvelope
