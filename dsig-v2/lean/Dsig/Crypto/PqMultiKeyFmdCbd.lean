-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.PqMultiKeyFmd

/-!
# From CBD₂ bytes to successful mirror tests

`pq_multikey_fmd.rs::short` emits two coefficients per byte, low nibble first.
Work with the integer lifts of the two popcounts' difference. The inputs below
are arbitrary XOF outputs and offsets in the dither interval. The proof needs
no sampling or independence assumption.
-/

namespace Dsig.Crypto.PqMultiKeyFmd

set_option autoImplicit false

variable {k M : Nat}

def cbd2Coeff (x : Nat) : Int :=
  Int.ofNat ((x.testBit 0).toNat + (x.testBit 1).toNat) -
  Int.ofNat ((x.testBit 2).toNat + (x.testBit 3).toNat)

def cbd2Vector (buf : Fin k → UInt8) : Vec (k * 2) := fun i =>
  let b := buf ⟨i.val / 2, by omega⟩
  cbd2Coeff (b.toNat >>> (4 * (i.val % 2)))

theorem cbd2Vector_short (buf : Fin k → UInt8) : Short (cbd2Vector buf) := by
  intro i
  suffices ∀ x, (cbd2Coeff x).natAbs ≤ 2 from this _
  intro x
  unfold cbd2Coeff
  cases x.testBit 0 <;> cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;> decide

/-- The deployed 2048 coefficients leave at least one dither choice at every
supported rate, even after removing both guard strips. -/
theorem cbd2_dither_space (gamma : Nat) (h : gamma ≤ 8) :
    0 < width (2^32) gamma - 2 * (2048 * 8) := by
  have hpow : 2 ^ gamma ≤ (2 : Nat) ^ 8 := Nat.pow_le_pow_right (by decide) h
  have hmin := Nat.div_le_div_left (a := 2 ^ 32) hpow (Nat.two_pow_pos gamma)
  unfold width
  omega

/-- Build all four families of short vectors from the byte streams and add
the lower guard to a position in the accepted half-open dither interval. -/
theorem cbd2_samples_complete (matrix : Seed → Matrix (k * 2))
    (pad : Fin M → Vec (k * 2) → Int) (rho : Seed) (seed : Fin M → Seed) (gamma : Fin M → Nat)
    (secret err : Fin M → Fin k → UInt8) (r f : Fin k → UInt8)
    (offset : ∀ m, Fin (width (2^32) (gamma m) - 2 * (k * 2 * 8))) :
    let key : Master (k * 2) M :=
      ⟨rho, fun m => ⟨seed m, cbd2Vector (secret m), gamma m⟩, fun m => cbd2Vector (err m)⟩
    let coins : Coins (k * 2) M :=
      ⟨cbd2Vector r, cbd2Vector f, fun m => ↑(k * 2 * 8 + (offset m).val)⟩
    ∀ m, test pad (2^32) m (key.dk m) (flag matrix pad (publicKey matrix key) coins) = true := by
  intro key coins
  refine cbd2_complete matrix pad key coins (fun m => cbd2Vector_short (secret m))
    (fun m => cbd2Vector_short (err m)) (cbd2Vector_short r) (cbd2Vector_short f) ?_
  intro m
  have := (offset m).isLt
  dsimp only [coins, key]
  omega

/-- The ranges `Suite.Cbd2` asks for, from the samplers of `pq_multikey_fmd.rs`: each of the four
short vectors is `cbd2Vector` of XOF bytes, and the rejection loop of `dither` returns the lower
guard plus an offset below the bucket width less both guards. -/
theorem cbd2_suite (suite : Suite (k * 2) M) (secret err r f : Seed → Fin k → UInt8)
    (hs : ∀ s, suite.secretOf s = cbd2Vector (secret s))
    (he : ∀ s, suite.errorOf s = cbd2Vector (err s))
    (hr : ∀ s, suite.rOf s = cbd2Vector (r s))
    (hf : ∀ s, suite.fOf s = cbd2Vector (f s))
    (hd : ∀ c m gamma, gamma ≤ 8 →
      ∃ offset : Nat, offset < width (2^32) gamma - 2 * (k * 2 * 8) ∧
        suite.dither c m gamma = ((k * 2 * 8 + offset : Nat) : Int)) :
    suite.Cbd2 := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun c m gamma h => ?_⟩
  · rw [hs]; exact cbd2Vector_short _
  · rw [he]; exact cbd2Vector_short _
  · rw [hr]; exact cbd2Vector_short _
  · rw [hf]; exact cbd2Vector_short _
  · obtain ⟨offset, lt, eq⟩ := hd c m gamma h
    rw [eq]
    omega

/-- At the deployed 2048 coefficients some suite meets `Suite.Cbd2`, for any number of mirrors: the
all-zero byte streams and the dither at the lower guard. -/
theorem cbd2_suite_exists : ∃ suite : Suite (1024 * 2) M, suite.Cbd2 := by
  let zero : Seed → Fin 1024 → UInt8 := fun _ _ => 0
  refine ⟨⟨fun root _ _ => root, fun root _ _ _ => (root, root), fun s => cbd2Vector (zero s),
    fun s => cbd2Vector (zero s), fun _ _ _ => 0, fun _ _ => 0, fun seed _ _ => seed,
    fun s => cbd2Vector (zero s), fun s => cbd2Vector (zero s),
    fun _ _ _ => ((1024 * 2 * 8 + 0 : Nat) : Int), fun _ _ _ _ _ _ => 0⟩, ?_⟩
  exact cbd2_suite _ zero zero zero zero (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ gamma h => ⟨0, cbd2_dither_space gamma h, rfl⟩)

/-- Both signs attain the limit. Interchanging the nibbles reverses them. -/
#tooth cbd2_low_nibble_first :
    let v := cbd2Vector (fun _ : Fin 1 => 0xc3)
    v 0 = 2 ∧ v 1 = -2 := by
  exact ⟨rfl, rfl⟩

/-- At the negative noise limit, lowering the guard by one misses a real flag. -/
#tooth cbd2_lower_guard_needed :
    let pos := cbd2Vector (fun _ : Fin 1 => 0x33)
    let neg := cbd2Vector (fun _ : Fin 1 => 0xcc)
    let key : Master 2 1 := ⟨fun _ => 0, fun _ => ⟨fun _ => 0, pos, 3⟩, fun _ => neg⟩
    let matrix : Seed → Matrix 2 := fun _ _ _ => 0
    let pad : Fin 1 → Vec 2 → Int := fun _ _ => 0
    let hit := fun d => test pad (2^32) 0 (key.dk 0)
      (flag matrix pad (publicKey matrix key) ⟨pos, pos, fun _ => d⟩)
    hit 16 = true ∧ hit 15 = false := by
  exact ⟨rfl, rfl⟩

#assert_std_axioms cbd2Vector_short cbd2_dither_space cbd2_samples_complete cbd2_suite cbd2_suite_exists
  cbd2_low_nibble_first cbd2_lower_guard_needed

end Dsig.Crypto.PqMultiKeyFmd
