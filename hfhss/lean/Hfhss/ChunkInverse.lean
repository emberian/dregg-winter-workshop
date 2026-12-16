import Std

/-!
Exact inversion of one component at a ChunkBuf flush with decayed error
feedback. See bonsai-model/src/layer_rns.rs, trunc and flush_chunk.
The integer statement assumes exact rounding with no jitter or overflow.
The recomputed update U includes the shift by six and all rounded suffix
terms. Its validity and that of the decay and state are separate obligations.
-/
namespace Hfhss.ChunkInverse

def S : Int := 1048576

def round20 (x : Int) := (x + 524288) / S

def pack (m r : Int) := S*m+r

def split (z : Int) := (round20 z, z - S * round20 z)

def flush (m r g u : Int) := split (u + m*g + round20 (r*g))

theorem split_pack (m r : Int) (lo : -524288 ≤ r) (hi : r < 524288) :
    split (pack m r) = (m,r) := by
  simp [split, pack, round20, S]
  <;> omega

theorem pack_split (v : Int) : pack (split v).1 (split v).2 = v := by
  simp only [pack, split]
  omega

theorem packed_update (m r g u : Int) :
    pack (flush m r g u).1 (flush m r g u).2 = u + round20 (pack m r * g) := by
  unfold flush
  rw [pack_split]
  simp only [round20, pack, Int.add_mul, Int.mul_assoc]
  rw [show S * (m*g) + r*g + 524288 = (r*g + 524288) + S * (m*g) by omega,
      Int.add_mul_ediv_left _ _ (by decide : S ≠ 0)]
  omega

/-- D possible tags. For a power of two D dividing S the tag is just
the low bits of the pre-flush error-feedback remainder. -/
def restore (next g u D tag : Int) :=
  tag + D * ((S * (next-u) + 524287 - tag*g) / (D*g))

theorem restore_packed (z g u D : Int) (room : S ≤ D*g) :
    restore (u + round20 (z*g)) g u D (z % D) = z := by
  have denom : 0 < D*g := by unfold S at room; omega
  have hz := Int.ediv_mul_add_emod z D
  have hmul := congrArg (fun v => v*g) hz
  simp only [Int.add_mul, Int.mul_assoc] at hmul
  have eq : (S * round20 (z*g) + 524287 - z % D*g) / (D*g) = z/D := by
    apply Int.le_antisymm
    · apply (Int.ediv_le_iff_le_mul denom).mpr
      unfold round20 S at *
      omega
    · apply (Int.le_ediv_iff_mul_le denom).mpr
      unfold round20 S at *
      omega
  unfold restore
  rw [show u + round20 (z*g) - u = round20 (z*g) by omega, eq, Int.mul_comm D]
  omega

def bits (g : Nat) := 20 - g.log2

theorem width (g : Nat) (pos : 0 < g) (bounded : g ≤ 2^20) :
    S ≤ (2:Int)^bits g * g := by
  have h := Nat.log2_self_le (Nat.ne_of_gt pos)
  have lg : g.log2 < 21 := (Nat.log2_lt (by omega)).mpr (by omega)
  have cmp := Nat.mul_le_mul_left (2 ^ bits g) h
  rw [← Nat.pow_add, show bits g + g.log2 = 20 by unfold bits; omega] at cmp
  have small : 1048576 ≤ 2^bits g * g := cmp
  unfold S
  have c := Int.ofNat_le.mpr small
  rw [Int.natCast_mul, Int.natCast_pow] at c
  exact c

theorem low_bits (m r : Int) (g : Nat) :
    pack m r % ((2:Int)^bits g) = r % ((2:Int)^bits g) := by
  let k := bits g
  have dec : S = (2:Int)^k * 2^(20-k) := by
    rw [← Int.pow_add, show k + (20-k) = 20 by unfold k bits; omega]
    decide
  unfold pack
  rw [dec, Int.mul_assoc, Int.add_comm, Int.add_mul_emod_self_left]

theorem round_trip (m r u : Int) (g : Nat) (pos : 0 < g) (bounded : g ≤ 2^20)
    (lo : -524288 ≤ r) (hi : r < 524288) :
    let step := flush m r g u
    let d := (2:Int) ^ bits g
    split (restore (pack step.1 step.2) g u d (r % d)) = (m,r) := by
  dsimp only
  rw [← low_bits m r g, packed_update, restore_packed _ _ _ _ (width g pos bounded)]
  exact split_pack m r lo hi

example : flush 2 0 0 10 = flush (-1) 500 0 10 := by decide
example : flush 0 0 524288 0 = flush 0 (-1) 524288 0 := by decide
example : bits 1048576 = 0 ∧ bits 524288 = 1 ∧ bits 1 = 20 := by decide

#print axioms packed_update
#print axioms width
#print axioms round_trip
end Hfhss.ChunkInverse
