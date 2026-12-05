import Dsig.Emit.MlDsa.Bits

/-! # The two SHAKE256 calls of Algorithm 8, block by block

`shake256_ctilde`: for an 832-byte message (`mu || w1Encode(w1)`), `H(msg, 48)` is the first 48
bytes of the state after seven absorbed blocks (`absorbChain`). `shake256_sib`: for a 48-byte
`c_tilde`, the first 272 bytes (two rate blocks) of `H(c_tilde)` are the state after one absorbed
block followed by one more `keccakF` squeeze.
`padBlock_bit` gives the bits of the padded blocks.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

/-- Block `p` of the padded message. -/
def padBlock (msg : List UInt8) (p : Nat) : List UInt8 := ((shakePad 136 msg).drop (136 * p)).take 136

/-- The state before permutation `p` of the absorb phase, XORed with nothing yet. -/
def absorbChain (msg : List UInt8) : Nat → Array UInt64
  | 0 => zeroState
  | p + 1 => keccakF (xorBytes (absorbChain msg p) (padBlock msg p))

theorem foldl_map_range {β : Type} (f : Array UInt64 → β → Array UInt64) (g : Nat → β)
    (h : Nat → Array UInt64) (h0 : h 0 = zeroState) (hs : ∀ p, h (p + 1) = f (h p) (g p)) :
    ∀ k, ((List.range k).map g).foldl f zeroState = h k
  | 0 => by simp [h0]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_map_range f g h h0 hs k, hs]
    rfl

theorem shakePad_832 (msg : List UInt8) (h : msg.length = 832) :
    shakePad 136 msg = msg ++ [0x1F] ++ List.replicate 118 0 ++ [0x80] := by
  simp [shakePad, h]

theorem shakePad_48 (msg : List UInt8) (h : msg.length = 48) :
    shakePad 136 msg = msg ++ [0x1F] ++ List.replicate 86 0 ++ [0x80] := by
  simp [shakePad, h]

theorem shakeAbsorb_eq (msg : List UInt8) (k : Nat) (hk : (shakePad 136 msg).length = 136 * k) :
    shakeAbsorb 136 msg = absorbChain msg k := by
  unfold shakeAbsorb chunks
  rw [hk, Nat.mul_div_cancel_left _ (by decide)]
  exact foldl_map_range (fun st blk => keccakF (xorBytes st blk)) (padBlock msg) (absorbChain msg) rfl
    (fun _ => rfl) k

theorem take_map_range (f : Nat → UInt8) (m n : Nat) (h : m ≤ n) :
    ((List.range n).map f).take m = (List.range m).map f := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-- `H(mu || w1Encode(w1), 48)`. -/
theorem shake256_ctilde (msg : List UInt8) (h : msg.length = 832) :
    shake256 msg 48 = (List.range 48).map (stateByte (absorbChain msg 7)) := by
  unfold shake256 shake
  rw [shakeAbsorb_eq msg 7 (by rw [shakePad_832 msg h]; simp [h])]
  simp only [show (48 + 136 - 1) / 136 = 1 by decide, shakeSqueeze, List.append_nil]
  exact take_map_range _ 48 136 (by decide)

/-- The first two rate blocks of `H(c_tilde)`. -/
theorem shake256_sib (ct : List UInt8) (h : ct.length = 48) :
    shake256 ct (136 * 2) =
      (List.range 136).map (stateByte (absorbChain ct 1)) ++
        (List.range 136).map (stateByte (keccakF (absorbChain ct 1))) := by
  unfold shake256 shake
  rw [shakeAbsorb_eq ct 1 (by rw [shakePad_48 ct h]; simp [h])]
  simp only [show (136 * 2 + 136 - 1) / 136 = 2 by decide, shakeSqueeze, List.append_nil]
  rw [List.take_of_length_le (by simp)]

theorem padBlock_length (msg : List UInt8) (p k : Nat) (hk : (shakePad 136 msg).length = 136 * k)
    (hp : p < k) : (padBlock msg p).length = 136 := by
  simp only [padBlock, List.length_take, List.length_drop, hk]
  have : 136 * p + 136 ≤ 136 * k := by omega
  omega

/-- Byte `m` of `msg || 0x1F || 0^z || 0x80`. -/
theorem padded_getD (msg : List UInt8) (z m : Nat) :
    (msg ++ [0x1F] ++ List.replicate z 0 ++ [0x80]).getD m 0 =
      if m < msg.length then msg.getD m 0 else if m = msg.length then 0x1F
      else if m = msg.length + z + 1 then 0x80 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : m < msg.length
  · simp [h1, List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega)]
    by_cases h2 : m = msg.length
    · subst h2; simp
    · rw [show m - msg.length = (m - msg.length - 1) + 1 by omega]
      simp only [List.cons_append, List.getElem?_cons_succ, List.nil_append]
      by_cases h3 : m - msg.length - 1 < z
      · rw [List.getElem?_append_left (by simp [h3])]
        simp [h1, h2, h3, List.getElem?_replicate]
        omega
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases h4 : m = msg.length + z + 1
        · rw [h4, show msg.length + z + 1 - msg.length - 1 - z = 0 by omega]
          simp [show ¬ (msg.length + z + 1 < msg.length) by omega,
            show ¬ (msg.length + z + 1 = msg.length) by omega]
        · simp only [h1, h2, h4, ite_false]
          rw [List.getElem?_eq_none (by simp; omega)]
          rfl

/-- The bits of a padded block: message bits, then `0x1F`, zeros and the final `0x80`. -/
theorem padBlock_bit (msg : List UInt8) (z p i : Nat) (hpad : shakePad 136 msg = msg ++ [0x1F] ++ List.replicate z 0 ++ [0x80])
    (hi : i < 1088) :
    ((padBlock msg p).getD (i / 8) 0).toNat.testBit (i % 8) =
      (let m := 136 * p + i / 8
       if m < msg.length then (msg.getD m 0).toNat.testBit (i % 8)
       else (decide (m = msg.length) && decide (i % 8 < 5)) ||
         (decide (m = msg.length + z + 1) && decide (i % 8 = 7))) := by
  unfold padBlock
  rw [hpad, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, padded_getD]
  dsimp only
  split
  · rfl
  · split
    · rename_i h1 h2
      have hne : ¬ (msg.length = msg.length + z + 1) := by omega
      simp only [h2, decide_true, Bool.true_and]
      simp only [hne, decide_false, Bool.false_and, Bool.or_false]
      have : (i % 8) < 8 := Nat.mod_lt _ (by decide)
      generalize i % 8 = b at *
      revert b; decide
    · split
      · rename_i h1 h2 h3
        simp only [h2, h3, decide_false, Bool.false_and, decide_true, Bool.true_and, Bool.false_or]
        simp only [show ¬ (msg.length + z + 1 = msg.length) by omega, decide_false, Bool.false_and,
          Bool.false_or]
        clear h1 h2 h3 hpad
        have : (i % 8) < 8 := Nat.mod_lt _ (by decide)
        generalize i % 8 = b at *
        revert b; decide
      · rename_i h1 h2 h3
        simp [h2, h3, Nat.zero_testBit]

end Dsig.Emit.MlDsa
