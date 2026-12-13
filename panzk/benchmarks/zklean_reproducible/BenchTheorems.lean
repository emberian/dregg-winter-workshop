/-
  BenchTheorems.lean — Standalone Lean 4 benchmark theorems for independently reproducible
  zero-knowledge proof-checking comparisons (`zkLean` on `sem_vm` vs. `lean-succinct` & SP1):

  1. `ZkLeanBench.one_add_one`: `1 + 1 = 2` (benchmarking `alongurny/lean-succinct`, Dec 4, 2026).
  2. `ZkLeanBench.u64_roundtrip`: 8-byte little-endian `UInt64` unpack/repack roundtrip over `Init`
     (benchmarking `@leandirectory` on SP1, Dec 10, 2026).

  Both theorems are 100% self-contained over standard Lean 4 `Init` with ZERO user helper lemmas
  committed in `EnvRoot`, standard axioms ONLY (`#print axioms` ⊆ `{propext, Classical.choice,
  Quot.sound}`), zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `native_decide`.
-/

namespace ZkLeanBench

theorem one_add_one : 1 + 1 = 2 := rfl

theorem u64_roundtrip (x : UInt64) :
    UInt64.ofNat
      ((x.toNat &&& 0xFF) |||
       (((x.toNat >>> 8) &&& 0xFF) <<< 8) |||
       (((x.toNat >>> 16) &&& 0xFF) <<< 16) |||
       (((x.toNat >>> 24) &&& 0xFF) <<< 24) |||
       (((x.toNat >>> 32) &&& 0xFF) <<< 32) |||
       (((x.toNat >>> 40) &&& 0xFF) <<< 40) |||
       (((x.toNat >>> 48) &&& 0xFF) <<< 48) |||
       (((x.toNat >>> 56) &&& 0xFF) <<< 56)) = x := by
  have h255 : Nat.testBit 0xFF = fun j => decide (j < 8) := funext fun j =>
    Nat.testBit_two_pow_sub_one 8 j
  have hnat :
      ((x.toNat &&& 0xFF) |||
       (((x.toNat >>> 8) &&& 0xFF) <<< 8) |||
       (((x.toNat >>> 16) &&& 0xFF) <<< 16) |||
       (((x.toNat >>> 24) &&& 0xFF) <<< 24) |||
       (((x.toNat >>> 32) &&& 0xFF) <<< 32) |||
       (((x.toNat >>> 40) &&& 0xFF) <<< 40) |||
       (((x.toNat >>> 48) &&& 0xFF) <<< 48) |||
       (((x.toNat >>> 56) &&& 0xFF) <<< 56)) = x.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    have step : ∀ (acc k : Nat),
        Nat.testBit acc i = (Nat.testBit x.toNat i && decide (i < k)) →
        Nat.testBit (acc ||| (((x.toNat >>> k) &&& 0xFF) <<< k)) i =
          (Nat.testBit x.toNat i && decide (i < k + 8)) := fun acc k hacc => by
      rw [Nat.testBit_or, hacc, Nat.testBit_shiftLeft, Nat.testBit_and,
          Nat.testBit_shiftRight, h255]
      cases hlt : decide (i < k)
      · have hle : k ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt)
        rw [Bool.and_false, Bool.false_or, decide_eq_true hle, Bool.true_and,
            Nat.add_sub_of_le hle]
        exact congrArg (fun b => Nat.testBit x.toNat i && b)
          (decide_eq_decide.mpr ⟨
            fun hs => by
              have h1 := Nat.add_lt_add_left hs k
              rw [Nat.add_sub_of_le hle] at h1
              exact h1,
            fun h2 => Nat.sub_lt_left_of_lt_add hle h2⟩)
      · have hlt' : i < k := of_decide_eq_true hlt
        have hnotle : ¬ k ≤ i := Nat.not_le_of_lt hlt'
        have hlt8 : i < k + 8 := Nat.lt_of_lt_of_le hlt' (Nat.le_add_right k 8)
        rw [Bool.and_true, decide_eq_false hnotle, Bool.false_and, Bool.or_false,
            decide_eq_true hlt8, Bool.and_true]
    have h8 : Nat.testBit (x.toNat &&& 0xFF) i = (Nat.testBit x.toNat i && decide (i < 8)) := by
      rw [Nat.testBit_and, h255]
    have h16 := step _ 8 h8
    have h24 := step _ 16 h16
    have h32 := step _ 24 h24
    have h40 := step _ 32 h32
    have h48 := step _ 40 h40
    have h56 := step _ 48 h48
    have h64 := step _ 56 h56
    rw [h64]
    cases hlt64 : decide (i < 64)
    · have hge : 64 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt64)
      have hhi : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (Nat.succ_pos 1) hge))
      rw [hhi]; rfl
    · rw [Bool.and_true]
  rw [hnat, UInt64.ofNat_toNat]

#print axioms one_add_one
#print axioms u64_roundtrip

end ZkLeanBench
