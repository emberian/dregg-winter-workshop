-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! Arithmetic of the evidence book's wallet check. The extra word in the
accumulator of `timesL` is zero on entry to each row. Shifting the sum down
by one word restores this invariant. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

namespace Wallet

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {z one : Wire} {n : Nat} {es : ESt}

theorem below_append {xs ys : Words} (hx : Below xs n) (hy : Below ys n) :
    Below (xs ++ ys) n := by
  intro w hw
  exact (List.mem_append.mp hw).elim (hx w) (hy w)

theorem below_zeros (hz : z.id < n) (k : Nat) : Below (List.replicate k z) n := by
  intro w hw
  rw [(List.mem_replicate.mp hw).2]
  exact hz

theorem val_pad (vz : V z.id = 0#64) (xs : Words) (k : Nat) :
    val V (xs ++ List.replicate k z) = val V xs := by
  have h : val V (List.replicate k z) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change (V z.id).toNat + B * val V (List.replicate k z) = 0
      simp [vz, ih]
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change (V x.id).toNat + B * val V (xs ++ _) = (V x.id).toNat + B * val V xs
    rw [ih]

/-- When the full sum fits, the carry returned separately by `addL` is zero. -/
theorem add_exact {x y c r carry size : Nat}
    (eq : r + size * carry = x + y + c) (fits : x + y + c < size) :
    r = x + y + c := by
  have : carry = 0 := by
    by_cases h : carry = 0
    · exact h
    have hle := Nat.mul_le_mul_left size (Nat.one_le_iff_ne_zero.mpr h)
    rw [Nat.mul_one] at hle
    omega
  simpa [this] using eq

private theorem row_fits {acc b size : Nat} (x : Word)
    (ha : acc < size) (hb : b < size) :
    acc + x.toNat * b < size * B := by
  have mul := Nat.mul_le_mul (show x.toNat ≤ 18446744073709551615 from
    by have := x.isLt; omega) (Nat.le_of_lt hb)
  unfold B
  omega

theorem timesL_bwp (vz : V z.id = 0#64) (vo : V one.id = 1#64) (b : Words) :
    ∀ (xs acc : Words) {n : Nat} {es : ESt}, z.id < n → one.id < n →
      Below b n → Below xs n → Below acc n → acc.length = b.length + 1 →
      val V acc < B ^ b.length →
      SemBWP mem sponge CallOk V g true n es (timesL z one b xs acc)
        (fun r n' _ => n ≤ n' ∧ Below r n' ∧ r.length = xs.length + b.length + 1 ∧
          val V r = val V acc + val V xs * val V b)
  | [], acc, _, _, _, _, _, _, ha, len, _ => by
    unfold timesL
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, ha, by simp [len], by simp [val, valN]⟩
  | x :: xs, acc, n, es, hz, ho, hb, hx, ha, len, small => by
    unfold timesL
    refine (mulL_bwp vz vo b hz ho hx.head hb hz).step ?_
    intro row n₁ _ l₁ ⟨_, br, lr, vr⟩
    refine (addL_bwp vz vo acc row (by omega) (by omega) (ha.mono l₁) br
      (c := z) (by omega) (by rw [vz]; decide) (len.trans lr.symm)).step ?_
    intro ⟨l, c⟩ n₂ _ l₂ ⟨_, ⟨bl, _⟩, ll, _, vl⟩
    dsimp only at bl ll vl ⊢
    simp only [vr, vz, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, len, Nat.pow_succ] at vl
    have fit := row_fits (V x.id) small (val_lt (V := V) b)
    have exactRow : val V l = val V acc + (V x.id).toNat * val V b := by
      exact add_exact (c := 0) vl fit
    cases l with
    | nil => simp [len] at ll
    | cons w ws =>
      have tailSmall : val V (ws ++ [z]) < B ^ b.length := by
        rw [show ws ++ [z] = ws ++ List.replicate 1 z from rfl, val_pad vz]
        change (V w.id).toNat + B * val V ws = _ at exactRow
        unfold B at *
        omega
      refine (timesL_bwp vz vo b xs (ws ++ [z]) (by omega) (by omega)
        (hb.mono (by omega)) (hx.tail.mono (by omega))
        (below_append bl.tail (.cons (by omega) .nil)) (by simp at ll ⊢; omega) tailSmall).step ?_
      intro rest n₃ _ l₃ ⟨_, bt, lt, vt⟩
      refine .pure fun _ _ _ => ⟨by omega, .cons (Nat.lt_of_lt_of_le bl.head l₃) bt,
        by simp only [List.length_cons]; omega, ?_⟩
      change (V w.id).toNat + B * val V rest =
        val V acc + ((V x.id).toNat + B * val V xs) * val V b
      rw [show ws ++ [z] = ws ++ List.replicate 1 z from rfl, val_pad vz] at vt
      rw [vt, Nat.mul_add, ← Nat.add_assoc, Nat.add_mul, Nat.mul_assoc B, ← Nat.add_assoc]
      exact congrArg (· + B * (val V xs * val V b)) exactRow

private theorem xor_spill {s k : Nat} (hs : s < 2 ^ k) (x : Nat) :
    (2 ^ k * x ^^^ s) = 2 ^ k * x + s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul_add _ hs]
  by_cases h : j < k
  · simp [h, Nat.not_le_of_lt h]
  · have le := Nat.le_of_not_lt h
    have hj := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right Nat.zero_lt_two le)
    simp [h, le, Nat.testBit_lt_two_pow hj]

/-- Both pieces of one shift. Also used at the boundary between the
remainder and the quotient in the right hand side of region 40. -/
theorem shift_place {k : Nat} (hk : k ≤ 64) (x s : Word) (hs : s.toNat < 2 ^ k) :
    ((x <<< k) ^^^ s).toNat + B * (x >>> (64 - k)).toNat =
      s.toNat + 2 ^ k * x.toNat := by
  have hB : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm x.toNat,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (_ ^^^ s.toNat) + 2 ^ 64 * _ = _
  rw [hB, Nat.mul_mod_mul_left, xor_spill hs, Nat.mul_assoc, Nat.add_comm _ s.toNat,
      Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem movedUp_bwp {k : Nat} (hk : k ≤ 64) :
    ∀ (xs : Words) {s : Wire} {n : Nat} {es : ESt},
      s.id < n → (V s.id).toNat < 2 ^ k → Below xs n →
      SemBWP mem sponge CallOk V g true n es (movedUp k s xs)
        (fun r n' _ => n ≤ n' ∧ Below r n' ∧ r.length = xs.length + 1 ∧
          val V r = (V s.id).toNat + 2 ^ k * val V xs)
  | [], s, _, _, hs, _, _ => by
    unfold movedUp
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, .cons hs .nil, rfl, by simp [val, valN]⟩
  | x :: xs, s, n, es, hs, small, hx => by
    unfold movedUp
    refine (SemBWP.of_semWP (wp_shlW hx.head)).step ?_
    intro up n₁ _ l₁ ⟨_, hu, _, vu⟩
    refine (SemBWP.of_semWP (wp_xorW hu (by omega))).step ?_
    intro w n₂ _ l₂ ⟨_, hw, _, vw⟩
    refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le hx.head (by omega)))).step ?_
    intro down n₃ _ l₃ ⟨_, hd, _, vd⟩
    rw [UInt8.toNat_ofNat_of_lt' (by change k < 256; omega)] at vu
    rw [UInt8.toNat_ofNat_of_lt' (by change 64 - k < 256; omega)] at vd
    have hdown : (V down.id).toNat < 2 ^ k := by
      rw [vd]
      simpa only [Nat.sub_sub_self hk] using
        (BitVec.toNat_ushiftRight_lt (V x.id) (64 - k) (by omega))
    refine (movedUp_bwp hk xs hd hdown (hx.tail.mono (by omega))).step ?_
    intro rest n₄ _ l₄ ⟨_, br, lr, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) br, by simp [lr], ?_⟩
    change (V w.id).toNat + B * val V rest =
      (V s.id).toNat + 2 ^ k * ((V x.id).toNat + B * val V xs)
    rw [vr, vd, vw, vu, Nat.mul_add, ← Nat.add_assoc, shift_place hk _ _ small,
      Nat.mul_add, Nat.mul_left_comm B, Nat.add_assoc]

end Wallet

#assert_std_axioms Wallet.timesL_bwp Wallet.movedUp_bwp Wallet.shift_place

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
