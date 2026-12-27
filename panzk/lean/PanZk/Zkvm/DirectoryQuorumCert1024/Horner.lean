-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Contracts

/-!
# The rule of the certificate's product

`hornerW a v k acc` is `acc 2^k + (a mod 2^k) v` modulo `q`, by doubling and adding from the bit `k - 1`
of `a` down, reduced by `fold56W` after every bit whose place is a multiple of six.

* `bwp_hornerW`: for a multiplicand `v` below `2^57` and an accumulator that fits (`HornerFits`), the
  result is congruent to `acc 2^k + (a mod 2^k) v` modulo `q`, and below `2^56 + 2^43` when `k > 0`.
  The invariant between two reductions is `acc + 2^57 ≤ 2^e (2^56 + 2^43 + 2^57)` after `e` doublings
  (`hornerRoom`), so the sixth doubling stays below `64 (2^56 + 2^43) + 63 (2^57 - 1) < 2^64`.
* `bwp_mulQ56`, `bwp_mulQ57`: the two uses, from an accumulator of zero: `(a mod 2^56) v` and
  `(a mod 2^57) v` modulo `q`.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook (ofNat8 shl_nat)

set_option autoImplicit false

/-! ## How far an accumulator may have grown since the last reduction -/

/-- `2^(5 - k mod 6)`: the doublings that are left before the bit `k` is reduced. -/
def hornerRoom (k : Nat) : Nat :=
  if k % 6 = 0 then 32 else if k % 6 = 1 then 16 else if k % 6 = 2 then 8 else if k % 6 = 3 then 4
  else if k % 6 = 4 then 2 else 1

theorem hornerRoom_le (k : Nat) : hornerRoom k ≤ 32 := by
  unfold hornerRoom
  split
  · exact Nat.le_refl _
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split <;> decide

/-- After the bit `k + 1` was reduced, the bit `k` starts afresh. -/
theorem hornerRoom_after_fold {k : Nat} (h : (k + 1) % 6 = 0) : hornerRoom k = 1 := by
  have e : k % 6 = 5 := by omega
  unfold hornerRoom
  rw [e] <;> rfl

/-- Without a reduction between them, the bit `k` has twice the room of the bit `k + 1`. -/
theorem hornerRoom_pred {k : Nat} (h : (k + 1) % 6 ≠ 0) : hornerRoom k = 2 * hornerRoom (k + 1) := by
  have h6 : (k + 1) % 6 = 1 ∨ (k + 1) % 6 = 2 ∨ (k + 1) % 6 = 3 ∨ (k + 1) % 6 = 4 ∨
      (k + 1) % 6 = 5 := by omega
  unfold hornerRoom
  rcases h6 with e | e | e | e | e
  · have e' : k % 6 = 0 := by omega
    rw [e, e'] <;> rfl
  · have e' : k % 6 = 1 := by omega
    rw [e, e'] <;> rfl
  · have e' : k % 6 = 2 := by omega
    rw [e, e'] <;> rfl
  · have e' : k % 6 = 3 := by omega
    rw [e, e'] <;> rfl
  · have e' : k % 6 = 4 := by omega
    rw [e, e'] <;> rfl

/-- The accumulator fits before the `k` bits that are left: nothing is asked when none is left. -/
def HornerFits (k acc : Nat) : Prop :=
  k = 0 ∨ acc + 144115188075855872 ≤ hornerRoom (k - 1) * 216181578206806016

theorem bit_mul_le (x v : Nat) : x % 2 * v ≤ v := by
  have h : x % 2 ≤ 1 := by omega
  have h2 := Nat.mul_le_mul_right v h
  rwa [Nat.one_mul] at h2

/-- One step's word: twice the accumulator, and the multiplicand when the bit is set. -/
theorem horner_step {acc a v : Word} {k : Nat}
    (hfit : acc.toNat + 144115188075855872 ≤ 32 * 216181578206806016)
    (hv : v.toNat < 144115188075855872) :
    (if (maskOf ((a >>> k).getLsbD 0)).getLsbD 0 = true then acc <<< 1 + v else acc <<< 1).toNat =
      2 * acc.toNat + a.toNat / 2 ^ k % 2 * v.toNat := by
  have e1 : (acc <<< 1).toNat = acc.toNat * 2 ^ 1 :=
    shl_nat acc 1 18446744073709551616 (by omega) (Nat.le_refl _)
  have e2 : (acc <<< 1 + v).toNat = acc.toNat * 2 ^ 1 + v.toNat := by
    rw [BitVec.toNat_add, e1]
    exact Nat.mod_eq_of_lt (by omega)
  have hbit : (maskOf ((a >>> k).getLsbD 0)).getLsbD 0 = decide (a.toNat / 2 ^ k % 2 = 1) := by
    rw [maskOf_getLsbD_zero, BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (a.toNat / 2 ^ k) with z | z
  · have hb : (maskOf ((a >>> k).getLsbD 0)).getLsbD 0 = false :=
      hbit.trans (decide_eq_false (by rw [z]; exact Nat.zero_ne_one))
    have hne : ¬ (maskOf ((a >>> k).getLsbD 0)).getLsbD 0 = true := by
      rw [hb]; exact Bool.false_ne_true
    rw [ite_eq_right hne, e1, z]
    omega
  · have hb : (maskOf ((a >>> k).getLsbD 0)).getLsbD 0 = true := hbit.trans (decide_eq_true z)
    rw [ite_eq_left hb, e2, z]
    omega

/-- The congruence of one step, from that of the steps after it. -/
theorem horner_cong (A a v X Y O k : Nat) (hX : X = 2 * A + a / 2 ^ k % 2 * v)
    (hY : Y % 72057560751931393 = X % 72057560751931393)
    (hO : O % 72057560751931393 = (Y * 2 ^ k + a % 2 ^ k * v) % 72057560751931393) :
    O % 72057560751931393 = (A * 2 ^ (k + 1) + a % 2 ^ (k + 1) * v) % 72057560751931393 := by
  have e1 : (Y * 2 ^ k + a % 2 ^ k * v) % 72057560751931393 =
      (X * 2 ^ k + a % 2 ^ k * v) % 72057560751931393 := by
    rw [Nat.add_mod (Y * 2 ^ k), Nat.mul_mod Y, hY, ← Nat.mul_mod X, ← Nat.add_mod]
  have e2 : X * 2 ^ k + a % 2 ^ k * v = A * 2 ^ (k + 1) + a % 2 ^ (k + 1) * v := by
    rw [hX, Nat.pow_succ, Nat.mod_mul]
    generalize a / 2 ^ k % 2 = b
    generalize a % 2 ^ k = r
    generalize 2 ^ k = p
    have h1 : 2 * A * p = A * (p * 2) := by
      rw [Nat.mul_comm 2 A, Nat.mul_assoc, Nat.mul_comm 2 p]
    have h2 : b * v * p = p * b * v := by
      rw [Nat.mul_comm (b * v) p, Nat.mul_assoc]
    rw [Nat.add_mul (2 * A), Nat.add_mul r, h1, h2]
    omega
  rw [hO, e1, e2]

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
  {gVal : Bool} {n : Nat}

/-- **The product's rule.** -/
theorem bwp_hornerW {a v : W .u64} (ha : a.id < n) (hv : v.id < n) :
    ∀ (k : Nat) {n' : Nat} {es' : ESt} {acc : W .u64}, n ≤ n' → acc.id < n' → k ≤ 64 →
      SemBWP mem sponge CallOk V g gVal n' es' (hornerW a v k acc) (fun o n₂ _ =>
        n' ≤ n₂ ∧ o.id < n₂ ∧
        ((V v.id).toNat < 144115188075855872 → HornerFits k (V acc.id).toNat →
          (k = 0 → V o.id = V acc.id) ∧ (0 < k → (V o.id).toNat < 72066390130950144) ∧
          (V o.id).toNat % 72057560751931393 =
            ((V acc.id).toNat * 2 ^ k + (V a.id).toNat % 2 ^ k * (V v.id).toNat) %
              72057560751931393))
  | 0, n', es', acc, _, h, _ => by
    unfold hornerW
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, h, fun _ _ =>
      ⟨fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), by
        rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.zero_mul, Nat.add_zero]⟩⟩
  | k + 1, n', es', acc, le, h, hk64 => by
    unfold hornerW
    mstep s hs
    mstep m hm
    mstep d hd
    mstep t ht
    mstep x hx
    by_cases h6 : k % 6 = 0
    · rw [ite_eq_left h6]
      refine (bwp_fold56W (by widx)).step ?_
      intro y _ _ _ ⟨_, by_, hy⟩
      refine (bwp_hornerW ha hv k (by omega) by_ (by omega)).weaken ?_
      intro o _ _ _ ⟨_, bo, ho⟩
      refine ⟨by omega, bo, fun hvlt hfit => ?_⟩
      have hfit' : (V acc.id).toNat + 144115188075855872 ≤ hornerRoom k * 216181578206806016 := by
        rcases hfit with h0 | h0
        · exact absurd h0 (Nat.succ_ne_zero k)
        · rwa [Nat.add_sub_cancel] at h0
      have hroom := hornerRoom_le k
      have ex : (V x.id).toNat =
          2 * (V acc.id).toNat + (V a.id).toNat / 2 ^ k % 2 * (V v.id).toNat := by
        rw [hx, hm, hs, ofNat8 (by omega), ht, hd]
        exact horner_step (Nat.le_trans hfit' (Nat.mul_le_mul_right _ hroom)) hvlt
      have lx := (V x.id).isLt
      have hylt : (V y.id).toNat < 72066390130950144 := by
        rw [hy]; exact fold56N_lt (by omega)
      have hymod : (V y.id).toNat % 72057560751931393 = (V x.id).toNat % 72057560751931393 := by
        rw [hy]; exact fold56N_mod _
      have hfitk : HornerFits k (V y.id).toNat := by
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          refine Or.inr ?_
          rw [hj, Nat.add_sub_cancel, hornerRoom_after_fold (by rw [← hj]; exact h6)]
          omega
      obtain ⟨h0, hlt, hmod⟩ := ho hvlt hfitk
      refine ⟨fun hk => absurd hk (Nat.succ_ne_zero k), fun _ => ?_,
        horner_cong _ _ _ _ _ _ k ex hymod hmod⟩
      by_cases hk0 : k = 0
      · rw [h0 hk0]; exact hylt
      · exact hlt (by omega)
    · rw [ite_eq_right h6]
      refine (SemBWP.pure (Post := fun (y : W .u64) _ _ => y = x) (fun _ _ _ => rfl)).step ?_
      intro y _ _ _ ey
      refine (bwp_hornerW ha hv k (by omega) (by rw [ey]; omega) (by omega)).weaken ?_
      intro o _ _ _ ⟨_, bo, ho⟩
      refine ⟨by omega, bo, fun hvlt hfit => ?_⟩
      have hfit' : (V acc.id).toNat + 144115188075855872 ≤ hornerRoom k * 216181578206806016 := by
        rcases hfit with h0 | h0
        · exact absurd h0 (Nat.succ_ne_zero k)
        · rwa [Nat.add_sub_cancel] at h0
      have hroom := hornerRoom_le k
      have ex : (V y.id).toNat =
          2 * (V acc.id).toNat + (V a.id).toNat / 2 ^ k % 2 * (V v.id).toNat := by
        rw [ey, hx, hm, hs, ofNat8 (by omega), ht, hd]
        exact horner_step (Nat.le_trans hfit' (Nat.mul_le_mul_right _ hroom)) hvlt
      have hbv := bit_mul_le ((V a.id).toNat / 2 ^ k) (V v.id).toNat
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hfitk : HornerFits k (V y.id).toNat := by
        refine Or.inr ?_
        have hp : hornerRoom j = 2 * hornerRoom (j + 1) :=
          hornerRoom_pred (by rw [← hj]; exact h6)
        rw [hj, Nat.add_sub_cancel, hp, ← hj]
        omega
      obtain ⟨_, hlt, hmod⟩ := ho hvlt hfitk
      exact ⟨fun hk => absurd hk (Nat.succ_ne_zero k), fun _ => hlt (by omega),
        horner_cong _ _ _ _ _ _ k ex rfl hmod⟩

/-- `(a mod 2^56) v` modulo `q`, below `2^56 + 2^43`, for `v` below `2^57`. -/
theorem bwp_mulQ56 {es : ESt} {zero a v : W .u64} (hz : zero.id < n) (z : V zero.id = 0#64)
    (ha : a.id < n) (hv : v.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hornerW a v 56 zero) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧
      ((V v.id).toNat < 144115188075855872 →
        (V o.id).toNat < 72066390130950144 ∧
        (V o.id).toNat % 72057560751931393 =
          (V a.id).toNat % 2 ^ 56 * (V v.id).toNat % 72057560751931393)) := by
  refine (bwp_hornerW ha hv 56 (Nat.le_refl _) hz (by decide)).weaken ?_
  intro o n' _ _ ⟨le, bo, ho⟩
  refine ⟨le, bo, fun hvlt => ?_⟩
  have e0 : (V zero.id).toNat = 0 := (congrArg BitVec.toNat z).trans rfl
  have hfit : HornerFits 56 (V zero.id).toNat := by
    refine Or.inr ?_
    rw [e0]
    decide
  obtain ⟨_, hlt, hmod⟩ := ho hvlt hfit
  refine ⟨hlt (by decide), ?_⟩
  rw [hmod, e0, Nat.zero_mul, Nat.zero_add]

/-- `(a mod 2^57) v` modulo `q`, below `2^56 + 2^43`, for `v` below `2^57`. -/
theorem bwp_mulQ57 {es : ESt} {zero a v : W .u64} (hz : zero.id < n) (z : V zero.id = 0#64)
    (ha : a.id < n) (hv : v.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hornerW a v 57 zero) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧
      ((V v.id).toNat < 144115188075855872 →
        (V o.id).toNat < 72066390130950144 ∧
        (V o.id).toNat % 72057560751931393 =
          (V a.id).toNat % 2 ^ 57 * (V v.id).toNat % 72057560751931393)) := by
  refine (bwp_hornerW ha hv 57 (Nat.le_refl _) hz (by decide)).weaken ?_
  intro o n' _ _ ⟨le, bo, ho⟩
  refine ⟨le, bo, fun hvlt => ?_⟩
  have e0 : (V zero.id).toNat = 0 := (congrArg BitVec.toNat z).trans rfl
  have hfit : HornerFits 57 (V zero.id).toNat := by
    refine Or.inr ?_
    rw [e0]
    decide
  obtain ⟨_, hlt, hmod⟩ := ho hvlt hfit
  refine ⟨hlt (by decide), ?_⟩
  rw [hmod, e0, Nat.zero_mul, Nat.zero_add]

end

/-! ## The premises, inhabited; and what the rule refuses -/

/-- The accumulator `0` fits before 56 and before 57 bits. -/
theorem hornerFits_zero : HornerFits 56 0 ∧ HornerFits 57 0 :=
  ⟨Or.inr (by decide), Or.inr (by decide)⟩

/-- An accumulator of `2^63` does not fit before the six bits that end in a reduction: its sixth
doubling would pass `2^64`. -/
#tooth tooth_horner_overflow : ¬ HornerFits 6 9223372036854775808 := by
  intro h
  rcases h with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.bwp_hornerW PanZk.Zkvm.QuorumCertBook.bwp_mulQ56
  PanZk.Zkvm.QuorumCertBook.bwp_mulQ57 PanZk.Zkvm.QuorumCertBook.horner_cong
  PanZk.Zkvm.QuorumCertBook.horner_step PanZk.Zkvm.QuorumCertBook.hornerFits_zero
  PanZk.Zkvm.QuorumCertBook.tooth_horner_overflow
