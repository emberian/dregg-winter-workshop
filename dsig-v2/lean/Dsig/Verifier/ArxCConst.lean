import Dsig.Verifier.ArxCSlotsRun

/-! # The constant words and the compiled constant `cstSum`

The positions phase of `Dsig.Verifier.ArxC.receive` adds `f(0)`, the constraint sum of the program
on the slot whose every bit is zero, to its target. The compiled code reads it from the
statement's constant words (`ArxC.c0`, checked by `ArxC.wordsOk` against `ArxC.constOp`) and sums
them against the side tables (`ArxC.cstSum`). At the model instance over `E`, for a statement the
compiled `wordsOk` accepts:

* `c0_bits`, `c0_bit`: bit `b` of the constant word of register `r` is bit `b` of register `r` of
  the program run on the zero slot (`ArxCSlots.regB … (fun _ => false)`), and the word has no bit
  at or above the width. The proof is the induction over the ops of `constOp_bits`: per tag, the
  shifts, masks and the arithmetic shift of `UInt64` give the bits of `ArxCSlots.opBitG` over
  `Bool`.
* `cstSum_eq`: `ArxC.cstSum` is `ArxCSlots.fOf` of the decoded program at the zero slot, with the
  side tables at `cw` holding `side(γ, i) · base(j, b)`.
* `cstOk`: the hypothesis `ArxCPosRun.CstOk` the positions phase's soundness takes.
-/

namespace Dsig.Verifier.ArxCConst

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots Dsig.Verifier.ArxCSlotsRun
open Dsig.Compiler
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}

set_option autoImplicit false

/-! ## Words as bits -/

/-- The word `x` has the bits `f` below `W` and none at or above it. -/
def Bits (W : Nat) (x : UInt64) (f : Nat → Bool) : Prop := ∀ b, x.toNat.testBit b = (decide (b < W) && f b)

section bits

variable {W : Nat}

theorem bits_congr {x : UInt64} {f g : Nat → Bool} (h : Bits W x f) (hfg : ∀ b, b < W → f b = g b) : Bits W x g :=
  fun b => by
    rw [h b]
    by_cases hb : b < W
    · rw [hfg b hb]
    · simp [hb]

theorem bits_xor {x y : UInt64} {f g : Nat → Bool} (hx : Bits W x f) (hy : Bits W y g) :
    Bits W (x ^^^ y) (fun b => f b ^^ g b) := fun b => by
  rw [UInt64.toNat_xor, Nat.testBit_xor, hx b, hy b]
  cases decide (b < W) <;> simp

theorem bits_and {x y : UInt64} {f g : Nat → Bool} (hx : Bits W x f) (hy : Bits W y g) :
    Bits W (x &&& y) (fun b => f b && g b) := fun b => by
  rw [UInt64.toNat_and, Nat.testBit_and, hx b, hy b]
  cases decide (b < W) <;> simp

theorem bits_or {x y : UInt64} {f g : Nat → Bool} (hx : Bits W x f) (hy : Bits W y g) :
    Bits W (x ||| y) (fun b => f b || g b) := fun b => by
  rw [UInt64.toNat_or, Nat.testBit_or, hx b, hy b]
  cases decide (b < W) <;> simp

theorem bits_zero : Bits W 0 (fun _ => false) := fun b => by simp

theorem bits_one (hW : 0 < W) : Bits W 1 (fun b => decide (b = 0)) := fun b => by
  show Nat.testBit 1 b = _
  by_cases h : b = 0
  · subst h; simp [hW]
  · have : Nat.testBit 1 b = false := by
      cases h1 : Nat.testBit 1 b
      · rfl
      · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h1) h
    rw [this]; simp [h]

/-- A word below `2^W` has its own bits. -/
theorem bits_self {x : UInt64} (hx : x.toNat < 2 ^ W) : Bits W x (fun b => x.toNat.testBit b) := fun b => by
  by_cases hb : b < W
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem bits_mask {m : UInt64} (hm : m.toNat = 2 ^ W - 1) : Bits W m (fun _ => true) := fun b => by
  rw [hm, Nat.testBit_two_pow_sub_one]; simp

/-- A word that the mask keeps is below `2^W`. -/
theorem lt_of_mask {x m : UInt64} (hm : m.toNat = 2 ^ W - 1) (h : (x &&& m == x) = true) : x.toNat < 2 ^ W := by
  have h' : x &&& m = x := beq_iff_eq.1 h
  have := congrArg UInt64.toNat h'
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod] at this
  rw [← this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bits_shr {x k : UInt64} {f : Nat → Bool} (hx : Bits W x f) (hk : k.toNat < 64) :
    Bits W (x >>> k) (fun b => if b + k.toNat < W then f (b + k.toNat) else false) := fun b => by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.testBit_shiftRight, hx]
  by_cases h1 : b + k.toNat < W
  · simp [h1, show b < W by omega, Nat.add_comm]
  · simp [h1, show ¬ k.toNat + b < W by omega]

theorem bits_shl {x k m : UInt64} {f : Nat → Bool} (hW : W ≤ 64) (hx : Bits W x f) (hk : k.toNat < 64)
    (hm : m.toNat = 2 ^ W - 1) :
    Bits W ((x <<< k) &&& m) (fun b => if k.toNat ≤ b then f (b - k.toNat) else false) := fun b => by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, hm, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < W
  · by_cases h1 : k.toNat ≤ b
    · rw [hx]; simp [hb, h1, show b < 64 by omega, show b - k.toNat < W by omega]
    · simp [hb, h1]
  · simp [hb]

/-- A rotation by `0 < k < W` within `W` bits. -/
theorem bits_rotr {x k m wv : UInt64} {f : Nat → Bool} (hW : W ≤ 64) (hx : Bits W x f) (hwv : wv.toNat = W)
    (hk0 : 0 < k.toNat) (hk : k.toNat < W) (hm : m.toNat = 2 ^ W - 1) :
    Bits W (((x >>> k) ||| (x <<< (wv - k))) &&& m) (fun b => f ((b + k.toNat) % W)) := fun b => by
  have hs : (wv - k).toNat = W - k.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hwv]
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftRight,
    UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (show k.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show W - k.toNat < 64 by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, hm, Nat.testBit_two_pow_sub_one, hx, hx]
  show _ = (decide (b < W) && f ((b + k.toNat) % W))
  by_cases hb : b < W
  · by_cases h1 : b + k.toNat < W
    · rw [Nat.mod_eq_of_lt h1]
      simp [hb, show ¬ b ≥ W - k.toNat by omega, Nat.add_comm, h1]
    · rw [show (b + k.toNat) % W = b - (W - k.toNat) by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
      simp [hb, show ¬ k.toNat + b < W by omega, show b < 64 by omega, show b ≥ W - k.toNat by omega,
        show b - (W - k.toNat) < W by omega]
  · simp [hb]

theorem testBit_one (b : Nat) : Nat.testBit 1 b = decide (b = 0) := by
  by_cases h : b = 0
  · subst h; rfl
  · cases h1 : Nat.testBit 1 b
    · simp [h]
    · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h1) h

/-- An arithmetic shift by `k < W` within `W` bits (`ArxC.sarW`). -/
theorem bits_sar {x k m wv : UInt64} {f : Nat → Bool} (hW0 : 0 < W) (hW : W ≤ 64) (hx : Bits W x f)
    (hwv : wv.toNat = W) (hk : k.toNat < W) (hm : m.toNat = 2 ^ W - 1) :
    Bits W (if (x >>> (wv - 1)) &&& 1 == 1 then (x >>> k) ||| (m &&& ~~~(m >>> k)) else x >>> k)
      (fun b => f (if b + k.toNat < W then b + k.toNat else W - 1)) := by
  have hw1 : wv - 1 = UInt64.ofNat (W - 1) := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hwv]; simp; omega)), hwv, u_ofNat (by omega)]
    rfl
  rw [hw1, testBit_eq x (W - 1) (by omega), hx]
  simp only [show W - 1 < W by omega, decide_true, Bool.true_and]
  have hsh := bits_shr hx (show k.toNat < 64 by omega)
  intro b
  by_cases hf : f (W - 1) = true
  · simp only [hf, ↓reduceIte]
    rw [UInt64.toNat_or, Nat.testBit_or, hsh b, UInt64.toNat_and, Nat.testBit_and, hm,
      Nat.testBit_two_pow_sub_one, UInt64.toNat_not, show UInt64.size - 1 - (m >>> k).toNat =
        2 ^ 64 - ((m >>> k).toNat + 1) by unfold UInt64.size; omega,
      Nat.testBit_two_pow_sub_succ (m >>> k).toNat_lt, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega),
      Nat.testBit_shiftRight, hm, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < W
    · by_cases h1 : b + k.toNat < W
      · simp [hb, h1, show k.toNat + b < W by omega]
      · simp [hb, h1, show ¬ k.toNat + b < W by omega, show b < 64 by omega, hf]
    · simp [hb]
  · simp only [Bool.not_eq_true] at hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [hsh b]
    by_cases hb : b < W
    · by_cases h1 : b + k.toNat < W
      · simp [hb, h1]
      · simp [hb, h1, hf]
    · simp [hb]

/-- A fold of terms `acc ⊕ sh(code_u, cv(reg_u))` has the bits of `ArxCSlots.linFold` over
`Bool`, when every shift and every term's word have the bits of their specification. -/
theorem bits_linFold (R : Nat → Nat → Bool) (reg code : Nat → UInt64) (sh : UInt64 → UInt64 → UInt64)
    (cv : UInt64 → UInt64) (c : Nat) (acc : UInt64) (fa : Nat → Bool) (ha : Bits W acc fa)
    (hs : ∀ u, u < c → ∀ x f, Bits W x f → Bits W (sh (code u) x) (fun b => shBit false W f (shOf (code u)) b))
    (hr : ∀ u, u < c → Bits W (cv (reg u)) (R (reg u).toNat)) :
    ∀ m, m ≤ c → Bits W ((List.range m).foldl (fun a k => a ^^^ sh (code k) (cv (reg k))) acc)
      (fun b => linFold (· ^^ ·) false W R b ((List.range m).map fun u => ((reg u).toNat, shOf (code u))) (fa b))
  | 0, _ => ha
  | m + 1, hm => by
    have ih := bits_linFold R reg code sh cv c acc fa ha hs hr m (by omega)
    rw [List.range_succ, List.foldl_append, List.map_append]
    unfold linFold
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
    exact bits_xor ih (hs m (by omega) _ _ (hr m (by omega)))

end bits

/-! ## The constant words of an accepted statement -/

section words

variable (w : UInt64 → UInt64)

theorem mask_toNat (hok : ArxC.wordsOk (Wd w) = true) : (ArxC.maskW (Wd w)).toNat = 2 ^ wdOf w - 1 := by
  rcases (wfacts w hok).2.2.2.2.1 with h | h <;> (unfold ArxC.maskW wdOf; rw [h]; rfl)

/-- **A term's shift has the bits of `shBit`** (`ArxC.shApply`, `Sh.eval`), for a code that
`opOk` accepts. -/
theorem shApply_bits (hok : ArxC.wordsOk (Wd w) = true) (code x : UInt64) (f : Nat → Bool)
    (hx : Bits (wdOf w) x f)
    (hc : (decide (code >>> 8 ≤ 3) && (if code >>> 8 == 0 then code &&& 255 == 0 else decide (code &&& 255 < ArxC.wOf (Wd w))))
      = true) :
    Bits (wdOf w) (ArxC.shApply (Wd w) code x) (fun b => shBit false (wdOf w) f (shOf code) b) := by
  have hW := wdOf_pos w hok
  have hm := mask_toNat w hok
  have hwv : (ArxC.wOf (Wd w)).toNat = wdOf w := rfl
  unfold ArxC.shApply shOf
  simp only []
  generalize code >>> 8 = tg at hc ⊢
  generalize code &&& 255 = k at hc ⊢
  by_cases t0 : tg = 0
  · subst t0
    exact bits_congr hx fun b _ => rfl
  have e0 : (tg == 0) = false := by simp [t0]
  simp only [e0, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  have hk : k.toNat < wdOf w := by rw [← hwv]; exact UInt64.lt_iff_toNat_lt.1 hc.2
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true]
    have hmod : (k % ArxC.wOf (Wd w) == 0) = decide (k.toNat = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_mod, hwv,
        Nat.mod_eq_of_lt hk]; rfl
    rw [hmod]
    by_cases hk0 : k.toNat = 0
    · simp only [hk0, decide_true, ite_true]
      exact bits_congr hx fun b hb => by simp [shBit, Nat.mod_eq_of_lt hb]
    · simp only [hk0, decide_false, Bool.false_eq_true, ite_false]
      exact bits_rotr hW.2 hx hwv (by omega) hk hm
  have e1 : (tg == 1) = false := by simp [t1]
  have hle : ¬ (ArxC.wOf (Wd w) ≤ k) := fun h => by
    have := UInt64.le_iff_toNat_le.1 h; rw [hwv] at this; omega
  by_cases t2 : tg = 2
  · subst t2
    simp only [beq_self_eq_true, ite_true, e1, Bool.false_eq_true, ite_false, hle]
    exact bits_shr hx (by omega)
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e1, e2, Bool.false_eq_true, ite_false, hle]
  exact bits_shl hW.2 hx (by omega) hm

theorem carryG_false (b : Nat) : carryG false (fun _ => false) b = false := by
  unfold carryG; split <;> rfl

/-- **Op `o`'s constant word has the bits of its register on the zero slot**: when the constant
words of the registers before it have the bits `R`, `constOp o` has the bits of `opBitG` over
`Bool` of the decoded op, its advice word zero. -/
theorem constOp_bits (hok : ArxC.wordsOk (Wd w) = true) {o : Nat} (ho : o < (ArxC.nOps (Wd w)).toNat)
    (R : Nat → Nat → Bool)
    (hR : ∀ r : UInt64, r.toNat < (ArxC.nIn (Wd w)).toNat + o → Bits (wdOf w) (ArxC.c0 (Wd w) r) (R r.toNat)) :
    Bits (wdOf w) (ArxC.constOp (Wd w) (UInt64.ofNat o)) (opBitG (· ^^ ·) false id R (fun _ => false) (opAt w o)) := by
  obtain ⟨hn, hN, _, hT, _, _, hops, _⟩ := wfacts w hok
  have hW := wdOf_pos w hok
  have hm := mask_toNat w hok
  have hwv : (ArxC.wOf (Wd w)).toNat = wdOf w := rfl
  have hop := hops o ho
  have hR' : ∀ r, ArxC.regOk (Wd w) (UInt64.ofNat o) r = true → Bits (wdOf w) (ArxC.c0 (Wd w) r) (R r.toNat) :=
    fun r h => hR r (regOk_nat w o (by omega) hn r h)
  have hlit : ∀ v : UInt64, (v &&& ArxC.maskW (Wd w) == v) = true →
      Bits (wdOf w) v (fun b => (BitVec.ofNat (wdOf w) v.toNat).getLsbD b) := fun v hv =>
    bits_congr (bits_self (lt_of_mask hm hv)) fun b hb => by rw [BitVec.getLsbD_ofNat]; simp [hb]
  unfold ArxC.constOp opAt
  unfold ArxC.opOk at hop
  simp only [] at hop ⊢
  generalize ArxC.tagOf (Wd w) (UInt64.ofNat o) = tg at hop ⊢
  by_cases t0 : tg = 0
  · subst t0
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hop ⊢
    exact bits_congr (bits_xor (hR' _ hop.1) (hR' _ hop.2)) fun b _ => by simp [opBitG, carryG_false]
  have e0 : (tg == 0) = false := by simp [t0]
  simp only [e0, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hop ⊢
    exact bits_congr (bits_xor (hR' _ hop.1) (hlit _ hop.2)) fun b _ => by simp [opBitG, carryG_false]
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t2 : tg = 2
  · subst t2
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hop ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hall⟩ := hop
    have hb' := UInt64.le_iff_toNat_le.1 hb
    have hc' := UInt64.le_iff_toNat_le.1 hc
    rw [UInt64.toNat_sub_of_le _ _ hb] at hc'
    have hT' : (ArxC.nTerms (Wd w)).toNat < 2 ^ 24 := hT
    have hbu : ∀ u, u < (ArxC.opC (Wd w) (UInt64.ofNat o)).toNat →
        ArxC.opB (Wd w) (UInt64.ofNat o) + UInt64.ofNat u = UInt64.ofNat ((ArxC.opB (Wd w) (UInt64.ofNat o)).toNat + u) :=
      fun u hu => by
        apply UInt64.toNat_inj.1
        rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega)]
    rw [loop_eq]
    have hl := bits_linFold R (fun u => ArxC.termReg (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + UInt64.ofNat u))
      (fun u => ArxC.termCode (Wd w) (ArxC.opB (Wd w) (UInt64.ofNat o) + UInt64.ofNat u)) (ArxC.shApply (Wd w))
      (ArxC.c0 (Wd w)) (ArxC.opC (Wd w) (UInt64.ofNat o)).toNat (ArxC.opA (Wd w) (UInt64.ofNat o)) _ (hlit _ ha)
      (fun u hu x f hx => by
        have h := allW_true _ _ hall u hu
        simp only [Bool.and_eq_true] at h
        exact shApply_bits w hok _ x f hx (by simp only [Bool.and_eq_true]; exact ⟨h.1.2, h.2⟩))
      (fun u hu => by
        have h := allW_true _ _ hall u hu
        simp only [Bool.and_eq_true] at h
        exact hR' _ h.1.1)
      _ (Nat.le_refl _)
    refine bits_congr hl fun b hb => ?_
    simp only [opBitG, id]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    rw [hbu u (List.mem_range.1 hu)]
    rfl
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e2, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t3 : tg = 3
  · subst t3
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hop ⊢
    exact bits_congr (hR' _ hop.2) fun b _ => by simp [opBitG]
  have e3 : (tg == 3) = false := by simp [t3]
  simp only [e3, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t7 : tg = 7
  · subst t7
    simp only [show ((7 : UInt64) == 4) = false from rfl, show ((7 : UInt64) == 5) = false from rfl,
      show ((7 : UInt64) == 8) = false from rfl, beq_self_eq_true, Bool.or_false, ite_true,
      Bool.false_eq_true, ite_false, Bool.and_eq_true] at hop ⊢
    exact bits_congr (bits_xor (bits_xor (hR' _ hop.1) (bits_xor (hR' _ hop.2) (bits_mask hm))) (bits_one (by omega)))
      fun b _ => by by_cases h0 : b = 0 <;> simp [opBitG, carryG_false, h0]
  have e7 : (tg == 7) = false := by simp [t7]
  by_cases t8 : tg = 8
  · subst t8
    simp only [show ((8 : UInt64) == 4) = false from rfl, show ((8 : UInt64) == 5) = false from rfl,
      show ((8 : UInt64) == 7) = false from rfl, beq_self_eq_true, Bool.or_false, Bool.or_true, ite_true,
      Bool.false_eq_true, ite_false, Bool.and_eq_true] at hop ⊢
    exact bits_congr (bits_one (by omega)) fun b _ => by by_cases h0 : b = 0 <;> simp [opBitG, h0]
  have e8 : (tg == 8) = false := by simp [t8]
  simp only [e7, e8, Bool.false_eq_true, ite_false, Bool.or_false] at hop ⊢
  by_cases t9 : tg = 9
  · subst t9
    simp only [show ((9 : UInt64) == 4) = false from rfl, show ((9 : UInt64) == 5) = false from rfl, beq_self_eq_true,
      Bool.or_false, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hop ⊢
    exact bits_congr (bits_and (hR' _ hop.1) (hlit _ hop.2)) fun b _ => by
      simp only [opBitG]; split <;> simp_all
  have e9 : (tg == 9) = false := by simp [t9]
  simp only [e9, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t10 : tg = 10
  · subst t10
    simp only [show ((10 : UInt64) == 4) = false from rfl, show ((10 : UInt64) == 5) = false from rfl, beq_self_eq_true,
      Bool.or_false, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hop ⊢
    unfold ArxC.sarW
    exact bits_congr (bits_sar (by omega) hW.2 (hR' _ hop.1) hwv (by rw [← hwv]; exact UInt64.lt_iff_toNat_lt.1 hop.2) hm)
      fun b _ => by simp [opBitG]
  have e10 : (tg == 10) = false := by simp [t10]
  simp only [e10, Bool.false_eq_true, ite_false] at hop ⊢
  have hz : ∀ op : Arx.Op (wdOf w), (op = .mul (ArxC.opA (Wd w) (UInt64.ofNat o)).toNat (ArxC.opB (Wd w) (UInt64.ofNat o)).toNat ∨
      op = .mulhi (ArxC.opA (Wd w) (UInt64.ofNat o)).toNat (ArxC.opB (Wd w) (UInt64.ofNat o)).toNat ∨
      op = .copy (ArxC.opA (Wd w) (UInt64.ofNat o)).toNat) →
      Bits (wdOf w) 0 (opBitG (· ^^ ·) false id R (fun _ => false) op) := fun op h =>
    bits_congr bits_zero fun b _ => by rcases h with rfl | rfl | rfl <;> rfl
  by_cases t4 : tg = 4
  · subst t4; exact hz _ (Or.inl rfl)
  have e4 : (tg == 4) = false := by simp [t4]
  by_cases t5 : tg = 5
  · subst t5; exact hz _ (Or.inr (Or.inl rfl))
  have e5 : (tg == 5) = false := by simp [t5]
  simp only [e4, e5, Bool.false_eq_true, ite_false, Bool.or_false] at hop ⊢
  exact hz _ (Or.inr (Or.inr rfl))

/-- **The constant words are the registers of the zero slot**: for every register `r` of an
accepted statement, the word `c0 r` has bit `b` of register `r` of the decoded program run on the
slot whose every bit is zero (`regTB`, the forward run over `Bool`), and no bit at or above the
width. -/
theorem c0_bits (hok : ArxC.wordsOk (Wd w) = true) :
    ∀ r, r < (ArxC.nIn (Wd w)).toNat + (ArxC.nOps (Wd w)).toNat →
      Bits (wdOf w) (ArxC.c0 (Wd w) (UInt64.ofNat r))
        (regTB (decode w) (posN w) (fun _ => false) (decode w).ops.length r) := by
  have hok' := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hin0, hops0, _⟩ := hok'
  obtain ⟨hn, hN, _⟩ := wfacts w hok
  obtain ⟨_, hwf, _, _, _⟩ := wordsOk_sound w hok
  have hplen := decode_length w
  have hpin : (decode w).inputs = (ArxC.nIn (Wd w)).toNat := rfl
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro hr
  by_cases hrn : r < (ArxC.nIn (Wd w)).toNat
  · have h0 : ArxC.c0 (Wd w) (UInt64.ofNat r) = 0 := beq_iff_eq.1 (allW_true _ _ hin0 r hrn)
    rw [h0]
    exact bits_congr bits_zero fun b _ => by
      rw [regTB, regT_low _ _ _ _ _ _ _ _ r b (by rw [hpin]; exact hrn)]
  · obtain ⟨o, rfl⟩ : ∃ o, r = (ArxC.nIn (Wd w)).toNat + o := ⟨r - (ArxC.nIn (Wd w)).toNat, by omega⟩
    have ho : o < (ArxC.nOps (Wd w)).toNat := by omega
    have hc : ArxC.c0 (Wd w) (ArxC.nIn (Wd w) + UInt64.ofNat o) = ArxC.constOp (Wd w) (UInt64.ofNat o) :=
      beq_iff_eq.1 (allW_true _ _ hops0 o ho)
    have hro : ArxC.nIn (Wd w) + UInt64.ofNat o = UInt64.ofNat ((ArxC.nIn (Wd w)).toNat + o) := by
      apply UInt64.toNat_inj.1
      rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega), u_ofNat (by omega)]
    rw [← hro, hc]
    have hwfo : (opAt w o).WF ((decode w).inputs + o) := by
      have := opsWF_get (decode w).ops (decode w).inputs hwf.1 o (by omega)
      rwa [decode_getD w o ho] at this
    refine bits_congr (constOp_bits w hok ho (regTB (decode w) (posN w) (fun _ => false) (decode w).ops.length)
      fun r' hr' => ?_) fun b hb => ?_
    · have := ih r'.toNat (by omega) (by omega)
      rwa [UInt64.ofNat_toNat] at this
    · have hst := regT_stable (· ^^ ·) false id (decode w).inputs (decode w).ops (fun _ => false) (posN w) (o + 1)
        ((decode w).ops.length - (o + 1)) ((ArxC.nIn (Wd w)).toNat + o) b (by omega)
      rw [show o + 1 + ((decode w).ops.length - (o + 1)) = (decode w).ops.length by omega] at hst
      rw [regTB, hst]
      simp only [regT, show (ArxC.nIn (Wd w)).toNat + o = (decode w).inputs + o from rfl, ite_true,
        decode_getD w o ho]
      refine (opBitG_congr _ _ _ _ _ _ _ _ (fun r' hr' b' _ =>
        (regT_stable (· ^^ ·) false id (decode w).inputs (decode w).ops (fun _ => false) (posN w) o
          ((decode w).ops.length - o) r' b' hr').symm.trans (by rw [show o + ((decode w).ops.length - o)
            = (decode w).ops.length by omega]))
        (fun _ _ _ => rfl) hwfo hb).symm

/-- **`c0_bit`**: bit `b < w` of the constant word of register `r` is bit `b` of register `r` of
the decoded program on the zero slot (`ArxCSlots.regB`, read from `Arx.linOps`). -/
theorem c0_bit (hok : ArxC.wordsOk (Wd w) = true) (r : Nat)
    (hr : r < (decode w).inputs + (ArxC.nOps (Wd w)).toNat) (b : Nat) (hb : b < wdOf w) :
    (ArxC.c0 (Wd w) (UInt64.ofNat r)).toNat.testBit b = regB (decode w) (posN w) (fun _ => false) r b := by
  obtain ⟨_, hwf, _, _, _⟩ := wordsOk_sound w hok
  rw [c0_bits w hok r hr b, regB_eq _ _ _ hwf r hb]
  simp [hb]

/-- `c0_bit` at a register given as a word. -/
theorem c0_bitU (hok : ArxC.wordsOk (Wd w) = true) (r : UInt64)
    (hr : r.toNat < (decode w).inputs + (ArxC.nOps (Wd w)).toNat) (b : Nat) (hb : b < wdOf w) :
    (ArxC.c0 (Wd w) r).toNat.testBit b = regB (decode w) (posN w) (fun _ => false) r.toNat b := by
  have := c0_bit w hok r.toNat hr b hb
  rwa [UInt64.ofNat_toNat] at this

end words

/-! ## `cstSum` is `f(0)` -/

section cst

variable (env : Env E)

theorem c0_m (r : UInt64) : ArxC.c0 (Model env) r = ArxC.c0 (Wd env.w) r := rfl
theorem maskW_m : ArxC.maskW (Model env) = ArxC.maskW (Wd env.w) := rfl
theorem outReg_m' (q : UInt64) : ArxC.outReg (Model env) q = ArxC.outReg (Wd env.w) q := rfl

/-- A side table entry read from a list that holds the side tables at `cw`. -/
theorem tw0 (hok : ArxC.wordsOk (Wd env.w) = true) (t : Tok env) (cw : UInt64) (base : Nat → Nat → E) (γ : E)
    (hlen : t.s.length < 2 ^ 40) (hcw : cw.toNat + 8 * wdOf env.w ≤ t.s.length)
    (htw : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
      t.s.getD (cw.toNat + (2 * i + jj) * wdOf env.w + b) zero = mul (sideC γ i) (base jj b))
    (i j : UInt64) (hi : i.toNat < 4) (hj : j.toNat < 2) (b : Nat) (hb : b < wdOf env.w) :
    (ArxC.tw (H := Model env) t cw i j (UInt64.ofNat b) : E) = mul (sideC γ i.toNat) (base j.toNat b) := by
  obtain ⟨s, d, n, ok⟩ := t
  have h := tw_eq env hok ⟨s, d, n, ok⟩ cw base γ (by have := hlen; omega) hcw htw [] i j hi hj b hb
  simpa using h

/-- **`wdot`**: the side table `i` summed over the set bits of `x`. -/
theorem wdot_eq (hok : ArxC.wordsOk (Wd env.w) = true) (t : Tok env) (cw : UInt64) (base : Nat → Nat → E) (γ : E)
    (hlen : t.s.length < 2 ^ 40) (hcw : cw.toNat + 8 * wdOf env.w ≤ t.s.length)
    (htw : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
      t.s.getD (cw.toNat + (2 * i + jj) * wdOf env.w + b) zero = mul (sideC γ i) (base jj b))
    (i j x : UInt64) (hi : i.toNat < 4) (hj : j.toNat < 2) :
    (ArxC.wdot (H := Model env) t cw i j x : E) =
      sumTo (fun b => mul (bitVal (x.toNat.testBit b)) (mul (sideC γ i.toNat) (base j.toNat b))) (wdOf env.w) := by
  have hW := wdOf_pos env.w hok
  have hm : ((2 * i + j) * ArxC.wOf (Model env)).toNat = (2 * i.toNat + j.toNat) * wdOf env.w := by
    rw [UInt64.toNat_mul, u_add (by rw [UInt64.toNat_mul]; simp; omega), UInt64.toNat_mul,
      show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (show 2 * i.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by
      have : (2 * i.toNat + j.toNat) * wdOf env.w ≤ 9 * 64 := Nat.mul_le_mul (by omega) hW.2
      change (2 * i.toNat + j.toNat) * wdOf env.w < 2 ^ 64; omega)
  have h9 : (2 * i.toNat + j.toNat) * wdOf env.w ≤ 9 * 64 := Nat.mul_le_mul (by omega) hW.2
  have hc : (cw + (2 * i + j) * ArxC.wOf (Model env)).toNat = cw.toNat + (2 * i.toNat + j.toNat) * wdOf env.w := by
    rw [u_add (by rw [hm]; omega), hm]
  unfold ArxC.wdot
  rw [msum_def]
  refine sumTo_congr _ fun b hb => ?_
  change b < wdOf env.w at hb
  cases x.toNat.testBit b
  · simp only [Bool.false_eq_true, ite_false, bitVal, zero_mul]
  · simp only [ite_true, bitVal, one_mul]
    rw [← tw0 env hok t cw base γ hlen hcw htw i j hi hj b hb]
    unfold ArxC.tw
    rw [get_def, hc, u_add (by rw [hc, u_ofNat (by omega)]; omega), hc, u_ofNat (by omega)]

/-- The zero slot. -/
abbrev x0 : Nat → Bool := fun _ => false

theorem sideC0 (γ : E) : sideC γ 0 = one := rfl
theorem sideC1 (γ : E) : sideC γ 1 = γ := rfl
theorem sideC2 (γ : E) : sideC γ 2 = mul γ γ := rfl
theorem sel3_0 {G : Type} (a b c : G) : sel3 0 a b c = a := rfl
theorem sel3_1 {G : Type} (a b c : G) : sel3 1 a b c = b := rfl
theorem sel3_2 {G : Type} (a b c : G) : sel3 2 a b c = c := rfl
theorem bitVal_true' : (bitVal true : E) = one := rfl
theorem bitVal_false' : (bitVal false : E) = zero := rfl
theorem bitVal_not (a : Bool) : (bitVal (!a) : E) = add one (bitVal a) := by
  cases a
  · show one = add one zero; rw [add_zero]
  · show zero = add one one; rw [Dsig.Compiler.ArxSkipSound.one_add_one]
theorem advB_x0 {w : Nat} (p : Arx.Prog w) (pos : Nat → Nat → Nat) (o b : Nat) : advB p pos x0 o b = false := rfl
theorem carryG_x0 {w : Nat} (p : Arx.Prog w) (pos : Nat → Nat → Nat) (o b : Nat) :
    carryG false (advB p pos x0 o) b = false := by
  unfold carryG; split <;> rfl

/-- Op `o`'s term of `f(0)`. -/
noncomputable def cstTermS (base : Nat → Nat → E) (γ : E) (s : List E) (o : Nat) : E :=
  if ((decode env.w).ops.getD o (.copy 0)).advised then
    mul (eqTab s (advAt (decode env.w).ops o / 2))
      (kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o) (fun i b => bitVal (sideB (decode env.w) (posN env.w) x0 o i b)))
  else zero

variable (hok : ArxC.wordsOk (Wd env.w) = true) (t : Tok env) (cw : UInt64) (base : Nat → Nat → E) (γ : E)
  (hlen : t.s.length < 2 ^ 40) (hcw : cw.toNat + 8 * wdOf env.w ≤ t.s.length)
  (htw : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
    t.s.getD (cw.toNat + (2 * i + jj) * wdOf env.w + b) zero = mul (sideC γ i) (base jj b))

set_option linter.unusedSimpArgs false in
include hok hlen hcw htw in
/-- **An advised op's term of `cstSum` is `kSum` of its constraint sides on the zero slot.** -/
theorem opConst_eq {o : Nat} (ho : o < (ArxC.nOps (Wd env.w)).toNat) (hadv : (opAt env.w o).advised = true) :
    (ArxC.opConst (H := Model env) t cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o)) : E) =
      kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o)
        (fun i b => bitVal (sideB (decode env.w) (posN env.w) x0 o i b)) := by
  obtain ⟨hn, hN, _, _, _, _, hops, _⟩ := wfacts env.w hok
  have hW := wdOf_pos env.w hok
  have hm := mask_toNat env.w hok
  have hA : advAt (decode env.w).ops o ≤ o := by
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hop := hops o ho
  have hj : (UInt64.ofNat (advAt (decode env.w).ops o) &&& 1).toNat = advAt (decode env.w).ops o % 2 := by
    rw [UInt64.toNat_and, u_ofNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hj2 : (UInt64.ofNat (advAt (decode env.w).ops o) &&& 1).toNat < 2 := by rw [hj]; omega
  have wd := wdot_eq env hok t cw base γ hlen hcw htw
  have cb : ∀ r : UInt64, r.toNat < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat → ∀ b, b < wdOf env.w →
      (ArxC.c0 (Wd env.w) r).toNat.testBit b = regB (decode env.w) (posN env.w) x0 r.toNat b := c0_bitU env.w hok
  have rk : ∀ r, ArxC.regOk (Wd env.w) (UInt64.ofNat o) r = true →
      r.toNat < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat := fun r h => by
    have := regOk_nat env.w o (by omega) hn r h; change r.toNat < (ArxC.nIn (Wd env.w)).toNat + _; omega
  have s0 : (0 : UInt64).toNat = 0 := rfl
  have s1 : (1 : UInt64).toNat = 1 := rfl
  have s2 : (2 : UInt64).toNat = 2 := rfl
  have hmb : ∀ b, b < wdOf env.w → (ArxC.maskW (Wd env.w)).toNat.testBit b = true := fun b hb => by
    rw [hm, Nat.testBit_two_pow_sub_one]; simp [hb]
  unfold ArxC.opConst kSum sideB
  rw [decode_getD env.w o ho]
  revert hadv
  unfold opAt
  unfold ArxC.opOk at hop
  simp only [tagOf_m, opA_m, opB_m, opC_m, wOf_m, c0_m, maskW_m, add_def] at hop ⊢
  obtain ⟨tg, htg⟩ : ∃ tg, ArxC.tagOf (Wd env.w) (UInt64.ofNat o) = tg := ⟨_, rfl⟩
  simp only [htg] at hop ⊢
  intro hadv
  have fin : ∀ (f g : Nat → E), (∀ b, b < wdOf env.w → f b = g b) → sumTo f (wdOf env.w) = sumTo g (wdOf env.w) :=
    fun f g h => sumTo_congr _ h
  by_cases t0' : tg = 0
  · subst t0'
    simp only [beq_self_eq_true, Bool.true_or, ite_true, Bool.and_eq_true] at hop ⊢
    rw [wd _ _ _ (by decide) hj2, wd _ _ _ (by decide) hj2, ← sumTo_add]
    refine fin _ _ fun b hb => ?_
    rw [cb _ (rk _ hop.1) b hb, cb _ (rk _ hop.2) b hb, hj]
    simp only [s0, s1, s2, sideC0, sideC1, sideC2, opSideG, sel3_0, sel3_1, sel3_2, tri, carryG_x0, advB_x0,
      Bool.xor_false, Bool.false_xor, bitVal_xor, bitVal_true', bitVal_false', id, BitVec.getLsbD_ofNat, hb, decide_true,
      Bool.true_and]
    field_alg
  have e0 : (tg == 0) = false := by simp [t0']
  simp only [e0, Bool.false_or, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t3 : tg = 3
  · subst t3
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, show ((3 : UInt64) == 1) = false from rfl,
      show ((3 : UInt64) == 2) = false from rfl, Bool.false_eq_true, ite_false] at hop ⊢
    rw [wd _ _ _ (by decide) hj2, wd _ _ _ (by decide) hj2, ← sumTo_add]
    refine fin _ _ fun b hb => ?_
    rw [cb _ (rk _ hop.1.1) b hb, cb _ (rk _ hop.1.2) b hb, hj]
    simp only [s0, s1, s2, sideC0, sideC1, sideC2, opSideG, sel3_0, sel3_1, sel3_2, tri, carryG_x0, advB_x0,
      Bool.xor_false, Bool.false_xor, bitVal_xor, bitVal_true', bitVal_false', id, BitVec.getLsbD_ofNat, hb, decide_true,
      Bool.true_and]
    field_alg
  have e3 : (tg == 3) = false := by simp [t3]
  simp only [e3, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t1 : tg = 1
  · subst t1
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hop ⊢
    rw [wd _ _ _ (by decide) hj2, wd _ _ _ (by decide) hj2, ← sumTo_add]
    refine fin _ _ fun b hb => ?_
    rw [cb _ (rk _ hop.1) b hb, hj]
    simp only [s0, s1, s2, sideC0, sideC1, sideC2, opSideG, sel3_0, sel3_1, sel3_2, tri, carryG_x0, advB_x0,
      Bool.xor_false, Bool.false_xor, bitVal_xor, bitVal_true', bitVal_false', id, BitVec.getLsbD_ofNat, hb, decide_true,
      Bool.true_and]
    field_alg
  have e1 : (tg == 1) = false := by simp [t1]
  simp only [e1, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t2 : tg = 2
  · subst t2; simp [Arx.Op.advised] at hadv
  have e2 : (tg == 2) = false := by simp [t2]
  simp only [e2, Bool.false_eq_true, ite_false] at hop ⊢
  have hz : kSum (w := wdOf env.w) base γ (advAt (decode env.w).ops o) (fun _ _ => (zero : E)) = zero := by
    unfold kSum
    exact sumTo_eq_zero _ fun b _ => by simp only [tri]; field_alg
  by_cases t4 : tg = 4
  · subst t4
    simp only [show ((4 : UInt64) == 7) = false from rfl, show ((4 : UInt64) == 8) = false from rfl,
      show ((4 : UInt64) == 6) = false from rfl, Bool.or_self, Bool.false_eq_true, ite_false, beq_self_eq_true,
      ite_true, opSideG]
    unfold kSum at hz; simp only [bitVal, Bool.false_eq_true, ite_false]; exact hz.symm
  have e4 : (tg == 4) = false := by simp [t4]
  by_cases t5 : tg = 5
  · subst t5
    simp only [show ((5 : UInt64) == 7) = false from rfl, show ((5 : UInt64) == 8) = false from rfl,
      show ((5 : UInt64) == 6) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, Bool.or_self,
      Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, opSideG]
    unfold kSum at hz; simp only [bitVal, Bool.false_eq_true, ite_false]; exact hz.symm
  have e5 : (tg == 5) = false := by simp [t5]
  simp only [e4, e5, Bool.false_eq_true, ite_false, Bool.false_or] at hop ⊢
  by_cases t78 : tg = 7 ∨ tg = 8
  · have hor : (tg == 7 || tg == 8) = true := by rcases t78 with rfl | rfl <;> rfl
    simp only [hor, ite_true, Bool.and_eq_true] at hop ⊢
    rw [wd _ _ _ (by decide) hj2, wd _ _ _ (by decide) hj2, wd _ _ _ (by decide) hj2, ← sumTo_add, ← sumTo_add]
    refine fin _ _ fun b hb => ?_
    have h7 := cb _ (rk _ hop.1) b hb
    have h8 := cb _ (rk _ hop.2) b hb
    simp only [UInt64.toNat_xor, Nat.testBit_xor, h7, h8, hmb b hb, show (1 : UInt64).toNat = 1 from rfl, testBit_one, hj]
    rcases t78 with rfl | rfl <;>
    · simp only [show ((7 : UInt64) == 9) = false from rfl, show ((7 : UInt64) == 10) = false from rfl,
        show ((7 : UInt64) == 6) = false from rfl, show ((8 : UInt64) == 9) = false from rfl,
        show ((8 : UInt64) == 10) = false from rfl, show ((8 : UInt64) == 6) = false from rfl,
        show ((8 : UInt64) == 7) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      by_cases h0 : b = 0 <;>
      · simp only [h0, decide_true, decide_false, ite_true, ite_false, s0, s1, s2, sideC0, sideC1, sideC2, opSideG,
          sel3_0, sel3_1, sel3_2, tri, carryG_x0, advB_x0, Bool.xor_false, Bool.false_xor, Bool.xor_true, bitVal_xor,
          bitVal_true', bitVal_false', id, bitVal_not, Bool.not_not, Bool.not_false]
        field_alg
  have e7 : (tg == 7) = false := by rw [beq_eq_false_iff_ne]; exact fun h => t78 (Or.inl h)
  have e8 : (tg == 8) = false := by rw [beq_eq_false_iff_ne]; exact fun h => t78 (Or.inr h)
  simp only [e7, e8, Bool.or_false, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t9 : tg = 9
  · subst t9; simp [Arx.Op.advised] at hadv
  have e9 : (tg == 9) = false := by simp [t9]
  simp only [e9, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t10 : tg = 10
  · subst t10; simp [Arx.Op.advised] at hadv
  have e10 : (tg == 10) = false := by simp [t10]
  simp only [e10, Bool.false_eq_true, ite_false] at hop ⊢
  by_cases t6 : tg = 6
  · subst t6
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true] at hop ⊢
    rw [wd _ _ _ (by decide) hj2]
    refine fin _ _ fun b hb => ?_
    rw [cb _ (rk _ hop.2) b hb, hj]
    simp only [s0, s1, s2, sideC0, sideC1, sideC2, opSideG, sel3_0, sel3_1, sel3_2, tri, carryG_x0, advB_x0,
      Bool.xor_false, Bool.false_xor, bitVal_xor, bitVal_true', bitVal_false', id, BitVec.getLsbD_ofNat, hb, decide_true,
      Bool.true_and]
    field_alg
  · have e6 : (tg == 6) = false := by simp [t6]
    simp [e6] at hop

include hok hlen hcw htw in
theorem constsFrom_eq (sk kv1 : UInt64) :
    ∀ k o, (ArxC.nOps (Wd env.w)).toNat - o = k → o ≤ (ArxC.nOps (Wd env.w)).toNat →
      (ArxC.constsFrom (H := Model env) t cw sk kv1 (UInt64.ofNat o)
          (UInt64.ofNat (advAt (decode env.w).ops o)) (sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) o) : E) =
        sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) (ArxC.nOps (Wd env.w)).toNat := by
  obtain ⟨hn, hN, _⟩ := wfacts env.w hok
  intro k
  induction k with
  | zero =>
    intro o hk ho
    have hoN : o = (ArxC.nOps (Wd env.w)).toNat := by omega
    rw [ArxC.constsFrom, dif_neg (by
      intro h; have := UInt64.lt_iff_toNat_lt.1 h; rw [u_ofNat (by omega)] at this
      change o < (ArxC.nOps (Wd env.w)).toNat at this; omega), hoN]
  | succ k ih =>
    intro o hk ho
    have hoN : o < (ArxC.nOps (Wd env.w)).toNat := by omega
    have ho' : UInt64.ofNat o < ArxC.nOps (Model env) := by
      apply UInt64.lt_iff_toNat_lt.2; rw [u_ofNat (by omega)]; exact hoN
    rw [ArxC.constsFrom, dif_pos ho']
    have hadv := advAt_succ (decode env.w).ops (show o < (decode env.w).ops.length by rw [decode_length]; omega)
    rw [decode_getD env.w o hoN] at hadv
    have hA : advAt (decode env.w).ops o ≤ o := by
      unfold advAt
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have h1 := opAt_advised env.w o
    have hnext : UInt64.ofNat o + 1 = UInt64.ofNat (o + 1) := ofNat_add o 1 (by omega)
    have hanext : UInt64.ofNat (advAt (decode env.w).ops o) + ArxC.advised (Model env) (UInt64.ofNat o) =
        UInt64.ofNat (advAt (decode env.w).ops (o + 1)) := by
      apply UInt64.toNat_inj.1
      have h2 : (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat ≤ 1 := by rw [h1]; split <;> simp
      rw [u_add (by rw [u_ofNat (by omega)]; change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat < _; omega),
        u_ofNat (by omega), u_ofNat (by rw [hadv]; split <;> omega), hadv]
      change _ + (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = _
      rw [h1]
    have hacc : (if ArxC.advised (Model env) (UInt64.ofNat o) == 0 then
          (sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) o : Model env)
        else ArxC.Ops.add (H := Model env) (sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) o)
          (ArxC.Ops.mul (H := Model env) (ArxC.Ops.eqIdx (H := Model env) t sk kv1 (UInt64.ofNat (advAt (decode env.w).ops o) >>> 1))
            (ArxC.opConst (H := Model env) t cw (UInt64.ofNat o) (UInt64.ofNat (advAt (decode env.w).ops o))))) =
        sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) (o + 1) := by
      show _ = add (sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) o) (cstTermS env base γ (vec t.s sk.toNat kv1.toNat) o)
      unfold cstTermS
      rw [decode_getD env.w o hoN]
      by_cases ha : (opAt env.w o).advised = true
      · have hb : (ArxC.advised (Model env) (UInt64.ofNat o) == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg UInt64.toNat h
          change (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = 0 at this
          rw [h1, if_pos ha] at this; omega
        rw [hb, if_pos ha]
        simp only [Bool.false_eq_true, ite_false]
        rw [opConst_eq env hok t cw base γ hlen hcw htw hoN ha, eqIdx_m]
        congr 3
        rw [UInt64.toNat_shiftRight, u_ofNat (by omega), show (1 : UInt64).toNat % 64 = 1 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.pow_one]
      · have hb : (ArxC.advised (Model env) (UInt64.ofNat o) == 0) = true := by
          rw [beq_iff_eq]; apply UInt64.toNat_inj.1
          change (ArxC.advised (Wd env.w) (UInt64.ofNat o)).toNat = 0
          rw [h1, if_neg ha]
        rw [hb, if_neg ha]
        simp only [ite_true]
        rw [add_zero]
    rw [hacc, hnext, hanext]
    exact ih (o + 1) (by omega) (by omega)

include hok hlen hcw htw in
/-- **`cstSum_eq`: the compiled constant is `f(0)`**, the weighed constraint sides of the decoded
program on the slot whose every bit is zero, at the bit weights `base` and `γ` of the side tables
at `cw` and the constraint point `s` (the `kv1` entries from `sk`). -/
theorem cstSum_eq (sk kv1 : UInt64) :
    (ArxC.cstSum (H := Model env) t cw sk kv1 : E) =
      fOf (decode env.w) (posN env.w) base γ (vec t.s sk.toNat kv1.toNat) x0 := by
  obtain ⟨hn, hN, hQ, _, _, _, _, houts⟩ := wfacts env.w hok
  obtain ⟨_, hwf, hin, _, hout⟩ := wordsOk_sound env.w hok
  have hW := wdOf_pos env.w hok
  have hA := nAdv_eq env.w hok
  have hAle : (decode env.w).adviceWords ≤ (ArxC.nOps (Wd env.w)).toNat := by
    rw [← advAt_length, decode_length]
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have h0 : (ArxC.constsFrom (H := Model env) t cw sk kv1 0 0 ArxC.zero : E) =
      sumTo (cstTermS env base γ (vec t.s sk.toNat kv1.toNat)) (ArxC.nOps (Wd env.w)).toNat :=
    constsFrom_eq env hok t cw base γ hlen hcw htw sk kv1 (ArxC.nOps (Wd env.w)).toNat 0 (by omega) (by omega)
  unfold ArxC.cstSum fOf fSum
  rw [add_def, h0, decode_length env.w]
  congr 1
  rw [sum_eq]
  simp only [nOut_m, nAdv_m, outReg_m, c0_m]
  rw [hout]
  refine sumTo_congr _ fun q hq => ?_
  have hq' : q < 2 ^ 24 := by omega
  have hk : ArxC.nAdv (Wd env.w) + UInt64.ofNat q = UInt64.ofNat ((decode env.w).adviceWords + q) := by
    apply UInt64.toNat_inj.1
    rw [u_add (by rw [hA, u_ofNat (by omega)]; omega), hA, u_ofNat (by omega), u_ofNat (by omega)]
  simp only [mul_def, eqIdx_m, hk]
  have hj : (UInt64.ofNat ((decode env.w).adviceWords + q) &&& 1).toNat = ((decode env.w).adviceWords + q) % 2 := by
    rw [UInt64.toNat_and, u_ofNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  congr 1
  · rw [UInt64.toNat_shiftRight, u_ofNat (by omega), show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  · rw [wdot_eq env hok t cw base γ hlen hcw htw _ _ _ (by decide) (by rw [hj]; omega)]
    unfold kSum
    refine sumTo_congr _ fun b hb => ?_
    change b < wdOf env.w at hb
    have hoq := houts q (by simpa [decode] using hq)
    have hoq' : (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat < (decode env.w).inputs + (ArxC.nOps (Wd env.w)).toNat := by
      have := UInt64.lt_iff_toNat_lt.1 hoq
      rw [u_add (by omega)] at this
      rw [hin]; exact this
    have hgo : (decode env.w).outputs.getD q 0 = (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat := by
      simp [decode, List.getD_eq_getElem?_getD, show q < (ArxC.nOut (Wd env.w)).toNat by simpa [decode] using hq]
    have cb : (ArxC.c0 (Wd env.w) (ArxC.outReg (Wd env.w) (UInt64.ofNat q))).toNat.testBit b =
        regB (decode env.w) (posN env.w) x0 (ArxC.outReg (Wd env.w) (UInt64.ofNat q)).toNat b :=
      c0_bitU env.w hok _ hoq' b hb
    rw [cb, hj]
    simp only [outB, hgo, show (2 : UInt64).toNat = 2 from rfl, sideC2, sel3_0, sel3_1, sel3_2, tri,
      Bool.false_xor, bitVal_false']
    field_alg

end cst

/-- **`cstOk`**: for statement words the compiled `wordsOk` accepts, the compiled constant
`ArxC.cstSum` computes `f(0)` (`ArxCPosRun.CstOk`'s form, without the positions phase's
import). -/
theorem cstOk_of (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) :
    ∀ (env : Env E), env.w = w → ∀ (t : Tok env) (cw sk kv1 : UInt64) (base : Nat → Nat → E) (γ : E),
      t.s.length < 2 ^ 40 → cw.toNat + 8 * wdOf w ≤ t.s.length →
      (∀ i jj b, i < 4 → jj < 2 → b < wdOf w →
        t.s.getD (cw.toNat + (2 * i + jj) * wdOf w + b) zero = mul (sideC γ i) (base jj b)) →
      sk.toNat + kv1.toNat ≤ t.s.length →
      (ArxC.cstSum (H := Model env) t cw sk kv1 : E) =
        fOf (decode w) (posN w) base γ (vec t.s sk.toNat kv1.toNat) (fun _ => false) := by
  intro env hw t cw sk kv1 base γ hlen hcw htw _
  subst hw
  exact cstSum_eq env hok t cw base γ hlen hcw htw sk kv1

#assert_std_axioms bits_congr bits_xor bits_and bits_or bits_one bits_self bits_mask lt_of_mask bits_shr bits_shl
  bits_rotr bits_sar bits_linFold mask_toNat shApply_bits constOp_bits c0_bits c0_bit c0_bitU tw0 wdot_eq opConst_eq
  constsFrom_eq cstSum_eq cstOk_of

end Dsig.Verifier.ArxCConst
