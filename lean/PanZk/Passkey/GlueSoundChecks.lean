import PanZk.Passkey.GlueSoundBytes

/-! # The glue's soundness theorem: `mismatch = 0`

`mismatch_facts`: if `mismatch` evaluates to `0`, every one of its disjuncts does, each stated
as a fact about the values of the variables it reads. The word-level lemmas after it turn the
bit and byte arithmetic of those disjuncts into facts about bytes. -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-! ## The disjuncts -/

theorem ors_zero (L : Layout) (s : MSt) : ∀ es : List FExp, ((Shape.ors es).eval L s).1 = 0 →
    ∀ e ∈ es, (e.eval L s).1 = 0
  | [], _, e, he => absurd he (by simp)
  | [e], h, e', he => by
    simp only [List.mem_singleton] at he
    subst he
    exact h
  | e :: e₂ :: es, h, e', he => by
    have h' : (e.eval L s).1 ||| ((Shape.ors (e₂ :: es)).eval L s).1 = 0 := h
    replace h' := BitVec.or_eq_zero_iff.mp h'
    rcases List.mem_cons.mp he with rfl | he
    · exact h'.1
    · exact ors_zero L s (e₂ :: es) h'.2 e' he

/-- `bit e j` of the program. -/
def bitE (e : FExp) (j : Nat) : FExp := .op .And (.shift .Lsr e j) (.const (BitVec.ofNat 64 1))

/-- The byte of the clientDataJSON after the prefix. -/
def nextByteE (sh : Shape) : FExp :=
  .op .And (.shift .Lsr (.var (sh.vCp (sh.prefixLen / 8))) (8 * (sh.prefixLen % 8))) (.const (BitVec.ofNat 64 0xFF))

/-- The last byte of the clientDataJSON. -/
def lastByteE (sh : Shape) : FExp :=
  .op .And (.shift .Lsr (.var sh.vLast) (8 * ((sh.cdjLen - 1) % 8))) (.const (BitVec.ofNat 64 0xFF))

/-- `mismatch`, spelled with public constructors. -/
theorem mismatch_eq (sh : Shape) : sh.mismatch = Shape.ors (
    ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vA i)) (.var (Shape.vR i))) ++
    [ .op .Xor (bitE sh.flagsE 0) (.const (BitVec.ofNat 64 1)),
      .op .And (.var Shape.vUV) (.op .Xor (bitE sh.flagsE 2) (.const (BitVec.ofNat 64 1))),
      .op .And (bitE sh.flagsE 4) (.op .Xor (bitE sh.flagsE 3) (.const (BitVec.ofNat 64 1))),
      bitE sh.flagsE 6, bitE sh.flagsE 7,
      .op .Xor (.op .Or (.cmp .Lower (.var Shape.vStored) sh.countE)
        (.cmp .Equal (.op .Or sh.countE (.var Shape.vStored)) (.const (BitVec.ofNat 64 0))))
        (.const (BitVec.ofNat 64 1)) ] ++
    ((List.range sh.pw).map fun i =>
      FExp.op .And (.op .Xor (.var (sh.vCp i)) (.var (Shape.vP i))) (.const (BitVec.ofNat 64 (sh.pfxMask i)))) ++
    [ .op .And (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x7D)))
        (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x2C))) ] ++
    ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vKH i)) (.var (Shape.vKC i))) ++
    [ .cmp .Equal (lastByteE sh) (.const (BitVec.ofNat 64 0)) ] ++
    [ .op .Xor (.var sh.vOkP) (.const (BitVec.ofNat 64 1)),
      .op .Xor (.var sh.vOkJ) (.const (BitVec.ofNat 64 1)) ]) := rfl

theorem flagsE_eq (sh : Shape) :
    sh.flagsE = .op .And (.var (sh.vA 4)) (.const (BitVec.ofNat 64 0xFF)) := rfl

/-- The counter byte `j` of `vA 4`. -/
def cbE (sh : Shape) (j : Nat) : FExp :=
  .op .And (.shift .Lsr (.var (sh.vA 4)) (8 * j)) (.const (BitVec.ofNat 64 0xFF))

theorem countE_eq (sh : Shape) : sh.countE =
    .op .Or (.op .Or (.op .Or (.shift .Lsl (cbE sh 1) 24) (.shift .Lsl (cbE sh 2) 16))
      (.shift .Lsl (cbE sh 3) 8)) (cbE sh 4) := rfl

/-- The flags bit `j` of a word, as the program computes it. -/
def flagBit (a : Word) (j : Nat) : Word := ((a &&& BitVec.ofNat 64 0xFF) >>> j) &&& BitVec.ofNat 64 1

/-- The counter of a word, as the program computes it. -/
def countW (a : Word) : Word :=
  let b (j : Nat) := (a >>> (8 * j)) &&& BitVec.ofNat 64 0xFF
  (((b 1 <<< 24) ||| (b 2 <<< 16)) ||| (b 3 <<< 8)) ||| b 4

/-- A byte of a word, as the program computes it. -/
def byteW (a : Word) (j : Nat) : Word := (a >>> (8 * j)) &&& BitVec.ofNat 64 0xFF

theorem mismatch_facts (sh : Shape) (L : Layout) (s : MSt) (h : (sh.mismatch.eval L s).1 = 0) :
    (∀ i < 4, V s (sh.vA i) = V s (Shape.vR i)) ∧
    flagBit (V s (sh.vA 4)) 0 ^^^ 1 = 0 ∧
    V s Shape.vUV &&& (flagBit (V s (sh.vA 4)) 2 ^^^ 1) = 0 ∧
    flagBit (V s (sh.vA 4)) 4 &&& (flagBit (V s (sh.vA 4)) 3 ^^^ 1) = 0 ∧
    flagBit (V s (sh.vA 4)) 6 = 0 ∧ flagBit (V s (sh.vA 4)) 7 = 0 ∧
    (boolWord ((V s Shape.vStored).toNat < (countW (V s (sh.vA 4))).toNat) |||
      boolWord (countW (V s (sh.vA 4)) ||| V s Shape.vStored == 0)) ^^^ 1 = 0 ∧
    (∀ i < sh.pw, (V s (sh.vCp i) ^^^ V s (Shape.vP i)) &&& BitVec.ofNat 64 (sh.pfxMask i) = 0) ∧
    boolWord (byteW (V s (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) != 0x7D) &&&
      boolWord (byteW (V s (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) != 0x2C) = 0 ∧
    (∀ i < 4, V s (sh.vKH i) = V s (Shape.vKC i)) ∧
    boolWord (byteW (V s sh.vLast) ((sh.cdjLen - 1) % 8) == 0) = 0 ∧
    V s sh.vOkP ^^^ 1 = 0 ∧ V s sh.vOkJ ^^^ 1 = 0 := by
  rw [mismatch_eq] at h
  have hz := ors_zero L s _ h
  have hA : ∀ e ∈ ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vA i)) (.var (Shape.vR i))),
      (e.eval L s).1 = 0 := fun e he => hz e
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ he))))))
  have hB : ∀ e ∈ [ FExp.op .Xor (bitE sh.flagsE 0) (.const (BitVec.ofNat 64 1)),
      .op .And (.var Shape.vUV) (.op .Xor (bitE sh.flagsE 2) (.const (BitVec.ofNat 64 1))),
      .op .And (bitE sh.flagsE 4) (.op .Xor (bitE sh.flagsE 3) (.const (BitVec.ofNat 64 1))),
      bitE sh.flagsE 6, bitE sh.flagsE 7,
      .op .Xor (.op .Or (.cmp .Lower (.var Shape.vStored) sh.countE)
        (.cmp .Equal (.op .Or sh.countE (.var Shape.vStored)) (.const (BitVec.ofNat 64 0))))
        (.const (BitVec.ofNat 64 1)) ], (e.eval L s).1 = 0 := fun e he => hz e
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ he))))))
  have hC : ∀ e ∈ ((List.range sh.pw).map fun i => FExp.op .And (.op .Xor (.var (sh.vCp i))
      (.var (Shape.vP i))) (.const (BitVec.ofNat 64 (sh.pfxMask i)))), (e.eval L s).1 = 0 :=
    fun e he => hz e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ he)))))
  have hD : ∀ e ∈ [ FExp.op .And (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x7D)))
        (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x2C))) ], (e.eval L s).1 = 0 :=
    fun e he => hz e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ he))))
  have hE : ∀ e ∈ ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vKH i)) (.var (Shape.vKC i))),
      (e.eval L s).1 = 0 := fun e he => hz e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ he)))
  have hF : ∀ e ∈ [ FExp.cmp .Equal (lastByteE sh) (.const (BitVec.ofNat 64 0)) ], (e.eval L s).1 = 0 :=
    fun e he => hz e (List.mem_append_left _ (List.mem_append_right _ he))
  have hG : ∀ e ∈ [ FExp.op .Xor (.var sh.vOkP) (.const (BitVec.ofNat 64 1)),
      .op .Xor (.var sh.vOkJ) (.const (BitVec.ofNat 64 1)) ], (e.eval L s).1 = 0 :=
    fun e he => hz e (List.mem_append_right _ he)
  have b0 := hB (FExp.op .Xor (bitE sh.flagsE 0) (.const (BitVec.ofNat 64 1))) (by simp)
  have b1 := hB (.op .And (.var Shape.vUV) (.op .Xor (bitE sh.flagsE 2) (.const (BitVec.ofNat 64 1))))
    (by simp)
  have b2 := hB (.op .And (bitE sh.flagsE 4) (.op .Xor (bitE sh.flagsE 3) (.const (BitVec.ofNat 64 1))))
    (by simp)
  have b3 := hB (bitE sh.flagsE 6) (by simp)
  have b4 := hB (bitE sh.flagsE 7) (by simp)
  have b5 := hB (.op .Xor (.op .Or (.cmp .Lower (.var Shape.vStored) sh.countE)
        (.cmp .Equal (.op .Or sh.countE (.var Shape.vStored)) (.const (BitVec.ofNat 64 0))))
        (.const (BitVec.ofNat 64 1))) (by simp)
  have d0 := hD (FExp.op .And (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x7D)))
        (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x2C)))) (by simp)
  have f0 := hF (FExp.cmp .Equal (lastByteE sh) (.const (BitVec.ofNat 64 0))) (by simp)
  have g0 := hG (FExp.op .Xor (.var sh.vOkP) (.const (BitVec.ofNat 64 1))) (by simp)
  have g1 := hG (FExp.op .Xor (.var sh.vOkJ) (.const (BitVec.ofNat 64 1))) (by simp)
  exact ⟨fun i hi => BitVec.xor_eq_zero_iff.mp (hA _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)),
    b0, b1, b2, b3, b4, b5, fun i hi => hC _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩), d0,
    fun i hi => BitVec.xor_eq_zero_iff.mp (hE _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)),
    f0, g0, g1⟩

/-! ## Words to bytes -/

theorem pow8 (j : Nat) : 2 ^ (8 * j) = 256 ^ j := by rw [Nat.pow_mul]

theorem nat_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun n => Nat.testBit n i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Byte `j` of `x mod 256^m`, `j < m`, is byte `j` of `x`. -/
theorem byte_mod (x m j : Nat) (hj : j < m) : x % 256 ^ m / 256 ^ j % 256 = x / 256 ^ j % 256 := by
  have hm : 256 ^ m = 256 ^ j * 256 ^ (m - j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hm, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  obtain ⟨d, hd⟩ : ∃ d, m - j = d + 1 := ⟨m - j - 1, by omega⟩
  rw [hd, Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

/-- Byte `j` of `L + H · 256^5` with `L < 256^5`. -/
theorem byte_split (L H j : Nat) (hL : L < 256 ^ 5) :
    (L + H * 256 ^ 5) / 256 ^ j % 256 = if j < 5 then L / 256 ^ j % 256 else H / 256 ^ (j - 5) % 256 := by
  by_cases hj : j < 5
  · rw [ite_t hj]
    have h5 : 256 ^ 5 = 256 ^ j * 256 ^ (5 - j) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h5, ← Nat.mul_assoc, Nat.mul_comm H, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
    obtain ⟨d, hd⟩ : ∃ d, 5 - j = d + 1 := ⟨4 - j, by omega⟩
    rw [hd, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  · rw [ite_f hj]
    have h5 : 256 ^ j = 256 ^ 5 * 256 ^ (j - 5) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h5, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hL,
      Nat.zero_add]

theorem toNat_255 : (BitVec.ofNat 64 0xFF).toNat = 2 ^ 8 - 1 := rfl
theorem toNat_one : (BitVec.ofNat 64 1).toNat = 1 := rfl

theorem toNat_byteW (a : Word) (j : Nat) : (byteW a j).toNat = byteN a j := by
  rw [byteW, BitVec.toNat_and, BitVec.toNat_ushiftRight, toNat_255, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow8]
  rfl

theorem byteN_lt' (a : Word) (j : Nat) : byteN a j < 2 ^ 8 := byteN_lt a j

theorem flagBit_eq (a : Word) (j : Nat) (hj : j < 8) :
    flagBit a j = if (byteN a 0).testBit j then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : byteN a 0 = a.toNat % 2 ^ 8 := by simp [byteN]
  rw [flagBit, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_and, toNat_255, toNat_one,
    Nat.and_two_pow_sub_one_eq_mod, ← h0, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (byteN a 0 / 2 ^ j) (show 2 > 0 by omega)
  by_cases h : byteN a 0 / 2 ^ j % 2 = 1
  · simp [h]
  · simp only [h, decide_false]
    have : byteN a 0 / 2 ^ j % 2 = 0 := by omega
    rw [this]
    rfl

theorem toNat_countW (a : Word) :
    (countW a).toNat = byteN a 1 * 2 ^ 24 + byteN a 2 * 2 ^ 16 + byteN a 3 * 2 ^ 8 + byteN a 4 := by
  have hb : ∀ j, ((a >>> (8 * j)) &&& BitVec.ofNat 64 0xFF).toNat = byteN a j := toNat_byteW a
  have hs : ∀ j k, k ≤ 24 → (((a >>> (8 * j)) &&& BitVec.ofNat 64 0xFF) <<< k).toNat = byteN a j * 2 ^ k := by
    intro j k hk
    rw [BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have := byteN_lt a j
    have : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
    have : byteN a j * 2 ^ k < 256 * 2 ^ 24 := by
      calc byteN a j * 2 ^ k ≤ byteN a j * 2 ^ 24 := Nat.mul_le_mul_left _ this
        _ < 256 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have : (256 : Nat) * 2 ^ 24 < 2 ^ 64 := by decide
    omega
  simp only [countW, BitVec.toNat_or, hs _ 24 (by omega), hs _ 16 (by omega), hs _ 8 (by omega), hb]
  have l1 := byteN_lt a 1; have l2 := byteN_lt a 2; have l3 := byteN_lt a 3; have l4 := byteN_lt a 4
  generalize byteN a 1 = b1 at l1 ⊢
  generalize byteN a 2 = b2 at l2 ⊢
  generalize byteN a 3 = b3 at l3 ⊢
  generalize byteN a 4 = b4 at l4 ⊢
  have e1 : b1 * 2 ^ 24 ||| b2 * 2 ^ 16 = b1 * 2 ^ 24 + b2 * 2 ^ 16 :=
    lor_eq_add _ _ 24 (Nat.mul_mod_left _ _) (by
      have : b2 * 2 ^ 16 < 256 * 2 ^ 16 := Nat.mul_lt_mul_of_pos_right l2 (by decide)
      exact Nat.lt_of_lt_of_le this (by decide))
  have e2 : b1 * 2 ^ 24 + b2 * 2 ^ 16 ||| b3 * 2 ^ 8 = b1 * 2 ^ 24 + b2 * 2 ^ 16 + b3 * 2 ^ 8 :=
    lor_eq_add _ _ 16 (by simp only [Nat.reducePow]; omega) (by
      have : b3 * 2 ^ 8 < 256 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right l3 (by decide)
      exact Nat.lt_of_lt_of_le this (by decide))
  have e3 : b1 * 2 ^ 24 + b2 * 2 ^ 16 + b3 * 2 ^ 8 ||| b4 = b1 * 2 ^ 24 + b2 * 2 ^ 16 + b3 * 2 ^ 8 + b4 :=
    lor_eq_add _ _ 8 (by simp only [Nat.reducePow]; omega) l4
  rw [e1, e2, e3]

/-- The prefix mask: the low `min 8 (prefixLen - 8 i)` bytes. -/
theorem filter_range (i P : Nat) : ∀ n, (List.range n).filter (fun j => decide (8 * i + j < P)) =
    List.range (min n (P - 8 * i))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, filter_range i P n]
    by_cases h : 8 * i + n < P
    · rw [show min (n + 1) (P - 8 * i) = min n (P - 8 * i) + 1 by omega, List.range_succ,
        show min n (P - 8 * i) = n by omega]
      simp [h]
    · rw [show min (n + 1) (P - 8 * i) = min n (P - 8 * i) by omega]
      simp [h]

theorem foldl_mask : ∀ m, (List.range m).foldl (fun acc j => acc ||| (0xFF <<< (8 * j))) 0 = 2 ^ (8 * m) - 1
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_mask m]
    simp only [List.foldl_cons, List.foldl_nil]
    have hp : 0 < 2 ^ (8 * m) := Nat.pow_pos (by omega)
    rw [Nat.or_comm, lor_eq_add _ _ (8 * m) (by rw [Nat.shiftLeft_eq]; exact Nat.mul_mod_left _ _)
      (by omega), Nat.shiftLeft_eq, show 8 * (m + 1) = 8 * m + 8 by omega, Nat.pow_add]
    omega

theorem pfxMask_eq (sh : Shape) (i : Nat) : sh.pfxMask i = 2 ^ (8 * min 8 (sh.prefixLen - 8 * i)) - 1 := by
  rw [Shape.pfxMask, filter_range i sh.prefixLen 8, foldl_mask]

/-- The masked prefix check: bytes below the mask agree. -/
theorem masked_bytes (x y : Word) (m : Nat) (hm : m ≤ 8)
    (h : (x ^^^ y) &&& BitVec.ofNat 64 (2 ^ (8 * m) - 1) = 0) (j : Nat) (hj : j < m) :
    byteN x j = byteN y j := by
  have h1 := congrArg BitVec.toNat h
  have hlt : 2 ^ (8 * m) - 1 < 2 ^ 64 := by
    have : 2 ^ (8 * m) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow] at h1
  have h2 := nat_xor_eq_zero h1
  rw [pow8] at h2
  unfold byteN
  rw [← byte_mod x.toNat m j hj, h2, byte_mod y.toNat m j hj]

/-! ## The assembled message, byte by byte -/

theorem toNat_msg0 (a h : Word) :
    ((a &&& BitVec.ofNat 64 0xFFFFFFFFFF) ||| (h <<< 40)).toNat = a.toNat % 256 ^ 5 + h.toNat % 256 ^ 3 * 256 ^ 5 := by
  have e1 : (BitVec.ofNat 64 0xFFFFFFFFFF).toNat = 2 ^ 40 - 1 := rfl
  rw [BitVec.toNat_or, BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 by decide, Nat.mul_mod_mul_right,
    show (2 : Nat) ^ 40 = 256 ^ 5 by decide, show (2 : Nat) ^ 24 = 256 ^ 3 by decide]
  rw [Nat.or_comm, lor_eq_add (h.toNat % 256 ^ 3 * 256 ^ 5) (a.toNat % 256 ^ 5) 40
    (by rw [show (2 : Nat) ^ 40 = 256 ^ 5 by decide]; exact Nat.mul_mod_left _ _)
    (by rw [show (2 : Nat) ^ 40 = 256 ^ 5 by decide]; exact Nat.mod_lt _ (by decide)), Nat.add_comm]

theorem toNat_msgMid (g h : Word) :
    ((g >>> 24) ||| (h <<< 40)).toNat = g.toNat / 256 ^ 3 + h.toNat % 256 ^ 3 * 256 ^ 5 := by
  have hg := g.isLt
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 by decide, Nat.mul_mod_mul_right,
    show (2 : Nat) ^ 40 = 256 ^ 5 by decide, show (2 : Nat) ^ 24 = 256 ^ 3 by decide]
  rw [Nat.or_comm, lor_eq_add (h.toNat % 256 ^ 3 * 256 ^ 5) (g.toNat / 256 ^ 3) 40
    (by rw [show (2 : Nat) ^ 40 = 256 ^ 5 by decide]; exact Nat.mul_mod_left _ _)
    (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact Nat.lt_of_lt_of_le hg (by decide)), Nat.add_comm]

theorem byteN_msgVal0 (a h0 h1 h2 h3 : Word) (j : Nat) (hj : j < 8) :
    byteN (msgVal a h0 h1 h2 h3 0) j = if j < 5 then byteN a j else byteN h0 (j - 5) := by
  unfold byteN
  rw [msgVal, toNat_msg0, byte_split _ _ _ (Nat.mod_lt _ (by decide))]
  split
  · exact byte_mod _ _ _ (by omega)
  · exact byte_mod _ _ _ (by omega)

theorem byteN_msgMid (g h : Word) (j : Nat) (hj : j < 8) :
    byteN ((g >>> 24) ||| (h <<< 40)) j = if j < 5 then byteN g (j + 3) else byteN h (j - 5) := by
  unfold byteN
  have hg := g.isLt
  rw [toNat_msgMid, byte_split _ _ _ (by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact Nat.lt_of_lt_of_le hg (by decide))]
  split
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm 3]
  · exact byte_mod _ _ _ (by omega)

theorem byteN_msgLast (h : Word) (j : Nat) (hj : j < 8) :
    byteN (h >>> 24) j = if j < 5 then byteN h (j + 3) else 0 := by
  unfold byteN
  have hh := h.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 24 = 256 ^ 3 by decide,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  split
  · rw [Nat.add_comm 3]
  · have : 2 ^ 64 ≤ 256 ^ (3 + j) := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]

end PanZk.Passkey.GlueSound
