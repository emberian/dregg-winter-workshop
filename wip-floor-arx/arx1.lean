
/-! ## Calls: add-rotate-xor programs, the values -/

section arxValues

/-- `x` holds the `w`-bit value `v`. -/
def Rep {w : Nat} (x : UInt64) (v : BitVec w) : Prop := x.toNat = v.toNat

theorem wmask_nat (w : Nat) (hw : w = 32 ∨ w = 64) : (wmask (UInt64.ofNat w)).toNat = 2 ^ w - 1 := by
  rcases hw with rfl | rfl <;> rfl

theorem and_wmask (w : Nat) (hw : w = 32 ∨ w = 64) (x : UInt64) :
    (x &&& wmask (UInt64.ofNat w)).toNat = x.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, wmask_nat w hw, Nat.and_two_pow_sub_one_eq_mod]

theorem pow_dvd64 (w : Nat) (hw : w = 32 ∨ w = 64) : 2 ^ w ∣ 2 ^ 64 := by
  rcases hw with rfl | rfl <;> decide

theorem rep_lt {w : Nat} {x : UInt64} {v : BitVec w} (h : Rep x v) : x.toNat < 2 ^ w := by
  unfold Rep at h; rw [h]; exact v.isLt

theorem rep_add (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a + b) &&& wmask (UInt64.ofNat w)) (va + vb) := by
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_add, BitVec.toNat_add, ha, hb, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

theorem rep_sub (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a - b) &&& wmask (UInt64.ofNat w)) (va - vb) := by
  have hb' := rep_lt hb
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_sub, BitVec.toNat_sub, ha, hb]
  have := va.isLt; have := vb.isLt
  rcases hw with rfl | rfl <;> omega

theorem rep_mul (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a * b) &&& wmask (UInt64.ofNat w)) (va * vb) := by
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_mul, BitVec.toNat_mul, ha, hb, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

theorem rep_xor {w : Nat} {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) : Rep (a ^^^ b) (va ^^^ vb) := by
  unfold Rep at *; rw [UInt64.toNat_xor, BitVec.toNat_xor, ha, hb]

theorem rep_and {w : Nat} {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) : Rep (a &&& b) (va &&& vb) := by
  unfold Rep at *; rw [UInt64.toNat_and, BitVec.toNat_and, ha, hb]

theorem rep_ofNat (w : Nat) (hw : w = 32 ∨ w = 64) (c : BitVec w) : Rep (UInt64.ofNat c.toNat) c := by
  unfold Rep; have := c.isLt; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; rcases hw with rfl | rfl <;> omega

theorem rep_mulhi (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep (if UInt64.ofNat w == 32 then (a * b) >>> 32 else mulHi a b) (Dsig.Compiler.Arx.mulHigh va vb) := by
  have h1 := rep_lt ha; have h2 := rep_lt hb
  unfold Rep at *
  unfold Dsig.Compiler.Arx.mulHigh
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.mod_eq_of_lt (by
      calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ 64 := by decide), BitVec.toNat_ofNat, ha, hb]
    simp [Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    calc va.toNat * vb.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' va.isLt vb.isLt
      _ = 2 ^ 32 * 2 ^ 32 := rfl
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    rw [mulHi_ok, BitVec.toNat_ofNat, ha, hb, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' va.isLt vb.isLt

theorem rep_ltu (w : Nat) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) (hw : w = 32 ∨ w = 64) :
    Rep (if a < b then 1 else 0) (Dsig.Compiler.Arx.ltWord va vb) := by
  unfold Rep at *
  unfold Dsig.Compiler.Arx.ltWord
  have e : (a < b) ↔ va.ult vb = true := by rw [UInt64.lt_iff_toNat_lt, ha, hb, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases h : a < b
  · rw [if_pos h, if_pos (e.1 h)]; rcases hw with rfl | rfl <;> rfl
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]; rfl

theorem sar32_gen (x u : UInt32) (hu : u.toNat < 32) : (sar32 x u).toBitVec = x.toBitVec.sshiftRight u.toNat := by
  unfold sar32
  by_cases hm : x ≥ 0x80000000
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]; simp; have := UInt32.le_iff_toNat_le.1 hm; simpa using this
    rw [if_pos hm, BitVec.sshiftRight_eq_of_msb_true hmsb, UInt32.toBitVec_not, shr32 _ _ hu, UInt32.toBitVec_not]
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp
      have : ¬ (2147483648 : UInt32).toNat ≤ x.toNat := fun h' => hm (UInt32.le_iff_toNat_le.2 h')
      simp at this; omega
    rw [if_neg hm, BitVec.sshiftRight_eq_of_msb_false hmsb, shr32 _ _ hu]

theorem rep_sar (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (sarW (UInt64.ofNat w) a (UInt64.ofNat k)) (va.sshiftRight k) := by
  have h1 := rep_lt ha
  unfold Rep at *
  unfold sarW
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    have hx : a.toUInt32.toBitVec = va := by
      apply BitVec.eq_of_toNat_eq; simp; rw [Nat.mod_eq_of_lt h1, ha]
    have hk' : (UInt64.ofNat k).toUInt32.toNat = k := by simp; omega
    rw [UInt32.toNat_toUInt64, ← UInt32.toNat_toBitVec, sar32_gen _ _ (by omega), hx, hk']
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    have hx : a.toBitVec = va := by apply BitVec.eq_of_toNat_eq; simpa using ha
    have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
    rw [← UInt64.toNat_toBitVec, sar_gen _ _ (by omega), hx, hk']

theorem rep_rotr (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (rotrW (UInt64.ofNat w) a (UInt64.ofNat k)) (va.rotateRight k) := by
  have h1 := rep_lt ha
  unfold Rep at *
  unfold rotrW
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    have hx : a.toUInt32.toBitVec = va := by
      apply BitVec.eq_of_toNat_eq; simp; rw [Nat.mod_eq_of_lt h1, ha]
    have hk' : (UInt64.ofNat k).toUInt32.toNat = k := by simp; omega
    rw [UInt32.toNat_toUInt64, ← UInt32.toNat_toBitVec, rot32_gen _ _ (by omega), hx, hk']
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    have hx : a.toBitVec = va := by apply BitVec.eq_of_toNat_eq; simpa using ha
    have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
    rw [← UInt64.toNat_toBitVec, rot_gen _ _ (by omega), hx, hk']

theorem rep_shr (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (a >>> UInt64.ofNat k) (va >>> k) := by
  unfold Rep at *
  have hk' : (UInt64.ofNat k).toNat = k := by simp; rcases hw with rfl | rfl <;> omega
  rw [← UInt64.toNat_toBitVec, shr64 _ _ (by rw [hk']; rcases hw with rfl | rfl <;> omega), hk', BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, ha]

theorem rep_shl (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep ((a <<< UInt64.ofNat k) &&& wmask (UInt64.ofNat w)) (va <<< k) := by
  unfold Rep at *
  have hk' : (UInt64.ofNat k).toNat = k := by simp; rcases hw with rfl | rfl <;> omega
  rw [and_wmask w hw, ← UInt64.toNat_toBitVec, shl64 _ _ (by rw [hk']; rcases hw with rfl | rfl <;> omega), hk',
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, ha, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

end arxValues
