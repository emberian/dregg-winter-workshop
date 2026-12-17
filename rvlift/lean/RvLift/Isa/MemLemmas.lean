import RvLift.Isa.Machine

/-!
# Memory: reads after writes, at any alignment

Byte memory is a function, so these hold for every address including those where the
access wraps around 2^64. For each width N ∈ {1, 2, 4, 8} bytes:

* `writeN_apply`: byte `b` after writing `v` at `a` is byte `b - a` of `v` when
  `b - a < N`, and the old byte otherwise;
* `readN_writeN`: reading N bytes where N bytes were written returns them;
* `readN_writeN_of_disjoint`: reading N bytes at `b` is unaffected by a write of N bytes
  at `a` when the two ranges are disjoint (`N ≤ b - a` and `N ≤ a - b` modulo 2^64; for one
  byte, `b ≠ a`).

Mixed widths follow from `writeN_apply` and the definitions of the reads.
-/

namespace RvLift.Isa.Mem

/-- Every address is `a + d` for `d = b - a`. -/
theorem exists_offset (a b : Word) :
    ∃ d, d < 2 ^ 64 ∧ b = a + BitVec.ofNat 64 d ∧ (b - a).toNat = d :=
  ⟨(b - a).toNat, (b - a).isLt, by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    omega, rfl⟩

theorem ofNat_eq_iff (d k : Nat) (hd : d < 2 ^ 64) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 d = BitVec.ofNat 64 k ↔ d = k := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hk] at this; exact this
  · rintro rfl; rfl

theorem add_eq_self (a : Word) (d : Nat) (hd : d < 2 ^ 64) : a + BitVec.ofNat 64 d = a ↔ d = 0 := by
  conv => lhs; rhs; rw [← BitVec.add_zero a]
  rw [BitVec.add_right_inj]; exact ofNat_eq_iff d 0 hd (by decide)

theorem add_sub_self (a x : Word) : a + x - a = x := by
  rw [BitVec.add_comm]; exact BitVec.add_sub_cancel x a

theorem extract_extract {w : Nat} (x : BitVec w) (s l s' l' : Nat) (h : s' + l' ≤ l) :
    (x.extractLsb' s l).extractLsb' s' l' = x.extractLsb' (s + s') l' := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', Nat.add_assoc]
  omega

/-- The bytes of `b + k` for `k < N` are not in an N-byte range at `a` disjoint from `b`'s. -/
theorem far {a b k : Word} {N : Nat} (hk : k.toNat < N) (h₁ : N ≤ (b - a).toNat)
    (h₂ : N ≤ (a - b).toNat) : (b + k - a).toNat < N ↔ False := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, iff_false] at *
  omega

theorem write8_apply (m : Mem) (a b : Word) (v : BitVec 8) :
    m.write8 a v b = if (b - a).toNat < 1 then v.extractLsb' (8 * (b - a).toNat) 8 else m b := by
  obtain ⟨d, hd, rfl, hsub⟩ := exists_offset a b
  rw [hsub]
  simp only [write8, add_eq_self a d hd]
  by_cases h : d < 1
  · obtain rfl : d = 0 := by omega
    simp
  · simp [h, show d ≠ 0 by omega]

theorem write16_apply (m : Mem) (a b : Word) (v : BitVec 16) :
    m.write16 a v b = if (b - a).toNat < 2 then v.extractLsb' (8 * (b - a).toNat) 8 else m b := by
  obtain ⟨d, hd, rfl, hsub⟩ := exists_offset a b
  rw [hsub]
  simp only [write16, write8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_right_inj,
    BitVec.ofNat_eq_ofNat]
  simp (disch := omega) only [add_eq_self a d hd, ofNat_eq_iff, extract_extract]
  by_cases h : d < 2
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals simp
  · simp [h, show d ≠ 0 ∧ d ≠ 1 by omega]

theorem write32_apply (m : Mem) (a b : Word) (v : BitVec 32) :
    m.write32 a v b = if (b - a).toNat < 4 then v.extractLsb' (8 * (b - a).toNat) 8 else m b := by
  obtain ⟨d, hd, rfl, hsub⟩ := exists_offset a b
  rw [hsub]
  simp only [write32, write16, write8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_right_inj,
    BitVec.ofNat_eq_ofNat]
  simp (disch := omega) only [add_eq_self a d hd, ofNat_eq_iff, extract_extract]
  by_cases h : d < 4
  · obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    all_goals simp
  · simp [h, show d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 by omega]

theorem write64_apply (m : Mem) (a b : Word) (v : BitVec 64) :
    m.write64 a v b = if (b - a).toNat < 8 then v.extractLsb' (8 * (b - a).toNat) 8 else m b := by
  obtain ⟨d, hd, rfl, hsub⟩ := exists_offset a b
  rw [hsub]
  simp only [write64, write32, write16, write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_right_inj, BitVec.ofNat_eq_ofNat]
  simp (disch := omega) only [add_eq_self a d hd, ofNat_eq_iff, extract_extract]
  by_cases h : d < 8
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨
      d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    all_goals simp
  · have : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 7 := by omega
    simp [this, h]

/-! ## Same address -/

theorem bytes16 (v : BitVec 16) : v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

theorem bytes32 (v : BitVec 32) :
    (v.extractLsb' 24 8 ++ v.extractLsb' 16 8) ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

theorem bytes64 (v : BitVec 64) :
    ((v.extractLsb' 56 8 ++ v.extractLsb' 48 8) ++ (v.extractLsb' 40 8 ++ v.extractLsb' 32 8)) ++
      ((v.extractLsb' 24 8 ++ v.extractLsb' 16 8) ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8)) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

theorem read8_write8 (m : Mem) (a : Word) (v : BitVec 8) : (m.write8 a v).read8 a = v := by
  simp [read8, write8]

theorem read16_write16 (m : Mem) (a : Word) (v : BitVec 16) : (m.write16 a v).read16 a = v := by
  simp only [read16, write16_apply, add_sub_self, BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceMul, ite_true]
  exact bytes16 v

theorem read32_write32 (m : Mem) (a : Word) (v : BitVec 32) : (m.write32 a v).read32 a = v := by
  simp only [read32, read16, write32_apply, BitVec.add_assoc, BitVec.reduceAdd, add_sub_self,
    BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceMul, ite_true]
  exact bytes32 v

theorem read64_write64 (m : Mem) (a : Word) (v : BitVec 64) : (m.write64 a v).read64 a = v := by
  simp only [read64, read32, read16, write64_apply, BitVec.add_assoc, BitVec.reduceAdd,
    add_sub_self, BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceMul, ite_true]
  exact bytes64 v

/-! ## Disjoint ranges -/

theorem read8_write8_of_disjoint (m : Mem) (a b : Word) (v : BitVec 8)
    (h₁ : 1 ≤ (b - a).toNat) : (m.write8 a v).read8 b = m.read8 b := by
  simp only [read8, write8_apply, show ¬ (b - a).toNat < 1 by omega, ite_false]

theorem read16_write16_of_disjoint (m : Mem) (a b : Word) (v : BitVec 16)
    (h₁ : 2 ≤ (b - a).toNat) (h₂ : 2 ≤ (a - b).toNat) : (m.write16 a v).read16 b = m.read16 b := by
  simp only [read16, write16_apply, show ¬ (b - a).toNat < 2 by omega, ite_false]
  simp (disch := first | decide | assumption) only [far, ite_false]

theorem read32_write32_of_disjoint (m : Mem) (a b : Word) (v : BitVec 32)
    (h₁ : 4 ≤ (b - a).toNat) (h₂ : 4 ≤ (a - b).toNat) : (m.write32 a v).read32 b = m.read32 b := by
  simp only [read32, read16, BitVec.add_assoc, BitVec.reduceAdd, write32_apply,
    show ¬ (b - a).toNat < 4 by omega, ite_false]
  simp (disch := first | decide | assumption) only [far, ite_false]

theorem read64_write64_of_disjoint (m : Mem) (a b : Word) (v : BitVec 64)
    (h₁ : 8 ≤ (b - a).toNat) (h₂ : 8 ≤ (a - b).toNat) : (m.write64 a v).read64 b = m.read64 b := by
  simp only [read64, read32, read16, BitVec.add_assoc, BitVec.reduceAdd, write64_apply,
    show ¬ (b - a).toNat < 8 by omega, ite_false]
  simp (disch := first | decide | assumption) only [far, ite_false]

end RvLift.Isa.Mem
