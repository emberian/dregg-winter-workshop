import RvLift.Isa.Machine
import Std.Tactic.BVDecide

/-!
# Memory: reads after writes, at any alignment

Byte memory is a function, so these hold for every address including those where the
access wraps around 2^64. For each width N ∈ {1, 2, 4, 8}:

* `writeN_apply`: byte `b` after writing `v` at `a` is byte `b - a` of `v` when
  `b - a < N`, and the old byte otherwise;
* `readN_writeN`: reading N bytes where N bytes were written returns them;
* `readN_writeN_of_disjoint`: reading N bytes at `b` is unaffected by a write of N bytes
  at `a` when the two ranges are disjoint (`N ≤ b - a` and `N ≤ a - b` modulo 2^64).

Mixed widths follow from `writeN_apply` and the definitions of the reads.
-/

namespace RvLift.Isa.Mem

theorem write8_apply (m : Mem) (a b : Word) (v : BitVec 8) :
    m.write8 a v b = if b - a < 1 then (v >>> ((b - a) * 8)).setWidth 8 else m b := by
  simp only [write8]
  generalize m b = x
  bv_decide

theorem write16_apply (m : Mem) (a b : Word) (v : BitVec 16) :
    m.write16 a v b = if b - a < 2 then (v >>> ((b - a) * 8)).setWidth 8 else m b := by
  simp only [write16, write8]
  generalize m b = x
  bv_decide

theorem write32_apply (m : Mem) (a b : Word) (v : BitVec 32) :
    m.write32 a v b = if b - a < 4 then (v >>> ((b - a) * 8)).setWidth 8 else m b := by
  simp only [write32, write16, write8]
  generalize m b = x
  bv_decide

theorem write64_apply (m : Mem) (a b : Word) (v : BitVec 64) :
    m.write64 a v b = if b - a < 8 then (v >>> ((b - a) * 8)).setWidth 8 else m b := by
  simp only [write64, write32, write16, write8]
  generalize m b = x
  bv_decide

theorem read8_write8 (m : Mem) (a : Word) (v : BitVec 8) : (m.write8 a v).read8 a = v := by
  simp [read8, write8]

theorem read16_write16 (m : Mem) (a : Word) (v : BitVec 16) : (m.write16 a v).read16 a = v := by
  simp only [read16, write16_apply]
  bv_decide

theorem read32_write32 (m : Mem) (a : Word) (v : BitVec 32) : (m.write32 a v).read32 a = v := by
  simp only [read32, read16, write32_apply]
  bv_decide

theorem read64_write64 (m : Mem) (a : Word) (v : BitVec 64) : (m.write64 a v).read64 a = v := by
  simp only [read64, read32, read16, write64_apply]
  bv_decide

theorem read8_write8_of_disjoint (m : Mem) (a b : Word) (v : BitVec 8)
    (h₁ : 1 ≤ b - a) (h₂ : 1 ≤ a - b) : (m.write8 a v).read8 b = m.read8 b := by
  simp only [read8, write8_apply]
  generalize m b = x
  bv_decide

theorem read16_write16_of_disjoint (m : Mem) (a b : Word) (v : BitVec 16)
    (h₁ : 2 ≤ b - a) (h₂ : 2 ≤ a - b) : (m.write16 a v).read16 b = m.read16 b := by
  simp only [read16, write16_apply]
  generalize m b = x0
  generalize m (b + 1) = x1
  bv_decide

theorem read32_write32_of_disjoint (m : Mem) (a b : Word) (v : BitVec 32)
    (h₁ : 4 ≤ b - a) (h₂ : 4 ≤ a - b) : (m.write32 a v).read32 b = m.read32 b := by
  simp only [read32, read16, write32_apply]
  generalize m b = x0
  generalize m (b + 1) = x1
  generalize m (b + 2) = x2
  generalize m (b + 2 + 1) = x3
  bv_decide

theorem read64_write64_of_disjoint (m : Mem) (a b : Word) (v : BitVec 64)
    (h₁ : 8 ≤ b - a) (h₂ : 8 ≤ a - b) : (m.write64 a v).read64 b = m.read64 b := by
  simp only [read64, read32, read16, write64_apply]
  generalize m b = x0
  generalize m (b + 1) = x1
  generalize m (b + 2) = x2
  generalize m (b + 2 + 1) = x3
  generalize m (b + 4) = x4
  generalize m (b + 4 + 1) = x5
  generalize m (b + 4 + 2) = x6
  generalize m (b + 4 + 2 + 1) = x7
  bv_decide

end RvLift.Isa.Mem
