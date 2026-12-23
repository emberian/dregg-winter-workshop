-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Product

/-!
# The product of two elements

`prod` prepares the element at `r1` in its own frame and calls `mul` on it and the element at `r2`. `prod_exec`: what
it leaves at `r3` is the product in `GF(2^192)` of the two elements, read as `val3` reads them.
-/

namespace SolanaLift.Asm.Tower
open Trjitt.Sbpf SolanaLift.Asm Dsig.BinField Dsig.Piop

set_option autoImplicit false

/-- A byte of a part of a region is in the region. -/
theorem sub_in {f c n w x : UInt64} (h : x - (f + c) < w) (hc : c.toNat + w.toNat ≤ n.toNat) : x - f < n := by
  have e : x - f = (x - (f + c)) + c := by grind
  have := UInt64.lt_iff_toNat_lt.mp h
  have := n.toNat_lt
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  omega

/-- What `prod` is given: the tables and the zeros; elements at `r1` and `r2`; at `r3` where to write; below `fp` a
frame of 160 bytes, and the 56 bytes that end the next frame. The two are none of the tables, the zeros and the
elements. Where the result goes is not asked to be apart from the elements. -/
structure ProdPre (s : St) : Prop where
  tab : TablesOk s.mem.byte
  zero : ZerosOk s.mem.byte
  tabR : ∀ a, InTables a → s.mem.reads a 2
  xR : s.mem.reads (s.reg r1) 24
  yR : s.mem.reads (s.reg r2) 24
  outW : s.mem.writes (s.reg r3) 24
  frameR : s.mem.reads (s.reg fp - 160) 160
  frameW : s.mem.writes (s.reg fp - 160) 160
  nextR : s.mem.reads (s.reg fp + 4040) 56
  nextW : s.mem.writes (s.reg fp + 4040) 56
  tabF : ∀ a, InTables a → ∀ i, i < 2 → ¬ (a + i - (s.reg fp - 160) < 160) ∧ ¬ (a + i - (s.reg fp + 4040) < 56)
  xF : ∀ i, i < 24 → ¬ (s.reg r1 + i - (s.reg fp - 160) < 160) ∧ ¬ (s.reg r1 + i - (s.reg fp + 4040) < 56)
  yF : ∀ i, i < 24 → ¬ (s.reg r2 + i - (s.reg fp - 160) < 160) ∧ ¬ (s.reg r2 + i - (s.reg fp + 4040) < 56)

theorem next24 (f : UInt64) : f + 4096 - 24 = f + 4040 + 32 := by grind
theorem next56 (f : UInt64) : f + 4096 - 56 = f + 4040 := by grind

/-- The frame `cook` is called with is not `prod`'s. -/
theorem next_far (f i : UInt64) (hi : i < 24) : ¬ (f + 4096 - 24 + i - (f - 160) < 160) := by
  have e : f + 4096 - 24 + i - (f - 160) = 4232 + i := by grind
  have := UInt64.lt_iff_toNat_lt.mp hi
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *
  omega

/-- `prod`'s frame is not the one `mul` is called with. -/
theorem frame_far (f i : UInt64) (hi : i < 160) : ¬ (f - 160 + i - (f + 4040) < 56) := by
  have e : f - 160 + i - (f + 4040) = i - 4200 := by grind
  have := UInt64.lt_iff_toNat_lt.mp hi
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  simp only [UInt64.reduceToNat] at *
  omega

/-- What `cook` is called with. -/
theorem cookPre_of {s c : St} (P : ProdPre s) (hm : c.mem = s.mem) (h1 : c.reg r1 = s.reg r1)
    (h2 : c.reg r2 = s.reg fp - 160) (hf : c.reg fp = s.reg fp + 4096) : CookPre c where
  tab := by rw [hm]; exact P.tab
  tabR := by rw [hm]; exact P.tabR
  xR := by rw [hm, h1]; exact P.xR
  outW := by rw [hm, h2]; exact P.frameW
  frameR := by rw [hm, hf, next24]; exact reads_sub P.nextR 32 24 (by decide)
  frameW := by rw [hm, hf, next24]; exact writes_sub P.nextW 32 24 (by decide)
  tabF a h i hi := by
    rw [hf, h2, next24]
    exact ⟨fun k => (P.tabF a h i hi).2 (sub_in k (by decide)), (P.tabF a h i hi).1⟩
  xF i hi := by
    rw [hf, h1, h2, next24]
    exact ⟨fun k => (P.xF i hi).2 (sub_in k (by decide)), (P.xF i hi).1⟩
  frameF i hi := by rw [hf, h2]; exact next_far _ i hi

/-- What `mul` is called with, after `cook`. -/
theorem mulPre_of {s c : St} (P : ProdPre s) {a0 a1 a2 : UInt64} (hrd : c.mem.rd = s.mem.rd) (hwr : c.mem.wr = s.mem.wr)
    (hk : ∀ x, ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - (s.reg fp - 160) < 160) → c.mem.byte x = s.mem.byte x)
    (hp : Prepared c.mem.byte (s.reg fp - 160) a0 a1 a2) (h1 : c.reg r1 = s.reg fp - 160) (h2 : c.reg r2 = s.reg r2)
    (h3 : c.reg r3 = s.reg r3) (hf : c.reg fp = s.reg fp + 4096) : MulPre c a0 a1 a2 where
  tab := P.tab.congr fun a h => get16_congr fun j hj => hk _ (P.tabF a h j hj).2 (P.tabF a h j hj).1
  zero i hi := by
    obtain ⟨a, j, ha, hj, e⟩ := zeros_in i hi
    have q := P.tabF a ha j hj
    rw [← e] at q
    rw [hk _ q.2 q.1]
    exact P.zero i hi
  tabR a h := reads_of_rd hrd (P.tabR a h)
  prep := by rw [h1]; exact hp
  prepR := by rw [h1]; exact reads_of_rd hrd P.frameR
  yR := by rw [h2]; exact reads_of_rd hrd P.yR
  outW := by rw [h3]; exact writes_of_wr hwr P.outW
  frameR := by rw [hf, next56]; exact reads_of_rd hrd P.nextR
  frameW := by rw [hf, next56]; exact writes_of_wr hwr P.nextW
  tabF a h i hi := by rw [hf, next56]; exact (P.tabF a h i hi).2
  prepF i hi := by rw [h1, hf, next56]; exact frame_far _ i hi
  yF i hi := by rw [h2, hf, next56]; exact (P.yF i hi).2

/-- **The product.** `prod` leaves at `r3` the three words of the product, in `GF(2^192)`, of the elements at `r1`
and `r2`; it takes at most 787 units; and it changes its frame, the end of the next and the three words at `r3`
only. -/
theorem prod_exec (fs : List Code) (d cookFn mulFn : Nat) (hc : fs[cookFn]? = some cook) (hm : fs[mulFn]? = some mul)
    (s : St) (P : ProdPre s) :
    ∃ n t, Exec fs (d + 1) (prod cookFn mulFn) s n t ∧ n ≤ 787 ∧
      val3 (get64 t.mem.byte (s.reg r3)) (get64 t.mem.byte (s.reg r3 + 8)) (get64 t.mem.byte (s.reg r3 + 16)) =
        CommRingOps.mul
          (val3 (get64 s.mem.byte (s.reg r1)) (get64 s.mem.byte (s.reg r1 + 8)) (get64 s.mem.byte (s.reg r1 + 16)))
          (val3 (get64 s.mem.byte (s.reg r2)) (get64 s.mem.byte (s.reg r2 + 8)) (get64 s.mem.byte (s.reg r2 + 16))) ∧
      t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      (∀ x, ¬ (x - (s.reg fp - 160) < 160) → ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - s.reg r3 < 24) →
        t.mem.byte x = s.mem.byte x) ∧
      t.reg fp = s.reg fp := by
  have e160 : s.reg fp + 18446744073709551456 = s.reg fp - 160 := by grind
  have S1 : Safe [mov r8 r2, mov r2 fp, addi r2 (-160)] s := by asm []
  have O1 : Ops [mov r8 r2, mov r2 fp, addi r2 (-160)] s _ := Ops.ofSafe S1
  have k1 : (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).mem = s.mem ∧
      (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).reg r1 = s.reg r1 ∧
      (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).reg r2 = s.reg fp + 18446744073709551456 ∧
      (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).reg r3 = s.reg r3 ∧
      (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).reg r8 = s.reg r2 ∧
      (run [mov r8 r2, mov r2 fp, addi r2 (-160)] s).reg fp = s.reg fp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> asm []
  generalize run [mov r8 r2, mov r2 fp, addi r2 (-160)] s = s1 at O1 k1
  obtain ⟨m1, a1, a2, a3, a8, af⟩ := k1
  rw [e160] at a2
  -- the call of `cook`
  have ef : s1.enter.reg fp = s.reg fp + 4096 := by rw [enter_fp, af]
  have e1 : s1.enter.reg r1 = s.reg r1 := (enter_reg s1 r1 (by decide)).trans a1
  have e2 : s1.enter.reg r2 = s.reg fp - 160 := (enter_reg s1 r2 (by decide)).trans a2
  have e3 : s1.enter.reg r3 = s.reg r3 := (enter_reg s1 r3 (by decide)).trans a3
  have em : s1.enter.mem = s.mem := (enter_mem s1).trans m1
  obtain ⟨n1, t1, X1, B1, hp, rd1, wr1, kept1, c1, c2, c3, cf⟩ := cook_exec fs d s1.enter (cookPre_of P em e1 e2 ef)
  have E1 : Exec fs (d + 1) (.call cookFn) s1 (n1 + 2) (s1.leave t1) := .call hc X1
  rw [ef, e2, em] at kept1
  rw [em] at rd1 wr1
  rw [e2, e1, em] at hp
  -- between the calls
  have S3 : Safe [mov r1 r2, mov r2 r8] (s1.leave t1) := by asm []
  have O3 : Ops [mov r1 r2, mov r2 r8] (s1.leave t1) _ := Ops.ofSafe S3
  have k3 : (run [mov r1 r2, mov r2 r8] (s1.leave t1)).mem = (s1.leave t1).mem ∧
      (run [mov r1 r2, mov r2 r8] (s1.leave t1)).reg r1 = (s1.leave t1).reg r2 ∧
      (run [mov r1 r2, mov r2 r8] (s1.leave t1)).reg r2 = (s1.leave t1).reg r8 ∧
      (run [mov r1 r2, mov r2 r8] (s1.leave t1)).reg r3 = (s1.leave t1).reg r3 ∧
      (run [mov r1 r2, mov r2 r8] (s1.leave t1)).reg fp = (s1.leave t1).reg fp := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> asm []
  generalize run [mov r1 r2, mov r2 r8] (s1.leave t1) = s3 at O3 k3
  obtain ⟨m3, b1, b2, b3, bf⟩ := k3
  rw [leave_mem] at m3
  rw [leave_lo _ _ _ (by decide), c2, e2] at b1
  rw [leave_hi _ _ _ (by decide), a8] at b2
  rw [leave_lo _ _ _ (by decide), c3, e3] at b3
  rw [leave_hi _ _ _ (by decide), af] at bf
  -- the call of `mul`
  have keptC : ∀ x, ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - (s.reg fp - 160) < 160) → t1.mem.byte x = s.mem.byte x :=
    fun x h1 h2 => kept1 x (fun k => h1 (by rw [next24] at k; exact sub_in k (by decide))) h2
  have gm : s3.enter.mem = t1.mem := (enter_mem s3).trans m3
  have g1 : s3.enter.reg r1 = s.reg fp - 160 := (enter_reg s3 r1 (by decide)).trans b1
  have g2 : s3.enter.reg r2 = s.reg r2 := (enter_reg s3 r2 (by decide)).trans b2
  have g3 : s3.enter.reg r3 = s.reg r3 := (enter_reg s3 r3 (by decide)).trans b3
  have gF : s3.enter.reg fp = s.reg fp + 4096 := by rw [enter_fp, bf]
  have MP : MulPre s3.enter _ _ _ := mulPre_of P (c := s3.enter) (by rw [gm]; exact rd1) (by rw [gm]; exact wr1)
    (by rw [gm]; exact keptC) (by rw [gm]; exact hp) g1 g2 g3 gF
  obtain ⟨n2, t2, X2, B2, hv, rd2, wr2, kept2, -, -, -, -⟩ := mul_exec fs d s3.enter _ _ _ MP
  have E2 : Exec fs (d + 1) (.call mulFn) s3 (n2 + 2) (s3.leave t2) := .call hm X2
  have gf : s3.enter.reg fp - 56 = s.reg fp + 4040 := by rw [gF, next56]
  rw [g3, g2, gm] at hv
  rw [gm] at rd2 wr2
  rw [gf, g3, gm] at kept2
  have yk : ∀ c : UInt64, c.toNat + 8 ≤ 24 → get64 t1.mem.byte (s.reg r2 + c) = get64 s.mem.byte (s.reg r2 + c) :=
    fun c hc => get64_congr fun j hj => by
      have := UInt64.lt_iff_toNat_lt.mp hj
      have q := P.yF (c + j) (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat] at *; omega)
      rw [← UInt64.add_assoc] at q
      exact keptC _ q.2 q.1
  have y0 := yk 0 (by decide)
  rw [UInt64.add_zero] at y0
  rw [y0, yk 8 (by decide), yk 16 (by decide)] at hv
  refine ⟨_, _, .seq (.ops O1) (.seq E1 (.seq (.ops O3) E2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length]; omega
  · rw [leave_mem]; exact hv
  · rw [leave_mem]; exact rd2.trans rd1
  · rw [leave_mem]; exact wr2.trans wr1
  · intro x h1 h2 h3
    rw [leave_mem]
    exact (kept2 x h2 h3).trans (keptC x h2 h1)
  · rw [leave_hi _ _ _ (by decide)]; exact bf

end SolanaLift.Asm.Tower
