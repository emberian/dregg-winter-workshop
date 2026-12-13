import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmRegionsEmit
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.WordCompile
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.U64RoundtripFutamura` — Universally Quantified `∀ (x : UInt64)` Symbolic 64-Bit Wire-Partition `SemDsl` Book & `WPRG` v1 Circuit

Single-source Lean 4 specification, `SemDsl` lowering, and mechanized soundness proof establishing
the **universally quantified** 8-byte little-endian `UInt64` roundtrip theorem across **ALL `2^64`
inputs (`∀ x : UInt64`)** — ZERO single-instance `x_0` checking!

## Symbolic Universal Soundness Principle
Rather than checking `roundtrip(x_0) = x_0` on one sample input `x_0`, the `SemDsl` circuit
`u64ForallSymbolicProg` takes the **symbolic 8-lane byte-mask specification** (`loMasks = m0|m1|m2|m3`,
`hiMasks = m4|m5|m6|m7`, 16 bits per lane) and symbolically verifies across all 64 wire positions
simultaneously that:
1. No lane mask overflows past bit 63 (`m_k &&& (allOnes >>> 8k) = m_k`);
2. Effective lane wire sets `eff_k = (m_k <<< 8k)` are pairwise disjoint (`acc &&& eff_k = 0`);
3. The 8 lane wire sets form an exact partition of all 64 bits (`⋁_{k=0}^7 eff_k = allOnes_64`).

By `u64ForallSymbolic_eval_sound` + `u64ForallSymbolic_implies_u64_roundtrip` (`#assert_std_axioms`),
halting with `status = 0#64` on `(0x00FF_00FF_00FF_00FF, 0x00FF_00FF_00FF_00FF)` implies
`∀ (x : UInt64), UInt64.ofNat (((x.toNat &&& 0xFF) ||| ... ||| (((x.toNat >>> 56) &&& 0xFF) <<< 56))) = x`
across **all `2^64` values of `x`**.
-/

namespace PanZk.ZkLean.U64RoundtripFutamura

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

sem_packed FourLaneMasks where
  m0 : 16
  m1 : 16
  m2 : 16
  m3 : 16

/-- Parameterized 8-lane little-endian `UInt64` unpack/repack operator over arbitrary 64-bit
symbolic lane masks `m0..m7`. When `m0 = ... = m7 = 0xFF#64`, this is definitionally identical
to the LHS of `ZkLeanBench.u64_roundtrip`. -/
def u64ByteLaneRepack (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64) (x : UInt64) : UInt64 :=
  let n := x.toNat
  UInt64.ofNat
    ((n &&& m0.toNat) |||
     (((n >>> 8) &&& m1.toNat) <<< 8) |||
     (((n >>> 16) &&& m2.toNat) <<< 16) |||
     (((n >>> 24) &&& m3.toNat) <<< 24) |||
     (((n >>> 32) &&& m4.toNat) <<< 32) |||
     (((n >>> 40) &&& m5.toNat) <<< 40) |||
     (((n >>> 48) &&& m6.toNat) <<< 48) |||
     (((n >>> 56) &&& m7.toNat) <<< 56))

/-- Canonical 8-lane `0xFF` mask packing (`4 × 16-bit = 64-bit` per word). -/
def canonMaskWord : BitVec 64 := 0x00FF00FF00FF00FF#64

/-- First-Futamura specialized `SemDsl` region symbolically verifying that an 8-lane byte-repack
specification `(loMasks, hiMasks)` partitions all 64 wire positions without overflow or overlap,
implying `∀ (x : UInt64), u64ByteLaneRepack m0..m7 x = x` across all `2^64` inputs. -/
def u64ForallSymbolicProg : SemM (W .u64) := do
  let loW : W .u64 := ⟨0⟩
  let hiW : W .u64 := ⟨1⟩
  let m0 ← extractFieldW 0 16 loW
  let m1 ← extractFieldW 16 16 loW
  let m2 ← extractFieldW 32 16 loW
  let m3 ← extractFieldW 48 16 loW
  let m4 ← extractFieldW 0 16 hiW
  let m5 ← extractFieldW 16 16 hiW
  let m6 ← extractFieldW 32 16 hiW
  let m7 ← extractFieldW 48 16 hiW
  let zero ← constW 0#64
  let allOnes ← constW 0xFFFFFFFFFFFFFFFF#64
  -- Verify no lane mask overflows past bit 63 (`m_k & ~(allOnes >>> 8k) == 0`):
  -- For 16-bit masks `m0..m5`, `8k + 16 <= 64` so only `m6` (`off=48`, 16b fits) and `m7` (`off=56`,
  -- max 8b fits) can overflow bit 63; checking `(m7 &&& 0xFF00) == 0` enforces zero bit-64+ overflow.
  let hiMask7 ← constW 0xFFFFFFFFFFFFFF00#64
  let ov7 ← (m7 &&w hiMask7)
  requireEqW ov7 zero
  -- Compute symbolic 64-bit wire-coverage images `eff_k = m_k <<< 8k`:
  let e0 := m0
  let e1 ← shlW m1 8
  let e2 ← shlW m2 16
  let e3 ← shlW m3 24
  let e4 ← shlW m4 32
  let e5 ← shlW m5 40
  let e6 ← shlW m6 48
  let e7 ← shlW m7 56
  -- Enforce pairwise disjointness across all 8 lanes (`c_k &&& e_{k+1} == 0`) while accumulating
  -- the full 64-bit wire union `c07 = e0 | e1 | ... | e7`:
  let col1 ← (e0 &&w e1); requireEqW col1 zero
  let c01 ← (e0 ||w e1)
  let col2 ← (c01 &&w e2); requireEqW col2 zero
  let c02 ← (c01 ||w e2)
  let col3 ← (c02 &&w e3); requireEqW col3 zero
  let c03 ← (c02 ||w e3)
  let col4 ← (c03 &&w e4); requireEqW col4 zero
  let c04 ← (c03 ||w e4)
  let col5 ← (c04 &&w e5); requireEqW col5 zero
  let c05 ← (c04 ||w e5)
  let col6 ← (c05 &&w e6); requireEqW col6 zero
  let c06 ← (c05 ||w e6)
  let col7 ← (c06 &&w e7); requireEqW col7 zero
  let c07 ← (c06 ||w e7)
  -- Enforce complete coverage of all 64 wire positions (`c07 == 0xFFFF_FFFF_FFFF_FFFF`):
  requireEqW c07 allOnes
  constW 1#64

def u64ForallSymbolicSrc : SemSrc :=
  SemM.region 0 "futamura_u64_roundtrip_forall" 2 u64ForallSymbolicProg

/-- Single-source `SemBook` for Regime 2 (`sem_vm` + `.zolean` `ModusPonens` bridge). -/
def u64ForallSymbolicSemBook : SemBook :=
  { name := "futamura_u64_roundtrip_forall"
    hashKind := .turboShake12
    rootMode := .retWord
    srcs := [u64ForallSymbolicSrc] }

/-- Single-source compiled `WordCircuit` (`WPRG` v1) for on-chain Solana `SBPFv3` `Standard128`. -/
def u64ForallSymbolicWordCircuit : WordCircuit :=
  (SemReg.compile u64ForallSymbolicSrc).circuit

private theorem lane_testBit (n : Nat) (m : BitVec 64) (off : Nat) (hno : m.toNat < 2 ^ (64 - off))
    (hoff : off ≤ 64) (i : Nat) :
    Nat.testBit (((n >>> off) &&& m.toNat) <<< off) i =
      (Nat.testBit n i && (m <<< off).getLsbD i) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hi64 : i < 64
  · by_cases hlt : i < off
    · have hnotle : ¬ off ≤ i := Nat.not_le_of_lt hlt
      simp [hi64, hlt, hnotle]
    · have hle : off ≤ i := Nat.le_of_not_lt hlt
      have hsub64 : i - off < 64 := by omega
      rw [decide_eq_true hle, decide_eq_true hi64, decide_eq_false hlt, Bool.not_false,
          Bool.true_and, Bool.true_and, Bool.true_and, Nat.add_sub_of_le hle,
          BitVec.getLsbD_eq_getElem hsub64, BitVec.getElem_eq_testBit_toNat]
  · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
    rw [decide_eq_false hi64, Bool.false_and, Bool.false_and, Bool.and_false]
    by_cases hle : off ≤ i
    · have hm0 : m.toNat.testBit (i - off) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hno (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hle, hm0]
    · simp [hle]

private theorem u64ByteLaneRepack_eq_of_cover
    (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64)
    (h0 : m0.toNat < 2 ^ 64)
    (h1 : m1.toNat < 2 ^ 56)
    (h2 : m2.toNat < 2 ^ 48)
    (h3 : m3.toNat < 2 ^ 40)
    (h4 : m4.toNat < 2 ^ 32)
    (h5 : m5.toNat < 2 ^ 24)
    (h6 : m6.toNat < 2 ^ 16)
    (h7 : m7.toNat < 2 ^ 8)
    (hcov : (((((((m0 ||| (m1 <<< 8)) ||| (m2 <<< 16)) ||| (m3 <<< 24)) |||
                 (m4 <<< 32)) ||| (m5 <<< 40)) ||| (m6 <<< 48)) ||| (m7 <<< 56)) =
            0xFFFFFFFFFFFFFFFF#64) :
    ∀ (x : UInt64), u64ByteLaneRepack m0 m1 m2 m3 m4 m5 m6 m7 x = x := by
  intro x
  unfold u64ByteLaneRepack
  dsimp only
  have hnat :
      ((x.toNat &&& m0.toNat) |||
       (((x.toNat >>> 8) &&& m1.toNat) <<< 8) |||
       (((x.toNat >>> 16) &&& m2.toNat) <<< 16) |||
       (((x.toNat >>> 24) &&& m3.toNat) <<< 24) |||
       (((x.toNat >>> 32) &&& m4.toNat) <<< 32) |||
       (((x.toNat >>> 40) &&& m5.toNat) <<< 40) |||
       (((x.toNat >>> 48) &&& m6.toNat) <<< 48) |||
       (((x.toNat >>> 56) &&& m7.toNat) <<< 56)) = x.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hl0 : Nat.testBit (x.toNat &&& m0.toNat) i = (Nat.testBit x.toNat i && m0.getLsbD i) := by
      rw [Nat.testBit_and]
      by_cases hi64 : i < 64
      · rw [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat]
      · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
        have hm0 : m0.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) hge))
        rw [hm0, BitVec.getLsbD_of_ge m0 i hge]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
        hl0,
        lane_testBit x.toNat m1 8 h1 (by omega) i,
        lane_testBit x.toNat m2 16 h2 (by omega) i,
        lane_testBit x.toNat m3 24 h3 (by omega) i,
        lane_testBit x.toNat m4 32 h4 (by omega) i,
        lane_testBit x.toNat m5 40 h5 (by omega) i,
        lane_testBit x.toNat m6 48 h6 (by omega) i,
        lane_testBit x.toNat m7 56 h7 (by omega) i]
    have hbit := congrArg (fun w => w.getLsbD i) hcov
    simp only [BitVec.getLsbD_or] at hbit
    have hfactor : ∀ (b p q : Bool), ((b && p) || (b && q)) = (b && (p || q)) := by
      intro b p q; cases b <;> cases p <;> cases q <;> rfl
    rw [hfactor, hfactor, hfactor, hfactor, hfactor, hfactor, hfactor, hbit]
    by_cases hi64 : i < 64
    · have hall : (0xFFFFFFFFFFFFFFFF#64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi64, Bool.true_and]
        have h264 : (0xFFFFFFFFFFFFFFFF : Nat) = 2 ^ 64 - 1 := by decide
        rw [h264, Nat.testBit_two_pow_sub_one, decide_eq_true hi64]
      rw [hall, Bool.and_true]
    · have hge : 64 ≤ i := Nat.le_of_not_lt hi64
      have hhi : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hge))
      rw [hhi, Bool.false_and]
  rw [hnat, UInt64.ofNat_toNat]

private theorem nat_lt_two_pow_of_high_bits_zero (n k : Nat)
    (h : ∀ i, k ≤ i → n.testBit i = false) : n < 2 ^ k := by
  have hmod : n = n % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik, h i (Nat.le_of_not_lt hik)]
  rw [hmod]
  exact Nat.mod_lt n (Nat.two_pow_pos k)

private theorem extract16_lt (off : Nat) (w : BitVec 64) (hoff : off + 16 ≤ 64) :
    (extractField64 off 16 w).toNat < 2 ^ 16 := by
  have hlt : (extractField64 off 16 w).toNat < 2 ^ 64 := (extractField64 off 16 w).isLt
  have hbits : ∀ i, 16 ≤ i → (extractField64 off 16 w).toNat.testBit i = false := by
    intro i hi
    by_cases hi64 : i < 64
    · have h := extractField64_getLsbD off 16 w hoff i hi64
      have hnot : ¬ i < 16 := by omega
      rw [decide_eq_false hnot, Bool.false_and] at h
      simpa [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat] using h
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  exact nat_lt_two_pow_of_high_bits_zero _ 16 hbits

private theorem masked_hi8_lt (m : BitVec 64) (h0 : m &&& 0xFFFFFFFFFFFFFF00#64 = 0#64) :
    m.toNat < 2 ^ 8 := by
  have hbits : ∀ i, 8 ≤ i → m.toNat.testBit i = false := by
    intro i hi
    by_cases hi64 : i < 64
    · have hb := congrArg (fun w => w.getLsbD i) h0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      have hmask : (0xFFFFFFFFFFFFFF00#64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi64, Bool.true_and]
        have hdecomp : (0xFFFFFFFFFFFFFF00 : Nat) = (2 ^ 56 - 1) <<< 8 := by decide
        rw [hdecomp, Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
      rw [hmask, Bool.and_true] at hb
      simpa [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat] using hb
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  exact nat_lt_two_pow_of_high_bits_zero _ 8 hbits

/-- Symbolic 8-lane partition invariant: no overflow past bit 63, pairwise disjoint lanes,
and union covering all 64 wire positions (`0xFFFF_FFFF_FFFF_FFFF`). -/
def SymbolicPartitionOk (loMasks hiMasks : BitVec 64) : Prop :=
  let m0 := extractField64 0 16 loMasks
  let m1 := extractField64 16 16 loMasks
  let m2 := extractField64 32 16 loMasks
  let m3 := extractField64 48 16 loMasks
  let m4 := extractField64 0 16 hiMasks
  let m5 := extractField64 16 16 hiMasks
  let m6 := extractField64 32 16 hiMasks
  let m7 := extractField64 48 16 hiMasks
  let e0 := m0
  let e1 := m1 <<< 8
  let e2 := m2 <<< 16
  let e3 := m3 <<< 24
  let e4 := m4 <<< 32
  let e5 := m5 <<< 40
  let e6 := m6 <<< 48
  let e7 := m7 <<< 56
  let c01 := e0 ||| e1
  let c02 := c01 ||| e2
  let c03 := c02 ||| e3
  let c04 := c03 ||| e4
  let c05 := c04 ||| e5
  let c06 := c05 ||| e6
  let c07 := c06 ||| e7
  (m7 &&& 0xFFFFFFFFFFFFFF00#64 = 0#64) ∧
  (e0 &&& e1 = 0#64) ∧
  (c01 &&& e2 = 0#64) ∧
  (c02 &&& e3 = 0#64) ∧
  (c03 &&& e4 = 0#64) ∧
  (c04 &&& e5 = 0#64) ∧
  (c05 &&& e6 = 0#64) ∧
  (c06 &&& e7 = 0#64) ∧
  (c07 = 0xFFFFFFFFFFFFFFFF#64)

private theorem symbolicPartitionOk_implies_forall_u64 (loMasks hiMasks : BitVec 64)
    (hp : SymbolicPartitionOk loMasks hiMasks) :
    ∀ (x : UInt64),
      u64ByteLaneRepack
        (extractField64 0 16 loMasks) (extractField64 16 16 loMasks)
        (extractField64 32 16 loMasks) (extractField64 48 16 loMasks)
        (extractField64 0 16 hiMasks) (extractField64 16 16 hiMasks)
        (extractField64 32 16 hiMasks) (extractField64 48 16 hiMasks)
        x = x := by
  obtain ⟨hov7, _, _, _, _, _, _, _, hcov⟩ := hp
  have h16_0 : (extractField64 0 16 loMasks).toNat < 2 ^ 16 := extract16_lt 0 loMasks (by omega)
  have h16_1 : (extractField64 16 16 loMasks).toNat < 2 ^ 16 := extract16_lt 16 loMasks (by omega)
  have h16_2 : (extractField64 32 16 loMasks).toNat < 2 ^ 16 := extract16_lt 32 loMasks (by omega)
  have h16_3 : (extractField64 48 16 loMasks).toNat < 2 ^ 16 := extract16_lt 48 loMasks (by omega)
  have h16_4 : (extractField64 0 16 hiMasks).toNat < 2 ^ 16 := extract16_lt 0 hiMasks (by omega)
  have h16_5 : (extractField64 16 16 hiMasks).toNat < 2 ^ 16 := extract16_lt 16 hiMasks (by omega)
  have h16_6 : (extractField64 32 16 hiMasks).toNat < 2 ^ 16 := extract16_lt 32 hiMasks (by omega)
  have h8_7 : (extractField64 48 16 hiMasks).toNat < 2 ^ 8 := masked_hi8_lt _ hov7
  exact u64ByteLaneRepack_eq_of_cover _ _ _ _ _ _ _ _
    (Nat.lt_trans h16_0 (by decide))
    (Nat.lt_trans h16_1 (by decide))
    (Nat.lt_trans h16_2 (by decide))
    (Nat.lt_trans h16_3 (by decide))
    (Nat.lt_trans h16_4 (by decide))
    (Nat.lt_trans h16_5 (by decide))
    h16_6
    h8_7
    hcov

/-- **`u64ForallSymbolic_eval_sound` — Universally Quantified `∀ (x : UInt64)` Soundness!**
Whenever `u64ForallSymbolicSrc` halts with `status = 0#64` on symbolic lane-mask words
`(loMasks, hiMasks)`:
1. `SymbolicPartitionOk loMasks hiMasks` holds (exact 64-bit wire partition, zero overflow, zero overlap);
2. `∀ (x : UInt64), u64ByteLaneRepack m0..m7 x = x` holds across **ALL `2^64` inputs**;
3. `ret = 1#64`. -/
theorem u64ForallSymbolic_eval_sound (loMasks hiMasks fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc u64ForallSymbolicSrc loMasks hiMasks fuelIn [] rs).status = 0#64) :
    SymbolicPartitionOk loMasks hiMasks ∧
    (∀ (x : UInt64),
      u64ByteLaneRepack
        (extractField64 0 16 loMasks) (extractField64 16 16 loMasks)
        (extractField64 32 16 loMasks) (extractField64 48 16 loMasks)
        (extractField64 0 16 hiMasks) (extractField64 16 16 hiMasks)
        (extractField64 32 16 hiMasks) (extractField64 48 16 hiMasks)
        x = x) ∧
    (evalSrc u64ForallSymbolicSrc loMasks hiMasks fuelIn [] rs).ret = 1#64 := by
  refine (SemM.evalSrc_wp 0 "futamura_u64_roundtrip_forall" 2 u64ForallSymbolicProg
    loMasks hiMasks fuelIn rs
    (fun ret _ =>
      SymbolicPartitionOk loMasks hiMasks ∧
      (∀ (x : UInt64),
        u64ByteLaneRepack
          (extractField64 0 16 loMasks) (extractField64 16 16 loMasks)
          (extractField64 32 16 loMasks) (extractField64 48 16 loMasks)
          (extractField64 0 16 hiMasks) (extractField64 16 16 hiMasks)
          (extractField64 32 16 hiMasks) (extractField64 48 16 hiMasks)
          x = x) ∧ ret = 1#64)
    (fun V _ h0 h1 _ => ?_) hok).2
  dsimp only [u64ForallSymbolicProg, arg0W, arg1W]
  -- Step cleanly through every SemM wire binding with explicit names (zero fragile `a✝` indices):
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m0 _ _ _ ⟨_, _, _, hm0⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m1 _ _ _ ⟨_, _, _, hm1⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m2 _ _ _ ⟨_, _, _, hm2⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m3 _ _ _ ⟨_, _, _, hm3⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m4 _ _ _ ⟨_, _, _, hm4⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m5 _ _ _ ⟨_, _, _, hm5⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m6 _ _ _ ⟨_, _, _, hm6⟩
  refine (wp_extractFieldW (by sem_omega) (by omega)).step ?_; intro m7 _ _ _ ⟨_, _, _, hm7⟩
  refine (wp_constW _).step ?_; intro zero _ _ _ ⟨_, _, _, hzero⟩
  refine (wp_constW _).step ?_; intro allOnes _ _ _ ⟨_, _, _, hallOnes⟩
  refine (wp_constW _).step ?_; intro hiMask7 _ _ _ ⟨_, _, _, hhiMask7⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro ov7 _ _ _ ⟨_, _, _, hov7v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hov7eq⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e1 _ _ _ ⟨_, _, _, he1⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e2 _ _ _ ⟨_, _, _, he2⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e3 _ _ _ ⟨_, _, _, he3⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e4 _ _ _ ⟨_, _, _, he4⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e5 _ _ _ ⟨_, _, _, he5⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e6 _ _ _ ⟨_, _, _, he6⟩
  refine (wp_shlW (by sem_omega)).step ?_; intro e7 _ _ _ ⟨_, _, _, he7⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col1 _ _ _ ⟨_, _, _, hcol1v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol1eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c01 _ _ _ ⟨_, _, _, hc01⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col2 _ _ _ ⟨_, _, _, hcol2v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol2eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c02 _ _ _ ⟨_, _, _, hc02⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col3 _ _ _ ⟨_, _, _, hcol3v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol3eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c03 _ _ _ ⟨_, _, _, hc03⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col4 _ _ _ ⟨_, _, _, hcol4v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol4eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c04 _ _ _ ⟨_, _, _, hc04⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col5 _ _ _ ⟨_, _, _, hcol5v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol5eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c05 _ _ _ ⟨_, _, _, hc05⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col6 _ _ _ ⟨_, _, _, hcol6v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol6eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c06 _ _ _ ⟨_, _, _, hc06⟩
  refine (wp_andW (by sem_omega) (by sem_omega)).step ?_; intro col7 _ _ _ ⟨_, _, _, hcol7v⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcol7eq⟩
  refine (wp_orW (by sem_omega) (by sem_omega)).step ?_; intro c07 _ _ _ ⟨_, _, _, hc07⟩
  refine (wp_requireEqW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, hcoveq⟩
  refine (wp_constW _).weaken (fun ret _ _ _ ⟨_, _, _, hret⟩ => ?_)
  dsimp only at hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  rw [h0] at hm0 hm1 hm2 hm3
  rw [h1] at hm4 hm5 hm6 hm7
  have hp : SymbolicPartitionOk loMasks hiMasks := by
    unfold SymbolicPartitionOk
    dsimp only
    have e_ov7 := hov7eq rfl; rw [hov7v, hm7, hhiMask7, hzero] at e_ov7
    have e_col1 := hcol1eq rfl; rw [hcol1v, hm0, he1, hm1, hzero] at e_col1
    have e_col2 := hcol2eq rfl; rw [hcol2v, hc01, hm0, he1, hm1, he2, hm2, hzero] at e_col2
    have e_col3 := hcol3eq rfl; rw [hcol3v, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, hzero] at e_col3
    have e_col4 := hcol4eq rfl; rw [hcol4v, hc03, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, he4, hm4, hzero] at e_col4
    have e_col5 := hcol5eq rfl; rw [hcol5v, hc04, hc03, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, he4, hm4, he5, hm5, hzero] at e_col5
    have e_col6 := hcol6eq rfl; rw [hcol6v, hc05, hc04, hc03, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, he4, hm4, he5, hm5, he6, hm6, hzero] at e_col6
    have e_col7 := hcol7eq rfl; rw [hcol7v, hc06, hc05, hc04, hc03, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, he4, hm4, he5, hm5, he6, hm6, he7, hm7, hzero] at e_col7
    have e_cov := hcoveq rfl; rw [hc07, hc06, hc05, hc04, hc03, hc02, hc01, hm0, he1, hm1, he2, hm2, he3, hm3, he4, hm4, he5, hm5, he6, hm6, he7, hm7, hallOnes] at e_cov
    exact ⟨e_ov7, e_col1, e_col2, e_col3, e_col4, e_col5, e_col6, e_col7, e_cov⟩
  exact ⟨hp, symbolicPartitionOk_implies_forall_u64 loMasks hiMasks hp, hret⟩

/-- Specialized corollary directly matching `ZkLeanBench.u64_roundtrip` (`∀ x : UInt64`)! -/
theorem u64ForallSymbolic_implies_u64_roundtrip (fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc u64ForallSymbolicSrc canonMaskWord canonMaskWord fuelIn [] rs).status = 0#64) :
    ∀ (x : UInt64),
      UInt64.ofNat
        ((x.toNat &&& 0xFF) |||
         (((x.toNat >>> 8) &&& 0xFF) <<< 8) |||
         (((x.toNat >>> 16) &&& 0xFF) <<< 16) |||
         (((x.toNat >>> 24) &&& 0xFF) <<< 24) |||
         (((x.toNat >>> 32) &&& 0xFF) <<< 32) |||
         (((x.toNat >>> 40) &&& 0xFF) <<< 40) |||
         (((x.toNat >>> 48) &&& 0xFF) <<< 48) |||
         (((x.toNat >>> 56) &&& 0xFF) <<< 56)) = x := by
  have h := (u64ForallSymbolic_eval_sound canonMaskWord canonMaskWord fuelIn rs hok).2.1
  intro x
  have hx := h x
  have h0 : (extractField64 0 16 canonMaskWord).toNat = 0xFF := by decide
  have h1 : (extractField64 16 16 canonMaskWord).toNat = 0xFF := by decide
  have h2 : (extractField64 32 16 canonMaskWord).toNat = 0xFF := by decide
  have h3 : (extractField64 48 16 canonMaskWord).toNat = 0xFF := by decide
  unfold u64ByteLaneRepack at hx
  simpa [h0, h1, h2, h3] using hx

/-- **Negative Tooth #1 (`tooth_missing_single_bit_traps`):**
Dropping bit 0 from lane 0 (`0x00FE` instead of `0x00FF`) unconditionally traps (`status ≠ 0`),
because `∃ x : UInt64` (`x = 1`) fails the roundtrip! -/
theorem tooth_missing_single_bit_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc u64ForallSymbolicSrc 0x00FF00FF00FF00FE#64 canonMaskWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hcov := (u64ForallSymbolic_eval_sound _ _ fuelIn rs hok).1.2.2.2.2.2.2.2.2
  exact absurd hcov (by decide)

/-- **Negative Tooth #2 (`tooth_overlapping_lane_traps`):**
Widening lane 0 to `0x01FF` (overlapping lane 1 bit 8) unconditionally traps (`status ≠ 0`). -/
theorem tooth_overlapping_lane_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc u64ForallSymbolicSrc 0x00FF00FF00FF01FF#64 canonMaskWord fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hcol := (u64ForallSymbolic_eval_sound _ _ fuelIn rs hok).1.2.1
  exact absurd hcol (by decide)

/-- **Negative Tooth #3 (`tooth_overflow_lane7_traps`):**
Widening lane 7 to `0x01FF` (overflowing past bit 63) unconditionally traps (`status ≠ 0`). -/
theorem tooth_overflow_lane7_traps (fuelIn : BitVec 64) (rs : List Reply) :
    (evalSrc u64ForallSymbolicSrc canonMaskWord 0x01FF00FF00FF00FF#64 fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hov := (u64ForallSymbolic_eval_sound _ _ fuelIn rs hok).1.1
  exact absurd hov (by decide)

/-- Emit `u64_roundtrip_forall_symbolic.sembook`, `u64_roundtrip_forall_symbolic.wprog`, and digest pin. -/
def emitU64RoundtripArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let semBytes := encodeSemBook u64ForallSymbolicSemBook
  let semPath := s!"{outDir}/u64_roundtrip_forall_symbolic.sembook"
  IO.FS.writeBinFile semPath semBytes
  let dg := PanZk.Zkvm.SemVmBookDigest.bookDigest u64ForallSymbolicSemBook
  let dgHex := String.join (dg.map PanZk.Zkvm.SemVmBookDigest.hexByte)
  IO.FS.writeFile s!"{outDir}/u64_roundtrip_book_digest.txt" s!"u64_roundtrip_forall_symbolic.sembook {dgHex}\n"
  let wc := u64ForallSymbolicWordCircuit
  let wprgBytes := encodeWordCircuitWprg wc
  let wprgPath := s!"{outDir}/u64_roundtrip_forall_symbolic.wprog"
  IO.FS.writeBinFile wprgPath wprgBytes
  IO.println s!"EMITTED {semPath} (bytes={semBytes.size}, book_digest={dgHex})"
  IO.println s!"EMITTED {wprgPath} (words={wc.numWords}, inputs={wc.inputWords}, outOff={wc.outputOffset}, outs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, bytes={wprgBytes.size})"

end PanZk.ZkLean.U64RoundtripFutamura

#assert_std_axioms
  PanZk.ZkLean.U64RoundtripFutamura.u64ForallSymbolic_eval_sound
  PanZk.ZkLean.U64RoundtripFutamura.u64ForallSymbolic_implies_u64_roundtrip
  PanZk.ZkLean.U64RoundtripFutamura.tooth_missing_single_bit_traps
  PanZk.ZkLean.U64RoundtripFutamura.tooth_overlapping_lane_traps
  PanZk.ZkLean.U64RoundtripFutamura.tooth_overflow_lane7_traps
