-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common
import PanZk.Zkvm.SbpfChipletDecode

/-!
# `PanZk.Zkvm.SbpfChipletSound.Endian`: `R_12` computes `LE` and `BE`

`endian_writes`: a lane of `sbpf_endian` that does not trap has 16, 32 or 64 in `imm` and steps to
its successor with `endianVal` in the register operand `A` names. `endian_eval`: `endianVal` at the
flags and the immediate of an `SbpfWordSem.EndianKind` is `SbpfWordSem.evalEndian`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- Exchange the fields of `x` that `m` and `m <<< s` select. -/
def swapVal (m x : BitVec 64) (s : Nat) : BitVec 64 := ((x &&& m) <<< s) ^^^ ((x >>> s) &&& m)

/-- The bytes of `x` in the opposite order. -/
def revVal (x : BitVec 64) : BitVec 64 :=
  (swapVal 0x0000FFFF0000FFFF#64 (swapVal 0x00FF00FF00FF00FF#64 x 8) 16).rotateRight 32

/-- The result of an endian lane from flag word `d`, immediate `i` and operand `a`. -/
def endianVal (d i a : BitVec 64) : BitVec 64 :=
  if d.getLsbD 14 then
    (if i = 16#64 then revVal a >>> 48 else if i = 32#64 then revVal a >>> 32 else revVal a)
  else (if i = 16#64 then a &&& 0xFFFF#64 else if i = 32#64 then a &&& 0xFFFFFFFF#64 else a)

theorem wp_swapW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {x : W .u64} (m : BitVec 64) (s : UInt8) (hx : x.id < n) :
    SemWP V g gVal n es (do
        let lo ← (x &&w (← constW m))
        let hi ← ((← shrW x s) &&w (← constW m))
        (← shlW lo s) ^w hi) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = swapVal m (V x.id) s.toNat) := by
  refine (wp_constW m).step ?_
  intro c n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (a := x) (b := c) (by omega) b1).step ?_
  intro lo n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_shrW (a := x) (by omega)).step ?_
  intro h n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_constW m).step ?_
  intro c' n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_andW (a := h) (b := c') (by omega) b4).step ?_
  intro hi n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_shlW (a := lo) (by omega)).step ?_
  intro t n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_xorW (a := t) (b := hi) b6 (by omega)).weaken ?_
  intro w n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine ⟨by omega, b7, by rw [l7, l6, l5, l4, l3, l2, l1], ?_⟩
  rw [v7, v6, v5, v4, v3, v2, v1]
  rfl

theorem wp_zext32W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {x : W .u64}
    (hx : x.id < n) :
    SemWP V g gVal n es (zext32W x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V x.id &&& 0xFFFFFFFF#64) := by
  unfold zext32W
  refine (wp_constW _).step ?_
  intro c n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (a := x) (b := c) (by omega) b1).weaken ?_
  intro w n2 e2 _ ⟨a2, b2, l2, v2⟩
  exact ⟨by omega, b2, l2.trans l1, by rw [v2, v1]⟩

/-- The three width tests, XORed, hold exactly when one of them does. -/
theorem width_ok {i : BitVec 64}
    (h : (maskOf (decide (i = 16#64)) ^^^ maskOf (decide (i = 32#64)) ^^^ maskOf (decide (i = 64#64))).getLsbD 0 = true) :
    i = 16#64 ∨ i = 32#64 ∨ i = 64#64 := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at h
  by_cases h1 : i = 16#64
  · exact .inl h1
  by_cases h2 : i = 32#64
  · exact .inr (.inl h2)
  by_cases h3 : i = 64#64
  · exact .inr (.inr h3)
  simp [h1, h2, h3] at h

/-- **`R_12`.** -/
theorem endian_writes : Writes (src rEndian "sbpf_endian" endianProg) 6
    (fun x v => (x.imm = 16#64 ∨ x.imm = 32#64 ∨ x.imm = 64#64) ∧ v = endianVal x.d x.imm (x.opd 6)) := by
  refine writes_of_wp ?_
  intro V es x h h6 h10 hd
  unfold endianProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have himm : V st₀.imm.id = x.imm := h.imm
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  have hilt : ∀ {n : Nat}, 19 ≤ n → st₀.imm.id < n := fun hn => Nat.lt_of_lt_of_le (show 17 < 19 by decide) hn
  refine (wp_idxBits (by decide) (hdlt (Nat.le_refl _))).step ?_
  intro ai n1 e1 _ ⟨a1, _, b1, l1, v1⟩
  rw [hdid] at v1
  refine (wp_operand h (by omega) h6 b1 v1).step ?_
  intro a n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_flagW (k := 14) (by decide) (hdlt (by omega))).step ?_
  intro big n3 e3 _ ⟨a3, b3, l3, v3⟩
  rw [hdid] at v3
  refine (wp_constW _).step ?_
  intro c16 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_eqW (a := st₀.imm) (b := c16) (hilt (by omega)) b4).step ?_
  intro is16 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_constW _).step ?_
  intro c32 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_eqW (a := st₀.imm) (b := c32) (hilt (by omega)) b6).step ?_
  intro is32 n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_constW _).step ?_
  intro c64 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_eqW (a := st₀.imm) (b := c64) (hilt (by omega)) b8).step ?_
  intro is64 n9 e9 _ ⟨a9, b9, l9, v9⟩
  rw [himm, v4] at v5
  rw [himm, v6] at v7
  rw [himm, v8] at v9
  refine (wp_xorW (a := is16) (b := is32) (by omega) (by omega)).step ?_
  intro t1 n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_xorW (a := t1) (b := is64) (by omega) (by omega)).step ?_
  intro t2 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_requireW b11).step ?_
  intro _ n12 e12 _ ⟨a12, l12, v12⟩
  have hw := v12 rfl
  rw [v11, v10, v5, v7, v9] at hw
  have hw := width_ok hw
  refine (wp_swapW (x := a) 0x00FF00FF00FF00FF#64 8 (by omega)).step ?_
  intro s1 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_muxW (c := big) (t := s1) (f := a) (by omega) (by omega) (by omega)).step ?_
  intro m1 n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_swapW (x := m1) 0x0000FFFF0000FFFF#64 16 (by omega)).step ?_
  intro s2 n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_muxW (c := big) (t := s2) (f := a) (by omega) (by omega) (by omega)).step ?_
  intro m2 n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_rotr64W (a := m2) (by omega)).step ?_
  intro s3 n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_shrW (a := s3) (by omega)).step ?_
  intro r32 n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_muxW (c := is32) (t := r32) (f := s3) (by omega) (by omega) (by omega)).step ?_
  intro be1 n19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_shrW (a := s3) (by omega)).step ?_
  intro r16 n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_muxW (c := is16) (t := r16) (f := be1) (by omega) (by omega) (by omega)).step ?_
  intro be n21 e21 _ ⟨a21, b21, l21, v21⟩
  refine (wp_zext32W (x := a) (by omega)).step ?_
  intro z32 n23 e23 _ ⟨a23, b23, l23, v23⟩
  refine (wp_muxW (c := is32) (t := z32) (f := a) (by omega) (by omega) (by omega)).step ?_
  intro le1 n24 e24 _ ⟨a24, b24, l24, v24⟩
  refine (wp_constW _).step ?_
  intro k16 n25 e25 _ ⟨a25, b25, l25, v25⟩
  refine (wp_andW (a := a) (b := k16) (by omega) (by omega)).step ?_
  intro z16 n26 e26 _ ⟨a26, b26, l26, v26⟩
  refine (wp_muxW (c := is16) (t := z16) (f := le1) (by omega) (by omega) (by omega)).step ?_
  intro le n27 e27 _ ⟨a27, b27, l27, v27⟩
  refine (wp_muxW (c := big) (t := be) (f := le) (by omega) (by omega) (by omega)).step ?_
  intro rd n28 e28 _ ⟨a28, b28, l28, v28⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n29 e29 _ ⟨a29, b29, l29, v29⟩
  refine (wp_xorW (a := rd) (b := a) (by omega) (by omega)).step ?_
  intro dl n30 e30 _ ⟨a30, b30, l30, v30⟩
  have ha : V a.id = x.regs (x.idx 6) := by
    rw [v2]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (wp_retireW (v := V rd.id) h (by omega) hd (by omega) b30 (fun i => Nat.lt_trans (b1 i) (by omega)) v1
    (by rw [v30, ha])).weaken ?_
  intro w n31 e31 _ hst
  rw [v29, hdid] at hst
  refine ⟨V rd.id, ⟨hw, ?_⟩, hst⟩
  rw [v28, v3, maskOf_getLsbD_zero, v27, v5, maskOf_getLsbD_zero, v26, v25, v24, v7, maskOf_getLsbD_zero, v23,
    v21, v5, maskOf_getLsbD_zero, v20, v19, v7, maskOf_getLsbD_zero, v18, v17, v16, v15, v14, v3, maskOf_getLsbD_zero,
    v13, v2]
  unfold endianVal revVal
  cases x.d.getLsbD 14 <;> simp only [decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-! ## The flags of the opcode table name the word machine's operations -/

open PanZk.Zkvm.SbpfWordSem (EndianKind Version evalEndian bswap16 bswap32 bswap64)
open PanZk.Zkvm.SbpfChipletDecode (ctlOfInsn)

/-- `endianVal` reads bit 14 of its flag word. -/
theorem endianVal_congr {d e : BitVec 64} (h : d.getLsbD 14 = e.getLsbD 14) (i a : BitVec 64) :
    endianVal d i a = endianVal e i a := by
  simp only [endianVal, h]

/-- The immediate `SbpfWordSem.decode` reads the kind from. -/
def kindImm : EndianKind → BitVec 64
  | .le16 | .be16 => 16#64
  | .le32 | .be32 => 32#64
  | .le64 | .be64 => 64#64

def kindBig : EndianKind → Bool
  | .be16 | .be32 | .be64 => true
  | _ => false

theorem forall_lt8 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) : ∀ k < 8, P k
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7

theorem forall_lt64 {P : Nat → Prop} (h : ∀ j < 8, ∀ k < 8, P (8 * j + k)) (i : Nat) (hi : i < 64) : P i := by
  have := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [Nat.div_add_mod] at this

theorem rev16 (a : BitVec 64) : revVal a >>> 48 = bswap16 a := by
  apply BitVec.eq_of_getLsbD_eq
  apply forall_lt64
  apply forall_lt8 <;> apply forall_lt8 <;> simp [revVal, swapVal, bswap16]

theorem rev32 (a : BitVec 64) : revVal a >>> 32 = bswap32 a := by
  apply BitVec.eq_of_getLsbD_eq
  apply forall_lt64
  apply forall_lt8 <;> apply forall_lt8 <;> simp [revVal, swapVal, bswap32]

theorem rev64 (a : BitVec 64) : revVal a = bswap64 a := by
  apply BitVec.eq_of_getLsbD_eq
  apply forall_lt64
  apply forall_lt8 <;> apply forall_lt8 <;> simp [revVal, swapVal, bswap64, bswap32]

/-- The byte-order flag `ctlOfInsn` gives a kind. -/
theorem kindBig_ctl (ver : Version) (k : EndianKind) (dst : Nat) :
    (BitVec.ofNat 64 (ctlOfInsn ver (.endian k dst))).getLsbD 14 = kindBig k := by
  cases k <;> (simp only [ctlOfInsn]; decide)

/-- **The endian kinds.** At the flags and the immediate of kind `k`, `endianVal` is `evalEndian k`. -/
theorem endian_eval (ver : Version) (k : EndianKind) (dst : Nat) (a : BitVec 64) :
    endianVal (BitVec.ofNat 64 (ctlOfInsn ver (.endian k dst))) (kindImm k) a = evalEndian k a := by
  unfold endianVal
  rw [kindBig_ctl]
  cases k
  · rfl
  · rfl
  · rfl
  · exact rev16 a
  · exact rev32 a
  · exact rev64 a

/-- An immediate the lane accepts is that of a kind of either byte order. -/
theorem kind_of_imm (big : Bool) {i : BitVec 64} (h : i = 16#64 ∨ i = 32#64 ∨ i = 64#64) :
    ∃ k, kindBig k = big ∧ kindImm k = i := by
  rcases h with h | h | h <;> subst h <;> cases big
  · exact ⟨.le16, rfl, rfl⟩
  · exact ⟨.be16, rfl, rfl⟩
  · exact ⟨.le32, rfl, rfl⟩
  · exact ⟨.be32, rfl, rfl⟩
  · exact ⟨.le64, rfl, rfl⟩
  · exact ⟨.be64, rfl, rfl⟩

/-- The byte order and the immediate determine the kind. -/
theorem kind_unique {k k' : EndianKind} (hb : kindBig k = kindBig k') (hi : kindImm k = kindImm k') : k = k' := by
  revert hb hi
  cases k <;> cases k' <;> decide

/-- `R_12` in the word machine's terms: the lane writes `evalEndian k` of operand `A`, for the kind
`k` whose byte order is bit 14 of `d` and whose immediate is `imm`. -/
theorem endian_writes_eval : Writes (src rEndian "sbpf_endian" endianProg) 6
    (fun x v => ∃ k, kindBig k = x.d.getLsbD 14 ∧ kindImm k = x.imm ∧ v = evalEndian k (x.opd 6)) := by
  intro x fuel rs h6 h10 hd hok
  obtain ⟨v, ⟨hi, hv⟩, hst⟩ := endian_writes x fuel rs h6 h10 hd hok
  obtain ⟨k, hb, hk⟩ := kind_of_imm (x.d.getLsbD 14) hi
  refine ⟨v, ⟨k, hb, hk, ?_⟩, hst⟩
  rw [hv, ← endian_eval .v0 k 0, hk]
  exact endianVal_congr (hb.symm.trans (kindBig_ctl .v0 k 0).symm) _ _

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.endian_writes
  PanZk.Zkvm.SbpfChipletSound.endianVal_congr
  PanZk.Zkvm.SbpfChipletSound.endian_eval
  PanZk.Zkvm.SbpfChipletSound.kind_of_imm
  PanZk.Zkvm.SbpfChipletSound.kind_unique
  PanZk.Zkvm.SbpfChipletSound.endian_writes_eval
