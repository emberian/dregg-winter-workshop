import SolanaLift.Path.LowerAlu64

/-!
# 32-bit ALU operations as word circuits

`alu32W ver imm op x y ak bk` lowers `evalAlu32 ver op imm a b` (`ak`, `bk` as for `alu64W`). The low half of a 64-bit result is
the 32-bit result for `add`, `sub`, `mul`, `and`, `or`, `xor`, `neg` and a left shift, so each is
its 64-bit lowering followed by the extension `evalAlu32` applies (a multiplication by a
constant only the low 32 bits of `mulOpW 32`, from the digits of the constant's low half): zero-filled (`zextL`, one AND
row) for the bitwise operations, `neg`, shifts, quotients and from version 2 the arithmetic ones,
sign-filled (`sextL`) for the arithmetic ones before version 2. A right shift and a division read
only the low half, so they zero-extend the operands first.

Not lowered: `lsh`, `rsh` by a register; `arsh`; `sdiv`, `smod` (`uhmul`, `shmul`, `hor64` have no
32-bit form).
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## The low half -/

theorem sext32_val (r : UInt32) :
    (sext32To64 (Int32.ofUInt32 r)).toBitVec = r.toBitVec.signExtend 64 := by
  simp [sext32To64, BitVec.signExtend]
  rfl

theorem lo32 (a : UInt64) : a.toUInt32.toBitVec = a.toBitVec.setWidth 32 := UInt64.toBitVec_toUInt32 a

theorem ext_val (ver : Version) (r : UInt32) (t : BitVec 64) (h : t.setWidth 32 = r.toBitVec) :
    (if ver.explicitSignExt then r.toUInt64 else sext32To64 (Int32.ofUInt32 r)).toBitVec =
      if (!ver.explicitSignExt) = true then (t.setWidth 32).signExtend 64
      else (t.setWidth 32).setWidth 64 := by
  rw [h]
  cases ver.explicitSignExt
  · exact sext32_val r
  · exact UInt32.toBitVec_toUInt64 r

theorem setWidth_sub32 (A B : BitVec 64) : (A - B).setWidth 32 = A.setWidth 32 - B.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := A.isLt; have := B.isLt
  omega

theorem setWidth_shl32 (A : BitVec 64) (s : Nat) : (A <<< s).setWidth 32 = A.setWidth 32 <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < s
  · simp [h]
  · simp [h, hi, show i < 64 by omega, show i - s < 32 by omega]

theorem zext_toNat (t : BitVec 32) : (t.setWidth 64).toNat = t.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t.isLt (by decide))

theorem zext_zero_iff (b : UInt64) :
    (b.toBitVec.setWidth 32).setWidth 64 = 0#64 ↔ b.toUInt32 = 0 := by
  constructor
  · intro e
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    rw [zext_toNat] at this
    rw [lo32]
    exact this
  · intro h
    rw [← lo32, h]
    rfl

theorem and31_lt (c : UInt32) : (c &&& 31).toNat < 32 := by
  rw [UInt32.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shl32_val (a c : UInt32) :
    (a <<< (c &&& 31)).toBitVec = a.toBitVec <<< (c &&& 31).toNat := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  show a.toBitVec <<< ((c &&& 31).toNat % 32) = _
  rw [Nat.mod_eq_of_lt (and31_lt c)]

theorem shr32_val (a c : UInt32) :
    (a >>> (c &&& 31)).toBitVec = a.toBitVec >>> (c &&& 31).toNat := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  show a.toBitVec >>> ((c &&& 31).toNat % 32) = _
  rw [Nat.mod_eq_of_lt (and31_lt c)]

/-! ## The lowering -/

/-- The shift amount of a 32-bit shift by the constant `c`. -/
def sh32 (bk : Option UInt64) : Nat := ((bk.getD 0).toUInt32 &&& 31).toNat

def alu32W (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin) (ak bk : Option UInt64) :
    SlabM SlabLin :=
  let sx := !ver.explicitSignExt
  match op with
  | .add => do let t ← add64 x y; ext32L sx t
  | .sub => do
    let t ← if imm && ver.swapSubImm then sub64 y x else sub64 x y
    ext32L sx t
  | .mul => do
    let p ← mulOpW 32 x y ak bk
    if ver.enablePqr then zextL p else ext32L sx p
  | .div => do
    let x' ← zextL x
    let y' ← zextL y
    let r ← divMod1 x' y'
    return r.1
  | .mod => do
    let x' ← zextL x
    let y' ← zextL y
    let r ← divMod1 x' y'
    return r.2
  | .or => do let t ← orL x y; zextL t
  | .and =>
    if y.terms = [] then andL x (SlabLin.const (y.constWord &&& 0xFFFFFFFF#64))
    else do let t ← andL x y; zextL t
  | .xor => zextL (x.xor y)
  | .lsh => do let u ← shiftW (.sll (UInt8.ofNat (sh32 bk))) x; zextL u
  | .rsh => do let v ← zextL x; shiftW (.srl (UInt8.ofNat (sh32 bk))) v
  | .neg => do let t ← sub64 SlabLin.zero x; zextL t
  | .mov => if !imm && ver.explicitSignExt then sextL y else zextL y
  | _ => pure SlabLin.zero

/-- The operations `alu32W` lowers, given the second operand's constant. -/
def alu32Lowered (op : AluOp) (bk : Option UInt64) : Bool :=
  match op with
  | .lsh | .rsh => bk.isSome
  | .add | .sub | .mul | .div | .mod | .or | .and | .xor | .neg | .mov => true
  | _ => false

theorem alu32W_noPub (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin)
    (ak bk : Option UInt64) : NoPub (alu32W ver imm op x y ak bk) := by
  cases op <;> simp only [alu32W]
  · exact NoPub.bind (add64_noPub _ _) fun _ => ext32L_noPub _ _
  · split
    · exact NoPub.bind (sub64_noPub _ _) fun _ => ext32L_noPub _ _
    · exact NoPub.bind (sub64_noPub _ _) fun _ => ext32L_noPub _ _
  · refine NoPub.bind (mulOpW_noPub _ _ _ _ _) fun _ => ?_
    split
    · exact zextL_noPub _
    · exact ext32L_noPub _ _
  · exact NoPub.bind (zextL_noPub _) fun _ => NoPub.bind (zextL_noPub _) fun _ =>
      NoPub.bind (divMod1_noPub _ _) fun _ => NoPub.pure _
  · exact NoPub.bind (orL_noPub _ _) fun _ => zextL_noPub _
  · split
    · exact andL_noPub _ _
    · exact NoPub.bind (andL_noPub _ _) fun _ => zextL_noPub _
  · exact NoPub.bind (shiftW_noPub _ _) fun _ => zextL_noPub _
  · exact NoPub.bind (zextL_noPub _) fun _ => shiftW_noPub _ _
  · exact NoPub.bind (sub64_noPub _ _) fun _ => zextL_noPub _
  · exact NoPub.bind (zextL_noPub _) fun _ => NoPub.bind (zextL_noPub _) fun _ =>
      NoPub.bind (divMod1_noPub _ _) fun _ => NoPub.pure _
  · exact zextL_noPub _
  · split
    · exact sextL_noPub _
    · exact zextL_noPub _
  all_goals exact NoPub.pure _

theorem alu32W_sound (w : Nat → BitVec 64) (ver : Version) (imm : Bool) (op : AluOp)
    (x y : SlabLin) (a b : UInt64) (ak bk : Option UInt64) (hx : x.eval w = a.toBitVec)
    (hy : y.eval w = b.toBitVec) (hak : ∀ c, ak = some c → a = c)
    (hbk : ∀ c, bk = some c → b = c) (hs : alu32Lowered op bk = true) :
    SlabSound w (alu32W ver imm op x y ak bk)
      (fun r => r.eval w = ((evalAlu32 ver op imm a b).getD 0).toBitVec) := by
  cases op with
  | add =>
    apply (add64_sound w x y).step; intro t ht
    refine (ext32L_sound w _ t).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, ext_val ver _ (t.eval w) (by
      rw [ht, hx, hy, BitVec.setWidth_add _ _ (by decide), UInt32.toBitVec_add, lo32, lo32])]
  | sub =>
    simp only [alu32W, evalAlu32, Option.getD_some]
    split
    · apply (sub64_sound w y x).step; intro t ht
      refine (ext32L_sound w _ t).weaken fun r hr => ?_
      rw [hr, ext_val ver _ (t.eval w) (by
        rw [ht, hx, hy, setWidth_sub32, UInt32.toBitVec_sub, lo32, lo32])]
    · apply (sub64_sound w x y).step; intro t ht
      refine (ext32L_sound w _ t).weaken fun r hr => ?_
      rw [hr, ext_val ver _ (t.eval w) (by
        rw [ht, hx, hy, setWidth_sub32, UInt32.toBitVec_sub, lo32, lo32])]
  | mul =>
    simp only [alu32W, evalAlu32]
    apply (mulOpW_sound w 32 (by decide) x y ak bk (fun c hc => by rw [hx, hak c hc])
      (fun c hc => by rw [hy, hbk c hc])).step; intro p hp
    have hlo : (p.eval w).setWidth 32 = (a.toUInt32 * b.toUInt32).toBitVec := by
      rw [hp, hx, hy, BitVec.setWidth_mul _ _ (by decide), UInt32.toBitVec_mul, lo32, lo32]
    split
    · refine (zextL_sound w _).weaken fun r hr => ?_
      rw [Option.getD_some, hr, hlo, UInt32.toBitVec_toUInt64]
    · refine (ext32L_sound w _ _).weaken fun r hr => ?_
      rw [Option.getD_some, hr, ext_val ver _ _ hlo]
  | div =>
    apply (zextL_sound w x).step; intro x' hx'
    apply (zextL_sound w y).step; intro y' hy'
    apply (divMod1_sound w x' y').step; intro r ⟨hq, _⟩
    apply SlabSound.pure
    simp only [evalAlu32]
    rw [hq, hx', hy', hx, hy]
    split
    · rename_i h
      have h0 : b.toUInt32 = 0 := by simpa using h
      have h0' : b.toBitVec.setWidth 32 = 0#32 := by rw [← lo32, h0]; rfl
      rw [h0']
      apply BitVec.eq_of_toNat_eq
      simp
    · apply BitVec.eq_of_toNat_eq
      rw [Option.getD_some, BitVec.toNat_udiv, zext_toNat, zext_toNat, UInt32.toBitVec_toUInt64,
        zext_toNat, UInt32.toBitVec_div, BitVec.toNat_udiv, lo32, lo32]
  | mod =>
    apply (zextL_sound w x).step; intro x' hx'
    apply (zextL_sound w y).step; intro y' hy'
    apply (divMod1_sound w x' y').step; intro r ⟨_, hr⟩
    apply SlabSound.pure
    simp only [evalAlu32]
    rw [hr, hx', hy', hx, hy]
    by_cases h0 : b.toUInt32 = 0
    · rw [if_pos ((zext_zero_iff b).mpr h0)]
      simp [h0]
    · rw [if_neg (fun e => h0 ((zext_zero_iff b).mp e))]
      simp only [h0, beq_iff_eq, ite_false, Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, zext_toNat, zext_toNat, UInt32.toBitVec_toUInt64,
        zext_toNat, UInt32.toBitVec_mod, BitVec.toNat_umod, lo32, lo32]
  | or =>
    apply (orL_sound w x y).step; intro t ht
    refine (zextL_sound w t).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, ht, hx, hy, BitVec.setWidth_or, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, lo32, lo32]
  | and =>
    simp only [alu32W, evalAlu32, Option.getD_some]
    split
    · rename_i h
      refine (andL_sound w _ _).weaken fun r hr => ?_
      have hc : y.constWord = b.toBitVec := by rw [← hy, eval_of_terms_nil w h]
      rw [hr, eval_const, hx, hc, ← BitVec.and_assoc, zext_eq, BitVec.setWidth_and,
        UInt32.toBitVec_toUInt64, UInt32.toBitVec_and, lo32, lo32]
    · apply (andL_sound w x y).step; intro t ht
      refine (zextL_sound w t).weaken fun r hr => ?_
      rw [hr, ht, hx, hy, BitVec.setWidth_and, UInt32.toBitVec_toUInt64, UInt32.toBitVec_and,
        lo32, lo32]
  | xor =>
    refine (zextL_sound w _).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, eval_xor, hx, hy, BitVec.setWidth_xor, UInt32.toBitVec_toUInt64, UInt32.toBitVec_xor,
      lo32, lo32]
  | lsh =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (by simpa [alu32Lowered] using hs)
    have hb := hbk c hc
    subst hb
    have hsh : sh32 bk = (b.toUInt32 &&& 31).toNat := by simp [sh32, hc]
    apply (shiftW_sound w _ (sll_linear _) x).step; intro u hu
    refine (zextL_sound w u).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, hu, hsh, eval_sll' (Nat.lt_trans (and31_lt _) (by decide)), hx, setWidth_shl32,
      UInt32.toBitVec_toUInt64, shl32_val, lo32]
  | rsh =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (by simpa [alu32Lowered] using hs)
    have hb := hbk c hc
    subst hb
    have hsh : sh32 bk = (b.toUInt32 &&& 31).toNat := by simp [sh32, hc]
    apply (zextL_sound w x).step; intro v hv
    refine (shiftW_sound w _ (srl_linear _) v).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, hv, hsh, eval_srl' (Nat.lt_trans (and31_lt _) (by decide)), hx,
      ← BitVec.setWidth_ushiftRight (by decide), UInt32.toBitVec_toUInt64, shr32_val, lo32]
  | neg =>
    apply (sub64_sound w _ x).step; intro t ht
    refine (zextL_sound w t).weaken fun r hr => ?_
    simp only [evalAlu32, Option.getD_some]
    rw [hr, ht, eval_zero, hx, setWidth_sub32, UInt32.toBitVec_toUInt64, UInt32.toBitVec_sub, lo32]
    rfl
  | mov =>
    simp only [alu32W, evalAlu32]
    split
    · refine (sextL_sound w y).weaken fun r hr => ?_
      rw [Option.getD_some, hr, hy, sext32_val, lo32]
    · refine (zextL_sound w y).weaken fun r hr => ?_
      rw [Option.getD_some, hr, hy, UInt32.toBitVec_toUInt64, lo32]
  | sdiv | smod | uhmul | shmul | hor64 | arsh => simp [alu32Lowered] at hs

end SolanaLift.Path
