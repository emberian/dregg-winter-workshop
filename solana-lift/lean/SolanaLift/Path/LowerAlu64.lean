import SolanaLift.Path.LowerBytes

/-!
# 64-bit ALU operations as word circuits

`alu64W ver imm op x y bk` lowers `evalAlu64 ver op imm a b` for operand forms `x`, `y` holding
`a`, `b`; `bk` is `b` when the second operand is a constant (`constOf`). `alu64W_sound` states
the result for every witness satisfying the emitted rows, when `alu64Lowered op bk`.

| op            | cost                                     |
|---------------|------------------------------------------|
| `add`, `sub`, `neg` | 1 carry word, 1 AND row            |
| `mul`         | 2 words, 1 multiplication row            |
| `uhmul`       | the same, the high word (+1 AND row for an immediate) |
| `div`, `mod`  | `divModW` on one limb (advice quotient and remainder, `q d + r = n`, `r < d`, a zero divisor gives `0` as `getD 0` does) |
| `and`, `or`   | 1 word, 1 AND row                        |
| `xor`, `mov`  | nothing                                  |
| `lsh`, `rsh` by a constant | nothing on a bare-word form, else 1 word and 1 row |
| `hor64`       | 1 word, 1 AND row                        |

Not lowered: `lsh`, `rsh` by a register; `arsh`; `sdiv`, `smod`, `shmul`.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-- The value of a constant operand. -/
def constOf : E → Option UInt64
  | .k c => some c
  | _ => none

theorem constOf_eval {ρ : Env} {e : E} {c : UInt64} (h : constOf e = some c) : e.eval ρ = c := by
  cases e <;> simp [constOf] at h
  subst h; rfl

/-! ## One-limb division -/

theorem single_of_length {l : List SlabLin} (h : l.length = 1) : l = [l.headD SlabLin.zero] := by
  match l, h with
  | [x], _ => rfl

theorem linsVal_single (w : Nat → BitVec 64) (l : SlabLin) : linsVal w [l] = (l.eval w).toNat := by
  simp [linsVal]

/-- Quotient and remainder of one word by one word. -/
def divMod1 (x d : SlabLin) : SlabM (SlabLin × SlabLin) := do
  let r ← divModW [x] [d]
  return (r.1.headD SlabLin.zero, r.2.headD SlabLin.zero)

theorem divMod1_noPub (x d : SlabLin) : NoPub (divMod1 x d) :=
  NoPub.bind (fun s => divModW_pubIoRev _ _ s) fun _ => NoPub.pure _

theorem divMod1_sound (w : Nat → BitVec 64) (x d : SlabLin) :
    SlabSound w (divMod1 x d) (fun r => r.1.eval w = x.eval w / d.eval w ∧
      r.2.eval w = if d.eval w = 0#64 then 0#64 else x.eval w % d.eval w) := by
  unfold divMod1
  apply (divModW_sound w [x] [d]).step; intro r ⟨h1, h2, hq, hr⟩
  apply SlabSound.pure
  rw [single_of_length h1, linsVal_single, linsVal_single, linsVal_single] at hq
  rw [single_of_length h2, linsVal_single, linsVal_single, linsVal_single] at hr
  refine ⟨BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_udiv]), ?_⟩
  by_cases hd : d.eval w = 0#64
  · rw [if_pos hd]
    apply BitVec.eq_of_toNat_eq
    rw [hr, if_pos (show (d.eval w).toNat = 0 by rw [hd]; rfl)]; rfl
  · rw [if_neg hd]
    apply BitVec.eq_of_toNat_eq
    rw [hr, if_neg (show ¬ (d.eval w).toNat = 0 from fun h => hd (BitVec.eq_of_toNat_eq h)),
      BitVec.toNat_umod]

/-! ## Value lemmas -/

theorem div_getD (a d : UInt64) : (if d == 0 then none else some (a / d)).getD 0 = a / d := by
  by_cases h : d = 0
  · subst h; simp
  · simp [h]

theorem mod_getD (a d : UInt64) :
    ((if d == 0 then none else some (a % d)).getD 0).toBitVec =
      if d.toBitVec = 0#64 then 0#64 else a.toBitVec % d.toBitVec := by
  by_cases h : d = 0
  · subst h; simp
  · have h' : d.toBitVec ≠ 0#64 := fun e => h (UInt64.eq_of_toBitVec_eq e)
    simp [h, h', UInt64.toBitVec_mod]

theorem zext32_val (b : UInt64) : (zext32 b).toBitVec = (b.toBitVec.setWidth 32).setWidth 64 := by
  rw [zext32, UInt64.toBitVec_and, ← zext_eq]; rfl

theorem and63_lt (c : UInt64) : (c &&& 63).toNat < 64 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shl_val (a c : UInt64) : (a <<< (c &&& 63)).toBitVec = a.toBitVec <<< (c &&& 63).toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  show a.toBitVec <<< ((c &&& 63).toNat % 64) = _
  rw [Nat.mod_eq_of_lt (and63_lt c)]

theorem shr_val (a c : UInt64) : (a >>> (c &&& 63)).toBitVec = a.toBitVec >>> (c &&& 63).toNat := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  show a.toBitVec >>> ((c &&& 63).toNat % 64) = _
  rw [Nat.mod_eq_of_lt (and63_lt c)]

theorem zext_shl32 (B : BitVec 64) : (B.setWidth 32).setWidth 64 <<< 32 = B <<< 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h]
  · simp [h, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

theorem hor64_val (a b : UInt64) :
    (a ||| (zext32 b <<< 32)).toBitVec = a.toBitVec ||| (b.toBitVec <<< 32) := by
  have h32 : ((32 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 32 := by decide
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', zext32_val, h32,
    zext_shl32]

theorem uhmul_val (a d : UInt64) :
    (UInt64.ofNat (a.toNat * d.toNat / 2 ^ 64)).toBitVec.toNat = a.toNat * d.toNat / 2 ^ 64 := by
  rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have ha := a.toNat_lt
  have hd := d.toNat_lt
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hd)

/-! ## The lowering -/

/-- `y`, zero-extended from its low half when `c`: the divisor of `div`/`mod` by an immediate
from version 2, the multiplier of `uhmul` by an immediate. -/
def zextIf (c : Bool) (y : SlabLin) : SlabM SlabLin :=
  if c then zextL y else pure y

theorem zextIf_noPub (c : Bool) (y : SlabLin) : NoPub (zextIf c y) := by
  unfold zextIf; split
  · exact zextL_noPub y
  · exact NoPub.pure _

theorem zextIf_sound (w : Nat → BitVec 64) (c : Bool) (y : SlabLin) (b : UInt64)
    (hy : y.eval w = b.toBitVec) :
    SlabSound w (zextIf c y) (fun r => r.eval w = (if c then zext32 b else b).toBitVec) := by
  unfold zextIf
  cases c
  · exact SlabSound.pure w _ (by rw [hy]; rfl)
  · exact (zextL_sound w y).weaken fun r hr => by
      rw [hr, hy]
      show _ = (zext32 b).toBitVec
      rw [zext32_val]

def alu64W (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin) (bk : Option UInt64) :
    SlabM SlabLin :=
  match op with
  | .add => add64 x y
  | .sub => if imm && ver.swapSubImm then sub64 y x else sub64 x y
  | .mul => do let p ← mulL x y; return p.1
  | .div => do let d ← zextIf (imm && ver.enablePqr) y; let r ← divMod1 x d; return r.1
  | .mod => do let d ← zextIf (imm && ver.enablePqr) y; let r ← divMod1 x d; return r.2
  | .or => orL x y
  | .and => andL x y
  | .xor => pure (x.xor y)
  | .lsh => shiftW (.sll (UInt8.ofNat ((bk.getD 0) &&& 63).toNat)) x
  | .rsh => shiftW (.srl (UInt8.ofNat ((bk.getD 0) &&& 63).toNat)) x
  | .neg => sub64 SlabLin.zero x
  | .mov => pure y
  | .uhmul => do
    let d ← zextIf imm y
    let p ← mulL x d
    return p.2
  | .hor64 => do let u ← shiftW (.sll 32) y; orL x u
  | _ => pure SlabLin.zero

/-- The operations `alu64W` lowers, given the second operand's constant. -/
def alu64Lowered (op : AluOp) (bk : Option UInt64) : Bool :=
  match op with
  | .lsh | .rsh => bk.isSome
  | .sdiv | .smod | .shmul | .arsh => false
  | _ => true

theorem alu64W_noPub (ver : Version) (imm : Bool) (op : AluOp) (x y : SlabLin)
    (bk : Option UInt64) : NoPub (alu64W ver imm op x y bk) := by
  cases op <;> simp only [alu64W]
  · exact add64_noPub _ _
  · split
    · exact sub64_noPub _ _
    · exact sub64_noPub _ _
  · exact NoPub.bind (mulL_noPub _ _) fun _ => NoPub.pure _
  · exact NoPub.bind (zextIf_noPub _ _) fun _ =>
      NoPub.bind (divMod1_noPub _ _) fun _ => NoPub.pure _
  · exact orL_noPub _ _
  · exact andL_noPub _ _
  · exact shiftW_noPub _ _
  · exact shiftW_noPub _ _
  · exact sub64_noPub _ _
  · exact NoPub.bind (zextIf_noPub _ _) fun _ =>
      NoPub.bind (divMod1_noPub _ _) fun _ => NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.bind (zextIf_noPub _ _) fun _ => NoPub.bind (mulL_noPub _ _) fun _ => NoPub.pure _
  · exact NoPub.pure _
  · exact NoPub.bind (shiftW_noPub _ _) fun _ => orL_noPub _ _

theorem alu64W_sound (w : Nat → BitVec 64) (ver : Version) (imm : Bool) (op : AluOp)
    (x y : SlabLin) (a b : UInt64) (bk : Option UInt64) (hx : x.eval w = a.toBitVec)
    (hy : y.eval w = b.toBitVec) (hbk : ∀ c, bk = some c → b = c)
    (hs : alu64Lowered op bk = true) :
    SlabSound w (alu64W ver imm op x y bk)
      (fun r => r.eval w = ((evalAlu64 ver op imm a b).getD 0).toBitVec) := by
  cases op with
  | add => exact (add64_sound w x y).weaken fun r h => by rw [h, hx, hy]; rfl
  | sub =>
    simp only [alu64W, evalAlu64]
    split
    · rename_i h
      exact (sub64_sound w y x).weaken fun r hr => by rw [hr, hx, hy]; rfl
    · rename_i h
      exact (sub64_sound w x y).weaken fun r hr => by rw [hr, hx, hy]; rfl
  | mul =>
    apply (mulL_sound w x y).step; intro p ⟨hp, _⟩
    exact SlabSound.pure w _ (by rw [hp, hx, hy]; rfl)
  | div =>
    apply (zextIf_sound w _ y b hy).step; intro d hd
    apply (divMod1_sound w x d).step; intro r ⟨hq, _⟩
    apply SlabSound.pure
    simp only [evalAlu64]
    rw [div_getD, UInt64.toBitVec_div, hq, hx, hd]
  | mod =>
    apply (zextIf_sound w _ y b hy).step; intro d hd
    apply (divMod1_sound w x d).step; intro r ⟨_, hr⟩
    apply SlabSound.pure
    simp only [evalAlu64]
    rw [mod_getD, hr, hx, hd]
  | or => exact (orL_sound w x y).weaken fun r h => by rw [h, hx, hy]; rfl
  | and => exact (andL_sound w x y).weaken fun r h => by rw [h, hx, hy]; rfl
  | xor => exact SlabSound.pure w _ (by rw [eval_xor, hx, hy]; rfl)
  | lsh =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (by simpa [alu64Lowered] using hs)
    have hb := hbk c hc
    subst hb
    refine (shiftW_sound w _ (sll_linear _) x).weaken fun r h => ?_
    simp only [hc, Option.getD_some] at h
    simp only [evalAlu64, Option.getD_some]
    rw [h, eval_sll' (and63_lt _), hx, shl_val]
  | rsh =>
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (by simpa [alu64Lowered] using hs)
    have hb := hbk c hc
    subst hb
    refine (shiftW_sound w _ (srl_linear _) x).weaken fun r h => ?_
    simp only [hc, Option.getD_some] at h
    simp only [evalAlu64, Option.getD_some]
    rw [h, eval_srl' (and63_lt _), hx, shr_val]
  | neg => exact (sub64_sound w _ x).weaken fun r h => by rw [h, hx, eval_zero]; rfl
  | mov => exact SlabSound.pure w _ hy
  | uhmul =>
    apply (zextIf_sound w imm y b hy).step; intro d hd
    apply (mulL_sound w x d).step; intro p ⟨_, hp⟩
    apply SlabSound.pure
    apply BitVec.eq_of_toNat_eq
    simp only [evalAlu64, Option.getD_some]
    rw [uhmul_val, hp, hx, hd]
    rfl
  | hor64 =>
    apply (shiftW_sound w _ (sll_linear 32) y).step; intro u hu
    refine (orL_sound w x u).weaken fun r h => ?_
    simp only [evalAlu64, Option.getD_some]
    rw [h, hu, hx, hy, hor64_val, eval_sll _ _ (by decide)]
    rfl
  | sdiv | smod | shmul | arsh => simp [alu64Lowered] at hs

end SolanaLift.Path
