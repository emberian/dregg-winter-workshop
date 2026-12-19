-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Sym

/-!
# Words as naturals

The lifter keeps literals as naturals read modulo `W = 2^256`, so that the kernel folds them
with its native arithmetic. This file states that each fold is Jaune's word operation:
`Bytes.toU256_eq` for a `PUSH` operand, `Op2.nat_eq` and `Op1.nat_eq` for the folded
operations, and `mk_eval` for every rewrite `mk` makes.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

theorem W_eq : W = 2 ^ 256 := rfl

theorem lit_toNat (n : Nat) : (Nat.toU256 n).toNat = n % W := by
  rw [U256.toNat_toU256]; rfl

@[simp] theorem toU256_zero_toNat : (Nat.toU256 0).toNat = 0 := by rw [lit_toNat]; rfl

/-- A call data word at a literal offset (`arg (.lit 0) o`) reads the call data from `o`. -/
@[simp] theorem eval_arg_zero (env : Env) (o : Nat) :
    (Expr.arg (.lit 0) o).eval env = Bytes.toU256 (env.ctx.calldata.sliceD o 32 0) := by
  simp only [Expr.eval, lit_toNat, Nat.zero_mod, Nat.zero_add]

/-- Call data bytes at a literal offset (`cd (.lit 0) o l`). -/
@[simp] theorem bytes_cd_zero (env : Env) (o l : Nat) (ws : Data) :
    (Data.cd (.lit 0) o l ws).bytes env = env.ctx.calldata.sliceD o l 0 ++ ws.bytes env := by
  simp only [Data.bytes, Expr.eval, lit_toNat, Nat.zero_mod, Nat.zero_add]

/-- The base and displacement a stack word names (`offBase`, `offDisp`) address the word's offset. -/
theorem offBase_toNat (env : Env) (x : Expr) :
    ((offBase x).eval env).toNat + offDisp x = (x.eval env).toNat := by
  cases x <;> simp [offBase, offDisp, Expr.eval, lit_toNat]

theorem toU256_mod (n : Nat) : Nat.toU256 (n % W) = Nat.toU256 n := by
  apply U256.toNat_inj
  rw [lit_toNat, lit_toNat, Nat.mod_mod]

theorem eq_toU256_toNat (x : U256) : x = Nat.toU256 x.toNat := (toU256_toNat x).symm

/-! ## `PUSH` operands -/

theorem limbs (a b c d : UInt64) :
    U256.toNat ((a, b), (c, d)) = a.toNat * 2 ^ 192 + b.toNat * 2 ^ 128 + c.toNat * 2 ^ 64 + d.toNat := by
  have hb := UInt64.toNat_lt b
  have hd := UInt64.toNat_lt d
  have hu : ∀ x y : UInt64, U128.toNat (x, y) = x.toNat * 2 ^ 64 + y.toNat := by
    intro x y
    have hy := UInt64.toNat_lt y
    change (x.toNat <<< 64) ||| y.toNat = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  change (U128.toNat (a, b) <<< 128) ||| U128.toNat (c, d) = _
  rw [hu, hu]
  have hcd : c.toNat * 2 ^ 64 + d.toNat < 2 ^ 128 := by
    have := UInt64.toNat_lt c; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt hcd, Nat.shiftLeft_eq]
  omega

private theorem shl8_or (x y : UInt64) (hy : y.toNat < 256) :
    ((x <<< 8) ||| y).toNat = x.toNat % 2 ^ 56 * 256 + y.toNat := by
  have hx := UInt64.toNat_lt x
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have e : x.toNat <<< ((8 : UInt64).toNat % 64) % 2 ^ 64 = (x.toNat % 2 ^ 56) <<< 8 := by
    have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
    rw [h8, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (show y.toNat < 2 ^ 8 by omega), Nat.shiftLeft_eq]

private theorem shr56 (z : UInt64) : (z >>> 56).toNat = z.toNat / 2 ^ 56 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem shl8_or_shr (x z : UInt64) :
    ((x <<< 8) ||| (z >>> 56)).toNat = x.toNat % 2 ^ 56 * 256 + z.toNat / 2 ^ 56 := by
  have hz := UInt64.toNat_lt z
  rw [shl8_or x _ (by rw [shr56]; omega), shr56]

private theorem mod_step (V y p t M : Nat) :
    ((V * 256 + y) % M * p + t) % M = (V * (p * 256) + (y * p + t)) % M := by
  rw [Nat.add_mod (_ * p), Nat.mul_mod (_ % _) p, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  congr 1
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 p, Nat.add_assoc]

private theorem go_toNat (bs : Bytes) : ∀ (a b c d : UInt64),
    (Bytes.toU256.go a b c d bs).toNat =
      ((a.toNat * 2 ^ 192 + b.toNat * 2 ^ 128 + c.toNat * 2 ^ 64 + d.toNat) * 256 ^ bs.length +
        Bytes.toNat bs) % 2 ^ 256 := by
  induction bs with
  | nil =>
    intro a b c d
    have := UInt64.toNat_lt a; have := UInt64.toNat_lt b
    have := UInt64.toNat_lt c; have := UInt64.toNat_lt d
    simp only [Bytes.toU256.go, limbs, List.length_nil, Nat.pow_zero, Nat.mul_one]
    show _ = (_ + Bytes.toNat.go 0 []) % _
    simp only [Bytes.toNat.go, Nat.add_zero]
    omega
  | cons x xs ih =>
    intro a b c d
    simp only [Bytes.toU256.go]
    rw [ih, shl8_or_shr, shl8_or_shr, shl8_or_shr,
      shl8_or d x.toUInt64 (by rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt x), UInt8.toNat_toUInt64,
      Bytes.toNat_cons, List.length_cons, Nat.pow_succ]
    have := UInt64.toNat_lt a; have := UInt64.toNat_lt b
    have := UInt64.toNat_lt c; have := UInt64.toNat_lt d
    have hy := UInt8.toNat_lt x
    rw [show (256 : Nat) ^ (xs.length + 1) = 256 ^ xs.length * 256 from Nat.pow_succ _ _]
    generalize 256 ^ xs.length = p
    generalize Bytes.toNat xs = t
    generalize a.toNat = a at *
    generalize b.toNat = b at *
    generalize c.toNat = c at *
    generalize d.toNat = d at *
    generalize x.toNat = y at *
    have key : (a % 2 ^ 56 * 256 + b / 2 ^ 56) * 2 ^ 192 + (b % 2 ^ 56 * 256 + c / 2 ^ 56) * 2 ^ 128 +
        (c % 2 ^ 56 * 256 + d / 2 ^ 56) * 2 ^ 64 + (d % 2 ^ 56 * 256 + y) =
        ((a * 2 ^ 192 + b * 2 ^ 128 + c * 2 ^ 64 + d) * 256 + y) % 2 ^ 256 +
          0 * 2 ^ 256 := by omega
    rw [key, Nat.zero_mul, Nat.add_zero]
    exact mod_step (a * 2 ^ 192 + b * 2 ^ 128 + c * 2 ^ 64 + d) y p t (2 ^ 256)

theorem Bytes.toU256_toNat (bs : Bytes) (h : bs.length ≤ 32) :
    (Bytes.toU256 bs).toNat = Bytes.toNat bs := by
  have e := go_toNat bs 0 0 0 0
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at e
  rw [show Bytes.toU256 bs = Bytes.toU256.go 0 0 0 0 bs from rfl, e]
  apply Nat.mod_eq_of_lt
  have := Bytes.toNat_lt_of_length_le h
  exact Nat.lt_of_lt_of_le this (by decide)

/-- A `PUSH` operand is the natural its bytes spell. -/
theorem Bytes.toU256_eq (bs : Bytes) (h : bs.length ≤ 32) :
    Bytes.toU256 bs = Nat.toU256 (Bytes.toNat bs) := by
  rw [eq_toU256_toNat (Bytes.toU256 bs), Bytes.toU256_toNat bs h]

/-! ## Folded operations -/

theorem U256.div_zero (x : U256) : x / 0 = 0 := by
  show (U256.divMod x 0).fst = 0
  rw [U256.divMod, ite_eq_left rfl]

theorem Op1.nat_eq {o : Op1} {f : Nat → Nat} (h : o.nat? = some f) (ctx : CallContext) (a : Nat) :
    Nat.toU256 (f a) = o.fn ctx (Nat.toU256 a) := by
  cases o <;> simp only [Op1.nat?, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · show Nat.toU256 (if a % W = 0 then 1 else 0) = U256.eqCheck (Nat.toU256 a) 0
    unfold U256.eqCheck
    by_cases h : a % W = 0
    · rw [if_pos h, if_pos]; rfl
      apply U256.toNat_inj; rw [lit_toNat, h]; rfl
    · rw [if_neg h, if_neg]; rfl
      intro e; apply h; rw [← lit_toNat, e]; rfl
  · apply U256.toNat_inj
    show (Nat.toU256 (W - 1 - a % W)).toNat = (~~~ Nat.toU256 a).toNat
    rw [U256.toNat_complement, lit_toNat, lit_toNat]
    have := Nat.mod_lt a (show 0 < W by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl

theorem Op2.nat_eq {o : Op2} {f : Nat → Nat → Nat} (h : o.nat? = some f) (a b : Nat) :
    Nat.toU256 (f a b) = o.fn (Nat.toU256 a) (Nat.toU256 b) := by
  have hW : 0 < W := by decide
  have ha := Nat.mod_lt a hW
  have hb := Nat.mod_lt b hW
  cases o <;> simp only [Op2.nat?, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · apply U256.toNat_inj
    show _ = (Nat.toU256 a + Nat.toU256 b).toNat
    rw [U256.toNat_add, lit_toNat, lit_toNat, lit_toNat, Nat.mod_mod]
    show _ = (a % W + b % W) % W
    rw [← Nat.add_mod]
  · apply U256.toNat_inj
    show _ = (Nat.toU256 a - Nat.toU256 b).toNat
    rw [U256.toNat_sub, lit_toNat, lit_toNat, lit_toNat, Nat.mod_mod]
    rfl
  · apply U256.toNat_inj
    show _ = (Nat.toU256 a * Nat.toU256 b).toNat
    rw [U256.toNat_mul, lit_toNat, lit_toNat, lit_toNat, Nat.mod_mod]
    show _ = (a % W * (b % W)) % W
    rw [← Nat.mul_mod]
  · show Nat.toU256 (if b % W = 0 then 0 else a % W / (b % W)) = Nat.toU256 a / Nat.toU256 b
    by_cases hz : b % W = 0
    · rw [if_pos hz, show Nat.toU256 b = 0 by
        apply U256.toNat_inj; rw [lit_toNat, hz]; rfl, U256.div_zero]
      rfl
    · rw [if_neg hz]
      apply U256.toNat_inj
      have nz : Nat.toU256 b ≠ 0 := by
        intro e; apply hz; rw [← lit_toNat, e]; rfl
      rw [U256.toNat_div nz, lit_toNat, lit_toNat, lit_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  · show Nat.toU256 (_root_.Nat.powMod (a % W) (b % W) W) = U256.exp (Nat.toU256 a) (Nat.toU256 b)
    rw [U256.exp_eq, lit_toNat, lit_toNat, _root_.Nat.powMod_def]
    rfl
  · show Nat.toU256 (if a % W < b % W then 1 else 0) = U256.ltCheck (Nat.toU256 a) (Nat.toU256 b)
    unfold U256.ltCheck
    have e : (Nat.toU256 a < Nat.toU256 b) ↔ a % W < b % W := by
      rw [U256.lt_iff_toNat_lt_toNat, lit_toNat, lit_toNat]
    by_cases hl : a % W < b % W
    · rw [if_pos hl, if_pos (e.mpr hl)]; rfl
    · rw [if_neg hl, if_neg (fun h => hl (e.mp h))]; rfl
  · show Nat.toU256 (if b % W < a % W then 1 else 0) = U256.gtCheck (Nat.toU256 a) (Nat.toU256 b)
    unfold U256.gtCheck
    have e : (Nat.toU256 a > Nat.toU256 b) ↔ b % W < a % W := by
      show Nat.toU256 b < Nat.toU256 a ↔ _
      rw [U256.lt_iff_toNat_lt_toNat, lit_toNat, lit_toNat]
    by_cases hl : b % W < a % W
    · rw [if_pos hl, if_pos (e.mpr hl)]; rfl
    · rw [if_neg hl, if_neg (fun h => hl (e.mp h))]; rfl
  · show Nat.toU256 (if a % W = b % W then 1 else 0) = U256.eqCheck (Nat.toU256 a) (Nat.toU256 b)
    unfold U256.eqCheck
    have e : (Nat.toU256 a = Nat.toU256 b) ↔ a % W = b % W := by
      constructor
      · intro h; rw [← lit_toNat, ← lit_toNat, h]
      · intro h; apply U256.toNat_inj; rw [lit_toNat, lit_toNat, h]
    by_cases hl : a % W = b % W
    · rw [if_pos hl, if_pos (e.mpr hl)]; rfl
    · rw [if_neg hl, if_neg (fun h => hl (e.mp h))]; rfl
  · apply U256.toNat_inj
    show _ = (U256.and (Nat.toU256 a) (Nat.toU256 b)).toNat
    rw [U256.toNat_and, lit_toNat, lit_toNat, lit_toNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)
  · apply U256.toNat_inj
    show _ = (U256.or (Nat.toU256 a) (Nat.toU256 b)).toNat
    rw [U256.toNat_or, lit_toNat, lit_toNat, lit_toNat]
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)
  · apply U256.toNat_inj
    show _ = (U256.xor (Nat.toU256 a) (Nat.toU256 b)).toNat
    rw [U256.toNat_xor, lit_toNat, lit_toNat, lit_toNat]
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)
  · apply U256.toNat_inj
    show _ = (Nat.toU256 b >>> (Nat.toU256 a).toNat).toNat
    rw [U256.toNat_shiftRight, lit_toNat, lit_toNat, lit_toNat]
    show ((b % W) >>> (a % W)) % W = _
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hb)

/-! ## What `mk` may assume about the call -/

/-- The facts of a `Cfg` hold of a call context. -/
structure Cfg.Holds (cfg : Cfg) (ctx : CallContext) : Prop where
  features : ∀ f ∈ cfg.features, f.get ctx.block.rules.opcodes = true
  selector : ∀ v, cfg.selector = some v →
    Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 v
  cdsize : ∀ v, cfg.cdsize = some v → Nat.toU256 ctx.calldata.length = Nat.toU256 v
  /-- The code table has the code's bytes (`Code.bytes_ofBytes`). -/
  code : ∀ c, cfg.code = some c → c.Bytes ctx.code := by intro _ h; cases h

/-- An instruction whose extension the configuration does not miss is defined at the fork. -/
theorem Cfg.avail {cfg : Cfg} {ctx : CallContext} (h : cfg.Holds ctx) {x : Option Feature}
    (hm : cfg.missing x = none) : Feature.avail x ctx.block.rules.opcodes = true := by
  cases x with
  | none => rfl
  | some f =>
    simp only [Cfg.missing] at hm
    split at hm
    · rename_i hf
      exact h.features f hf
    · cases hm

theorem shr224_eq_div (x : U256) : x / Nat.toU256 (2 ^ 224) = x >>> 224 := by
  apply U256.toNat_inj
  have nz : Nat.toU256 (2 ^ 224) ≠ 0 := by
    intro e
    have := congrArg U256.toNat e
    rw [lit_toNat] at this
    exact absurd this (by decide)
  rw [U256.toNat_div nz, U256.toNat_shiftRight, lit_toNat, Nat.shiftRight_eq_div_pow]
  rfl

theorem mk_eval {cfg : Cfg} {env : Env} (h : cfg.Holds env.ctx) (e : Expr) :
    (mk cfg e).eval env = e.eval env := by
  unfold mk
  split
  · rename_i o a
    split
    · rename_i f hf
      exact Op1.nat_eq hf env.ctx a
    · rfl
  · rename_i d
    split
    · rename_i v hv
      split
      · rename_i hd
        subst hd
        show Nat.toU256 v = (Expr.arg (.lit 0) 0).eval env / Nat.toU256 (2 ^ 224)
        rw [eval_arg_zero, shr224_eq_div, h.selector v hv]
      · rfl
    · rfl
  · rename_i n
    split
    · rename_i v hv
      split
      · rename_i hn
        subst hn
        show Nat.toU256 v = (Expr.arg (.lit 0) 0).eval env >>> (Nat.toU256 224).toNat
        rw [eval_arg_zero, lit_toNat, show 224 % W = 224 from rfl, h.selector v hv]
      · rfl
    · rfl
  · split
    · rename_i o a b _ f hf
      exact Op2.nat_eq hf a b
    · rfl
  · split
    · rename_i v hv
      exact (h.cdsize v hv).symm
    · rfl
  · rfl

/-! ## The size of an exponent -/

theorem U256.toNat_eq_zero {x : U256} : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro h; apply U256.toNat_inj; rw [h]; rfl
  · intro h; rw [h]; rfl

theorem byteLen_go_le : ∀ (k v : Nat), byteLen.go k v ≤ k
  | 0, _ => Nat.le_refl _
  | k + 1, v => by
    simp only [byteLen.go]
    split
    · omega
    · have := byteLen_go_le k (v / 256); omega

theorem leadingZeroBytes_eq : ∀ (k : Nat) (x : U256), x.toNat < 256 ^ k →
    U256.leadingZeroBytesWithin x k = k - byteLen.go k x.toNat
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    simp only [U256.leadingZeroBytesWithin, byteLen.go]
    by_cases h0 : x = 0
    · rw [if_pos h0, if_pos (U256.toNat_eq_zero.mpr h0)]; rfl
    · rw [if_neg h0, if_neg (fun h => h0 (U256.toNat_eq_zero.mp h))]
      have hs : (x >>> 8).toNat = x.toNat / 256 := by
        rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hlt : (x >>> 8).toNat < 256 ^ k := by
        rw [hs, Nat.pow_succ] at *
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
      rw [leadingZeroBytes_eq k (x >>> 8) hlt, hs]
      have := byteLen_go_le k (x.toNat / 256)
      omega

/-- `EXP` pays for `byteLen` of its exponent. -/
theorem significantByteCount_eq (x : U256) : x.significantByteCount = byteLen x.toNat := by
  unfold U256.significantByteCount byteLen
  rw [leadingZeroBytes_eq 32 x (by have := U256.toNat_lt x; exact this)]
  have := byteLen_go_le 32 x.toNat
  omega

theorem significantByteCount_lit (n : Nat) :
    (Nat.toU256 n).significantByteCount = byteLen (n % W) := by
  rw [significantByteCount_eq, lit_toNat]

/-- A word below `256 ^ n` and, for `n > 0`, not below `256 ^ (n - 1)` has `n` bytes. -/
theorem byteLen_go_of_bounds : ∀ (n k v : Nat), n ≤ k → v < 256 ^ n → (n = 0 ∨ 256 ^ (n - 1) ≤ v) →
    byteLen.go k v = n
  | 0, k, v, _, hv, _ => by
    have : v = 0 := by simpa using hv
    subst this
    cases k <;> rfl
  | n + 1, k, v, hk, hv, hlo => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hlo' : 256 ^ n ≤ v := by simpa using hlo
    have hpos : 0 < 256 ^ n := Nat.pow_pos (by decide)
    simp only [byteLen.go]
    rw [if_neg (by omega)]
    congr 1
    refine byteLen_go_of_bounds n k (v / 256) (by omega) ?_ ?_
    · rw [Nat.pow_succ] at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
    · cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        refine Or.inr ?_
        rw [Nat.le_div_iff_mul_le (by decide)]
        simpa [Nat.pow_succ] using hlo'

theorem byteLen_go_succ (k v : Nat) :
    byteLen.go (k + 1) v = (if v = 0 then 0 else 1) + byteLen.go k (v / 256) := by
  simp only [byteLen.go]
  split
  · rename_i h; subst h
    cases k <;> simp [byteLen.go]
  · omega

theorem iszero2_toNat (env : Env) (y : Expr) :
    ((Expr.op1 .iszero (.op1 .iszero y)).eval env).toNat = if (y.eval env).toNat = 0 then 0 else 1 := by
  have e : ∀ a : U256, (a.eqCheck 0).toNat = if a.toNat = 0 then 1 else 0 := by
    intro a
    unfold U256.eqCheck
    by_cases h : a = 0
    · rw [if_pos h, if_pos (U256.toNat_eq_zero.mpr h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (U256.toNat_eq_zero.mp h'))]; rfl
  show ((((y.eval env).eqCheck 0)).eqCheck 0).toNat = _
  rw [e, e]
  split <;> simp_all

/-- `byteLenE k y` is `byteLen.go k` of `y`'s value. -/
theorem byteLenE_eval (env : Env) : ∀ (k : Nat) (y : Expr), k ≤ 32 →
    ((byteLenE k y).eval env).toNat = byteLen.go k (y.eval env).toNat
  | 0, _, _ => by simp [byteLenE, Expr.eval, lit_toNat, byteLen.go]
  | k + 1, y, hk => by
    have ih := byteLenE_eval env k (.op2 .shr (.lit 8) y) (by omega)
    have hs : ((Expr.op2 .shr (.lit 8) y).eval env).toNat = (y.eval env).toNat / 256 := by
      show ((y.eval env) >>> (Nat.toU256 8).toNat).toNat = _
      rw [U256.toNat_shiftRight, lit_toNat, Nat.shiftRight_eq_div_pow]; rfl
    rw [hs] at ih
    show ((Expr.op1 .iszero (.op1 .iszero y)).eval env +
      (byteLenE k (.op2 .shr (.lit 8) y)).eval env).toNat = _
    rw [U256.toNat_add, iszero2_toNat, ih, byteLen_go_succ]
    have := byteLen_go_le k ((y.eval env).toNat / 256)
    apply Nat.mod_eq_of_lt
    have : (32 : Nat) + 1 < W := by decide
    split <;> omega

/-- The word `byteLenE 32 x` is the number of significant bytes of `x`: what `EXP` pays for. -/
theorem byteLenE_eval32 (env : Env) (x : Expr) :
    ((byteLenE 32 x).eval env).toNat = byteLen (x.eval env).toNat :=
  byteLenE_eval env 32 x (Nat.le_refl _)

end Dreggference.Evm.Sym
