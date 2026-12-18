-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymMatch
import Dreggference.Evm.LowerArith
import Dreggference.Evm.LowerBits

/-!
# Bytes of words as wiring, and `EXP` of a power of two

A word read from memory the lifter composed of byte ranges (`Expr.word d`, `MLOAD` over pieces
written by different instructions) is the big-endian number its bytes spell. A piece `l` bytes
long that starts `s` bytes into a word `x` and is followed by `m` more bytes of the word is
`((x << 8 s) >> 8 (32 - l)) << 8 m`: three shifts by literal amounts, which are wiring
(`shlK`, `shrK`), no rows. `pieceW_sound` states it against Jaune's bytes of the word
(`U256.toBytes`, `List.sliceD`) through `Bytes.toNat` (`toNat_sliceD`).

`EXP` of a power of two by an operand, `(2^k)^y`, is `1 << k y` when `k y < 256` and `0`
otherwise (`exp_pow2`): a comparison, a multiplication by the literal `k`, a variable shift and a
select (`expPow2L`), instead of a square and multiply over the exponent's bits.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Big-endian naturals of byte strings -/

theorem toNat_app (xs ys : Bytes) :
    Bytes.toNat (xs ++ ys) = Bytes.toNat xs * 256 ^ ys.length + Bytes.toNat ys := by
  induction xs with
  | nil => simp [Bytes.toNat, Bytes.toNat.go]
  | cons b xs ih =>
    rw [List.cons_append, Bytes.toNat_cons, Bytes.toNat_cons, ih, List.length_append, Nat.pow_add]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem toNat_rep0 : ∀ k : Nat, Bytes.toNat (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, Bytes.toNat_cons, toNat_rep0 k]; simp

theorem toNat_take_drop (bs : Bytes) (l : Nat) (h : l ≤ bs.length) :
    Bytes.toNat (bs.take l) = Bytes.toNat bs / 256 ^ (bs.length - l) ∧
      Bytes.toNat (bs.drop l) = Bytes.toNat bs % 256 ^ (bs.length - l) := by
  have e := toNat_app (bs.take l) (bs.drop l)
  rw [List.take_append_drop, List.length_drop] at e
  have hlt := Bytes.toNat_lt (bs.drop l)
  rw [List.length_drop] at hlt
  have hp : 0 < 256 ^ (bs.length - l) := Nat.pow_pos (by decide)
  rw [e]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem sliceD_dropTake (xs : Bytes) (s l : Nat) :
    Jaune.List.sliceD xs s l 0 = ((xs ++ List.replicate (s + l) 0).drop s).take l := by
  rw [sliceD_eq_map]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD]
    by_cases hi : s + i < xs.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_append_left hi]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_append_right (by omega),
        List.getElem_replicate]

/-- **The natural a slice of bytes spells.** For bytes `xs` of length `n` spelling `X`, the `l`
bytes from `s` (zero past the end) spell `((X 256^s) mod 256^n) 256^l / 256^n`. -/
theorem toNat_sliceD (xs : Bytes) (s l : Nat) :
    Bytes.toNat (Jaune.List.sliceD xs s l 0) =
      (Bytes.toNat xs * 256 ^ s % 256 ^ xs.length) * 256 ^ l / 256 ^ xs.length := by
  rw [sliceD_dropTake]
  have hlen : (xs ++ List.replicate (s + l) 0).length = xs.length + s + l := by simp; omega
  have hys : Bytes.toNat (xs ++ List.replicate (s + l) 0) = Bytes.toNat xs * 256 ^ (s + l) := by
    rw [toNat_app, toNat_rep0, List.length_replicate, Nat.add_zero]
  have hd := (toNat_take_drop (xs ++ List.replicate (s + l) 0) s (by rw [hlen]; omega)).2
  have hdl : ((xs ++ List.replicate (s + l) 0).drop s).length = xs.length + l := by
    rw [List.length_drop, hlen]; omega
  have ht := (toNat_take_drop ((xs ++ List.replicate (s + l) 0).drop s) l (by rw [hdl]; omega)).1
  rw [ht, hd, hys, hdl, hlen, show xs.length + s + l - s = xs.length + l by omega,
    show xs.length + l - l = xs.length by omega, Nat.pow_add 256 s l, ← Nat.mul_assoc,
    Nat.pow_add 256 xs.length l, Nat.mul_mod_mul_right]

theorem toNat_toBytes (x : U256) : Bytes.toNat x.toBytes = x.toNat := by
  rw [← Bytes.toU256_toNat x.toBytes (by rw [U256.length_toBytes]), U256.toU256_toBytes]

theorem pow8 (k : Nat) : (2 : Nat) ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

/-! ## A piece of a word -/

/-- The `l` bytes of the word `xs` from byte `s`, followed by `m` more bytes: three shifts by
literal amounts. -/
def pieceW (xs : List SlabLin) (s l m : Nat) : SlabM (List SlabLin) :=
  if 32 ≤ s then pure (litLins 0) else do
    let a ← shlK (8 * s) xs
    let b ← shrK (8 * (32 - l)) a
    shlK (8 * m) b

@[simp] theorem pieceW_pubIoRev (xs : List SlabLin) (s l m : Nat) (st : SlabSt) :
    ((pieceW xs s l m).run st).2.pubIoRev = st.pubIoRev := by
  unfold pieceW; split <;> simp

theorem toNat_lit_small {n : Nat} (h : n < 2 ^ 256) : (Nat.toU256 n).toNat = n :=
  U256.toNat_toU256_of_lt h

/-- **A piece of a word as wiring.** The limbs hold the number the `l` bytes of `x` from byte `s`
spell, times `256^m`, when the piece and the bytes after it fit a word. -/
theorem pieceW_sound (w : Nat → BitVec 64) {xs : List SlabLin} {x : U256} (hx : Holds w xs x)
    (s l m : Nat) (hlm : l + m ≤ 32) :
    SlabSound w (pieceW xs s l m) (fun r =>
      Holds w r (Nat.toU256 (Bytes.toNat (Jaune.List.sliceD x.toBytes s l 0) * 256 ^ m))) := by
  have hX := U256.toNat_lt x
  have h32 : (2 : Nat) ^ 256 = 256 ^ 32 := by rw [← pow8]
  rw [toNat_sliceD, toNat_toBytes, U256.length_toBytes]
  unfold pieceW
  split
  · next hs =>
    refine SlabSound.pure w _ ⟨rfl, ?_⟩
    rw [linsVal_litLins]
    have : x.toNat * 256 ^ s % 256 ^ 32 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_trans (Nat.pow_dvd_pow 256 hs) (Nat.dvd_mul_left _ _)
    rw [this]; simp
  · next hs =>
    apply (shlK_sound w (8 * s) x xs hx).step; intro a ha
    apply (shrK_sound w (8 * (32 - l)) _ a ha).step; intro b hb
    refine (shlK_sound w (8 * m) _ b hb).weaken fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2]
    have e1 : (Nat.toU256 (8 * s)).toNat = 8 * s := toNat_lit_small (by omega)
    have e2 : (Nat.toU256 (8 * (32 - l))).toNat = 8 * (32 - l) := toNat_lit_small (by omega)
    have e3 : (Nat.toU256 (8 * m)).toNat = 8 * m := toNat_lit_small (by omega)
    rw [e1, e2, e3, U256.toNat_shiftLeft, U256.toNat_shiftRight, U256.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow8, pow8, pow8, h32]
    have hl : l ≤ 32 := by omega
    have hA : x.toNat * 256 ^ s % 256 ^ 32 < 256 ^ 32 := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hsplit : (256 : Nat) ^ 32 = 256 ^ (32 - l) * 256 ^ l := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : x.toNat * 256 ^ s % 256 ^ 32 * 256 ^ l / 256 ^ 32 =
        x.toNat * 256 ^ s % 256 ^ 32 / 256 ^ (32 - l) := by
      rw [hsplit, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
    rw [hdiv]
    have hB : x.toNat * 256 ^ s % 256 ^ 32 / 256 ^ (32 - l) < 256 ^ l := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← hsplit.trans (Nat.mul_comm _ _)]; exact hA
    have hlt : x.toNat * 256 ^ s % 256 ^ 32 / 256 ^ (32 - l) * 256 ^ m < 256 ^ 32 := by
      calc _ < 256 ^ l * 256 ^ m := Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos (by decide))
        _ = 256 ^ (l + m) := (Nat.pow_add _ _ _).symm
        _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) hlm
    rw [Nat.mod_eq_of_lt hlt, toNat_lit_small (h32 ▸ hlt)]

/-! ## `EXP` of a power of two -/

/-- The number of exponents `y` with `k y < 256`. -/
def expBound (k : Nat) : Nat := (256 + k - 1) / k

theorem expBound_spec {k : Nat} (hk : 1 ≤ k) (y : Nat) : y < expBound k ↔ k * y < 256 := by
  unfold expBound
  have hdm := Nat.div_add_mod (256 + k - 1) k
  have hml := Nat.mod_lt (256 + k - 1) (by omega : k > 0)
  generalize (256 + k - 1) / k = q at hdm ⊢
  generalize (256 + k - 1) % k = r at hdm hml
  constructor
  · intro hy
    have : k * y ≤ k * (q - 1) := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_sub, Nat.mul_one] at this
    omega
  · intro hy
    apply Nat.lt_of_not_le
    intro hq
    have : k * q ≤ k * y := Nat.mul_le_mul_left k hq
    omega

theorem exp_pow2 {k : Nat} (hk : 1 ≤ k) (hk' : k < 256) (y : U256) :
    (U256.exp (Nat.toU256 (2 ^ k)) y).toNat =
      if y.toNat < expBound k then 2 ^ (k * y.toNat) else 0 := by
  have h2k : (Nat.toU256 (2 ^ k)).toNat = 2 ^ k :=
    toNat_lit_small (Nat.pow_lt_pow_right (by decide) hk')
  rw [U256.exp_eq, h2k, ← Nat.pow_mul, toNat_lit_small (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  by_cases hy : y.toNat < expBound k
  · rw [if_pos hy, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) ((expBound_spec hk _).mp hy))]
  · rw [if_neg hy]
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.pow_dvd_pow
    exact Nat.le_of_not_lt fun h => hy ((expBound_spec hk _).mpr h)

/-- `(2^k)^y`: `1 << k y` when `y < expBound k`, else `0`. -/
def expPow2L (k : Nat) (ys : List SlabLin) : SlabM (List SlabLin) := do
  let t ← subW ys (litLins (expBound k))
  let a ← mulL ys (litLins k)
  let v ← shlL a (litLins 1)
  selectW t.2 v (litLins 0)

@[simp] theorem expPow2L_pubIoRev (k : Nat) (ys : List SlabLin) (st : SlabSt) :
    ((expPow2L k ys).run st).2.pubIoRev = st.pubIoRev := by
  simp [expPow2L, selectW]

theorem expPow2L_sound (w : Nat → BitVec 64) {k : Nat} (hk : 1 ≤ k) (hk' : k < 256)
    {ys : List SlabLin} {y : U256} (hy : Holds w ys y) :
    SlabSound w (expPow2L k ys) (fun r => Holds w r (U256.exp (Nat.toU256 (2 ^ k)) y)) := by
  unfold expPow2L
  apply (subW_sound w ys (litLins (expBound k)) (by rw [hy.1]; rfl)).step; intro t ⟨_, _, htc, htv⟩
  apply (mulL_sound w hy (⟨rfl, linsVal_litLins w k⟩ : Holds w (litLins k) (Nat.toU256 k))).step
  intro a ha
  apply (shlL_sound w _ _ a (litLins 1) ha ⟨rfl, linsVal_litLins w 1⟩).step; intro v hv
  refine (selectW_sound w t.2 v (litLins 0) _ 0 htc hv ⟨rfl, linsVal_litLins w 0⟩).weaken
    fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, exp_pow2 hk hk' y]
  have hT : expBound k < 2 ^ 256 := by
    have := Nat.div_le_self (256 + k - 1) k
    unfold expBound; omega
  rw [linsVal_litLins, toNat_lit_small hT, hy.2] at htv
  rw [carry_toNat htc] at htv
  by_cases hyb : y.toNat < expBound k
  · rw [if_pos hyb] at htv ⊢
    rw [if_pos htv]
    have hky := (expBound_spec hk _).mp hyb
    rw [U256.toNat_shiftLeft, U256.toNat_mul_mod, toNat_lit_small (by omega : k < 2 ^ 256),
      Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hky (by decide) :
        y.toNat * k < 2 ^ 256), toNat_lit_small (by decide : 1 < 2 ^ 256),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm y.toNat k,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hky)]
  · rw [if_neg hyb] at htv ⊢
    rw [if_neg (by omega)]
    rfl

/-! ## Literal operands that are powers of two

The lifter leaves constant subterms such as `shl(96, 1)` unevaluated. `constOf? d e` evaluates a
constant subterm of depth at most `d` (so it stays cheap on large shared graphs), and
`pow2K? n` reads a power of two `2^k`, `k < 256`. Division by a power of two is a right shift,
multiplication by one a left shift, both wiring; the remainder modulo `2^k` and a `MULMOD` by
`2^k` keep the low `k` bits by two shifts (`modPow2W`). -/

/-- The value of a constant subterm of depth at most `d`. -/
def Expr.constOf? : Nat → Expr → Option Nat
  | _, .lit n => some (Nat.toU256 n).toNat
  | d + 1, .op2 o a b =>
    match a.constOf? d, b.constOf? d with
    | some x, some y => some (o.fn (Nat.toU256 x) (Nat.toU256 y)).toNat
    | _, _ => none
  | _, _ => none

theorem Expr.constOf?_eval (env : Env) : ∀ (d : Nat) (e : Expr) (n : Nat),
    e.constOf? d = some n → e.eval env = Nat.toU256 n
  | _, .lit m, n, h => by
    simp only [Expr.constOf?, Option.some.injEq] at h
    subst h; rw [toU256_toNat]; rfl
  | d + 1, .op2 o a b, n, h => by
    simp only [Expr.constOf?] at h
    split at h
    · next x y hx hy =>
      simp only [Option.some.injEq] at h
      subst h
      show o.fn (a.eval env) (b.eval env) = _
      rw [Expr.constOf?_eval env d a x hx, Expr.constOf?_eval env d b y hy, toU256_toNat]
    · cases h
  | 0, .op2 _ _ _, _, h => by simp [Expr.constOf?] at h
  | 0, .arg _ _, _, h | 0, .env _, _, h | 0, .obs _, _, h | 0, .op1 _ _, _, h | 0, .op3 _ _ _ _, _, h
  | 0, .keccak _, _, h | 0, .load _ _, _, h | 0, .word _, _, h | 0, .rdsize _, _, h
  | 0, .keccakR _ _ _, _, h => by
    simp [Expr.constOf?] at h
  | _ + 1, .arg _ _, _, h | _ + 1, .env _, _, h | _ + 1, .obs _, _, h | _ + 1, .op1 _ _, _, h
  | _ + 1, .op3 _ _ _ _, _, h | _ + 1, .keccak _, _, h | _ + 1, .load _ _, _, h | _ + 1, .word _, _, h
  | _ + 1, .rdsize _, _, h | _ + 1, .keccakR _ _ _, _, h => by simp [Expr.constOf?] at h

/-- `k` with `n = 2^k`, `k < 256`. -/
def pow2K? (n : Nat) : Option Nat := if 2 ^ n.log2 = n ∧ n.log2 < 256 then some n.log2 else none

theorem pow2K?_some {n k : Nat} (h : pow2K? n = some k) : n = 2 ^ k ∧ k < 256 := by
  unfold pow2K? at h
  split at h
  · next hc => cases h; exact ⟨hc.1.symm, hc.2⟩
  · cases h

/-- The power of two a literal operand is, `k`, with its value. -/
def Expr.pow2? (e : Expr) : Option Nat := (e.constOf? 3).bind pow2K?

theorem Expr.pow2?_eval {e : Expr} {k : Nat} (h : e.pow2? = some k) (env : Env) :
    e.eval env = Nat.toU256 (2 ^ k) ∧ k < 256 := by
  obtain ⟨n, hn, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, hk⟩ := pow2K?_some hp
  exact ⟨Expr.constOf?_eval env 3 e _ hn, hk⟩

theorem toNat_pow2 {k : Nat} (hk : k < 256) : (Nat.toU256 (2 ^ k)).toNat = 2 ^ k :=
  toNat_lit_small (Nat.pow_lt_pow_right (by decide) hk)

/-- `x mod 2^k`: the low `k` bits, by two shifts. -/
def modPow2W (k : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  if k = 0 then pure (litLins 0) else do
    let a ← shlK (256 - k) xs
    shrK (256 - k) a

@[simp] theorem modPow2W_pubIoRev (k : Nat) (xs : List SlabLin) (st : SlabSt) :
    ((modPow2W k xs).run st).2.pubIoRev = st.pubIoRev := by
  unfold modPow2W; split <;> simp

theorem modPow2W_sound (w : Nat → BitVec 64) {k : Nat} (hk : k < 256) {xs : List SlabLin} {x : U256}
    (hx : Holds w xs x) :
    SlabSound w (modPow2W k xs) (fun r => Holds w r (Nat.toU256 (x.toNat % 2 ^ k))) := by
  unfold modPow2W
  split
  · next h0 =>
    subst h0
    exact SlabSound.pure w _ ⟨rfl, by rw [linsVal_litLins, Nat.pow_zero, Nat.mod_one]⟩
  · next h0 =>
    apply (shlK_sound w _ x xs hx).step; intro a ha
    refine (shrK_sound w _ _ a ha).weaken fun r hr => ⟨hr.1, ?_⟩
    have e1 : (Nat.toU256 (256 - k)).toNat = 256 - k := toNat_lit_small (by omega)
    have hlt : x.toNat % 2 ^ k < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hr.2, e1, U256.toNat_shiftRight, U256.toNat_shiftLeft, toNat_lit_small hlt,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hsplit : (2 : Nat) ^ 256 = 2 ^ k * 2 ^ (256 - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-! ## `MULMOD` by `2^256 - 1`

Uniswap's `FullMath.mulDiv` takes `mulmod(a, b, not(0))`: the 512-bit product modulo
`M = 2^256 - 1`. Since `2^256 ≡ 1 (mod M)`, it is the product's two halves added, the carry added
back, and `M` itself read as `0` (`modMaxW`): two carry chains, a zero test and a select, instead
of a division of the 512-bit product with its 32 multiplication rows. -/

/-- `P mod (2^256 - 1)` of the 8-limb `P`. -/
def modMaxW (p : List SlabLin) : SlabM (List SlabLin) := do
  let s ← addChainW (p.take 4) (p.drop 4) SlabLin.zero
  let u ← addChainW s.1 (zeros 4) s.2
  let f ← isZeroW (notLins u.1)
  selectW f (litLins 0) u.1

@[simp] theorem modMaxW_pubIoRev (p : List SlabLin) (st : SlabSt) :
    ((modMaxW p).run st).2.pubIoRev = st.pubIoRev := by
  simp [modMaxW, selectW]

theorem mod_max_step {L H s c u : Nat} (hH : H ≤ 2 ^ 256 - 2) (hL : L < 2 ^ 256)
    (hs : s + 2 ^ 256 * c = L + H) (hc : c ≤ 1) (hsl : s < 2 ^ 256) (hu : u = s + c) :
    u < 2 ^ 256 ∧ (L + 2 ^ 256 * H) % (2 ^ 256 - 1) = if u = 2 ^ 256 - 1 then 0 else u := by
  have hM : (2 : Nat) ^ 256 = (2 ^ 256 - 1) + 1 := by omega
  have e1 : L + 2 ^ 256 * H = (L + H) + (2 ^ 256 - 1) * H := by
    rw [hM, Nat.add_mul, Nat.one_mul]; omega
  have e2 : L + H = (s + c) + (2 ^ 256 - 1) * c := by
    rw [← hs, hM, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨by omega, ?_⟩
  rw [e1, Nat.add_mul_mod_self_left, e2, Nat.add_mul_mod_self_left, ← hu]
  by_cases hm : u = 2 ^ 256 - 1
  · rw [if_pos hm, hm, Nat.mod_self]
  · rw [if_neg hm, Nat.mod_eq_of_lt (by omega)]

theorem modMaxW_sound (w : Nat → BitVec 64) {p : List SlabLin} (hl : p.length = 8)
    (hP : linsVal w p < 2 ^ 512 - 2 ^ 257 + 2) :
    SlabSound w (modMaxW p) (fun r => Holds w r (Nat.toU256 (linsVal w p % (2 ^ 256 - 1)))) := by
  unfold modMaxW
  have hlt : (p.take 4).length = (p.drop 4).length := by simp [hl]
  have h4 : (p.take 4).length = 4 := by simp [hl]
  apply (addChainW_sound w _ _ SlabLin.zero hlt (carryBit_zero w)).step; intro s ⟨hsl, hsc, hsv⟩
  apply (addChainW_sound w s.1 (zeros 4) s.2 (by rw [hsl, h4, zeros_length]) hsc).step
  intro u ⟨hul, huc, huv⟩
  apply (isZeroW_sound w (notLins u.1)).step; intro f ⟨hfc, hfv⟩
  have hsplit : linsVal w p = linsVal w (p.take 4) + 2 ^ 256 * linsVal w (p.drop 4) := by
    have := linsVal_append w (p.take 4) (p.drop 4)
    rw [List.take_append_drop, h4] at this
    exact this
  have hLt : linsVal w (p.take 4) < 2 ^ 256 := by
    have := linsVal_lt w (p.take 4); rw [h4] at this; exact this
  have hu4 : u.1.length = 4 := by rw [hul, hsl, h4]
  have hS : linsVal w s.1 < 2 ^ 256 := by
    have := linsVal_lt w s.1; rw [hsl, h4] at this; exact this
  have hU : linsVal w u.1 < 2 ^ 256 := by
    have := linsVal_lt w u.1; rw [hu4] at this; exact this
  rw [h4, bit0_zero, Nat.add_zero] at hsv
  rw [hsl, h4, linsVal_zeros, Nat.add_zero] at huv
  have hHle : linsVal w (p.drop 4) ≤ 2 ^ 256 - 2 := by
    rw [hsplit] at hP; omega
  have hc1 := bit0_le w s.2
  have hc2 := bit0_le w u.2
  have hu2 : bit0 w u.2 = 0 := by omega
  rw [hu2, Nat.mul_zero, Nat.add_zero] at huv
  obtain ⟨_, hmod⟩ := mod_max_step hHle hLt hsv hc1 hS huv
  refine (selectW_sound w f (litLins 0) u.1 0 (Nat.toU256 (linsVal w u.1)) hfc
    ⟨rfl, linsVal_litLins w 0⟩ ⟨hu4, (toNat_lit_small hU).symm⟩).weaken fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, hsplit, hmod]
  have hb : bit0 w f = if linsVal w u.1 = 2 ^ 256 - 1 then 1 else 0 := by
    rw [← carry_toNat hfc, hfv, linsVal_notLins, hu4]
    by_cases h : linsVal w u.1 = 2 ^ 256 - 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  by_cases h : linsVal w u.1 = 2 ^ 256 - 1
  · rw [hb, if_pos h, if_pos rfl, if_pos h]; rfl
  · rw [hb, if_neg h, if_neg (by decide), if_neg h, toNat_lit_small hU]

/-- `(x * y) mod (2^256 - 1)`: the full product, then `modMaxW`. -/
def mulmodMaxL (xs ys : List SlabLin) : SlabM (List SlabLin) := do
  let p ← mulW xs ys
  modMaxW p

@[simp] theorem mulmodMaxL_pubIoRev (xs ys : List SlabLin) (st : SlabSt) :
    ((mulmodMaxL xs ys).run st).2.pubIoRev = st.pubIoRev := by
  simp [mulmodMaxL]

theorem mulmodMaxL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (mulmodMaxL xs ys)
      (fun r => Holds w r (U256.mulmod x y (Nat.toU256 (2 ^ 256 - 1)))) := by
  unfold mulmodMaxL
  apply (mulW_sound w xs ys).step; intro p ⟨hpl, hpv⟩
  have hX := U256.toNat_lt x
  have hY := U256.toNat_lt y
  have hprod : x.toNat * y.toNat ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (2 ^ 256 - 1) * (2 ^ 256 - 1) < 2 ^ 512 - 2 ^ 257 + 2 := by decide +kernel
  have hP : linsVal w p < 2 ^ 512 - 2 ^ 257 + 2 := by
    rw [hpv, hx.2, hy.2]
    exact Nat.lt_of_le_of_lt hprod hsq
  have hM : (Nat.toU256 (2 ^ 256 - 1)).toNat = 2 ^ 256 - 1 :=
    toNat_lit_small (n := 2 ^ 256 - 1) (by decide +kernel)
  have hM0 : ¬ (2 ^ 256 - 1 : Nat) = 0 := by decide +kernel
  refine (modMaxW_sound w (by rw [hpl, hx.1, hy.1]) hP).weaken fun r hr => ⟨hr.1, ?_⟩
  have hlt : linsVal w p % (2 ^ 256 - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hM0)) (Nat.sub_le _ _)
  rw [hr.2, toNat_mulmod_all, hM, if_neg hM0, ← hx.2, ← hy.2, ← hpv]
  exact toNat_lit_small hlt

end Dreggference.Evm.Sym
