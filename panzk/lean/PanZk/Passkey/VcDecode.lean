import PanZk.Passkey.VcGadgets
import Dsig.Compiler.SlabRun

/-!
# Decoding gadgets: base64url, decimal numbers, plain bytes, and SHA-256 at a selected length

The second half of `PanZk.Passkey.VcGadgets`; its header describes these gadgets.
-/

namespace PanZk.Passkey.VcGadgets

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey.Sha256Slab (u wd u_bit u8_toNat andRow_eq)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain (ShaSat chainInsts chain_sound)

set_option autoImplicit false

/-! ## Public byte tables -/

/-- The value of a base64url character, `255` for any other byte. -/
def b64Val (c : Nat) : Nat :=
  if 65 ≤ c ∧ c ≤ 90 then c - 65
  else if 97 ≤ c ∧ c ≤ 122 then c - 71
  else if 48 ≤ c ∧ c ≤ 57 then c + 4
  else if c = 45 then 62
  else if c = 95 then 63
  else 255

/-- The value of a decimal digit, `255` for any other byte. -/
def digVal (c : Nat) : Nat := if 48 ≤ c ∧ c ≤ 57 then c - 48 else 255

def byteTable (f : Nat → Nat) : ShoutTableDecl :=
  ⟨8, 1, .publicTable ((List.range 256).map fun c => [BitVec.ofNat 64 (f c)])⟩

/-- The two public tables every circuit of this module declares first. -/
def tables : Tables := [byteTable b64Val, byteTable digVal]

set_option maxRecDepth 100000 in
theorem b64Val_spec : ∀ c : Fin 256, b64Val c.val < 256 ∧ (b64Val c.val < 64 → b64urlChar (b64Val c.val) = UInt8.ofNat c.val) := by
  decide

set_option maxRecDepth 100000 in
theorem digVal_spec : ∀ c : Fin 256, digVal c.val < 256 ∧
    (digVal c.val < 16 → 48 ≤ c.val ∧ c.val ≤ 57 ∧ digVal c.val = c.val - 48) := by
  decide

def byteMask : MaskCode := ⟨6, 0, 7⟩

/-- Byte `p` of a stream as a whole word. -/
def byteLin (X : Src) (p : Nat) : SlabLin :=
  X.lin (p / 4) (.rsm ⟨8 * (3 - p % 4), by omega⟩ 0 byteMask)

theorem byteLin_eval (X : Src) (p : Nat) (w : Nat → BitVec 64) :
    (byteLin X p).eval w = BitVec.ofNat 64 (B w X p).toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [byteLin, eval_src _ _ _ _ _ hi, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  have hm : byteMask.bit i = decide (i ≤ 7) := by
    simp only [byteMask, MaskCode.bit, MaskCode.period]
    congr 1
    show ((i + 64 - 0) % 64 ≤ 7) = (i ≤ 7)
    apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h7 : i ≤ 7
  · simp only [h7, decide_true, ↓reduceIte, Option.elim]
    have := beByte_u_bit (X.val w (p / 4)) (p % 4) i hk4 (by omega)
    show _ = (B w X p).toNat.testBit i
    rw [show (B w X p).toNat.testBit i = (B w X p).toBitVec.getLsbD i from rfl, B, this, wbit]
    congr 1
    show (min (i + (0 : Fin 64).val) 63 + 8 * (3 - p % 4)) % 64 = 8 * (3 - p % 4) + i
    have : (0 : Fin 64).val = 0 := rfl
    omega
  · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte, Option.elim]
    symm
    apply Nat.testBit_lt_two_pow
    have := (B w X p).toNat_lt
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 8 ≤ i))

/-- Words holding the value of byte `p` in table `t`. -/
def lookup (t : Nat) (X : Src) (m : Nat) : G Nat :=
  words m fun b p => [.read ⟨t, byteLin X p, [SlabLin.word (b + p)]⟩]

theorem lookup_sound {T : Tables} {w : Nat → BitVec 64} (t : Nat) (f : Nat → Nat) (X : Src) (m : Nat)
    (hT : T[t]? = some (byteTable f)) :
    Sound T w (lookup t X m) fun b => ∀ p, p < m → w (b + p) = BitVec.ofNat 64 (f (B w X p).toNat) := by
  refine (words_sound _ _).weaken fun b hb p hp => ?_
  obtain ⟨decl, hd, _, _, hv⟩ : (ShoutReadRow.mk t (byteLin X p) [SlabLin.word (b + p)]).Sat T w :=
    hb p hp _ (List.mem_singleton_self _)
  simp only [hT, Option.some.injEq] at hd
  subst hd
  have h0 := hv 0 (by simp)
  simp only [List.getElem_cons_zero, eval_word] at h0
  rw [h0, byteLin_eval]
  have hlt := (B w X p).toNat_lt
  have e : (BitVec.ofNat 64 (B w X p).toNat).toNat = (B w X p).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  rw [e]
  have hg : ((List.range 256).map fun c => [BitVec.ofNat 64 (f c)]).getD (B w X p).toNat [] =
      [BitVec.ofNat 64 (f (B w X p).toNat)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa using hlt)]
    rfl
  simp only [byteTable, ShoutTableDecl.entryWord]
  rw [hg]
  rfl

/-- Four byte values gathered in one word. -/
def gather (b p s : Nat) : SlabLin :=
  (((SlabLin.shift b (.sll (UInt8.ofNat (3 * s)))).xor (SlabLin.shift (b + 1) (.sll (UInt8.ofNat (2 * s))))).xor
    (SlabLin.shift (b + 2) (.sll (UInt8.ofNat s)))).xor (SlabLin.word (b + p))

theorem gather_bit (b s : Nat) (hs : 3 * s < 64) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((gather b 3 s).eval w).getLsbD i =
      (((decide (3 * s ≤ i) && (w b).getLsbD (i - 3 * s)) ^^ (decide (2 * s ≤ i) && (w (b + 1)).getLsbD (i - 2 * s))) ^^
        (decide (s ≤ i) && (w (b + 2)).getLsbD (i - s)) ^^ (w (b + 3)).getLsbD i) := by
  have e : ∀ t, t < 64 → ∀ x : BitVec 64, (x <<< t).getLsbD i = (decide (t ≤ i) && x.getLsbD (i - t)) := by
    intro t _ x
    rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    by_cases h : t ≤ i <;> simp [h, Nat.not_lt.2, Nat.lt_of_not_le]
  have t3 : (UInt8.ofNat (3 * s)).toNat = 3 * s := u8_toNat _ (by omega)
  have t2 : (UInt8.ofNat (2 * s)).toNat = 2 * s := u8_toNat _ (by omega)
  have t1 : (UInt8.ofNat s).toNat = s := u8_toNat _ (by omega)
  simp only [gather, eval_xor, eval_shift, eval_word, BitVec.getLsbD_xor]
  rw [eval_sll _ _ (show (UInt8.ofNat (3 * s)).toNat < 64 by omega), eval_sll _ _ (show (UInt8.ofNat (2 * s)).toNat < 64 by omega),
    eval_sll _ _ (show (UInt8.ofNat s).toNat < 64 by omega), t3, t2, t1, e (3 * s) (by omega), e (2 * s) (by omega), e s (by omega)]

/-- The row saying that four byte values have no bit of `0xF0` (for `keep = 4`) or `0xC0`
(`keep = 6`). -/
def smallRow (b keep : Nat) : SlabAndRow :=
  ⟨gather b 3 8, SlabLin.const (rep (UInt8.ofNat (256 - 2 ^ keep))), SlabLin.zero⟩

theorem small_of_row {b keep : Nat} (hkeep : keep = 4 ∨ keep = 6) {w : Nat → BitVec 64}
    (h : (smallRow b keep).Sat w) (hb : ∀ q, q < 4 → (w (b + q)).toNat < 256) :
    ∀ q, q < 4 → (w (b + q)).toNat < 2 ^ keep := by
  intro q hq
  have e := andRow_eq h
  have hz : ∀ i, i < 8 → keep ≤ i → (w (b + q)).getLsbD i = false := by
    intro i hi hk
    have hbit := congrArg (fun z => BitVec.getLsbD z (8 * (3 - q) + i)) e
    simp only [eval_zero, eval_const, BitVec.getLsbD_zero, BitVec.getLsbD_and] at hbit
    rw [gather_bit b 8 (by decide) w _ (by omega)] at hbit
    have hhi : ∀ r, r < 4 → ∀ j, 8 ≤ j → (w (b + r)).getLsbD j = false := fun r hr j hj =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hb r hr) (Nat.pow_le_pow_right (n := 2) (by decide) hj))
    have hrep : (rep (UInt8.ofNat (256 - 2 ^ keep))).getLsbD (8 * (3 - q) + i) = true := by
      have h1 := beByte_u_bit (rep (UInt8.ofNat (256 - 2 ^ keep))) q i hq hi
      rw [rep_byte _ _ hq, wbit] at h1
      rw [← h1]
      rcases hkeep with rfl | rfl
      · obtain h | h | h | h : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        all_goals (subst h; decide)
      · obtain h | h : i = 6 ∨ i = 7 := by omega
        all_goals (subst h; decide)
    rw [hrep, Bool.and_true] at hbit
    obtain h | h | h | h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · subst h
      have a1 := hhi 1 (by decide) (8 * (3 - 0) + i - 2 * 8) (by omega)
      have a2 := hhi 2 (by decide) (8 * (3 - 0) + i - 8) (by omega)
      have a3 := hhi 3 (by decide) (8 * (3 - 0) + i) (by omega)
      rw [a1, a2, a3, decide_eq_true (show 3 * 8 ≤ 8 * (3 - 0) + i by omega), show 8 * (3 - 0) + i - 3 * 8 = i by omega] at hbit
      simpa using hbit
    · subst h
      have a2 := hhi 2 (by decide) (8 * (3 - 1) + i - 8) (by omega)
      have a3 := hhi 3 (by decide) (8 * (3 - 1) + i) (by omega)
      rw [a2, a3, decide_eq_false (show ¬ 3 * 8 ≤ 8 * (3 - 1) + i by omega), decide_eq_true (show 2 * 8 ≤ 8 * (3 - 1) + i by omega),
        show 8 * (3 - 1) + i - 2 * 8 = i by omega] at hbit
      simpa using hbit
    · subst h
      have a3 := hhi 3 (by decide) (8 * (3 - 2) + i) (by omega)
      rw [a3, decide_eq_false (show ¬ 3 * 8 ≤ 8 * (3 - 2) + i by omega),
        decide_eq_false (show ¬ 2 * 8 ≤ 8 * (3 - 2) + i by omega), decide_eq_true (show 8 ≤ 8 * (3 - 2) + i by omega),
        show 8 * (3 - 2) + i - 8 = i by omega] at hbit
      simpa using hbit
    · subst h
      rw [decide_eq_false (show ¬ 3 * 8 ≤ 8 * (3 - 3) + i by omega),
        decide_eq_false (show ¬ 2 * 8 ≤ 8 * (3 - 3) + i by omega),
        decide_eq_false (show ¬ 8 ≤ 8 * (3 - 3) + i by omega), show 8 * (3 - 3) + i = i by omega] at hbit
      simpa using hbit
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h8 : i < 8
  · exact hz i h8 hi
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hb q hq)
      (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ i by omega)))

/-! ## base64url -/

theorem shl_xor_add (a b s : Nat) (hb : b < 2 ^ s) : (a * 2 ^ s) ^^^ b = a * 2 ^ s + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.mul_comm a, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul]
  by_cases h : i < s
  · simp [h, Nat.not_le.2 h]
  · rw [ite_eq_right h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))]
    simp [Nat.le_of_not_lt h]

theorem gather6 (b : Nat) (w : Nat → BitVec 64) (h : ∀ q, q < 4 → (w (b + q)).toNat < 64) :
    ((gather b 3 6).eval w).toNat =
      ((w b).toNat * 64 + (w (b + 1)).toNat) * 4096 + (w (b + 2)).toNat * 64 + (w (b + 3)).toNat := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  rw [Nat.add_zero] at h0
  simp only [gather, eval_xor, eval_shift, eval_word]
  rw [eval_sll _ _ (by decide), eval_sll _ _ (by decide), eval_sll _ _ (by decide)]
  have s1 : (UInt8.ofNat (3 * 6)).toNat = 18 := rfl
  have s2 : (UInt8.ofNat (2 * 6)).toNat = 12 := rfl
  have s3 : (UInt8.ofNat 6).toNat = 6 := rfl
  rw [s1, s2, s3]
  simp only [BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e1 : (w b).toNat * 2 ^ 18 ^^^ (w (b + 1)).toNat * 2 ^ 12 = (w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12 :=
    shl_xor_add _ _ 18 (by omega)
  have e2 : ((w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12) ^^^ (w (b + 2)).toNat * 2 ^ 6 =
      ((w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12) + (w (b + 2)).toNat * 2 ^ 6 := by
    rw [show (w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12 = ((w b).toNat * 64 + (w (b + 1)).toNat) * 2 ^ 12 by omega]
    exact shl_xor_add _ _ 12 (by omega)
  have e3 : ((w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12 + (w (b + 2)).toNat * 2 ^ 6) ^^^ (w (b + 3)).toNat =
      ((w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12 + (w (b + 2)).toNat * 2 ^ 6) + (w (b + 3)).toNat := by
    rw [show (w b).toNat * 2 ^ 18 + (w (b + 1)).toNat * 2 ^ 12 + (w (b + 2)).toNat * 2 ^ 6 =
      (((w b).toNat * 64 + (w (b + 1)).toNat) * 64 + (w (b + 2)).toNat) * 2 ^ 6 by omega]
    exact shl_xor_add _ _ 6 (by omega)
  rw [e1, e2, e3]
  omega

/-- Word `t` of the bytes held three to a word in the words `X`. -/
def unpackLin (X : Src) (t : Nat) : SlabLin :=
  let g := t / 3 * 4 + t % 3
  (X.lin g (.sll (UInt8.ofNat (8 * (t % 3 + 1))))).xor (X.lin (g + 1) (.srl (UInt8.ofNat (8 * (2 - t % 3)))))

theorem unpack_byte (X : Src) (w : Nat → BitVec 64) (hX : ∀ g, (X.val w g).toNat < 2 ^ 24) (p : Nat) :
    beByte (u ((unpackLin X (p / 4)).eval w)) (p % 4) =
      UInt8.ofNat ((X.val w (p / 3)).toNat / 256 ^ (2 - p % 3)) := by
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  apply beByte_u_eq hk4
  intro i hi
  have hz : ∀ g j, 24 ≤ j → (X.val w g).getLsbD j = false := fun g j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hX g) (Nat.pow_le_pow_right (n := 2) (by decide) hj))
  have rhs : (UInt8.ofNat ((X.val w (p / 3)).toNat / 256 ^ (2 - p % 3))).toBitVec.getLsbD i =
      (X.val w (p / 3)).getLsbD (8 * (2 - p % 3) + i) := by
    show (BitVec.ofNat 8 ((X.val w (p / 3)).toNat / 256 ^ (2 - p % 3))).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
      Nat.testBit_div_two_pow, Nat.add_comm]
    rfl
  rw [rhs]
  unfold wbit unpackLin
  have m3 : p / 4 % 3 < 3 := Nat.mod_lt _ (by decide)
  have e1 : (UInt8.ofNat (8 * (p / 4 % 3 + 1))).toNat = 8 * (p / 4 % 3 + 1) := u8_toNat _ (by omega)
  have e2 : (UInt8.ofNat (8 * (2 - p / 4 % 3))).toNat = 8 * (2 - p / 4 % 3) := u8_toNat _ (by omega)
  rw [eval_xor, BitVec.getLsbD_xor, eval_src _ _ _ _ _ (by omega), eval_src _ _ _ _ _ (by omega)]
  simp only [SlabShiftOp.src, e1, e2]
  rw [ite_eq_left (show 8 * (2 - p / 4 % 3) + (8 * (3 - p % 4) + i) < 64 by omega)]
  -- the byte lies in the first group word or the second
  by_cases hc : 8 * (p / 4 % 3 + 1) ≤ 8 * (3 - p % 4) + i
  · rw [ite_eq_left hc]
    simp only [Option.elim]
    rw [hz _ (8 * (2 - p / 4 % 3) + (8 * (3 - p % 4) + i)) (by omega), Bool.xor_false,
      show p / 4 / 3 * 4 + p / 4 % 3 = p / 3 by omega]
    congr 1; omega
  · rw [ite_eq_right hc]
    simp only [Option.elim, Bool.false_xor]
    rw [show p / 4 / 3 * 4 + p / 4 % 3 + 1 = p / 3 by omega]
    congr 1; omega

/-- Decode `nc` words of base64url characters to `3 nc` bytes. -/
def b64Dec (X : Src) (nc : Nat) : G Src := do
  let v ← lookup 0 X (4 * nc)
  emit ((List.range nc).map fun j => .row (smallRow (v + 4 * j) 6))
  let g ← words nc fun b j => [.row (SlabAndRow.eqLin (SlabLin.word (b + j)) (gather (v + 4 * j) 3 6))]
  let m := (3 * nc + 3) / 4
  let y ← words m fun b t => [.row (SlabAndRow.eqLin (SlabLin.word (b + t)) (unpackLin (at' g nc) t))]
  pure (at' y m)

/-- **base64url.** The characters are the encoding of the decoded bytes, three at a time. -/
theorem b64Dec_sound {T : Tables} {w : Nat → BitVec 64} (X : Src) (nc : Nat)
    (hT : T[0]? = some (byteTable b64Val)) :
    Sound T w (b64Dec X nc) fun Y => ∀ j, j < nc →
      [B w X (4 * j), B w X (4 * j + 1), B w X (4 * j + 2), B w X (4 * j + 3)] =
        base64url [B w Y (3 * j), B w Y (3 * j + 1), B w Y (3 * j + 2)] := by
  refine (lookup_sound 0 b64Val X _ hT).bind fun v hv => ?_
  refine (emit_sound _).bind fun _ hs => ?_
  refine (words_sound _ _).bind fun g hg => ?_
  refine (words_sound _ _).bind fun y hy => Sound.pure fun j hj => ?_
  have val : ∀ k, k < nc → ∀ q, q < 4 → (w (v + 4 * k + q)).toNat = b64Val (B w X (4 * k + q)).toNat := by
    intro k hk q hq
    have := hv (4 * k + q) (by omega)
    rw [show v + 4 * k + q = v + (4 * k + q) by omega, this, BitVec.toNat_ofNat]
    have := (b64Val_spec ⟨(B w X (4 * k + q)).toNat, (B w X (4 * k + q)).toNat_lt⟩).1
    exact Nat.mod_eq_of_lt (by simp only at this; omega)
  have small : ∀ k, k < nc → ∀ q, q < 4 → (w (v + 4 * k + q)).toNat < 64 := by
    intro k hk
    have hr : (smallRow (v + 4 * k) 6).Sat w := hs _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    refine small_of_row (.inr rfl) hr fun q hq => ?_
    rw [val k hk q hq]
    exact (b64Val_spec ⟨(B w X (4 * k + q)).toNat, (B w X (4 * k + q)).toNat_lt⟩).1
  have chars : ∀ q, q < 4 → B w X (4 * j + q) = b64urlChar (w (v + 4 * j + q)).toNat := by
    intro q hq
    have h1 := small j hj q hq
    rw [val j hj q hq] at h1 ⊢
    have := (b64Val_spec ⟨(B w X (4 * j + q)).toNat, (B w X (4 * j + q)).toNat_lt⟩).2 h1
    simp only at this
    rw [this, UInt8.ofNat_toNat]
  have gv : ∀ k, k < nc → (w (g + k)).toNat =
      ((w (v + 4 * k)).toNat * 64 + (w (v + 4 * k + 1)).toNat) * 4096 + (w (v + 4 * k + 2)).toNat * 64 +
        (w (v + 4 * k + 3)).toNat := by
    intro k hk
    have := (eqLin_sat_iff w _ _).1 (hg k hk _ (List.mem_singleton_self _))
    rw [eval_word] at this
    rw [this, gather6 _ w (small k hk)]
  have hX : ∀ k, ((at' g nc).val w k).toNat < 2 ^ 24 := by
    intro k
    by_cases hk : k < nc
    · rw [at'_val _ _ _ _ hk, gv k hk]
      have h0 := small k hk 0 (by decide); have h1 := small k hk 1 (by decide)
      have h2 := small k hk 2 (by decide); have h3 := small k hk 3 (by decide)
      rw [Nat.add_zero] at h0
      omega
    · simp [Src.val, at', hk]
  have by3 : ∀ r, r < 3 → B w (at' y ((3 * nc + 3) / 4)) (3 * j + r) =
      UInt8.ofNat ((w (g + j)).toNat / 256 ^ (2 - r)) := by
    intro r hr
    have hlt : (3 * j + r) / 4 < (3 * nc + 3) / 4 := by omega
    have := (eqLin_sat_iff w _ _).1 (hy ((3 * j + r) / 4) hlt _ (List.mem_singleton_self _))
    rw [eval_word] at this
    rw [B, at'_val _ _ _ _ hlt, this, unpack_byte _ w hX, show (3 * j + r) / 3 = j by omega,
      show (3 * j + r) % 3 = r by omega, at'_val _ _ _ _ hj]
  have h0 := small j hj 0 (by decide); have h1 := small j hj 1 (by decide)
  have h2 := small j hj 2 (by decide); have h3 := small j hj 3 (by decide)
  have c0 := chars 0 (by decide)
  have b0 := by3 0 (by decide)
  simp only [Nat.add_zero] at h0 c0 b0
  rw [c0, chars 1 (by decide), chars 2 (by decide), chars 3 (by decide), b0, by3 1 (by decide), by3 2 (by decide),
    gv j hj]
  generalize (w (v + 4 * j)).toNat = a at *
  generalize (w (v + 4 * j + 1)).toNat = b at *
  generalize (w (v + 4 * j + 2)).toNat = c at *
  generalize (w (v + 4 * j + 3)).toNat = d at *
  simp only [base64url, UInt8.toNat_ofNat', List.append_nil]
  congr 1
  · congr 1; omega
  congr 1
  · congr 1; omega
  congr 1
  · congr 1; omega
  congr 1
  · congr 1; omega


/-! ## Decimal numbers -/

/-- `x + y = w s`, in one row over the sum word; `x1`, `y1` are the operands doubled. -/
def addRow1 (x y x1 y1 : SlabLin) (s : Nat) : SlabAndRow :=
  ⟨y1.xor (sl1 s), x1.xor (sl1 s), ((x1.xor y1).xor (sl1 s)).xor ((x.xor y).xor (SlabLin.word s))⟩

theorem addRow1_sound {x y x1 y1 : SlabLin} {s : Nat} {w : Nat → BitVec 64}
    (hx : x1.eval w = x.eval w <<< 1) (hy : y1.eval w = y.eval w <<< 1) (h : (addRow1 x y x1 y1 s).Sat w) :
    w s = x.eval w + y.eval w := by
  have := (Dsig.Compiler.SlabCall.sumRow_iff (x.eval w) (y.eval w) (w s) false).1 (by
    have h' := h
    unfold addRow1 SlabAndRow.Sat at h'
    simp only [eval_xor, eval_sl1, eval_word, hx, hy] at h'
    simpa using h')
  simpa using this

/-- A word shifted left by `k`. -/
def sll (i k : Nat) : SlabLin := SlabLin.shift i (.sll (UInt8.ofNat k))

theorem sll_eval (i k : Nat) (hk : k < 64) (w : Nat → BitVec 64) : (sll i k).eval w = w i <<< k := by
  rw [sll, eval_shift, eval_sll _ _ (by rw [u8_toNat _ (by omega)]; omega), u8_toNat _ (by omega)]

theorem shl_shl (x : BitVec 64) (a b : Nat) : (x <<< a) <<< b = x <<< (a + b) :=
  (BitVec.shiftLeft_add x a b).symm

/-- The value of the marked digits among the first `n` bytes. -/
def digits (act : Nat → Bool) (f : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | p + 1 => if act p then digits act f p * 10 + ((f p).toNat - 48) else digits act f p

/-- One decimal step: from the accumulator word `a`, the digit word `v` and the mask bit
`(d, k)`, the next accumulator. -/
def digitStep (a v d k : Nat) : G Nat := do
  let t ← words 1 fun b _ => [.row (addRow1 (sll a 3) (sll a 1) (sll a 4) (sll a 2) b)]
  let s ← words 1 fun b _ => [.row (addRow1 (sll t 0) (sll v 0) (sll t 1) (sll v 1) b)]
  words 1 fun b _ => [.row (muxRow (bitMask d k) (SlabLin.word s) (SlabLin.word a) (SlabLin.word b))]

theorem digitStep_sound {T : Tables} {w : Nat → BitVec 64} (a v d k : Nat) (hk : k < 64) :
    Sound T w (digitStep a v d k) fun b =>
      w b = if (w d).getLsbD k then w a <<< 3 + w a <<< 1 + w v else w a := by
  refine (words_sound _ _).bind fun t ht => ?_
  refine (words_sound _ _).bind fun s hs => ?_
  refine (words_sound _ _).weaken fun b hb => ?_
  have e1 := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl]) (ht 0 (by decide) _ (List.mem_singleton_self _))
  have e2 := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl]) (hs 0 (by decide) _ (List.mem_singleton_self _))
  rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide)] at e1 e2
  rw [show w t <<< 0 = w t by simp, show w v <<< 0 = w v by simp, e1] at e2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := muxRow_bit (hb 0 (by decide) _ (List.mem_singleton_self _)) i hi
  rw [bitMask_bit d k hk w i hi, eval_word, eval_word, eval_word] at hm
  rw [hm, e2]
  cases (w d).getLsbD k <;> rfl

/-- The number the digits marked by the mask words `D` make among the `4 m` bytes of `X`. -/
def number (X : Src) (D : Nat → Nat) (m : Nat) : G Nat := do
  let Y ← gate X (Src.id fun j => if j < m then some (D j) else none) 48 m
  let v ← lookup 1 Y (4 * m)
  emit ((List.range m).map fun j => .row (smallRow (v + 4 * j) 4))
  let z ← words 1 fun b _ => [.row (SlabAndRow.eqLin (SlabLin.word b) SlabLin.zero)]
  loop (fun p a => digitStep a (v + p) (D (p / 4)) (8 * (3 - p % 4))) (4 * m) z

/-- **The number.** Every marked byte is a decimal digit, and the word is the number they make,
modulo `2^64`. -/
theorem number_sound {T : Tables} {w : Nat → BitVec 64} (X : Src) (D : Nat → Nat) (m : Nat)
    (act : Nat → Bool) (hT : T[1]? = some (byteTable digVal))
    (hD : IsMask w (fun j => if j < m then some (D j) else none) act m) :
    Sound T w (number X D m) fun b =>
      (∀ p, p < 4 * m → act p = true → 48 ≤ (B w X p).toNat ∧ (B w X p).toNat ≤ 57) ∧
      (w b).toNat = digits act (B w X) (4 * m) % 2 ^ 64 := by
  refine (gate_sound X _ 48 m act hD.lin).bind fun Y hY => ?_
  refine (lookup_sound 1 digVal Y _ hT).bind fun v hv => ?_
  refine (emit_sound _).bind fun _ hs => ?_
  refine (words_sound _ _).bind fun z hz => ?_
  have val : ∀ p, p < 4 * m → (w (v + p)).toNat = digVal (B w Y p).toNat := by
    intro p hp
    rw [hv p hp, BitVec.toNat_ofNat]
    have := (digVal_spec ⟨(B w Y p).toNat, (B w Y p).toNat_lt⟩).1
    exact Nat.mod_eq_of_lt (by simp only at this; omega)
  have small : ∀ p, p < 4 * m → digVal (B w Y p).toNat < 16 := by
    intro p hp
    have hr : (smallRow (v + 4 * (p / 4)) 4).Sat w :=
      hs _ (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)
    have := small_of_row (.inl rfl) hr (fun q hq => by
      rw [show v + 4 * (p / 4) + q = v + (4 * (p / 4) + q) by omega, val _ (by omega)]
      exact (digVal_spec ⟨(B w Y _).toNat, (B w Y _).toNat_lt⟩).1) (p % 4) (by omega)
    rw [show v + 4 * (p / 4) + p % 4 = v + p by omega, val p hp] at this
    exact this
  have dig : ∀ p, p < 4 * m → act p = true → 48 ≤ (B w X p).toNat ∧ (B w X p).toNat ≤ 57 ∧
      (w (v + p)).toNat = (B w X p).toNat - 48 := by
    intro p hp ha
    have e := hY p hp
    rw [ha, ite_eq_left rfl] at e
    have := (digVal_spec ⟨(B w Y p).toNat, (B w Y p).toNat_lt⟩).2 (small p hp)
    simp only at this
    rw [val p hp, ← e]
    exact this
  have hz0 : w z = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (hz 0 (by decide) _ (List.mem_singleton_self _))
    rwa [eval_word, eval_zero] at this
  refine (loop_sound _ (fun p a => (w a).toNat = digits act (B w X) p % 2 ^ 64) z
    (by rw [hz0]; rfl) (4 * m) fun p a hp ha => ?_).weaken fun b hb => ⟨fun p hp h => ⟨(dig p hp h).1, (dig p hp h).2.1⟩, hb⟩
  refine (digitStep_sound a (v + p) (D (p / 4)) (8 * (3 - p % 4)) (by omega)).weaken fun b hb => ?_
  have hbit := mask_bit hD p hp 0 (by decide)
  have hval : Src.val w (fun j => if j < m then some (D j) else none) (p / 4) = w (D (p / 4)) := by
    simp [Src.val, show p / 4 < m by omega]
  rw [hval, wbit, Nat.add_zero] at hbit
  rw [hbit] at hb
  cases hact : act p with
  | false => rw [hact] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb; rw [hb, ha, digits, hact]; rfl
  | true =>
    rw [hact, ite_eq_left rfl] at hb
    rw [hb, digits, hact, ite_eq_left rfl]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, (dig p hp hact).2.2, ha]
    omega

/-! ## Plain bytes -/

/-- A printable ASCII byte that JSON writes as itself inside a string. -/
def Plain (b : UInt8) : Prop := 32 ≤ b.toNat ∧ b.toNat < 128 ∧ b.toNat ≠ 34 ∧ b.toNat ≠ 92

def low7Mask : MaskCode := ⟨3, 0, 6⟩
def low7MaskD : MaskCode := ⟨3, 1, 6⟩

/-- The low seven bits of each byte of word `j`, and the same doubled. -/
def low7 (X : Src) (j : Nat) : SlabLin := X.lin j (.rsm 0 0 low7Mask)
def low7D (X : Src) (j : Nat) : SlabLin := X.lin j (.rsm 63 0 low7MaskD)

theorem low7_bit (X : Src) (j : Nat) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((low7 X j).eval w).getLsbD i = (decide (i % 8 ≤ 6) && (X.val w j).getLsbD i) := by
  rw [low7, eval_src _ _ _ _ _ hi]
  have hm : low7Mask.bit i = decide (i % 8 ≤ 6) := by
    simp only [low7Mask, MaskCode.bit, MaskCode.period]
    congr 1; show ((i + 64 - 0) % 8 ≤ 6) = _; apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h : i % 8 ≤ 6
  · simp only [h, decide_true, ↓reduceIte, Option.elim, Bool.true_and]
    congr 1; show (min (i + 0) 63 + 0) % 64 = i; omega
  · simp [h]

theorem low7D_eval (X : Src) (j : Nat) (w : Nat → BitVec 64) :
    (low7D X j).eval w = (low7 X j).eval w <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [low7D, eval_src _ _ _ _ _ hi, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  have hm : low7MaskD.bit i = decide (1 ≤ i % 8) := by
    simp only [low7MaskD, MaskCode.bit, MaskCode.period]
    congr 1; show ((i + 64 - 1) % 8 ≤ 6) = _; apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h : 1 ≤ i % 8
  · rw [low7_bit X j w (i - 1) (by omega), decide_eq_true (show (i - 1) % 8 ≤ 6 by omega)]
    simp only [h, decide_true, ↓reduceIte, Option.elim, Bool.true_and, show ¬ i < 1 by omega, decide_false,
      Bool.not_false]
    congr 1; show (min (i + 0) 63 + 63) % 64 = i - 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Option.elim]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [low7_bit X j w (i - 1) (by omega), decide_eq_false (show ¬ (i - 1) % 8 ≤ 6 by omega)]; simp

theorem lane_top (A y low P : Nat) (hP : 0 < P) (hl : low < P) (hy : y < 256) :
    ((A * 256 + y) * P + low) / (P * 128) % 2 = 1 ↔ 128 ≤ y := by
  have : ((A * 256 + y) * P + low) / (P * 128) = (A * 256 + y) / 128 := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ P, Nat.mul_add_div hP, Nat.div_eq_of_lt hl, Nat.add_zero]
  rw [this]; omega

theorem lane_low (n : Nat) (h : ¬ n / 128 % 2 = 1) : n % 256 < 128 := by omega

/-- Adding `c` to each seven-bit byte: bit 7 of byte `q` of the sum says whether the byte reaches
`128 - c`. -/
theorem lane_add (X S : BitVec 64) (c : Nat) (hc : c < 128) (h7 : ∀ q, q < 4 → X.getLsbD (8 * q + 7) = false)
    (hS : S = X + BitVec.ofNat 64 (c * 0x01010101)) (q : Nat) (hq : q < 4) :
    S.getLsbD (8 * q + 7) = decide (128 ≤ X.toNat / 2 ^ (8 * q) % 256 + c) := by
  have b : ∀ (Z : BitVec 64) i, Z.getLsbD i = decide (Z.toNat / 2 ^ i % 2 = 1) := fun Z i =>
    Nat.testBit_eq_decide_div_mod_eq
  -- the bytes of `X`, and what is above them
  let N := X.toNat
  have bnd : ∀ q, q < 4 → N / 2 ^ (8 * q) % 256 < 128 := by
    intro r hr
    refine lane_low _ ?_
    have := h7 r hr
    rw [b, decide_eq_false_iff_not, Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
    exact this
  have l0 := bnd 0 (by decide); have l1 := bnd 1 (by decide); have l2 := bnd 2 (by decide); have l3 := bnd 3 (by decide)
  have d1 : N / 2 ^ (8 * 0) = N := by simp
  have d2 : N / 2 ^ (8 * 2) = N / 2 ^ (8 * 1) / 256 := by rw [Nat.div_div_eq_div_mul]
  have d3 : N / 2 ^ (8 * 3) = N / 2 ^ (8 * 1) / 256 / 256 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have d4 : N / 2 ^ (8 * 1) = N / 256 := by simp
  rw [d1] at l0; rw [d4] at l1 d2 d3; rw [d2] at l2; rw [d3] at l3
  have hSn : S.toNat = (N + c * 0x01010101) % 2 ^ 64 := by
    rw [hS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  have hX : N < 2 ^ 64 := X.isLt
  have e0 := Nat.div_add_mod N 256; have e1 := Nat.div_add_mod (N / 256) 256
  have e2 := Nat.div_add_mod (N / 256 / 256) 256; have e3 := Nat.div_add_mod (N / 256 / 256 / 256) 256
  rw [b]
  apply decide_eq_decide.2
  show S.toNat / 2 ^ (8 * q + 7) % 2 = 1 ↔ 128 ≤ N / 2 ^ (8 * q) % 256 + c
  obtain h' | h' | h' | h' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals subst h'
  · rw [d1]
    generalize N / 256 / 256 / 256 / 256 = h at *
    generalize N / 256 / 256 / 256 % 256 = x3 at *
    generalize N / 256 / 256 % 256 = x2 at *
    generalize N / 256 % 256 = x1 at *
    generalize N % 256 = x0 at *
    have hs : S.toNat = ((((h * 256 + (x3 + c)) * 256 + (x2 + c)) * 256 + (x1 + c)) * 256 + (x0 + c)) * 1 + 0 := by omega
    rw [hs]; exact lane_top _ _ _ 1 (by decide) (by decide) (by omega)
  · rw [d4]
    generalize N / 256 / 256 / 256 / 256 = h at *
    generalize N / 256 / 256 / 256 % 256 = x3 at *
    generalize N / 256 / 256 % 256 = x2 at *
    generalize N / 256 % 256 = x1 at *
    generalize N % 256 = x0 at *
    have hs : S.toNat = (((h * 256 + (x3 + c)) * 256 + (x2 + c)) * 256 + (x1 + c)) * 256 + (x0 + c) := by omega
    rw [hs]; exact lane_top _ _ _ 256 (by decide) (by omega) (by omega)
  · rw [d2]
    generalize N / 256 / 256 / 256 / 256 = h at *
    generalize N / 256 / 256 / 256 % 256 = x3 at *
    generalize N / 256 / 256 % 256 = x2 at *
    generalize N / 256 % 256 = x1 at *
    generalize N % 256 = x0 at *
    have hs : S.toNat = ((h * 256 + (x3 + c)) * 256 + (x2 + c)) * 65536 + ((x1 + c) * 256 + (x0 + c)) := by omega
    rw [hs]; exact lane_top _ _ _ 65536 (by decide) (by omega) (by omega)
  · rw [d3]
    generalize N / 256 / 256 / 256 / 256 = h at *
    generalize N / 256 / 256 / 256 % 256 = x3 at *
    generalize N / 256 / 256 % 256 = x2 at *
    generalize N / 256 % 256 = x1 at *
    generalize N % 256 = x0 at *
    have hs : S.toNat = (h * 256 + (x3 + c)) * 16777216 + (((x2 + c) * 256 + (x1 + c)) * 256 + (x0 + c)) := by omega
    rw [hs]; exact lane_top _ _ _ 16777216 (by decide) (by omega) (by omega)

/-- Bit 7 of every byte moved to bit `7 - r`. -/
def topAt (s r : Nat) (hr : r < 8) : SlabLin :=
  SlabLin.shift s (.rsm ⟨r, by omega⟩ 0 ⟨3, ⟨7 - r, by omega⟩, 0⟩)

theorem topAt_bit (s r : Nat) (hr : r < 8) (w : Nat → BitVec 64) (q i : Nat) (hq : q < 4) (hi : i < 8) :
    ((topAt s r hr).eval w).getLsbD (8 * q + i) = (decide (i = 7 - r) && (w s).getLsbD (8 * q + 7)) := by
  rw [topAt, eval_shift, SlabShiftOp.getLsbD_eval _ _ _ (by omega)]
  have hm : (MaskCode.mk 3 ⟨7 - r, by omega⟩ 0).bit (8 * q + i) = decide (i = 7 - r) := by
    simp only [MaskCode.bit, MaskCode.period]
    congr 1; show ((8 * q + i + 64 - (7 - r)) % 8 ≤ 0) = _; apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h : i = 7 - r
  · simp only [h, decide_true, ↓reduceIte, Option.elim, Bool.true_and]
    congr 1; show (min (8 * q + (7 - r) + 0) 63 + r) % 64 = 8 * q + 7; omega
  · simp [h]

/-- The bytes of `X` that the mask `H` marks are plain. -/
def plainCheck (X H : Src) (m : Nat) : G Unit := do
  let y ← words m fun b j => [.row (SlabAndRow.eqLin (SlabLin.word (b + j)) (X.lin j .id))]
  let c := fun k => SlabLin.const (BitVec.ofNat 64 k)
  let a ← words m fun b j => [.row (addRow1 (low7 X j) (c (96 * 0x01010101)) (low7D X j) (c (192 * 0x01010101)) (b + j))]
  let q ← words m fun b j => [.row (addRow1 ((low7 X j).xor (c (34 * 0x01010101))) (c (127 * 0x01010101))
    ((low7D X j).xor (c (68 * 0x01010101))) (c (254 * 0x01010101)) (b + j))]
  let e ← words m fun b j => [.row (addRow1 ((low7 X j).xor (c (92 * 0x01010101))) (c (127 * 0x01010101))
    ((low7D X j).xor (c (184 * 0x01010101))) (c (254 * 0x01010101)) (b + j))]
  emit ((List.range m).map fun j => .row
    ⟨(((topAt (a + j) 0 (by decide)).xor (topAt (q + j) 1 (by decide))).xor
        ((topAt (e + j) 2 (by decide)).xor (topAt (y + j) 3 (by decide)))).xor (c (224 * 0x01010101)),
      H.lin j .id, SlabLin.zero⟩)

theorem lane_xor (X : BitVec 64) (c q : Nat) (hc : c < 128) (hq : q < 4) :
    (X ^^^ BitVec.ofNat 64 (c * 0x01010101)).toNat / 2 ^ (8 * q) % 256 =
      (X.toNat / 2 ^ (8 * q) % 256) ^^^ c := by
  have h1 : (X ^^^ BitVec.ofNat 64 (c * 0x01010101)).toNat = X.toNat ^^^ (c * 0x01010101) := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (c * 0x01010101) / 2 ^ (8 * q) % 256 = c := by
    obtain h | h | h | h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · subst h; simpa using (rep_nat ⟨c, by omega⟩).2.2.2
    · subst h; exact (rep_nat ⟨c, by omega⟩).2.2.1
    · subst h; exact (rep_nat ⟨c, by omega⟩).2.1
    · subst h; exact (rep_nat ⟨c, by omega⟩).1
  rw [h1, show (256 : Nat) = 2 ^ 8 from rfl] at *
  apply Nat.eq_of_testBit_eq
  intro i
  have h3 := congrArg (·.testBit i) h2
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h3
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor] at h3 ⊢
  rw [← h3]
  cases decide (i < 8) <;> simp

theorem low7_lane (X : Src) (w : Nat → BitVec 64) (p : Nat) (h : (B w X p).toNat < 128) :
    ((low7 X (p / 4)).eval w).toNat / 2 ^ (8 * (3 - p % 4)) % 256 = (B w X p).toNat := by
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h8 : i < 8
  · rw [decide_eq_true h8, Bool.true_and]
    have e := low7_bit X (p / 4) w (i + 8 * (3 - p % 4)) (by omega)
    rw [show ((low7 X (p / 4)).eval w).toNat.testBit (i + 8 * (3 - p % 4)) =
      ((low7 X (p / 4)).eval w).getLsbD (i + 8 * (3 - p % 4)) from rfl, e]
    have hb := beByte_u_bit (X.val w (p / 4)) (p % 4) i hk4 h8
    rw [show (B w X p).toNat.testBit i = (B w X p).toBitVec.getLsbD i from rfl, B, hb, wbit, Nat.add_comm i]
    by_cases h7 : i = 7
    · subst h7
      have : (B w X p).toBitVec.getLsbD 7 = false := Nat.testBit_lt_two_pow h
      rw [B, hb, wbit] at this
      rw [this]; simp
    · rw [decide_eq_true (by omega), Bool.true_and]
  · rw [decide_eq_false h8, Bool.false_and]
    symm; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ i)))

theorem plainCheck_sound {T : Tables} {w : Nat → BitVec 64} (X H : Src) (m : Nat) (act : Nat → Bool)
    (hH : IsMask w H act m) :
    Sound T w (plainCheck X H m) fun _ => ∀ p, p < 4 * m → act p = true → Plain (B w X p) := by
  refine (words_sound _ _).bind fun y hy => ?_
  refine (words_sound _ _).bind fun a ha => ?_
  refine (words_sound _ _).bind fun q hq => ?_
  refine (words_sound _ _).bind fun e he => ?_
  refine (emit_sound _).weaken fun _ hc p hp hact => ?_
  have hj : p / 4 < m := by omega
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have ey := (eqLin_sat_iff w _ _).1 (hy _ hj _ (List.mem_singleton_self _))
  rw [eval_word, eval_src_id] at ey
  have dconst : ∀ k : Nat, (BitVec.ofNat 64 (2 * k)) = (BitVec.ofNat 64 k) <<< 1 := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have ea := addRow1_sound (w := w) (low7D_eval X (p / 4) w)
    (by simp only [eval_const]; exact dconst (96 * 0x01010101)) (ha _ hj _ (List.mem_singleton_self _))
  have xD : ∀ k, ((low7D X (p / 4)).xor (SlabLin.const (BitVec.ofNat 64 (2 * k)))).eval w =
      ((low7 X (p / 4)).xor (SlabLin.const (BitVec.ofNat 64 k))).eval w <<< 1 := fun k => by
    simp only [eval_xor, eval_const, low7D_eval, dconst, BitVec.shiftLeft_xor_distrib]
  have eq' := addRow1_sound (w := w) (xD (34 * 0x01010101))
    (by simp only [eval_const]; exact dconst (127 * 0x01010101)) (hq _ hj _ (List.mem_singleton_self _))
  have ee := addRow1_sound (w := w) (xD (92 * 0x01010101))
    (by simp only [eval_const]; exact dconst (127 * 0x01010101)) (he _ hj _ (List.mem_singleton_self _))
  simp only [eval_xor, eval_const] at ea eq' ee
  have l7 : ∀ r, r < 4 → ((low7 X (p / 4)).eval w).getLsbD (8 * r + 7) = false := fun r hr => by
    rw [low7_bit _ _ _ _ (by omega), decide_eq_false (by omega), Bool.false_and]
  have x7 : ∀ k : Nat, (∀ r, r < 4 → (BitVec.ofNat 64 (k * 0x01010101)).getLsbD (8 * r + 7) = false) → ∀ r, r < 4 →
      ((low7 X (p / 4)).eval w ^^^ BitVec.ofNat 64 (k * 0x01010101)).getLsbD (8 * r + 7) = false :=
    fun k hk r hr => by rw [BitVec.getLsbD_xor, l7 r hr, hk r hr]; rfl
  have sa := lane_add _ _ 96 (by decide) l7 ea (3 - p % 4) (by omega)
  have sq := lane_add _ _ 127 (by decide) (x7 34 (by decide)) eq' (3 - p % 4) (by omega)
  have se := lane_add _ _ 127 (by decide) (x7 92 (by decide)) ee (3 - p % 4) (by omega)
  rw [lane_xor _ _ _ (by decide) (by omega)] at sq se
  -- the checking row, at bits 7, 6, 5 and 4 of the byte
  have hr := andRow_eq (hc (.row _) (List.mem_map.2 ⟨p / 4, List.mem_range.2 hj, rfl⟩))
  have bitAt : ∀ i, i < 8 →
      (((((decide (i = 7) && (w (a + p / 4)).getLsbD (8 * (3 - p % 4) + 7)) ^^
        (decide (i = 6) && (w (q + p / 4)).getLsbD (8 * (3 - p % 4) + 7))) ^^
        ((decide (i = 5) && (w (e + p / 4)).getLsbD (8 * (3 - p % 4) + 7)) ^^
        (decide (i = 4) && (w (y + p / 4)).getLsbD (8 * (3 - p % 4) + 7)))) ^^
        (224 : UInt8).toBitVec.getLsbD i)) = false := by
    intro i hi
    have hb := congrArg (fun z => BitVec.getLsbD z (8 * (3 - p % 4) + i)) hr
    simp only [eval_zero, BitVec.getLsbD_zero, BitVec.getLsbD_and, eval_xor, eval_const, BitVec.getLsbD_xor,
      eval_src_id] at hb
    have hm := mask_bit hH p hp i hi
    rw [wbit] at hm
    rw [hm, hact, Bool.and_true, topAt_bit _ _ _ _ _ _ (by omega) hi, topAt_bit _ _ _ _ _ _ (by omega) hi,
      topAt_bit _ _ _ _ _ _ (by omega) hi, topAt_bit _ _ _ _ _ _ (by omega) hi] at hb
    have hrep := beByte_u_bit (rep 224) (p % 4) i hk4 hi
    rw [rep_byte _ _ hk4, wbit] at hrep
    rw [hrep]
    exact hb.symm
  have b7 := bitAt 7 (by decide); have b6 := bitAt 6 (by decide)
  have b5 := bitAt 5 (by decide); have b4 := bitAt 4 (by decide)
  have k7 : (224 : UInt8).toBitVec.getLsbD 7 = true := by decide
  have k6 : (224 : UInt8).toBitVec.getLsbD 6 = true := by decide
  have k5 : (224 : UInt8).toBitVec.getLsbD 5 = true := by decide
  have k4 : (224 : UInt8).toBitVec.getLsbD 4 = false := by decide
  simp only [k7, k6, k5, k4, sa, sq, se, ey, Nat.reduceEqDiff, decide_true, decide_false, Bool.true_and,
    Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.not_eq_false', decide_eq_true_eq] at b7 b6 b5 b4
  have hx : (B w X p).toNat < 128 := by
    have hb := beByte_u_bit (X.val w (p / 4)) (p % 4) 7 hk4 (by decide)
    rw [wbit, b4] at hb
    have hlt := (B w X p).toNat_lt
    apply Nat.lt_of_not_le
    intro hge
    have : (B w X p).toNat.testBit 7 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
    rw [show (B w X p).toNat.testBit 7 = (B w X p).toBitVec.getLsbD 7 from rfl, B, hb] at this
    cases this
  rw [low7_lane X w p hx] at b7 b6 b5
  refine ⟨by omega, hx, fun h => ?_, fun h => ?_⟩
  · rw [h] at b6; exact absurd b6 (by decide)
  · rw [h] at b5; exact absurd b5 (by decide)

/-! ## SHA-256 with the last block chosen -/

theorem chainInsts_mono : ∀ (n m : Nat) (hv mw : Nat → Nat) (ob : Nat), n ≤ m →
    ∀ x ∈ chainInsts hv mw ob n, x ∈ chainInsts hv mw ob m
  | 0, _, _, _, _, _ => fun _ h => nomatch h
  | n + 1, 0, _, _, _, h => by omega
  | n + 1, m + 1, hv, mw, ob, h => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (chainInsts_mono n m _ _ _ (by omega) x hx)

/-- `K` chained compressions from the chaining words `hv` over the message words from `M`, and the
eight words the mask words `S` select among their outputs. -/
def hashSel (hv : Nat → Nat) (M K : Nat) (S : Nat → Nat) : G Nat := do
  let ob ← words (8 * K) fun _ _ => []
  emit ((chainInsts hv (M + ·) ob K).map .sha)
  loop (fun j a => words 8 fun b i =>
    [.row (muxRow (SlabLin.word (S j)) (SlabLin.word (ob + 8 * j + i)) (SlabLin.word (a + i)) (SlabLin.word (b + i)))]) K ob

theorem hashSel_sound {T : Tables} {w : Nat → BitVec 64} (hv : Nat → Nat) (M K J : Nat) (S : Nat → Nat)
    (H : Vector UInt32 8) (hH : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = H[i]) (hJ : J < K)
    (hS : ∀ j, j < K → w (S j) = if j = J then BitVec.allOnes 64 else 0#64) :
    Sound T w (hashSel hv M K S) fun a =>
      ∀ (i : Nat) (_ : i < 8), u (w (a + i)) = (iterW (fun j => u (w (M + j))) (J + 1) H)[i] := by
  refine (words_sound _ _).bind fun ob _ => ?_
  refine (emit_sound _).bind fun _ hs => ?_
  have hc := chain_sound w J hv (M + ·) ob H (fun x hx =>
    hs (.sha x) (List.mem_map.2 ⟨x, chainInsts_mono _ _ _ _ _ (by omega) x hx, rfl⟩)) hH
  refine (loop_sound _ (fun j a => J < j → ∀ (i : Nat) (_ : i < 8),
    u (w (a + i)) = (iterW (fun j => u (w (M + j))) (J + 1) H)[i]) ob
    (fun h => absurd h (by omega)) K fun j a hj ha => ?_).weaken fun a h => h hJ
  refine (words_sound _ _).weaken fun b hb hlt i hi => ?_
  have e : w (b + i) = if j = J then w (ob + 8 * j + i) else w (a + i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hm := muxRow_bit (hb i hi _ (List.mem_singleton_self _)) k hk
    rw [eval_word, eval_word, eval_word, eval_word, hS j hj] at hm
    rw [hm]
    by_cases h : j = J
    · simp only [h, ↓reduceIte, allOnes_bit k hk]
    · simp [h]
  by_cases h : j = J
  · subst h
    rw [e, ite_eq_left rfl]; exact hc i hi
  · rw [e, ite_eq_right h]; exact ha (by omega) i hi

theorem iterW_add : ∀ (a b : Nat) (f : Nat → UInt32) (H : Vector UInt32 8),
    iterW f (a + b) H = iterW (fun j => f (16 * a + j)) b (iterW f a H)
  | 0, b, f, H => by simp [iterW]
  | a + 1, b, f, H => by
    rw [show a + 1 + b = (a + b) + 1 by omega, iterW, iterW_add a b, iterW]
    congr 1
    funext j
    rw [show 16 * (a + 1) + j = 16 + (16 * a + j) by omega]

/-- **SHA-256 from a public midstate.** `pre` is the words of `a` whole blocks hashed outside; the
`L` message bytes after them end inside the `n` blocks of `f`, which carry the padding of the whole
message. -/
theorem sha256_midstate (pre f : Nat → UInt32) (a n L : Nat) (hn : a + n = (64 * a + L + 8) / 64 + 1)
    (hpad : ∀ p, L ≤ p → p < 64 * n → (stream f (16 * n)).getD p 0 = padByte (64 * a + L) (a + n) (64 * a + p)) :
    sha256 (stream pre (16 * a) ++ (stream f (16 * n)).take L) =
      digestBytes (iterW f n (iterW pre a shaH0)) := by
  let g : Nat → UInt32 := fun j => if j < 16 * a then pre j else f (j - 16 * a)
  have hg1 : stream g (16 * a) = stream pre (16 * a) :=
    stream_congr _ fun j hj => by simp [g, hj]
  have hg2 : (fun j => g (16 * a + j)) = f := by
    funext j; simp [g, show ¬ 16 * a + j < 16 * a by omega]
  have hs : stream g (16 * (a + n)) = stream pre (16 * a) ++ stream f (16 * n) := by
    rw [show 16 * (a + n) = 16 * a + 16 * n by omega, stream_add, hg1, hg2]
  have hl : (stream pre (16 * a)).length = 64 * a := by rw [length_stream]; omega
  have hp : ∀ p, 64 * a + L ≤ p → p < 64 * (a + n) →
      (stream g (16 * (a + n))).getD p 0 = padByte (64 * a + L) (a + n) p := by
    intro p h1 h2
    rw [hs, PanZk.Zkvm.Sha256XorAnd.getD_append_right (by omega), hl, hpad _ (by omega) (by omega)]
    congr 1; omega
  have := sha256_of_stream g (64 * a + L) (a + n) hn hp
  rw [hs, List.take_append, List.take_of_length_le (by omega), hl, show 64 * a + L - 64 * a = L by omega] at this
  rw [this, iterW_add, hg2]
  congr 2
  rw [← sha256Iter_stream, ← sha256Iter_stream, hg1]

#assert_std_axioms window_sound b64Dec_sound number_sound plainCheck_sound hashSel_sound sha256_midstate

end PanZk.Passkey.VcGadgets
