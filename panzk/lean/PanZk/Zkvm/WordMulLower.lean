import PanZk.Zkvm.WordCompile

/-! # `PanZk.Zkvm.WordMulLower` — multiplication rows as AND rows

`MulLower.rows r b` are AND rows over the `mulWords` words from `b` that hold exactly when the
`IntMul64Row` `r`, `lhs · rhs = lo + 2^64 · hi`, does:

* the four operands as words `A, B, L, H`, and the 32-bit halves `a₀ = A &&& (2^32 - 1)`,
  `a₁ = A >>> 32`;
* for every bit `q` of `B` the word `u_q = B <<< (63 - q)`, whose `sar 63` is all ones exactly
  when bit `q` of `B` is set;
* for each of the four half products `aᵢ · bⱼ` (`bⱼ` the `j`-th 32-bit half of `B`), the 32
  shifted partial products `t_k = (aᵢ <<< k) &&& sar63 u_(32 j + k)` and the 31 one-row
  additions (`Add64Eq`) accumulating them; no sum leaves 64 bits, so the last one is the
  product `aᵢ · bⱼ`;
* the column sums of the four products in 32-bit limbs, each limb checked against the halves of
  `L` and `H`.

`MulLower.rows_sound`: every assignment satisfying the rows of a multiplication row satisfies
that row. -/

namespace PanZk.Zkvm.WordCompile

set_option autoImplicit false

/-! ## The rows of one multiplication -/

/-- Words of `MulLower.rows` per multiplication row. -/
def mulWords : Nat := 338

/-- `2 ^ 32 - 1`. -/
def mask32 : BitVec 64 := 0xffffffff#64

namespace MulLower

/-- Word `i` shifted by `op`. -/
@[reducible] def sh (i : Nat) (op : ShiftOp) : WordLin := WordLin.shift i op

/-- `w s = w x + w y` as one row: `Add64Eq (w x) (w y) (w s)`. -/
def addRow (x y s : Nat) : WordAndRow :=
  ⟨⟨0#64, [(y, .sll 1), (s, .sll 1)]⟩, ⟨0#64, [(x, .sll 1), (s, .sll 1)]⟩,
   ⟨0#64, [(x, .sll 1), (y, .sll 1), (s, .sll 1), (x, .id), (y, .id), (s, .id)]⟩⟩

/-- `w d = (w x) &&& c` as one row. -/
def maskRow (x : Nat) (c : BitVec 64) (d : WordLin) : WordAndRow :=
  ⟨WordLin.word x, WordLin.const c, d⟩

/-- The low 32 bits of `w x` and `w y` agree: `(w x ^^^ w y) &&& mask32 = 0`. -/
def lowRow (x y : Nat) : WordAndRow :=
  ⟨(WordLin.word x).xor (WordLin.word y), WordLin.const mask32, WordLin.zero⟩

/-! Offsets of the words of one multiplication, from its first word. -/

def oA : Nat := 0
def oB : Nat := 1
def oL : Nat := 2
def oH : Nat := 3
/-- `a₀`, `a₁`: the halves of `A`. -/
def oHalf (i : Nat) : Nat := 4 + i
/-- `u_q = B <<< (63 - q)`. -/
def oU (q : Nat) : Nat := 6 + q
/-- Partial product `k` of product `p = 2 i + j`. -/
def oT (p k : Nat) : Nat := 70 + 32 * p + k
/-- Running sum after partial product `k ≥ 1` of product `p`; after partial product `0` it is
    `oT p 0`. -/
def oS (p k : Nat) : Nat := if k = 0 then oT p 0 else 198 + 31 * p + (k - 1)
/-- The product `p`. -/
def oP (p : Nat) : Nat := oS p 31
/-- Low and high halves of the products. -/
def oLo (p : Nat) : Nat := 322 + p
def oHi (p : Nat) : Nat := 326 + p
def oX1 : Nat := 330
def oY1 : Nat := 331
def oC1 : Nat := 332
def oX2 : Nat := 333
def oY2 : Nat := 334
def oZ2 : Nat := 335
def oC2 : Nat := 336
def oX3 : Nat := 337

/-- The operands as words, and the halves of `A`. -/
def opRows (r : IntMul64Row) (b : Nat) : List WordAndRow :=
  [ .eqLin (.word (b + oA)) r.lhs, .eqLin (.word (b + oB)) r.rhs,
    .eqLin (.word (b + oL)) r.lo, .eqLin (.word (b + oH)) r.hi,
    maskRow (b + oA) mask32 (.word (b + oHalf 0)),
    .eqLin (.word (b + oHalf 1)) (sh (b + oA) (.srl 32)) ]

/-- `u_q = B <<< (63 - q)`. -/
def uRow (b q : Nat) : WordAndRow :=
  .eqLin (.word (b + oU q)) (sh (b + oB) (.sll (UInt8.ofNat (63 - q))))

/-- Partial product `k` of product `p`: `aᵢ <<< k` where bit `32 j + k` of `B` is set. -/
def tRow (b p k : Nat) : WordAndRow :=
  ⟨sh (b + oHalf (p / 2)) (.sll (UInt8.ofNat k)), sh (b + oU (32 * (p % 2) + k)) (.sar 63),
   .word (b + oT p k)⟩

/-- The running sum of product `p` after partial product `k + 1`. -/
def sRow (b p k : Nat) : WordAndRow := addRow (b + oS p k) (b + oT p (k + 1)) (b + oS p (k + 1))

def loRow (b p : Nat) : WordAndRow := maskRow (b + oP p) mask32 (.word (b + oLo p))

def hiRow (b p : Nat) : WordAndRow := .eqLin (.word (b + oHi p)) (sh (b + oP p) (.srl 32))

/-- The column sums against the halves of `L` and `H`. -/
def colRows (b : Nat) : List WordAndRow :=
  [ addRow (b + oHi 0) (b + oLo 1) (b + oX1), addRow (b + oX1) (b + oLo 2) (b + oY1),
    lowRow (b + oP 0) (b + oL),
    maskRow (b + oY1) mask32 (sh (b + oL) (.srl 32)),
    .eqLin (.word (b + oC1)) (sh (b + oY1) (.srl 32)),
    addRow (b + oC1) (b + oHi 1) (b + oX2), addRow (b + oX2) (b + oHi 2) (b + oY2),
    addRow (b + oY2) (b + oLo 3) (b + oZ2),
    lowRow (b + oZ2) (b + oH),
    .eqLin (.word (b + oC2)) (sh (b + oZ2) (.srl 32)),
    addRow (b + oC2) (b + oHi 3) (b + oX3),
    .eqLin (.word (b + oX3)) (sh (b + oH) (.srl 32)) ]

/-- The AND rows of the multiplication row `r` with its words from `b`. -/
def rows (r : IntMul64Row) (b : Nat) : List WordAndRow :=
  opRows r b ++ (List.range 64).map (uRow b) ++
  (List.range 4).flatMap (fun p => (List.range 32).map (tRow b p)) ++
  (List.range 4).flatMap (fun p => (List.range 31).map (sRow b p)) ++
  (List.range 4).map (loRow b) ++ (List.range 4).map (hiRow b) ++ colRows b

theorem rows_sat_iff (r : IntMul64Row) (b : Nat) (w : Nat → BitVec 64) :
    (∀ row ∈ rows r b, row.Sat w) ↔
      (∀ row ∈ opRows r b, row.Sat w) ∧ (∀ q < 64, (uRow b q).Sat w) ∧
      (∀ p < 4, ∀ k < 32, (tRow b p k).Sat w) ∧ (∀ p < 4, ∀ k < 31, (sRow b p k).Sat w) ∧
      (∀ p < 4, (loRow b p).Sat w) ∧ (∀ p < 4, (hiRow b p).Sat w) ∧
      (∀ row ∈ colRows b, row.Sat w) := by
  simp only [rows, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_range, and_assoc]

/-! ## Evaluating the rows' pieces -/

@[simp] theorem eval_word' (i : Nat) (w : Nat → BitVec 64) : (WordLin.word i).eval w = w i := by
  simp [WordLin.word, WordLin.eval, ShiftOp.eval]

@[simp] theorem eval_const' (c : BitVec 64) (w : Nat → BitVec 64) : (WordLin.const c).eval w = c := by
  simp [WordLin.const, WordLin.eval]

theorem eval_sh (i : Nat) (op : ShiftOp) (w : Nat → BitVec 64) : (sh i op).eval w = op.eval (w i) := by
  simp [sh, WordLin.shift, WordLin.eval]

theorem sll_eval (k : Nat) (hk : k < 64) (x : BitVec 64) : (ShiftOp.sll (UInt8.ofNat k)).eval x = x <<< k := by
  have : (UInt8.ofNat k).toNat = k := by
    change (BitVec.ofNat 8 k).toNat = k
    rw [BitVec.toNat_ofNat]; omega
  simp only [ShiftOp.eval, this]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

theorem srl32_eval (x : BitVec 64) : (ShiftOp.srl 32).eval x = x >>> 32 := by
  simp [ShiftOp.eval]

theorem sar63_eval (x : BitVec 64) : (ShiftOp.sar 63).eval x = x.sshiftRight 63 := by
  simp [ShiftOp.eval]

theorem addRow_sat (x y s : Nat) (w : Nat → BitVec 64) :
    (addRow x y s).Sat w ↔ Add64Eq (w x) (w y) (w s) := by
  have e : ∀ v : BitVec 64, (ShiftOp.sll 1).eval v = v <<< 1 := fun v => sll_eval 1 (by decide) v
  have i : ∀ v : BitVec 64, ShiftOp.id.eval v = v := fun _ => rfl
  simp only [WordAndRow.Sat, addRow, WordLin.eval, List.foldl, e, i, Add64Eq,
    BitVec.zero_xor, BitVec.shiftLeft_xor_distrib]
  constructor <;> intro h <;> (rw [← h]; ac_rfl)

theorem maskRow_sat (x : Nat) (c : BitVec 64) (d : WordLin) (w : Nat → BitVec 64) :
    (maskRow x c d).Sat w ↔ (w x &&& c) = d.eval w := by
  rw [WordAndRow.sat_iff]; simp [maskRow]

theorem toNat_and_mask32 (x : BitVec 64) : (x &&& mask32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]
  have : mask32.toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_srl32 (x : BitVec 64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lowRow_sat (x y : Nat) (w : Nat → BitVec 64) :
    (lowRow x y).Sat w ↔ (w x).toNat % 2 ^ 32 = (w y).toNat % 2 ^ 32 := by
  rw [WordAndRow.sat_iff]
  simp only [lowRow, WordLin.eval_xor, eval_word', eval_const', WordLin.eval_zero]
  rw [← toNat_and_mask32, ← toNat_and_mask32, ← BitVec.toNat_eq]
  have key : ∀ a b : BitVec 64, ((a ^^^ b) &&& mask32 = 0#64) ↔ (a &&& mask32 = b &&& mask32) := by
    intro a b
    have d : (a ^^^ b) &&& mask32 = (a &&& mask32) ^^^ (b &&& mask32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases mask32.getLsbD i <;> rfl
    rw [d, bitvec_xor_eq_zero_iff]
  exact key _ _


/-! ## Arithmetic of the pieces -/

/-- `sar 63` of `B <<< (63 - q)` is the mask of bit `q` of `B`. -/
theorem bitMask (B : BitVec 64) (q : Nat) (hq : q < 64) :
    (B <<< (63 - q)).sshiftRight 63 = if B.getLsbD q then BitVec.allOnes 64 else 0#64 := by
  rw [sar63_eq_mask, BitVec.getLsbD_shiftLeft]
  have e : 63 - (63 - q) = q := by omega
  simp only [e, show (63 : Nat) < 64 by decide, show ¬ (63 < 63 - q) by omega, decide_true,
    decide_false, Bool.not_false, Bool.true_and]

/-- A shifted partial product. -/
theorem partial_toNat (a B : BitVec 64) (ha : a.toNat < 2 ^ 32) (q k : Nat) (hq : q < 64)
    (hk : k < 32) :
    ((a <<< k) &&& (B <<< (63 - q)).sshiftRight 63).toNat =
      if B.getLsbD q then a.toNat * 2 ^ k else 0 := by
  rw [bitMask B q hq]
  cases B.getLsbD q
  · simp
  · simp only [ite_true, BitVec.and_allOnes, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    calc a.toNat * 2 ^ k < 2 ^ 32 * 2 ^ 32 := by
          apply Nat.mul_lt_mul_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_pos (by decide))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]

theorem mod_two_pow_succ' (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + (if x.testBit k then 2 ^ k else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : x / 2 ^ k % 2 = 1
  · simp [h]
  · have h0 : x / 2 ^ k % 2 = 0 := by omega
    simp [h0]

/-- Bit `32 j + k` of `B` is bit `k` of its `j`-th half. -/
theorem bit_half (B : BitVec 64) (j k : Nat) (hk : k < 32) :
    B.getLsbD (32 * j + k) = (B.toNat / 2 ^ (32 * j) % 2 ^ 32).testBit k := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat]
  simp [hk, Nat.add_comm]

theorem toNat_add_of_lt (x y : BitVec 64) (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]


/-! ## One multiplication: soundness -/

theorem expand (a0 a1 b0 b1 : Nat) :
    (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) =
      a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
  grind

/-- The value of product `p`'s running sum after partial product `k`, from the rows. -/
theorem sum_toNat (b p : Nat) (w : Nat → BitVec 64) (ai bj : Nat)
    (ha : ai < 2 ^ 32) (hb : bj < 2 ^ 32)
    (ht : ∀ k < 32, (w (b + oT p k)).toNat = if bj.testBit k then ai * 2 ^ k else 0)
    (hs : ∀ k < 31, (sRow b p k).Sat w) :
    ∀ k ≤ 31, (w (b + oS p k)).toNat = ai * (bj % 2 ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [show oS p 0 = oT p 0 from rfl, ht 0 (by decide), mod_two_pow_succ' bj 0]
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add]
    split <;> simp
  | succ k ih =>
    intro hk
    have hsum := add64_sound ((addRow_sat _ _ _ w).1 (hs k (by omega)))
    have hprev := ih (by omega)
    have htk := ht (k + 1) (by omega)
    have hbound : ai * (bj % 2 ^ (k + 2)) < 2 ^ 64 := by
      have h1 : bj % 2 ^ (k + 2) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb
      calc ai * (bj % 2 ^ (k + 2)) < 2 ^ 32 * 2 ^ 32 :=
            Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt h1) (by decide)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]
    have hsplit : ai * (bj % 2 ^ (k + 2)) =
        ai * (bj % 2 ^ (k + 1)) + (if bj.testBit (k + 1) then ai * 2 ^ (k + 1) else 0) := by
      rw [mod_two_pow_succ' bj (k + 1), Nat.mul_add]
      split <;> simp
    rw [hsum, toNat_add_of_lt _ _ (by rw [hprev, htk, ← hsplit]; exact hbound), hprev, htk, ← hsplit]

/-- **Soundness of one multiplication's rows.** Every assignment satisfying `rows r b`
    satisfies `r`. -/
theorem rows_sound (r : IntMul64Row) (b : Nat) (w : Nat → BitVec 64)
    (h : ∀ row ∈ rows r b, row.Sat w) : r.Sat w := by
  obtain ⟨hop, hu, ht, hs, hlo, hhi, hcol⟩ := (rows_sat_iff r b w).1 h
  simp only [opRows, colRows, List.forall_mem_cons] at hop hcol
  obtain ⟨hA, hB, hL, hH, ha0, ha1, -⟩ := hop
  obtain ⟨hX1, hY1, hc0, hc1, hC1, hX2, hY2, hZ2, hc2, hC2, hX3, hc3, -⟩ := hcol
  simp only [WordAndRow.sat_eqLin_iff, eval_word', eval_sh, srl32_eval] at hA hB hL hH ha1 hC1 hC2 hc3
  rw [maskRow_sat, eval_word'] at ha0
  rw [maskRow_sat, eval_sh, srl32_eval] at hc1
  rw [lowRow_sat] at hc0 hc2
  have hX1 := add64_sound ((addRow_sat _ _ _ w).1 hX1)
  have hY1 := add64_sound ((addRow_sat _ _ _ w).1 hY1)
  have hX2 := add64_sound ((addRow_sat _ _ _ w).1 hX2)
  have hY2 := add64_sound ((addRow_sat _ _ _ w).1 hY2)
  have hZ2 := add64_sound ((addRow_sat _ _ _ w).1 hZ2)
  have hX3 := add64_sound ((addRow_sat _ _ _ w).1 hX3)
  -- The halves of `A` and the words `u_q`.
  have a0N : (w (b + oHalf 0)).toNat = (w (b + oA)).toNat % 2 ^ 32 := by
    rw [← ha0, toNat_and_mask32]
  have a1N : (w (b + oHalf 1)).toNat = (w (b + oA)).toNat / 2 ^ 32 := by
    rw [ha1, toNat_srl32]
  have hA64 := (w (b + oA)).isLt
  have hB64 := (w (b + oB)).isLt
  have half_lt : ∀ i < 2, (w (b + oHalf i)).toNat < 2 ^ 32 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [a0N]; exact Nat.mod_lt _ (by decide)
    · rw [a1N]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_add]; exact hA64)
  have uV : ∀ q < 64, w (b + oU q) = w (b + oB) <<< (63 - q) := by
    intro q hq
    have := (WordAndRow.sat_eqLin_iff _ _ w).1 (hu q hq)
    rw [eval_word', eval_sh, sll_eval _ (by omega)] at this
    exact this
  -- Each partial product.
  have tN : ∀ p < 4, ∀ k < 32, (w (b + oT p k)).toNat =
      if ((w (b + oB)).toNat / 2 ^ (32 * (p % 2)) % 2 ^ 32).testBit k
      then (w (b + oHalf (p / 2))).toNat * 2 ^ k else 0 := by
    intro p hp k hk
    have hrow := (WordAndRow.sat_iff _ w).1 (ht p hp k hk)
    simp only [tRow, eval_sh, eval_word', sll_eval k (by omega), sar63_eval] at hrow
    rw [← hrow, uV _ (by omega), partial_toNat _ _ (half_lt _ (by omega)) _ k (by omega) hk,
      bit_half _ _ _ hk]
  -- Each product.
  have pN : ∀ p < 4, (w (b + oP p)).toNat =
      (w (b + oHalf (p / 2))).toNat * ((w (b + oB)).toNat / 2 ^ (32 * (p % 2)) % 2 ^ 32) := by
    intro p hp
    have := sum_toNat b p w _ _ (half_lt _ (by omega)) (Nat.mod_lt _ (by decide)) (tN p hp)
      (hs p hp) 31 (by decide)
    rw [show oP p = oS p 31 from rfl, this, Nat.mod_mod_of_dvd _ (by decide)]
  have loN : ∀ p < 4, (w (b + oLo p)).toNat = (w (b + oP p)).toNat % 2 ^ 32 := by
    intro p hp
    have := (maskRow_sat _ _ _ w).1 (hlo p hp)
    rw [eval_word'] at this
    rw [← this, toNat_and_mask32]
  have hiN : ∀ p < 4, (w (b + oHi p)).toNat = (w (b + oP p)).toNat / 2 ^ 32 := by
    intro p hp
    have := (WordAndRow.sat_eqLin_iff _ _ w).1 (hhi p hp)
    rw [eval_word', eval_sh, srl32_eval] at this
    rw [this, toNat_srl32]
  -- Name the numbers.
  have p0 := pN 0 (by decide); have p1 := pN 1 (by decide)
  have p2 := pN 2 (by decide); have p3 := pN 3 (by decide)
  simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    show 1 / 2 = 0 from rfl, show 2 / 2 = 1 from rfl, show 3 / 2 = 1 from rfl,
    show 1 % 2 = 1 from rfl, show 2 % 2 = 0 from rfl, show 3 % 2 = 1 from rfl, Nat.mul_one] at p0 p1 p2 p3
  rw [a0N] at p0 p1; rw [a1N] at p2 p3
  have lo1 := loN 1 (by decide); have lo2 := loN 2 (by decide); have lo3 := loN 3 (by decide)
  have hi0 := hiN 0 (by decide); have hi1 := hiN 1 (by decide)
  have hi2 := hiN 2 (by decide); have hi3 := hiN 3 (by decide)
  have hLo32 : (w (b + oL) >>> 32).toNat < 2 ^ 32 := by
    rw [toNat_srl32]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_add]; exact (w _).isLt)
  have cY1 := congrArg BitVec.toNat hc1
  rw [toNat_and_mask32, toNat_srl32] at cY1
  have cC1 := congrArg BitVec.toNat hC1
  rw [toNat_srl32] at cC1
  have cC2 := congrArg BitVec.toNat hC2
  rw [toNat_srl32] at cC2
  have cX3 := congrArg BitVec.toNat hc3
  rw [toNat_srl32] at cX3
  show (r.lhs.eval w).toNat * (r.rhs.eval w).toNat = (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat
  rw [← hA, ← hB, ← hL, ← hH]
  -- Generalize the products and run the column arithmetic.
  have eA : (w (b + oA)).toNat = (w (b + oA)).toNat % 2 ^ 32 + 2 ^ 32 * ((w (b + oA)).toNat / 2 ^ 32) :=
    (Nat.mod_add_div _ _).symm
  have eB : (w (b + oB)).toNat = (w (b + oB)).toNat % 2 ^ 32 + 2 ^ 32 * ((w (b + oB)).toNat / 2 ^ 32 % 2 ^ 32) := by
    have : (w (b + oB)).toNat / 2 ^ 32 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_add]; exact hB64)
    rw [Nat.mod_eq_of_lt this]; exact (Nat.mod_add_div _ _).symm
  rw [eA, eB, expand]
  generalize (w (b + oA)).toNat % 2 ^ 32 * ((w (b + oB)).toNat % 2 ^ 32) = P0 at *
  generalize (w (b + oA)).toNat % 2 ^ 32 * ((w (b + oB)).toNat / 2 ^ 32 % 2 ^ 32) = P1 at *
  generalize (w (b + oA)).toNat / 2 ^ 32 * ((w (b + oB)).toNat % 2 ^ 32) = P2 at *
  generalize (w (b + oA)).toNat / 2 ^ 32 * ((w (b + oB)).toNat / 2 ^ 32 % 2 ^ 32) = P3 at *
  have bP : ∀ p < 4, (w (b + oP p)).toNat < 2 ^ 64 := fun p _ => (w _).isLt
  have bLo : ∀ p < 4, (w (b + oLo p)).toNat < 2 ^ 32 := fun p hp => by
    rw [loN p hp]; exact Nat.mod_lt _ (by decide)
  have bHi : ∀ p < 4, (w (b + oHi p)).toNat < 2 ^ 32 := fun p hp => by
    rw [hiN p hp]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_add]; exact bP p hp)
  have x1 : (w (b + oX1)).toNat = (w (b + oHi 0)).toNat + (w (b + oLo 1)).toNat := by
    rw [hX1, toNat_add_of_lt]; have := bHi 0 (by decide); have := bLo 1 (by decide); omega
  have y1 : (w (b + oY1)).toNat = (w (b + oX1)).toNat + (w (b + oLo 2)).toNat := by
    rw [hY1, toNat_add_of_lt]; have := bHi 0 (by decide); have := bLo 1 (by decide)
    have := bLo 2 (by decide); omega
  have bC1 : (w (b + oC1)).toNat < 2 ^ 32 := by rw [cC1]; omega
  have x2 : (w (b + oX2)).toNat = (w (b + oC1)).toNat + (w (b + oHi 1)).toNat := by
    rw [hX2, toNat_add_of_lt]; have := bHi 1 (by decide); omega
  have y2 : (w (b + oY2)).toNat = (w (b + oX2)).toNat + (w (b + oHi 2)).toNat := by
    rw [hY2, toNat_add_of_lt]; have := bHi 1 (by decide); have := bHi 2 (by decide); omega
  have z2 : (w (b + oZ2)).toNat = (w (b + oY2)).toNat + (w (b + oLo 3)).toNat := by
    rw [hZ2, toNat_add_of_lt]; have := bHi 1 (by decide); have := bHi 2 (by decide)
    have := bLo 3 (by decide); omega
  have x3 : (w (b + oX3)).toNat = (w (b + oC2)).toNat + (w (b + oHi 3)).toNat := by
    rw [hX3, toNat_add_of_lt]; have := bHi 3 (by decide); rw [cC2]; omega
  have hL64 := (w (b + oL)).isLt
  have hH64 := (w (b + oH)).isLt
  omega

-- One multiplication is 342 AND rows over 338 new words.
#guard (rows ⟨.zero, .zero, .zero, .zero⟩ 0).length = 342

end MulLower

end PanZk.Zkvm.WordCompile
