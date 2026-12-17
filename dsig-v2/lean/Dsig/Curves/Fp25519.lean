import Dsig.Curves.Limbs

/-!
# `Dsig.Curves.Fp25519` — multiplication modulo `2^255 - 19` as an `SLBC` fragment

`fieldMul a b base` multiplies two field elements held as four 64-bit words each (any value below
`2^256`, so inputs need not be reduced) and leaves a product congruent modulo `p = 2^255 - 19` in
four fresh words, again below `2^256`. It uses four wide multiplication rows (the schoolbook
product of two 128-bit limbs each: four `IntMulCo` slots at their full width), carry chains for
the 512-bit sum, and the shape of `p` for the reduction: `2^256 ≡ 38 (mod p)`, and
`38 x = 2^5 x + 2^2 x + 2 x` is shifts and additions, so the reduction needs no quotient and no
multiplication row.

`fieldMul_sound`: every witness trace on which the fragment's rows hold has
`val out ≡ val a * val b (mod p)`. The words of `out` are `fieldMulOut base`.
-/

namespace Dsig.Curves.Fp25519

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves

set_option autoImplicit false

/-- The field prime. -/
def p : Nat := 2 ^ 255 - 19

def W (i : Nat) : SlabLin := SlabLin.word i
def Z : SlabLin := SlabLin.zero

/-- Value of four words. -/
def val4 (w : Nat → BitVec 64) (x0 x1 x2 x3 : Nat) : Nat := limbVal w [W x0, W x1, W x2, W x3]

/-! ## Layout (offsets from `base`) -/

/-- Word `k` of the product of limb `i` of `a` and limb `j` of `b`: `base + 8 i + 4 j + k`. -/
def pIdx (base i j : Nat) : Nat := base + 8 * i + 4 * j

/-- The four limbs of that product. -/
def pLimbs (base i j : Nat) : List SlabLin :=
  [W (pIdx base i j), W (pIdx base i j + 1), W (pIdx base i j + 2), W (pIdx base i j + 3)]

/-- Number of words one `fieldMul` uses, from `base`. -/
def fieldMulWords : Nat := 66

/-- The output words of `fieldMul … base`. -/
def fieldMulOut (base : Nat) : List Nat := [base + 62, base + 63, base + 64, base + 65]

/-! ## Stage A: the four products of 128-bit limbs -/

def products (a b : List Nat) (base : Nat) : Piece :=
  ((List.range 2).flatMap fun i => (List.range 2).map fun j => (i, j)).foldr
    (fun ij acc => widePiece (a.getD (2 * ij.1) 0) (a.getD (2 * ij.1 + 1) 0) (b.getD (2 * ij.2) 0)
      (b.getD (2 * ij.2 + 1) 0) (pIdx base ij.1 ij.2) ++ acc) Piece.empty

/-! ## Stage B: the 512-bit product `T = P00 + 2^128 (P01 + P10) + 2^256 P11` -/

/-- `U = P01 + P10`, five limbs (the fifth is the carry). -/
def uChain (base : Nat) : Piece × List SlabLin × SlabLin :=
  adcChain (pLimbs base 0 1) (pLimbs base 1 0) Z (base + 16)
def uLimbs (base : Nat) : List SlabLin := (uChain base).2.1 ++ [(uChain base).2.2]

def acc1 (base : Nat) : Piece × List SlabLin :=
  addChain ((pLimbs base 0 0 ++ [Z, Z, Z]).drop 2 ++ [Z]) (uLimbs base) (base + 20)
def T1 (base : Nat) : List SlabLin := (pLimbs base 0 0 ++ [Z, Z, Z]).take 2 ++ (acc1 base).2

def acc2 (base : Nat) : Piece × List SlabLin :=
  addChain ((T1 base).drop 4 ++ [Z]) (pLimbs base 1 1) (base + 26)
def T2 (base : Nat) : List SlabLin := (T1 base).take 4 ++ (acc2 base).2

/-- The ninth limb of `T2` is zero. -/
def topZero (base : Nat) : Piece := ⟨[SlabAndRow.eqLin ((T2 base).getD 8 Z) Z], [], []⟩

/-- `T`, eight limbs. -/
def T3 (base : Nat) : List SlabLin := (T2 base).take 8

/-! ## Stage C: reduction using `2^256 ≡ 38` -/

/-- `TH`, the high four limbs of `T`, copied into the words `base + 31 .. base + 34`. -/
def thIdx (base : Nat) : List Nat := [base + 31, base + 32, base + 33, base + 34]
def matTH (base : Nat) : Piece := matPiece ((T3 base).drop 4) (base + 31)

/-- `V = TL + 32 TH + 4 TH + 2 TH` (five limbs). -/
def v1 (base : Nat) : Piece × List SlabLin :=
  addChain ((T3 base).take 4 ++ [Z]) (shlLimbs 5 (thIdx base)) (base + 35)
def v2 (base : Nat) : Piece × List SlabLin := addChain (v1 base).2 (shlLimbs 2 (thIdx base)) (base + 40)
def v3 (base : Nat) : Piece × List SlabLin := addChain (v2 base).2 (shlLimbs 1 (thIdx base)) (base + 45)

/-- `t`, the top limb of `V`, copied into word `base + 50` and bounded by `t < 2^58`. -/
def tIdx (base : Nat) : Nat := base + 50
def matT (base : Nat) : Piece :=
  matPiece ((v3 base).2.drop 4) (tIdx base) ++
    ⟨[SlabAndRow.eqLin (SlabLin.shift (tIdx base) (.srl 58)) Z], [], []⟩

/-- `u = 32 t + 4 t + 2 t`. -/
def u1 (base : Nat) : Piece × List SlabLin := addChain [shlW 5 (tIdx base)] [shlW 2 (tIdx base)] (base + 51)
def u2 (base : Nat) : Piece × List SlabLin := addChain (u1 base).2 [shlW 1 (tIdx base)] (base + 52)

/-- `W = VL + u`, carry out `c` kept (`0` or `1`). -/
def wChain (base : Nat) : Piece × List SlabLin × SlabLin :=
  adcChain ((v3 base).2.take 4) (u2 base).2 Z (base + 53)

/-- The carry `c` of `W`, copied into word `base + 57`. -/
def cIdx (base : Nat) : Nat := base + 57
def matC (base : Nat) : Piece := matPiece [(wChain base).2.2] (cIdx base)

/-- `38 c` as one linear form (`c ∈ {0, 1}`). -/
def c38 (base : Nat) : SlabLin := (shlW 5 (cIdx base)).xor ((shlW 2 (cIdx base)).xor (shlW 1 (cIdx base)))

/-- `out = WL + 38 c` with no carry out. -/
def outChain (base : Nat) : Piece × List SlabLin := addChain (wChain base).2.1 [c38 base] (base + 58)

/-- `out` copied into `fieldMulOut base`. -/
def matOut (base : Nat) : Piece := matPiece (outChain base).2 (base + 62)

/-- **The field multiplication fragment.** Inputs: the words `a` and `b` (four each). -/
def fieldMul (a b : List Nat) (base : Nat) : Piece :=
  products a b base ++ (uChain base).1 ++ (acc1 base).1 ++ (acc2 base).1 ++ topZero base ++ matTH base ++
    (v1 base).1 ++ (v2 base).1 ++ (v3 base).1 ++ matT base ++ (u1 base).1 ++ (u2 base).1 ++
    (wChain base).1 ++ matC base ++ (outChain base).1 ++ matOut base

/-! ## Soundness -/

section Sound

variable (w : Nat → BitVec 64)

@[simp] theorem eval_W (i : Nat) : (W i).eval w = w i := eval_word w i
@[simp] theorem eval_Z : Z.eval w = 0#64 := rfl
theorem cinVal_Z : cinVal w Z = 0 := cinVal_zero w
theorem cinOk_Z : CinOk w Z := cinOk_zero w

theorem products_sound {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (products [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) (i j : Nat) (hi : i < 2) (hj : j < 2) :
    ((w ([a0, a1, a2, a3].getD (2 * i) 0)).toNat + 2 ^ 64 * (w ([a0, a1, a2, a3].getD (2 * i + 1) 0)).toNat) *
        ((w ([b0, b1, b2, b3].getD (2 * j) 0)).toNat + 2 ^ 64 * (w ([b0, b1, b2, b3].getD (2 * j + 1) 0)).toNat) =
      limbVal w (pLimbs base i j) := by
  have hm : (i, j) ∈ (List.range 2).flatMap fun i => (List.range 2).map fun j => (i, j) := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨i, hi, j, hj, rfl, rfl⟩
  have := widePiece_sound (foldr_sat _ w _ h _ hm)
  dsimp only at this
  simp only [pLimbs, limbVal_cons, limbVal_nil, eval_W]
  rw [this]
  omega

theorem limbVal_snocZ (xs : List SlabLin) : limbVal w (xs ++ [Z]) = limbVal w xs := by
  rw [limbVal_append]; simp

/-- Adding `ys` at limb `k` of `xs` through a carry chain on `xs.drop k ++ [0]`. -/
theorem accum_sound (xs ys : List SlabLin) (k base : Nat) (hk : k ≤ xs.length)
    (hl : ys.length ≤ xs.length - k + 1)
    (h : (addChain (xs.drop k ++ [Z]) ys base).1.Sat w) :
    limbVal w (xs.take k ++ (addChain (xs.drop k ++ [Z]) ys base).2) =
      limbVal w xs + 2 ^ (64 * k) * limbVal w ys := by
  have hc := addChain_sound (by simpa using hl) h
  rw [limbVal_snocZ] at hc
  rw [limbVal_append, List.length_take, Nat.min_eq_left hk, ← hc, limbVal_take_drop w xs k hk]
  grind

theorem uLimbs_len (base : Nat) : (uLimbs base).length = 5 := by
  simp [uLimbs, uChain, adcChain_len, pLimbs]
theorem T1_len (base : Nat) : (T1 base).length = 8 := by
  simp [T1, acc1, addChain_len, pLimbs]
theorem T2_len (base : Nat) : (T2 base).length = 9 := by
  simp [T2, acc2, addChain_len, T1_len]
theorem T3_len (base : Nat) : (T3 base).length = 8 := by
  simp [T3, T2_len]

/-- Stage B: `T` is the 512-bit product. -/
theorem T3_sound {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (hp : (products [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w)
    (hu : (uChain base).1.Sat w) (h1 : (acc1 base).1.Sat w) (h2 : (acc2 base).1.Sat w)
    (hz : (topZero base).Sat w) :
    limbVal w (T3 base) = val4 w a0 a1 a2 a3 * val4 w b0 b1 b2 b3 := by
  have p00 := products_sound w hp 0 0 (by decide) (by decide)
  have p01 := products_sound w hp 0 1 (by decide) (by decide)
  have p10 := products_sound w hp 1 0 (by decide) (by decide)
  have p11 := products_sound w hp 1 1 (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at p00 p01 p10 p11
  -- U = P01 + P10
  have eu := adcChain_sound w (pLimbs base 0 1) (pLimbs base 1 0) Z (base + 16) (by simp [pLimbs]) (cinOk_zero w) hu
  have hcu := cinOk_toNat (adcChain_cout_ok w (pLimbs base 0 1) (pLimbs base 1 0) Z (base + 16) (cinOk_zero w))
  have hU : limbVal w (uLimbs base) = limbVal w (pLimbs base 0 1) + limbVal w (pLimbs base 1 0) := by
    have hl : (uChain base).2.1.length = 4 := by simp [uChain, adcChain_len, pLimbs]
    rw [uLimbs, limbVal_append, hl]
    simp only [limbVal_cons, limbVal_nil, uChain] at *
    have hz0 : cinVal w Z = 0 := cinVal_zero w
    rw [hz0] at eu
    have hpl : (pLimbs base 0 1).length = 4 := rfl
    rw [hpl] at eu
    omega
  -- T1 = P00 + 2^128 U, T2 = T1 + 2^256 P11
  have t1 := accum_sound w (pLimbs base 0 0 ++ [Z, Z, Z]) (uLimbs base) 2 (base + 20) (by simp [pLimbs])
    (by simp [pLimbs, uLimbs_len]) h1
  have t2 := accum_sound w (T1 base) (pLimbs base 1 1) 4 (base + 26) (by simp [T1_len])
    (by simp [pLimbs, T1_len]) h2
  have e1 : limbVal w (T1 base) = limbVal w (pLimbs base 0 0) + 2 ^ 128 * limbVal w (uLimbs base) := by
    have hz3 : limbVal w (pLimbs base 0 0 ++ [Z, Z, Z]) = limbVal w (pLimbs base 0 0) := by
      rw [limbVal_append]; simp [eval_zero, Z]
    rw [← hz3]; exact t1
  have e2 : limbVal w (T2 base) = limbVal w (T1 base) + 2 ^ 256 * limbVal w (pLimbs base 1 1) := t2
  -- the ninth limb is zero
  have h8 : ((T2 base).getD 8 Z).eval w = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (hz.1 _ (List.mem_singleton_self _))
    rw [this]; rfl
  have e3 : limbVal w (T2 base) = limbVal w (T3 base) := by
    have hs := limbVal_take_drop w (T2 base) 8 (by simp [T2_len])
    have hd : limbVal w ((T2 base).drop 8) = 0 := by
      have hl := T2_len base
      generalize T2 base = t at hl h8 ⊢
      match t, hl with
      | [t0, t1, t2, t3, t4, t5, t6, t7, t8], _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h8
        simp [List.drop, limbVal_cons, h8]
    rw [hs, hd, T3]; simp
  rw [← e3, e2, e1, hU, ← p00, ← p01, ← p10, ← p11]
  simp only [val4, limbVal_cons, limbVal_nil, eval_W]
  grind

theorem thIdx_words (base : Nat) : wordsLin (thIdx base) = matWords 4 (base + 31) := by
  simp [wordsLin, thIdx, matWords, List.range_succ, W]

theorem c38_eval (base : Nat) (h : (w (cIdx base)).toNat ≤ 1) :
    ((c38 base).eval w).toNat = 38 * (w (cIdx base)).toNat := by
  have hk : ∀ k : Nat, 0 < k → k < 64 →
      (UInt8.ofNat k).toNat = k := by intro k _ hk; simp; omega
  simp only [c38, eval_xor, shlW, Dsig.Compiler.SlabGadgets.eval_shift]
  rw [eval_sll _ _ (by rw [hk 5 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 2 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 1 (by decide) (by decide)]; decide)]
  have : w (cIdx base) = 0#64 ∨ w (cIdx base) = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using h1)
  rcases this with h0 | h0 <;> simp [h0] <;> decide

/-- Stage C: `out ≡ T`, exactly `T = out + 2 p (TH + t + c)`. -/
theorem reduce_sound (base : Nat)
    (hTH : (matTH base).Sat w) (hv1 : (v1 base).1.Sat w) (hv2 : (v2 base).1.Sat w)
    (hv3 : (v3 base).1.Sat w) (hT : (matT base).Sat w) (hu1 : (u1 base).1.Sat w)
    (hu2 : (u2 base).1.Sat w) (hW : (wChain base).1.Sat w) (hC : (matC base).Sat w)
    (hO : (outChain base).1.Sat w) (hM : (matOut base).Sat w) :
    ∃ k, limbVal w (T3 base) = limbVal w (matWords 4 (base + 62)) + 2 * p * k := by
  -- TH
  have hTHlen : ((T3 base).drop 4).length = 4 := by simp [T3_len]
  have eTH := matPiece_sound w _ _ hTH
  rw [hTHlen] at eTH
  have hsplit := limbVal_take_drop w (T3 base) 4 (by simp [T3_len])
  obtain ⟨TH, hTHdef⟩ : ∃ TH, TH = limbVal w (wordsLin (thIdx base)) := ⟨_, rfl⟩
  have eTH' : TH = limbVal w ((T3 base).drop 4) := by rw [hTHdef, thIdx_words, eTH]
  -- V = TL + 38 TH
  have s5 := shlLimbs_val w 5 (by decide) (by decide) (thIdx base)
  have s2 := shlLimbs_val w 2 (by decide) (by decide) (thIdx base)
  have s1 := shlLimbs_val w 1 (by decide) (by decide) (thIdx base)
  rw [← hTHdef] at s5 s2 s1
  have ev1 := addChain_sound (by simp [shlLimbs_length, thIdx, T3_len]) hv1
  have ev2 := addChain_sound (by simp [shlLimbs_length, thIdx, addChain_len, T3_len, v1]) hv2
  have ev3 := addChain_sound (by simp [shlLimbs_length, thIdx, addChain_len, T3_len, v1, v2]) hv3
  rw [limbVal_snocZ] at ev1
  have hv3len : (v3 base).2.length = 5 := by simp [v3, v2, v1, addChain_len, T3_len]
  have hVsplit := limbVal_take_drop w (v3 base).2 4 (by simp [hv3len])
  -- t
  obtain ⟨hT1, hT2⟩ := Piece.sat_append.1 hT
  have et := matPiece_sound w _ _ hT1
  have hdlen : ((v3 base).2.drop 4).length = 1 := by simp [hv3len]
  rw [hdlen] at et
  have htb : (w (tIdx base)).toNat < 2 ^ 58 := by
    have := (eqLin_sat_iff w _ _).1 (hT2.1 _ (List.mem_singleton_self _))
    rw [Dsig.Compiler.SlabGadgets.eval_shift, eval_Z, eval_srl _ _ (by decide)] at this
    have h2 := congrArg BitVec.toNat this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h2
    simp at h2
    have := (w (tIdx base)).isLt
    omega
  simp only [matWords, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, limbVal_cons,
    limbVal_nil, eval_word] at et
  -- u = 38 t
  have eu1 := addChain_sound (by simp) hu1
  have eu2 := addChain_sound (by simp [u1, addChain_len]) hu2
  have k5 := shl_eval w 5 (tIdx base) (by decide) (by decide)
  have k2 := shl_eval w 2 (tIdx base) (by decide) (by decide)
  have k1 := shl_eval w 1 (tIdx base) (by decide) (by decide)
  simp only [limbVal_cons, limbVal_nil] at eu1 eu2
  have hu2len : (u2 base).2.length = 1 := by simp [u2, u1, addChain_len]
  -- W = VL + u, carry c
  have eW := adcChain_sound w _ _ Z (base + 53) (by simp [hu2len, hv3len]) (cinOk_Z w) hW
  rw [cinVal_Z] at eW
  have ec := matPiece_sound w _ _ hC
  have hcok := adcChain_cout_ok w ((v3 base).2.take 4) (u2 base).2 Z (base + 53) (cinOk_Z w)
  have hcv := cinOk_toNat hcok
  have hcle : cinVal w (adcChain ((v3 base).2.take 4) (u2 base).2 Z (base + 53)).2.2 ≤ 1 :=
    Bool.toNat_le _
  simp only [matWords, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
    Nat.add_zero, limbVal_cons, limbVal_nil, eval_word] at ec
  have hcw : (w (cIdx base)).toNat ≤ 1 := by
    simp only [cIdx, wChain, limbVal_cons, limbVal_nil, Nat.mul_zero, Nat.add_zero] at ec ⊢
    omega
  have e38 := c38_eval w base hcw
  -- out = W + 38 c
  have hWlen : (wChain base).2.1.length = 4 := by simp [wChain, adcChain_len, hv3len]
  have eO := addChain_sound (by simp [hWlen]) hO
  have eM := matPiece_sound w _ _ hM
  have hOlen : (outChain base).2.length = 4 := by simp [outChain, addChain_len, hWlen]
  rw [hOlen] at eM
  simp only [limbVal_cons, limbVal_nil] at eO
  refine ⟨TH + (w (tIdx base)).toNat + (w (cIdx base)).toNat, ?_⟩
  rw [eM]
  simp only [outChain, wChain] at *
  rw [← eO]
  have m5 : (w (tIdx base)).toNat * 2 ^ 5 % 2 ^ 64 = (w (tIdx base)).toNat * 2 ^ 5 :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : (w (tIdx base)).toNat * 2 ^ 2 % 2 ^ 64 = (w (tIdx base)).toNat * 2 ^ 2 :=
    Nat.mod_eq_of_lt (by omega)
  have m1 : (w (tIdx base)).toNat * 2 ^ 1 % 2 ^ 64 = (w (tIdx base)).toNat * 2 ^ 1 :=
    Nat.mod_eq_of_lt (by omega)
  have l4 : ((v3 base).2.take 4).length = 4 := by simp [hv3len]
  rw [l4] at eW
  simp only [v1, v2, v3, u1, u2] at *
  have hp2 : 2 * p = 2 ^ 256 - 38 := by simp [p]
  rw [hp2]
  simp only [cIdx, tIdx] at *
  grind

/-- **Soundness of `fieldMul`.** On every witness trace that satisfies the fragment's rows, the
output words `base + 62 .. base + 65` hold a value congruent to `a * b` modulo `p`
(`a`, `b` any four-word values). -/
theorem fieldMul_sound {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (fieldMul [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) :
    ∃ k, val4 w a0 a1 a2 a3 * val4 w b0 b1 b2 b3 =
      val4 w (base + 62) (base + 63) (base + 64) (base + 65) + p * k := by
  simp only [fieldMul, Piece.sat_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hu⟩, h1⟩, h2⟩, hz⟩, hTH⟩, hv1⟩, hv2⟩, hv3⟩, hT⟩,
    hu1⟩, hu2⟩, hW⟩, hC⟩, hO⟩, hM⟩ := h
  have eT := T3_sound w hp hu h1 h2 hz
  obtain ⟨k, ek⟩ := reduce_sound w base hTH hv1 hv2 hv3 hT hu1 hu2 hW hC hO hM
  refine ⟨2 * k, ?_⟩
  have hw : limbVal w (matWords 4 (base + 62)) = val4 w (base + 62) (base + 63) (base + 64) (base + 65) := by
    simp [matWords, val4, List.range_succ, W, Nat.add_assoc]
  rw [← eT, ek, hw]
  grind

theorem fieldMul_mod {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (fieldMul [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) :
    val4 w (base + 62) (base + 63) (base + 64) (base + 65) % p =
      val4 w a0 a1 a2 a3 * val4 w b0 b1 b2 b3 % p := by
  obtain ⟨k, hk⟩ := fieldMul_sound w h
  rw [hk, Nat.add_mul_mod_self_left]

end Sound

end Dsig.Curves.Fp25519
