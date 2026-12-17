import Dsig.Curves.Fp25519

/-!
# `Dsig.Curves.FpOps` — addition, subtraction and the field view of `GF(2^255 - 19)` fragments

A field element is four witness words (any value below `2^256`); `fe w xs : Fin p` is its residue.
Every fragment here, and `Fp25519.fieldMul`, comes with a theorem in `Fin p`:

* `fieldAdd_fe`: `fe out = fe a + fe b`;
* `fieldSub_fe`: `fe out = fe a - fe b`;
* `fieldMul_fe`: `fe out = fe a * fe b`.

Reduction folds a carry out of bit 256 back in as `38` (`2^256 ≡ 38`), with `foldPiece`; the last
fold of each fragment is constrained to produce no carry (`foldFinal`), which an honest prover
always meets because each earlier fold leaves the value below `2^256 + 76`.
-/

namespace Dsig.Curves.FpOps

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519

set_option autoImplicit false

instance : NeZero p := ⟨by decide⟩

/-- The residue of the four words `xs`. -/
def fe (w : Nat → BitVec 64) (xs : List Nat) : Fin p := Fin.ofNat p (limbVal w (wordsLin xs))

theorem fe_of_mod {w : Nat → BitVec 64} {xs : List Nat} {v : Nat}
    (h : limbVal w (wordsLin xs) % p = v % p) : fe w xs = Fin.ofNat p v := by
  apply Fin.ext; simp [fe, Fin.ofNat, h]

theorem ofNat_add (a b : Nat) : (Fin.ofNat p (a + b) : Fin p) = Fin.ofNat p a + Fin.ofNat p b := by
  apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]

theorem ofNat_mul (a b : Nat) : (Fin.ofNat p (a * b) : Fin p) = Fin.ofNat p a * Fin.ofNat p b := by
  apply Fin.ext; simp [Fin.ofNat, Fin.val_mul, Nat.mul_mod]

/-! ## `38 c` for a word `c ∈ {0, 1}` -/

/-- `38 · w i` as a linear form, exact when `w i ≤ 1`. -/
def k38 (i : Nat) : SlabLin := (shlW 5 i).xor ((shlW 2 i).xor (shlW 1 i))

theorem k38_eval (w : Nat → BitVec 64) (i : Nat) (h : (w i).toNat ≤ 1) :
    ((k38 i).eval w).toNat = 38 * (w i).toNat := by
  have hk : ∀ k : Nat, 0 < k → k < 64 → (UInt8.ofNat k).toNat = k := by intro k _ hk; simp; omega
  simp only [k38, eval_xor, shlW, Dsig.Compiler.SlabGadgets.eval_shift]
  rw [eval_sll _ _ (by rw [hk 5 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 2 (by decide) (by decide)]; decide),
    eval_sll _ _ (by rw [hk 1 (by decide) (by decide)]; decide)]
  have : w i = 0#64 ∨ w i = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using h1)
  rcases this with h0 | h0 <;> simp [h0] <;> decide

/-! ## Folding a carry -/

/-- `ys + 2^256 c' = xs + 38 c`: `c` copied into word `base`, carry words `base + 1 ..`. -/
def foldPiece (xs : List SlabLin) (c : SlabLin) (base : Nat) : Piece × List SlabLin × SlabLin :=
  let r := adcChain xs [k38 base] Z (base + 1)
  (matPiece [c] base ++ r.1, r.2.1, r.2.2)

theorem foldPiece_sound {w : Nat → BitVec 64} {xs : List SlabLin} {c : SlabLin} {base : Nat}
    (hl : xs.length = 4) (hc : CinOk w c) (h : (foldPiece xs c base).1.Sat w) :
    limbVal w xs + 38 * cinVal w c =
      limbVal w (foldPiece xs c base).2.1 + 2 ^ 256 * cinVal w (foldPiece xs c base).2.2 := by
  obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
  have em := matPiece_sound w [c] base h1
  simp only [List.length_singleton, matWords, List.range_one, List.map_cons, List.map_nil,
    Nat.add_zero, limbVal_cons, limbVal_nil, eval_word] at em
  have hcv := cinOk_toNat hc
  have hle : cinVal w c ≤ 1 := Bool.toNat_le _
  have hwb : (w base).toNat = cinVal w c := by omega
  have e38 := k38_eval w base (by omega)
  have ea := adcChain_sound w xs [k38 base] Z (base + 1) (by simp [hl]) (cinOk_zero w) h2
  rw [cinVal_Z] at ea
  simp only [limbVal_cons, limbVal_nil, hl] at ea
  simp only [foldPiece]
  rw [← ea, e38, hwb]
  omega

theorem foldPiece_len (xs : List SlabLin) (c : SlabLin) (base : Nat) :
    (foldPiece xs c base).2.1.length = xs.length := adcChain_len _ _ _ _

theorem foldPiece_cout_ok (w : Nat → BitVec 64) (xs : List SlabLin) (c : SlabLin) (base : Nat) :
    CinOk w (foldPiece xs c base).2.2 := adcChain_cout_ok w _ _ _ _ (cinOk_zero w)

/-- A fold whose carry out is constrained to `0`. -/
def foldFinal (xs : List SlabLin) (c : SlabLin) (base : Nat) : Piece × List SlabLin :=
  let r := foldPiece xs c base
  (r.1 ++ ⟨[SlabAndRow.eqLin r.2.2 Z], [], []⟩, r.2.1)

theorem foldFinal_sound {w : Nat → BitVec 64} {xs : List SlabLin} {c : SlabLin} {base : Nat}
    (hl : xs.length = 4) (hc : CinOk w c) (h : (foldFinal xs c base).1.Sat w) :
    limbVal w xs + 38 * cinVal w c = limbVal w (foldFinal xs c base).2 := by
  obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
  have e := foldPiece_sound hl hc h1
  have hz : ((foldPiece xs c base).2.2).eval w = 0#64 := by
    have := (eqLin_sat_iff w _ _).1 (h2.1 _ (List.mem_singleton_self _))
    rw [this]; rfl
  have : cinVal w (foldPiece xs c base).2.2 = 0 := by simp [cinVal, hz]
  rw [this] at e
  simpa [foldFinal] using e

theorem foldFinal_len (xs : List SlabLin) (c : SlabLin) (base : Nat) :
    (foldFinal xs c base).2.length = xs.length := adcChain_len _ _ _ _

/-! ## Addition -/

def wl (xs : List Nat) : List SlabLin := wordsLin xs

def fieldAddWords : Nat := 18
def fieldAddOut (base : Nat) : List Nat := [base + 14, base + 15, base + 16, base + 17]

def addR1 (a b : List Nat) (base : Nat) := adcChain (wl a) (wl b) Z base
def addF1 (a b : List Nat) (base : Nat) := foldPiece (addR1 a b base).2.1 (addR1 a b base).2.2 (base + 4)
def addF2 (a b : List Nat) (base : Nat) := foldFinal (addF1 a b base).2.1 (addF1 a b base).2.2 (base + 9)

/-- `out ≡ a + b`. -/
def fieldAdd (a b : List Nat) (base : Nat) : Piece :=
  (addR1 a b base).1 ++ (addF1 a b base).1 ++ (addF2 a b base).1 ++ matPiece (addF2 a b base).2 (base + 14)

theorem matOut4 (w : Nat → BitVec 64) (base : Nat) :
    limbVal w (matWords 4 base) = limbVal w (wordsLin [base, base + 1, base + 2, base + 3]) := by
  simp [matWords, wordsLin, List.range_succ, Nat.add_assoc]

theorem fieldAdd_sound {w : Nat → BitVec 64} {a b : List Nat} {base : Nat}
    (ha : a.length = 4) (hb : b.length = 4) (h : (fieldAdd a b base).Sat w) :
    limbVal w (wordsLin a) + limbVal w (wordsLin b) =
      limbVal w (wordsLin (fieldAddOut base)) + 2 * p * (cinVal w (addR1 a b base).2.2 +
        cinVal w (addF1 a b base).2.2) := by
  simp only [fieldAdd, Piece.sat_append] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl1 : (addR1 a b base).2.1.length = 4 := by simp [addR1, adcChain_len, wl, wordsLin, ha]
  have e1 := adcChain_sound w (wl a) (wl b) Z base (by simp [wl, wordsLin, ha, hb]) (cinOk_Z w) h1
  rw [cinVal_Z] at e1
  have e2 := foldPiece_sound hl1 (adcChain_cout_ok w _ _ _ _ (cinOk_Z w)) h2
  have e3 := foldFinal_sound (by simp [addF1, foldPiece_len, hl1]) (foldPiece_cout_ok w _ _ _) h3
  have e4 := matPiece_sound w _ _ h4
  have hl3 : (addF2 a b base).2.length = 4 := by simp [addF2, addF1, foldFinal_len, foldPiece_len, hl1]
  have hm : limbVal w (matWords 4 (base + 14)) = limbVal w (wordsLin (fieldAddOut base)) := by
    simp [matWords, wordsLin, fieldAddOut, List.range_succ, Nat.add_assoc]
  rw [hl3, hm] at e4
  have hla : (wl a).length = 4 := by simp [wl, wordsLin, ha]
  rw [hla] at e1
  rw [e4]
  simp only [addF2, addF1, addR1, wl] at *
  simp only [p]
  omega

theorem fieldAdd_fe {w : Nat → BitVec 64} {a b : List Nat} {base : Nat}
    (ha : a.length = 4) (hb : b.length = 4) (h : (fieldAdd a b base).Sat w) :
    fe w (fieldAddOut base) = fe w a + fe w b := by
  have e := fieldAdd_sound ha hb h
  have : limbVal w (wordsLin (fieldAddOut base)) % p =
      (limbVal w (wordsLin a) + limbVal w (wordsLin b)) % p := by
    rw [e, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
  rw [fe_of_mod this, ofNat_add]; rfl

/-! ## Subtraction -/

def One : SlabLin := SlabLin.const 1#64

/-- `p - 38 = 2^255 - 57` as four constant limbs. -/
def cP38 : List SlabLin :=
  [SlabLin.const 0xFFFFFFFFFFFFFFC7#64, SlabLin.const (BitVec.allOnes 64),
    SlabLin.const (BitVec.allOnes 64), SlabLin.const 0x7FFFFFFFFFFFFFFF#64]

def notl (xs : List Nat) : List SlabLin := xs.map fun i => (SlabLin.word i).not

def fieldSubWords : Nat := 32
def fieldSubOut (base : Nat) : List Nat := [base + 28, base + 29, base + 30, base + 31]

def subR1 (a b : List Nat) (base : Nat) := adcChain (wl a) (notl b) One base
def subR2 (a b : List Nat) (base : Nat) := adcChain (subR1 a b base).2.1 cP38 Z (base + 4)
def subF1 (a b : List Nat) (base : Nat) := foldPiece (subR2 a b base).2.1 (subR1 a b base).2.2 (base + 8)
def subF2 (a b : List Nat) (base : Nat) := foldPiece (subF1 a b base).2.1 (subR2 a b base).2.2 (base + 13)
def subF3 (a b : List Nat) (base : Nat) := foldFinal (subF2 a b base).2.1 (subF1 a b base).2.2 (base + 18)
def subF4 (a b : List Nat) (base : Nat) := foldFinal (subF3 a b base).2 (subF2 a b base).2.2 (base + 23)

/-- `out ≡ a - b`: `a + ¬b + 1 + (p - 38) = a - b + 3 p`, then four folds. -/
def fieldSub (a b : List Nat) (base : Nat) : Piece :=
  (subR1 a b base).1 ++ (subR2 a b base).1 ++ (subF1 a b base).1 ++ (subF2 a b base).1 ++
    (subF3 a b base).1 ++ (subF4 a b base).1 ++ matPiece (subF4 a b base).2 (base + 28)

theorem limbVal_notl (w : Nat → BitVec 64) : ∀ xs : List Nat,
    limbVal w (notl xs) + limbVal w (wordsLin xs) + 1 = 2 ^ (64 * xs.length)
  | [] => by simp [notl, wordsLin]
  | x :: xs => by
    have ih := limbVal_notl w xs
    have hn : ((SlabLin.word x).not.eval w).toNat + (w x).toNat = 2 ^ 64 - 1 := by
      rw [eval_not, eval_word, BitVec.toNat_not]; have := (w x).isLt; omega
    have hp : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [notl, wordsLin, List.map_cons, limbVal_cons, List.length_cons, eval_word, hp] at ih ⊢
    have := (w x).isLt
    grind

theorem cinOk_one (w : Nat → BitVec 64) : CinOk w One := by
  intro i hi; simp only [One, eval_const]; exact one_bits i hi

theorem cinVal_one (w : Nat → BitVec 64) : cinVal w One = 1 := by
  simp [cinVal, One, eval_const]

theorem limbVal_cP38 (w : Nat → BitVec 64) : limbVal w cP38 = p - 38 := by
  simp [cP38, eval_const, p]

theorem fieldSub_sound {w : Nat → BitVec 64} {a b : List Nat} {base : Nat}
    (ha : a.length = 4) (hb : b.length = 4) (h : (fieldSub a b base).Sat w) :
    ∃ k, limbVal w (wordsLin (fieldSubOut base)) + limbVal w (wordsLin b) + 2 * p * k =
      limbVal w (wordsLin a) + 3 * p := by
  simp only [fieldSub, Piece.sat_append] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have l1 : (subR1 a b base).2.1.length = 4 := by simp [subR1, adcChain_len, wl, wordsLin, ha]
  have l2 : (subR2 a b base).2.1.length = 4 := by simp [subR2, adcChain_len, l1]
  have l3 : (subF1 a b base).2.1.length = 4 := by simp [subF1, foldPiece_len, l2]
  have l4 : (subF2 a b base).2.1.length = 4 := by simp [subF2, foldPiece_len, l3]
  have l5 : (subF3 a b base).2.length = 4 := by simp [subF3, foldFinal_len, l4]
  have l6 : (subF4 a b base).2.length = 4 := by simp [subF4, foldFinal_len, l5]
  have e1 := adcChain_sound w (wl a) (notl b) One base (by simp [wl, wordsLin, notl, ha, hb])
    (cinOk_one w) h1
  have e2 := adcChain_sound w _ cP38 Z (base + 4) (by simp [l1, cP38]) (cinOk_Z w) h2
  have e3 := foldPiece_sound l2 (adcChain_cout_ok w _ _ _ _ (cinOk_one w)) h3
  have e4 := foldPiece_sound l3 (adcChain_cout_ok w _ _ _ _ (cinOk_Z w)) h4
  have e5 := foldFinal_sound l4 (foldPiece_cout_ok w _ _ _) h5
  have e6 := foldFinal_sound l5 (foldPiece_cout_ok w _ _ _) h6
  have e7 := matPiece_sound w _ _ h7
  rw [l6, matOut4] at e7
  have en := limbVal_notl w b
  have ec := limbVal_cP38 w
  rw [cinVal_one] at e1
  rw [cinVal_Z] at e2
  simp only [wl, wordsLin, List.length_map, ha, l1] at e1 e2 en
  rw [hb] at en
  refine ⟨cinVal w (subR1 a b base).2.2 + cinVal w (subR2 a b base).2.2 +
    cinVal w (subF1 a b base).2.2 + cinVal w (subF2 a b base).2.2, ?_⟩
  simp only [fieldSubOut]
  rw [e7]
  simp only [subF4, subF3, subF2, subF1, subR2, subR1, wl, wordsLin] at *
  simp only [p] at ec ⊢
  omega

theorem fieldSub_fe {w : Nat → BitVec 64} {a b : List Nat} {base : Nat}
    (ha : a.length = 4) (hb : b.length = 4) (h : (fieldSub a b base).Sat w) :
    fe w (fieldSubOut base) = fe w a - fe w b := by
  obtain ⟨k, e⟩ := fieldSub_sound ha hb h
  have h1 : (Fin.ofNat p (limbVal w (wordsLin (fieldSubOut base))) : Fin p) + fe w b = fe w a := by
    have : (limbVal w (wordsLin (fieldSubOut base)) + limbVal w (wordsLin b)) % p =
        limbVal w (wordsLin a) % p := by
      have h2 := congrArg (· % p) e
      rwa [Nat.mul_assoc, Nat.mul_left_comm, Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_right] at h2
    apply Fin.ext
    simp only [fe, Fin.val_add, Fin.ofNat]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, this]
  have : fe w (fieldSubOut base) = Fin.ofNat p (limbVal w (wordsLin (fieldSubOut base))) := rfl
  rw [this]
  grind

/-! ## Multiplication, in the field view -/

theorem fieldMul_fe {w : Nat → BitVec 64} {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (fieldMul [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) :
    fe w (fieldMulOut base) = fe w [a0, a1, a2, a3] * fe w [b0, b1, b2, b3] := by
  have e := fieldMul_mod w h
  have : limbVal w (wordsLin (fieldMulOut base)) % p =
      (limbVal w (wordsLin [a0, a1, a2, a3]) * limbVal w (wordsLin [b0, b1, b2, b3])) % p := e
  rw [fe_of_mod this, ofNat_mul]; rfl

end Dsig.Curves.FpOps
