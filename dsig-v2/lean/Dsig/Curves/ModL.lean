import Dsig.Curves.Fp25519

/-!
# `Dsig.Curves.ModL` — reducing a 512-bit integer modulo the edwards25519 group order

`modL h q k base` constrains, for `h` eight words (`h = Σ 2^(64 i) h_i`), `q` five words and `k`
four words, the integer identity `h = q * L + k` with `L = 2^252 + c` (`c < 2^125`): ten
multiplication rows for `q * c`, the shift `2^252 q` as linear forms, and carry chains.
`modL_sound` states the identity on every satisfying trace; with `k < L` (checked elsewhere by a
comparison chain) it makes `k = h mod L`.
-/

namespace Dsig.Curves.ModL

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519

set_option autoImplicit false

/-- `c = L - 2^252`. -/
def cNat : Nat := 27742317777372353535851937790883648493
def ellNat : Nat := 2 ^ 252 + cNat

def c0 : BitVec 64 := BitVec.ofNat 64 cNat
def c1 : BitVec 64 := BitVec.ofNat 64 (cNat / 2 ^ 64)

example : (c0.toNat + 2 ^ 64 * c1.toNat) = cNat := by decide

/-! ## Layout (offsets from `base`) -/

def qlo (base i j : Nat) : Nat := base + 4 * i + 2 * j
def qhi (base i j : Nat) : Nat := base + 4 * i + 2 * j + 1

def cw (j : Nat) : SlabLin := SlabLin.const (if j = 0 then c0 else c1)

def products (q : List Nat) (base : Nat) : Piece :=
  ((List.range 5).flatMap fun i => (List.range 2).map fun j => (i, j)).foldr
    (fun ij acc => mulPiece (W (q.getD ij.1 0)) (cw ij.2) (qlo base ij.1 ij.2) (qhi base ij.1 ij.2) ++ acc)
    Piece.empty

/-- Row `i`: `q_i * c` as three limbs. -/
def rowChain (base i : Nat) : Piece × List SlabLin :=
  addChain [W (qlo base i 1), Z] [W (qhi base i 0), W (qhi base i 1)] (base + 20 + 2 * i)

def rowLimbs (base i : Nat) : List SlabLin := W (qlo base i 0) :: (rowChain base i).2

def acc1 (base : Nat) := addChain ((rowLimbs base 0).drop 1 ++ [Z]) (rowLimbs base 1) (base + 30)
def T1 (base : Nat) : List SlabLin := (rowLimbs base 0).take 1 ++ (acc1 base).2
def acc2 (base : Nat) := addChain ((T1 base).drop 2 ++ [Z]) (rowLimbs base 2) (base + 33)
def T2 (base : Nat) : List SlabLin := (T1 base).take 2 ++ (acc2 base).2
def acc3 (base : Nat) := addChain ((T2 base).drop 3 ++ [Z]) (rowLimbs base 3) (base + 36)
def T3 (base : Nat) : List SlabLin := (T2 base).take 3 ++ (acc3 base).2
def acc4 (base : Nat) := addChain ((T3 base).drop 4 ++ [Z]) (rowLimbs base 4) (base + 39)
def T4 (base : Nat) : List SlabLin := (T3 base).take 4 ++ (acc4 base).2

/-- `2^252 q` as nine limbs. -/
def qShift (q : List Nat) : List SlabLin := [Z, Z, Z] ++ shlLimbs 60 q

/-- `T + 2^252 q` (nine limbs), then `+ k`. -/
def sum1 (q : List Nat) (base : Nat) := addChain (T4 base ++ [Z, Z]) (qShift q) (base + 42)
def sum2 (q k : List Nat) (base : Nat) := addChain (sum1 q base).2 (wordsLin k) (base + 51)

/-- The nine limbs of the sum equal `h` and a zero top limb. -/
def eqRows (h : List Nat) (s : List SlabLin) : List SlabAndRow :=
  (List.range 9).map fun i => SlabAndRow.eqLin (s.getD i Z) (if i < 8 then W (h.getD i 0) else Z)

def modLWords : Nat := 60

def modL (h q k : List Nat) (base : Nat) : Piece :=
  products q base ++ (rowChain base 0).1 ++ (rowChain base 1).1 ++ (rowChain base 2).1 ++
    (rowChain base 3).1 ++ (rowChain base 4).1 ++ (acc1 base).1 ++ (acc2 base).1 ++ (acc3 base).1 ++
    (acc4 base).1 ++ (sum1 q base).1 ++ (sum2 q k base).1 ++ ⟨eqRows h (sum2 q k base).2, [], []⟩

/-! ## Soundness -/

section Sound

variable (w : Nat → BitVec 64)

theorem products_sound {q : List Nat} {base : Nat} (h : (products q base).Sat w) (i j : Nat)
    (hi : i < 5) (hj : j < 2) :
    (w (q.getD i 0)).toNat * ((cw j).eval w).toNat = (w (qlo base i j)).toNat + 2 ^ 64 * (w (qhi base i j)).toNat := by
  have hm : (i, j) ∈ (List.range 5).flatMap fun i => (List.range 2).map fun j => (i, j) := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨i, hi, j, hj, rfl, rfl⟩
  have := mulPiece_sound (foldr_sat _ w _ h _ hm)
  simpa using this

theorem rowLimbs_len (base i : Nat) : (rowLimbs base i).length = 3 := by
  simp [rowLimbs, rowChain, addChain_len]

theorem row_sound {q : List Nat} {base : Nat} (hp : (products q base).Sat w) (i : Nat) (hi : i < 5)
    (hr : (rowChain base i).1.Sat w) :
    (w (q.getD i 0)).toNat * cNat = limbVal w (rowLimbs base i) := by
  have hc := addChain_sound (by simp) hr
  have e0 := products_sound w hp i 0 hi (by decide)
  have e1 := products_sound w hp i 1 hi (by decide)
  have hc0 : ((cw 0).eval w).toNat = c0.toNat := by simp [cw, eval_const]
  have hc1 : ((cw 1).eval w).toNat = c1.toNat := by simp [cw, eval_const]
  rw [hc0] at e0; rw [hc1] at e1
  have hcn : cNat = c0.toNat + 2 ^ 64 * c1.toNat := by decide
  simp only [limbVal_cons, limbVal_nil, eval_W, eval_Z, BitVec.toNat_zero] at hc
  simp only [rowLimbs, rowChain, limbVal_cons, eval_W]
  rw [← hc, hcn]
  grind

theorem T1_len (base : Nat) : (T1 base).length = 4 := by simp [T1, acc1, addChain_len, rowLimbs_len]
theorem T2_len (base : Nat) : (T2 base).length = 5 := by simp [T2, acc2, addChain_len, rowLimbs_len, T1_len]
theorem T3_len (base : Nat) : (T3 base).length = 6 := by simp [T3, acc3, addChain_len, rowLimbs_len, T2_len]
theorem T4_len (base : Nat) : (T4 base).length = 7 := by simp [T4, acc4, addChain_len, rowLimbs_len, T3_len]

theorem limbVal_replicateZ : ∀ n, limbVal w (List.replicate n Z) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, limbVal_cons, limbVal_replicateZ n, eval_Z]

theorem limbVal_zeros (xs : List SlabLin) (n : Nat) :
    limbVal w (xs ++ List.replicate n Z) = limbVal w xs := by
  rw [limbVal_append, limbVal_replicateZ]; simp

/-- **Soundness of the reduction.** On every satisfying trace, `h = q * L + k` over the integers. -/
theorem modL_sound {h q k : List Nat} {base : Nat} (hh : h.length = 8) (hq : q.length = 5)
    (hk : k.length = 4) (hs : (modL h q k base).Sat w) :
    limbVal w (wordsLin h) = limbVal w (wordsLin q) * ellNat + limbVal w (wordsLin k) := by
  simp only [modL, Piece.sat_append] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, h1⟩, h2⟩, h3⟩, h4⟩, hs1⟩, hs2⟩, heq⟩ := hs
  have r0 := row_sound w hp 0 (by decide) hr0
  have r1 := row_sound w hp 1 (by decide) hr1
  have r2 := row_sound w hp 2 (by decide) hr2
  have r3 := row_sound w hp 3 (by decide) hr3
  have r4 := row_sound w hp 4 (by decide) hr4
  have t1 := accum_sound w (rowLimbs base 0) (rowLimbs base 1) 1 (base + 30) (by simp [rowLimbs_len])
    (by simp [rowLimbs_len]) h1
  have t2 := accum_sound w (T1 base) (rowLimbs base 2) 2 (base + 33) (by simp [T1_len])
    (by simp [rowLimbs_len, T1_len]) h2
  have t3 := accum_sound w (T2 base) (rowLimbs base 3) 3 (base + 36) (by simp [T2_len])
    (by simp [rowLimbs_len, T2_len]) h3
  have t4 := accum_sound w (T3 base) (rowLimbs base 4) 4 (base + 39) (by simp [T3_len])
    (by simp [rowLimbs_len, T3_len]) h4
  have e1 : limbVal w (T1 base) = limbVal w (rowLimbs base 0) + 2 ^ 64 * limbVal w (rowLimbs base 1) := t1
  have e2 : limbVal w (T2 base) = limbVal w (T1 base) + 2 ^ 128 * limbVal w (rowLimbs base 2) := t2
  have e3 : limbVal w (T3 base) = limbVal w (T2 base) + 2 ^ 192 * limbVal w (rowLimbs base 3) := t3
  have e4 : limbVal w (T4 base) = limbVal w (T3 base) + 2 ^ 256 * limbVal w (rowLimbs base 4) := t4
  -- q c = T4
  have hqv : limbVal w (wordsLin q) = (w (q.getD 0 0)).toNat + 2 ^ 64 * ((w (q.getD 1 0)).toNat +
      2 ^ 64 * ((w (q.getD 2 0)).toNat + 2 ^ 64 * ((w (q.getD 3 0)).toNat + 2 ^ 64 * (w (q.getD 4 0)).toNat))) := by
    match q, hq with
    | [a, b, c, d, e], _ => simp [wordsLin, limbVal_cons, eval_word]
  have hT : limbVal w (T4 base) = limbVal w (wordsLin q) * cNat := by
    rw [e4, e3, e2, e1, ← r0, ← r1, ← r2, ← r3, ← r4, hqv]; grind
  -- the shift
  have hsh := shlLimbs_val w 60 (by decide) (by decide) q
  have hqs : limbVal w (qShift q) = 2 ^ 252 * limbVal w (wordsLin q) := by
    rw [qShift, limbVal_append, hsh]
    simp only [limbVal_cons, limbVal_nil, eval_Z, BitVec.toNat_zero, List.length_cons, List.length_nil]
    omega
  -- the sums
  have l1 : (sum1 q base).2.length = 9 := by simp [sum1, addChain_len, T4_len]
  have es1 := addChain_sound (xs := T4 base ++ [Z, Z]) (ys := qShift q) (base := base + 42)
    (by simp [qShift, shlLimbs_length, hq, T4_len]) hs1
  have es2 := addChain_sound (xs := (sum1 q base).2) (ys := wordsLin k) (base := base + 51)
    (by simp [l1, wordsLin, hk]) hs2
  have hz := limbVal_zeros w (T4 base) 2
  simp only [List.replicate] at hz
  rw [hz] at es1
  -- the sum is `h`
  have l2 : (sum2 q k base).2.length = 9 := by simp [sum2, addChain_len, l1]
  have hrow : ∀ i, i < 9 → ((sum2 q k base).2.getD i Z).eval w = (if i < 8 then W (h.getD i 0) else Z).eval w := by
    intro i hi
    exact (eqLin_sat_iff w _ _).1 (heq.1 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have hsum : limbVal w (sum2 q k base).2 = limbVal w (wordsLin h) := by
    generalize (sum2 q k base).2 = sl at l2 hrow
    match sl, l2, h, hh with
    | [s0, s1, s2, s3, s4, s5, s6, s7, s8], _, [h0, h1, h2, h3, h4, h5, h6, h7], _ =>
      have g := fun i hi => hrow i hi
      have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide)
      have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
      have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ, eval_W, eval_Z] at g0 g1 g2 g3 g4 g5 g6 g7 g8
      simp only [wordsLin, List.map_cons, List.map_nil, limbVal_cons, limbVal_nil, eval_word, g0, g1, g2,
        g3, g4, g5, g6, g7, g8]
      simp [g8]
  have es2' : limbVal w (sum2 q k base).2 = limbVal w (sum1 q base).2 + limbVal w (wordsLin k) := es2.symm
  have es1' : limbVal w (sum1 q base).2 = limbVal w (T4 base) + limbVal w (qShift q) := es1.symm
  rw [← hsum, es2', es1', hT, hqs, ellNat]
  grind

end Sound

end Dsig.Curves.ModL
