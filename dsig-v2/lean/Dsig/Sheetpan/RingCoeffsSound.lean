import Dsig.Sheetpan.RingCoeffs
import Dsig.Sheetpan.SigmaSound

/-!
# `Dsig.Sheetpan.RingCoeffsSound`: the rows hold `BinPcsVerify.frobCoeffs`

`dual_sum`: `sT alpha a` times `(alpha + x) (x ^ 2 + 1)` is the modulus at
alpha, `x = X ^ (2 ^ a)`; `dual_at`: it is 1 at `alpha = x`. Both are the case
`a = 0`, checked on the words of the dual basis, under `a` squarings.
`coefficients_sound`: on every table that satisfies
`RingCoeffs.coefficients`, cell `i` of the 320 is `cAt alpha i`, which is
entry `i` of `frobCoeffs (powersAlpha alpha)` (`frobCoeffs_getD`).
-/

namespace Dsig.Sheetpan.RingCoeffsSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (dualBasis dualYFrob)
open Dsig.Spine.BinPcsVerifyEval (rsum_congr' rsum_mul' frob_mul frob_add frob_ofLimb0 sT tT cAt cAt_eq F32e)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.RingCoeffs
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum)
open Dsig.Sheetpan.FibersSound
open Dsig.Sheetpan.FoldCoset (G)
open Dsig.Sheetpan.WeightSound (pow_sq foldr_rsum)
open Dsig.Sheetpan.SigmaSound (npow_add sq_npow)

set_option autoImplicit false
set_option maxRecDepth 8000

attribute [local instance] instE

/-! ## The dual sums -/

/-- Dual basis element `u`, zero past the end. -/
def dualAt (u : Nat) : G := dualBasis.getD u 0
def prevAt (g : Nat → E) : Nat → E
  | 0 => 0
  | u + 1 => g u
def prevG : Nat → G
  | 0 => 0
  | u + 1 => dualAt u
/-- Coefficient `u` of `X^64 + X^4 + X^3 + X + 1`. -/
def modulusAt (u : Nat) : Bool := u == 0 || u == 1 || u == 3 || u == 4 || u == 64

theorem words_ok : ((List.range 65).all fun u =>
    (prevG u + GF2_64.X * dualAt u) * (GF2_64.X * GF2_64.X + 1) == if modulusAt u then 1 else 0) = true := by
  decide +kernel
theorem sum_ok : (rsum 64 fun u => dualAt u * npow GF2_64.X u) = 1 := by decide +kernel

theorem telescope (g : Nat → E) (α x : E) : ∀ n,
    (rsum n fun u => g u * npow α u) * (α + x) =
      (rsum n fun u => (prevAt g u + x * g u) * npow α u) + prevAt g n * npow α n
  | 0 => by show (0 : E) * (α + x) = (0 : E) + (0 : E) * (1 : E); grind
  | n + 1 => by
    have ih := telescope g α x n
    show ((rsum n fun u => g u * npow α u) + g n * npow α n) * (α + x) =
      ((rsum n fun u => (prevAt g u + x * g u) * npow α u) + (prevAt g n + x * g n) * npow α n) + g n * (α * npow α n)
    grind

/-- `X ^ (2 ^ a)` in the extension, and dual basis element `u` under `a` squarings. -/
def xE (a : Nat) : E := ofLimb0 (x a)
def dualE (a u : Nat) : E := ofLimb0 (sqIter (dualAt u) a)

theorem gadd_self : ∀ a : G, CommRingOps.add a a = CommRingOps.zero := FoldCoset.add_self

theorem sq_one : ∀ a, sqIter (1 : G) a = 1
  | 0 => rfl
  | a + 1 => by show sqIter ((1 : G) * 1) a = 1; rw [show (1 : G) * 1 = 1 by grind]; exact sq_one a
theorem sq_zero : ∀ a, sqIter (0 : G) a = 0
  | 0 => rfl
  | a + 1 => by show sqIter ((0 : G) * 0) a = 0; rw [show (0 : G) * 0 = 0 by grind]; exact sq_zero a
theorem sqG_add (a b : G) (n : Nat) : sqIter (a + b) n = sqIter a n + sqIter b n := frob_add gadd_self n a b
theorem sqG_mul (a b : G) (n : Nat) : sqIter (a * b) n = sqIter a n * sqIter b n := frob_mul n a b

theorem slope_eq (a : Nat) : (ofLimb0 (slope a) : E) = xE a * xE a + 1 := by
  show (ofLimb0 (x a * x a + 1) : E) = _
  rw [up_add, up_mul, up_one]; rfl

/-- The coefficients of the telescoped sum are the modulus'. -/
theorem word_frob (a u : Nat) (hu : u < 65) :
    (prevAt (dualE a) u + xE a * dualE a u) * (xE a * xE a + 1) = if modulusAt u then 1 else 0 := by
  have h := List.all_eq_true.1 words_ok u (List.mem_range.2 hu)
  have h := eq_of_beq h
  have h := congrArg (fun g => (ofLimb0 (sqIter g a) : E)) h
  simp only [sqG_mul, sqG_add, sq_one, up_mul, up_add, up_one] at h
  have hp : (ofLimb0 (sqIter (prevG u) a) : E) = prevAt (dualE a) u := by
    cases u with
    | zero => show (ofLimb0 (sqIter (0 : G) a) : E) = 0; rw [sq_zero, up_zero]
    | succ u => rfl
  rw [hp] at h
  refine Eq.trans h ?_
  split
  · rw [sq_one, up_one]
  · rw [sq_zero, up_zero]

theorem sT_dual (α : E) (a : Nat) : sT α a = rsum 64 fun u => dualE a u * npow α u := rfl

theorem modulus_sum (α : E) : (rsum 64 fun u => (if modulusAt u then (1 : E) else 0) * npow α u) =
    1 + α + npow α 3 + npow α 4 := by
  rw [show (64 : Nat) = 5 + 59 from rfl, Dsig.Spine.BinPcsVerifyEval.rsum_append_range]
  have tail : (rsum 59 fun y => (if modulusAt (5 + y) then (1 : E) else 0) * npow α (5 + y)) = 0 := by
    refine (rsum_congr' (g := fun _ => (CommRingOps.zero : E)) 59 fun y hy => ?_).trans
      (Dsig.Spine.BinPcsVerifyEval.rsum_zero' 59)
    have : modulusAt (5 + y) = false := by simp [modulusAt]; omega
    rw [this]; show (0 : E) * _ = 0; grind
  rw [tail]
  show (((((0 : E) + 1 * 1) + 1 * (α * 1)) + 0 * npow α 2) + 1 * npow α 3) + 1 * npow α 4 + 0 = _
  grind

/-- **The closed form of a dual sum.** -/
theorem dual_sum (α : E) (a : Nat) :
    sT α a * ((α + xE a) * (xE a * xE a + 1)) = npow α 64 + npow α 4 + npow α 3 + α + 1 := by
  have t := telescope (dualE a) α (xE a) 64
  have last := word_frob a 64 (by decide)
  have h64 : dualE a 64 = 0 := by
    show (ofLimb0 (sqIter (0 : G) a) : E) = 0; rw [sq_zero, up_zero]
  rw [h64, show modulusAt 64 = true from rfl, if_pos rfl] at last
  have sum : (rsum 64 fun u => (prevAt (dualE a) u + xE a * dualE a u) * npow α u) * (xE a * xE a + 1) =
      1 + α + npow α 3 + npow α 4 := by
    rw [← modulus_sum]
    have comm : ∀ y z : E, y * z = z * y := fun y z => by grind
    rw [comm]
    refine (rsum_mul' _ _ 64).symm.trans (rsum_congr' 64 fun u hu => ?_)
    have := word_frob a u (by omega)
    show (xE a * xE a + 1) * ((prevAt (dualE a) u + xE a * dualE a u) * npow α u) = _
    rw [← this]; grind
  rw [sT_dual]
  generalize (rsum 64 fun u => dualE a u * npow α u) = S at *
  generalize (rsum 64 fun u => (prevAt (dualE a) u + xE a * dualE a u) * npow α u) = R at *
  generalize prevAt (dualE a) 64 = p at *
  generalize npow α 64 = q at *
  have e : S * ((α + xE a) * (xE a * xE a + 1)) = (S * (α + xE a)) * (xE a * xE a + 1) := by grind
  rw [e, t]
  have e2 : (R + p * q) * (xE a * xE a + 1) = R * (xE a * xE a + 1) + (p + xE a * 0) * (xE a * xE a + 1) * q := by grind
  rw [e2, sum, last]; grind

/-- The derivative does not vanish. -/
theorem slope_ne (a : Nat) : xE a * xE a + 1 ≠ 0 := by
  intro h
  have last := word_frob a 64 (by decide)
  rw [h, show modulusAt 64 = true from rfl, if_pos rfl] at last
  exact (LawfulIntegralDomain.zero_ne_one (R := E)) (by
    show (0 : E) = 1; rw [← last]; grind)

theorem npow_up (g : G) : ∀ n, npow (ofLimb0 g : E) n = ofLimb0 (npow g n)
  | 0 => up_one.symm
  | n + 1 => by show ofLimb0 g * npow (ofLimb0 g : E) n = _; rw [npow_up g n, ← up_mul]; rfl

theorem npow_sq (g : G) (a : Nat) : ∀ n, npow (sqIter g a) n = sqIter (npow g n) a
  | 0 => (sq_one a).symm
  | n + 1 => by show sqIter g a * npow (sqIter g a) n = _; rw [npow_sq g a n, ← sqG_mul]; rfl

theorem sqG_rsum (f : Nat → G) (a : Nat) : ∀ n, sqIter (rsum n f) a = rsum n fun u => sqIter (f u) a
  | 0 => sq_zero a
  | n + 1 => by show sqIter (rsum n f + f n) a = _; rw [sqG_add, sqG_rsum f a n]; rfl

theorem dual_at (a : Nat) : sT (xE a) a = 1 := by
  have h := congrArg (fun g => (ofLimb0 (sqIter g a) : E)) sum_ok
  simp only [sqG_rsum, sq_one, up_one] at h
  rw [Dsig.Spine.BinPcsVerifyEval.ofLimb0_rsum] at h
  rw [sT_dual, ← h]
  refine rsum_congr' 64 fun u _ => ?_
  show dualE a u * npow (ofLimb0 (x a)) u = _
  rw [npow_up, x, npow_sq, sqG_mul, up_mul]; rfl

/-! ## The rows -/

/-- Cell `i`: slot `i % 512` of lane `i / 512`. -/
def cellAt (w : Seg) (i : Nat) : E := cell reading 9 w (i / 512) (i % 512)

theorem maskOf_eval (m : Nat) : Limbs.eval reading (maskOf m) = F32e m := by
  have limb : ∀ b : Bool, (GF2_64.ofNat (if b then (1 : UInt64) else 0).toNat) = if b then (1 : G) else 0 := by
    intro b; cases b <;> rfl
  have e : ∀ b0 b1 b2 b3 b4 : Bool, reading.ext (if b0 then 1 else 0) (if b1 then 1 else 0) (if b2 then 1 else 0)
      (if b3 then 1 else 0) (if b4 then 1 else 0) =
      rsum 5 fun d => if [b0, b1, b2, b3, b4].getD d false then Dsig.Spine.BinPcsVerifyEval.Yp d else CommRingOps.zero := by
    decide +kernel
  refine (e (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4)).trans (rsum_congr' 5 fun d hd => ?_)
  rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The ring coefficients.** `b` is the first own cell. -/
theorem coefficients_sound {seg : Nat → Seg} {lv a0 b : Nat} (h : (coefficients.piece [lv, a0, b]).Holds reading seg) :
    ∀ i, i < 320 → cellAt (seg 0) (b + coefficient i) = cAt (cellAt (seg 0) a0) i := by
  generalize hps : [lv, a0, b] = ps at h
  have e1 : (P 1).eval ps [] = a0 := by subst hps; rfl
  have e2 : (P 2).eval ps [] = b := by subst hps; rfl
  have row : ∀ r ∈ rows, (r.inst ps []).Holds reading 9 (seg 0) := fun r hr =>
    (h.1 (({ seg := 0, laneVars := P 0, slotVars := 9, tailEnd := some 0, rows := ofList rows } : TRegion).inst ps [])
      (List.mem_filterMap.2 ⟨.region _, List.mem_singleton_self _, rfl⟩)).1 _ (mem_ofList _ _ _ hr)
  generalize hα : cellAt (seg 0) a0 = α
  let C := fun i => cellAt (seg 0) (b + i)
  have eOwn : ∀ i, Term.eval reading 9 (seg 0) 0 ((own i).inst ps []) = C i := fun i => by
    refine (pow_one' _).trans ?_
    show cell reading 9 (seg 0) (((P 2).eval ps [] + i) / 512) (((P 2).eval ps [] + i) % 512) = _
    rw [e2]; rfl
  have eAlpha : ∀ k, Term.eval reading 9 (seg 0) 0 ((RingCoeffs.alpha k).inst ps []) = npow α (2 ^ k) := fun k => by
    show cell reading 9 (seg 0) ((P 1).eval ps [] / 512) ((P 1).eval ps [] % 512) ^ 2 ^ k = _
    rw [e1, show cell reading 9 (seg 0) (a0 / 512) (a0 % 512) = α from hα, pow_sq, sq_npow]
  have one : Limbs.eval reading Forest.one = 1 := by
    show Limbs.eval reading (Fibers.word 1) = _; rw [word_eval, up_one]
  -- Every defining row, read on lane 0.
  have def' : ∀ (x y : List TTerm) (kx ky : Limbs) (out : Nat), define (lin x kx) (lin y ky) out ∈ rows →
      C out = (tsum reading 9 (seg 0) 0 ps [] x + Limbs.eval reading kx) * (tsum reading 9 (seg 0) 0 ps [] y + Limbs.eval reading ky) := by
    intro x y kx ky out hm
    have r := row_sum (l := 0) (row _ hm) (Nat.zero_le _) Nat.zero_lt_one
    simp only [tsum_cons, tsum_nil, eOwn, k0] at r
    rw [← r]; grind
  have head : ∀ {r : TRow}, r = define (lin [RingCoeffs.alpha 0]) (lin [RingCoeffs.alpha 1]) cube → r ∈ rows := fun h => h ▸ List.mem_cons_self ..
  have n1 : npow α (2 ^ 0) = α := by show α * (1 : E) = α; grind
  have hcube : C cube = npow α 3 := by
    rw [def' [RingCoeffs.alpha 0] [RingCoeffs.alpha 1] {} {} cube (head rfl)]
    simp only [tsum_cons, tsum_nil, eAlpha, k0]
    rw [show (3 : Nat) = 2 ^ 0 + 2 ^ 1 from rfl, SigmaSound.npow_add]; grind
  have inDual : ∀ a, a < 64 → ∀ r ∈ dualRows a, r ∈ rows := fun a ha r hr =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, hr⟩))))
  have hs : ∀ a, a < 64 → C (dual a) = sT α a := by
    intro a ha
    have hd := def' [RingCoeffs.alpha 0] [] (Fibers.word (x a)) (Fibers.word (slope a)) (denominator a) (inDual a ha _ (List.mem_cons_self ..))
    have hq := def' [own (denominator a)] [own (inverse a)] {} {} (product a)
      (inDual a ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hm := row_sum (l := 0) (row _ (inDual a ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      (Nat.zero_le _) Nat.zero_lt_one
    have hf := row_sum (l := 0) (row _ (inDual a ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))))) (Nat.zero_le _) Nat.zero_lt_one
    simp only [tsum_cons, tsum_nil, eOwn, eAlpha, word_eval, slope_eq, k0, one, n1, modulus, hcube] at hd hq hm hf
    have hx : (ofLimb0 (x a) : E) = xE a := rfl
    rw [hx] at hd
    have closed := dual_sum α a
    have p64 : npow α (2 ^ 6) = npow α 64 := rfl
    have p4 : npow α (2 ^ 2) = npow α 4 := rfl
    rw [p64, p4] at hf
    by_cases h0 : C (denominator a) = 0
    · -- alpha is `x`: the masked row makes the cell one, which the sum is.
      have hy : C (dual a) = 1 := by
        rw [h0] at hq
        have := self_add (1 : E)
        grind
      have hαx : α = xE a := by
        have z : CommRingOps.mul (α + xE a) (xE a * xE a + 1) = (CommRingOps.zero : E) := by
          show (α + xE a) * (xE a * xE a + 1) = 0
          rw [← h0, hd]; grind
        rcases (LawfulIntegralDomain.mul_eq_zero_iff _ _).1 z with z | z
        · have z : α + xE a = 0 := z
          have := self_add (xE a); grind
        · exact absurd z (slope_ne a)
      rw [hy, hαx, dual_at]
    · refine LawfulIntegralDomain.mul_left_cancel (a := C (denominator a)) h0 ?_
      show C (denominator a) * C (dual a) = C (denominator a) * sT α a
      have e : C (denominator a) * sT α a = sT α a * ((α + xE a) * (xE a * xE a + 1)) := by rw [hd]; grind
      rw [e, closed]; grind
  have h192 : C alpha192 = npow α 192 := by
    rw [def' [RingCoeffs.alpha 6] [RingCoeffs.alpha 7] {} {} alpha192 (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))))]
    simp only [tsum_cons, tsum_nil, eAlpha, k0]
    rw [show (192 : Nat) = 2 ^ 6 + 2 ^ 7 from rfl, SigmaSound.npow_add]; grind
  have ht : ∀ c, c < 5 → (tsum reading 9 (seg 0) 0 ps [] ((List.range 5).map fun v => own (scaled c v))) = tT α c := by
    intro c hc
    have e : (tsum reading 9 (seg 0) 0 ps [] ((List.range 5).map fun v => own (scaled c v))) = rsum 5 fun v => C (scaled c v) := by
      rw [← foldr_rsum]; simp only [tsum, List.foldr_map, eOwn]
    rw [e, tT]
    refine rsum_congr' 5 fun v hv => ?_
    have m : scaledRow c v ∈ rows := List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map_of_mem (List.mem_range.2 hv)⟩)))
    have pw : ∀ (y : List TTerm) (ky : Limbs), power v = lin y ky →
        tsum reading 9 (seg 0) 0 ps [] y + Limbs.eval reading ky = npow α (64 * v) →
        C (scaled c v) = CommRingOps.mul (F32e ((dualYFrob c).getD v 0)) (npow α (64 * v)) := by
      intro y ky hy hv
      have r := def' y [] ky (maskOf ((dualYFrob c).getD v 0)) (scaled c v) (by rw [← hy]; exact m)
      rw [hv, maskOf_eval, tsum_nil] at r
      rw [r]; show _ = F32e ((dualYFrob c).getD v 0) * npow α (64 * v); grind
    rcases show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega with rfl | rfl | rfl | rfl | rfl
    · exact pw [] Forest.one rfl (by rw [tsum_nil, one]; show (0 : E) + 1 = (1 : E); grind)
    · exact pw [RingCoeffs.alpha 6] {} rfl (by simp only [tsum_cons, tsum_nil, eAlpha, k0]; show npow α 64 + 0 + 0 = npow α 64; grind)
    · exact pw [RingCoeffs.alpha 7] {} rfl (by simp only [tsum_cons, tsum_nil, eAlpha, k0]; show npow α 128 + 0 + 0 = npow α 128; grind)
    · exact pw [own alpha192] {} rfl (by simp only [tsum_cons, tsum_nil, eOwn, h192, k0]; show npow α 192 + 0 + 0 = npow α 192; grind)
    · exact pw [RingCoeffs.alpha 8] {} rfl (by simp only [tsum_cons, tsum_nil, eAlpha, k0]; show npow α 256 + 0 + 0 = npow α 256; grind)
  intro i hi
  have m : coefficientRow i ∈ rows := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  have r := def' [own (dual (i % 64))] ((List.range 5).map fun v => own (scaled (i % 5) v)) {} {} (coefficient i) m
  rw [ht _ (Nat.mod_lt _ (by decide))] at r
  simp only [tsum_cons, tsum_nil, eOwn, k0, hs _ (Nat.mod_lt i (show 0 < 64 by decide))] at r
  show C (coefficient i) = _
  rw [r, cAt_eq]
  show _ = tT α (i % 5) * sT α (i % 64); grind

#assert_std_axioms dual_sum dual_at coefficients_sound

end Dsig.Sheetpan.RingCoeffsSound
