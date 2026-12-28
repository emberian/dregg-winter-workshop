import Dsig.Sheetpan.Sigma
import Dsig.Sheetpan.WeightSound

/-!
# `Dsig.Sheetpan.SigmaSound`: the sum of the packed words at alpha

`sum_sound`: on every table that satisfies `Sigma.sigma`, slot 6 of the last
of the 64 lanes is `sigma 320 c alpha = sum_(k < 320) alpha ^ k c_k`, `c_k`
word `k / 64` of lane `k % 64`'s packed slot, and alpha the coin that the
piece links. The transpose rows say which words those are.
-/

namespace Dsig.Sheetpan.SigmaSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerifyEval (evalCoeffs_cl rsum_congr' rsum_blocks)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Sigma
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.FibersSound
open Dsig.Sheetpan.WeightSound (at' pow_sq)
open Dsig.Sheetpan.FoldCoset (G)

set_option autoImplicit false
set_option maxRecDepth 8000

attribute [local instance] instE

theorem npow_add (a : E) (m : Nat) : ∀ n, npow a (m + n) = npow a m * npow a n
  | 0 => by show npow a m = npow a m * (1 : E); grind
  | n + 1 => by
    show a * npow a (m + n) = npow a m * (a * npow a n)
    rw [npow_add a m n]; grind

theorem sq_npow (a : E) : ∀ i, sqIter a i = npow a (2 ^ i)
  | 0 => by show a = a * (1 : E); grind
  | i + 1 => by
    have two : ∀ n, npow (a * a) n = npow a (2 * n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show a * a * npow (a * a) n = a * (a * npow a (2 * n))
        rw [ih]; grind
    show sqIter (a * a) i = _
    rw [sq_npow (a * a) i, two, Nat.pow_succ, Nat.mul_comm]

section
variable {seg : Nat → Seg} {lv lanes base eta alphaWord high top : Nat}

/-- Coefficient `k`: word `k / 64` of the packed slot of lane `k % 64`. -/
def packed (w : Seg) (base k : Nat) : G := el (w ((base + k % 64) * 64 + 56 + k / 64))

theorem sum_sound (h : (sigma.piece [lv, lanes, base, eta, alphaWord, high, top]).Holds reading seg) :
    cell reading 3 (seg 0) (base + 63) 6 =
      Dsig.Crypto.RingSwitchSubfield.sigma 320 (fun k => ofLimb0 (packed (seg 0) base k)) (at' (seg 2) alphaWord) := by
  generalize hps : [lv, lanes, base, eta, alphaWord, high, top] = ps at h
  have e2 : (P 2).eval ps [] = base := by subst hps; rfl
  have e4 : (P 4).eval ps [] = alphaWord := by subst hps; rfl
  have row : ∀ x ∈ sumRows, (x.inst ps []).Holds reading 3 (seg 0) := fun x hx => by
    refine (h.1 (({ seg := 0, laneVars := P 0, slotVars := 3, tailStart := P 3, rows := ofList sumRows } : TRegion).inst ps [])
      (List.mem_filterMap.2 ⟨.region _, ?_, rfl⟩)).1 _ (mem_ofList _ _ _ hx)
    simp only [sigma, Tmpl.piece, Many.eval, List.mem_append]
    exact .inr (.inr (List.mem_singleton_self _))
  let X := fun l s => cell reading 3 (seg 0) (base + l) s
  have hl : (alphaIn.inst ps []).Holds seg := h.2 _ (List.mem_filterMap.2 ⟨.link (alphaIn.inst ps []), by
    simp only [sigma, Tmpl.piece, Many.eval, List.mem_append]
    exact .inl (mem_ofList _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), rfl⟩)
  have halpha : X 64 0 = at' (seg 2) alphaWord := by
    have g : ∀ j, j < 5 → seg 2 (alphaWord + 0 * 2 ^ 3 + j) = seg 0 ((base + 64) * 64 + 0 * 2 ^ 3 + j) := fun j hj => by
      have := hl 0 Nat.zero_lt_one (j, j) (by
        show (j, j) ∈ (ofList _).eval pairInst _ _
        rw [eval_ofList, List.map_map]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      have : seg 2 ((P 4).eval ps [] + 0 * 2 ^ 3 + j) = seg 0 (((P 2).eval ps [] + 64) * 64 + 0 * 2 ^ 3 + j) := this
      rwa [e2, e4] at this
    simp only [Nat.zero_mul, Nat.add_zero] at g
    have g0 := g 0 (by decide)
    simp only [Nat.add_zero] at g0
    show at' (seg 0) (((base + 64) * 2 ^ 3 + 0) * 8) = _
    rw [show ((base + 64) * 2 ^ 3 + 0) * 8 = (base + 64) * 64 by omega]
    simp only [at', g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]
  generalize at' (seg 2) alphaWord = alpha at *
  have eSlot : ∀ l i, Term.eval reading 3 (seg 0) (base + l) ((slot i).inst ps []) = X l i := fun l i => pow_one' _
  have eAlpha : ∀ l, Term.eval reading 3 (seg 0) l (alphaT.inst ps []) = X 64 0 := fun l => by
    refine (pow_one' _).trans ?_
    show cell reading 3 (seg 0) ((P 2).eval ps [] + 64) 0 = _; rw [e2]
  have eAlpha64 : ∀ l, Term.eval reading 3 (seg 0) l (alpha64.inst ps []) = X 64 1 := fun l => by
    refine (pow_one' _).trans ?_
    show cell reading 3 (seg 0) ((P 2).eval ps [] + 64) 1 = _; rw [e2]
  have eBefore : ∀ l i, Term.eval reading 3 (seg 0) (base + (l + 1)) ((before i).inst ps []) = X l i := fun l i => by
    refine (pow_one' _).trans ?_
    show cell reading 3 (seg 0) ((((base + (l + 1) : Nat) : Int) + (((0 : Nat) : Int) - ((1 : Nat) : Int))).toNat) i = _
    rw [show (((base + (l + 1) : Nat) : Int) + (((0 : Nat) : Int) - ((1 : Nat) : Int))).toNat = base + l by omega]
  have ePacked : ∀ l d, l < 64 → d < 5 → Term.eval reading 3 (seg 0) (base + l) ((packedT d).inst ps []) =
      ofLimb0 (packed (seg 0) base (64 * d + l)) := fun l d hl hd => by
    refine (pow_one' _).trans ?_
    show (ofLimb0 (el (seg 0 (((base + l) * 2 ^ 3 + 7) * 8 + d))) : E) = _
    rw [packed, show (64 * d + l) % 64 = l by omega, show (64 * d + l) / 64 = d by omega]
    congr 3; omega
  have one : Limbs.eval reading Forest.one = 1 := by
    show Limbs.eval reading (Fibers.word 1) = _; rw [word_eval, up_one]
  have h64 : X 64 1 = npow alpha 64 := by
    have r := row_sum (l := base + 64) (row _ (List.mem_cons_self ..)) (by show (P 2).eval ps [] + 64 ≤ _; rw [e2]; omega)
      (by show _ < (P 2).eval ps [] + 64 + 1; rw [e2]; omega)
    have ef : Term.eval reading 3 (seg 0) (base + 64) (({ slot := 0, frob := 6 } : TTerm).inst ps []) = X 64 0 ^ 2 ^ 6 := rfl
    simp only [tsum_cons, tsum_nil, eSlot, ef, k0] at r
    rw [pow_sq, sq_npow, halpha] at r
    have := self_add (npow alpha (2 ^ 6))
    show _ = npow alpha (2 ^ 6)
    grind
  have start : ∀ {x : TRow}, x ∈ sumRows → x.start.eval ps [] = (P 2).eval ps [] → x.count.eval ps [] = 64 → ∀ l, l < 64 →
      x.start.eval ps [] ≤ base + l ∧ base + l < x.start.eval ps [] + x.count.eval ps [] := by
    intro x _ h1 h2 l hl; rw [h1, h2, e2]; omega
  have hpow : ∀ l, l < 64 → X l 0 = npow alpha l := by
    intro l
    induction l with
    | zero =>
      intro _
      have r := row_sum (l := base + 0) (row (firstLane [slot 0] Forest.one 0) (by simp [sumRows]))
        (by show (P 2).eval ps [] ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 1; rw [e2]; omega)
      simp only [tsum_cons, tsum_nil, eSlot, one, k0] at r
      have := self_add (1 : E)
      show X 0 0 = (1 : E); grind
    | succ l ih =>
      intro hl
      have r := row_sum (l := base + (l + 1)) (row (laterLanes [before 0] [alphaT] [slot 0] 0) (by simp [sumRows]))
        (by show (P 2).eval ps [] + 1 ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 1 + 63; rw [e2]; omega)
      simp only [tsum_cons, tsum_nil, eSlot, eBefore, eAlpha, k0, halpha, ih (by omega)] at r
      show X (l + 1) 0 = alpha * npow alpha l; grind
  let c := fun k => (ofLimb0 (packed (seg 0) base k) : E)
  have horner : ∀ l, l < 64 → X l 4 = rsum 5 fun d => npow alpha (64 * d) * c (64 * d + l) := by
    intro l hl
    have b := fun (x : TRow) hx h1 h2 => start (x := x) hx h1 h2 l hl
    have m4 : each [packedT 4] [alpha64] [slot 1, packedT 3] 0 ∈ sumRows := by simp [sumRows]
    have m3 : each [slot 1] [alpha64] [slot 2, packedT 2] 0 ∈ sumRows := by simp [sumRows]
    have m2 : each [slot 2] [alpha64] [slot 3, packedT 1] 0 ∈ sumRows := by simp [sumRows]
    have m1 : each [slot 3] [alpha64] [slot 4, packedT 0] 0 ∈ sumRows := by simp [sumRows]
    have r4 := row_sum (l := base + l) (row _ m4) (b _ m4 rfl rfl).1 (b _ m4 rfl rfl).2
    have r3 := row_sum (l := base + l) (row _ m3) (b _ m3 rfl rfl).1 (b _ m3 rfl rfl).2
    have r2 := row_sum (l := base + l) (row _ m2) (b _ m2 rfl rfl).1 (b _ m2 rfl rfl).2
    have r1 := row_sum (l := base + l) (row _ m1) (b _ m1 rfl rfl).1 (b _ m1 rfl rfl).2
    simp only [tsum_cons, tsum_nil, eSlot, eAlpha64, k0, h64, ePacked l 4 hl (by decide), ePacked l 3 hl (by decide),
      ePacked l 2 hl (by decide), ePacked l 1 hl (by decide), ePacked l 0 hl (by decide)] at r4 r3 r2 r1
    have p1 : npow alpha (64 * 1) = npow alpha 64 := rfl
    have p2 : npow alpha (64 * 2) = npow alpha 64 * npow alpha 64 := npow_add alpha 64 64
    have p3 : npow alpha (64 * 3) = npow alpha 64 * npow alpha 64 * npow alpha 64 := by
      rw [show 64 * 3 = 64 * 2 + 64 from rfl, npow_add, p2]
    have p4 : npow alpha (64 * 4) = npow alpha 64 * npow alpha 64 * npow alpha 64 * npow alpha 64 := by
      rw [show 64 * 4 = 64 * 3 + 64 from rfl, npow_add, p3]
    show _ = (0 : E) + (1 : E) * c (64 * 0 + l) + npow alpha (64 * 1) * c (64 * 1 + l) + npow alpha (64 * 2) * c (64 * 2 + l) +
      npow alpha (64 * 3) * c (64 * 3 + l) + npow alpha (64 * 4) * c (64 * 4 + l)
    rw [p1, p2, p3, p4]
    simp only [c]
    generalize npow alpha 64 = a at *
    have t3 := self_add (ofLimb0 (packed (seg 0) base (64 * 3 + l)) : E)
    have t2 := self_add (ofLimb0 (packed (seg 0) base (64 * 2 + l)) : E)
    have t1 := self_add (ofLimb0 (packed (seg 0) base (64 * 1 + l)) : E)
    have t0 := self_add (ofLimb0 (packed (seg 0) base (64 * 0 + l)) : E)
    generalize (ofLimb0 (packed (seg 0) base (64 * 4 + l)) : E) = c4 at *
    generalize (ofLimb0 (packed (seg 0) base (64 * 3 + l)) : E) = c3 at *
    generalize (ofLimb0 (packed (seg 0) base (64 * 2 + l)) : E) = c2 at *
    generalize (ofLimb0 (packed (seg 0) base (64 * 1 + l)) : E) = c1 at *
    generalize (ofLimb0 (packed (seg 0) base (64 * 0 + l)) : E) = c0 at *
    have q1 : X l 1 = c4 * a + c3 := by grind
    have q2 : X l 2 = X l 1 * a + c2 := by grind
    have q3 : X l 3 = X l 2 * a + c1 := by grind
    have q4 : X l 4 = X l 3 * a + c0 := by grind
    rw [q4, q3, q2, q1]; grind
  have term : ∀ l, l < 64 → X l 5 = rsum 5 fun d => npow alpha (64 * d + l) * c (64 * d + l) := by
    intro l hl
    have m : each [slot 0] [slot 4] [slot 5] 0 ∈ sumRows := by simp [sumRows]
    have r := row_sum (l := base + l) (row _ m) (start m rfl rfl l hl).1 (start m rfl rfl l hl).2
    simp only [tsum_cons, tsum_nil, eSlot, k0, hpow l hl, horner l hl] at r
    have e : (rsum 5 fun d => npow alpha (64 * d + l) * c (64 * d + l)) =
        npow alpha l * rsum 5 fun d => npow alpha (64 * d) * c (64 * d + l) := by
      refine Eq.trans ?_ (Dsig.Spine.BinPcsVerifyEval.rsum_mul' (npow alpha l) _ 5)
      refine rsum_congr' 5 fun d _ => ?_
      show _ = npow alpha l * (npow alpha (64 * d) * c (64 * d + l))
      rw [npow_add]; grind
    rw [e]; grind
  have run : ∀ l, l < 64 → X l 6 = rsum (l + 1) fun b => rsum 5 fun d => npow alpha (64 * d + b) * c (64 * d + b) := by
    intro l
    induction l with
    | zero =>
      intro _
      have r := row_sum (l := base + 0) (row (firstLane [slot 5, slot 6] {} 1) (by simp [sumRows]))
        (by show (P 2).eval ps [] ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 1; rw [e2]; omega)
      simp only [tsum_cons, tsum_nil, eSlot, k0, term 0 (by decide)] at r
      show _ = (0 : E) + (rsum 5 fun d => npow alpha (64 * d + 0) * c (64 * d + 0))
      have := self_add (rsum 5 fun d => npow alpha (64 * d + 0) * c (64 * d + 0))
      generalize (rsum 5 fun d => npow alpha (64 * d + 0) * c (64 * d + 0)) = y at *
      grind
    | succ l ih =>
      intro hl
      have r := row_sum (l := base + (l + 1)) (row (laterLanes [] [] [slot 5, slot 6, before 6] 1) (by simp [sumRows]))
        (by show (P 2).eval ps [] + 1 ≤ _; rw [e2]; omega) (by show _ < (P 2).eval ps [] + 1 + 63; rw [e2]; omega)
      simp only [tsum_cons, tsum_nil, eSlot, eBefore, k0, term (l + 1) hl, ih (by omega)] at r
      show _ = (rsum (l + 1) fun b => rsum 5 fun d => npow alpha (64 * d + b) * c (64 * d + b)) +
        (rsum 5 fun d => npow alpha (64 * d + (l + 1)) * c (64 * d + (l + 1)))
      have h1 := self_add (rsum 5 fun d => npow alpha (64 * d + (l + 1)) * c (64 * d + (l + 1)))
      have h2 := self_add (rsum (l + 1) fun b => rsum 5 fun d => npow alpha (64 * d + b) * c (64 * d + b))
      generalize (rsum 5 fun d => npow alpha (64 * d + (l + 1)) * c (64 * d + (l + 1))) = y at *
      generalize (rsum (l + 1) fun b => rsum 5 fun d => npow alpha (64 * d + b) * c (64 * d + b)) = u at *
      grind
  have last := run 63 (by decide)
  show X 63 6 = _
  rw [last, Dsig.Crypto.RingSwitchSubfield.sigma, evalCoeffs_cl]
  rw [show (rsum 320 fun k => CommRingOps.mul (ofLimb0 (packed (seg 0) base k) : E) (npow alpha k)) =
    rsum 5 fun d => rsum 64 fun b => CommRingOps.mul (c (64 * d + b)) (npow alpha (64 * d + b)) from
      rsum_blocks (fun k => CommRingOps.mul (c k) (npow alpha k)) 64 5]
  rw [Dsig.Spine.BinPcsVerifyEval.rsum_comm]
  refine rsum_congr' 5 fun d _ => rsum_congr' 64 fun b _ => ?_
  show npow alpha (64 * d + b) * c (64 * d + b) = c (64 * d + b) * npow alpha (64 * d + b)
  grind

end

#assert_std_axioms sum_sound

end Dsig.Sheetpan.SigmaSound
