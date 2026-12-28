import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.PointsSound`: the coordinates of a draw's folds

`points_sound`: on every table that satisfies `Fibers.points`, a draw's lane
holds the twiddles and points of the code's coset (`BinPcsVerify.twiddle`,
`BinPcsVerify.point`) at the places the draw addresses.
-/

namespace Dsig.Sheetpan.FibersSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (twBases twiddle point foldPair foldFiber foldFiberGo Subspaces mulG)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add ofLimb0_one)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum lin_eval limbs_zero)
open Dsig.Sheetpan.FoldCoset (G bits low row f f_add)

set_option autoImplicit false

attribute [local instance] instE

section points
variable {ops : Nat → UInt64 → UInt64} {seg : Nat → Seg} {s : Sched} {draws sel : Nat}

/-- The rows of `points` on the lane of draw `q`, read as equations. -/
structure PointRows (ops : Nat → UInt64 → UInt64) (s : Sched) (R : UInt64) (W : Nat → UInt64) : Prop where
  first : (ops (sll s.k0) R &&& UInt64.ofNat (2 ^ s.dom - 2 ^ s.k0)) ^^^ (UInt64.ofNat (2 ^ s.dom) ^^^ ops 0 (W 0)) = 0
  shift : ∀ st b, st < 2 → b < s.depth (st + 1) - 1 →
    W (shiftAt s st b) = ops (sll (62 - (s.start (st + 1) - s.k0) - b)) R
  delta : ∀ st b, st < 2 → b < s.depth (st + 1) - 1 →
    W (deltaAt s st b) = ops (sar 63) (W (shiftAt s st b)) &&& UInt64.ofNat (s.basis (s.start (st + 1)) b).val
  next : ∀ st, st < 2 → (ops (srl (s.start (st + 1) - s.k0)) R &&& 1) ^^^
    ((List.range (s.depth (st + 1) - 1)).foldl (fun acc b => acc ^^^ W (deltaAt s st b))
      (W (s.start (st + 1)) ^^^ W (pointAt s st))) = 0
  image : ∀ st loc, st < 3 → loc < s.depth st → 
    el (W (if loc + 1 = s.depth st then pointAt s st else s.start st + loc + 1)) =
      f (el (W (s.start st + loc))) * s.scale (s.start st + loc)

theorem point_rows (hops : Shifts ops) (h2 : sel < 2) (hs : s = .of sel)
    (hw : (points.piece [draws, sel]).WordsHold ops seg) (h : (points.piece [draws, sel]).Holds reading seg)
    (q : Nat) (hq : q < draws) : PointRows ops s (seg 0 (q * 32)) (fun j => seg 1 (q * 32 + j)) := by
  subst hs
  generalize hs : Sched.of sel = s
  have hp : (points.piece [draws, sel]).items = (pointItems s).map (TItem.inst [draws, sel] []) := by
    subst hs
    simp only [points, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by exact h2), eval_ofList]; rfl
  have hl := link_holds hp h (List.mem_cons_self ..) q hq (0, 0) (by simp [TLink.inst, Many.eval, pairInst, Ex.eval])
  have hW := word_holds hp hw (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hF := (region_holds hp h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1
  have raw : seg 1 (q * 32 + rawAt s) = seg 0 (q * 32) := by
    simp [TLink.inst, Ex.eval] at hl; rw [hl]; congr 1; omega
  have words : ∀ r ∈ pointWords s, ((r.inst [draws, sel] []).Holds ops 5 seg 1) := fun r hr =>
    hW _ (mem_ofList _ _ _ hr)
  have fields : ∀ r ∈ pointFields s, ((r.inst [draws, sel] []).Holds reading 2 (seg 1)) := fun r hr =>
    hF _ (mem_ofList _ _ _ hr)
  have inStage : ∀ st, st < 2 → ∀ r ∈ stageRows s st, r ∈ pointWords s := fun st hst r hr => by
    rcases show st = 0 ∨ st = 1 by omega with rfl | rfl <;> simp [pointWords, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have r := words _ (List.mem_cons_self ..) q (Nat.zero_le _) (by simpa [firstRow, TWRow.inst, Ex.eval, P] using hq)
    simp only [firstRow, TWRow.inst, wlin_eval, wt, List.foldl_cons, List.foldl_nil, WRow.crossVal, Option.map_none,
      TLane.inst, LaneRef.resolve, Ex.eval, show 2 ^ 5 = 32 from rfl, raw] at r
    simpa using r
  · intro st b hst hb
    have r := words _ (inStage st hst (bitRow s st b) (by
      simp only [stageRows, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inl ⟨b, hb, by simp⟩)) q
      (Nat.zero_le _) (by simpa [bitRow, TWRow.inst, Ex.eval, P] using hq)
    simp only [bitRow, TWRow.inst, wlin_eval, wt, List.foldl_cons, List.foldl_nil, WRow.crossVal, Option.map_none,
      TLane.inst, LaneRef.resolve, Ex.eval, show 2 ^ 5 = 32 from rfl, raw, hops.id] at r
    simpa [WLin.eval, TWLin.inst, Many.eval, Ex.eval] using r
  · intro st b hst hb
    have r := words _ (inStage st hst (basisRow s st b) (by
      simp only [stageRows, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inl ⟨b, hb, by simp⟩)) q
      (Nat.zero_le _) (by simpa [basisRow, TWRow.inst, Ex.eval, P] using hq)
    simp only [basisRow, TWRow.inst, wlin_eval, wt, List.foldl_cons, List.foldl_nil, WRow.crossVal, Option.map_none,
      TLane.inst, LaneRef.resolve, Ex.eval, show 2 ^ 5 = 32 from rfl, hops.id] at r
    simp only [UInt64.reduceOfNat, UInt64.zero_xor, UInt64.xor_zero] at r
    exact (UInt64.xor_eq_zero_iff.1 r).symm
  · intro st hst
    have r := words _ (inStage st hst (nextRow s st) (by simp [stageRows])) q
      (Nat.zero_le _) (by simpa [nextRow, TWRow.inst, Ex.eval, P] using hq)
    simp only [nextRow, TWRow.inst, wlin_eval, wt, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map, WRow.crossVal, Option.map_none,
      TLane.inst, LaneRef.resolve, Ex.eval, show 2 ^ 5 = 32 from rfl, raw, hops.id] at r
    simpa using r
  · intro st loc hst hloc
    have r := row_sum (l := q) (fields _ (show imageRow s (s.start st + loc) (if loc + 1 = s.depth st then pointAt s st
        else s.start st + loc + 1) ∈ pointFields s by
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;>
        simp only [pointFields, List.mem_append, imageRows, List.mem_map, List.mem_range]
      · exact .inl (.inl ⟨loc, hloc, rfl⟩)
      · exact .inl (.inr ⟨loc, hloc, rfl⟩)
      · exact .inr ⟨loc, hloc, rfl⟩)) (Nat.zero_le _) (by simpa [Ex.eval, P] using hq)
    simp only [tsum_cons, tsum_nil, eval_word, eval_gf, pow_two', word_eval, k0, show 2 ^ (2 + 3) = 32 from rfl] at r
    apply up_inj
    rw [up_mul, FoldCoset.f, up_add, up_mul]
    grind

end points

/-! ## The coset -/

theorem mask_nat (x : UInt64) (k d : Nat) (hk : k ≤ d) (hd : d < 64) :
    ((x <<< UInt64.ofNat k) &&& UInt64.ofNat (2 ^ d - 2 ^ k)).toNat = x.toNat % 2 ^ (d - k) * 2 ^ k := by
  have h64 : 2 ^ d - 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hd)
  have hsplit : 2 ^ d - 2 ^ k = (2 ^ (d - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel hk, Nat.one_mul]
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega),
    UInt64.toNat_ofNat_of_lt' h64, Nat.mod_eq_of_lt (show k < 64 by omega), hsplit]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : k ≤ i
  · by_cases h2 : i - k < d - k
    · simp [h1, h2, show i < 64 by omega]
    · simp [h2]
  · simp [h1]

theorem point_even (T : Subspaces) (i j : Nat) : point T i (2 * j) = twiddle T i j := by
  show GF2_64.ofNat (2 * j % 2) + twiddle T i (2 * j / 2) = _
  rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]
  show (0 : G) + _ = _; grind

theorem foldl_low (g : Nat → UInt64) (l : List G) (c : Nat) (a : UInt64) : ∀ n,
    (∀ b, b < n → el (g b) = if c.testBit b then l.getD b 0 else 0) →
    el ((List.range n).foldl (fun acc b => acc ^^^ g b) a) = el a + low l c n
  | 0, _ => by simp only [List.range_zero, List.foldl_nil, low]; grind
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, el_xor,
      foldl_low g l c a n (fun b hb => h b (by omega)), h n (by omega), low]
    grind

section coset
variable {ops : Nat → UInt64 → UInt64} (hops : Shifts ops) {s : Sched} (hg : Good s) {R : UInt64} {W : Nat → UInt64}
  (h : PointRows ops s R W)
include hg h

/-- The layers of a stage from its first coordinate. -/
theorem stage_points (st : Nat) (hst : st < 3)
    (h0 : el (W (s.start st)) = twiddle s.tw (s.start st) (index s R st * 2 ^ (s.depth st - 1))) :
    (∀ loc, loc < s.depth st → el (W (s.start st + loc)) =
      twiddle s.tw (s.start st + loc) (index s R st * 2 ^ (s.depth st - 1 - loc))) ∧
    el (W (pointAt s st)) = point s.tw (s.start (st + 1)) (index s R st) := by
  have hlast : s.start (st + 1) ≤ s.steps := by
    rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> simp [Sched.steps, Sched.start] <;> omega
  have hstart := start_succ s st hst
  have image : ∀ loc, loc < s.depth st → el (W (s.start st + loc)) =
        twiddle s.tw (s.start st + loc) (index s R st * 2 ^ (s.depth st - 1 - loc)) →
      el (W (if loc + 1 = s.depth st then pointAt s st else s.start st + loc + 1)) =
        point s.tw (s.start st + loc + 1) (index s R st * 2 ^ (s.depth st - 1 - loc)) := by
    intro loc hloc hx
    rw [h.image st loc hst hloc, hx]
    exact (FoldCoset.point_succ s.dom (s.steps + 1) (s.start st + loc) _ (by omega)
      (hg.base _ (by omega))).symm
  have layers : ∀ loc, loc < s.depth st → el (W (s.start st + loc)) =
      twiddle s.tw (s.start st + loc) (index s R st * 2 ^ (s.depth st - 1 - loc)) := by
    intro loc
    induction loc with
    | zero => intro _; simpa using h0
    | succ loc ih =>
      intro hloc
      have := image loc (by omega) (ih (by omega))
      rw [if_neg (by omega)] at this
      rw [← Nat.add_assoc, this, show s.depth st - 1 - loc = s.depth st - 1 - (loc + 1) + 1 by omega, Nat.pow_succ,
        show ∀ a b : Nat, a * (b * 2) = 2 * (a * b) by intro a b; grind, point_even]
  refine ⟨layers, ?_⟩
  have hp := hg.pos st hst
  have := image (s.depth st - 1) (by omega) (layers _ (by omega))
  rw [if_pos (by omega), Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
  rw [this, hstart]; congr 1; omega

include hops

theorem first_point : el (W 0) = twiddle s.tw 0 (index s R 0 * 2 ^ (s.depth 0 - 1)) := by
  have hs := hg.small
  have hk : 1 ≤ s.k0 := hg.pos 0 (by decide)
  have hk' : s.k0 ≤ s.steps := by simp only [Sched.steps, Sched.start]; omega
  have hd : s.dom = 13 + s.steps := rfl
  have e := h.first
  rw [hops.id, hops.sll _ _ (by omega)] at e
  have hw : W 0 = UInt64.ofNat (2 ^ s.dom) ^^^ ((R <<< UInt64.ofNat s.k0) &&& UInt64.ofNat (2 ^ s.dom - 2 ^ s.k0)) := by
    have e' := UInt64.xor_eq_zero_iff.1 e
    rw [e', ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  have hi : index s R 0 = R.toNat % 2 ^ (s.dom - s.k0) := by
    simp [index, Sched.start]
  have hj : index s R 0 * 2 ^ (s.k0 - 1) < 2 ^ (s.dom - 1) := by
    rw [hi, show s.dom - 1 = (s.dom - s.k0) + (s.k0 - 1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  show _ = twiddle (twBases s.dom (s.steps + 1)) 0 (index s R 0 * 2 ^ (s.k0 - 1))
  rw [FoldCoset.twiddle_zero_word _ _ _ (by omega) (by omega) hj, el, hw, UInt64.toNat_xor,
    UInt64.toNat_ofNat_of_lt' (show 2 ^ s.dom < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega)), mask_nat _ _ _ (by omega) (by omega),
    ← hi, show 2 * (index s R 0 * 2 ^ (s.k0 - 1)) = index s R 0 * 2 ^ s.k0 by
      rw [show s.k0 = s.k0 - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; grind]

/-- A stage's folded point gives the first coordinate of the next stage. -/
theorem next_point (st : Nat) (hst : st < 2)
    (hy : el (W (pointAt s st)) = point s.tw (s.start (st + 1)) (index s R st)) :
    el (W (s.start (st + 1))) =
      twiddle s.tw (s.start (st + 1)) (index s R (st + 1) * 2 ^ (s.depth (st + 1) - 1)) := by
  have hs := hg.small
  have h1 := start_succ s st (by omega)
  have h2 := start_succ s (st + 1) (by omega)
  have hk := hg.pos (st + 1) (by omega)
  have h0 : s.k0 ≤ s.start (st + 1) := by
    rcases show st = 0 ∨ st = 1 by omega with rfl | rfl <;> simp [Sched.start]
  have hlast : s.start (st + 1 + 1) ≤ s.steps := by
    rcases show st = 0 ∨ st = 1 by omega with rfl | rfl <;> simp [Sched.steps, Sched.start]
  have hd : s.dom = 13 + s.steps := rfl
  generalize hF : s.start (st + 1) - s.k0 = F at *
  generalize hK : s.depth (st + 1) = K at *
  generalize hN : s.dom - s.k0 = N at *
  have hq : index s R st = R.toNat % 2 ^ N / 2 ^ F := by simp only [index, hN, hF]
  have hq' : index s R (st + 1) = index s R st / 2 / 2 ^ (K - 1) := by
    simp only [index, hN]
    rw [show s.start (st + 1 + 1) - s.k0 = F + (1 + (K - 1)) by omega, hF, Nat.pow_add, Nat.pow_add, Nat.pow_one,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have bit : ∀ b, F + b < N → (index s R st).testBit b = R.toNat.testBit (F + b) := by
    intro b hb
    rw [hq, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.add_comm b F]
    simp [hb]
  have e := h.next st hst
  rw [hF, hK, hops.srl _ _ (by omega)] at e
  have e := congrArg el (UInt64.xor_eq_zero_iff.1 e)
  rw [foldl_low _ (row s.tw (s.start (st + 1))).2 (index s R st / 2 % 2 ^ (K - 1)) _ (K - 1) (by
    intro b hb
    rw [h.delta st b hst (by omega), h.shift st b hst (by omega), hF, hops.sar, hops.sll _ _ (by omega)]
    have hb' : (index s R st / 2 % 2 ^ (K - 1)).testBit b =
        (R <<< UInt64.ofNat (62 - F - b)).toNat.testBit 63 := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two, bit (b + 1) (by omega), UInt64.toNat_shiftLeft,
        UInt64.toNat_ofNat_of_lt' (show 62 - F - b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 62 - F - b < 64 by omega),
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      simp only [hb, show 63 < 64 by omega, show 63 ≥ 62 - F - b by omega, decide_true, Bool.true_and]
      congr 1; omega
    rw [hb']
    split
    · rw [show (0xffffffffffffffff : UInt64) = -1 from rfl, UInt64.neg_one_and, el_ofNat]; rfl
    · rw [UInt64.zero_and]; rfl), el_xor, hy] at e
  have hbit : el (R >>> UInt64.ofNat F &&& 1) = GF2_64.ofNat (index s R st % 2) := by
    rw [el, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (show F < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show F < 64 by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod,
      FoldCoset.ofNat_bit, Nat.testBit_shiftRight, ← bit 0 (by omega), ← FoldCoset.ofNat_bit]
  rw [hbit, ← FoldCoset.bits_low _ (K - 1) _ (Nat.mod_lt _ (Nat.two_pow_pos _))] at e
  have sp := FoldCoset.twiddle_split s.tw (s.start (st + 1)) (K - 1) (index s R st / 2 / 2 ^ (K - 1))
    (index s R st / 2 % 2 ^ (K - 1)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.div_add_mod'] at sp
  have pt : point s.tw (s.start (st + 1)) (index s R st) =
    GF2_64.ofNat (index s R st % 2) + twiddle s.tw (s.start (st + 1)) (index s R st / 2) := rfl
  rw [pt, sp] at e
  rw [hq']
  have a1 := FoldCoset.add_self (GF2_64.ofNat (index s R st % 2))
  have a2 := FoldCoset.add_self (bits (index s R st / 2 % 2 ^ (K - 1)) (row s.tw (s.start (st + 1))).2)
  have a3 := FoldCoset.add_self (el (W (s.start (st + 1))))
  grind

/-- **The coordinates of a draw.** On the lane of a draw with raw word `R`,
    word `start st + loc` is the twiddle of that fold step at the first pair
    that the draw's fiber has in layer `loc`, and word `pointAt st` is the
    point to which the fiber folds, on the coset `BinPcsVerify.twBases` of
    the schedule. -/
theorem points_sound (st : Nat) (hst : st < 3) :
    (∀ loc, loc < s.depth st → el (W (s.start st + loc)) =
      twiddle s.tw (s.start st + loc) (index s R st * 2 ^ (s.depth st - 1 - loc))) ∧
    el (W (pointAt s st)) = point s.tw (s.start (st + 1)) (index s R st) := by
  have p0 := stage_points hg h 0 (by decide) (first_point hops hg h)
  have p1 := stage_points hg h 1 (by decide) (next_point hops hg h 0 (by decide) p0.2)
  have p2 := stage_points hg h 2 (by decide) (next_point hops hg h 1 (by decide) p1.2)
  rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact p2

end coset

#assert_std_axioms point_rows points_sound

end Dsig.Sheetpan.FibersSound
