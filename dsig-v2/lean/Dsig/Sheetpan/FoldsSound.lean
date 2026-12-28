import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.FoldsSound`: the fold rows compute `BinPcsVerify.foldFiber`

`folds_fiber`: on every table that satisfies `Fibers.folds`, whose lanes hold
the coordinates of `Dsig.Sheetpan.PointsSound`, the fold slot of a stage is
`BinPcsVerify.foldFiber` of the draw's fiber at the stage's coins, which is
what the compiled verifier computes
(`Dsig.Verifier.BinPcsCFold.foldFiberC_model`).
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

/-! ## A table of layers is the fiber fold -/

theorem foldPair_eq (lo hi a b : E) (x y : G) :
    foldPair lo hi x y a b = lo + (ofLimb0 x + a + b * ofLimb0 y) * (lo + hi) := by
  show lo + (ofLimb0 x + a + mulG b y) * (lo + hi) = _
  rw [mulG_eq]
  show lo + (ofLimb0 x + a + ofLimb0 y * b) * (lo + hi) = _
  grind

theorem getD_map_range (n u : Nat) (g : Nat → E) (z : E) (hu : u < n) :
    ((List.range n).toArray.map g).getD u z = g u := by
  simp [Array.getD_eq_getD_getElem?, hu]

/-- Layers `C loc u` that fold pair by pair end in `foldFiber`. -/
theorem layers_fold (T : Subspaces) (fc : Array (E × E)) (q k step : Nat) (C : Nat → Nat → E)
    (hC : ∀ loc, loc < k → ∀ u, u < 2 ^ (k - 1 - loc) → C (loc + 1) u =
      foldPair (C loc (2 * u)) (C loc (2 * u + 1)) (twiddle T (step + loc) (q * 2 ^ (k - 1 - loc) + u))
        (point T (step + loc + 1) (q * 2 ^ (k - 1 - loc) + u)) (fc.getD (step + loc) (CommRingOps.zero, CommRingOps.zero)).1
        (fc.getD (step + loc) (CommRingOps.zero, CommRingOps.zero)).2) :
    ∀ n loc (cur : Array E), loc + n = k → cur.size = 2 ^ n → (∀ u, u < 2 ^ n → cur.getD u CommRingOps.zero = C loc u) →
      (foldFiberGo T fc q k step n loc cur).getD 0 CommRingOps.zero = C k 0
  | 0, loc, cur, h, _, hcur => by
    rw [foldFiberGo, hcur 0 (by decide), show loc = k by omega]
  | n + 1, loc, cur, h, hs, hcur => by
    rw [foldFiberGo]
    have half : cur.size / 2 = 2 ^ n := by rw [hs, Nat.pow_succ]; omega
    refine layers_fold T fc q k step C hC n (loc + 1) _ (by omega) (by simp [half]) fun u hu => ?_
    rw [Nat.pow_succ] at hcur
    rw [hC loc (by omega) u (by rw [show k - 1 - loc = n by omega]; exact hu), ← hcur (2 * u) (by omega),
      ← hcur (2 * u + 1) (by omega)]
    rw [half, getD_map_range _ _ _ _ hu, Nat.shiftLeft_eq]
    rfl

/-! ## Rows -/

section folds
variable {seg : Nat → Seg} {s : Sched} {draws sv pr trees sel : Nat}

/-- Lane `l`, slot `i` of the fibers. -/
def slotOf (w : Seg) (sv l i : Nat) : E := cell reading sv w l i
/-- The coin pair of fold step `i`. -/
def coinPair (w : Seg) (sv i : Nat) : E × E := (slotOf w sv coins (alphaAt i), slotOf w sv coins (betaAt i))
/-- Symbol `u` of layer `loc` of stage `st` on lane `q`; layer 0 is the
    fiber, whose first stage is packed eight symbols to a slot. -/
def layer (s : Sched) (w : Seg) (sv q st loc u : Nat) : E :=
  if loc = 0 then (if st = 0 then ofLimb0 (el (w (q * 2 ^ (sv + 3) + u))) else slotOf w sv q (fiberAt st + u))
  else slotOf w sv q (layerAt s st loc u)
/-- The fiber of stage `st` on lane `q`. -/
def fiber (s : Sched) (w : Seg) (sv q st : Nat) : List E := (List.range (2 ^ s.depth st)).map (layer s w sv q st 0)

theorem eval_symbol {w : Seg} {ps env : List Nat} (q st loc u : Nat) :
    Term.eval reading sv w q ((symbol s st loc u).inst ps env) = layer s w sv q st loc u := by
  simp only [symbol, layer]
  split
  · split
    · exact eval_word u
    · exact eval_slot _
  · exact eval_slot _

/-- The rows of layer `loc` of stage `st` on lane `q`. -/
structure LayerRows (s : Sched) (w : Seg) (sv pr q st loc : Nat) : Prop where
  product : slotOf w sv q (pr + (s.start st + loc)) = (coinPair w sv (s.start st + loc)).2 *
    ofLimb0 (el (w (q * 2 ^ (sv + 3) + (coordAt + imageAt s st loc))))
  table : ∀ b, b < highBits s st loc → slotOf w sv coins (tableAt s st loc + b) =
    (coinPair w sv (s.start st + loc)).2 * ofLimb0 (s.delta (s.start st + loc + 1) (2 ^ b))
  pair : ∀ u, u < 2 ^ (s.depth st - loc - 1) → layer s w sv q st (loc + 1) u =
    ((coinPair w sv (s.start st + loc)).1 + ofLimb0 (el (w (q * 2 ^ (sv + 3) + (coordAt + (s.start st + loc))))) +
      slotOf w sv q (pr + (s.start st + loc)) + (if u.testBit 0 then (coinPair w sv (s.start st + loc)).2 else 0) +
      ((List.range (highBits s st loc)).filter fun b => u.testBit (b + 1)).foldr
        (fun b acc => slotOf w sv coins (tableAt s st loc + b) + acc) 0 +
      ofLimb0 (s.delta (s.start st + loc) u)) *
    (layer s w sv q st loc (2 * u) + layer s w sv q st loc (2 * u + 1)) + layer s w sv q st loc (2 * u)

theorem tsum_map {w : Seg} {l : Nat} {ps env : List Nat} (g : Nat → TTerm) (e : Nat → E)
    (h : ∀ b, Term.eval reading sv w l ((g b).inst ps env) = e b) : ∀ xs : List Nat,
    tsum reading sv w l ps env (xs.map g) = xs.foldr (fun b acc => e b + acc) 0
  | [] => rfl
  | b :: xs => by rw [List.map_cons, tsum_cons, tsum_map g e h xs, h]; rfl

theorem fold_rows (h2 : sel < 2) (hs : s = .of sel) (h : (folds.piece [draws, sv, pr, trees, sel]).Holds reading seg)
    (q : Nat) (hq : q < draws) :
    (∀ j, j < s.steps + 3 → seg 1 (q * 2 ^ (sv + 3) + (coordAt + j)) = seg 0 (q * 32 + j)) ∧
    ∀ st, st < trees → st < 3 → ∀ loc, loc < s.depth st → LayerRows s (seg 1) sv pr q st loc := by
  subst hs
  generalize hs : Sched.of sel = s
  have hp : (folds.piece [draws, sv, pr, trees, sel]).items =
      (foldItems s).map (TItem.inst [draws, sv, pr, trees, sel] []) := by
    subst hs
    simp only [folds, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by exact h2), eval_ofList]; rfl
  have hl := link_holds hp h (List.mem_cons_self ..)
  have hF := (region_holds hp h (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  refine ⟨fun j hj => ?_, fun st ht hst loc hloc => ?_⟩
  · have := hl q hq (j, j) (by
      show (j, j) ∈ (ofList _).eval pairInst _ _
      rw [eval_ofList, List.map_map]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    simp only [TLink.inst, Ex.eval, P] at this
    have e : seg 0 (0 + q * 2 ^ 5 + j) = seg 1 (coordAt + q * 2 ^ (sv + 3) + j) := this
    rw [show q * 32 + j = 0 + q * 2 ^ 5 + j by omega, e]; congr 1; omega
  · have rows : ∀ r ∈ layerRows s st loc, (r.inst [draws, sv, pr, trees, sel] []).Holds reading sv (seg 1) := by
      intro r hr
      have hr : r ∈ foldRows s st := List.mem_flatMap.2 ⟨loc, List.mem_range.2 hloc, hr⟩
      refine hF _ ?_
      show _ ∈ (Many.app _ (.app (.when _ _) (.when _ _))).eval TRow.inst _ _
      simp only [Many.eval, List.mem_append]
      have c1 : 1 < trees → (Ex.lt 1 (P 3)).eval [draws, sv, pr, trees, sel] [] ≠ 0 := fun h => by
        simp [Ex.eval, P, h]
      have c2 : 2 < trees → (Ex.lt 2 (P 3)).eval [draws, sv, pr, trees, sel] [] ≠ 0 := fun h => by
        simp [Ex.eval, P, h]
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl
      · exact .inl (mem_ofList _ _ _ hr)
      · exact .inr (.inl (by rw [if_neg (c1 ht)]; exact mem_ofList _ _ _ hr))
      · exact .inr (.inr (by rw [if_neg (c2 ht)]; exact mem_ofList _ _ _ hr))
    refine ⟨?_, fun b hb => ?_, fun u hu => ?_⟩
    · have r := row_sum (l := q) (rows _ (List.mem_cons_self ..)) (Nat.zero_le _) (by simpa [Ex.eval, P] using hq)
      simp only [tsum_cons, tsum_nil, eval_coin, coordinate, eval_word, eval_slot, k0] at r
      simp only [slotOf, coinPair]
      have e : (P 2 + Ex.lit (s.start st + loc)).eval [draws, sv, pr, trees, sel] [] = pr + (s.start st + loc) := rfl
      rw [e] at r
      grind
    · have r := row_sum (l := coins) (rows (tableRow s st loc b) (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.2 hb))))) (Nat.le_refl _) (Nat.lt_succ_self _)
      simp only [tsum_cons, tsum_nil, eval_coin, eval_slot, k0, word_eval, Ex.eval] at r
      simp only [slotOf, coinPair]
      grind
    · have r := row_sum (l := q) (rows (pairRow s st loc u) (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.2 hu))))) (Nat.zero_le _) (by simpa [Ex.eval, P] using hq)
      have odd : tsum reading sv (seg 1) q [draws, sv, pr, trees, sel] []
          (if u.testBit 0 then [coin (betaAt (s.start st + loc))] else []) =
          if u.testBit 0 then (coinPair (seg 1) sv (s.start st + loc)).2 else 0 := by
        split
        · rw [tsum_cons, tsum_nil, eval_coin]; simp only [coinPair, slotOf]; grind
        · rfl
      rw [tsum_append, tsum_append, odd, tsum_map _ _ (fun b => eval_coin _)] at r
      simp only [tsum_cons, tsum_nil, eval_coin, coordinate, eval_word, eval_slot, eval_symbol, k0, word_eval, Ex.eval] at r
      have e : (P 2).eval [draws, sv, pr, trees, sel] [] = pr := rfl
      simp only [eval_add, Ex.eval, e] at r
      have out : layer s (seg 1) sv q st (loc + 1) u = cell reading sv (seg 1) q (layerAt s st (loc + 1) u) := by
        simp only [layer, Nat.add_one_ne_zero, ite_false, slotOf]
      rw [out]
      simp only [coinPair, slotOf] at r ⊢
      have := self_add (layer s (seg 1) sv q st loc (2 * u))
      grind

/-- The products of coins at the set bits of `u` above the lowest. -/
theorem table_sum (beta : E) (l : List G) (u : Nat) (e : Nat → E) : ∀ n,
    (∀ b, b < n → e b = beta * ofLimb0 (l.getD b 0)) →
    ((List.range n).filter fun b => u.testBit (b + 1)).foldr (fun b acc => e b + acc) 0 =
      beta * ofLimb0 (low l (u / 2) n)
  | 0, _ => by simp only [List.range_zero, List.filter_nil, List.foldr_nil, low, up_zero]; grind
  | n + 1, h => by
    have init : ∀ (xs : List Nat) (z : E), xs.foldr (fun b acc => e b + acc) z =
        xs.foldr (fun b acc => e b + acc) 0 + z := by
      intro xs z
      induction xs with
      | nil => simp only [List.foldr_nil]; grind
      | cons b xs ih => simp only [List.foldr_cons]; rw [ih]; grind
    rw [List.range_succ, List.filter_append, List.foldr_append, init, table_sum beta l u e n (fun b hb => h b (by omega)),
      low, up_add, Nat.testBit_div_two]
    cases hb : u.testBit (n + 1)
    · simp only [List.filter_cons, hb, List.filter_nil, List.foldr_nil, Bool.false_eq_true, ite_false, up_zero]; grind
    · simp only [List.filter_cons, hb, List.filter_nil, List.foldr_cons, List.foldr_nil, ite_true, h n (by omega)]; grind

/-- **A stage's fold.** `T` is the code's coset and `idx` the draw's fiber.
    Where the lane holds the stage's coordinates, its fold slot is
    `BinPcsVerify.foldFiber` of its fiber. -/
theorem fold_stage (hg : Good s) {w : Seg} {q st idx : Nat} (hst : st < 3)
    (hx : ∀ loc, loc < s.depth st → el (w (q * 2 ^ (sv + 3) + (coordAt + (s.start st + loc)))) =
      twiddle s.tw (s.start st + loc) (idx * 2 ^ (s.depth st - 1 - loc)))
    (hy : el (w (q * 2 ^ (sv + 3) + (coordAt + pointAt s st))) = point s.tw (s.start (st + 1)) idx)
    (hr : ∀ loc, loc < s.depth st → LayerRows s w sv pr q st loc) :
    slotOf w sv q (foldAt st) =
      foldFiber s.tw ((List.range s.steps).map (coinPair w sv)).toArray idx (s.depth st) (s.start st)
        (fiber s w sv q st) := by
  have hstart := start_succ s st hst
  have hlast : s.start (st + 1) ≤ s.steps := by
    rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> simp [Sched.steps, Sched.start] <;> omega
  have hpos := hg.pos st hst
  have key := layers_fold s.tw ((List.range s.steps).map (coinPair w sv)).toArray idx (s.depth st) (s.start st)
    (layer s w sv q st) (by
      intro loc hloc u hu
      have r := hr loc hloc
      have cp : (((List.range s.steps).map (coinPair w sv)).toArray.getD (s.start st + loc)
          (CommRingOps.zero, CommRingOps.zero)) = coinPair w sv (s.start st + loc) := by
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_range (show s.start st + loc < s.steps by omega), Option.map_some, Option.getD_some]
      rw [cp, foldPair_eq, r.pair u (by rw [show s.depth st - loc - 1 = s.depth st - 1 - loc by omega]; exact hu), hx loc hloc]
      -- The factor of the pair is `x + alpha + beta * y`.
      have x : twiddle s.tw (s.start st + loc) (idx * 2 ^ (s.depth st - 1 - loc) + u) =
          twiddle s.tw (s.start st + loc) (idx * 2 ^ (s.depth st - 1 - loc)) + s.delta (s.start st + loc) u := by
        rw [FoldCoset.twiddle_split _ _ _ _ _ hu, Sched.delta, FoldCoset.delta_eq]
      have y : slotOf w sv q (pr + (s.start st + loc)) +
            (if u.testBit 0 then (coinPair w sv (s.start st + loc)).2 else 0) +
            ((List.range (highBits s st loc)).filter fun b => u.testBit (b + 1)).foldr
              (fun b acc => slotOf w sv coins (tableAt s st loc + b) + acc) 0 =
          (coinPair w sv (s.start st + loc)).2 *
            ofLimb0 (point s.tw (s.start st + loc + 1) (idx * 2 ^ (s.depth st - 1 - loc) + u)) := by
        rw [r.product, table_sum (coinPair w sv (s.start st + loc)).2 (row s.tw (s.start st + loc + 1)).2 u _ _
          (fun b hb => by rw [r.table b hb, Sched.delta, FoldCoset.delta_eq, FoldCoset.bits_two_pow])]
        generalize (coinPair w sv (s.start st + loc)).2 = beta
        have pt : point s.tw (s.start st + loc + 1) (idx * 2 ^ (s.depth st - 1 - loc) + u) =
          GF2_64.ofNat ((idx * 2 ^ (s.depth st - 1 - loc) + u) % 2) +
            twiddle s.tw (s.start st + loc + 1) ((idx * 2 ^ (s.depth st - 1 - loc) + u) / 2) := rfl
        by_cases hl : loc + 1 = s.depth st
        · have hu0 : u = 0 := by
            rw [show s.depth st - 1 - loc = 0 by omega] at hu; simpa using hu
          subst hu0
          simp only [imageAt, hl, ite_true, highBits, show s.depth st - loc - 1 - 1 = 0 by omega, low, up_zero,
            Nat.zero_testBit, Bool.false_eq_true, ite_false]
          rw [hy, show s.depth st - 1 - loc = 0 by omega, Nat.pow_zero, Nat.mul_one, Nat.add_zero, hstart, ← hl,
            ← Nat.add_assoc]
          grind
        · obtain ⟨L, hL⟩ : ∃ L, s.depth st - 1 - loc = L + 1 := ⟨s.depth st - 2 - loc, by omega⟩
          have hx1 := hx (loc + 1) (by omega)
          have hu2 : u / 2 < 2 ^ L := by rw [hL, Nat.pow_succ] at hu; omega
          have e2 : idx * 2 ^ (L + 1) = 2 * (idx * 2 ^ L) := by rw [Nat.pow_succ]; grind
          rw [pt, hL, e2, show (2 * (idx * 2 ^ L) + u) % 2 = u % 2 by omega,
            show (2 * (idx * 2 ^ L) + u) / 2 = idx * 2 ^ L + u / 2 by omega,
            FoldCoset.twiddle_split _ _ _ _ _ hu2, FoldCoset.bits_low _ L _ hu2, FoldCoset.ofNat_bit]
          simp only [imageAt, hl, ite_false, highBits, show s.depth st - loc - 1 - 1 = L by omega]
          rw [show s.depth st - 1 - (loc + 1) = L by omega] at hx1
          rw [Nat.add_assoc (s.start st) loc 1, hx1, up_add, up_add]
          cases u.testBit 0
          · simp only [Bool.false_eq_true, ite_false, up_zero]; grind
          · simp only [ite_true, up_one]; grind
      rw [x, up_add, ← y]
      grind) (s.depth st) 0 (fiber s w sv q st).toArray (by omega) (by simp [fiber]) (by
        intro u hu
        simp only [fiber, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hu,
          Option.map_some, Option.getD_some])
  rw [foldFiber, key]
  have h1 : s.depth st ≠ 0 := by omega
  have hl : layerAt s st (s.depth st) 0 = foldAt st := by
    simp only [layerAt, Nat.sub_self]; omega
  simp only [layer, h1, ite_false, hl]

end folds

#assert_std_axioms layers_fold fold_rows fold_stage

end Dsig.Sheetpan.FibersSound
