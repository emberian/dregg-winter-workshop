import Dsig.Sheetpan.Paths
import Dsig.Sheetpan.RouteSound

/-!
# `Dsig.Sheetpan.PathsSound`: what the path rows say of each Keccak instance

`paths_sound`: on every table that satisfies `Paths.paths t`, the input of the
instance of draw `q` at level `l` of stage `st` is the block of an addressed
node: the tree, the level and the parent's index in their words, the padding,
and the digest below in the half that the draw's place selects. The last
output is the root in the draw's lane. `PanZk.Zkvm.CyclePaths` reads it as
`BinPcsVerify.rootFromOpening`.
-/

namespace Dsig.Sheetpan.PathsSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers Dsig.Sheetpan.Paths
open Dsig.Sheetpan.FibersSound (Shifts Good bySched_eval wlin_eval word_holds)
open Dsig.Sheetpan.Forest (P)
open Dsig.Sheetpan.Route (height)

set_option autoImplicit false

/-- The row of draw `q` at level `l` of stage `st`. -/
def row (s : Sched) (t draws first st l q : Nat) : Nat := first + (before s t st + l) * draws + q
/-- The row whose output is the digest below level `l`. -/
def below (s : Sched) (t draws first leaf st l q : Nat) : Nat :=
  if l = 0 then leaf + q else row s t draws first st (l - 1) q

/-- What the rows of a slot of `t` trees say, by draw, tree and level. `W` is
    the Keccak segment, input row `r` from word `32 r`, its output from word
    `32 (inst + r)`. -/
structure PathRows (s : Sched) (t draws inst first : Nat) (leaf : Nat → Nat) (R W : Seg) (q st : Nat) : Prop where
  tree : ∀ l, l < height s st → W (32 * row s t draws first st l q + 12) = UInt64.ofNat st
  level : ∀ l, l < height s st → W (32 * row s t draws first st l q + 13) = UInt64.ofNat (l + 1)
  parent : ∀ l, l < height s st →
    (W (32 * row s t draws first st l q + 14)).toNat = (R (q * 32 + (1 + st))).toNat / 2 ^ (l + 1)
  domain : ∀ l, l < height s st → W (32 * row s t draws first st l q + 15) = 0x1b
  top : ∀ l, l < height s st → W (32 * row s t draws first st l q + 16) = 0x8000000000000000
  zeros : ∀ l, l < height s st → ∀ j, j < 8 → W (32 * row s t draws first st l q + (17 + j)) = 0
  child : ∀ l, l < height s st → ∀ w, w < 6 →
    W (32 * row s t draws first st l q + ((if (R (q * 32 + (1 + st))).toNat / 2 ^ l % 2 = 1 then 6 else 0) + w)) =
      W (32 * (inst + below s t draws first (leaf st) st l q) + w)
  root : ∀ w, w < 6 →
    W (32 * (inst + row s t draws first st (height s st - 1) q) + w) = R (q * 32 + (4 + 6 * st) + w)

/-- A word row, read as an equation on an active lane. -/
def wsum (ops : Nat → UInt64 → UInt64) (wv : Nat) (w : Seg) (l : Nat) (ps : List Nat) (ts : List TWTerm) (c : Nat) :
    UInt64 :=
  ts.foldl (fun acc t => acc ^^^ ops (t.op.eval ps [])
    (w (((t.lane.inst ps []).resolve l) * 2 ^ wv + t.word.eval ps []))) (UInt64.ofNat c)

theorem wrow_sum {ops : Nat → UInt64 → UInt64} {wv sg l : Nat} {seg : Nat → Seg} {ps : List Nat} {start count : Ex}
    {a b c : List TWTerm} {ca cb cc : Nat} {dst : Option Ex} {cross : Option TCross}
    (h : (({ start, count, a := wlin a ca, b := wlin b cb, c := wlin c cc, dst, cross } : TWRow).inst ps []).Holds ops wv seg sg)
    (h1 : start.eval ps [] ≤ l) (h2 : l < start.eval ps [] + count.eval ps []) :
    wsum ops wv (seg sg) l ps a ca &&& (wsum ops wv (seg sg) l ps b cb ^^^ (match cross with
      | none => 0
      | some x => ops (x.op.eval ps []) (seg (x.seg.eval ps [])
          ((x.laneBase.eval ps [] + (l - start.eval ps [])) * 2 ^ x.wordVars.eval ps [] + x.word.eval ps [])))) =
      wsum ops wv (seg sg) l ps c cc := by
  have r := h l h1 h2
  simp only [TWRow.inst, wlin_eval] at r
  have r := UInt64.xor_eq_zero_iff.1 r
  cases cross <;> exact r

theorem lits_mem {ps : List Nat} {xs : List (Nat × Nat)} {a b : Nat} (h : (a, b) ∈ xs) :
    (a, b) ∈ (lits xs).eval pairInst ps [] := by
  rw [lits, eval_ofList, List.map_map]
  exact List.mem_map.2 ⟨(a, b), h, rfl⟩

theorem shr_one (x : UInt64) : (x >>> UInt64.ofNat 1).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (UInt64.ofNat 1).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]

theorem top_bit (x : UInt64) : (x <<< UInt64.ofNat 63).toNat.testBit 63 = decide (x.toNat % 2 = 1) := by
  rw [UInt64.toNat_shiftLeft, show (UInt64.ofNat 63).toNat % 64 = 63 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, ← Nat.testBit_zero]
  simp

section
variable {ops : Nat → UInt64 → UInt64} {seg : Nat → Seg} {s : Sched}
  {t draws inst first l0 l1 l2 bv tv sel : Nat}

/-- **The path rows.** `hadj`: the paths begin after the last leaf block of
    the last tree, whose first level reads its child from there. -/
theorem paths_sound (hops : Shifts ops) (ht : t = 1 ∨ t = 3) (h2 : sel < 2) (hs : s = .of sel)
    (hw : ((paths t).piece [draws, inst, first, l0, l1, l2, bv, tv, sel]).WordsHold ops seg)
    (hl : ((paths t).piece [draws, inst, first, l0, l1, l2, bv, tv, sel]).Linked seg)
    (hadj : [l0, l1, l2].getD (t - 1) 0 + draws = first) (q : Nat) (hq : q < draws) (st : Nat) (hst : st < t) :
    PathRows s t draws inst first (fun st => [l0, l1, l2].getD st 0) (seg 0) (seg 2) q st := by
  subst hs
  have facts : ∀ st, st < t → 2 ≤ height (.of sel) st ∧
      before (.of sel) t st + height (.of sel) st ≤ before (.of sel) t 0 + height (.of sel) 0 ∧ height (.of sel) st ≤ 20 := by
    rcases ht with rfl | rfl <;> rcases show sel = 0 ∨ sel = 1 by omega with rfl | rfl <;> decide
  generalize hs : Sched.of sel = s at *
  obtain ⟨hh, hroom, -⟩ := facts st hst
  have hlow : height s st ≤ 20 := (facts st hst).2.2
  have hst3 : st < 3 := by rcases ht with rfl | rfl <;> omega
  generalize hps : [draws, inst, first, l0, l1, l2, bv, tv, sel] = ps at *
  have hp : ((paths t).piece ps).items = (pathItems s t).map (TItem.inst ps []) := by
    have e : (P 8).eval ps [] = sel := by subst hps; rfl
    subst hs
    simp only [paths, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by rw [e]; exact h2), e, eval_ofList]
  have hm : st ∈ order t := by simp [order, hst]
  have e0 : (P 0).eval ps [] = draws := by subst hps; rfl
  have e1 : (P 1).eval ps [] = inst := by subst hps; rfl
  have e2 : (P 2).eval ps [] = first := by subst hps; rfl
  have eleaf : (leafAt st).eval ps [] = [l0, l1, l2].getD st 0 := by
    subst hps; rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> rfl
  have elevel : ∀ l, (Paths.level s t st l).eval ps [] = (before s t st + l) * draws := fun l => by
    show _ * (P 0).eval ps [] = _; rw [e0]; rfl
  have erow : ∀ l, (rowAt s t st l).eval ps [] = first + (before s t st + l) * draws := fun l => by
    show (P 2).eval ps [] + (Paths.level s t st l).eval ps [] = _; rw [e2, elevel]
  have link : ∀ k ∈ pathLinks s t, (k.inst ps []).Holds seg := fun k hk =>
    hl _ (List.mem_filterMap.2 ⟨.link (k.inst ps []), by
      rw [hp]; exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hk)), rfl⟩)
  have hfix := word_holds hp hw (List.mem_append_right _ (List.mem_cons_self ..))
  have hpair := word_holds hp hw (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hchild := word_holds hp hw (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  -- The constants of a draw's lane.
  have fixed : ∀ c, c < 24 → seg 1 (q * 32 + c) = UInt64.ofNat (constant c) := by
    intro c hc
    have r := wrow_sum (l := q) (hfix _ (mem_ofList _ _ _ (List.mem_map_of_mem (f := fixedRow) (List.mem_range.2 hc))))
      (Nat.zero_le _) (by show q < 0 + (P 0).eval ps []; rw [e0]; omega)
    have r : 0 &&& (0 ^^^ 0) = UInt64.ofNat (constant c) ^^^ ops 0 (seg 1 (q * 2 ^ 5 + c)) := r
    rw [hops.id, UInt64.zero_and] at r
    exact (UInt64.xor_eq_zero_iff.1 r.symm).symm
  have block : ∀ l, l < height s st → ∀ a b, (a, b) ∈ blockPairs st l → a < 24 →
      seg 2 (32 * row s t draws first st l q + b) = UInt64.ofNat (constant a) := by
    intro l hl a b hab ha
    have := link (blockLink s t st l) (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨st, hm,
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hl))⟩)) q
      (by show q < (P 0).eval ps []; rw [e0]; exact hq) (a, b) (lits_mem hab)
    have : seg 1 (0 + q * 2 ^ 5 + a) = seg 2 (32 * (rowAt s t st l).eval ps [] + q * 2 ^ 5 + b) := this
    rw [erow] at this
    rw [← fixed a ha, show q * 32 + a = 0 + q * 2 ^ 5 + a by omega, this, row]
    congr 1; omega
  -- The pairs: the parent's index and the bit that selects the child.
  have pairRow : ∀ r ∈ pairRows s t st, (r.inst ps []).Holds ops 1 seg 1 := fun r hr =>
    hpair _ (mem_ofList _ _ _ (List.mem_flatMap.2 ⟨st, hm, hr⟩))
  let pw := fun l c => seg 1 ((pairs + (before s t st + l) * draws + q) * 2 + c)
  have split : ∀ k, (before s t st + k) * draws = before s t st * draws + k * draws := fun k => Nat.add_mul ..
  have firstPair : ∀ c op, routeRow s t st c op ∈ pairRows s t st → pw 0 c = ops op (seg 0 (q * 32 + (1 + st))) := by
    intro c op hmem
    have r := wrow_sum (l := pairs + (before s t st + 0) * draws + q) (pairRow _ hmem)
      (by show pairs + (Paths.level s t st 0).eval ps [] ≤ _; rw [elevel]; omega)
      (by show _ < pairs + (Paths.level s t st 0).eval ps [] + (P 0).eval ps []; rw [elevel, e0]; omega)
    have r : UInt64.ofNat (2 ^ 64 - 1) &&& (0 ^^^ ops op (seg 0 ((0 + (pairs + (before s t st + 0) * draws + q -
        (pairs + (Paths.level s t st 0).eval ps []))) * 2 ^ 5 + (1 + st)))) = 0 ^^^ ops 0 (pw 0 c) := r
    rw [elevel, show 0 + (pairs + (before s t st + 0) * draws + q - (pairs + (before s t st + 0) * draws)) = q by omega,
      hops.id, UInt64.zero_xor, UInt64.zero_xor, show UInt64.ofNat (2 ^ 64 - 1) = -1 from rfl, UInt64.neg_one_and,
      show 2 ^ 5 = 32 from rfl] at r
    exact r.symm
  have abovePair : ∀ c op, c < 2 → aboveRow s t st c op ∈ pairRows s t st → ∀ l, l + 1 < height s st →
      pw (l + 1) c = ops op (pw l 0) := by
    intro c op hc hmem l hl
    have room : l * draws + q < (height s st - 1) * draws := by
      calc l * draws + q < (l + 1) * draws := by rw [Nat.add_mul]; omega
        _ ≤ (height s st - 1) * draws := Nat.mul_le_mul_right _ (by omega)
    have e3 : (l + 1) * draws = l * draws + 1 * draws := Nat.add_mul ..
    have r := wrow_sum (l := pairs + (before s t st + (l + 1)) * draws + q) (pairRow _ hmem)
      (by show pairs + (Paths.level s t st 1).eval ps [] ≤ _
          rw [elevel, split, split, e3]; omega)
      (by show _ < pairs + (Paths.level s t st 1).eval ps [] + (height s st - 1) * (P 0).eval ps []
          rw [elevel, e0, split, split, e3]; omega)
    have hlane : ((TLane.shift 0 (P 0)).inst ps []).resolve (pairs + (before s t st + (l + 1)) * draws + q) =
        pairs + (before s t st + l) * draws + q := by
      show (((pairs + (before s t st + (l + 1)) * draws + q : Nat) : Int) + (((0 : Nat) : Int) - ((P 0).eval ps [] : Nat))).toNat = _
      rw [e0, split, split, e3]; omega
    rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · have r : 0 &&& (0 ^^^ 0) = (0 ^^^ ops 0 (pw (l + 1) 0)) ^^^ ops op (seg 1 (((TLane.shift 0 (P 0)).inst ps []).resolve
          (pairs + (before s t st + (l + 1)) * draws + q) * 2 ^ 1 + 0)) := r
      rw [hlane, UInt64.zero_and, UInt64.zero_xor, hops.id] at r
      exact UInt64.xor_eq_zero_iff.1 r.symm
    · have r : 0 &&& (0 ^^^ 0) = (0 ^^^ ops op (seg 1 (((TLane.shift 0 (P 0)).inst ps []).resolve
          (pairs + (before s t st + (l + 1)) * draws + q) * 2 ^ 1 + 0))) ^^^ ops 0 (pw (l + 1) 1) := r
      rw [hlane, UInt64.zero_and, UInt64.zero_xor, hops.id] at r
      exact (UInt64.xor_eq_zero_iff.1 r.symm).symm
  have parent : ∀ l, l < height s st → (pw l 0).toNat = (seg 0 (q * 32 + (1 + st))).toNat / 2 ^ (l + 1) := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [firstPair 0 (srl 1) (by simp [pairRows]), hops.srl 1 _ (by decide), shr_one]
    | succ l ih =>
      intro hl
      rw [abovePair 0 (srl 1) (by decide) (by simp [pairRows]) l hl, hops.srl 1 _ (by decide), shr_one, ih (by omega),
        Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have select : ∀ l, l < height s st → ops (sar 63) (pw l 1) =
      if (seg 0 (q * 32 + (1 + st))).toNat / 2 ^ l % 2 = 1 then 0xffffffffffffffff else 0 := by
    intro l hl
    rw [hops.sar]
    cases l with
    | zero =>
      rw [firstPair 1 (sll 63) (by simp [pairRows]), hops.sll 63 _ (by decide), top_bit]
      simp
    | succ l =>
      rw [abovePair 1 (sll 63) (by decide) (by simp [pairRows]) l hl, hops.sll 63 _ (by decide), top_bit,
        parent l (by omega)]
      simp
  have hidx : ∀ l, l < height s st → seg 2 (32 * row s t draws first st l q + 14) = pw l 0 := by
    intro l hl
    have room : (before s t st + l) * draws + q < (before s t 0 + height s 0) * draws := by
      calc (before s t st + l) * draws + q < (before s t st + l + 1) * draws := by rw [Nat.add_mul _ 1]; omega
        _ ≤ (before s t 0 + height s 0) * draws := Nat.mul_le_mul_right _ (by omega)
    have := link (indexLink s t) (List.mem_cons_self ..) ((before s t st + l) * draws + q)
      (by show _ < (before s t 0 + height s 0) * (P 0).eval ps []; rw [e0]; exact room) (0, 14) (lits_mem (by simp))
    have : seg 1 (2 * pairs + ((before s t st + l) * draws + q) * 2 ^ 1 + 0) =
        seg 2 (32 * (P 2).eval ps [] + ((before s t st + l) * draws + q) * 2 ^ 5 + 14) := this
    rw [e2] at this
    simp only [pw, row]
    rw [show 32 * (first + (before s t st + l) * draws + q) + 14 =
      32 * first + ((before s t st + l) * draws + q) * 2 ^ 5 + 14 by omega, ← this]
    congr 1; omega
  -- The digest below, at `n` levels from level `k`, whose outputs start at row `f`.
  have childAt : ∀ (k n : Nat) (cnt child : Ex), cnt.eval ps [] = n →
      (∀ w, w < 6 → childRow (rowAt s t st k) cnt child w ∈ childRows s t st) →
      ∀ l, k ≤ l → l < k + n → l < height s st → ∀ w, w < 6 →
      seg 2 (32 * row s t draws first st l q +
          ((if (seg 0 (q * 32 + (1 + st))).toNat / 2 ^ l % 2 = 1 then 6 else 0) + w)) =
        seg 2 (32 * (inst + (child.eval ps [] + (l - k) * draws + q)) + w) := by
    intro k n cnt child hn hmem l hk hl hlh w hw
    obtain ⟨m, rfl⟩ : ∃ m, l = k + m := ⟨l - k, by omega⟩
    have e3 : (before s t st + (k + m)) * draws = (before s t st + k) * draws + m * draws := by
      rw [← Nat.add_assoc]; exact Nat.add_mul ..
    have room : m * draws + q < n * draws := by
      calc m * draws + q < (m + 1) * draws := by rw [Nat.add_mul]; omega
        _ ≤ n * draws := Nat.mul_le_mul_right _ (by omega)
    have r := wrow_sum (l := row s t draws first st (k + m) q) (hchild _ (mem_ofList _ _ _ (List.mem_flatMap.2 ⟨st, hm, hmem w hw⟩)))
      (by rw [erow, row, e3]; omega)
      (by show _ < (rowAt s t st k).eval ps [] + cnt.eval ps [] * (P 0).eval ps []; rw [erow, e0, hn, row, e3]; omega)
    have hlane : ((TLane.shift (P 1 + child) (rowAt s t st k)).inst ps []).resolve (row s t draws first st (k + m) q) =
        inst + (child.eval ps [] + m * draws + q) := by
      show (((row s t draws first st (k + m) q : Nat) : Int) + ((((P 1).eval ps [] + child.eval ps [] : Nat) : Int) -
        ((rowAt s t st k).eval ps [] : Nat))).toNat = _
      rw [e1, erow, row, e3]; omega
    have hpairs : pairs + (rowAt s t st k).eval ps [] - (P 2).eval ps [] + (row s t draws first st (k + m) q -
        (rowAt s t st k).eval ps []) = pairs + (before s t st + (k + m)) * draws + q := by
      rw [erow, e2, row, e3]; omega
    have r : ((0 ^^^ ops 0 (seg 2 (row s t draws first st (k + m) q * 2 ^ 5 + w))) ^^^
          ops 0 (seg 2 (row s t draws first st (k + m) q * 2 ^ 5 + (w + 6)))) &&&
        (0 ^^^ ops (sar 63) (seg 1 ((pairs + (rowAt s t st k).eval ps [] - (P 2).eval ps [] + (row s t draws first st (k + m) q -
          (rowAt s t st k).eval ps [])) * 2 ^ 1 + 1))) =
        (0 ^^^ ops 0 (seg 2 (row s t draws first st (k + m) q * 2 ^ 5 + w))) ^^^
          ops 0 (seg 2 (((TLane.shift (P 1 + child) (rowAt s t st k)).inst ps []).resolve (row s t draws first st (k + m) q) * 2 ^ 5 + w)) := r
    rw [hlane, hpairs, show (pairs + (before s t st + (k + m)) * draws + q) * 2 ^ 1 + 1 =
      (pairs + (before s t st + (k + m)) * draws + q) * 2 + 1 from rfl] at r
    have sel := select (k + m) hlh
    simp only [pw] at sel
    simp only [sel, UInt64.zero_xor, hops.id, show 2 ^ 5 = 32 from rfl] at r
    rw [Nat.add_sub_cancel_left, show 32 * (inst + (child.eval ps [] + m * draws + q)) + w =
      (inst + (child.eval ps [] + m * draws + q)) * 32 + w by omega]
    have rw' : ∀ j, 32 * row s t draws first st (k + m) q + j = row s t draws first st (k + m) q * 32 + j := fun j => by omega
    split at r <;> rename_i hb
    · rw [show (0xffffffffffffffff : UInt64) = -1 from rfl, UInt64.and_neg_one] at r
      simp only [hb, ite_true, rw']
      rw [show 6 + w = w + 6 by omega]
      have r := congrArg (seg 2 (row s t draws first st (k + m) q * 32 + w) ^^^ ·) r
      simp only [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor] at r
      exact r
    · rw [UInt64.and_zero] at r
      simp only [hb, ite_false, rw', Nat.zero_add]
      exact UInt64.xor_eq_zero_iff.1 r.symm
  have hb : ∀ l, l < height s st → ∀ w, w < 6 →
      seg 2 (32 * row s t draws first st l q + ((if (seg 0 (q * 32 + (1 + st))).toNat / 2 ^ l % 2 = 1 then 6 else 0) + w)) =
        seg 2 (32 * (inst + below s t draws first ([l0, l1, l2].getD st 0) st l q) + w) := by
    intro l hl w hw
    by_cases hlast : st + 1 = t
    · have := childAt 0 (height s st) (.lit (height s st)) (leafAt st) rfl (fun w hw => by
        simp only [childRows, hlast, ite_true]; exact List.mem_map_of_mem (List.mem_range.2 hw)) l (by omega) (by omega) hl w hw
      rw [this, eleaf, Nat.sub_zero]
      congr 3
      cases l with
      | zero => simp [below]
      | succ l =>
        have hz : before s t st = 0 := by simp [before, hlast]
        have hlf : [l0, l1, l2].getD st 0 + draws = first := by rw [← hadj, show t - 1 = st by omega]
        have e3 : (l + 1) * draws = l * draws + 1 * draws := Nat.add_mul ..
        simp only [below, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, row, hz, Nat.zero_add]; omega
    · cases l with
      | zero =>
        have := childAt 0 1 1 (leafAt st) rfl (fun w hw => by
          simp only [childRows, hlast, ite_false]
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hw))) 0 (by omega) (by omega) hl w hw
        rw [this, eleaf]; congr 3; simp [below]
      | succ l =>
        have := childAt 1 (height s st - 1) (.lit (height s st - 1)) (rowAt s t st 0) rfl (fun w hw => by
          simp only [childRows, hlast, ite_false]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hw))) (l + 1) (by omega) (by omega) hl w hw
        rw [this, erow, Nat.add_sub_cancel]
        congr 3
        simp only [below, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, row, split]; omega
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl j hj => ?_, hb, fun w hw => ?_⟩
  · rw [block l hl st 12 (by simp [blockPairs]) (by omega)]
    simp [constant, domainAt, topAt, show st ≠ 22 by omega, show st ≠ 23 by omega]
  · rw [block l hl (l + 1) 13 (by simp [blockPairs]) (by omega)]
    simp [constant, domainAt, topAt, show l + 1 ≠ 22 by omega, show l + 1 ≠ 23 by omega]
  · rw [hidx l hl, parent l hl]
  · rw [block l hl domainAt 15 (by simp [blockPairs]) (by decide)]; rfl
  · rw [block l hl topAt 16 (by simp [blockPairs]) (by decide)]; rfl
  · rw [block l hl 0 (17 + j) (List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (0, 17 + i)) (List.mem_range.2 hj)))
      (by decide)]; rfl
  · have := link (rootLink s t st) (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨st, hm, List.mem_append_right _ (List.mem_cons_self ..)⟩))
      q (by show q < (P 0).eval ps []; rw [e0]; exact hq) (w, w) (lits_mem (List.mem_map_of_mem (f := fun w => (w, w)) (List.mem_range.2 hw)))
    have : seg 2 (32 * ((P 1).eval ps [] + (rowAt s t st (height s st - 1)).eval ps []) + q * 2 ^ 5 + w) =
      seg 0 (4 + 6 * st + q * 2 ^ 5 + w) := this
    rw [e1, erow] at this
    rw [show q * 32 + (4 + 6 * st) + w = 4 + 6 * st + q * 2 ^ 5 + w by omega, ← this, row]
    congr 1; omega

end

#assert_std_axioms paths_sound

end Dsig.Sheetpan.PathsSound
