import Dsig.Sheetpan.Route
import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.RouteSound`: a draw's lane agrees with the transcript

`route_sound`: on every table that satisfies `Route.route`, the lane of draw
`q` starts with the raw word that the transcript drew, its word `1 + st` is
the draw's place in the tree of stage `st` (`FibersSound.index`, the premise
of `FibersSound.opened_folds`), every lane has the one root of each tree, the
fibers' coins are the transcript's, and the read ports hold the last folds.
-/

namespace Dsig.Sheetpan.RouteSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers Dsig.Sheetpan.Route
open Dsig.Sheetpan.FibersSound (Shifts Good index bySched_eval wlin_eval reading)
open Dsig.Sheetpan.Forest (P)

set_option autoImplicit false

/-- What the route's rows say, by draw, tree and word. -/
structure Routed (seg : Nat → Seg) (s : Sched) (draws raw alpha beta inner root stride trees port : Nat) : Prop where
  raw : ∀ q, q < draws → seg 1 (q * 32) = seg 0 (raw + q)
  place : ∀ q, q < draws → ∀ st, st < trees → st < 3 → (seg 1 (q * 32 + (1 + st))).toNat = index s (seg 1 (q * 32)) st
  root : ∀ q, q < draws → ∀ st, st < trees → st < 3 → ∀ j, j < 6 →
    seg 1 (q * 32 + (4 + 6 * st) + j) = if st = 0 then seg 4 (root + j) else seg 0 (inner + 8 * (st - 1) + j)
  alpha : ∀ i, i < s.steps → ∀ j, j < 5 →
    seg 2 (coins * 2 ^ stride + 8 * alphaAt 0 + i * 8 + j) = seg 0 (alpha + i * 64 + j)
  beta : ∀ i, i < s.steps → ∀ j, j < 5 →
    seg 2 (coins * 2 ^ stride + 8 * betaAt 0 + i * 8 + j) = seg 0 (beta + i * 8 + j)
  last : 2 < trees → ∀ q, q < draws → ∀ j, j < 5 →
    seg 3 (port + q * 8 + j) = seg 2 (8 * foldAt 2 + q * 2 ^ stride + j)

theorem pairs_mem {ps : List Nat} {width j : Nat} (hj : j < width) :
    (j, j) ∈ (ofList ((List.range width).map fun i => ((.lit i, .lit i) : Ex × Ex))).eval pairInst ps [] := by
  rw [eval_ofList, List.map_map]
  exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem span_eq {seg : Nat → Seg} {ps : List Nat} {src stride dst width : Nat} {base target step n : Ex} {copy : Bool}
    (h : ((span src base stride dst target step n width copy).inst ps []).Holds seg) (i j : Nat)
    (hi : i < n.eval ps []) (hj : j < width) :
    seg src (base.eval ps [] + i * 2 ^ stride + j) = seg dst (target.eval ps [] + i * 2 ^ step.eval ps [] + j) :=
  h i hi _ (pairs_mem hj)

theorem place_nat (R : UInt64) (N F : Nat) (hF : F ≤ N) (hN : N < 64) :
    (UInt64.ofNat (2 ^ (N - F) - 1) &&& R >>> UInt64.ofNat F).toNat = R.toNat % 2 ^ N / 2 ^ F := by
  have hs : 2 ^ (N - F) - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hs,
    UInt64.toNat_ofNat_of_lt' (show F < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show F < 64 by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow, Nat.add_comm F i]
  by_cases h : i < N - F
  · simp [h, show i + F < N by omega]
  · simp [h, show ¬ i + F < N by omega]

theorem route_sound {ops : Nat → UInt64 → UInt64} (hops : Shifts ops) {seg : Nat → Seg} {s : Sched} (hg : Good s)
    {draws raw alpha beta inner root stride trees port sel : Nat} (h2 : sel < 2) (hs : s = .of sel)
    (hw : (route.piece [draws, raw, alpha, beta, inner, root, stride, trees, port, sel]).WordsHold ops seg)
    (hl : (route.piece [draws, raw, alpha, beta, inner, root, stride, trees, port, sel]).Linked seg) :
    Routed seg s draws raw alpha beta inner root stride trees port := by
  subst hs
  generalize hs : Sched.of sel = s at *
  generalize hps : [draws, raw, alpha, beta, inner, root, stride, trees, port, sel] = ps at *
  have g : ∀ i, (P i).eval ps [] = ps.getD i 0 := fun _ => rfl
  have hp : (route.piece ps).items = (Many.app (links s) (.app (.when (.lt 2 (P 7)) (.one (.link lastFold))) (.app rootLinks
      (.one (.word { seg := 1, laneVars := 7, wordVars := 5, rows := places s }))))).eval TItem.inst ps [] := by
    have e : (P 9).eval ps [] = sel := by subst hps; rfl
    subst hs
    simp only [route, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by rw [e]; exact h2), e]
  have lt1 : 1 < trees → (Ex.lt 1 (P 7)).eval ps [] ≠ 0 := fun h => by subst hps; simp [Ex.eval, P, h]
  have lt2 : 2 < trees → (Ex.lt 2 (P 7)).eval ps [] ≠ 0 := fun h => by subst hps; simp [Ex.eval, P, h]
  have link : ∀ l : TLink, .link (l.inst ps []) ∈ (route.piece ps).items → (l.inst ps []).Holds seg := fun l h =>
    hl _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)
  have hdraws := link Route.draws (by rw [hp]; simp [Many.eval, links, TItem.inst])
  have halpha := link (alphas s) (by rw [hp]; simp [Many.eval, links, TItem.inst])
  have hbeta := link (betas s) (by rw [hp]; simp [Many.eval, links, TItem.inst])
  have e7 : ps.getD 7 0 = trees := by subst hps; rfl
  have hroot : ∀ st, st < trees → st < 3 → ((rootLink st).inst ps []).Holds seg ∧ ((chainLink st).inst ps []).Holds seg := by
    intro st h1 h3
    refine ⟨link _ ?_, link _ ?_⟩ <;> rw [hp] <;>
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;>
      simp [Many.eval, rootLinks, TItem.inst, lt1, lt2, h1]
  have hrow : ∀ st, st < trees → st < 3 → ((placeRow s st).inst ps []).Holds ops 5 seg 1 := by
    intro st h1 h3
    have r := hw (({ seg := 1, laneVars := 7, wordVars := 5, rows := places s } : TWRegion).inst ps [])
      (List.mem_filterMap.2 ⟨.word (({ seg := 1, laneVars := 7, wordVars := 5, rows := places s } : TWRegion).inst ps []),
        by rw [hp]; simp [Many.eval, TItem.inst], rfl⟩)
    refine r _ ?_
    show _ ∈ (places s).eval TWRow.inst ps []
    rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;>
      simp [Many.eval, places, lt1, lt2, h1]
  have e0 : ps.getD 0 0 = draws := by subst hps; rfl
  have e1 : ps.getD 1 0 = raw := by subst hps; rfl
  have e2 : ps.getD 2 0 = alpha := by subst hps; rfl
  have e3 : ps.getD 3 0 = beta := by subst hps; rfl
  have e4 : ps.getD 4 0 = inner := by subst hps; rfl
  have e5 : ps.getD 5 0 = root := by subst hps; rfl
  have e6 : ps.getD 6 0 = stride := by subst hps; rfl
  have e8 : ps.getD 8 0 = port := by subst hps; rfl
  refine ⟨fun q hq => ?_, fun q hq st h1 h3 => ?_, fun q hq st h1 h3 j hj => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_,
    fun h1 q hq j hj => ?_⟩
  · have := span_eq hdraws q 0 (by rw [g, e0]; exact hq) Nat.zero_lt_one
    simp only [g, e1, Ex.eval, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at this
    exact this.symm
  · have r := hrow st h1 h3 q (Nat.zero_le _) (by
      show q < 0 + (P 0).eval ps []; rw [g, e0]; omega)
    have hsm := hg.small
    have hd : s.dom = 13 + s.steps := rfl
    have hF : dropped s st ≤ s.dom - s.k0 := by
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;>
        simp only [dropped, Sched.dom, Sched.steps, Sched.start] <;> omega
    have sh : ∀ x, ops (if dropped s st = 0 then 0 else srl (dropped s st)) x = x >>> UInt64.ofNat (dropped s st) := by
      intro x
      split
      · rename_i h0
        rw [h0, hops.id]
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_shiftRight]; simp
      · exact hops.srl _ _ (by omega)
    simp only [placeRow, TWRow.inst, wlin_eval, wt, List.foldl_cons, List.foldl_nil, WRow.crossVal, Option.map_none,
      TLane.inst, LaneRef.resolve, Ex.eval, sh, hops.id, show 2 ^ 5 = 32 from rfl, Nat.add_zero] at r
    have r : (UInt64.ofNat (2 ^ height s st - 1) &&& (UInt64.ofNat 0 ^^^ seg 1 (q * 32) >>> UInt64.ofNat (dropped s st) ^^^ 0)) ^^^
      (UInt64.ofNat 0 ^^^ seg 1 (q * 32 + (1 + st))) = 0 := r
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_xor, UInt64.zero_xor, UInt64.xor_zero] at r
    rw [← UInt64.xor_eq_zero_iff.1 r, height, place_nat _ _ _ hF (by omega)]
    rfl
  · obtain ⟨hr, hc⟩ := hroot st h1 h3
    have chain : ∀ q, q < draws → seg 1 (q * 32 + (4 + 6 * st) + j) = seg 1 (4 + 6 * st + j) := by
      intro q
      induction q with
      | zero => intro _; rw [Nat.zero_mul, Nat.zero_add]
      | succ q ih =>
        intro hq
        have := span_eq hc q j (by show q < (P 0).eval ps [] - 1; rw [g, e0]; omega) hj
        simp only [Ex.eval, eval_ofNat, show 2 ^ 5 = 32 from rfl] at this
        rw [← ih (by omega), show (q + 1) * 32 + (4 + 6 * st) + j = 4 + 6 * st + 32 + q * 32 + j by omega, ← this]
        congr 1; omega
    rw [chain q hq]
    by_cases h0 : st = 0
    · subst h0
      have hr : ((span 4 (P 5) 0 1 4 0 1 6 true).inst ps []).Holds seg := hr
      have := span_eq hr 0 j Nat.zero_lt_one hj
      simp only [g, e5, eval_ofNat, Nat.zero_mul, Nat.add_zero] at this
      exact this.symm
    · simp only [rootLink, h0, ite_false] at hr ⊢
      have := span_eq hr 0 j Nat.zero_lt_one hj
      simp only [eval_add, g, e4, Ex.eval, Nat.zero_mul, Nat.add_zero] at this
      exact this.symm
  · have := span_eq halpha i j hi hj
    simp only [eval_add, g, e2, e6, Ex.eval, eval_ofNat, show 2 ^ 3 = 8 from rfl, show 2 ^ 6 = 64 from rfl] at this
    exact this.symm
  · have := span_eq hbeta i j hi hj
    simp only [eval_add, g, e3, e6, Ex.eval, eval_ofNat, show 2 ^ 3 = 8 from rfl] at this
    exact this.symm
  · have hlf := link lastFold (by rw [hp]; simp [Many.eval, TItem.inst, lt2 h1])
    have := hlf q (by show q < (P 0).eval ps []; rw [g, e0]; exact hq) (j, j) (pairs_mem hj)
    have : seg 2 (8 * foldAt 2 + q * 2 ^ ps.getD 6 0 + j) = seg 3 (ps.getD 8 0 + q * 2 ^ 3 + j) := this
    rw [e6, e8] at this
    exact this.symm

#assert_std_axioms route_sound

end Dsig.Sheetpan.RouteSound
