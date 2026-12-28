import Dsig.Sheetpan.PointsSound
import Dsig.Sheetpan.FoldsSound
import Dsig.Sheetpan.SelectSound
import Dsig.Sheetpan.FiberSchedules

/-!
# `Dsig.Sheetpan.FibersSound`: an opened fiber folds as the verifier folds it

`opened_folds` puts the three pieces of `Dsig.Sheetpan.Fibers` together at a
registered schedule. For every draw of a satisfied table, each stage's fold
slot is `BinPcsVerify.foldFiber` of the fiber in the table, at the fiber
index the draw's raw word names and the coins of the table, and the next
stage's fiber holds the previous fold (in a pooled opening the slot `out`,
the combination of the tables' folds) at the place the draw addresses.

`points_sound`, `fold_stage` and `select_symbol` are the parts.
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

/-- Symbol `i` of a fiber after the first stage's is a slot. -/
theorem fiber_getD {s : Sched} {w : Seg} {sv q st i : Nat} (hst : st ≠ 0) (hi : i < 2 ^ s.depth st) :
    (fiber s w sv q st).getD i 0 = slotOf w sv q (fiberAt st + i) := by
  simp [fiber, List.getD_eq_getElem?_getD, hi, layer, hst]

/-- **The folds of a draw.** Segments: `route`, `coord` and `fib`. The lanes
    of `fib` have 256 slots and hold the fibers of all three trees; `pr` is
    the slot of the products of coins and coordinates, `out` the slot that
    the second fiber is compared with. `hroute` is what the rows of the
    route say of its words 1 and 2: they are the draw's place in the trees. -/
theorem opened_folds {ops : Nat → UInt64 → UInt64} (hops : Shifts ops) {seg : Nat → Seg}
    {draws sel pr out : Nat} (route coord fib : Nat) (h2 : sel < 2)
    (hPw : (points.piece [draws, sel]).WordsHold ops fun i => seg (if i = 0 then route else coord))
    (hP : (points.piece [draws, sel]).Holds reading fun i => seg (if i = 0 then route else coord))
    (hF : (folds.piece [draws, 8, pr, 3, sel]).Holds reading fun i => seg (if i = 0 then coord else fib))
    (hSw : (select.piece [draws, out, sel]).WordsHold ops fun i => seg (if i = 0 then route else fib))
    (hS : (select.piece [draws, out, sel]).Holds reading fun i => seg (if i = 0 then route else fib))
    (q : Nat) (hq : q < draws)
    (hroute : ∀ st, st < 2 → (seg route (q * 32 + (1 + st))).toNat = index (.of sel) (seg route (q * 32)) st) :
    let s := Sched.of sel
    let idx := index s (seg route (q * 32))
    let coins := ((List.range s.steps).map (coinPair (seg fib) 8)).toArray
    (∀ st, st < 3 → slotOf (seg fib) 8 q (foldAt st) =
      foldFiber (twBases s.dom (s.steps + 1)) coins (idx st) (s.depth st) (s.start st) (fiber s (seg fib) 8 q st)) ∧
    (fiber s (seg fib) 8 q 1).getD (idx 0 % 2 ^ s.depth 1) 0 = slotOf (seg fib) 8 q out ∧
    (fiber s (seg fib) 8 q 2).getD (idx 1 % 2 ^ s.depth 2) 0 = slotOf (seg fib) 8 q (foldAt 1) := by
  intro s idx coins
  have hg : Good s := good_of sel h2
  have pts := points_sound hops hg (point_rows hops h2 rfl hPw hP q hq)
  obtain ⟨link, rows⟩ := fold_rows h2 rfl hF q hq
  have hlast : ∀ st, st < 3 → s.start (st + 1) ≤ s.steps := fun st hst => by
    rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> simp [Sched.steps, Sched.start] <;> omega
  have sym : ∀ st, st < 2 → slotOf (seg fib) 8 q (target out st) =
      (fiber s (seg fib) 8 q (st + 1)).getD (idx st % 2 ^ s.depth (st + 1)) 0 := fun st hst => by
    rw [fiber_getD (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
    have h := select_symbol hg hst (select_rows hops hg h2 rfl hSw hS q hq st hst)
    have hr : (seg route (q * 32 + (1 + st))).toNat = idx st := hroute st hst
    simp only [ite_true, hr] at h
    exact h
  refine ⟨fun st hst => ?_, (sym 0 (by decide)).symm, (sym 1 (by decide)).symm⟩
  have hsucc := start_succ s st hst
  have hl : s.start (st + 1) ≤ (Sched.of sel).steps := hlast st hst
  refine fold_stage hg hst (fun loc hloc => ?_) ?_ (rows st hst hst)
  · rw [show seg fib (q * 2 ^ (8 + 3) + (coordAt + (s.start st + loc))) = seg coord (q * 32 + (s.start st + loc)) from
      link _ (by omega)]
    exact (pts st hst).1 loc hloc
  · rw [show seg fib (q * 2 ^ (8 + 3) + (coordAt + pointAt s st)) = seg coord (q * 32 + pointAt s st) from
      link _ (show s.steps + st < s.steps + 3 by omega)]
    exact (pts st hst).2

#assert_std_axioms opened_folds

end Dsig.Sheetpan.FibersSound
