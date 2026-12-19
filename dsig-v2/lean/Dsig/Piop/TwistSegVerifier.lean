-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedMem

/-!
# `Dsig.Piop.TwistSegVerifier` — a segment of the one-address Twist, as `shared.rs` runs it

A segment (`shared.rs`, "Segments"; `Segment`, `prove_shared_with_channel` with a boundary,
`verify_shared_with_algebra` with the snapshot claims) is the one-address argument of
`Dsig.Piop.TwistSharedVerifier` with its memory ends committed:

**Columns** (`GInst`): the columns of `SInst`, and the committed memory snapshots after the last
cycle (`Mf`) and, when `ic`, before the first (`Mi`): bit tables on `L + κ + 1` variables, lane
`u` of word `k` at `u + 2^L k`, the blinding half (uniform words no relation reads) above
`2^(L + κ)`. With `ic` the initial memory `init` is the snapshot's data half.

**Prover** (`GProver`): the messages of `SProver`, then `mem`, sent after read checking (`0, 1`:
the final snapshot's data and blinding words at `r_addr`; `2, 3`: the initial one's), and
`memLane`, the snapshots' lane values at the lane point.

**Challenges**: `r'` (τ) · `ρ` (ν) · read checking (κ + τ) · **`h`** · value evaluation (ν + τ) ·
the weights · reduction (τ) · the row point (rv) · **`b*`** · **`e` (one per word: the read word,
the final snapshot's blinded word, the initial one's when committed)** · lane rounds (L).

**Verifier** (`G.Accepts`): read checking is the whole-execution verifier's (`V.Chk1`, on the same
first challenges). Value evaluation proves `Val~ + Init~ + h (M_final~ + Init~)` with kernel
`lt + h`, `Init~` being `mem 2` when committed and `init`'s extension otherwise. The reduction and
the row are the whole-execution verifier's at the shifted challenges. The lane sum-check reduces
`Σ_c e_c w_c`, `w_0 = rv^`, `w_1 = (1 + b*) mem 0 + b* mem 1`, `w_2 = (1 + b*) mem 2 + b* mem 3`.
`G.ClaimsHold`: the row claim, the consumer's read and link claims, and the snapshot claims
`memLane c = M~(lane, r_addr, b*)`.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

/-- A segment's columns: the whole execution's and the committed memory snapshots. -/
structure GInst (R : Type) extends SInst R where
  ic : Bool
  Mf : Nat → R
  Mi : Nat → R

/-- A segment's prover: the whole execution's messages and the snapshot values. -/
structure GProver (R : Type) extends SProver R where
  mem : List R → Nat → R
  memLane : List R → Nat → R

namespace GInst

variable {R : Type} [LawfulCommRing R] (I : GInst R)

/-- Words the lane sum-check reduces: the read word, the final snapshot's, the initial one's. -/
def nE : Nat := if I.ic then 3 else 2

/-- End of `h`. -/
def ah : Nat := I.a1 + 1
/-- End of value evaluation. -/
def c2 : Nat := I.ah + (I.ν + I.τ)
/-- End of the weights. -/
def c3 : Nat := I.c2 + (4 + I.nw + I.nb)
/-- End of the reduction. -/
def c4 : Nat := I.c3 + I.τ
/-- End of the row point. -/
def c5 : Nat := I.c4 + I.rv
/-- `b*`. -/
def cb : Nat := I.c5 + 1
/-- End of the `e`s. -/
def c6 : Nat := I.cb + I.nE
/-- End of the lane rounds: all challenges. -/
def c7 : Nat := I.c6 + I.L

/-- The data word `k` of a snapshot. -/
def dataW (T : Nat → R) (k : Nat) : R := wordOf I.lw T k
/-- The blinding word `k` of a snapshot. -/
def blindW (T : Nat → R) (k : Nat) : R := wordOf I.lw T (k + 2 ^ I.κ)

end GInst

macro "goffs" : tactic => `(tactic| ((try simp only [GInst.ah, GInst.c2, GInst.c3, GInst.c4, GInst.c5,
  GInst.cb, GInst.c6, GInst.c7, SInst.o1, SInst.a1] at *) <;> omega))

namespace G

section Verifier

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R) (P : GProver R) (node : Nat → R)

/-- `h`. -/
def hc (u : List R) : R := u.getD I.a1 zero
/-- `mem c`, sent after read checking. -/
def memE (u : List R) (c : Nat) : R := P.mem (u.take I.a1) c
/-- `Init~(r_addr)`: sent when committed, the image's extension otherwise. -/
def initW (u : List R) : R := if I.ic then memE I P u 2 else mle I.init (V.xa I.toSInst u)

/-- `val_eval + Init~ + h (M_final~ + Init~)`. -/
def claim2 (u : List R) : R :=
  add (add (V.valE I.toSInst P.toSProver u) (initW I P u)) (mul (hc I u) (add (memE I P u 0) (initW I P u)))
def rho5 (u : List R) : List R := seg u I.ah I.ν
def r5 (u : List R) : List R := seg u (I.ah + I.ν) I.τ
def pt2 (u : List R) : List R := seg u I.ah (I.ν + I.τ)
def h5E (u : List R) : R := P.h5Eval (u.take I.c2)
def inc5E (u : List R) : R := P.inc5Eval (u.take I.c2)
def run2 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.value (u.take I.ah ++ pref)) (fun _ => 3) [] (claim2 I P u) (pt2 I u)
/-- `claim = (lt_points(r_5, r_cyc) + h) · h5 · inc5`. -/
def fin2 (u : List R) : R :=
  mul (mul (add (ltPoints (r5 I u) (V.yc I.toSInst u)) (hc I u)) (h5E I P u)) (inc5E I P u)

def ws (u : List R) : List R := seg u I.c2 (4 + I.nw + I.nb)
def wH5 (u : List R) : R := (ws I u).getD 0 zero
def wLink (u : List R) : R := (ws I u).getD 1 zero
def wInc (u : List R) : R := (ws I u).getD 2 zero
def wOvf (u : List R) : R := (ws I u).getD 3 zero
def mu (u : List R) (p : Nat) : R := (ws I u).getD (4 + p) zero
def lam (u : List R) (q : Nat) : R := (ws I u).getD (4 + I.nw + q) zero

/-- The reduction's claim, as the whole execution's. -/
def claim3 (u : List R) : R :=
  add (add (add (add (V.raE I.toSInst P.toSProver u) (mul (wH5 I u) (h5E I P u))) (mul (wInc I u) (inc5E I P u)))
    (sumTo (fun q => mul (mul (wLink I u) (lam I u q)) (V.lkE I.toSInst P.toSProver u q)) I.nb))
    (sumTo (fun p => mul (mu I u p) (mirrorRhs (I.xi (V.xa I.toSInst u) (I.wc p)))) I.nw)
def r6 (u : List R) : List R := seg u I.c3 I.τ
def run3 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.reduce (u.take I.c3 ++ pref)) (fun _ => I.redDeg) [] (claim3 I P u) (r6 I u)
def rowM (u : List R) : Nat → R := P.row (u.take I.c4)
def fin3 (u : List R) : R :=
  I.summandV (wH5 I u) (wLink I u) (wInc I u) (wOvf I u) (mu I u)
    (eqPoints (V.yc I.toSInst u) (r6 I u)) (eqPoints (r5 I u) (r6 I u)) (eqPoints (V.rp I.toSInst u) (r6 I u))
    (I.incAt (rowM I P u) (rho5 I u)) (I.linkOf (rowM I P u) (lam I u))
    (fun i k => I.facOf (rowM I P u) i (I.wt (V.xa I.toSInst u) (V.rho I.toSInst u) (rho5 I u) i k))

def rowPt (u : List R) : List R := seg u I.c4 I.rv
/-- `b*`. -/
def bst (u : List R) : R := u.getD I.c5 zero
/-- `(1 + b) x + b y`. -/
def blend (b x y : R) : R := add (mul (add one b) x) (mul b y)
/-- The words the lane sum-check reduces. -/
def word (u : List R) (c : Nat) : R :=
  if c = 0 then V.rvE I.toSInst P.toSProver u
  else if c = 1 then blend (bst I u) (memE I P u 0) (memE I P u 1)
  else blend (bst I u) (memE I P u 2) (memE I P u 3)
def es (u : List R) : List R := seg u I.cb I.nE
def ech (u : List R) (c : Nat) : R := (es I u).getD c zero
def claim4 (u : List R) : R := sumTo (fun c => mul (ech I u c) (word I P u c)) I.nE
def lanePt (u : List R) : List R := seg u I.c6 I.L
/-- The lane values: the read word's, then the snapshots'. -/
def laneE (u : List R) (c : Nat) : R :=
  if c = 0 then P.laneEval (u.take I.c7) else P.memLane (u.take I.c7) (c - 1)
def run4 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.lane (u.take I.c6 ++ pref)) (fun _ => 2) [] (claim4 I P u) (lanePt I u)
/-- `claim = (Σ_c e_c lane_c) · lane_weight(lane)`. -/
def fin4 (u : List R) : R := mul (sumTo (fun c => mul (ech I u c) (laneE I P u c)) I.nE) (laneWeight I.lw (lanePt I u))

abbrev Chk1 (u : List R) : Prop := V.Chk1 I.toSInst P.toSProver node u
abbrev Chk2 (u : List R) : Prop := run2 I P node u = some (fin2 I P u)
abbrev Chk3 (u : List R) : Prop := run3 I P node u = some (fin3 I P u)
abbrev Chk4 (u : List R) : Prop := run4 I P node u = some (fin4 I P u)

/-- **The segment verifier accepts.** -/
abbrev Accepts (u : List R) : Prop := Chk1 I P node u ∧ Chk2 I P node u ∧ Chk3 I P node u ∧ Chk4 I P node u

abbrev RowOk (u : List R) : Prop :=
  sumTo (fun e => mul (rowM I P u e) (eqTab (rowPt I u) e)) I.rowUsed = mle I.Rw (rowPt I u ++ r6 I u)
abbrev RvOk (u : List R) : Prop :=
  laneE I P u 0 = mle I.Rv (lanePt I u ++ (V.rho I.toSInst u ++ V.rp I.toSInst u))
abbrev LinksOk (u : List R) : Prop := V.LinksOk I.toSInst P.toSProver u
/-- The snapshot claims at `(lane, r_addr, b*)`. -/
abbrev MemOk (u : List R) : Prop :=
  laneE I P u 1 = mle I.Mf (lanePt I u ++ (V.xa I.toSInst u ++ [bst I u]))
    ∧ (I.ic = true → laneE I P u 2 = mle I.Mi (lanePt I u ++ (V.xa I.toSInst u ++ [bst I u])))

/-- **Every output claim holds.** -/
abbrev ClaimsHold (u : List R) : Prop := RowOk I P u ∧ RvOk I P u ∧ LinksOk I P u ∧ MemOk I P u

/-! ### Later challenges do not change earlier quantities -/

variable (p s : List R)

theorem getD_app (h : I.a1 < p.length) : (p ++ s).getD I.a1 zero = p.getD I.a1 zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem hc_app (h : I.ah ≤ p.length) : hc I (p ++ s) = hc I p := getD_app I p s (by goffs)
theorem memE_app (h : I.a1 ≤ p.length) : memE I P (p ++ s) = memE I P p := by
  funext c; unfold memE; rw [take_app p s h]
theorem initW_app (h : I.a1 ≤ p.length) : initW I P (p ++ s) = initW I P p := by
  unfold initW; rw [memE_app I P p s h, V.xa_app I.toSInst p s h]
theorem claim2_app (h : I.ah ≤ p.length) : claim2 I P (p ++ s) = claim2 I P p := by
  unfold claim2
  rw [V.valE_app I.toSInst P.toSProver p s (by goffs), initW_app I P p s (by goffs), hc_app I p s h,
    memE_app I P p s (by goffs)]
theorem rho5_app (h : I.c2 ≤ p.length) : rho5 I (p ++ s) = rho5 I p := seg_app p s (by goffs)
theorem r5_app (h : I.c2 ≤ p.length) : r5 I (p ++ s) = r5 I p := seg_app p s (by goffs)
theorem pt2_app (h : I.c2 ≤ p.length) : pt2 I (p ++ s) = pt2 I p := seg_app p s (by goffs)
theorem h5E_app (h : I.c2 ≤ p.length) : h5E I P (p ++ s) = h5E I P p := by unfold h5E; rw [take_app p s h]
theorem inc5E_app (h : I.c2 ≤ p.length) : inc5E I P (p ++ s) = inc5E I P p := by unfold inc5E; rw [take_app p s h]
theorem ws_app (h : I.c3 ≤ p.length) : ws I (p ++ s) = ws I p := seg_app p s (by goffs)
theorem r6_app (h : I.c4 ≤ p.length) : r6 I (p ++ s) = r6 I p := seg_app p s (by goffs)
theorem rowM_app (h : I.c4 ≤ p.length) : rowM I P (p ++ s) = rowM I P p := by unfold rowM; rw [take_app p s h]
theorem rowPt_app (h : I.c5 ≤ p.length) : rowPt I (p ++ s) = rowPt I p := seg_app p s (by goffs)
theorem bst_app (h : I.cb ≤ p.length) : bst I (p ++ s) = bst I p := by
  unfold bst
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by goffs)]
theorem word_app (h : I.cb ≤ p.length) : word I P (p ++ s) = word I P p := by
  funext c; unfold word
  rw [V.rvE_app I.toSInst P.toSProver p s (by goffs), bst_app I p s h, memE_app I P p s (by goffs)]
theorem es_app (h : I.c6 ≤ p.length) : es I (p ++ s) = es I p := seg_app p s (by goffs)
theorem ech_app (h : I.c6 ≤ p.length) : ech I (p ++ s) = ech I p := by funext c; unfold ech; rw [es_app I p s h]
theorem claim4_app (h : I.c6 ≤ p.length) : claim4 I P (p ++ s) = claim4 I P p := by
  unfold claim4; rw [ech_app I p s h, word_app I P p s (by goffs)]

theorem chk1_app (h : I.a1 ≤ p.length) : Chk1 I P node (p ++ s) = Chk1 I P node p :=
  V.chk1_app I.toSInst P.toSProver node p s h

theorem chk2_app (h : I.c2 ≤ p.length) : Chk2 I P node (p ++ s) = Chk2 I P node p := by
  have hr : run2 I P node (p ++ s) = run2 I P node p := by
    unfold run2; rw [take_app p s (show I.ah ≤ p.length by goffs), claim2_app I P p s (by goffs), pt2_app I p s h]
  have hf : fin2 I P (p ++ s) = fin2 I P p := by
    unfold fin2
    rw [r5_app I p s h, V.yc_app I.toSInst p s (by goffs), hc_app I p s (by goffs), h5E_app I P p s h,
      inc5E_app I P p s h]
  simp only [Chk2, hr, hf]

theorem claim3_app (h : I.c3 ≤ p.length) : claim3 I P (p ++ s) = claim3 I P p := by
  unfold claim3 wH5 wInc wLink lam mu
  rw [V.raE_app I.toSInst P.toSProver p s (by goffs), h5E_app I P p s (by goffs), inc5E_app I P p s (by goffs),
    ws_app I p s h, V.lkE_app I.toSInst P.toSProver p s (by goffs), V.xa_app I.toSInst p s (by goffs)]

theorem chk3_app (h : I.c4 ≤ p.length) : Chk3 I P node (p ++ s) = Chk3 I P node p := by
  have hr : run3 I P node (p ++ s) = run3 I P node p := by
    unfold run3; rw [take_app p s (show I.c3 ≤ p.length by goffs), claim3_app I P p s (by goffs), r6_app I p s h]
  have hf : fin3 I P (p ++ s) = fin3 I P p := by
    unfold fin3 wH5 wLink wInc wOvf mu lam
    rw [ws_app I p s (by goffs), V.yc_app I.toSInst p s (by goffs), r6_app I p s h, r5_app I p s (by goffs),
      V.rp_app I.toSInst p s (by goffs), rowM_app I P p s h, rho5_app I p s (by goffs),
      V.xa_app I.toSInst p s (by goffs), V.rho_app I.toSInst p s (by goffs)]
  simp only [Chk3, hr, hf]

theorem linksOk_app (h : I.o1 ≤ p.length) : LinksOk I P (p ++ s) = LinksOk I P p :=
  V.linksOk_app I.toSInst P.toSProver p s h

theorem rowOk_app (h : I.c5 ≤ p.length) : RowOk I P (p ++ s) = RowOk I P p := by
  simp only [RowOk, rowM_app I P p s (by goffs), rowPt_app I p s h, r6_app I p s (by goffs)]

end Verifier

end G

end Shared

end Dsig.Piop.Twist
