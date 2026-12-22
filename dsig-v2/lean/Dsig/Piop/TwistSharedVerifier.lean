-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedAlg

/-!
# `Dsig.Piop.TwistSharedVerifier` — the one-address Twist verifier with ports, as `shared.rs` runs it

**Columns** (`SInst`): digit widths `cs` (low first, `κ = Σ cs`, `d = |cs|`), `τ` cycle variables,
`ν` port variables (`n = 2^ν` words a cycle), the committed row table `Rw` on `rv` row variables
(entry `e` of cycle `j` at `e + 2^rv j`): the increments' lanes, word `l` at `2^L l + u`, then each
digit's stored indicators, digit `i`'s value `v ≥ 1` at `rowOff i + v - 1` (the indicator of `0`
is implicit, `e_0 = 1 + Σ stored`, `full_vector`). The consumer's columns: the read lanes `Rv`
(lane `u` of word `l` of cycle `j` at `u + 2^L (l + n j)`) and the base's address bits `RaBit b`.
The initial memory `init` is public, `lw` the lane weights (`L = |lw|` lane variables). With
`links := false` the consumer has no address bit columns: no link values, no `λ`, and it ties its
addresses to the digits at `r_6` instead (`Dsig.Piop.TwistSharedKeys`).

**Prover** (`SProver`): every message as a function of the challenges drawn before it, in the
order of `prove_shared`.

**Challenges**: `r'` (τ) · `ρ` (ν) · read checking (κ + τ) · value evaluation (ν + τ) · the
weights `h5, link, inc, overflow, μ (one per one-hot digit), λ (one per bit of a one-hot digit)`
· reduction (τ) · the row point (rv) · `e` · lane rounds (L).

**Verifier** (`V.Accepts`): `verify_shared_mode` in `SharedMode::SOUND`, check by check, in
characteristic 2 written as the Rust computes: `full_vector`, `Factors::new`, `values`,
`reduction_summand` (with and without carries), `link_of`, `inc_of_row`, `mirror_rhs`.
`V.ClaimsHold` is the list `claims` returns: the row at `(row_point, r_6)`, `Rv` at
`(lane, ρ, r')`, and `RaBit(b)` at `r'` for every bit of a one-hot digit.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

/-! ## 1. Columns, prover -/

/-- The committed and consumer columns of a one-address Twist instance with ports. -/
structure SInst (R : Type) where
  cs : List Nat
  τ : Nat
  ν : Nat
  rv : Nat
  init : Nat → R
  lw : List R
  Rw : Nat → R
  Rv : Nat → R
  RaBit : Nat → Nat → R
  links : Bool := true

/-- A prover strategy: each message as a function of the challenges drawn before it. -/
structure SProver (R : Type) where
  rvEval : List R → R
  linkEvals : List R → Nat → R
  read : List R → List R
  raEval : List R → R
  valEval : List R → R
  value : List R → List R
  h5Eval : List R → R
  inc5Eval : List R → R
  reduce : List R → List R
  row : List R → Nat → R
  lane : List R → List R
  laneEval : List R → R

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

def κ : Nat := I.cs.sum
def d : Nat := I.cs.length
/-- Words a cycle. -/
def n : Nat := 2 ^ I.ν
/-- Lane variables and lanes a word. -/
def L : Nat := I.lw.length
def W : Nat := 2 ^ I.L
/-- Width of digit `i`. -/
def wd (i : Nat) : Nat := I.cs.getD i 0
/-- Lowest address bit of digit `i`. -/
def off (i : Nat) : Nat := (I.cs.take i).sum
/-- Stored entries of digit `i` (`row_stride`): every value but `0`. -/
def stride (i : Nat) : Nat := 2 ^ I.wd i - 1
/-- First stored entry of digit `i` (`row_offset`). -/
def rowOff (i : Nat) : Nat := I.W * I.n + ((List.range i).map I.stride).sum
/-- Used entries of a row (`row_used`). -/
def rowUsed : Nat := I.rowOff I.d

/-- The one-hot digits (`is_wide`), in order. -/
def wds : List Nat := (List.range I.d).filter (fun i => decide (1 < I.wd i))
def nw : Nat := I.wds.length
/-- Digit of the `p`-th one-hot digit. -/
def wc (p : Nat) : Nat := I.wds.getD p 0
/-- The linked bits (`wide_bits`): the bits of one-hot digits as (digit, bit of the digit), none
without links. -/
def wbp : List (Nat × Nat) :=
  if I.links then I.wds.flatMap (fun i => (List.range (I.wd i)).map (fun t => (i, t))) else []
def nb : Nat := I.wbp.length
/-- Address bit of the `q`-th wide bit. -/
def bitOf (q : Nat) : Nat := I.off (I.wbp.getD q (0, 0)).1 + (I.wbp.getD q (0, 0)).2

/-- Entry `e` of cycle `j`'s row. -/
def row (e j : Nat) : R := I.Rw (e + 2 ^ I.rv * j)

/-! ### What the verifier reads off a row (any row: a cycle's, or the one sent at `r_6`) -/

/-- `full_vector` of digit `i` of a row: `e_0 = 1 + Σ stored`, then the stored entries. -/
def fullOf (r : Nat → R) (i v : Nat) : R :=
  if v = 0 then add one (sumTo (fun t => r (I.rowOff i + t)) (I.stride i)) else r (I.rowOff i + v - 1)

/-- A factor of digit `i` with weights `wt` over its values: `Σ_v wt(v) · full(v)` (`values`). -/
def facOf (r : Nat → R) (i : Nat) (wt : Nat → R) : R :=
  sumTo (fun v => mul (wt v) (I.fullOf r i v)) (2 ^ I.wd i)

/-- The word of offset `l` from its lanes (`word_of_lanes`). -/
def incOf (r : Nat → R) (l : Nat) : R :=
  sumTo (fun u => mul (laneVal I.lw u) (r (I.W * l + u))) I.W

/-- `inc_of_row`: `Σ_l eq(ρ_5, l) · word_l`. -/
def incAt (r : Nat → R) (rho5 : List R) : R :=
  sumTo (fun l => mul (eqTab rho5 l) (I.incOf r l)) I.n

/-- Bit `t` of digit `c` from its full vector: the sum of the entries of the values with bit `t`. -/
def bitOfRow (r : Nat → R) (q : Nat) : R :=
  sumTo (fun v => if v.testBit (I.wbp.getD q (0, 0)).2 then I.fullOf r (I.wbp.getD q (0, 0)).1 v else zero)
    (2 ^ I.wd (I.wbp.getD q (0, 0)).1)

/-- `link_of`: `Σ_q λ_q bit_q`. -/
def linkOf (r : Nat → R) (lam : Nat → R) : R :=
  sumTo (fun q => mul (lam q) (I.bitOfRow r q)) I.nb

/-! ### `Factors::new`: the weights over a digit's values at an address point -/

/-- Digit `i`'s coordinates of the address point `x`. -/
def xi (x : List R) (i : Nat) : List R := seg x (I.off i) (I.wd i)

/-- The weight vectors by name: `0` `A`, `1` `P`, `2` `Q`, `3` `T` at `ρ`, `4` `C` at `ρ`, `5` `T`
at `ρ_5`, `6` `C` at `ρ_5`, `7` the overflow's `C_(n-1)`, `8` the mirror's `A(1 + x)`. -/
def wt (x rho rho5 : List R) (i k : Nat) : Nat → R :=
  let B := 2 ^ I.wd i
  let e := eqTab (I.xi x i)
  let tc (pt : List R) (carry : Bool) : Nat → R := fun v =>
    sumTo (fun l => if v + l < B then (if carry then zero else mul (eqTab pt l) (e (v + l)))
      else (if carry then mul (eqTab pt l) (e (v + l - B)) else zero)) I.n
  match k with
  | 0 => e
  | 1 => fun v => if v + 1 < B then e (v + 1) else zero
  | 2 => fun v => if v + 1 = B then e 0 else zero
  | 3 => tc rho false
  | 4 => tc rho true
  | 5 => tc rho5 false
  | 6 => tc rho5 true
  | 7 => fun v => if v + I.n - 1 < B then zero else e (v + I.n - 1 - B)
  | _ => eqTab ((I.xi x i).map (add one))

/-- **`reduction_summand`** on one cycle's values: `eqc, eq5, eqp` the cycle weights at
`r_cyc, r_5, r'`, `inc` the increment at `ρ_5`, `link` the link form, `f i k` digit `i`'s factor
`k` (named as in `wt`). With ports: one carry chain from the weighted starting row, the overflow
`C_(n-1) Π Q_i`; without (`ν = 0`): `(eqc + h5 eq5) Π_i A_i`, no overflow. -/
def summandV (wh5 wlink winc wovf : R) (mu : Nat → R) (eqc eq5 eqp inc link : R) (f : Nat → Nat → R) : R :=
  let s0ovf : R × R :=
    if I.ν = 0 then
      ((List.range I.d).foldl (fun acc i => mul acc (f i 0)) (add eqc (mul wh5 eq5)), zero)
    else
      ((rustFold (add (mul eqc (f 0 3)) (mul (mul wh5 eq5) (f 0 5)),
          add (mul eqc (f 0 4)) (mul (mul wh5 eq5) (f 0 6)))
          ((List.range (I.d - 1)).map (fun i => (f (i + 1) 0, f (i + 1) 1, f (i + 1) 2)))).1,
        (List.range (I.d - 1)).foldl (fun o i => mul o (f (i + 1) 2)) (f 0 7))
  let mirror := sumTo (fun p => mul (mul (mu p) (f (I.wc p) 0)) (f (I.wc p) 8)) I.nw
  add (add (add s0ovf.1 (mul eqc mirror)) (mul (mul winc eq5) inc)) (mul eqp (add (mul wlink link) (mul wovf s0ovf.2)))

end SInst

/-! ## 2. The challenge layout -/

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-- End of `r'`, `ρ`. -/
def o1 : Nat := I.τ + I.ν
/-- End of read checking. -/
def a1 : Nat := I.o1 + (I.κ + I.τ)
/-- End of value evaluation. -/
def a2 : Nat := I.a1 + (I.ν + I.τ)
/-- End of the weights. -/
def a3 : Nat := I.a2 + (4 + I.nw + I.nb)
/-- End of the reduction. -/
def a4 : Nat := I.a3 + I.τ
/-- End of the row point. -/
def a5 : Nat := I.a4 + I.rv
/-- `e`. -/
def a6 : Nat := I.a5 + 1
/-- End of the lane rounds: all challenges. -/
def a7 : Nat := I.a6 + I.L

/-- The reduction's degree: `max(d + 1, 3)`. -/
def redDeg : Nat := max (I.d + 1) 3

/-- Read checking's degrees: 2 per address round, 3 per cycle round. -/
def readDeg (i : Nat) : Nat := if i < I.κ then 2 else 3

end SInst

macro "soffs" : tactic => `(tactic| ((try simp only [SInst.o1, SInst.a1, SInst.a2, SInst.a3, SInst.a4,
  SInst.a5, SInst.a6, SInst.a7] at *) <;> omega))

/-! ## 3. The verifier -/

namespace V

section Verifier

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R) (node : Nat → R)

def rp (u : List R) : List R := u.take I.τ
def rho (u : List R) : List R := seg u I.τ I.ν
def rvE (u : List R) : R := P.rvEval (u.take I.o1)
def lkE (u : List R) (q : Nat) : R := P.linkEvals (u.take I.o1) q

def xa (u : List R) : List R := seg u I.o1 I.κ
def yc (u : List R) : List R := seg u (I.o1 + I.κ) I.τ
def pt1 (u : List R) : List R := seg u I.o1 (I.κ + I.τ)
def raE (u : List R) : R := P.raEval (u.take I.a1)
def valE (u : List R) : R := P.valEval (u.take I.a1)
def run1 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.read (u.take I.o1 ++ pref)) I.readDeg [] (rvE I P u) (pt1 I u)
/-- `claim = eq_points(r', r_cyc) · ra_eval · val_eval`. -/
def fin1 (u : List R) : R := mul (mul (eqPoints (rp I u) (yc I u)) (raE I P u)) (valE I P u)

/-- `val_eval + init.eval(r_addr)`. -/
def claim2 (u : List R) : R := add (valE I P u) (mle I.init (xa I u))
def rho5 (u : List R) : List R := seg u I.a1 I.ν
def r5 (u : List R) : List R := seg u (I.a1 + I.ν) I.τ
def pt2 (u : List R) : List R := seg u I.a1 (I.ν + I.τ)
def h5E (u : List R) : R := P.h5Eval (u.take I.a2)
def inc5E (u : List R) : R := P.inc5Eval (u.take I.a2)
def run2 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.value (u.take I.a1 ++ pref)) (fun _ => 3) [] (claim2 I P u) (pt2 I u)
/-- `claim = lt_points(r_5, r_cyc) · h5 · inc5`. -/
def fin2 (u : List R) : R := mul (mul (ltPoints (r5 I u) (yc I u)) (h5E I P u)) (inc5E I P u)

/-- The weights `ws = [h5, link, inc, overflow] ++ μ ++ λ`. -/
def ws (u : List R) : List R := seg u I.a2 (4 + I.nw + I.nb)
def wH5 (u : List R) : R := (ws I u).getD 0 zero
def wLink (u : List R) : R := (ws I u).getD 1 zero
def wInc (u : List R) : R := (ws I u).getD 2 zero
def wOvf (u : List R) : R := (ws I u).getD 3 zero
def mu (u : List R) (p : Nat) : R := (ws I u).getD (4 + p) zero
def lam (u : List R) (q : Nat) : R := (ws I u).getD (4 + I.nw + q) zero

/-- The reduction's claim: `ra + h5 · h5_eval + inc · inc5`, then `link · λ_q · a_b~(r')` per wide
bit, then `μ_p · mirror_rhs(r_addr[digit])` per one-hot digit. -/
def claim3 (u : List R) : R :=
  add (add (add (add (raE I P u) (mul (wH5 I u) (h5E I P u))) (mul (wInc I u) (inc5E I P u)))
    (sumTo (fun q => mul (mul (wLink I u) (lam I u q)) (lkE I P u q)) I.nb))
    (sumTo (fun p => mul (mu I u p) (mirrorRhs (I.xi (xa I u) (I.wc p)))) I.nw)
def r6 (u : List R) : List R := seg u I.a3 I.τ
def run3 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.reduce (u.take I.a3 ++ pref)) (fun _ => I.redDeg) [] (claim3 I P u) (r6 I u)
/-- The row sent at `r_6`. -/
def rowM (u : List R) : Nat → R := P.row (u.take I.a4)
/-- `reduction_summand` at `r_6` from the sent row. -/
def fin3 (u : List R) : R :=
  I.summandV (wH5 I u) (wLink I u) (wInc I u) (wOvf I u) (mu I u)
    (eqPoints (yc I u) (r6 I u)) (eqPoints (r5 I u) (r6 I u)) (eqPoints (rp I u) (r6 I u))
    (I.incAt (rowM I P u) (rho5 I u)) (I.linkOf (rowM I P u) (lam I u))
    (fun i k => I.facOf (rowM I P u) i (I.wt (xa I u) (rho I u) (rho5 I u) i k))

def rowPt (u : List R) : List R := seg u I.a4 I.rv
def ech (u : List R) : R := (u.take I.a6).getD I.a5 zero
def lanePt (u : List R) : List R := seg u I.a6 I.L
def laneE (u : List R) : R := P.laneEval (u.take I.a7)
def run4 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.lane (u.take I.a6 ++ pref)) (fun _ => 2) [] (mul (ech I u) (rvE I P u)) (lanePt I u)
/-- `claim = e · lane_eval · lane_weight(lane)`. -/
def fin4 (u : List R) : R := mul (mul (ech I u) (laneE I P u)) (laneWeight I.lw (lanePt I u))

abbrev Chk1 (u : List R) : Prop := run1 I P node u = some (fin1 I P u)
abbrev Chk2 (u : List R) : Prop := run2 I P node u = some (fin2 I P u)
abbrev Chk3 (u : List R) : Prop := run3 I P node u = some (fin3 I P u)
abbrev Chk4 (u : List R) : Prop := run4 I P node u = some (fin4 I P u)

/-- **The verifier accepts** (`verify_shared_mode`, `SharedMode::SOUND`). -/
abbrev Accepts (u : List R) : Prop := Chk1 I P node u ∧ Chk2 I P node u ∧ Chk3 I P node u ∧ Chk4 I P node u

/-- The row claim at `(row_point, r_6)`: its value `Σ_e row[e] eq(row_point, e)`. -/
abbrev RowOk (u : List R) : Prop :=
  sumTo (fun e => mul (rowM I P u e) (eqTab (rowPt I u) e)) I.rowUsed = mle I.Rw (rowPt I u ++ r6 I u)

/-- The consumer's read claim at `(lane, ρ, r')`. -/
abbrev RvOk (u : List R) : Prop := laneE I P u = mle I.Rv (lanePt I u ++ (rho I u ++ rp I u))

/-- The consumer's address bit claims at `r'`. -/
abbrev LinksOk (u : List R) : Prop := ∀ q, q < I.nb → lkE I P u q = mle (I.RaBit (I.bitOf q)) (rp I u)

/-- **Every output claim holds** on the columns' extensions. -/
abbrev ClaimsHold (u : List R) : Prop := RowOk I P u ∧ RvOk I P u ∧ LinksOk I P u

/-! ### Later challenges do not change earlier quantities -/

variable (p s : List R)

theorem rp_app (h : I.τ ≤ p.length) : rp I (p ++ s) = rp I p := take_app p s h
theorem rho_app (h : I.o1 ≤ p.length) : rho I (p ++ s) = rho I p := seg_app p s (by soffs)
theorem rvE_app (h : I.o1 ≤ p.length) : rvE I P (p ++ s) = rvE I P p := by unfold rvE; rw [take_app p s h]
theorem lkE_app (h : I.o1 ≤ p.length) : lkE I P (p ++ s) = lkE I P p := by
  funext q; unfold lkE; rw [take_app p s h]
theorem xa_app (h : I.a1 ≤ p.length) : xa I (p ++ s) = xa I p := seg_app p s (by soffs)
theorem yc_app (h : I.a1 ≤ p.length) : yc I (p ++ s) = yc I p := seg_app p s (by soffs)
theorem pt1_app (h : I.a1 ≤ p.length) : pt1 I (p ++ s) = pt1 I p := seg_app p s (by soffs)
theorem raE_app (h : I.a1 ≤ p.length) : raE I P (p ++ s) = raE I P p := by unfold raE; rw [take_app p s h]
theorem valE_app (h : I.a1 ≤ p.length) : valE I P (p ++ s) = valE I P p := by unfold valE; rw [take_app p s h]
theorem rho5_app (h : I.a2 ≤ p.length) : rho5 I (p ++ s) = rho5 I p := seg_app p s (by soffs)
theorem r5_app (h : I.a2 ≤ p.length) : r5 I (p ++ s) = r5 I p := seg_app p s (by soffs)
theorem pt2_app (h : I.a2 ≤ p.length) : pt2 I (p ++ s) = pt2 I p := seg_app p s (by soffs)
theorem h5E_app (h : I.a2 ≤ p.length) : h5E I P (p ++ s) = h5E I P p := by unfold h5E; rw [take_app p s h]
theorem inc5E_app (h : I.a2 ≤ p.length) : inc5E I P (p ++ s) = inc5E I P p := by
  unfold inc5E; rw [take_app p s h]
theorem ws_app (h : I.a3 ≤ p.length) : ws I (p ++ s) = ws I p := seg_app p s (by soffs)
theorem r6_app (h : I.a4 ≤ p.length) : r6 I (p ++ s) = r6 I p := seg_app p s (by soffs)
theorem rowM_app (h : I.a4 ≤ p.length) : rowM I P (p ++ s) = rowM I P p := by unfold rowM; rw [take_app p s h]
theorem rowPt_app (h : I.a5 ≤ p.length) : rowPt I (p ++ s) = rowPt I p := seg_app p s (by soffs)
theorem ech_app (h : I.a6 ≤ p.length) : ech I (p ++ s) = ech I p := by unfold ech; rw [take_app p s h]

theorem chk1_app (h : I.a1 ≤ p.length) : Chk1 I P node (p ++ s) = Chk1 I P node p := by
  have hr : run1 I P node (p ++ s) = run1 I P node p := by
    unfold run1; rw [take_app p s (show I.o1 ≤ p.length by soffs), rvE_app I P p s (by soffs), pt1_app I p s h]
  have hf : fin1 I P (p ++ s) = fin1 I P p := by
    unfold fin1; rw [rp_app I p s (by soffs), yc_app I p s h, raE_app I P p s h, valE_app I P p s h]
  simp only [Chk1, hr, hf]

theorem claim2_app (h : I.a1 ≤ p.length) : claim2 I P (p ++ s) = claim2 I P p := by
  unfold claim2; rw [valE_app I P p s h, xa_app I p s h]

theorem chk2_app (h : I.a2 ≤ p.length) : Chk2 I P node (p ++ s) = Chk2 I P node p := by
  have hr : run2 I P node (p ++ s) = run2 I P node p := by
    unfold run2; rw [take_app p s (show I.a1 ≤ p.length by soffs), claim2_app I P p s (by soffs), pt2_app I p s h]
  have hf : fin2 I P (p ++ s) = fin2 I P p := by
    unfold fin2; rw [r5_app I p s h, yc_app I p s (by soffs), h5E_app I P p s h, inc5E_app I P p s h]
  simp only [Chk2, hr, hf]

theorem claim3_app (h : I.a3 ≤ p.length) : claim3 I P (p ++ s) = claim3 I P p := by
  unfold claim3 wH5 wInc wLink lam mu
  rw [raE_app I P p s (by soffs), h5E_app I P p s (by soffs), inc5E_app I P p s (by soffs), ws_app I p s h,
    lkE_app I P p s (by soffs), xa_app I p s (by soffs)]

theorem chk3_app (h : I.a4 ≤ p.length) : Chk3 I P node (p ++ s) = Chk3 I P node p := by
  have hr : run3 I P node (p ++ s) = run3 I P node p := by
    unfold run3; rw [take_app p s (show I.a3 ≤ p.length by soffs), claim3_app I P p s (by soffs), r6_app I p s h]
  have hf : fin3 I P (p ++ s) = fin3 I P p := by
    unfold fin3 wH5 wLink wInc wOvf mu lam
    rw [ws_app I p s (by soffs), yc_app I p s (by soffs), r6_app I p s h, r5_app I p s (by soffs),
      rp_app I p s (by soffs), rowM_app I P p s h, rho5_app I p s (by soffs), xa_app I p s (by soffs),
      rho_app I p s (by soffs)]
  simp only [Chk3, hr, hf]

theorem linksOk_app (h : I.o1 ≤ p.length) : LinksOk I P (p ++ s) = LinksOk I P p := by
  simp only [LinksOk, lkE_app I P p s h, rp_app I p s (by soffs)]

theorem rowOk_app (h : I.a5 ≤ p.length) : RowOk I P (p ++ s) = RowOk I P p := by
  simp only [RowOk, rowM_app I P p s (by soffs), rowPt_app I p s h, r6_app I p s (by soffs)]

end Verifier

end V

end Shared

end Dsig.Piop.Twist
