import Dsig.Emit.P256.Spec
import Dsig.Curves.FieldProg

/-!
# `Dsig.Curves.Weierstrass` — complete projective formulas on short Weierstrass curves, and the 3-MSM

What the prime-field sidecar circuits of secp256k1 (`Dsig.Curves.Secp256k1`, `a = 0`) and P-256
(`Dsig.Curves.P256`, `a = -3`) share. A curve brings its complete addition and doubling
(Renes–Costello–Batina 2016) twice, as functions on projective points `P3 q` over `Fin q` and as
`FieldProg` programs, with the theorems that the programs compute the functions (`Formulas`).
On top of any `Formulas`:

* `tableOf F G Q N`: the eight sums `eb G + rb Q + sb N`, indexed by `eb + 2 rb + 4 sb`;
* `ladder F T A bits`: one doubling and one addition of the selected entry per bit triple;
* `msm3 F g Q R e r s`: `e G + r Q - s R` by the joint double-and-add over bit positions
  `255 .. 0`, from the identity `O = (0 : 1 : 0)`;
* `RelY C F Q e r s y_R`: what the sidecar circuit (`Dsig.Sidecar.Weierstrass`) concludes of its
  committed values: `Q` and `R = (r, y_R)` on the affine curve `C` with canonical coordinates,
  `r, s ∈ [1, n)`, `e < 2^256`, and the `Z` of `msm3` is zero.

`pt3` reads a point out of three registers of a program's register file.
-/

namespace Dsig.Curves.Weierstrass

open Dsig.Emit.P256 Dsig.Curves.FieldProg

set_option autoImplicit false

/-- A projective point `(X : Y : Z)` over `Fin q`. -/
structure P3 (q : Nat) where
  X : Fin q
  Y : Fin q
  Z : Fin q
  deriving DecidableEq, Repr

section Points

variable {q : Nat} [NeZero q]

def P3.toList (P : P3 q) : List (Fin q) := [P.X, P.Y, P.Z]

/-- The identity `(0 : 1 : 0)`. -/
def O : P3 q := ⟨0, 1, 0⟩

/-- An affine point with `Z = 1`. -/
def aff (Q : Nat × Nat) : P3 q := ⟨Fin.ofNat q Q.1, Fin.ofNat q Q.2, 1⟩

def neg (P : P3 q) : P3 q := ⟨P.X, 0 - P.Y, P.Z⟩

/-- The point in registers `r`. -/
def pt3 (vs : List (Fin q)) (r : List Nat) : P3 q :=
  ⟨vs.getD (r.getD 0 0) 0, vs.getD (r.getD 1 0) 0, vs.getD (r.getD 2 0) 0⟩

end Points

/-- **Complete formulas as field programs.** `addProg` reads `P` from registers `0 .. 2` and `Q`
from `3 .. 5` and leaves `add P Q` in registers `aX, aY, aZ`; `dblProg` reads `P` from `0 .. 2` and
leaves `dbl P` in `dX, dY, dZ`. -/
structure Formulas (q : Nat) [NeZero q] where
  add : P3 q → P3 q → P3 q
  dbl : P3 q → P3 q
  addProg : List FOp
  dblProg : List FOp
  aX : Nat
  aY : Nat
  aZ : Nat
  dX : Nat
  dY : Nat
  dZ : Nat
  addProg_wf : ProgWF 6 addProg
  dblProg_wf : ProgWF 3 dblProg
  aOut : 6 ≤ aX ∧ aX < 6 + addProg.length ∧ 6 ≤ aY ∧ aY < 6 + addProg.length ∧
    6 ≤ aZ ∧ aZ < 6 + addProg.length
  dOut : 3 ≤ dX ∧ dX < 3 + dblProg.length ∧ 3 ≤ dY ∧ dY < 3 + dblProg.length ∧
    3 ≤ dZ ∧ dZ < 3 + dblProg.length
  addProg_eval : ∀ (w : Nat → BitVec 64) (P Q : P3 q),
    pt3 (evalProg w (P.toList ++ Q.toList) addProg) [aX, aY, aZ] = add P Q
  dblProg_eval : ∀ (w : Nat → BitVec 64) (P : P3 q),
    pt3 (evalProg w P.toList dblProg) [dX, dY, dZ] = dbl P

/-! ## The 3-MSM -/

/-- The eight sums `eb G + rb Q + sb N`, indexed by `eb + 2 rb + 4 sb`. -/
structure Tbl (q : Nat) where
  t0 : P3 q
  t1 : P3 q
  t2 : P3 q
  t3 : P3 q
  t4 : P3 q
  t5 : P3 q
  t6 : P3 q
  t7 : P3 q

section Msm

variable {q : Nat} [NeZero q]

/-- The 24 coordinates of a table, entry by entry. -/
def Tbl.toList (T : Tbl q) : List (Fin q) :=
  T.t0.toList ++ T.t1.toList ++ T.t2.toList ++ T.t3.toList ++ T.t4.toList ++ T.t5.toList ++
    T.t6.toList ++ T.t7.toList

omit [NeZero q] in
theorem Tbl.toList_length (T : Tbl q) : T.toList.length = 24 := by simp [Tbl.toList, P3.toList]

def tableOf (F : Formulas q) (G Q N : P3 q) : Tbl q :=
  ⟨O, G, Q, F.add G Q, N, F.add G N, F.add Q N, F.add (F.add G Q) N⟩

/-- The entry for bits `(eb, rb, sb)`, chosen by `eb`, then `rb`, then `sb`. -/
def pick (T : Tbl q) (eb rb sb : Bool) : P3 q :=
  if sb then (if rb then (if eb then T.t7 else T.t6) else (if eb then T.t5 else T.t4))
  else (if rb then (if eb then T.t3 else T.t2) else (if eb then T.t1 else T.t0))

/-- One doubling and one addition of the selected entry per bit triple. -/
def ladder (F : Formulas q) (T : Tbl q) : P3 q → List (Bool × Bool × Bool) → P3 q
  | A, [] => A
  | A, (eb, rb, sb) :: bs => ladder F T (F.add (F.dbl A) (pick T eb rb sb)) bs

theorem ladder_append (F : Formulas q) (T : Tbl q) : ∀ (A : P3 q) (l1 l2 : List (Bool × Bool × Bool)),
    ladder F T A (l1 ++ l2) = ladder F T (ladder F T A l1) l2
  | _, [], _ => rfl
  | _, _ :: l1, l2 => ladder_append F T _ l1 l2

/-- Bit positions from the most significant. -/
def positions : List Nat := (List.range 256).reverse

def msbBits (e r s : Nat) : List (Bool × Bool × Bool) :=
  positions.map fun i => (e.testBit i, r.testBit i, s.testBit i)

/-- `e G + r Q - s R` by the complete formulas, `G = g`. -/
def msm3 (F : Formulas q) (g Q R : Nat × Nat) (e r s : Nat) : P3 q :=
  ladder F (tableOf F (aff g) (aff Q) (neg (aff R))) O (msbBits e r s)

/-- The sidecar circuit's conclusion for the key `Q`, digest `e`, signature `(r, s)` and the
ordinate `y_R` of `R = (r, y_R)`, on the affine curve `C` with complete formulas `F`. -/
def RelY (C : Curve) (F : Formulas q) (Q : Nat × Nat) (e r s yR : Nat) : Prop :=
  e < 2 ^ 256 ∧ C.onCurve Q.1 Q.2 = true ∧ C.onCurve r yR = true ∧
    1 ≤ r ∧ r < C.n ∧ 1 ≤ s ∧ s < C.n ∧ (msm3 F (C.gx, C.gy) Q (r, yR) e r s).Z = 0

end Msm

end Dsig.Curves.Weierstrass
