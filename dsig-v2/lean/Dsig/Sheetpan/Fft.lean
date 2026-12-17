import Dsig.Sheetpan.Gen
import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Sheetpan.Fft`: the radix-four FFT-GKR finals of the unified prefix

The rows `dsig-sheetpan` registers in its `main` segment to finish the
child's radix-four FFT-GKR argument (`Radix4FftGkrSpec::verify` in
`dsig-sheetpan/src/fft_gkr.rs`) once a recorder has wired each layer's
round chain. For each layer `l`, with `q = d - 2 l - 2` round challenges
`rho` and the current point `r`:

    initial_l = carried_l                                  (carried_0 = cw)
    a   = r_0 + tw(s, 0) + Σ_j rho_j * basis_s[j + 1]
    b   = tw(s + 1, 0) + Σ_j rho_j * basis_(s+1)[j]
    k   = r_1 * basis_s[0]
    c11 = a * (b + r_1) + k * (b + 1)
    final_l = Π_j (1 + r_(2+j) + rho_j) * (v00 + (b + r_1) v01 + (a + k) v10 + c11 v11)
    carried_(l+1) = lo + beta1 (lo + hi),  lo = v00 + beta0 (v00 + v01),  hi = v10 + beta0 (v10 + v11)

with `s = total_folds + 2 l` and the twiddles of `Subspaces::coset(d0,
total_folds + final_vars)`, computed here by `BinPcsVerify.twBases`. The
next point is `rho ++ [beta0, beta1] ++ r.drop (q + 2)`. After the last
layer the carried value is the coefficient claim, and the rows copy the
codeword claim, the coefficient claim, `r0` and the last `final_vars`
coordinates of the point (last first) to fixed output slots.

Each supported profile `(order, d0, total_folds, final_vars,
log_inv_rate)` has its own region, present exactly when the parameter
words name it; its rows are written out layer by layer with the profile's
twiddles as constants. The rows are those `Gates` in `standard_bs.rs`
produced for `standard_fft.rs`, term for term.

`Dsig.Sheetpan.FftSound.accepts` states what every satisfying table holds.

Parameter words: `0 .. 5` the profile (`order` is 0 for planar, 1 for
tuple), `5` the codeword claim, `6` the coefficient claim, `7 .. 7 + d` the
slots of `r0`, then per layer `l` from `layerBase p l`: initial claim,
final claim, `v00 v01 v10 v11`, `beta0 beta1`, then the `q` slots of `rho`.
Segment 0 of the piece is `main`.
-/

namespace Dsig.Sheetpan.Fft

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.BinField

set_option autoImplicit false

/-! ## Layout -/

def start : Nat := 7000
def maxD : Nat := 15
def maxFinalVars : Nat := 12
/-- Output slots: the codeword claim, the coefficient claim, `r0`, and the
    coefficient point (last coordinate first). -/
def cwOut : Nat := start
def coeffsOut : Nat := start + 1
def r0Out : Nat := start + 2
def rCoeffsOut : Nat := r0Out + maxD
/-- The first slot the rows define beyond the outputs. -/
def scratch : Nat := rCoeffsOut + maxFinalVars
/-- The rows stay below this slot. -/
def scratchEnd : Nat := start + 400

/-! ## Profiles -/

structure Profile where
  order : Nat
  d0 : Nat
  totalFolds : Nat
  finalVars : Nat
  logInvRate : Nat
  deriving Repr, DecidableEq

def Profile.d (p : Profile) : Nat := p.finalVars + p.logInvRate
def Profile.layers (p : Profile) : Nat := p.finalVars / 2
/-- Round challenges of layer `l`. -/
def Profile.q (p : Profile) (l : Nat) : Nat := p.d - 2 * l - 2
def Profile.header (p : Profile) : List Nat := [p.order, p.d0, p.totalFolds, p.finalVars, p.logInvRate]

/-- The first projection's planar 26-bit FFT, the tuple FFTs at `d0 = 27` and
    `d0 = 25` of 27-variable children, and the tuple FFT at `d0 = 26` of
    28-variable children (tree registrations). -/
def profiles : List Profile :=
  [⟨0, 26, 11, 12, 3⟩, ⟨1, 27, 14, 10, 3⟩, ⟨1, 25, 12, 10, 3⟩, ⟨1, 26, 13, 10, 3⟩]

/-- Parameter word of the first value of layer `l`. -/
def layerBase (p : Profile) : Nat → Nat
  | 0 => 7 + p.d
  | l + 1 => layerBase p l + 8 + p.q l

/-! ## Constants -/

def gfL (x : GF2_64) : Limbs := { c0 := x.val.toUInt64 }
def one : Limbs := { c0 := 1 }

def Limbs.xor (a b : Limbs) : Limbs :=
  { c0 := a.c0 ^^^ b.c0, c1 := a.c1 ^^^ b.c1, c2 := a.c2 ^^^ b.c2, c3 := a.c3 ^^^ b.c3,
    c4 := a.c4 ^^^ b.c4 }

def subs (p : Profile) : Spine.BinPcsVerify.Subspaces :=
  Spine.BinPcsVerify.twBases p.d0 (p.totalFolds + p.finalVars)

def step (p : Profile) (l : Nat) : Nat := p.totalFolds + 2 * l

/-- `twiddle(s, 0)` and `twiddle(s + 1, 0)` of layer `l`. -/
def tw0 (p : Profile) (l : Nat) : Limbs := gfL (Spine.BinPcsVerify.twiddle (subs p) (step p l) 0)
def tw1 (p : Profile) (l : Nat) : Limbs := gfL (Spine.BinPcsVerify.twiddle (subs p) (step p l + 1) 0)
/-- `step_basis(s)` and `step_basis(s + 1)` of layer `l`. -/
def basis0 (p : Profile) (l : Nat) : List Limbs := (((subs p)[step p l]?.map (·.2)).getD []).map gfL
def basis1 (p : Profile) (l : Nat) : List Limbs := (((subs p)[step p l + 1]?.map (·.2)).getD []).map gfL

/-! ## Rows -/

def P (i : Nat) : Ex := .param (.lit i)

/-- Slot `i` of `main`; a literal slot is split here rather than at registration. -/
def atT : Ex → TTerm
  | .lit n => { slot := .lit (n % 512), lane := .fixed (.lit (n / 512)) }
  | i => { slot := i % 512, lane := .fixed (i / 512) }

/-- A form: the sum of the named slots and a constant. -/
abbrev SL := List Ex × Limbs

def toT (s : SL) : TLin := { terms := s.1.map atT, const := s.2, sort := true }

def sl (ts : List Ex) : SL := (ts, {})
def cst (c : Limbs) : SL := ([], c)

/-- `Gates::assign`: slot `dst` is `a * b + c`. -/
def gate (a b c : SL) (dst : Nat) : TRow :=
  { start := 0, count := 1, a := toT a, b := toT b, c := toT (c.1 ++ [.lit dst], c.2),
    dst := some (.lit c.1.length) }

/-- `a * b + c = 0`. -/
def check (a b c : SL) : TRow := { start := 0, count := 1, a := toT a, b := toT b, c := toT c }

/-- `Gates::product` of `acc :: fs`: the rows from slot `n` on and the product. -/
def prod (acc : SL) : List SL → Nat → List TRow × SL
  | [], _ => ([], acc)
  | f :: fs, n => let t := prod (sl [.lit n]) fs (n + 1); (gate acc f (sl []) n :: t.1, t.2)

/-- The interpolation chains of `a` and `b` from slot `n` on: step `j` adds
    `rho_j * basis0[j + 1]` to `a` and `rho_j * basis1[j]` to `b`. -/
def abChain (b0 b1 : List Limbs) : Nat → List Ex → SL → SL → Nat → List TRow × SL × SL
  | _, [], a, b, _ => ([], a, b)
  | j, x :: xs, a, b, n =>
    let t := abChain b0 b1 (j + 1) xs (sl [.lit n]) (sl [.lit (n + 1)]) (n + 2)
    (gate (sl [x]) (cst (b0.getD (j + 1) {})) a n :: gate (sl [x]) (cst (b1.getD j {})) b (n + 1) :: t.1,
      t.2)

/-- What layer `l` reads. -/
def rhoOf (p : Profile) (l : Nat) : List Ex := (List.range (p.q l)).map fun j => P (layerBase p l + 8 + j)
def vOf (p : Profile) (l i : Nat) : Ex := P (layerBase p l + 2 + i)
def betaOf (p : Profile) (l i : Nat) : Ex := P (layerBase p l + 6 + i)

/-- The point after layer `l`. -/
def nextR (p : Profile) (l : Nat) (r : List Ex) : List Ex :=
  rhoOf p l ++ [betaOf p l 0, betaOf p l 1] ++ r.drop (p.q l + 2)

/-- The first slot past the product and the interpolation chains of layer `l`. -/
def kSlot (p : Profile) (l n : Nat) : Nat := n + (p.q l - 1) + 2 * p.q l

/-- The factors `1 + r_(2+j) + rho_j` of the layer's equality polynomial. -/
def eqFactors (p : Profile) (l : Nat) (r : List Ex) : List SL :=
  (((r.drop 2).take (p.q l)).zip (rhoOf p l)).map fun (x, y) => ([x, y], one)

/-- The product's rows from slot `n` on (`Gates::eq`), and the product. -/
def eqPart (p : Profile) (l : Nat) (r : List Ex) (n : Nat) : List TRow × SL :=
  prod ((eqFactors p l r).headD (sl [])) (eqFactors p l r).tail n

/-- The interpolation chains, after the product. -/
def abPart (p : Profile) (l : Nat) (r : List Ex) (n : Nat) : List TRow × SL × SL :=
  abChain (basis0 p l) (basis1 p l) 0 (rhoOf p l) ([r.getD 0 0], tw0 p l) (cst (tw1 p l))
    (n + (p.q l - 1))

/-- The rows after the chains, with the product `e`, the interpolated `a`
    and `b`, and scratch from `k`. -/
def tailRows (p : Profile) (l : Nat) (r : List Ex) (e aL bL : SL) (k : Nat) : List TRow :=
  let r1 := r.getD 1 0
  let b1L : SL := (bL.1 ++ [r1], bL.2)
  let a1L : SL := (aL.1 ++ [.lit k], aL.2)
  let v := vOf p l
  let β := betaOf p l
  [gate (sl [r1]) (cst ((basis0 p l).getD 0 {})) (sl []) k,
   gate aL b1L (sl []) (k + 1),
   gate (sl [.lit k]) (bL.1, Limbs.xor bL.2 one) (sl [.lit (k + 1)]) (k + 2),
   gate b1L (sl [v 1]) (sl [v 0]) (k + 3),
   gate a1L (sl [v 2]) (sl [.lit (k + 3)]) (k + 4),
   gate (sl [.lit (k + 2)]) (sl [v 3]) (sl [.lit (k + 4)]) (k + 5),
   check e (sl [.lit (k + 5)]) (sl [P (layerBase p l + 1)]),
   gate (sl [β 0]) (sl [v 0, v 1]) (sl [v 0]) (k + 6),
   gate (sl [β 0]) (sl [v 2, v 3]) (sl [v 2]) (k + 7),
   gate (sl [β 1]) (sl [.lit (k + 6), .lit (k + 7)]) (sl [.lit (k + 6)]) (k + 8)]

/-- The rows of layer `l` with point `r`, carried claim `carried`, scratch from `n`. -/
def layerRows (p : Profile) (l : Nat) (r : List Ex) (carried : Ex) (n : Nat) : List TRow :=
  [check (sl []) (sl []) (sl [carried, P (layerBase p l)])] ++ (eqPart p l r n).1 ++
    (abPart p l r n).1 ++
    tailRows p l r (eqPart p l r n).2 (abPart p l r n).2.1 (abPart p l r n).2.2 (kSlot p l n)

/-- The carried claim's slot after layer `l`. -/
def carriedSlot (p : Profile) (l n : Nat) : Nat := kSlot p l n + 8

/-- `dst = src`. -/
def copy (src : Ex) (dst : Nat) : TRow := gate (sl []) (sl []) (sl [src]) dst

def outRows (p : Profile) (r : List Ex) (carried : Ex) : List TRow :=
  [check (sl []) (sl []) (sl [carried, P 6]), copy (P 5) cwOut, copy (P 6) coeffsOut] ++
  (List.range p.d).map (fun i => copy (P (7 + i)) (r0Out + i)) ++
  ((r.reverse.take p.finalVars).zipIdx).map fun (x, i) => copy x (rCoeffsOut + i)

/-- Layers `l, …, l + fuel - 1`, then the outputs. -/
def walk (p : Profile) : Nat → Nat → List Ex → Ex → Nat → List TRow
  | _, 0, r, carried, _ => outRows p r carried
  | l, fuel + 1, r, carried, n =>
    layerRows p l r carried n ++
      walk p (l + 1) fuel (nextR p l r) (.lit (carriedSlot p l n)) (carriedSlot p l n + 1)

def r0Of (p : Profile) : List Ex := (List.range p.d).map fun i => P (7 + i)

def rows (p : Profile) : List TRow := walk p 0 p.layers (r0Of p) (P 5) scratch

/-- The first slot past the rows of profile `p`. -/
def scratchTop (p : Profile) : Nat :=
  (List.range p.layers).foldl (fun n l => carriedSlot p l n + 1) scratch

def ofList {α : Type} : List α → Many α
  | [] => .nil
  | x :: xs => .app (.one x) (ofList xs)

/-- `1` if `a = b`, else `0`. -/
def eqE (a b : Ex) : Ex := .ite (.lt a b) 0 (.ite (.lt b a) 0 1)

def selects (p : Profile) : Ex :=
  (p.header.zipIdx).foldl (fun acc (h, i) => .mul acc (eqE (P i) (.lit h))) 1

def region (p : Profile) : TRegion :=
  { seg := 0, laneVars := 4, slotVars := 9, tailEnd := some 0, rows := ofList (rows p) }

/-- One region per profile, present when the parameter words name it. -/
def template : Tmpl :=
  profiles.foldr (fun p t => .app (.when (selects p) (.one (.region (region p)))) t) .nil

/-! The scratch rows fit below `scratchEnd`, every layer has a round, and
the twiddle bases are long enough for every layer. -/
#guard profiles.all fun p => scratchTop p ≤ scratchEnd
#guard profiles.all fun p => p.d ≤ maxD && p.finalVars ≤ maxFinalVars
#guard profiles.all fun p => (List.range p.layers).all fun l =>
  1 ≤ p.q l && p.q l + 1 ≤ (basis0 p l).length && p.q l ≤ (basis1 p l).length

end Dsig.Sheetpan.Fft
