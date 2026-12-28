-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewPcs
import PanZk.Zkvm.CyclePieces
import Dsig.Sheetpan.MachinePcs

/-! # Packed D12 Machine evaluation lanes

A packet in the quintic holds three coefficients of the cubic. Projection
to those coefficients preserves addition and GF64 scaling. This suffices
for every row of the query evaluator. The eighth coordinate multiplies
coefficient 128 only after the seven pairing rounds.
-/
namespace PanZk.Zkvm.CycleRenewPcsEval

open Dsig.BinField Dsig.Piop Dsig.Sheetpan Lean.Grind
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsQueryGeneric (fcAtG finalAtG mulGF)
open Dsig.Spine.BinPcsVerify (point)
open Dsig.Spine.BinPcsVerifyEval (ofLimb0_mul_left mulY_eq)
open TransparentOpeningPoints (ofLimb0_mul_left192)
open CyclePieces (reading reading_lawful)
open CycleRenewPcs (tws terminalAt finalCoeffs)
open CycleRenewLeaf (slot)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

def limb (x : BinExt320) (k : Nat) := x.1.getD k CommRingOps.zero
def unpack (x : BinExt320) : bin192.E := K192.mk3 (limb x 0) (limb x 1) (limb x 2)

private theorem plus (x y : BinExt320) : unpack (x+y) = unpack x + unpack y := by
  obtain ⟨l, hl⟩ := x
  obtain ⟨r, hr⟩ := y
  match l, hl, r, hr with
  | [_,_,_,_,_], _, [_,_,_,_,_], _ => rfl

private theorem scale (x : BinExt320) (c : GF2_64) :
    unpack (x * ofLimb0 c) = mulGF (unpack x) c := by
  change unpack (CommRingOps.mul x (ofLimb0 c)) = CommRingOps.mul (unpack x) (ofLimb0 c)
  rw [LawfulCommRing.mul_comm x, LawfulCommRing.mul_comm (unpack x)]
  apply K.ext
  rw [ofLimb0_mul_left192]
  unfold unpack limb
  rw [ofLimb0_mul_left]
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [_,_,_,_,_], _ => rfl

def gate (l n dst : Nat) (a : Term) (b : Lin) (c : Term) : Row :=
  { start := l, count := n, a := {terms := [a]}, b,
    c := (Lin.mk [{slot := dst},c] {}).canon, dst := some 0 }

def has (p : Piece) (sv : Nat) (x : Row) :=
  p.regions.any fun r => decide (r.seg = 0 ∧ r.slotVars = sv ∧ x ∈ r.rows)

private theorem solve {F : Type} [CommRing F] {x y u v : F} (c : u+u = 0) (e : x*y + (u+v) = 0) :
    u = v + x*y := by grind

theorem gate_eq {p : Piece} {seg : Nat → Seg} (h : p.Holds reading seg)
    {sv l n dst : Nat} {a c : Term} {b : Lin}
    (ok : has p sv (gate l n dst a b c) = true) (i : Nat) (hi : i < n) :
    cell reading sv (seg 0) (l+i) dst =
      c.eval reading sv (seg 0) (l+i) + a.eval reading sv (seg 0) (l+i) * b.eval reading sv (seg 0) (l+i) := by
  simp only [has, List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨r, hr, hs, hw, he⟩ := ok
  have e := (h.1 r hr).1 _ he (l+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi l)
  rw [hs, hw] at e
  have z : Limbs.eval reading {} = 0 := reading_lawful.zero
  have t : Term.eval reading sv (seg 0) (l+i) {slot := dst} =
      cell reading sv (seg 0) (l+i) dst := by
    simp only [Term.eval, reading_lawful.frob, Nat.pow_zero, Semiring.pow_one, LaneRef.resolve]
  simp only [gate, Lin.eval_canon reading reading_lawful] at e
  simp only [Lin.eval, List.foldr_cons, List.foldr_nil, z, t, Semiring.add_zero] at e
  exact solve (reading_lawful.char2 _) e

def coef (pack j : Nat) : Term :=
  let pos := pack + 2*j+1
  { slot := pos%128, lane := .fixed (pos/128) }

def column (k : Nat) := [416,427,437,446,454,461,467,472].getD k 0
def col (start k : Nat) : Lin :=
  { terms := [{ slot := column k % 128, lane := .stride4 (((192*4 + column k/128 : Nat) : Int) - (4*start : Nat)) }] }

/-- The first layer reads packed coefficients. Subsequent layers use
consecutive intervals of lengths 64, 32, 16, 8, 4, 2, 1. -/
def entry (pack k j : Nat) : Term :=
  if k = 0 then coef pack j else {slot := 128 - 2^(8-k) + j}

def pair (start pack k j : Nat) : Row :=
  gate start 45 (128 - 2^(7-k) + j) (entry pack k (2*j+1)) (col start k) (entry pack k (2*j))

def high (start pack : Nat) : Row :=
  gate start 45 127 (coef pack 128) (col start 7) {slot := 126}

def rows (p : Piece) (start pack : Nat) :=
  ((List.range 7).all fun k => (List.range (2^(6-k))).all fun j =>
    has p 7 (pair start pack k j)) && has p 7 (high start pack)

def val (w : Seg) (l pack k j : Nat) :=
  unpack ((entry pack k j).eval reading 7 w l)

def coords (w : Seg) (start i q : Nat) :=
  (List.range 8).all fun k => decide ((col start k).eval reading 7 w (start+i) =
    ofLimb0 (point tws (8+k) (q/2^k)))

private theorem same (w : Seg) (l j : Nat) :
    Term.eval reading 7 w l {slot := j} = cell reading 7 w l j := by
  simp only [Term.eval, reading_lawful.frob, Nat.pow_zero, Semiring.pow_one, LaneRef.resolve]

private theorem step {p : Piece} {seg : Nat → Seg} (h : p.Holds reading seg)
    {start pack i q : Nat} (hi : i < 45) (ok : rows p start pack = true)
    (points : coords (seg 0) start i q = true) (k j : Nat) (hk : k < 7) (hj : j < 2^(6-k)) :
    val (seg 0) (start+i) pack (k+1) j = val (seg 0) (start+i) pack k (2*j) +
      mulGF (val (seg 0) (start+i) pack k (2*j+1)) (point tws (8+k) (q/2^k)) := by
  simp only [rows, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  simp only [coords, List.all_eq_true, List.mem_range, decide_eq_true_eq] at points
  have r := ok.1 k hk j hj
  unfold pair at r
  have e := gate_eq h r i hi
  rw [points k (by omega)] at e
  rw [val, entry, ite_eq_right (by omega), show 8-(k+1) = 7-k by omega, same, e, plus, scale]
  rfl

private theorem run {p : Piece} {seg : Nat → Seg} (h : p.Holds reading seg)
    {start pack i q : Nat} (hi : i < 45) (ok : rows p start pack = true)
    (points : coords (seg 0) start i q = true)
    (n k : Nat) (nk : n+k = 7) (c : Nat → bin192.E)
    (atLayer : ∀ j < 2^n, val (seg 0) (start+i) pack k j = c j) :
    val (seg 0) (start+i) pack 7 0 = fcAtG tws (8+k) n (q/2^k) c := by
  induction n generalizing k c with
  | zero =>
    have : k = 7 := by omega
    subst k
    exact atLayer 0 (by decide)
  | succ n ih =>
    rw [fcAtG, Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.add_assoc 8 k 1]
    apply ih (k+1) (by omega)
    intro j hj
    have hj' : j < 2^(6-k) := by rw [show 6-k = n by omega]; exact hj
    rw [step h hi ok points k j (by omega) hj',
      atLayer _ (by rw [Nat.pow_succ]; omega), atLayer _ (by rw [Nat.pow_succ]; omega)]

theorem evaluated {p : Piece} {seg : Nat → Seg} (h : p.Holds reading seg)
    {start pack i q : Nat} (hi : i < 45) (ok : rows p start pack = true)
    (points : coords (seg 0) start i q = true)
    (coeffs : ∀ j < 129, val (seg 0) (start+i) pack 0 j = (finalCoeffs (seg 0)).getD j 0) :
    unpack (cell reading 7 (seg 0) (start+i) 127) = terminalAt (seg 0) q := by
  have lo := run h hi ok points 7 0 rfl (fun j => (finalCoeffs (seg 0)).getD j 0)
    (fun j hj => coeffs j (by omega))
  rw [Nat.pow_zero, Nat.div_one] at lo
  change unpack (Term.eval reading 7 (seg 0) (start+i) {slot := 126}) = _ at lo
  rw [same] at lo
  have top := coeffs 128 (by decide)
  change unpack ((coef pack 128).eval reading 7 (seg 0) (start+i)) = _ at top
  have r := (Bool.and_eq_true_iff.mp ok).2
  unfold high at r
  have e := gate_eq h r i hi
  simp only [coords, List.all_eq_true, List.mem_range, decide_eq_true_eq] at points
  rw [e, same, points 7 (by decide), plus, scale, lo, top, CycleRenewPcs.terminal_eq]
  rfl

#guard rows (MachinePcs.template.piece ([1,30000,237] ++ List.range 387)) 237 30000

#assert_std_axioms gate_eq evaluated

end PanZk.Zkvm.CycleRenewPcsEval
