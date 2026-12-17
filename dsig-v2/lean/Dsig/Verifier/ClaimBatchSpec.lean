import Dsig.Spine.Tiling
import Dsig.Verifier.WiringCover

/-! # `Dsig.Verifier.ClaimBatchSpec`: the claim batch's tiling weight, from the layout

After the coprocessors, the slab verifier reduces every claim on the logical table to one claim
on the committed table (`dsig_slab::claim_batch::verify_claim_batch_bound_in`). It absorbs the
claims, draws `γ`, runs a degree-2 sum-check of `Σ_i γ^i v_i` and ends at a committed point
`ρ`, where it checks the last round's value against `e · Σ_i γ^i t_i`, `t_i` the *tiling weight*
of claim `i` at `ρ`: the sum over the claim's terms (`Layout::terms`) of `Term::weight_at`.

This module states what the verifier reads of a layout and what it computes from it:

* `Shape`: the layout facts the claim batch reads (`dsig_slab::layout::Layout`, or a
  `ReservedLayout`, or the `Identity` view): the logical and committed variables, whether the
  committed table is tiled, and per segment its place and its pieces, each a list of axes with
  their covers (`Dsig.Spine.Tiling.Cover`) and its selector in the committed table.
  `Shape.toLayout` is the `Dsig.Verifier.WiringCover.Layout` the wiring verifier reads of the
  same Rust value (the segments' `(offset, vars)`).
* `Shape.terms z`: `Layout::terms`, the claim `P~(z) = v` on the logical table as a linear claim
  on the committed table (`Dsig.Spine.ClaimBatch.LinClaim`): for an untiled shape the claim
  itself (`eqPairs`); for a tiled one, per segment the claim's selector weight
  `eq(z_top, sel_s)` times the terms of the segment's pieces (`Dsig.Spine.Tiling.tiledTerms`),
  the word's six bit variables an axis every piece covers whole.
* `Shape.weight z ρ`: the tiling weight, `Σ_k c_k w~_k(ρ)` over those terms; `Shape.batchWeight`:
  `Σ_i γ^i t_i`.
* `Shape.logical W`: the logical table a tiled shape's committed table `W` stands for: per
  segment, at its selector, the sum of its pieces (`Dsig.Spine.Tiling.tiledView`).

Theorems:

* `batchWeight_eq_weightAt`: the verifier's `Σ_i γ^i t_i` is `ClaimBatch.weightAt` of the
  claims' linear claims, the weight `claim_batch_sound` is about.
* `mle_logical`, `holds_iff`: a claim on the logical table holds exactly when its linear claim
  holds on the committed table (through `Tiling.mle_tiledView`, so `Tiling.mle_pieceAt`).
* `terms_length`: every term's weight is over the committed variables.
* `shape_claim_batch_sound`: `ClaimBatch.claim_batch_sound` for claims on the logical table of a
  well-formed shape: if one of them is false, the verifier that computes `batchWeight` accepts a
  true reduced claim on few challenge pairs.

`Dsig.Verifier.ClaimBatchC` computes `weight` and `batchWeight` as the scalar code `dsig-slab`
runs; `Dsig.Verifier.ClaimBatchCSound` proves it equal to these. -/

namespace Dsig.Verifier.ClaimBatchSpec

open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## The layout facts -/

/-- A piece of a segment, placed in the committed table: one `(vars, cover)` per axis of its
part above the 64 bits of a word, least significant first, and `sel`, the piece's offset in the
committed table over `2 ^ vars` (Rust `Piece`). -/
structure Placed where
  axes : Piece
  sel : Nat

/-- A segment of the logical table: its first bit `offset` (a multiple of `2 ^ vars`), its
variables (the word's six and its axes'), and its pieces (empty when the shape is not tiled). -/
structure Seg where
  offset : Nat
  vars : Nat
  pieces : List Placed

/-- What the claim batch reads of a layout: claims are on the logical table of `2 ^ bitVars`
bits; the committed table has `2 ^ committedVars`; when `tiled` is false it is the logical table
(Rust `Layout` with no axis cut, or `Identity`), otherwise it holds the segments' pieces. -/
structure Shape where
  bitVars : Nat
  committedVars : Nat
  tiled : Bool
  segs : List Seg

/-- The layout the wiring verifier reads of the same value. -/
def Shape.toLayout (L : Shape) : WiringCover.Layout := ⟨L.bitVars, L.segs.map fun s => (s.offset, s.vars)⟩

/-- The segment's selector: its offset over its size. -/
def Seg.sel (s : Seg) : Nat := s.offset / 2 ^ s.vars

/-- The variables a piece frees: its blocks' free variables. -/
def freeVars : Piece → Nat
  | [] => 0
  | (_, .block f _) :: p => f + freeVars p
  | (_, .rep _) :: p => freeVars p

/-- The six bit variables of a word, covered whole by every piece. -/
def wordAxis : Nat × Cover := (6, .block 6 0)

/-- The piece with the word's axis below its own. -/
def Placed.piece (p : Placed) : Piece := wordAxis :: p.axes

/-- The piece's variables in the committed table. -/
def Placed.vars (p : Placed) : Nat := 6 + freeVars p.axes

/-- The piece's selector bits in a committed table of `nc` variables. -/
def Placed.selBits (nc : Nat) (p : Placed) : List Bool := lsbBits (nc - p.vars) p.sel

/-- A piece's axes are well formed, it fills the segment's variables above the word, and it fits
the committed table. -/
def Placed.WF (vars nc : Nat) (p : Placed) : Prop := Piece.WF p.axes ∧ 6 + Piece.vars p.axes = vars ∧ p.vars ≤ nc

/-- A segment holds whole words and lies in the table's variables, and its pieces are well formed. -/
def Seg.WF (n nc : Nat) (s : Seg) : Prop := 6 ≤ s.vars ∧ s.vars ≤ n ∧ ∀ p ∈ s.pieces, p.WF s.vars nc

/-- The shape's facts the identity needs: an untiled committed table is the logical one, and every
segment is well formed. (Alignment and disjointness, `toLayout.ok`, are not needed for it: the
logical table is defined segment by segment.) -/
def Shape.WF (L : Shape) : Prop :=
  (L.tiled = false → L.committedVars = L.bitVars) ∧ ∀ s ∈ L.segs, s.WF L.bitVars L.committedVars

/-! ## Terms, weights, the logical table -/

section Ops

variable [CommRingOps R]

/-- The pieces of a segment as `Tiling` reads them: each with its selector bits. -/
def Seg.tiles (nc : Nat) (s : Seg) : List (Piece × List Bool) := s.pieces.map fun p => (p.piece, p.selBits nc)

/-- The terms of segment `s` for the logical point `z`: the selector weight times its pieces'. -/
def Seg.terms (nc : Nat) (s : Seg) (z : List R) : List (R × Weight R) :=
  (tiledTerms (s.tiles nc) (z.take s.vars)).map fun t => (mul (eqAt (z.drop s.vars) s.sel) t.1, t.2)

/-- `Layout::terms`: the claim `P~(z) = v` on the logical table as a linear claim's terms on the
committed table. -/
def Shape.terms (L : Shape) (z : List R) : List (R × Weight R) :=
  if L.tiled then L.segs.flatMap fun s => s.terms L.committedVars z else [(one, eqPairs z)]

/-- The linear claim of a logical claim. -/
def Shape.linClaim (L : Shape) (c : Claim R) : LinClaim R := (L.terms c.1, c.2)

/-- The tiling weight of the claim at `z`, at the committed point `ρ`: `Σ_k c_k w~_k(ρ)`. -/
def Shape.weight (L : Shape) (z ρ : List R) : R := termsPt (L.terms z) ρ

/-- `Σ_i γ^i t_i`, the weight the verifier's last check multiplies the reduced value by. -/
def Shape.batchWeight (L : Shape) (γ : R) (zs : List (List R)) (ρ : List R) : R :=
  rlc γ (zs.map fun z => L.weight z ρ)

/-- The logical table a committed table `W` stands for: `W` when untiled; otherwise, per
segment, at the positions whose top bits are its selector, the sum of its pieces. -/
def Shape.logical (L : Shape) (W : List Bool → R) : List Bool → R :=
  if L.tiled then fun x =>
    L.segs.foldr (fun s acc =>
      add (if bitsNat (x.drop s.vars) = s.sel then tiledView (s.tiles L.committedVars) W (x.take s.vars) else zero)
        acc) zero
  else W

end Ops

/-- **The verifier's weight is the claim batch's.** -/
theorem batchWeight_eq_weightAt [CommRingOps R] (L : Shape) (γ : R) (claims : List (Claim R)) (ρ : List R) :
    L.batchWeight γ (claims.map Prod.fst) ρ = weightAt γ (claims.map L.linClaim) ρ := by
  simp only [Shape.batchWeight, weightAt, List.map_map]
  rfl

/-! ## The identity -/

section Lawful

variable [LawfulIntegralDomain R]

theorem termsVal_append (m : List Bool → R) : ∀ (a b : List (R × Weight R)),
    termsVal m (a ++ b) = add (termsVal m a) (termsVal m b)
  | [], b => by show termsVal m b = add zero _; rw [zero_add]
  | (c, w) :: a, b => by
    show add (mul c (wval w m)) (termsVal m (a ++ b)) = add (add (mul c (wval w m)) (termsVal m a)) _
    rw [termsVal_append m a b, add_assoc]

theorem termsVal_scale (m : List Bool → R) (k : R) : ∀ (ts : List (R × Weight R)),
    termsVal m (ts.map fun t => (mul k t.1, t.2)) = mul k (termsVal m ts)
  | [] => by show (zero : R) = mul k zero; rw [mul_zero]
  | (c, w) :: ts => by
    show add (mul (mul k c) (wval w m)) (termsVal m (ts.map _)) = mul k (add (mul c (wval w m)) (termsVal m ts))
    rw [termsVal_scale m k ts, left_distrib, mul_assoc]

theorem piece_vars_cons (a : Nat × Cover) (p : Piece) : Piece.vars (a :: p) = a.1 + Piece.vars p := by
  simp [Piece.vars]

omit [LawfulIntegralDomain R] in
theorem piecePoint_length : ∀ (p : Piece) (z : List R), Piece.WF p → z.length = Piece.vars p →
    (piecePoint p z).length = freeVars p
  | [], _, _, _ => rfl
  | (v, .block f s) :: p, z, hwf, hz => by
    obtain ⟨hf, hwf⟩ := hwf
    rw [piece_vars_cons] at hz
    have hr := piecePoint_length p (z.drop v) hwf (by simp [List.length_drop]; omega)
    simp only [piecePoint, freeVars, List.length_append, hr, List.length_take]
    omega
  | (v, .rep live) :: p, z, hwf, hz => by
    rw [piece_vars_cons] at hz
    exact piecePoint_length p (z.drop v) hwf (by simp [List.length_drop]; omega)

/-- One segment's share of the logical table, extended to `z`, is its terms' value on `W`. -/
theorem mle_seg (nc : Nat) (s : Seg) (W : List Bool → R) (z : List R)
    (hp : ∀ p ∈ s.pieces, p.WF s.vars nc) (hz : s.vars ≤ z.length) :
    mle z (fun x => if bitsNat (x.drop s.vars) = s.sel then tiledView (s.tiles nc) W (x.take s.vars) else zero)
      = termsVal W (s.terms nc z) := by
  have hzl : (z.take s.vars).length = s.vars := by simp [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop s.vars z]
  rw [Tiling.mle_append]
  rw [Tiling.mle_congr_len (z.take s.vars) _
      (fun xl => mul (tiledView (s.tiles nc) W xl) (eqAt (z.drop s.vars) s.sel)) (fun xl hxl => by
        rw [hzl] at hxl
        rw [Tiling.mle_congr_len (z.drop s.vars) _
            (fun xh => mul (if bitsNat xh = s.sel then (one : R) else zero) (tiledView (s.tiles nc) W xl))
            (fun xh _ => by
              simp only [List.drop_left' hxl, List.take_left' hxl]
              by_cases hc : bitsNat xh = s.sel
              · simp only [hc, ↓reduceIte, one_mul]
              · simp only [hc, ↓reduceIte, zero_mul]),
          mle_mul_right_fn, mle_eqInd]
        rw [LawfulCommRing.mul_comm])]
  rw [mle_mul_right_fn, mle_tiledView (s.tiles nc) W (z.take s.vars)
      (fun T hT => by
        simp only [Seg.tiles, List.mem_map] at hT
        obtain ⟨p, hp', rfl⟩ := hT
        exact ⟨by decide, (hp p hp').1⟩)
      (fun T hT => by
        simp only [Seg.tiles, List.mem_map] at hT
        obtain ⟨p, hp', rfl⟩ := hT
        rw [hzl, Placed.piece, piece_vars_cons]; exact (hp p hp').2.1.symm),
    Seg.terms, termsVal_scale, LawfulCommRing.mul_comm]

/-- **The logical table's extension at `z` is the value of `z`'s terms on the committed table.** -/
theorem mle_logical (L : Shape) (hL : L.WF) (W : List Bool → R) (z : List R) (hz : z.length = L.bitVars) :
    mle z (L.logical W) = termsVal W (L.terms z) := by
  unfold Shape.logical Shape.terms
  cases ht : L.tiled
  · show mle z W = termsVal W [(one, eqPairs z)]
    show _ = add (mul one (wval (eqPairs z) W)) zero
    rw [wval_eqPairs, one_mul, add_zero]
  · simp only [↓reduceIte]
    have hsegs := hL.2
    clear hL ht
    generalize L.segs = segs at hsegs ⊢
    induction segs with
    | nil => exact ClaimBatch.mle_zero_fn z
    | cons s ss ih =>
      simp only [List.foldr_cons, List.flatMap_cons]
      rw [ClaimBatch.mle_add_fn, termsVal_append, ih (fun s' h => hsegs s' (by simp [h]))]
      have hs := hsegs s (by simp)
      rw [mle_seg L.committedVars s W z hs.2.2 (by have := hs.2.1; omega)]

/-- **A claim on the logical table holds exactly when its linear claim holds on `W`.** -/
theorem holds_iff (L : Shape) (hL : L.WF) (W : List Bool → R) (c : Claim R) (hz : c.1.length = L.bitVars) :
    Claim.Holds (L.logical W) c ↔ LinClaim.Holds W (L.linClaim c) := by
  show mle c.1 (L.logical W) = c.2 ↔ termsVal W (L.terms c.1) = c.2
  rw [mle_logical L hL W c.1 hz]

/-- Every term's weight is over the committed table's variables. -/
theorem terms_length (L : Shape) (hL : L.WF) (z : List R) (hz : z.length = L.bitVars) :
    ∀ t ∈ L.terms z, t.2.length = L.committedVars := by
  intro t ht
  unfold Shape.terms at ht
  cases htl : L.tiled
  · rw [htl] at ht
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht
    subst ht
    simp [eqPairs, hz, hL.1 htl]
  · rw [htl] at ht
    simp only [↓reduceIte, List.mem_flatMap] at ht
    obtain ⟨s, hs, ht⟩ := ht
    have hsw := hL.2 s hs
    simp only [Seg.terms, tiledTerms, Seg.tiles, List.map_map, List.mem_map, Function.comp] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨hpw, hpv, hpn⟩ := hsw.2.2 p hp
    have hzl : (z.take s.vars).length = 6 + Piece.vars p.axes := by
      have := hsw.2.1; simp [List.length_take]; omega
    have hpt := piecePoint_length p.piece (z.take s.vars) ⟨by decide, hpw⟩
      (by rw [hzl, Placed.piece, piece_vars_cons]; rfl)
    simp only [eqPairs, List.length_map, List.length_append, hpt, Placed.selBits, lsbBits_length]
    simp only [Placed.piece, freeVars, wordAxis, Placed.vars] at hpt hpn ⊢
    omega

/-- **Soundness of the claim batch for claims on a layout's logical table.** If one of the
claims is false of the logical table `L.logical W`, the challenge pairs `(γ, ρ)` on which the
verifier accepts (checking the last round against `L.batchWeight γ zs ρ · e`) and the reduced
claim `W~(ρ) = e` is nevertheless true are at most `((K - 1) |S| + |S| · 2 nc) · |S|^nc / |S|`.
`ClaimBatch.claim_batch_sound` at the claims' linear claims; its sum-check hypotheses (`Tsum`,
`G` and their ties `hinit`, `hfinal`) are the honest round polynomials of the batched sum on `W`,
as there. `hL` and `hz` are what `Dsig.Verifier.ClaimBatchCSound` derives from the words the
compiled code reads. -/
theorem shape_claim_batch_sound [DecidableEq R] (L : Shape) (hL : L.WF) (S : List R) (hS : S.Nodup)
    (W : List Bool → R) (claims : List (Claim R)) (hz : ∀ c ∈ claims, c.1.length = L.bitVars)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds (L.logical W))
    (Tsum : R → List R → R) (G : R → List R → UniPoly R)
    (hinit : ∀ γ, Tsum γ [] = batchSum L.committedVars W γ (claims.map L.linClaim))
    (hG : ∀ γ pref x, pref.length < L.committedVars → (G γ pref).eval x = Tsum γ (pref ++ [x]))
    (hdeg : ∀ γ pref, pref.length < L.committedVars → (G γ pref).coeffs.length ≤ 3)
    (hsum : ∀ γ pref, pref.length < L.committedVars →
      Tsum γ pref = add (Tsum γ (pref ++ [zero])) (Tsum γ (pref ++ [one])))
    (hfinal : ∀ γ ρ, ρ.length = L.committedVars →
      Tsum γ ρ = mul (mle ρ (ClaimBatch.batchWeight γ (claims.map L.linClaim))) (mle ρ W))
    (P : R → List R → UniPoly R) (e : R → List R → R) :
    ((coinPairs S (tuples S L.committedVars)).filter
        (fun p => batchAccepts (claims.map L.linClaim) P e p.1 p.2 && decide (mle p.2 W = e p.1 p.2))).length
        * S.length
      ≤ ((claims.length - 1) * S.length + S.length * (L.committedVars * 2)) * S.length ^ L.committedVars := by
  have h := claim_batch_sound S hS L.committedVars W (claims.map L.linClaim)
    (fun c hc t ht => by
      simp only [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact terms_length L hL c'.1 (hz c' hc') t ht)
    (by
      obtain ⟨c, hc, hbad⟩ := hfalse
      exact ⟨L.linClaim c, List.mem_map_of_mem hc, fun h => hbad ((holds_iff L hL W c (hz c hc)).2 h)⟩)
    Tsum G hinit hG hdeg hsum hfinal P e
  rwa [List.length_map] at h

end Lawful

/-! ## A check

A layout of one segment of 8 variables: the word, and a lane axis of 2 variables with 3 live
lanes whose fourth is the padding instance (`Tiling`'s instance with 64-bit words), in a logical
table of 9 variables at offset 256; its pieces as `Layout::tiled` cuts them (the lanes `0, 1` as
one block, lane `2`, the copy of lane `3`) at committed offsets `0, 128, 192` of a table of 8
variables. The logical table's extension at a point equals the terms' value on `W`. -/

def checkShape : Shape :=
  ⟨9, 8, true, [⟨256, 8,
    [⟨[(2, .block 1 0)], 0⟩, ⟨[(2, .block 0 2)], 2⟩, ⟨[(2, .rep 3)], 3⟩]⟩]⟩

def checkW : List Bool → Int := fun x => 3 + (bitsNat x : Int) % 7

def checkPoint : List Int := [2, -1, 3, 1, 0, 5, -2, 4, 1]

#guard mle checkPoint (checkShape.logical checkW) == termsVal checkW (checkShape.terms checkPoint)

-- The same with the lane piece read at the copy's selector: the value moves.
#guard mle checkPoint (checkShape.logical checkW) !=
  termsVal checkW ({ checkShape with segs := [⟨256, 8,
    [⟨[(2, .block 1 0)], 0⟩, ⟨[(2, .block 0 2)], 3⟩, ⟨[(2, .rep 3)], 3⟩]⟩] } |>.terms checkPoint)

end Dsig.Verifier.ClaimBatchSpec
