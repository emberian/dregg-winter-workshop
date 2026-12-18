/-
# `Dsig.Spine.Tiling` — a tiled layout's logical table as the sum of its pieces

`crates/dsig-slab/src/layout.rs`: a segment's index is a list of axes, least significant first
(the 64 bits of a word, the words of a lane, the lanes, ...), each of `v` variables. A tiled
layout commits only *pieces* of it: a piece takes one *cover* per axis,

* `Cover.block f s`: the entries whose top `v - f` bits are `s`, read at their low `f` bits (the
  aligned block of one binary digit of the axis's live extent, `s` its canonical offset `>> f`);
* `Cover.rep live`: the entries `live ..`, every one read from entry `live` (one committed padding
  instance standing for all of them),

and its data is the committed table `W` at the piece's selector bits `sel`. The logical table is
the sum of the pieces (`tiledView`): a position that no piece covers reads zero.

* `mle_pieceAt`: one piece's extension at `z` is `pieceWeight p z · src~(piecePoint p z)`, the
  weight a product over the axes of `eq(z_a[f..], s)` (`eqAt`) for a block and
  `1 - prefix(z_a, live)` (`prefixW`) for a copy, the point the free coordinates in axis order.
* `mle_tiledView`: **the logical table's extension at `z` is `Σ_T c_T(z) W~(π_T(z) ++ sel_T)`**
  with `c_T = pieceWeight`, `π_T = piecePoint`: the terms the verifier computes
  (`Layout::terms`); `tiled_claim_iff` states it as the claim batch's linear claim
  (`Dsig.Spine.ClaimBatch.LinClaim`, `eq`'s pairs), so the batch's soundness on `W` is soundness
  of the coprocessors' claims on the logical table.
* `eqAt` and `prefixW` are the `O(|z|)` recursions of the verifier (Rust `eq_bits`, `prefix_eq`);
  `mle_eqInd` and `mle_lt` show they are the extensions of `[x = k]` and `[x < n]`.
* `instance_identity`: a segment of a 1-bit word by 3 live lanes of 4 (the fourth the padding
  instance), its three canonical pieces in an 8-entry `W`, and the identity at a point over `Int`.
* Teeth (`tooth_*`): on that instance, a piece read at another selector than its own, and the
  copy weighted by `prefix` instead of `1 - prefix`, each give a value that is not the logical
  table's.
* A segment of several parts (`Layout::tiled_parts`: a lane that is a body of words and, further
  up, an aligned block of slots of which a prefix of each is used) is a list of pieces whose axes
  differ from piece to piece, which `mle_tiledView` allows as it stands; an axis of which one
  entry holds data (`Pad::Only`) is the cover `block 0 e`. `parts_instance_identity` is the
  identity on such a lane, `parts_uncovered_zero` that a word no part covers reads zero whatever
  is committed, and the teeth are the slot part read as another block (`tooth_wrong_block`) and
  parts that meet (`tooth_parts_meet`).
-/
import Dsig.Spine.ClaimBatch

namespace Dsig.Spine.Tiling

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Crypto.RingSwitchSubfield
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## The verifier's weights -/

/-- `eq(z, k)` at the Boolean point of `k`'s bits (least significant first), zero for
`k ≥ 2^|z|`. -/
def eqAt [CommRingOps R] : List R → Nat → R
  | [], k => if k = 0 then one else zero
  | z₀ :: z, k => mul (if k % 2 = 1 then z₀ else sub one z₀) (eqAt z (k / 2))

/-- `prefix(z, n) = Σ_{l < min(n, 2^|z|)} eq(z, l)`: with `n = 2q + b`, the `l < n` are the
`2l' + c` with `l' < q`, and for `b = 1` also `2q`. -/
def prefixW [CommRingOps R] : List R → Nat → R
  | [], n => if n = 0 then zero else one
  | z₀ :: z, n =>
    if n % 2 = 1 then add (prefixW z (n / 2)) (mul (sub one z₀) (eqAt z (n / 2))) else prefixW z (n / 2)

/-! ## Pieces -/

/-- How a piece covers one axis. -/
inductive Cover where
  /-- The entries whose top bits are `sel`, read at their low `free` bits. -/
  | block (free sel : Nat)
  /-- The entries `live ..`, every one read from entry `live`. -/
  | rep (live : Nat)
  deriving DecidableEq

/-- A piece: each axis's variable count and cover, least significant axis first. -/
abbrev Piece := List (Nat × Cover)

/-- The piece's entry at the segment index `x` (its axes' coordinates concatenated): `src` at the
piece's free coordinates, or zero outside the piece. -/
def pieceAt [CommRingOps R] (src : List Bool → R) : Piece → List Bool → R
  | [], _ => src []
  | (v, .block f s) :: p, x =>
    if bitsNat ((x.take v).drop f) = s then pieceAt (fun y => src ((x.take v).take f ++ y)) p (x.drop v) else zero
  | (v, .rep live) :: p, x => if live ≤ bitsNat (x.take v) then pieceAt src p (x.drop v) else zero

/-- `c_T(z)`. -/
def pieceWeight [CommRingOps R] : Piece → List R → R
  | [], _ => one
  | (v, .block f s) :: p, z => mul (eqAt ((z.take v).drop f) s) (pieceWeight p (z.drop v))
  | (v, .rep live) :: p, z => mul (sub one (prefixW (z.take v) live)) (pieceWeight p (z.drop v))

/-- `π_T(z)`: the free coordinates in axis order. -/
def piecePoint : Piece → List R → List R
  | [], _ => []
  | (v, .block f _) :: p, z => (z.take v).take f ++ piecePoint p (z.drop v)
  | (v, .rep _) :: p, z => piecePoint p (z.drop v)

/-- Every block frees at most its axis. -/
def Piece.WF : Piece → Prop
  | [] => True
  | (v, .block f _) :: p => f ≤ v ∧ Piece.WF p
  | (_, .rep _) :: p => Piece.WF p

/-- The segment's variables. -/
def Piece.vars (p : Piece) : Nat := (p.map Prod.fst).foldr (· + ·) 0

/-- The logical segment: the sum of its pieces, piece `T` read from `W` at its selector `T.2`. -/
def tiledView [CommRingOps R] (pieces : List (Piece × List Bool)) (W : List Bool → R) (x : List Bool) : R :=
  pieces.foldr (fun T acc => add (pieceAt (fun y => W (y ++ T.2)) T.1 x) acc) zero

/-- The linear claim of a logical point: one `eq` term per piece. -/
def tiledTerms [CommRingOps R] (pieces : List (Piece × List Bool)) (z : List R) : List (R × Weight R) :=
  pieces.map fun T => (pieceWeight T.1 z, eqPairs (piecePoint T.1 z ++ T.2.map bit))

theorem ite_iff_eq {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = if q then a else b := by
  by_cases hq : q
  · simp only [h.mpr hq, hq, ↓reduceIte]
  · simp only [show ¬ p from fun hp => hq (h.mp hp), hq, ↓reduceIte]

section Lawful

variable [LawfulIntegralDomain R]

/-! ## Extensions of indicators -/

theorem mle_congr_len : ∀ (z : List R) (f g : List Bool → R),
    (∀ bs : List Bool, bs.length = z.length → f bs = g bs) → mle z f = mle z g
  | [], f, g, h => h [] rfl
  | _ :: z, f, g, h => by
    have h0 := mle_congr_len z (fun bs => f (false :: bs)) (fun bs => g (false :: bs))
      (fun bs hb => h _ (by simp [hb]))
    have h1 := mle_congr_len z (fun bs => f (true :: bs)) (fun bs => g (true :: bs))
      (fun bs hb => h _ (by simp [hb]))
    simp only [mle, h0, h1]

/-- The extension over concatenated coordinates is the iterated extension. -/
theorem mle_append : ∀ (z₁ z₂ : List R) (F : List Bool → R),
    mle (z₁ ++ z₂) F = mle z₁ (fun x₁ => mle z₂ (fun x₂ => F (x₁ ++ x₂)))
  | [], _, _ => rfl
  | _ :: z₁, z₂, F => by
    simp only [List.cons_append, mle]
    rw [mle_append z₁ z₂ (fun bs => F (false :: bs)), mle_append z₁ z₂ (fun bs => F (true :: bs))]

theorem mle_one_fn : ∀ (z : List R), mle z (fun _ => (one : R)) = one
  | [] => rfl
  | _ :: z => by
    simp only [mle, mle_one_fn z]
    field_alg

theorem mle_sub_fn : ∀ (ρ : List R) (f g : List Bool → R),
    mle ρ (fun bs => sub (f bs) (g bs)) = sub (mle ρ f) (mle ρ g)
  | [], _, _ => rfl
  | _ :: ρ, f, g => by
    simp only [mle, mle_sub_fn ρ (fun bs => f (false :: bs)) (fun bs => g (false :: bs)),
      mle_sub_fn ρ (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    field_alg

theorem mle_mul_right_fn (c : R) (ρ : List R) (f : List Bool → R) :
    mle ρ (fun bs => mul (f bs) c) = mul (mle ρ f) c := by
  rw [mle_congr_len ρ _ (fun bs => mul c (f bs)) (fun _ _ => LawfulCommRing.mul_comm _ _), mle_mul_left_fn,
    LawfulCommRing.mul_comm]

/-- The extension of `[x = k]` is `eqAt`. -/
theorem mle_eqInd : ∀ (z : List R) (k : Nat),
    mle z (fun x => if bitsNat x = k then (one : R) else zero) = eqAt z k
  | [], k => by
    show (if bitsNat [] = k then (one : R) else zero) = eqAt [] k
    by_cases h : k = 0
    · subst h; rfl
    · have hb : ¬ bitsNat [] = k := by simp only [bitsNat]; omega
      simp only [eqAt, h, hb, ↓reduceIte]
  | r :: z, k => by
    have ih := mle_eqInd z (k / 2)
    show add (mle z (fun x => if bitsNat (false :: x) = k then (one : R) else zero))
      (mul r (sub (mle z (fun x => if bitsNat (true :: x) = k then (one : R) else zero))
        (mle z (fun x => if bitsNat (false :: x) = k then (one : R) else zero)))) = eqAt (r :: z) k
    by_cases hk : k % 2 = 1
    · have h0 : (fun x => if bitsNat (false :: x) = k then (one : R) else zero) = fun _ => zero := by
        funext x
        have : ¬ bitsNat (false :: x) = k := by simp only [bitsNat, Bool.false_eq_true, ↓reduceIte]; omega
        simp only [this, ↓reduceIte]
      have h1 : (fun x => if bitsNat (true :: x) = k then (one : R) else zero)
          = fun x => if bitsNat x = k / 2 then one else zero := by
        funext x
        exact ite_iff_eq (by simp only [bitsNat, ↓reduceIte]; constructor <;> intro <;> omega) _ _
      rw [h0, h1, ih, ClaimBatch.mle_zero_fn]
      simp only [eqAt, hk, ↓reduceIte]
      field_alg
    · have h0 : (fun x => if bitsNat (false :: x) = k then (one : R) else zero)
          = fun x => if bitsNat x = k / 2 then one else zero := by
        funext x
        exact ite_iff_eq (by simp only [bitsNat, Bool.false_eq_true, ↓reduceIte]; constructor <;> intro <;> omega) _ _
      have h1 : (fun x => if bitsNat (true :: x) = k then (one : R) else zero) = fun _ => zero := by
        funext x
        have : ¬ bitsNat (true :: x) = k := by simp only [bitsNat, ↓reduceIte]; omega
        simp only [this, ↓reduceIte]
      rw [h0, h1, ih, ClaimBatch.mle_zero_fn]
      simp only [eqAt, hk, ↓reduceIte]
      field_alg

theorem prefixW_succ : ∀ (z : List R) (q : Nat), prefixW z (q + 1) = add (prefixW z q) (eqAt z q)
  | [], q => by
    by_cases h : q = 0
    · subst h
      simp only [prefixW, eqAt, Nat.succ_ne_zero, ↓reduceIte]
      field_alg
    · simp only [prefixW, eqAt, Nat.succ_ne_zero, h, ↓reduceIte]
      field_alg
  | z₀ :: z, q => by
    obtain ⟨p, hp⟩ : ∃ p, q = 2 * p ∨ q = 2 * p + 1 := ⟨q / 2, by omega⟩
    rcases hp with rfl | rfl
    · have a1 : ((2 * p + 1) % 2 = 1) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩
      have a2 : (2 * p + 1) / 2 = p := by omega
      have a3 : ((2 * p) % 2 = 1) = False := propext ⟨fun h => by omega, False.elim⟩
      have a4 : (2 * p) / 2 = p := by omega
      simp only [prefixW, eqAt, a1, a2, a3, a4, ↓reduceIte]
      all_goals field_alg
    · have a1 : ((2 * p + 1 + 1) % 2 = 1) = False := propext ⟨fun h => by omega, False.elim⟩
      have a2 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
      have a3 : ((2 * p + 1) % 2 = 1) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩
      have a4 : (2 * p + 1) / 2 = p := by omega
      simp only [prefixW, eqAt, a1, a2, a3, a4, ↓reduceIte]
      rw [prefixW_succ z p]
      field_alg

/-- The extension of `[x < n]` is `prefixW`. -/
theorem mle_lt : ∀ (z : List R) (n : Nat),
    mle z (fun x => if bitsNat x < n then (one : R) else zero) = prefixW z n
  | [], n => by
    show (if bitsNat [] < n then (one : R) else zero) = prefixW [] n
    by_cases h : n = 0
    · subst h; rfl
    · have hb : bitsNat [] < n := by simp only [bitsNat]; omega
      simp only [prefixW, h, hb, ↓reduceIte]
  | r :: z, n => by
    show add (mle z (fun x => if bitsNat (false :: x) < n then (one : R) else zero))
      (mul r (sub (mle z (fun x => if bitsNat (true :: x) < n then (one : R) else zero))
        (mle z (fun x => if bitsNat (false :: x) < n then (one : R) else zero)))) = prefixW (r :: z) n
    have h0 : (fun x => if bitsNat (false :: x) < n then (one : R) else zero)
        = fun x => if bitsNat x < (n + 1) / 2 then one else zero := by
      funext x
      exact ite_iff_eq (by simp only [bitsNat, Bool.false_eq_true, ↓reduceIte]; constructor <;> intro <;> omega) _ _
    have h1 : (fun x => if bitsNat (true :: x) < n then (one : R) else zero)
        = fun x => if bitsNat x < n / 2 then one else zero := by
      funext x
      exact ite_iff_eq (by simp only [bitsNat, ↓reduceIte]; constructor <;> intro <;> omega) _ _
    rw [h0, h1, mle_lt z ((n + 1) / 2), mle_lt z (n / 2)]
    by_cases hn : n % 2 = 1
    · have hq : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hq, prefixW_succ]
      simp only [prefixW, hn, ↓reduceIte]
      field_alg
    · have hq : (n + 1) / 2 = n / 2 := by omega
      rw [hq]
      simp only [prefixW, hn, ↓reduceIte]
      field_alg

/-- The extension of `[x ≥ live]` is `1 - prefix(z, live)`. -/
theorem mle_ge (z : List R) (live : Nat) :
    mle z (fun x => if live ≤ bitsNat x then (one : R) else zero) = sub one (prefixW z live) := by
  rw [mle_congr_len z _ (fun x => sub one (if bitsNat x < live then one else zero)) (fun x _ => by
    by_cases h : bitsNat x < live
    · have : ¬ live ≤ bitsNat x := by omega
      simp only [h, this, ↓reduceIte]; field_alg
    · have : live ≤ bitsNat x := by omega
      simp only [h, this, ↓reduceIte]; field_alg), mle_sub_fn, mle_one_fn, mle_lt]

/-! ## The piece identity -/

theorem mle_ite_const (z : List R) (c : Prop) [Decidable c] (f : List Bool → R) :
    mle z (fun x => if c then f x else zero) = if c then mle z f else zero := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, ClaimBatch.mle_zero_fn]

/-- **One piece's extension.** -/
theorem mle_pieceAt : ∀ (p : Piece) (src : List Bool → R) (z : List R),
    Piece.WF p → z.length = Piece.vars p → mle z (pieceAt src p) = mul (pieceWeight p z) (mle (piecePoint p z) src)
  | [], src, z, _, hz => by
    have : z = [] := List.eq_nil_of_length_eq_zero (by simpa [Piece.vars] using hz)
    subst this
    show src [] = mul one (src [])
    rw [LawfulCommRing.one_mul]
  | (v, .block f s) :: p, src, z, hwf, hz => by
    obtain ⟨hf, hwf⟩ := hwf
    have hzl : z.length = v + Piece.vars p := by simpa [Piece.vars] using hz
    have hza : (z.take v).length = v := by simp [List.length_take]; omega
    have hzr : (z.drop v).length = Piece.vars p := by simp [List.length_drop]; omega
    have ha : ((z.take v).take f).length = f := by simp [List.length_take]; omega
    have hb : ((z.take v).drop f).length = v - f := by simp [List.length_drop]; omega
    conv => lhs; rw [← List.take_append_drop v z]
    rw [mle_append]
    -- Inside the outer extension, `xa` has the axis's `v` coordinates.
    rw [mle_congr_len (z.take v) _ (fun xa => mul (if bitsNat (xa.drop f) = s then one else zero)
        (mul (pieceWeight p (z.drop v)) (mle (piecePoint p (z.drop v)) (fun y => src (xa.take f ++ y)))))
      (fun xa hxa => by
        rw [hza] at hxa
        show mle (z.drop v) (fun xr => pieceAt src ((v, Cover.block f s) :: p) (xa ++ xr)) = _
        have hpc : ∀ xr : List Bool, pieceAt src ((v, Cover.block f s) :: p) (xa ++ xr)
            = if bitsNat (xa.drop f) = s then pieceAt (fun y => src (xa.take f ++ y)) p xr else zero := by
          intro xr
          simp only [pieceAt, List.take_left' hxa, List.drop_left' hxa]
        rw [mle_congr_len (z.drop v) _ _ (fun xr _ => hpc xr), mle_ite_const,
          mle_pieceAt p _ (z.drop v) hwf hzr]
        by_cases hc : bitsNat (xa.drop f) = s
        · simp only [hc, ↓reduceIte]; field_alg
        · simp only [hc, ↓reduceIte]; field_alg)]
    conv => lhs; rw [← List.take_append_drop f (z.take v)]
    rw [mle_append]
    rw [mle_congr_len ((z.take v).take f) _ (fun xf => mul (mul (pieceWeight p (z.drop v))
        (mle (piecePoint p (z.drop v)) (fun y => src (xf ++ y)))) (eqAt ((z.take v).drop f) s))
      (fun xf hxf => by
        rw [ha] at hxf
        rw [mle_congr_len ((z.take v).drop f) _ (fun xs => mul (if bitsNat xs = s then one else zero)
            (mul (pieceWeight p (z.drop v)) (mle (piecePoint p (z.drop v)) (fun y => src (xf ++ y)))))
          (fun xs _ => by simp only [List.drop_left' hxf, List.take_left' hxf]),
          mle_mul_right_fn, mle_eqInd]
        field_alg)]
    show mle ((z.take v).take f) (fun xf => mul (mul (pieceWeight p (z.drop v))
        (mle (piecePoint p (z.drop v)) (fun y => src (xf ++ y)))) (eqAt ((z.take v).drop f) s))
      = mul (mul (eqAt ((z.take v).drop f) s) (pieceWeight p (z.drop v)))
          (mle ((z.take v).take f ++ piecePoint p (z.drop v)) src)
    rw [mle_mul_right_fn, mle_mul_left_fn, ← mle_append]
    field_alg
  | (v, .rep live) :: p, src, z, hwf, hz => by
    have hzl : z.length = v + Piece.vars p := by simpa [Piece.vars] using hz
    have hza : (z.take v).length = v := by simp [List.length_take]; omega
    have hzr : (z.drop v).length = Piece.vars p := by simp [List.length_drop]; omega
    conv => lhs; rw [← List.take_append_drop v z]
    rw [mle_append]
    rw [mle_congr_len (z.take v) _ (fun xa => mul (if live ≤ bitsNat xa then one else zero)
        (mul (pieceWeight p (z.drop v)) (mle (piecePoint p (z.drop v)) src)))
      (fun xa hxa => by
        rw [hza] at hxa
        show mle (z.drop v) (fun xr => pieceAt src ((v, Cover.rep live) :: p) (xa ++ xr)) = _
        have hpc : ∀ xr : List Bool, pieceAt src ((v, Cover.rep live) :: p) (xa ++ xr)
            = if live ≤ bitsNat xa then pieceAt src p xr else zero := by
          intro xr
          simp only [pieceAt, List.take_left' hxa, List.drop_left' hxa]
        rw [mle_congr_len (z.drop v) _ _ (fun xr _ => hpc xr), mle_ite_const, mle_pieceAt p _ (z.drop v) hwf hzr]
        by_cases hc : live ≤ bitsNat xa
        · simp only [hc, ↓reduceIte]; field_alg
        · simp only [hc, ↓reduceIte]; field_alg)]
    rw [mle_mul_right_fn, mle_ge]
    show _ = mul (mul (sub one (prefixW (z.take v) live)) (pieceWeight p (z.drop v))) (mle (piecePoint p (z.drop v)) src)
    field_alg

/-- **The logical table's extension is the linear claim of its pieces.** -/
theorem mle_tiledView (pieces : List (Piece × List Bool)) (W : List Bool → R) (z : List R)
    (hwf : ∀ T ∈ pieces, Piece.WF T.1) (hz : ∀ T ∈ pieces, z.length = Piece.vars T.1) :
    mle z (tiledView pieces W) = termsVal W (tiledTerms pieces z) := by
  induction pieces with
  | nil => exact ClaimBatch.mle_zero_fn z
  | cons T ts ih =>
    have hT : mle z (pieceAt (fun y => W (y ++ T.2)) T.1)
        = mul (pieceWeight T.1 z) (wval (eqPairs (piecePoint T.1 z ++ T.2.map bit)) W) := by
      rw [mle_pieceAt T.1 _ z (hwf T (by simp)) (hz T (by simp)), wval_eqPairs, mle_lift]
    show mle z (fun x => add (pieceAt (fun y => W (y ++ T.2)) T.1 x) (tiledView ts W x)) = _
    rw [ClaimBatch.mle_add_fn, hT, ih (fun T' h => hwf T' (by simp [h])) (fun T' h => hz T' (by simp [h]))]
    rfl

/-- A Boolean coordinate as a field element. -/
def boolR (b : Bool) : R := if b then one else zero

/-- At a point of Boolean coordinates the extension is the table's entry. -/
theorem mle_bools : ∀ (bs : List Bool) (F : List Bool → R), mle (bs.map boolR) F = F bs
  | [], _ => rfl
  | false :: bs, F => by
    show add (mle (bs.map boolR) (fun x => F (false :: x)))
      (mul zero (sub (mle (bs.map boolR) (fun x => F (true :: x))) (mle (bs.map boolR) (fun x => F (false :: x)))))
      = F (false :: bs)
    rw [mle_bools bs, mle_bools bs]
    field_alg
  | true :: bs, F => by
    show add (mle (bs.map boolR) (fun x => F (false :: x)))
      (mul one (sub (mle (bs.map boolR) (fun x => F (true :: x))) (mle (bs.map boolR) (fun x => F (false :: x)))))
      = F (true :: bs)
    rw [mle_bools bs, mle_bools bs]
    field_alg

/-- **A claim on an aligned block of a table is a claim on the table.** The block whose top
coordinates are the bits `sel` (its selector) holds `x ↦ W (x ++ sel)`; its extension at `p` is
`W`'s at `p` followed by `sel`'s bits. `dsig_keccak_gkr::lift_block_point`: a GKR block of a
committed Keccak batch at instance offset `o`, size `2^v`, proves claims on its own
`Input || Output` tables; the opening checks them on the batch's one table at the block's point,
the bits of `o >> v` and the `Input`/`Output` bit appended. -/
theorem mle_block_lift (p : List R) (sel : List Bool) (W : List Bool → R) :
    mle (p ++ sel.map boolR) W = mle p (fun x => W (x ++ sel)) := by
  rw [mle_append]
  congr 1
  funext x
  exact mle_bools sel (fun y => W (x ++ y))

/-- **A claim on the logical table is the linear claim of its pieces on `W`.** -/
theorem tiled_claim_iff (pieces : List (Piece × List Bool)) (W : List Bool → R) (z : List R) (v : R)
    (hwf : ∀ T ∈ pieces, Piece.WF T.1) (hz : ∀ T ∈ pieces, z.length = Piece.vars T.1) :
    Claim.Holds (tiledView pieces W) (z, v) ↔ LinClaim.Holds W (tiledTerms pieces z, v) := by
  show mle z (tiledView pieces W) = v ↔ termsVal W (tiledTerms pieces z) = v
  rw [mle_tiledView pieces W z hwf hz]

end Lawful

/-! ## A satisfiable instance and its teeth

A segment of a 1-bit word by a 2-bit lane axis with 3 live lanes, the fourth the padding
instance. Its covers, as `Layout::tiled` cuts them: the word whole (`block 1 0`); the lanes by
the digits of `3 = 2 + 1` (`block 1 0`, lanes `0, 1`; `block 0 2`, lane `2`) and the copy of lane
`3` (`rep 3`). The pieces of 4, 2 and 2 entries are packed into an 8-entry `W` at offsets `0, 4, 6`:
selectors `[false]`, `[false, true]`, `[true, true]`. -/

def instPieces : List (Piece × List Bool) :=
  [([(1, .block 1 0), (2, .block 1 0)], [false]),
   ([(1, .block 1 0), (2, .block 0 2)], [false, true]),
   ([(1, .block 1 0), (2, .rep 3)], [true, true])]

/-- The committed table: entry `i` holds `10 + i`. -/
def instW : List Bool → Int := fun x => 10 + (bitsNat x : Int)

/-- The logical segment the pieces stand for: lane `l`, bit `b` reads `W` at the piece of `l`. -/
def instLogical : List Bool → Int := fun x =>
  match x with
  | [b, l0, l1] =>
    let lane := bitsNat [l0, l1]
    let bit := if b then 1 else 0
    if lane < 2 then 10 + bit + 2 * (lane : Int) else if lane = 2 then 14 + bit else 16 + bit
  | _ => 0

def instPoint : List Int := [3, -2, 5]

/-- The hypotheses of `mle_tiledView` hold for the instance, and the pieces are the logical
segment (at every one of its 8 positions). -/
theorem instance_wf : (∀ T ∈ instPieces, Piece.WF T.1 ∧ instPoint.length = Piece.vars T.1) ∧
    (List.range 8).all (fun i => decide (tiledView instPieces instW (lsbBits 3 i) = instLogical (lsbBits 3 i))) = true := by
  refine ⟨?_, by decide⟩
  intro T hT
  simp only [instPieces, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl <;> exact ⟨by simp [Piece.WF], rfl⟩

/-- **The identity on the instance**: the logical segment's extension at `instPoint` is the
linear claim of the three pieces on `W`. -/
theorem instance_identity :
    mle instPoint (tiledView instPieces instW) = termsVal instW (tiledTerms instPieces instPoint) :=
  mle_tiledView instPieces instW instPoint (fun T hT => (instance_wf.1 T hT).1) (fun T hT => (instance_wf.1 T hT).2)

/-- **Tooth: a piece read at another selector.** The lane-2 piece read at offset `2` (where the
first piece holds lane 1) instead of its own `4` gives a value that is not the logical
segment's. -/
theorem tooth_misplaced_piece :
    termsVal instW (tiledTerms
        [([(1, .block 1 0), (2, .block 1 0)], [false]),
         ([(1, .block 1 0), (2, .block 0 2)], [true, false]),
         ([(1, .block 1 0), (2, .rep 3)], [true, true])] instPoint)
      ≠ mle instPoint (tiledView instPieces instW) := by
  decide

/-- `pieceWeight` with a copy weighted by `prefix` (the live entries) instead of `1 - prefix`. -/
def pieceWeightPrefix [CommRingOps R] : Piece → List R → R
  | [], _ => one
  | (v, .block f s) :: p, z => mul (eqAt ((z.take v).drop f) s) (pieceWeightPrefix p (z.drop v))
  | (v, .rep live) :: p, z => mul (prefixW (z.take v) live) (pieceWeightPrefix p (z.drop v))

/-- **Tooth: the copy weighted by `prefix`** (the live lanes) instead of `1 - prefix` (the
padding lanes) gives a value that is not the logical segment's. -/
theorem tooth_copy_weight :
    termsVal instW (instPieces.map fun T =>
        (pieceWeightPrefix T.1 instPoint, eqPairs (piecePoint T.1 instPoint ++ T.2.map bit)))
      ≠ mle instPoint (tiledView instPieces instW) := by
  decide

/-! ## A lane of two parts

`Layout::tiled_parts`: a segment whose data is not one product of prefixes is a list of parts,
each its own split of the segment's variables into axes, and its pieces are its parts' pieces.
`mle_tiledView` takes any list of pieces, each with its own axes.

The instance is a lane of 8 words laid out as a region with field rows is: a body of 3 words
(`3 = 2 + 1`: `block 1 0`, words `0, 1`; `block 0 2`, word `2`) and, in the lane's upper half, a
block of 2 slots of 2 words of which a slot's first word holds data. The slot part splits the
lane's 3 variables as (word of a slot, slot, block): covers `block 0 0`, `block 1 0` and
`block 0 1`, the words `4` and `6`. The pieces of 2, 2 and 1 entries sit in the 8-entry `W` at
offsets `0, 2, 4`. Words `3` (the gap), `5` and `7` (the slots' second words) are in no piece. -/

def partsPieces : List (Piece × List Bool) :=
  [([(3, .block 1 0)], [false, false]),
   ([(1, .block 0 0), (1, .block 1 0), (1, .block 0 1)], [true, false]),
   ([(3, .block 0 2)], [false, false, true])]

/-- The lane the parts stand for: the body's three words, each slot's first word, zeros. -/
def partsLogical : List Bool → Int := fun x =>
  match bitsNat x with
  | 0 => 10
  | 1 => 11
  | 2 => 14
  | 4 => 12
  | 6 => 13
  | _ => 0

/-- The hypotheses of `mle_tiledView` hold for the parts' pieces, and they are the lane at each
of its 8 words. -/
theorem parts_instance_wf : (∀ T ∈ partsPieces, Piece.WF T.1 ∧ instPoint.length = Piece.vars T.1) ∧
    (List.range 8).all (fun i => decide (tiledView partsPieces instW (lsbBits 3 i) = partsLogical (lsbBits 3 i))) = true := by
  refine ⟨?_, by decide⟩
  intro T hT
  simp only [partsPieces, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl <;> exact ⟨by simp [Piece.WF], rfl⟩

/-- **The identity on a lane of two parts**: its extension at `instPoint` is the linear claim of
the three pieces on `W`. -/
theorem parts_instance_identity :
    mle instPoint (tiledView partsPieces instW) = termsVal instW (tiledTerms partsPieces instPoint) :=
  mle_tiledView partsPieces instW instPoint (fun T hT => (parts_instance_wf.1 T hT).1)
    (fun T hT => (parts_instance_wf.1 T hT).2)

/-- **A word no part covers reads zero, whatever is committed**: the gap between the body and the
slot block and the slots' second words are zero in the logical lane for every `W`. -/
theorem parts_uncovered_zero (W : List Bool → Int) :
    tiledView partsPieces W (lsbBits 3 3) = 0 ∧ tiledView partsPieces W (lsbBits 3 5) = 0 ∧
      tiledView partsPieces W (lsbBits 3 7) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- **Tooth: the slot part read as the lane's other block.** With the block's cover `block 0 0`
(the half that holds the body) in place of `block 0 1`, the value is not the lane's. -/
theorem tooth_wrong_block :
    termsVal instW (tiledTerms
        [([(3, .block 1 0)], [false, false]),
         ([(1, .block 0 0), (1, .block 1 0), (1, .block 0 0)], [true, false]),
         ([(3, .block 0 2)], [false, false, true])] instPoint)
      ≠ mle instPoint (tiledView partsPieces instW) := by
  decide

/-- The parts with a body that reaches word `4`, the first slot's: one more piece, read from
entry `5` of `W`. -/
def partsMeet : List (Piece × List Bool) := partsPieces ++ [([(3, .block 0 4)], [true, false, true])]

/-- **Tooth: parts that meet.** Word `4` is then in two pieces and reads the sum of two committed
entries (`12` and `15`), so a table whose word `4` is either one is not the view of what is
committed: `Layout::tiled_parts` refuses parts it cannot show disjoint (`LayoutError::Parts`). -/
theorem tooth_parts_meet : tiledView partsMeet instW (lsbBits 3 4) = 27 := by
  decide

end Dsig.Spine.Tiling
