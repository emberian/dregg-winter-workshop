-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitSound

/-!
# The masks' share of the closing values in closed form

The payment verifier's last check reads the extension of the program's
weights at a table point. Part of that extension is the masks'
(`P3OrdinaryTape.maskMatrix` for S03, `P3ExitTape.exitMaskMatrix` for ExitP):
the extension over the table bits of the three endpoint masks, scaled by
`δ = u₀² + u₀` and joined by powers of `γ`, plus `η` times the rolling blind
of the round masks. Both relations lay the masks out the same way: field `f`
is 192 table bits from word `base + 4 f` (`fieldOf`), fields 0, 1, 2 are the
endpoint masks, round 0 has fields 3 to 7 and round `i ≥ 1` fields
`5 + 3 i` to `7 + 3 i`.

This file evaluates that part the way the verifiers do (the Rust reference is
`mask_terms` in `dreggference-p3/src/p3_native_wire.rs`): a weight per field
times the field's extension.

* `maskW n u γ η f` is the weight of field `f` for `n` rounds: `δ γ^f` for
  `f < 3`; for round `i`'s fields, `suffix u η i = η Π_{i' > i} u_{i'}` on the
  constant field and that times `u_i + u_i^(k+1)` on the field of
  coefficient `k ≥ 1`.
* `fieldAt basis base V S f = Σ_{k < 192} basis k · tab V (k % 64) ·
  tab S (base + 4 f + k / 64)` is the extension of field `f` at a table point
  with bit coordinates `V` and word coordinates `S`.
* `maskClosed = Σ_{f < 5 + 3 n} maskW f · fieldAt f`.

The steps: `blind_split` (the rolling blind is its start times every
coordinate plus `blindSum`), `expand_eval` (a packet with claim zero at `t` is
`c₀ + Σ_k h_k (t + t^(k+2))`), `weight_closed` (the weight of one table bit as
the field-weighted sum), `mle_fieldOf` (a field's extension). The results:

* `maskMatrix_closed`: `maskMatrix` at a 22-coordinate table point is
  `maskClosed` with 22 rounds and `base = 65024`;
* `exitMaskMatrix_closed`: `exitMaskMatrix` at a 20-coordinate table point is
  `maskClosed` with 20 rounds and `base = 15872`.

Both hold for every basis, gate point, table point and pair of challenges, in
every integral domain of characteristic two, with no hypothesis about the
graph.
-/
namespace Dreggference.Evm.P3MaskClosed
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear Dreggference.Evm.P3OrdinaryTape

variable {R : Type} [LawfulIntegralDomain R]

/-! ## The rolling blind -/

/-- The product of a list of coordinates. -/
def mulAll (ts : List R) : R := ts.foldr mul one

/-- The rolling blind started at zero: each round's packet evaluated at its
coordinate, times the coordinates after it. -/
def blindSum (p : Nat → Packet R) : Nat → List R → R
  | _, [] => zero
  | i, t :: ts => add (mul ((expand (p i) zero).eval t) (mulAll ts)) (blindSum p (i + 1) ts)

theorem blind_split (p : Nat → Packet R) : ∀ (i : Nat) (s : R) (ts : List R),
    blind p i s ts = add (mul s (mulAll ts)) (blindSum p i ts)
  | _, s, [] => by
    show s = add (mul s one) zero
    rw [LawfulCommRing.mul_one, add_zero]
  | i, s, t :: ts => by
    show blind p (i + 1) (add (mul s t) ((expand (p i) zero).eval t)) ts =
      add (mul s (mul t (mulAll ts)))
        (add (mul ((expand (p i) zero).eval t) (mulAll ts)) (blindSum p (i + 1) ts))
    rw [blind_split p (i + 1), right_distrib, mul_assoc, add_assoc]

theorem blindSum_sumTo (p : Nat → Packet R) : ∀ (i : Nat) (ts : List R),
    blindSum p i ts = sumTo (fun m =>
      mul ((expand (p (i + m)) zero).eval (ts.getD m zero)) (mulAll (ts.drop (m + 1)))) ts.length
  | _, [] => rfl
  | i, t :: ts => by
    rw [List.length_cons, sumTo_succ_left]
    show add _ (blindSum p (i + 1) ts) = _
    rw [blindSum_sumTo p (i + 1) ts]
    congr 1
    apply sumTo_congr
    intro m _
    rw [show i + (m + 1) = i + 1 + m by omega]
    rfl

/-! ## A packet with claim zero -/

/-- `Σ_k h_k (t + t^(k + m))` over the higher coefficients `h_k`. -/
def hiSum : List R → R → Nat → R
  | [], _, _ => zero
  | h :: hs, t, m => add (mul (add t (ringPow t m)) h) (hiSum hs t (m + 1))

theorem evalCoeffs_one : ∀ hs : List R, UniPoly.evalCoeffs hs one = total hs
  | [] => rfl
  | h :: hs => by
    show add h (mul one (UniPoly.evalCoeffs hs one)) = add h (total hs)
    rw [LawfulCommRing.one_mul, evalCoeffs_one hs]

theorem hiSum_eq (t : R) : ∀ (hs : List R) (m : Nat),
    add (mul t (total hs)) (mul (ringPow t m) (UniPoly.evalCoeffs hs t)) = hiSum hs t m
  | [], _ => by
    show add (mul t zero) (mul _ zero) = zero
    rw [mul_zero, mul_zero, add_zero]
  | h :: hs, m => by
    show add (mul t (add h (total hs))) (mul (ringPow t m) (add h (mul t (UniPoly.evalCoeffs hs t)))) =
      add (mul (add t (ringPow t m)) h) (hiSum hs t (m + 1))
    rw [← show add (mul t (total hs)) (mul (mul t (ringPow t m)) (UniPoly.evalCoeffs hs t)) =
      hiSum hs t (m + 1) from hiSum_eq t hs (m + 1)]
    rw [left_distrib, left_distrib, right_distrib, ← mul_assoc (ringPow t m) t,
      mul_comm (ringPow t m) t]
    ac_rfl

/-- **A packet with claim zero at `t`** is `c₀ + Σ_k h_k (t + t^(k+2))`. -/
theorem expand_eval (c0 : R) (hs : List R) (t : R) :
    (expand ⟨c0, hs⟩ zero).eval t = add c0 (hiSum hs t 2) := by
  rw [← hiSum_eq t hs 2, ← evalCoeffs_one hs]
  show add c0 (mul t (add (add zero (UniPoly.evalCoeffs hs one)) (mul t (UniPoly.evalCoeffs hs t)))) =
    add c0 (add (mul t (UniPoly.evalCoeffs hs one)) (mul (mul t (mul t one)) (UniPoly.evalCoeffs hs t)))
  rw [zero_add, left_distrib, LawfulCommRing.mul_one, mul_assoc]

/-! ## The weights of the mask fields -/

/-- The weight of coefficient `k` of a round packet at coordinate `x`: one
for the constant, `x + x^(k+1)` for a higher one. -/
def coefW (x : R) (k : Nat) : R := if k = 0 then one else add x (ringPow x (k + 1))

/-- `e` times the coordinates after round `i`. -/
def suffix (u : List R) (e : R) (i : Nat) : R := mul e (mulAll (u.drop (i + 1)))

/-- **The weight of mask field `f`** with `n` rounds at gate point `u` and
challenges `g`, `e` (`weights[f]` of the Rust `mask_terms`): `δ g^f` for the
endpoint fields, `δ = u₀² + u₀`; for round `i`'s fields (3 to 7 for round 0,
`5 + 3 i` to `7 + 3 i` after) `suffix u e i` times the coefficient's weight. -/
def maskW (n : Nat) (u : List R) (g e : R) (f : Nat) : R :=
  if f < 3 then mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (ringPow g f)
  else if f < 8 then mul (suffix u e 0) (coefW (u.getD 0 zero) (f - 3))
  else if f < 5 + 3 * n then
    mul (suffix u e ((f - 5) / 3)) (coefW (u.getD ((f - 5) / 3) zero) ((f - 5) % 3))
  else zero

theorem maskW_lo (n : Nat) (u : List R) (g e : R) (f : Nat) (hf : f < 3) :
    maskW n u g e f = mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (ringPow g f) := by
  unfold maskW
  rw [ite_eq_left hf]

theorem maskW_first (n : Nat) (u : List R) (g e : R) (f : Nat) (h3 : 3 ≤ f) (h8 : f < 8) :
    maskW n u g e f = mul (suffix u e 0) (coefW (u.getD 0 zero) (f - 3)) := by
  unfold maskW
  rw [ite_eq_right (by omega), ite_eq_left h8]

theorem maskW_round (n : Nat) (u : List R) (g e : R) (i lo : Nat) (hlo : lo < 3) (hi : i + 1 < n) :
    maskW n u g e (8 + (lo + 3 * i)) = mul (suffix u e (i + 1)) (coefW (u.getD (i + 1) zero) lo) := by
  unfold maskW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (8 + (lo + 3 * i) - 5) / 3 = i + 1 by omega, show (8 + (lo + 3 * i) - 5) % 3 = lo by omega]

/-- **The weight of one table bit**, for field values `F` and round packets
`p` laid out as the masks are, is the field-weighted sum of the field
values. -/
theorem weight_closed (n : Nat) (hn : 1 ≤ n) (u : List R) (hu : u.length = n) (g e : R)
    (F : Nat → R) (p : Nat → Packet R) (hp0 : p 0 = ⟨F 3, [F 4, F 5, F 6, F 7]⟩)
    (hp : ∀ i, 1 ≤ i → i < n → p i = ⟨F (5 + 3 * i), [F (6 + 3 * i), F (7 + 3 * i)]⟩) :
    add (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (F 0))
        (mul g (add (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (F 1))
          (mul g (mul (add (mul (u.headD zero) (u.headD zero)) (u.headD zero)) (F 2))))))
      (mul e (blind p 0 zero u)) =
    sumTo (fun f => mul (maskW n u g e f) (F f)) (5 + 3 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 5 + 3 * (m + 1) = 8 + 3 * m by omega, sumTo_add_len _ 8, sumTo_mul_split _ 3,
    blind_split, zero_mul, zero_add, blindSum_sumTo, hu, sumTo_succ_left _ m, left_distrib e,
    ← add_assoc _ (mul e _) (mul e _)]
  congr 1
  · rw [Nat.add_zero, hp0, expand_eval]
    simp only [sumTo]
    rw [maskW_lo _ _ _ _ 0 (by decide), maskW_lo _ _ _ _ 1 (by decide), maskW_lo _ _ _ _ 2 (by decide),
      maskW_first _ _ _ _ 3 (by decide) (by decide), maskW_first _ _ _ _ 4 (by decide) (by decide),
      maskW_first _ _ _ _ 5 (by decide) (by decide), maskW_first _ _ _ _ 6 (by decide) (by decide),
      maskW_first _ _ _ _ 7 (by decide) (by decide)]
    simp only [coefW, suffix, hiSum, ringPow, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
    simp only [left_distrib, right_distrib, LawfulCommRing.mul_one, zero_add, add_zero]
    ac_rfl
  · rw [← sumTo_mul_left]
    apply sumTo_congr
    intro i hi
    rw [Nat.zero_add, hp (i + 1) (by omega) (by omega), expand_eval]
    show _ = add (add (add zero (mul (maskW (m + 1) u g e (8 + (0 + 3 * i))) (F (8 + (0 + 3 * i)))))
      (mul (maskW (m + 1) u g e (8 + (1 + 3 * i))) (F (8 + (1 + 3 * i)))))
      (mul (maskW (m + 1) u g e (8 + (2 + 3 * i))) (F (8 + (2 + 3 * i))))
    rw [maskW_round _ _ _ _ i 0 (by decide) (by omega), maskW_round _ _ _ _ i 1 (by decide) (by omega),
      maskW_round _ _ _ _ i 2 (by decide) (by omega),
      show 8 + (0 + 3 * i) = 5 + 3 * (i + 1) by omega, show 8 + (1 + 3 * i) = 6 + 3 * (i + 1) by omega,
      show 8 + (2 + 3 * i) = 7 + 3 * (i + 1) by omega]
    simp only [coefW, suffix, hiSum, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    simp only [left_distrib, right_distrib, LawfulCommRing.mul_one, zero_add, add_zero]
    ac_rfl

/-! ## The mask fields over the table bits -/

/-- Mask field `f` of a table with masks at word `base`: 192 table bits from
word `base + 4 f`, weighted by the basis (`P3S03Program.maskField`,
`P3ExitProgram.maskField`). -/
def fieldOf (base : Nat) (basis : Nat → R) (f : Nat) (t : Nat → R) : R :=
  ((List.range 192).map fun k => mul (basis k) (t (64 * (base + 4 * f + k / 64) + k % 64))).foldr add zero

/-- **The extension of mask field `f`** at a table point with bit
coordinates `V` and word coordinates `S`: limb `k / 64` of the field is word
`base + 4 f + k / 64`, bit `k % 64` of it. -/
def fieldAt (basis : Nat → R) (base : Nat) (V S : List R) (f : Nat) : R :=
  sumTo (fun k => mul (basis k) (mul (tab V (k % 64)) (tab S (base + 4 * f + k / 64)))) 192

theorem mle_fieldOf (two : ∀ x : R, add x x = zero) (basis : Nat → R) (base f : Nat) (V S : List R)
    (hV : V.length = 6) (hf : base + 4 * f + 3 ≤ 2 ^ S.length) :
    mle (fun j => fieldOf base basis f (unit j)) (V ++ S) = fieldAt basis base V S f := by
  show mle (fun j => total ((List.range 192).map fun k =>
    mul (basis k) (unit j (64 * (base + 4 * f + k / 64) + k % 64)))) (V ++ S) = _
  rw [mle_total (List.range 192) (fun k j => mul (basis k) (unit j (64 * (base + 4 * f + k / 64) + k % 64))),
    total_range]
  apply sumTo_congr
  intro k hk
  have hlt : 64 * (base + 4 * f + k / 64) + k % 64 < 2 ^ (V ++ S).length := by
    rw [List.length_append, hV, Nat.pow_add, show (2 : Nat) ^ 6 = 64 from rfl]
    omega
  rw [mle_scale, mle_unit _ _ hlt, ← tab_eq two, tab_append, hV,
    show (64 * (base + 4 * f + k / 64) + k % 64) % 2 ^ 6 = k % 64 by omega,
    show (64 * (base + 4 * f + k / 64) + k % 64) / 2 ^ 6 = base + 4 * f + k / 64 by omega]

/-! ## The masks' part -/

/-- The weight of table bit `j` in the masks of a system whose endpoint masks
are fields 0, 1, 2 of `field` and whose round masks are `masks`; `maskWeight`
and `exitMaskWeight` are instances. -/
def maskWeightOf (field : Nat → (Nat → R) → R) (masks : Nat → Mask R) (u : List R) (g e : R)
    (j : Nat) : R :=
  let l := add (mul (u.headD zero) (u.headD zero)) (u.headD zero)
  add (add (mul l (field 0 (unit j)))
      (mul g (add (mul l (field 1 (unit j))) (mul g (mul l (field 2 (unit j)))))))
    (mul e (blind (fun i => (masks i).packet (unit j)) 0 zero u))

/-- **The masks' part in closed form**: `Σ_{f < 5 + 3 n} maskW f · fieldAt f`. -/
def maskClosed (basis : Nat → R) (base n : Nat) (u : List R) (g e : R) (V S : List R) : R :=
  sumTo (fun f => mul (maskW n u g e f) (fieldAt basis base V S f)) (5 + 3 * n)

/-- **The extension of the mask weights** of `n ≥ 1` rounds laid out from
word `base` is `maskClosed`, at a table point whose word coordinates reach
past the last field. -/
theorem mle_maskWeightOf (two : ∀ x : R, add x x = zero) (basis : Nat → R) (base n : Nat)
    (hn : 1 ≤ n) (masks : Nat → Mask R)
    (h0 : masks 0 = (fieldOf base basis 3,
      [fieldOf base basis 4, fieldOf base basis 5, fieldOf base basis 6, fieldOf base basis 7]))
    (hm : ∀ i, 1 ≤ i → i < n → masks i = (fieldOf base basis (5 + 3 * i),
      [fieldOf base basis (6 + 3 * i), fieldOf base basis (7 + 3 * i)]))
    (u : List R) (hu : u.length = n) (g e : R) (V S : List R) (hV : V.length = 6)
    (hS : base + 4 * (5 + 3 * n) ≤ 2 ^ S.length) :
    mle (maskWeightOf (fieldOf base basis) masks u g e) (V ++ S) = maskClosed basis base n u g e V S := by
  have pt : maskWeightOf (fieldOf base basis) masks u g e =
      fun j => sumTo (fun f => mul (maskW n u g e f) (fieldOf base basis f (unit j))) (5 + 3 * n) := by
    funext j
    exact weight_closed n hn u hu g e (fun f => fieldOf base basis f (unit j))
      (fun i => (masks i).packet (unit j))
      (by show (masks 0).packet (unit j) = _; rw [h0]; rfl)
      (fun i h1 h2 => by show (masks i).packet (unit j) = _; rw [hm i h1 h2]; rfl)
  rw [pt, mle_sumTo (fun f j => mul (maskW n u g e f) (fieldOf base basis f (unit j)))]
  apply sumTo_congr
  intro f hf
  rw [mle_scale, mle_fieldOf two basis base f V S hV (by omega)]

/-! ## S03 and ExitP -/

/-- **The S03 masks' part in closed form.** For every basis, gate point `u`
(22 coordinates), table point `w` (22 coordinates: six bit coordinates, then
16 word coordinates) and challenges `g`, `e`, `maskMatrix` is `maskClosed`
with 22 rounds and the masks at word `P3S03Program.maskAt = 65024`. -/
theorem maskMatrix_closed (two : ∀ x : R, add x x = zero) (basis : Nat → R) (u w : List R) (g e : R)
    (hu : u.length = 22) (hw : w.length = 22) :
    maskMatrix basis u g e w = maskClosed basis P3S03Program.maskAt 22 u g e (w.take 6) (w.drop 6) := by
  have h := mle_maskWeightOf two basis P3S03Program.maskAt 22 (by decide) (P3S03Program.roundMask basis)
    rfl (fun i h1 h2 => by
      unfold P3S03Program.roundMask
      rw [ite_eq_right (by omega), ite_eq_left h2]
      rfl)
    u hu g e (w.take 6) (w.drop 6) (by simp [hw])
    (by rw [List.length_drop, hw]; decide)
  rw [List.take_append_drop] at h
  exact h

/-- **The ExitP masks' part in closed form.** For every basis, gate point `u`
(20 coordinates), table point `v` (20 coordinates: six bit coordinates, then
14 word coordinates) and challenges `g`, `e`, `exitMaskMatrix` is
`maskClosed` with 20 rounds and the masks at word
`P3ExitGraph.maskAt = 15872`. -/
theorem exitMaskMatrix_closed (two : ∀ x : R, add x x = zero) (basis : Nat → R) (u v : List R)
    (g e : R) (hu : u.length = 20) (hv : v.length = 20) :
    P3ExitTape.exitMaskMatrix basis u g e v =
      maskClosed basis P3ExitGraph.maskAt 20 u g e (v.take 6) (v.drop 6) := by
  have h := mle_maskWeightOf two basis P3ExitGraph.maskAt 20 (by decide) (P3ExitProgram.roundMask basis)
    rfl (fun i h1 h2 => by
      unfold P3ExitProgram.roundMask
      rw [ite_eq_right (by omega), ite_eq_left h2]
      rfl)
    u hu g e (v.take 6) (v.drop 6) (by simp [hv])
    (by rw [List.length_drop, hv]; decide)
  rw [List.take_append_drop] at h
  exact h

end Dreggference.Evm.P3MaskClosed

open Dreggference.Evm.P3MaskClosed in
#assert_std_axioms blind_split expand_eval weight_closed mle_fieldOf mle_maskWeightOf maskMatrix_closed
  exitMaskMatrix_closed
