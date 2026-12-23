/-
# `Dsig.Piop.PointerLinkRust` — the verifier's formulas as the Rust computes them

`crates/dsig-slab/src/pointer_link.rs` computes over `GF(2^320)`, with `^` for addition and
`1 ^ x` for `1 - x`. Each definition below transcribes one Rust function (left folds from `ZERO`
or `ONE`, indices as the Rust slices them) and is proved equal to the model form used in
`PointerLinkMirror` / `PointerLinkBatch` / `PointerLinkSound` when `add one one = zero`.

| Rust | Lean (Rust form) | model |
|---|---|---|
| `compress(eq_b, x)` | `compressRs` | `compress τ_b x = x̃(τ_b)` |
| `mirror_pi(x)` | `mirrorPiRs` | `piW x = Π x_h (1 - x_h)` |
| `entry_eval` (index part) | `idxEvalRs` | `Σ_{b<w} eq(τ_b, b) r_b`, the extension of `j ↦ compress τ_b j` at `r` |
| `entry_eval` | `entryEvalRs` | `Σ_k sel_k t_k (+ γ_C idx)`: one value `t_k` a part |
| `row_summand` (one row: a port of a lane) | `rowSummandRs` | `rowSummandModel` |
| `row_target` | `rowTargetRs` | `rowTargetModel` |

`compress` iterates the set bits of `x` by `trailing_zeros` and clears the lowest one; that visits
the set bits in increasing order, which `compressRs` writes as a fold over `b < 64` that adds
`eq_b[b]` when bit `b` is set. That is the one place where the Lean is not a line-by-line copy.

A *row* of a host is one port of one lane (`PointerLinkRows`): the row sum-check runs over the
port and lane variables together, so `row_summand` and `row_target` are the forms of one port.

`row_identity` is the glue: summed against `eq(τ_k, x)` over the rows (what the row sum-check
proves), the model summand minus the model target is
`(A_k - access_k) + λ2 (R_k - rv_k) + λ · (batched mirror defect)`, with
`Σ_x eq(τ_k, x) [x is a port] = live` moving the `π` terms inside. That is the equation `lambda_separation` and
`batched_onehot_rejects` take apart.
-/
import Dsig.Piop.PointerLinkSound

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

section Folds

variable {R : Type} [LawfulCommRing R]

theorem foldl_range_add (f : Nat → R) (a : R) : ∀ n,
    (List.range n).foldl (fun acc b => add acc (f b)) a = add a (sumTo f n)
  | 0 => (add_zero a).symm
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_add f a n]
    show add (add a (sumTo f n)) (f n) = add a (add (sumTo f n) (f n))
    rw [add_assoc]

theorem foldl_range_mul (f : Nat → R) (a : R) : ∀ n,
    (List.range n).foldl (fun acc b => mul acc (f b)) a = mul a (prodTo f n)
  | 0 => (mul_one a).symm
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_mul f a n]
    show mul (mul a (prodTo f n)) (f n) = mul a (mul (prodTo f n) (f n))
    rw [mul_assoc]

theorem sumTo_eqTab_one (τ : List R) : sumTo (fun u => eqTab τ u) (2 ^ τ.length) = one := by
  have h := sum_eq_mul_eq_mle τ (fun _ => one)
  rw [mle_const] at h
  rw [← h]
  exact sumTo_congr _ (fun _ _ => (mul_one _).symm)

end Folds

section Rust

variable {R : Type} [LawfulIntegralDomain R]

/-- `compress(eq_b, x)`: add `eq_b[b]` for each set bit `b` of the 64-bit word, low bit first. -/
def compressRs (eqB : Nat → R) (x : Nat) : R :=
  (List.range 64).foldl (fun acc b => if x.testBit b then add acc (eqB b) else acc) zero

/-- `mirror_pi(x) = x.fold(ONE, |acc, v| acc * v * (ONE ^ v))`. -/
def mirrorPiRs (x : List R) : R :=
  x.foldl (fun acc v => mul (mul acc v) (add one v)) one

/-- `r.iter().enumerate().fold(ZERO, |acc, (b, x)| acc ^ (eq_b[b] * x))`. -/
def idxEvalAux (eqB : Nat → R) : Nat → R → List R → R
  | _, acc, [] => acc
  | b, acc, x :: xs => idxEvalAux eqB (b + 1) (add acc (mul (eqB b) x)) xs

def idxEvalRs (eqB : Nat → R) (r : List R) : R := idxEvalAux eqB 0 zero r

/-- `entry_eval`: `t_vals.zip(sel).fold(ZERO, |acc, (t, s)| acc ^ (s * t))`, one value and one
selector a part, then `^= gamma[C] * idx` if indexed (`C` columns). -/
def entryEvalRs (eqB : Nat → R) (gamma : List R) (C : Nat) (sels tVals r : List R) (indexed : Bool) : R :=
  let m := (tVals.zip sels).foldl (fun acc ts => add acc (mul ts.2 ts.1)) zero
  if indexed then add m (mul (gamma.getD C zero) (idxEvalRs eqB r)) else m

/-- `row_summand(v)` of one row of a host with `d` chunks:
`v = [en, val] ++ chunk[d] ++ mirror[d]`, `val` the compressed coordinates, `mu` the host's weight. -/
def rowSummandRs (d : Nat) (mu : R) (alpha : List R) (lam lam2 : R) (v : List R) : R :=
  let val := v.getD 1 zero
  let chunk := (v.drop 2).take d
  let mirror := v.drop (2 + d)
  let prod := (List.range d).foldl (fun acc i => mul acc (chunk.getD i zero)) one
  let oh := (List.range d).foldl (fun acc i => add acc
    (mul (mul (alpha.getD i zero) (chunk.getD i zero)) (mirror.getD i zero))) zero
  add (mul (mul mu (v.getD 0 zero)) (add prod (mul lam2 val))) (mul lam oh)

/-- `row_target`: `access ^ λ2 rv ^ λ live Σ_i α_i π(r_i)`, `r_i` the slice of chunk `i` and
`live = Σ_{p < P} eq(τ_port, p)` the weight of the rows that are ports (`eqPi` the `eq` table of
the row point's port variables). -/
def rowTargetRs (P d : Nat) (widths shifts : Nat → Nat) (eqPi : Nat → R) (alpha : List R)
    (lam lam2 access rv : R) (r : List R) : R :=
  let live := (List.range P).foldl (fun acc p => add acc (eqPi p)) zero
  let oh := (List.range d).foldl (fun acc i => add acc
    (mul (alpha.getD i zero) (mirrorPiRs ((r.drop (shifts i)).take (widths i))))) zero
  add (add access (mul lam2 rv)) (mul (mul lam live) oh)

/-- The model summand of one row, from its values. -/
def rowSummandModel (d : Nat) (mu en V prod : R) (alpha e e' : Nat → R) (lam lam2 : R) : R :=
  add (mul (mul mu en) (add prod (mul lam2 V)))
    (mul lam (sumTo (fun i => mul (mul (alpha i) (e i)) (e' i)) d))

/-- The model target; `live` is the weight of the rows that are ports. -/
def rowTargetModel (d : Nat) (alpha pis : Nat → R) (lam lam2 access rv live : R) : R :=
  add (add access (mul lam2 rv)) (mul (mul lam live) (sumTo (fun i => mul (alpha i) (pis i)) d))

theorem foldl_zip_lin (xs gs : List R) (a : R) (h : xs.length ≤ gs.length) :
    (xs.zip gs).foldl (fun acc xg => add acc (mul xg.2 xg.1)) a = linComb a xs gs := by
  induction xs generalizing gs a with
  | nil => cases gs <;> rfl
  | cons x xs ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      show (xs.zip gs).foldl _ (add a (mul g x)) = linComb (add a (mul g x)) xs gs
      exact ih gs _ (by simp at h; omega)

theorem linComb_snoc (y : R) : ∀ (xs gs : List R) (a : R), xs.length + 1 = gs.length →
    linComb a (xs ++ [y]) gs = add (linComb a xs gs) (mul (gs.getD xs.length zero) y)
  | [], [g], a, _ => rfl
  | [], [], _, h => by simp at h
  | [], _ :: _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, g :: gs, a, h => by
    show linComb (add a (mul g x)) (xs ++ [y]) gs = add (linComb (add a (mul g x)) xs gs) _
    rw [linComb_snoc y xs gs _ (by simpa using h)]
    rfl

variable (h2 : Char2 R)
include h2

theorem mirrorPi_foldl (x : List R) (a : R) :
    x.foldl (fun acc v => mul (mul acc v) (add one v)) a = mul a (piW x) := by
  induction x generalizing a with
  | nil => exact (mul_one a).symm
  | cons v x ih =>
    show x.foldl _ (mul (mul a v) (add one v)) = mul a (mul (mul v (sub one v)) (piW x))
    rw [ih, sub_char2 h2, mul_assoc a v, mul_assoc]

/-- **`mirror_pi` is `π_w`.** -/
theorem mirrorPiRs_eq (x : List R) : mirrorPiRs x = piW x := by
  unfold mirrorPiRs
  rw [mirrorPi_foldl h2, one_mul]

omit h2 in
/-- **`compress` is the extension of the bit table at `τ_b`.** -/
theorem compressRs_eq (τb : List R) (hτ : τb.length = 6) (x : Nat) :
    compressRs (eqTab τb) x = compress τb x := by
  unfold compressRs compress
  rw [← sum_eq_mul_eq_mle, hτ]
  have : (List.range 64).foldl (fun acc b => if x.testBit b then add acc (eqTab τb b) else acc) zero
      = (List.range 64).foldl (fun acc b => add acc (mul (eqTab τb b) (wordBits x b))) zero := by
    congr 1
    funext acc b
    unfold wordBits bitVal
    cases x.testBit b
    · show acc = add acc (mul (eqTab τb b) zero)
      rw [LawfulCommRing.mul_zero, add_zero]
    · show add acc (eqTab τb b) = add acc (mul (eqTab τb b) one)
      rw [mul_one]
  rw [this, foldl_range_add, zero_add]

omit h2 in
theorem idxEvalAux_eq (eqB : Nat → R) : ∀ (r : List R) (b : Nat) (acc : R),
    idxEvalAux eqB b acc r = add acc (sumTo (fun i => mul (eqB (b + i)) (r.getD i zero)) r.length)
  | [], _, acc => (add_zero acc).symm
  | x :: xs, b, acc => by
    show idxEvalAux eqB (b + 1) (add acc (mul (eqB b) x)) xs = _
    rw [idxEvalAux_eq eqB xs (b + 1), List.length_cons, sumTo_succ_left', add_assoc]
    congr 2
    exact sumTo_congr _ (fun i _ => by
      show mul (eqB (b + 1 + i)) (xs.getD i zero) = mul (eqB (b + (i + 1))) (xs.getD i zero)
      rw [show b + 1 + i = b + (i + 1) by omega])

omit h2 in
/-- **`entry_eval`'s index part is `idx_τ~(r)`**: the extension at `r` of `j ↦ compress τ_b j`,
the compressed address of entry `j`. -/
theorem idxEvalRs_eq (τb : List R) (hτ : τb.length = 6) (r : List R) (hr : r.length ≤ 64) :
    idxEvalRs (eqTab τb) r = mle (fun j => compress τb j) r := by
  unfold idxEvalRs
  rw [idxEvalAux_eq, zero_add]
  have hc : ∀ j, compress τb j = sumTo (fun b => mul (eqTab τb b) (wordBits j b)) 64 := fun j => by
    unfold compress
    rw [← sum_eq_mul_eq_mle, hτ]
  rw [show (fun j => compress τb j) = fun j => sumTo (fun b => mul (eqTab τb b) (wordBits j b)) 64
    from funext hc, mle_sumTo]
  have hsplit : sumTo (fun b => mle (fun j => mul (eqTab τb b) (wordBits j b)) r) 64
      = sumTo (fun b => mul (eqTab τb b) (r.getD b zero)) 64 := by
    refine sumTo_congr 64 (fun b _ => ?_)
    rw [mle_scale]
    congr 1
    by_cases hb : b < r.length
    · exact mle_testBit r b hb
    · rw [mle_congr (w := fun _ => zero) r (fun j hj => by
        show bitVal (j.testBit b) = zero
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide)
          (by omega)))]
        rfl), mle_const]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  rw [hsplit]
  simp only [Nat.zero_add]
  obtain ⟨c, hc'⟩ : ∃ c, 64 = r.length + c := ⟨64 - r.length, by omega⟩
  rw [hc']
  clear hc' hc hsplit
  induction c with
  | zero => rfl
  | succ c ih =>
    show _ = add (sumTo _ (r.length + c)) (mul (eqTab τb (r.length + c)) (r.getD (r.length + c) zero))
    rw [← ih, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    show _ = add _ (mul _ zero)
    rw [LawfulCommRing.mul_zero, add_zero]

omit h2 in
/-- **`entry_eval` is the compressed entry at `r`**: the parts' values by their selectors as a
`linComb`, and `γ_C idx` for an indexed target. -/
theorem entryEvalRs_eq (eqB : Nat → R) (gamma : List R) (C : Nat) (sels tVals r : List R) (indexed : Bool)
    (hs : tVals.length = sels.length) :
    entryEvalRs eqB gamma C sels tVals r indexed
      = add (linComb zero tVals sels) (if indexed then mul (gamma.getD C zero) (idxEvalRs eqB r) else zero) := by
  unfold entryEvalRs
  simp only [foldl_zip_lin tVals sels zero (by omega)]
  cases indexed
  · exact (add_zero _).symm
  · rfl

omit h2 in
/-- For one part, `entry_eval` is the model's `sel · t + γ_C idx`. -/
theorem entryEvalRs_one (eqB : Nat → R) (gamma : List R) (C : Nat) (sel t : R) (r : List R) :
    entryEvalRs eqB gamma C [sel] [t] r true = add (mul sel t) (mul (gamma.getD C zero) (idxEvalRs eqB r)) := by
  rw [entryEvalRs_eq eqB gamma C [sel] [t] r true rfl]
  show add (add zero (mul sel t)) _ = _
  rw [zero_add]
  rfl

end Rust

section RowForms

theorem getD_take' {α : Type} (l : List α) (n i : Nat) (z : α) (h : i < n) :
    (l.take n).getD i z = l.getD i z := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop' {α : Type} (l : List α) (k i : Nat) (z : α) :
    (l.drop k).getD i z = l.getD (k + i) z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

variable {R : Type} [LawfulIntegralDomain R]

theorem foldl_pair (step : R × R → Nat → R × R) (F G : Nat → R)
    (hstep : ∀ a b p, step (a, b) p = (add a (F p), add b (G p))) : ∀ (n : Nat) (a b : R),
    (List.range n).foldl step (a, b) = (add a (sumTo F n), add b (sumTo G n))
  | 0, a, b => by simp only [List.range_zero, List.foldl_nil]; rw [show sumTo F 0 = zero from rfl,
      show sumTo G 0 = zero from rfl, add_zero, add_zero]
  | n + 1, a, b => by
    rw [List.range_succ, List.foldl_append, foldl_pair step F G hstep n a b]
    simp only [List.foldl_cons, List.foldl_nil, hstep]
    show (add (add a (sumTo F n)) (F n), add (add b (sumTo G n)) (G n))
      = (add a (add (sumTo F n) (F n)), add b (add (sumTo G n) (G n)))
    rw [add_assoc, add_assoc]

/-- **`row_summand` is the model summand**, with the row's values read from `v` at the Rust's
offsets: `en = v[0]`, the compressed coordinates `V = v[1]`, chunk `i` at `2 + i` and its mirror
form `d` further. -/
theorem rowSummandRs_eq (d : Nat) (mu : R) (alpha : List R) (lam lam2 : R) (v : List R) :
    rowSummandRs d mu alpha lam lam2 v
      = rowSummandModel d mu (v.getD 0 zero)
          (v.getD 1 zero)
          (prodTo (fun i => v.getD (2 + i) zero) d)
          (fun i => alpha.getD i zero)
          (fun i => v.getD (2 + i) zero)
          (fun i => v.getD (2 + d + i) zero) lam lam2 := by
  have hc : ∀ i, i < d → ((v.drop (2)).take d).getD i zero = v.getD (2 + i) zero :=
    fun i hi => by rw [getD_take' _ _ _ _ hi, getD_drop']
  have hp : prodTo (fun i => ((v.drop (2)).take d).getD i zero) d
      = prodTo (fun i => v.getD (2 + i) zero) d := prodTo_congr d hc
  have ho : sumTo (fun i => mul (mul (alpha.getD i zero) (((v.drop (2)).take d).getD i zero))
        ((v.drop (2 + d)).getD i zero)) d
      = sumTo (fun i => mul (mul (alpha.getD i zero) (v.getD (2 + i) zero))
        (v.getD (2 + d + i) zero)) d :=
    sumTo_congr d (fun i hi => by rw [hc i hi, getD_drop'])
  unfold rowSummandRs rowSummandModel
  simp only []
  rw [foldl_range_mul, one_mul, foldl_range_add, zero_add, hp, ho]

local instance addAssocR : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance addCommR : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩

theorem mul_left_comm' (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem gap_identity (A Rt W acc rv P lam lam2 : R) :
    sub (add (add A (mul lam2 Rt)) (mul lam W)) (add (add acc (mul lam2 rv)) (mul lam P))
      = add (add (sub A acc) (mul lam2 (sub Rt rv))) (mul lam (sub W P)) := by
  rw [mul_sub, mul_sub]
  simp only [sub_eq_add_neg, neg_add]
  ac_rfl

/-- **The row identity.** `real x` is `1` on a row that is a port and `0` on a row of no port,
and `live = Σ_x eq(τ_k, x) real x`. Summed against `eq(τ_k, x)` over the rows (the claim of the row
sum-check), the model summand minus the model target is `(A - access) + λ2 (R - rv) + λ O`, where
`A = Σ_x eq(τ_k,x) μ en prod` is the true access share, `R = Σ_x eq(τ_k,x) μ en V` the true `rv`
share, and `O = Σ_x eq(τ_k,x) Σ_i α_i (e_i e'_i - real · π_i)` the batched mirror defect: a port's
chunk against `π`, the chunk of a row of no port against zero. -/
theorem row_identity (d : Nat) (τ : List R) (mu : R) (en V prod real : Nat → R)
    (alpha : Nat → R) (e e' : Nat → Nat → R) (pis : Nat → R)
    (lam lam2 access rv live : R)
    (hlive : sumTo (fun x => mul (eqTab τ x) (real x)) (2 ^ τ.length) = live) :
    sub (sumTo (fun x => mul (eqTab τ x) (rowSummandModel d mu (en x) (V x) (prod x) alpha (e x)
        (e' x) lam lam2)) (2 ^ τ.length)) (rowTargetModel d alpha pis lam lam2 access rv live)
      = add (add (sub (sumTo (fun x => mul (eqTab τ x) (mul (mul mu (en x)) (prod x)))
              (2 ^ τ.length)) access)
            (mul lam2 (sub (sumTo (fun x => mul (eqTab τ x) (mul (mul mu (en x)) (V x)))
              (2 ^ τ.length)) rv)))
          (mul lam (sumTo (fun x => mul (eqTab τ x) (sumTo (fun i =>
            mul (alpha i) (sub (mul (e x i) (e' x i)) (mul (real x) (pis i)))) d)) (2 ^ τ.length))) := by
  let N := 2 ^ τ.length
  let Y : Nat → R := fun x => sumTo (fun i => mul (mul (alpha i) (e x i)) (e' x i)) d
  let Pt : R := sumTo (fun i => mul (alpha i) (pis i)) d
  have hrow : ∀ x, mul (eqTab τ x) (rowSummandModel d mu (en x) (V x) (prod x) alpha (e x)
      (e' x) lam lam2)
      = add (add (mul (eqTab τ x) (mul (mul mu (en x)) (prod x)))
          (mul lam2 (mul (eqTab τ x) (mul (mul mu (en x)) (V x)))))
        (mul lam (mul (eqTab τ x) (Y x))) := fun x => by
    unfold rowSummandModel
    rw [left_distrib (mul mu (en x)), mul_left_comm' (mul mu (en x)) lam2, left_distrib,
      left_distrib, mul_left_comm' (eqTab τ x) lam2, mul_left_comm' (eqTab τ x) lam]
  have hO : sumTo (fun x => mul (eqTab τ x) (sumTo (fun i =>
      mul (alpha i) (sub (mul (e x i) (e' x i)) (mul (real x) (pis i)))) d)) N
      = sub (sumTo (fun x => mul (eqTab τ x) (Y x)) N) (mul live Pt) := by
    have h1 : ∀ x, sumTo (fun i =>
        mul (alpha i) (sub (mul (e x i) (e' x i)) (mul (real x) (pis i)))) d
        = sub (Y x) (mul (real x) Pt) := fun x => by
      rw [← pl_sumTo_mul_left, ← pl_sumTo_sub]
      exact sumTo_congr d (fun i _ => by rw [mul_sub, mul_assoc, mul_left_comm' (alpha i) (real x)])
    rw [sumTo_congr N (fun x _ => by rw [h1 x, mul_sub, ← mul_assoc]), pl_sumTo_sub,
      pl_sumTo_mul_right, hlive]
  rw [sumTo_congr N (fun x _ => hrow x), pl_sumTo_add, pl_sumTo_add, pl_sumTo_mul_left,
    pl_sumTo_mul_left, hO]
  unfold rowTargetModel
  rw [mul_assoc lam live]
  exact gap_identity _ _ _ _ _ _ _ _

variable (h2 : Char2 R)
include h2

/-- **`row_target` is the model target**, `π` of each chunk's slice computed by `mirror_pi` and
`live` the sum of the first `P` entries of the port variables' `eq` table. -/
theorem rowTargetRs_eq (P d : Nat) (widths shifts : Nat → Nat) (eqPi : Nat → R) (alpha : List R)
    (lam lam2 access rv : R) (r : List R) :
    rowTargetRs P d widths shifts eqPi alpha lam lam2 access rv r
      = rowTargetModel d (fun i => alpha.getD i zero)
          (fun i => piW ((r.drop (shifts i)).take (widths i))) lam lam2 access rv (sumTo eqPi P) := by
  unfold rowTargetRs rowTargetModel
  simp only []
  rw [foldl_range_add, zero_add, foldl_range_add, zero_add]
  congr 2
  exact sumTo_congr d (fun i _ => by rw [mirrorPiRs_eq h2])

end RowForms

end Dsig.Piop.PointerLink
