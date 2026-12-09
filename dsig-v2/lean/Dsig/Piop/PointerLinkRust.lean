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
| `entry_eval` | `entryEvalRs` | `linComb` of `t_vals ++ [idx]` with `γ` |
| `row_summand` | `rowSummandRs` | `rowSummandModel` |
| `row_target` | `rowTargetRs` | `rowTargetModel` |

`compress` iterates the set bits of `x` by `trailing_zeros` and clears the lowest one; that visits
the set bits in increasing order, which `compressRs` writes as a fold over `b < 64` that adds
`eq_b[b]` when bit `b` is set. That is the one place where the Lean is not a line-by-line copy.

`row_identity` is the glue: summed against `eq(τ_k, u)` over the rows (what the row sum-check
proves), the model summand minus the model target is
`(A_k - access_k) + λ2 (R_k - rv_k) + λ · (batched mirror defect)`, with `Σ_u eq(τ_k, u) = 1`
moving the `π` terms inside. That is the equation `lambda_separation` and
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

/-- `entry_eval`: `t_vals.zip(gamma).fold(ZERO, |acc, (t, g)| acc ^ (g * t))`, then
`^= gamma[C] * idx` if indexed. -/
def entryEvalRs (eqB : Nat → R) (gamma tVals r : List R) (indexed : Bool) : R :=
  let m := (tVals.zip gamma).foldl (fun acc tg => add acc (mul tg.2 tg.1)) zero
  if indexed then add m (mul (gamma.getD tVals.length zero) (idxEvalRs eqB r)) else m

/-- `row_summand(v)` for one host with `np` ports, `nc` coordinates and `d` chunks:
`v = en[np] ++ coords[np·nc] ++ chunk[np·d] ++ mirror[np·d]`, port-major. -/
def rowSummandRs (np nc d : Nat) (mu alpha gamma : List R) (lam lam2 : R) (v : List R) : R :=
  let en := v.take np
  let coords := (v.drop np).take (np * nc)
  let chunk := (v.drop (np + np * nc)).take (np * d)
  let mirror := v.drop (np + np * nc + np * d)
  let step := fun (st : R × R) (p : Nat) =>
    let prod := (List.range d).foldl (fun acc i => mul acc (chunk.getD (p * d + i) zero)) one
    let val := (((coords.drop (p * nc)).take nc).zip gamma).foldl
      (fun acc xg => add acc (mul xg.2 xg.1)) zero
    let access := add st.1 (mul (mul (mu.getD p zero) (en.getD p zero)) (add prod (mul lam2 val)))
    let oh := (List.range d).foldl (fun acc i => add acc
      (mul (mul (alpha.getD (p * d + i) zero) (chunk.getD (p * d + i) zero))
        (mirror.getD (p * d + i) zero))) st.2
    (access, oh)
  let st := (List.range np).foldl step (zero, zero)
  add st.1 (mul lam st.2)

/-- `row_target`: `access ^ λ2 rv ^ λ Σ_{p,i} α_{p,i} π(r_i)`, `r_i` the slice of chunk `i`. -/
def rowTargetRs (np d : Nat) (widths shifts : Nat → Nat) (alpha : List R) (lam lam2 access rv : R)
    (r : List R) : R :=
  let pis := fun i => mirrorPiRs ((r.drop (shifts i)).take (widths i))
  let oh := (List.range np).foldl (fun acc p => (List.range d).foldl
    (fun acc i => add acc (mul (alpha.getD (p * d + i) zero) (pis i))) acc) zero
  add (add access (mul lam2 rv)) (mul lam oh)

/-- The model summand of one row, from the per-port values. -/
def rowSummandModel (np d : Nat) (mu en V prod : Nat → R) (alpha e e' : Nat → Nat → R)
    (lam lam2 : R) : R :=
  add (sumTo (fun p => mul (mul (mu p) (en p)) (add (prod p) (mul lam2 (V p)))) np)
    (mul lam (sumTo (fun p => sumTo (fun i => mul (mul (alpha p i) (e p i)) (e' p i)) d) np))

/-- The model target. -/
def rowTargetModel (np d : Nat) (alpha : Nat → Nat → R) (pis : Nat → R) (lam lam2 access rv : R) : R :=
  add (add access (mul lam2 rv)) (mul lam (sumTo (fun p => sumTo (fun i => mul (alpha p i) (pis i)) d) np))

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
/-- **`entry_eval` is the compressed entry at `r`**: `Σ_c γ_c t_c (+ γ_C idx)` as a `linComb`. -/
theorem entryEvalRs_eq (eqB : Nat → R) (gamma tVals r : List R) (indexed : Bool)
    (hγ : gamma.length = tVals.length + (if indexed then 1 else 0)) :
    entryEvalRs eqB gamma tVals r indexed
      = linComb zero (tVals ++ (if indexed then [idxEvalRs eqB r] else [])) gamma := by
  unfold entryEvalRs
  cases indexed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hγ ⊢
    exact foldl_zip_lin tVals gamma zero (by omega)
  | true =>
    simp only [↓reduceIte] at hγ ⊢
    rw [foldl_zip_lin tVals gamma zero (by omega), linComb_snoc _ tVals gamma zero (by omega)]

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

omit [LawfulIntegralDomain R] in
theorem slice_coords (v : List R) (np nc p : Nat) (hp : p < np) :
    (((v.drop np).take (np * nc)).drop (p * nc)).take nc = (v.drop (np + p * nc)).take nc := by
  have h : p * nc + nc ≤ np * nc := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nc hp
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

/-- **`row_summand` is the model summand**, with the per-row values read from `v` at the Rust's
offsets: `en_p = v[p]`, the `nc` coordinates of port `p` at `np + p·nc`, chunk `(p, i)` at
`np + np·nc + p·d + i` and its mirror form `np·d` further; `V_p = Σ_c γ_c coord_{p,c}`. -/
theorem rowSummandRs_eq (np nc d : Nat) (mu alpha gamma : List R) (lam lam2 : R) (v : List R)
    (hγ : nc ≤ gamma.length) :
    rowSummandRs np nc d mu alpha gamma lam lam2 v
      = rowSummandModel np d (fun p => mu.getD p zero) (fun p => v.getD p zero)
          (fun p => linComb zero ((v.drop (np + p * nc)).take nc) gamma)
          (fun p => prodTo (fun i => v.getD (np + np * nc + (p * d + i)) zero) d)
          (fun p i => alpha.getD (p * d + i) zero)
          (fun p i => v.getD (np + np * nc + (p * d + i)) zero)
          (fun p i => v.getD (np + np * nc + np * d + (p * d + i)) zero) lam lam2 := by
  let chunk := (v.drop (np + np * nc)).take (np * d)
  let mirror := v.drop (np + np * nc + np * d)
  let coords := (v.drop np).take (np * nc)
  let F : Nat → R := fun p => mul (mul (mu.getD p zero) ((v.take np).getD p zero))
    (add ((List.range d).foldl (fun acc i => mul acc (chunk.getD (p * d + i) zero)) one)
      (mul lam2 (((coords.drop (p * nc)).take nc).zip gamma |>.foldl
        (fun acc xg => add acc (mul xg.2 xg.1)) zero)))
  let G : Nat → R := fun p => sumTo (fun i => mul (mul (alpha.getD (p * d + i) zero)
    (chunk.getD (p * d + i) zero)) (mirror.getD (p * d + i) zero)) d
  unfold rowSummandRs rowSummandModel
  simp only []
  rw [foldl_pair _ F G ?hs np zero zero, zero_add, zero_add]
  case hs => exact fun a b p => Prod.ext rfl (foldl_range_add _ _ _)
  have hpd : ∀ p i, p < np → i < d → p * d + i < np * d := fun p i hp hi => by
    have : p * d + d ≤ np * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d hp
    omega
  congr 1
  · refine sumTo_congr np (fun p hp => ?_)
    show mul (mul (mu.getD p zero) ((v.take np).getD p zero)) (add _ _) = _
    rw [foldl_range_mul, one_mul, getD_take' _ _ _ _ hp, slice_coords v np nc p hp,
      foldl_zip_lin _ _ _ (by simp; omega)]
    rw [prodTo_congr d (fun i hi => by
      show chunk.getD (p * d + i) zero = v.getD (np + np * nc + (p * d + i)) zero
      rw [getD_take' _ _ _ _ (hpd p i hp hi), getD_drop'])]
  · congr 1
    refine sumTo_congr np (fun p hp => sumTo_congr d (fun i hi => ?_))
    show mul (mul _ (chunk.getD (p * d + i) zero)) (mirror.getD (p * d + i) zero) = _
    rw [getD_take' _ _ _ _ (hpd p i hp hi), getD_drop', getD_drop']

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

/-- **The row identity.** Summed against `eq(τ_k, u)` over the rows (the claim of the row
sum-check), the model summand minus the model target is
`(A - access) + λ2 (R - rv) + λ O`, where `A = Σ_u eq(τ_k,u) Σ_p μ_p en_p prod_p` is the true
access share, `R = Σ_u eq(τ_k,u) Σ_p μ_p en_p V_p` the true `rv` share, and
`O = Σ_u eq(τ_k,u) Σ_{p,i} α_{p,i} (e e' - π_i)` the batched mirror defect. -/
theorem row_identity (np d : Nat) (τ : List R) (mu : Nat → R) (en V prod : Nat → Nat → R)
    (alpha : Nat → Nat → R) (e e' : Nat → Nat → Nat → R) (pis : Nat → R)
    (lam lam2 access rv : R) :
    sub (sumTo (fun u => mul (eqTab τ u) (rowSummandModel np d mu (en u) (V u) (prod u) alpha (e u)
        (e' u) lam lam2)) (2 ^ τ.length)) (rowTargetModel np d alpha pis lam lam2 access rv)
      = add (add (sub (sumTo (fun u => mul (eqTab τ u)
              (sumTo (fun p => mul (mul (mu p) (en u p)) (prod u p)) np)) (2 ^ τ.length)) access)
            (mul lam2 (sub (sumTo (fun u => mul (eqTab τ u)
              (sumTo (fun p => mul (mul (mu p) (en u p)) (V u p)) np)) (2 ^ τ.length)) rv)))
          (mul lam (sumTo (fun u => mul (eqTab τ u) (sumTo (fun p => sumTo (fun i =>
            mul (alpha p i) (sub (mul (e u p i) (e' u p i)) (pis i))) d) np)) (2 ^ τ.length))) := by
  let N := 2 ^ τ.length
  let Y : Nat → R := fun u => sumTo (fun p => sumTo (fun i => mul (mul (alpha p i) (e u p i))
    (e' u p i)) d) np
  let Pt : R := sumTo (fun p => sumTo (fun i => mul (alpha p i) (pis i)) d) np
  have hrow : ∀ u, mul (eqTab τ u) (rowSummandModel np d mu (en u) (V u) (prod u) alpha (e u)
      (e' u) lam lam2)
      = add (add (mul (eqTab τ u) (sumTo (fun p => mul (mul (mu p) (en u p)) (prod u p)) np))
          (mul lam2 (mul (eqTab τ u) (sumTo (fun p => mul (mul (mu p) (en u p)) (V u p)) np))))
        (mul lam (mul (eqTab τ u) (Y u))) := fun u => by
    unfold rowSummandModel
    have hs : sumTo (fun p => mul (mul (mu p) (en u p)) (add (prod u p) (mul lam2 (V u p)))) np
        = add (sumTo (fun p => mul (mul (mu p) (en u p)) (prod u p)) np)
          (mul lam2 (sumTo (fun p => mul (mul (mu p) (en u p)) (V u p)) np)) := by
      rw [← pl_sumTo_mul_left, ← pl_sumTo_add]
      exact sumTo_congr np (fun p _ => by rw [left_distrib, mul_left_comm' (mul (mu p) (en u p))])
    rw [hs, left_distrib, left_distrib, mul_left_comm' (eqTab τ u) lam2, mul_left_comm' (eqTab τ u) lam]
  have hO : sumTo (fun u => mul (eqTab τ u) (sumTo (fun p => sumTo (fun i =>
      mul (alpha p i) (sub (mul (e u p i) (e' u p i)) (pis i))) d) np)) N
      = sub (sumTo (fun u => mul (eqTab τ u) (Y u)) N) Pt := by
    have h1 : ∀ u, sumTo (fun p => sumTo (fun i =>
        mul (alpha p i) (sub (mul (e u p i) (e' u p i)) (pis i))) d) np = sub (Y u) Pt := fun u => by
      rw [← pl_sumTo_sub]
      refine sumTo_congr np (fun p _ => ?_)
      rw [← pl_sumTo_sub]
      exact sumTo_congr d (fun i _ => by rw [mul_sub, mul_assoc])
    rw [sumTo_congr N (fun u _ => by rw [h1 u, mul_sub]), pl_sumTo_sub, pl_sumTo_mul_right,
      sumTo_eqTab_one, one_mul]
  rw [sumTo_congr N (fun u _ => hrow u), pl_sumTo_add, pl_sumTo_add, pl_sumTo_mul_left,
    pl_sumTo_mul_left, hO]
  unfold rowTargetModel
  exact gap_identity _ _ _ _ _ _ _ _

variable (h2 : Char2 R)
include h2

/-- **`row_target` is the model target**, `π` of each chunk's slice computed by `mirror_pi`. -/
theorem rowTargetRs_eq (np d : Nat) (widths shifts : Nat → Nat) (alpha : List R)
    (lam lam2 access rv : R) (r : List R) :
    rowTargetRs np d widths shifts alpha lam lam2 access rv r
      = rowTargetModel np d (fun p i => alpha.getD (p * d + i) zero)
          (fun i => piW ((r.drop (shifts i)).take (widths i))) lam lam2 access rv := by
  unfold rowTargetRs rowTargetModel
  simp only []
  congr 2
  have : ∀ acc p, (List.range d).foldl (fun acc i => add acc (mul (alpha.getD (p * d + i) zero)
      (mirrorPiRs ((r.drop (shifts i)).take (widths i))))) acc
      = add acc (sumTo (fun i => mul (alpha.getD (p * d + i) zero)
          (piW ((r.drop (shifts i)).take (widths i)))) d) := fun acc p => by
    rw [foldl_range_add]
    congr 1
    exact sumTo_congr d (fun i _ => by rw [mirrorPiRs_eq h2])
  simp only [this]
  rw [foldl_range_add (fun p => sumTo (fun i => mul (alpha.getD (p * d + i) zero)
    (piW ((r.drop (shifts i)).take (widths i)))) d), zero_add]

end RowForms

end Dsig.Piop.PointerLink
