/-
# `Dsig.Piop.TwistWideChar2` — the one-hot-digit theorem in the Rust's own formulas

`V.AcceptsRs` is `verify_mode` (`Mode::SOUND`) for any digit widths with every check written as
`crates/dsig-twist/src/protocol.rs` computes it, accumulations as left folds:

* first claim `read · word_evals[0] + write · (word_evals[1] + word_evals[2]) + wide_claim`,
  `wide_claim` the fold over the one-hot columns of `g₁ + g₂ L_A` and then `λ_t · a_b~(r')`;
* `wide_coefficients`: `z · (g₁ + g₂ q + link)` with
  `z = Π_{b ∉ digit} (1 + r_addr[b])` (fold over the bits outside the digit),
  `q = eq_points(rho_i, x) · eq_points(sigma_i, x)` and `link = Σ_t λ_t x[t]` (fold), where
  `x = r_addr[digit]`;
* first final check `eq_points(r', r_cycle) · (rw · val_eval + linear)`, `linear` the fold over
  the one-hot columns of the coefficient times the column's digit evaluation;
* second claim `val_eval + init.eval(r_addr)`, then `claim2 += z_A L_A` per column;
* second final check `product(wa_evals2) · inc_eval2 · lt_points(r2, r_cycle) +
  eq_points(r', r2) · orth`, `orth` the fold of `z_A · A~(rho_i, r2) · A~(sigma_i, r2)`;
* lane final check `lane_weight(lane) · Σ e_i lane_evals[i]`.

`V.ClaimsHoldRs` states the one-bit digit claims as `assemble_claims` emits them (the address bit
column at `y` takes `value + 1 + x`); the one-hot, orthogonality, address bit and lane claims are
unchanged.

The Rust's `linear` loops over the digits, `lin_r[i] ra_evals[i] + lin_w[i] wa_evals[i]`, with
`wide_coefficients` placing each one-hot column's coefficient at its digit and zero elsewhere;
here the same sum runs over the one-hot columns.

Over any field with `1 + 1 = 0` these are equivalent to `Accepts` and `ClaimsHold`
(`acceptsRs_iff`, `claimsHoldRs_iff`), which gives `twist_wide_sound_binExt_rs`.
-/
import Dsig.Piop.TwistWideEndToEnd
import Dsig.Piop.TwistEndToEndChar2
import Dsig.Piop.TwistInterp

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

section Folds

variable {R : Type} [LawfulCommRing R]

theorem foldl_add_range (f : Nat → R) (acc : R) : ∀ n,
    (List.range n).foldl (fun a i => add a (f i)) acc = add acc (sumTo f n)
  | 0 => (add_zero acc).symm
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_add_range f acc n]
    show add (add acc (sumTo f n)) (f n) = add acc (add (sumTo f n) (f n))
    rw [add_assoc]

theorem foldl_mul_filter (p : Nat → Bool) (f : Nat → R) (acc : R) : ∀ n,
    ((List.range n).filter p).foldl (fun a b => mul a (f b)) acc
      = mul acc (prodTo (fun b => if p b then f b else one) n)
  | 0 => (mul_one acc).symm
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.foldl_append, foldl_mul_filter p f acc n]
    show _ = mul acc (mul (prodTo _ n) (if p n then f n else one))
    cases h : p n
    · simp only [List.filter_cons, h, List.filter_nil, List.foldl_nil, Bool.false_eq_true,
        ite_false, mul_one]
    · simp only [List.filter_cons, h, List.filter_nil, List.foldl_cons, List.foldl_nil, ite_true,
        mul_assoc]

/-- `Z_i(r_addr)` as `wide_coefficients` computes it: the fold of `1 + r_addr[b]` over the
address bits outside digit `i`. -/
def zSelRs (cs : List Nat) (i : Nat) (x : List R) : R :=
  ((List.range cs.sum).filter (fun b => !inDig cs i b)).foldl (fun acc b => mul acc (add one (x.getD b zero))) one

/-- `link`: `lambdas.iter().zip(x).fold(ZERO, |acc, (l, xb)| acc + l * xb)`. -/
def linkRs (cs : List Nat) (i : Nat) (x : List R) (lam : Nat → R) : R :=
  (List.range (wd cs i)).foldl (fun acc t => add acc (mul (lam t) ((digPt cs i x).getD t zero))) zero

/-- The coefficient of `wide_coefficients`: `z · (g₁ + g₂ q + link)`. -/
def wideCoefRs (cs : List Nat) (i : Nat) (x rho sigma : List R) (g₁ g₂ : R) (lam : Nat → R) : R :=
  mul (zSelRs cs i x)
    (add (add g₁ (mul g₂ (mul (eqPointsRs rho (digPt cs i x)) (eqPointsRs sigma (digPt cs i x)))))
      (linkRs cs i x lam))

variable (h2 : Char2 R)
include h2

theorem zSelRs_eq (cs : List Nat) (i : Nat) (x : List R) : zSelRs cs i x = zVal cs i x := by
  unfold zSelRs zVal
  rw [foldl_mul_filter, one_mul]
  apply prodTo_congr
  intro b _
  cases h : inDig cs i b
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, sub_char2 h2]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

theorem wideCoefRs_eq (cs : List Nat) (i : Nat) (x rho sigma : List R) (g₁ g₂ : R) (lam : Nat → R) :
    wideCoefRs cs i x rho sigma g₁ g₂ lam = wideCoefW cs i x rho sigma g₁ g₂ lam := by
  unfold wideCoefRs wideCoefW linkRs
  rw [zSelRs_eq h2, eqPointsRs_eq h2, eqPointsRs_eq h2, foldl_add_range, zero_add]
  congr 2
  apply sumTo_congr
  intro t ht
  rw [digPt_getD cs i x t ht]

end Folds

namespace V

section Rust

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : WInst R) (P : WProver R) (node : Nat → R)

/-- `wide_claim`: per one-hot column `claim += g₁ + g₂ lhs`, then `claim += λ_t · bit_t`. -/
def wclaimRs (u : List R) : R :=
  (List.range (nwide I.cs)).foldl (fun acc p =>
    (List.range (wd I.cs (wcol I.cs p).2)).foldl (fun a t => add a (mul (lam I u p t) (lk I P u p t)))
      (add acc (add (g1 I u p) (mul (g2 I u p) (oL I P u p))))) zero

def claim1Rs (u : List R) : R :=
  add (add (mul one (we I P u 0)) (mul (gch I u) (add (we I P u 1) (we I P u 2)))) (wclaimRs I P u)
def run1Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.main (u.take I.a1 ++ pref)) (mainDegW I.cs) [] (claim1Rs I P u)
    (pt1 I u)
/-- `linear`: the fold over the one-hot columns of `wide_coefficients` times the digit
evaluation. -/
def linearRs (u : List R) : R :=
  (List.range (nwide I.cs)).foldl (fun acc p => add acc (mul (wideCoefRs I.cs (wcol I.cs p).2 (xa I u)
    (seg (rho I u) (off I.cs (wcol I.cs p).2) (wd I.cs (wcol I.cs p).2))
    (seg (sigma I u) (off I.cs (wcol I.cs p).2) (wd I.cs (wcol I.cs p).2))
    (g1 I u p) (g2 I u p) (lam I u p)) (evOf I P u p))) zero
def fin1Rs (u : List R) : R :=
  mul (eqPointsRs (rp I u) (yc I u))
    (add (mul (add (mul one (productRs (raE I P u) I.cs.length))
      (mul (gch I u) (productRs (waE I P u) I.cs.length))) (valE I P u)) (linearRs I P u))

/-- `claim2 = val_eval + init.eval(r_addr)`, then `claim2 += z_A · lhs_A`. -/
def claim2Rs (u : List R) : R :=
  (List.range (nwide I.cs)).foldl (fun a p => add a (mul (zch I u p) (oL I P u p)))
    (add (valE I P u) (mleRs I.init (xa I u)))
def run2Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.cycle (u.take I.az ++ pref)) (fun _ => max (I.cs.length + 2) 3) []
    (claim2Rs I P u) (r2 I u)
/-- `orth += z_A · evals[0] · evals[1]`. -/
def orthRs (u : List R) : R :=
  (List.range (nwide I.cs)).foldl (fun a p => add a (mul (mul (zch I u p) (oR I P u p)) (oS I P u p))) zero
def fin2Rs (u : List R) : R :=
  add (mul (mul (productRs (wa2E I P u) I.cs.length) (incE I P u)) (ltPointsRs (r2 I u) (yc I u)))
    (mul (eqPointsRs (rp I u) (r2 I u)) (orthRs I P u))

def run3Rs (u : List R) : Option R :=
  scRunRust node (fun pref => P.lane (u.take I.a4 ++ pref)) (fun _ => 2) [] (claim3 I P u)
    (lp I u)

def fin3Rs (u : List R) : R :=
  mul (laneWeightRs I.lw (lp I u)) (linComb zero (laneE I P u) (es I u))

/-- **The verifier accepts**, every check in the Rust's characteristic-2 form (`interpRust` for
each sum-check round). -/
abbrev AcceptsRs (u : List R) : Prop :=
  run1Rs I P node u = some (fin1Rs I P u) ∧ run2Rs I P node u = some (fin2Rs I P u)
    ∧ run3Rs I P node u = some (fin3Rs I P u)

/-- The digit claim as `assemble_claims` emits it: for a one-bit digit, the address bit column
at `y` takes `value + 1 + x`. -/
def digClaimRs (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R) (v : R) :
    Prop :=
  if wd cs i = 1 then mle (bitCol a (off cs i)) y = add (add v one) (x.getD (off cs i) zero)
  else mle (A i) (digPt cs i x ++ y) = v

/-- **Every output claim holds**, the digit claims as `assemble_claims` emits them. -/
abbrev ClaimsHoldRs (u : List R) : Prop :=
  (∀ i, i < I.cs.length → digClaimRs I.cs I.C.ra I.C.RA i (xa I u) (yc I u) (raE I P u i)
    ∧ digClaimRs I.cs I.C.wa I.C.WA i (xa I u) (yc I u) (waE I P u i))
  ∧ (∀ i, i < I.cs.length → digClaimRs I.cs I.C.wa I.C.WA i (xa I u) (r2 I u) (wa2E I P u i))
  ∧ OrthOk I P u ∧ LinksOk I P u ∧ LanesOk I P u

variable (h2 : Char2 R)
include h2

omit h2 in
theorem wclaimRs_eq (u : List R) : wclaimRs I P u = wclaim I P u := by
  unfold wclaimRs wclaim
  have hstep : (fun acc p => (List.range (wd I.cs (wcol I.cs p).2)).foldl
        (fun a t => add a (mul (lam I u p t) (lk I P u p t)))
        (add acc (add (g1 I u p) (mul (g2 I u p) (oL I P u p)))))
      = fun acc p => add acc (add (add (g1 I u p) (mul (g2 I u p) (oL I P u p)))
          (sumTo (fun t => mul (lam I u p t) (lk I P u p t)) (wd I.cs (wcol I.cs p).2))) := by
    funext acc p
    rw [foldl_add_range, add_assoc]
  rw [hstep, foldl_add_range, zero_add]

theorem run1Rs_eq (hnd : NodesDistinct node (max (I.cs.length + 3) 4)) (u : List R) :
    run1Rs I P node u = run1 I P node u := by
  unfold run1Rs run1 claim1Rs claim1
  rw [scRunRust_eq_scRunNodes node _ (mainDegW I.cs)
    (fun m => nodesDistinct_mono node (by unfold mainDegW; split <;> omega) hnd),
    one_mul, sub_char2 h2, wclaimRs_eq I P]

theorem linearRs_eq (u : List R) : linearRs I P u = linear I P u := by
  unfold linearRs linear
  rw [foldl_add_range, zero_add]
  apply sumTo_congr
  intro p _
  rw [wideCoefRs_eq h2]
  rfl

theorem fin1Rs_eq (u : List R) : fin1Rs I P u = fin1 I P u := by
  unfold fin1Rs fin1
  rw [eqPointsRs_eq h2, productRs_eq, productRs_eq, one_mul, linearRs_eq I P h2]

theorem run2Rs_eq (hnd : NodesDistinct node (max (I.cs.length + 3) 4)) (u : List R) :
    run2Rs I P node u = run2 I P node u := by
  unfold run2Rs run2 claim2Rs claim2
  rw [scRunRust_eq_scRunNodes node _ _
    (fun _ => nodesDistinct_mono node (by omega) hnd),
    foldl_add_range, mleRs_eq h2, sub_char2 h2]

theorem fin2Rs_eq (u : List R) : fin2Rs I P u = fin2 I P u := by
  unfold fin2Rs fin2 orthRs
  rw [ltPointsRs_eq h2, eqPointsRs_eq h2, productRs_eq, foldl_add_range, zero_add]

omit h2 in
theorem run3Rs_eq (hnd : NodesDistinct node (max (I.cs.length + 3) 4)) (u : List R) :
    run3Rs I P node u = run3 I P node u := by
  unfold run3Rs run3
  exact scRunRust_eq_scRunNodes node _ _ (fun _ => nodesDistinct_mono node (by omega) hnd) _ _ _

theorem fin3Rs_eq (u : List R) : fin3Rs I P u = fin3 I P u := by
  unfold fin3Rs fin3
  rw [laneWeightRs_eq h2]

theorem acceptsRs_iff (hnd : NodesDistinct node (max (I.cs.length + 3) 4)) (u : List R) :
    AcceptsRs I P node u ↔ Accepts I P node u := by
  rw [AcceptsRs, Accepts, Chk2, Chk3, Chk5, run1Rs_eq I P node h2 hnd, fin1Rs_eq I P h2,
    run2Rs_eq I P node h2 hnd, fin2Rs_eq I P h2, run3Rs_eq I P node hnd, fin3Rs_eq I P h2]

theorem digClaimRs_iff (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R)
    (v : R) : digClaimRs cs a A i x y v ↔ digClaim cs a A i x y v := by
  unfold digClaimRs digClaim
  by_cases h : wd cs i = 1
  · rw [ite_eq_left h, ite_eq_left h, eqBit_claim_char2 h2]
  · rw [ite_eq_right h, ite_eq_right h]

theorem claimsHoldRs_iff (u : List R) : ClaimsHoldRs I P u ↔ ClaimsHold I P u := by
  simp only [ClaimsHoldRs, ClaimsHold, DigitsOk, Digits2Ok, digClaimRs_iff h2]

end Rust

end V

instance digClaimRs_decidable {R : Type} [LawfulField R] [DecidableEq R] (cs : List Nat)
    (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R) (v : R) :
    Decidable (V.digClaimRs cs a A i x y v) := by
  unfold V.digClaimRs
  split <;> infer_instance

open Dsig.BinField V in
/-- **Soundness of the Twist verifier with one-hot digits over `GF(2^320)`, in the Rust's
formulas.**  Lane weights, `eq_points`, `lt_points`, `lane_weight`, `init.eval`, the batched
claims, `wide_coefficients` and the digit output claims are the ones `verify_mode` and
`assemble_claims` compute. -/
theorem twist_wide_sound_binExt_rs (I : WInst BinExt320) (hd : I.cs.length + 3 ≤ 2 ^ 64)
    (hwide : 0 < nwide I.cs) (hw : ∀ i, i < I.cs.length → 0 < wd I.cs i)
    (h01 : ∀ p, p < nwide I.cs → ∀ m, m < 2 ^ wd I.cs (wcol I.cs p).2 → ∀ j, j < 2 ^ I.τ →
      I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = CommRingOps.zero
        ∨ I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = CommRingOps.one)
    (hra : ∀ j, j < 2 ^ I.τ → I.C.ra j < 2 ^ I.cs.sum) (hwa : ∀ j, j < 2 ^ I.τ → I.C.wa j < 2 ^ I.cs.sum)
    (hlw : I.lw = rustLaneWeights) (P : WProver BinExt320) (hbad : ¬ I.Good) :
    ((tuples BinExt320.elems I.a5).filter
        (fun t => decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t))).length * 2 ^ 320
      ≤ twistErrorNumerator I.cs.sum I.τ I.cs.length (nwide I.cs) I.data.links * (2 ^ 320) ^ I.a5 := by
  have hlen : 0 < I.cs.length := nwide_pos_length I.cs hwide
  have hnd : NodesDistinct binNode (max (I.cs.length + 3) 4) := binNode_distinct _ (by omega)
  have hcongr : ∀ t, decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t)
      = decide (Accepts I P binNode t ∧ ClaimsHold I P t) := fun t =>
    decide_eq_decide.mpr (and_congr (acceptsRs_iff I P binNode binExt_char2 hnd t)
      (claimsHoldRs_iff I P binExt_char2 t))
  rw [List.filter_congr (fun t _ => hcongr t)]
  exact twist_wide_sound_binExt I hd hwide hw h01 hra hwa (by rw [hlw]; rfl) P hbad

end Wide

end Dsig.Piop.Twist
