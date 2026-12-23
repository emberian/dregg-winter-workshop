-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.ChoreoTranscriptRowLink
import Dsig.Spine.ChoreoTranscriptRbr

/-!
# `Dsig.Spine.ChoreoTranscriptRowCoins` — the pointer link's row coins, in both orders

`PointerLinkCo` draws `λ, λ2` after the host's shares; before 2026-12-09 it drew them with the
coefficients of `bind`, before `rv`. `Dsig.Piop.PointerLinkSound` proves what each order gives
(`lambda_separation`, `rust_order_attack`). Here the two orders are two choreographies of
`Dsig.Spine.ChoreoTranscript`, and those theorems are statements about their prover endpoints.

**The head of the row exchange** (`rowHead`: the shares, then `λ, λ2`), with the model's tables.
`rowHeadAccepts`: the shares pass the shares check and the claim the row sum-check starts from,
`row_target`, is the sum of the row terms over the cube (`Dsig.Piop.PointerLink.One.rowT'`).
`rowHeadTree` is a round-by-round state function for it of total error `2`: the state after the
coins is the row gap `rowGap … [λ, λ2] = 0`, live on at most `2 |S|` of the `|S|^2` pairs by
`lambda_separation`, and a dead state does not accept by `rowSum_gap`. `rowHead_count`: when the
index side's `access`, `rv` or the mirror sum are not the row side's true values, every prover's
shares leave a true row claim on at most `2 / |S|` of the coins.

**The two orders** of the exchange around the row coins, its two sum-checks left out as in
`PointerLinkSound` section 1: the prover's `rv`, the index point `r`, the prover's `access`, the
coins `λ, λ2`, and the row equation `access + λ2 rv + λ oh = access~(r) + λ2 R + λ oh` (`rowEq`).

* `coinsLast` (`rv`, `r`, `access`, then `λ, λ2`): its prover endpoint has type
  `R × (Vec R w → R × (Vec R 2 → _))`. `coinsLast_count`: whatever the prover endpoint, the runs on
  which the row equation holds while `(access, rv)` is not `(access~(r), R)` are at most `2 / |S|`
  of all (`coinsLastTree`, from `lambda_separation`).
* `coinsFirst` (`λ, λ2`, then `rv`, `r`, `access`): its prover endpoint has type
  `Vec R 2 → R × (Vec R w → R × _)`, so `rv` and `access` may be functions of `λ2`.
  `coinsFirst_attack`: the prover of `rust_order_attack` (`attackRv`, `attackDelta`) is accepted
  on every coin supply with `1 + λ2 S ≠ 0`; `attackRv_ne`: its `rv` is not the true one when the
  lookup is false; `attack_index_consistent`: its `rv` and `access` are the sum and the
  extension at `r` of one table, so an index sum-check run on that table passes too.

The same four moves and the same check, in two orders: the language's statement about order is
`Dsig.Spine.Choreo.msg_eq_strat` (a message is a function of the coins bound above it), and which
order is sound is the content of the two theorems above.
-/

namespace Dsig.Spine.Choreo.RowLink

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink Dsig.Piop.PointerLink.One

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- Two coins are the two elements the row equation reads. -/
theorem vec2_val (v : Vec R 2) : v.val = [v.val.getD 0 zero, v.val.getD 1 zero] := by
  obtain ⟨l, hl⟩ := v
  match l, hl with
  | [a, b], _ => rfl

theorem filter_false_nil {α : Type} : ∀ l : List α, l.filter (fun _ => false) = []
  | [] => rfl
  | _ :: l => filter_false_nil l

/-! ## 1. The head of the row exchange, round by round -/

/-- The shares, then `λ, λ2`: the first two moves of `rowSpec`. -/
def rowHead : Spec := [Move.send (.pair .one .one), Move.coins 2]

/-- The context of the row exchange from the coins of `bind`, the index point and the index side's
values. -/
def mkCtx (L : Shape) (τ : List R) (μ : R) (α r : List R) (acc rv : R) : RowCtx R where
  α := fun i => α.getD i zero
  pis := fun i => piW (sl L r i)
  live := sumTo (eqTab (τ.take L.pv)) L.P
  μ := μ
  τ := τ
  acc := acc
  rv := rv

/-- The model's context is this one at the model's coins. -/
theorem ctxOf_eq (L : Shape) (P : Prover R) (u : List R) :
    ctxOf L P u = mkCtx L (V.τ L u) (V.μ L u) (V.α L u) (V.rI L u) (V.acc L P u) (V.rvM L P u) :=
  rfl

/-- **The head leaves a true row claim**: the shares pass the shares check, and `row_target` of the
shares and the coins is the sum of the true row terms over the cube. -/
def rowHeadAccepts (L : Shape) (T : Tables) (τb γ τ : List R) (μ : R) (α r : List R) (acc rv : R)
    (t : Transcript R rowHead) : Bool :=
  sharesOk (mkCtx L τ μ α r acc rv) t.1 &&
    decide (cubeSum (rowT' L T τb γ τ μ α r (t.2.1.val.getD 0 zero) (t.2.1.val.getD 1 zero)) L.n
      = rowTarget L (mkCtx L τ μ α r acc rv) t.1 t.2.1)

/-- The coin move of the head: the pairs `(λ, λ2)` with a zero row gap are at most `2 |S|`. -/
theorem rowHead_flip (S : List R) (hS : S.Nodup) (A Rt O acc rv : R)
    (hbad : acc ≠ A ∨ rv ≠ Rt ∨ O ≠ zero) (b : Bool) :
    ((vecs S 2).filter fun lam => b && decide (rowGap A Rt O acc rv lam.val = zero)).length
        * S.length ≤ 2 * S.length ^ 2 := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (lambda_separation S hS A Rt O acc rv hbad)
  rw [← length_filter_vecs S 2 fun l => decide (rowGap A Rt O acc rv l = zero)]
  exact length_filter_mono _ _ _ fun lam _ h => (Bool.and_eq_true_iff.mp h).2

/-- The end of the head: a nonzero row gap is a false row claim (`rowSum_gap`). -/
theorem rowHead_full (L : Shape) (T : Tables) (hv : L.Valid) (τb γ τ : List R)
    (hτ : τ.length = L.n) (μ : R) (α r : List R) (acc rv : R) (sh : R × R) (lam : Vec R 2)
    (h : (sharesOk (mkCtx L τ μ α r acc rv) sh &&
      decide (rowGap (Aof L T τ μ r) (Rof L T τb γ τ μ) (Oof L T τ α r) acc rv lam.val = zero))
        = false) :
    (sharesOk (mkCtx L τ μ α r acc rv) sh &&
      decide (cubeSum (rowT' L T τb γ τ μ α r (lam.val.getD 0 zero) (lam.val.getD 1 zero)) L.n
        = rowTarget L (mkCtx L τ μ α r acc rv) sh lam)) = false := by
  cases hs : sharesOk (mkCtx L τ μ α r acc rv) sh with
  | false => rfl
  | true =>
    rw [hs, Bool.true_and] at h
    have hsh : sh.1 = acc ∧ sh.2 = rv := of_decide_eq_true hs
    have hg : rowGap (Aof L T τ μ r) (Rof L T τb γ τ μ) (Oof L T τ α r) acc rv lam.val ≠ zero :=
      of_decide_eq_false h
    have ht : rowTarget L (mkCtx L τ μ α r acc rv) sh lam
        = rowTargetModel L.d (fun i => α.getD i zero) (fun i => piW (sl L r i))
          (lam.val.getD 0 zero) (lam.val.getD 1 zero) acc rv (sumTo (eqTab (τ.take L.pv)) L.P) := by
      unfold rowTarget
      rw [hsh.1, hsh.2]
      try rfl
    have hgap := rowSum_gap L T hv τb γ τ hτ μ α r (lam.val.getD 0 zero) (lam.val.getD 1 zero) acc rv
    rw [Bool.true_and]
    apply decide_eq_false
    intro he
    apply hg
    rw [vec2_val lam, ← hgap, he, ht]
    exact LawfulCommRing.sub_self _

/-- **The state function of the head**, of total error `2`, when the index side's values or the
mirror sum are not the row side's. -/
def rowHeadTree (L : Shape) (T : Tables) (hv : L.Valid) (S : List R) (hS : S.Nodup)
    (τb γ τ : List R) (hτ : τ.length = L.n) (μ : R) (α r : List R) (acc rv : R)
    (hbad : acc ≠ Aof L T τ μ r ∨ rv ≠ Rof L T τb γ τ μ ∨ Oof L T τ α r ≠ zero) :
    RbrTree S rowHead (2 + 0) false (rowHeadAccepts L T τb γ τ μ α r acc rv) :=
  .send (fun _ => false) (fun _ _ => rfl) fun sh =>
    .coins 2
      (fun lam => sharesOk (mkCtx L τ μ α r acc rv) sh &&
        decide (rowGap (Aof L T τ μ r) (Rof L T τb γ τ μ) (Oof L T τ α r) acc rv lam.val = zero))
      (fun _ => rowHead_flip S hS _ _ _ acc rv hbad _)
      fun lam => .done (rowHead_full L T hv τb γ τ hτ μ α r acc rv sh lam)

/-- **The row coins after the shares.** When the index side's `access` or `rv` is not the row
side's true value, or the mirror sum is not zero: whatever shares a prover sends, they pass the
shares check and leave a true row claim on at most `2 / |S|` of the coins `(λ, λ2)`. -/
theorem rowHead_count (L : Shape) (T : Tables) (hv : L.Valid) (S : List R) (hS : S.Nodup)
    (τb γ τ : List R) (hτ : τ.length = L.n) (μ : R) (α r : List R) (acc rv : R)
    (hbad : acc ≠ Aof L T τ μ r ∨ rv ≠ Rof L T τb γ τ μ ∨ Oof L T τ α r ≠ zero)
    (adv : ProverEndpoint R Unit rowHead) :
    ((runs S rowHead adv).filter (rowHeadAccepts L T τb γ τ μ α r acc rv)).length * S.length
      ≤ 2 * S.length ^ 2 :=
  rbrTree_accept_count_le (rowHeadTree L T hv S hS τb γ τ hτ μ α r acc rv hbad) rfl adv

/-! ## 2. The exchange around the row coins, in the two orders -/

/-- **The row equation** of `PointerLinkSound` section 1: the row target from the prover's `access`
and `rv` is the honest row sum, `access~(r) + λ2 R + λ oh`. -/
def rowEq (acc : Nat → R) (Rtrue oh : R) (lam : Vec R 2) (r : List R) (rv access : R) : Bool :=
  decide (add (add access (mul (lam.val.getD 1 zero) rv)) (mul (lam.val.getD 0 zero) oh)
    = add (add (mle acc r) (mul (lam.val.getD 1 zero) Rtrue)) (mul (lam.val.getD 0 zero) oh))

/-- The prover's pair is the true one. -/
def pairRight (acc : Nat → R) (Rtrue : R) (r : List R) (rv access : R) : Bool :=
  decide (access = mle acc r ∧ rv = Rtrue)

/-- `rv`, the index point, `access`, then `λ, λ2`. -/
def coinsLastSpec (w : Nat) : Spec := [Move.send .one, Move.coins w, Move.send .one, Move.coins 2]

/-- `λ, λ2`, then `rv`, the index point, `access`. -/
def coinsFirstSpec (w : Nat) : Spec := [Move.coins 2, Move.send .one, Move.coins w, Move.send .one]

/-- **The order of `verify_in`**: the prover's `rv` and `access` are bound above `λ, λ2`. -/
def coinsLast {W : Type} (acc : Nat → R) (Rtrue oh : R) (w : Nat) (rvOf : W → R)
    (accOf : W → List R → R) : Choreo R W W Unit (coinsLastSpec w) :=
  .send .one (fun s => (rvOf s, s)) fun rv =>
    .coins w fun r =>
      .send .one (fun s => (accOf s r.val, s)) fun access =>
        .coins 2 fun lam => .check "row" (rowEq acc Rtrue oh lam r.val rv access) (.finish ())

/-- **The order before**: `λ, λ2` drawn first, the prover's `rv` and `access` bound under them. -/
def coinsFirst {W : Type} (acc : Nat → R) (Rtrue oh : R) (w : Nat) (rvOf : W → Vec R 2 → R)
    (accOf : W → Vec R 2 → List R → R) : Choreo R W W Unit (coinsFirstSpec w) :=
  .coins 2 fun lam =>
    .send .one (fun s => (rvOf s lam, s)) fun rv =>
      .coins w fun r =>
        .send .one (fun s => (accOf s lam r.val, s)) fun access =>
          .check "row" (rowEq acc Rtrue oh lam r.val rv access) (.finish ())

/-- The verifier endpoint of `coinsLast` accepts when the row equation holds. -/
theorem coinsLast_accepts {W : Type} (acc : Nat → R) (Rtrue oh : R) (w : Nat) (rvOf : W → R)
    (accOf : W → List R → R) (t : Transcript R (coinsLastSpec w)) :
    (coinsLast acc Rtrue oh w rvOf accOf).toPublic.accepts t
      = rowEq acc Rtrue oh t.2.2.2.1 t.2.1.val t.1 t.2.2.1 := by
  show (rowEq acc Rtrue oh t.2.2.2.1 t.2.1.val t.1 t.2.2.1 && true) = _
  rw [Bool.and_true]

/-- The row equation is a zero of the row gap with a zero mirror sum. -/
theorem rowGap_of_rowEq (acc : Nat → R) (Rtrue oh : R) (lam : Vec R 2) (r : List R) (rv access : R)
    (h : rowEq acc Rtrue oh lam r rv access = true) :
    rowGap (mle acc r) Rtrue zero access rv lam.val = zero := by
  have he := add_right_cancel (of_decide_eq_true h :
    add (add access (mul (lam.val.getD 1 zero) rv)) (mul (lam.val.getD 0 zero) oh)
      = add (add (mle acc r) (mul (lam.val.getD 1 zero) Rtrue)) (mul (lam.val.getD 0 zero) oh))
  rw [vec2_val lam]
  show sub (add (add (mle acc r) (mul (lam.val.getD 1 zero) Rtrue)) (mul (lam.val.getD 0 zero) zero))
    (add access (mul (lam.val.getD 1 zero) rv)) = zero
  rw [LawfulCommRing.mul_zero, add_zero, he]
  exact LawfulCommRing.sub_self _

/-- The verifier accepts although the prover's pair is not the true one. -/
def wrongAccept (acc : Nat → R) (Rtrue oh : R) (w : Nat) (t : Transcript R (coinsLastSpec w)) :
    Bool :=
  rowEq acc Rtrue oh t.2.2.2.1 t.2.1.val t.1 t.2.2.1 && !(pairRight acc Rtrue t.2.1.val t.1 t.2.2.1)

/-- The coin move of `coinsLast`: with the pair fixed, the coins that pass a wrong pair. -/
theorem coinsLast_flip (S : List R) (hS : S.Nodup) (acc : Nat → R) (Rtrue oh : R) (r : List R)
    (rv access : R) :
    ((vecs S 2).filter fun lam =>
        rowEq acc Rtrue oh lam r rv access && !(pairRight acc Rtrue r rv access)).length * S.length
      ≤ 2 * S.length ^ 2 := by
  cases hp : pairRight acc Rtrue r rv access with
  | true =>
    have hf : (fun lam : Vec R 2 => rowEq acc Rtrue oh lam r rv access && !true) = fun _ => false :=
      funext fun _ => Bool.and_false _
    rw [hf, filter_false_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | false =>
    have hbad : access ≠ mle acc r ∨ rv ≠ Rtrue ∨ (zero : R) ≠ zero := by
      have hn : ¬ (access = mle acc r ∧ rv = Rtrue) := of_decide_eq_false hp
      by_cases h1 : access = mle acc r
      · exact Or.inr (Or.inl fun h2 => hn ⟨h1, h2⟩)
      · exact Or.inl h1
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_)
      (lambda_separation S hS (mle acc r) Rtrue zero access rv hbad)
    rw [← length_filter_vecs S 2 fun l => decide (rowGap (mle acc r) Rtrue zero access rv l = zero)]
    exact length_filter_mono _ _ _ fun lam _ h =>
      decide_eq_true (rowGap_of_rowEq acc Rtrue oh lam r rv access (Bool.and_eq_true_iff.mp h).1)

/-- The state function of `coinsLast` for accepting a wrong pair: dead until `λ, λ2`. -/
def coinsLastTree (S : List R) (hS : S.Nodup) (acc : Nat → R) (Rtrue oh : R) (w : Nat) :
    RbrTree S (coinsLastSpec w) (0 + (2 + 0)) false (wrongAccept acc Rtrue oh w) :=
  .send (fun _ => false) (fun _ _ => rfl) fun rv =>
    .coins 0 (fun _ => false)
      (fun _ => by rw [filter_false_nil, List.length_nil, Nat.zero_mul]; exact Nat.zero_le _)
      fun r =>
        .send (fun _ => false) (fun _ _ => rfl) fun access =>
          .coins 2
            (fun lam => rowEq acc Rtrue oh lam r.val rv access && !(pairRight acc Rtrue r.val rv access))
            (fun _ => coinsLast_flip S hS acc Rtrue oh r.val rv access)
            fun _ => .done fun h => h

/-- **Coins last.** Whatever the prover endpoint of the exchange in `verify_in`'s order, the runs
on which the row equation holds although `(access, rv)` is not `(access~(r), R)` are at most
`2 / |S|` of its `|S| ^ (w + 2)` runs. -/
theorem coinsLast_count (S : List R) (hS : S.Nodup) (acc : Nat → R) (Rtrue oh : R) (w : Nat)
    (adv : ProverEndpoint R Unit (coinsLastSpec w)) :
    ((runs S (coinsLastSpec w) adv).filter (wrongAccept acc Rtrue oh w)).length * S.length
      ≤ 2 * S.length ^ (w + 2) :=
  rbrTree_accept_count_le (coinsLastTree S hS acc Rtrue oh w) rfl adv

/-- The `rv` of `rust_order_attack`, a function of `λ2`: `(L + λ2 S R) / (1 + λ2 S)`. -/
def attackRv (acc M : Nat → R) (w : Nat) (Rtrue lam2 : R) : R :=
  mul (add (sumTo (fun j => mul (acc j) (M j)) (2 ^ w)) (mul (mul lam2 (sumTo M (2 ^ w))) Rtrue))
    (LawfulField.inv (add one (mul lam2 (sumTo M (2 ^ w)))))

/-- The shift of `rust_order_attack`, a function of `λ2`: `λ2 (R - rv')`. -/
def attackDelta (acc M : Nat → R) (w : Nat) (Rtrue lam2 : R) : R :=
  mul lam2 (sub Rtrue (attackRv acc M w Rtrue lam2))

/-- **Coins first.** With `λ, λ2` bound above the prover's messages, the prover of
`rust_order_attack` (its `rv` and its `access = access~(r) + Δ` functions of `λ2`) is accepted on
every coin supply whose `λ2` has `1 + λ2 S ≠ 0`. -/
theorem coinsFirst_attack (acc M : Nat → R) (w : Nat) (Rtrue oh : R)
    (cs : CoinSupply R (coinsFirstSpec w))
    (hD : add one (mul (cs.1.val.getD 1 zero) (sumTo M (2 ^ w))) ≠ zero) :
    ((coinsFirst acc Rtrue oh w
        (fun (_ : Unit) lam => attackRv acc M w Rtrue (lam.val.getD 1 zero))
        (fun _ lam r => add (mle acc r) (attackDelta acc M w Rtrue (lam.val.getD 1 zero)))).jointRun
      () cs).verdict = some () := by
  have key := (rust_order_attack acc M w Rtrue (cs.1.val.getD 0 zero) (cs.1.val.getD 1 zero) oh
    hD).2.2
  have hrow : rowEq acc Rtrue oh cs.1
      ((cs.2 (attackRv acc M w Rtrue (cs.1.val.getD 1 zero))).1).val
      (attackRv acc M w Rtrue (cs.1.val.getD 1 zero))
      (add (mle acc ((cs.2 (attackRv acc M w Rtrue (cs.1.val.getD 1 zero))).1).val)
        (attackDelta acc M w Rtrue (cs.1.val.getD 1 zero))) = true :=
    decide_eq_true (key _)
  exact congrArg (fun b : Bool => if (true && b) then some () else none) hrow

/-- The attack's `rv` is not the true one when the lookup is false. -/
theorem attackRv_ne (acc M : Nat → R) (w : Nat) (Rtrue lam2 : R)
    (hD : add one (mul lam2 (sumTo M (2 ^ w))) ≠ zero)
    (hfalse : sumTo (fun j => mul (acc j) (M j)) (2 ^ w) ≠ Rtrue) :
    attackRv acc M w Rtrue lam2 ≠ Rtrue := by
  intro he
  have h1 : mul (attackRv acc M w Rtrue lam2) (add one (mul lam2 (sumTo M (2 ^ w))))
      = add (sumTo (fun j => mul (acc j) (M j)) (2 ^ w)) (mul (mul lam2 (sumTo M (2 ^ w))) Rtrue) := by
    unfold attackRv
    rw [mul_assoc, mul_comm (LawfulField.inv _), LawfulField.mul_inv_cancel _ hD, mul_one]
  rw [he, left_distrib, mul_one, mul_comm Rtrue] at h1
  exact hfalse (add_right_cancel h1).symm

/-- The attack's `rv` and `access` are the sum and the extension of one table, `access + Δ`: an
index sum-check run on that table from `rv` ends at this `access`. -/
theorem attack_index_consistent (acc M : Nat → R) (w : Nat) (Rtrue lam2 : R)
    (hD : add one (mul lam2 (sumTo M (2 ^ w))) ≠ zero) :
    sumTo (fun j => mul (add (acc j) (attackDelta acc M w Rtrue lam2)) (M j)) (2 ^ w)
        = attackRv acc M w Rtrue lam2 ∧
      ∀ r : List R, mle (fun j => add (acc j) (attackDelta acc M w Rtrue lam2)) r
        = add (mle acc r) (attackDelta acc M w Rtrue lam2) :=
  ⟨(rust_order_attack acc M w Rtrue zero lam2 zero hD).1,
    (rust_order_attack acc M w Rtrue zero lam2 zero hD).2.1⟩

#assert_std_axioms rowHead_count coinsLast_count coinsFirst_attack attackRv_ne
  attack_index_consistent coinsLast_accepts ctxOf_eq

end Dsig.Spine.Choreo.RowLink
