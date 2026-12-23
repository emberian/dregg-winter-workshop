-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.ChoreoTranscriptFlat
import Dsig.Piop.PointerLinkOneSound

/-!
# `Dsig.Spine.ChoreoTranscriptRowLink` — the pointer link's row exchange as a choreography

The part of `PointerLinkCo::verify_in` (`crates/dsig-slab/src/pointer_link.rs`) from a host's
shares to its row check, for the one-part, one-host link of `Dsig.Piop.PointerLinkVerifier`,
written once in the language of `Dsig.Spine.ChoreoTranscript`:

1. the prover sends the host's shares `(access, rv)` (label `shares`), and the verifier checks them
   against the index side's `access` and `rv` (`V.ChkS`);
2. the verifier draws `λ, λ2` (`draw_row_coins`), after the shares;
3. `n` rounds of the row sum-check from `row_target` (`V.rowT`): a round message of `D` node values,
   then a coin;
4. the prover sends the row values `en`, `val`, the `d` chunk forms and the `d` mirror forms, and the
   verifier checks the last round against `row_summand · eq(τ, point)` (`V.ChkR`).

**The protocol** is `rowSpec L`. The shares are a pair, a round message is a `Vec R L.D`, the row
values are `(R, R, Vec R L.d, Vec R L.d)` (`rowValsShape`), and the coins are a `Vec R 2` and
`Vec R 1`s: every length the model states as a hypothesis or checks at run time
(`(Q pref).length = degAt …` in `Dsig.Piop.Twist.scRunNodes`) is a type here.

**A node-value sum-check as a stage** (`scStep`, repeated by `Choreo.rounds`), for any protocol:
`scRounds_bind_eval` is its verifier's state after `n` rounds (`scClaim`, `scPoint`), and
`scRun_of_plays` / `scPlays_exists` tie it to `scRunNodes` in both directions: a strategy that
plays a transcript's round messages makes `scRunNodes` return the stage's claim, and when
`scRunNodes` returns a claim the strategy's round messages had the declared length and form a
transcript.

**The verifier is the model's** (`rowExchange_accepts_iff`, `rowChecks_iff`). For a prover strategy
`P : One.Prover R` and challenges `u`, in the context `ctxOf L P u` of what `verify_in` fixed before
the shares: on a transcript `t` that `P` plays at `u` (`Plays`: `t`'s shares, coins, round messages
and row values are `V.shr`, `V.lam`, `V.lam2`, `P.row` at the prefixes of `u`, `V.rpt`, `V.vals`),
the choreography's verifier accepts `t` exactly when `V.ChkS L P u` and `V.ChkR L P node u` hold. And
`V.ChkS ∧ V.ChkR` together with `(V.vals L P u).length = 2 + 2 d` hold exactly when there is such a
transcript and the choreography's verifier accepts it. The length condition is the one thing the
model's `V.Accepts` does not ask: it reads the row values with `getD` at fixed positions, so a
list with extra elements, or a short one read as zeros, passes its checks; `verify_in` rejects those
proofs (`hp.chunk.len() != d || hp.mirror.len() != d`, `ProofShape`), and so does this decoder.

**Both endpoints** (`rowExchange_wire`). For every prover of the exchange and every coin supply the
prover endpoint sends `2 + n D + (2 + 2 d)` field elements, the verifier endpoint decodes them into
the joint run's transcript and returns the joint run's verdict; `rowExchange_rejects_length`: a
list of any other length is rejected before a check.

**The order** (`rowExchange_shares`, `rowExchange_shares_causal`). The shares are bound above
`λ, λ2`: in every run they are the prover's `shares`, whatever the coins. The exchange with the
coins bound first, and what `Dsig.Piop.PointerLink.lambda_separation` and
`Dsig.Piop.PointerLink.rust_order_attack` say of the two orders, is
`Dsig.Spine.ChoreoTranscriptRowCoins`.

Not here: the coins of `bind`, the index side, the target batch and the two claim batches after the
row check; they enter through `ctxOf` and leave through the claim `(point, row values)`.
-/

namespace Dsig.Spine.Choreo.RowLink

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink Dsig.Piop.PointerLink.One

variable {R : Type} [LawfulField R] [DecidableEq R]

/-! ## 1. A node-value sum-check as a stage -/

/-- The first element of a non-empty vector. -/
def vecHead {n : Nat} : Vec R (n + 1) → R
  | ⟨x :: _, _⟩ => x
  | ⟨[], h⟩ => absurd h (Nat.succ_ne_zero n).symm

/-- One round of a node-value sum-check: a message of `D` node values, then a coin. -/
def scRound (D : Nat) (_ : Nat) : Spec := [Move.send (.vec D), Move.coins 1]

/-- One round as a choreography, on the claim and the point so far: the prover's round message is
`rd` of its state and the point, the next claim is `reduce_round` (`nodeNext`). -/
def scStep (node : Nat → R) (D : Nat) {W : Type} (rd : W → List R → Vec R D) (i : Nat)
    (st : R × List R) : Choreo R W W (R × List R) (scRound D i) :=
  .send (.vec D) (fun w => (rd w st.2, w)) fun q =>
    .coins 1 fun r => .finish (nodeNext node st.1 q.val (vecHead r), st.2 ++ [vecHead r])

/-- The verifier's claim after the rounds of a transcript. -/
def scClaim (node : Nat → R) (D : Nat) :
    (i n : Nat) → R → Transcript R (roundsSpec (scRound D) i n) → R
  | _, 0, c, _ => c
  | i, n + 1, c, t => scClaim node D (i + 1) n (nodeNext node c t.1.val (vecHead t.2.1)) t.2.2

/-- The point after the rounds of a transcript: the coins appended to the point before. -/
def scPoint (D : Nat) : (i n : Nat) → List R → Transcript R (roundsSpec (scRound D) i n) → List R
  | _, 0, pt, _ => pt
  | i, n + 1, pt, t => scPoint D (i + 1) n (pt ++ [vecHead t.2.1]) t.2.2

/-- The coins of the rounds of a transcript. -/
def scCoins (D : Nat) : (i n : Nat) → Transcript R (roundsSpec (scRound D) i n) → List R
  | _, 0, _ => []
  | i, n + 1, t => vecHead t.2.1 :: scCoins D (i + 1) n t.2.2

theorem scPoint_eq (D : Nat) : ∀ (n i : Nat) (pt : List R)
    (t : Transcript R (roundsSpec (scRound D) i n)), scPoint D i n pt t = pt ++ scCoins D i n t
  | 0, _, pt, _ => (List.append_nil pt).symm
  | n + 1, i, pt, t =>
    (scPoint_eq D n (i + 1) (pt ++ [vecHead t.2.1]) t.2.2).trans
      (List.append_assoc pt [vecHead t.2.1] _)

/-- **The stage's verifier.** After `n` rounds followed by `f`, the verifier endpoint on a
transcript is `f`'s on the rest, at the claim and the point the rounds reached; the rounds make no
check of their own (a round of the wrong length is not a transcript). -/
theorem scRounds_bind_eval (node : Nat → R) (D : Nat) {W Q Out : Type} {rest : Spec}
    (rd : W → List R → Vec R D) : ∀ (n i : Nat) (c : R) (pt : List R)
      (f : R × List R → Choreo R W Q Out rest)
      (t : Transcript R (roundsSpec (scRound D) i n ++ rest)),
    ((Choreo.rounds (scStep node D rd) i n (c, pt)).bind f).toPublic.eval t =
      (f (scClaim node D i n c (Transcript.take (roundsSpec (scRound D) i n) rest t),
          scPoint D i n pt (Transcript.take (roundsSpec (scRound D) i n) rest t))).toPublic.eval
        (Transcript.drop (roundsSpec (scRound D) i n) rest t)
  | 0, _, _, _, _, _ => rfl
  | n + 1, i, c, pt, f, t =>
    scRounds_bind_eval node D rd n (i + 1) (nodeNext node c t.1.val (vecHead t.2.1))
      (pt ++ [vecHead t.2.1]) f t.2.2

/-- A strategy `Q` (a round message of the point so far) plays the rounds of a transcript from the
point `pt`. -/
def ScPlays (D : Nat) (Q : List R → List R) :
    (pt : List R) → (i n : Nat) → Transcript R (roundsSpec (scRound D) i n) → Prop
  | _, _, 0, _ => True
  | pt, i, n + 1, t => Q pt = t.1.val ∧ ScPlays D Q (pt ++ [vecHead t.2.1]) (i + 1) n t.2.2

/-- **The stage is `scRunNodes`.** When `Q` plays a transcript's rounds, the node-value sum-check
verifier on `Q` and the transcript's coins returns the stage's claim. -/
theorem scRun_of_plays (node : Nat → R) (D : Nat) (hD : 0 < D) (Q : List R → List R) :
    ∀ (n i : Nat) (pt : List R) (c : R) (t : Transcript R (roundsSpec (scRound D) i n)),
    ScPlays D Q pt i n t →
    scRunNodes node Q (fun _ => D) pt c (scCoins D i n t) = some (scClaim node D i n c t)
  | 0, _, _, _, _, _ => rfl
  | n + 1, i, pt, c, t, h => by
    have hq : (Q pt).length = D ∧ 0 < (Q pt).length := by
      rw [h.1, t.1.property]; exact ⟨rfl, hD⟩
    show scRunNodes node Q (fun _ => D) pt c (vecHead t.2.1 :: scCoins D (i + 1) n t.2.2) = _
    rw [scRunNodes, ite_eq_left hq, h.1]
    exact scRun_of_plays node D hD Q n (i + 1) (pt ++ [vecHead t.2.1]) _ t.2.2 h.2

/-- **`scRunNodes` accepts only rounds of the declared length.** When the node-value verifier
returns a claim on `n` coins, the strategy's round messages form a transcript of the stage. -/
theorem scPlays_exists (node : Nat → R) (D : Nat) (Q : List R → List R) :
    ∀ (n : Nat) (rs : List R) (i : Nat) (pt : List R) (c c' : R), rs.length = n →
    scRunNodes node Q (fun _ => D) pt c rs = some c' →
    ∃ t : Transcript R (roundsSpec (scRound D) i n), ScPlays D Q pt i n t ∧ scCoins D i n t = rs
  | 0, [], _, _, _, _, _, _ => ⟨(), trivial, rfl⟩
  | 0, _ :: _, _, _, _, _, h, _ => absurd h (Nat.succ_ne_zero _)
  | n + 1, [], _, _, _, _, h, _ => absurd h.symm (Nat.succ_ne_zero _)
  | n + 1, r :: rs, i, pt, c, c', h, hrun => by
    rw [scRunNodes] at hrun
    by_cases hq : (Q pt).length = D ∧ 0 < (Q pt).length
    · rw [ite_eq_left hq] at hrun
      obtain ⟨t', hp, hc⟩ :=
        scPlays_exists node D Q n rs (i + 1) (pt ++ [r]) _ c' (Nat.succ.inj h) hrun
      exact ⟨((⟨Q pt, hq.1⟩ : Vec R D), ((⟨[r], rfl⟩ : Vec R 1), t')), ⟨rfl, hp⟩,
        congrArg (r :: ·) hc⟩
    · rw [ite_eq_right hq] at hrun
      cases hrun

/-! ## 2. The row exchange -/

/-- The row values: `en`, the combined coordinate value, the `d` chunk forms, the `d` mirror forms
(`HostLinkProof::{en, val, chunk, mirror}`). -/
def rowValsShape (d : Nat) : MsgShape := .pair .one (.pair .one (.pair (.vec d) (.vec d)))

/-- **The protocol of the row exchange**: the shares, `λ, λ2`, the `n` row rounds, the row
values. -/
def rowSpec (L : Shape) : Spec :=
  Move.send (.pair .one .one) :: Move.coins 2 ::
    (roundsSpec (scRound L.D) 0 L.n ++ [Move.send (rowValsShape L.d)])

/-- What `verify_in` has fixed before the shares: the mirror weights `α`, the mirror forms `π(r_i)`
of the index point, the weight `live` of the rows that are ports, `μ`, the row point `τ` of `bind`,
and the index side's `access` and `rv`. -/
structure RowCtx (R : Type) where
  α : Nat → R
  pis : Nat → R
  live : R
  μ : R
  τ : List R
  acc : R
  rv : R

/-- The context of the model's verifier for a prover strategy and challenges. -/
def ctxOf (L : Shape) (P : Prover R) (u : List R) : RowCtx R where
  α := fun i => (V.α L u).getD i zero
  pis := fun i => piW (V.ri L u i)
  live := sumTo (eqTab ((V.τ L u).take L.pv)) L.P
  μ := V.μ L u
  τ := V.τ L u
  acc := V.acc L P u
  rv := V.rvM L P u

/-- The shares are the index side's values (`V.ChkS`). -/
def sharesOk (x : RowCtx R) (sh : R × R) : Bool := decide (sh.1 = x.acc ∧ sh.2 = x.rv)

/-- `row_target` from the shares and `λ, λ2` (`V.rowT`). -/
def rowTarget (L : Shape) (x : RowCtx R) (sh : R × R) (lam : Vec R 2) : R :=
  rowTargetModel L.d x.α x.pis (lam.val.getD 0 zero) (lam.val.getD 1 zero) sh.1 sh.2 x.live

/-- `row_summand` of the row values as sent (`V.summ`): `en`, `val`, then the chunk forms at
`2 + i` and the mirror forms at `2 + d + i`. -/
def rowSummand (L : Shape) (x : RowCtx R) (lam : Vec R 2) (vs : List R) : R :=
  rowSummandModel L.d x.μ (vs.getD 0 zero) (vs.getD 1 zero)
    ((List.range L.d).foldl (fun acc i => mul acc (vs.getD (2 + i) zero)) one)
    x.α (fun i => vs.getD (2 + i) zero) (fun i => vs.getD (2 + L.d + i) zero)
    (lam.val.getD 0 zero) (lam.val.getD 1 zero)

/-- The row check: the last round's claim is `row_summand · eq(τ, point)` (`V.ChkR`). -/
def rowFinalOk (L : Shape) (x : RowCtx R) (lam : Vec R 2) (st : R × List R) (vs : List R) : Bool :=
  decide (st.1 = mul (rowSummand L x lam vs) (mle (eqTab x.τ) st.2))

/-- A prover of the row exchange: its shares, its round message from `λ, λ2` and the row coins so
far, its row values from `λ, λ2` and the row point. -/
structure RowProver (R : Type) (L : Shape) where
  shares : R × R
  round : Vec R 2 → List R → Vec R L.D
  vals : Vec R 2 → List R → (rowValsShape L.d).Val R

/-- After the row rounds: the row values and the row check. The claim left is the row point and
the row values, which the host and pointer batches take. -/
def rowTail (L : Shape) (x : RowCtx R) (lam : Vec R 2) (st : R × List R) :
    Choreo R (RowProver R L) (RowProver R L) (List R × List R) [Move.send (rowValsShape L.d)] :=
  .send (rowValsShape L.d) (fun w => (w.vals lam st.2, w)) fun v =>
    .check "row final" (rowFinalOk L x lam st ((rowValsShape L.d).flat v))
      (.finish (st.2, (rowValsShape L.d).flat v))

/-- **The row exchange.** -/
def rowExchange (L : Shape) (node : Nat → R) (x : RowCtx R) :
    Choreo R (RowProver R L) (RowProver R L) (List R × List R) (rowSpec L) :=
  .send (.pair .one .one) (fun w => (w.shares, w)) fun sh =>
    .check "shares" (sharesOk x sh)
      (.coins 2 fun lam =>
        (Choreo.rounds (scStep node L.D fun (w : RowProver R L) pt => w.round lam pt) 0 L.n
          (rowTarget L x sh lam, [])).bind (rowTail L x lam))

/-! ## 3. The parts of a transcript of the exchange -/

/-- The row rounds of a transcript. -/
def rowRounds (L : Shape) (t : Transcript R (rowSpec L)) :
    Transcript R (roundsSpec (scRound L.D) 0 L.n) :=
  Transcript.take (roundsSpec (scRound L.D) 0 L.n) [Move.send (rowValsShape L.d)] t.2.2

/-- The row values of a transcript. -/
def rowVals (L : Shape) (t : Transcript R (rowSpec L)) : (rowValsShape L.d).Val R :=
  (Transcript.drop (roundsSpec (scRound L.D) 0 L.n) [Move.send (rowValsShape L.d)] t.2.2).1

/-- The claim and the point the row rounds of a transcript reach. -/
def rowState (L : Shape) (node : Nat → R) (x : RowCtx R) (t : Transcript R (rowSpec L)) :
    R × List R :=
  (scClaim node L.D 0 L.n (rowTarget L x t.1 t.2.1) (rowRounds L t),
    scPoint L.D 0 L.n [] (rowRounds L t))

/-- The verifier endpoint of the row exchange on a transcript: its two checks, and its claim. -/
theorem rowExchange_eval (L : Shape) (node : Nat → R) (x : RowCtx R)
    (t : Transcript R (rowSpec L)) :
    (rowExchange L node x).toPublic.eval t =
      ([Check.mk "shares" (sharesOk x t.1),
        Check.mk "row final"
          (rowFinalOk L x t.2.1 (rowState L node x t) ((rowValsShape L.d).flat (rowVals L t)))],
        ((rowState L node x t).2, (rowValsShape L.d).flat (rowVals L t))) :=
  congrArg
    (fun r : List Check × (List R × List R) => (Check.mk "shares" (sharesOk x t.1) :: r.1, r.2))
    (scRounds_bind_eval node L.D (fun (w : RowProver R L) pt => w.round t.2.1 pt) L.n 0
      (rowTarget L x t.1 t.2.1) [] (rowTail L x t.2.1) t.2.2)

/-- The verifier endpoint accepts when the shares check and the row check hold. -/
theorem rowExchange_accepts (L : Shape) (node : Nat → R) (x : RowCtx R)
    (t : Transcript R (rowSpec L)) :
    (rowExchange L node x).toPublic.accepts t =
      (sharesOk x t.1 &&
        rowFinalOk L x t.2.1 (rowState L node x t) ((rowValsShape L.d).flat (rowVals L t))) := by
  have h := congrArg (fun r : List Check × (List R × List R) => r.1.all Check.holds)
    (rowExchange_eval L node x t)
  refine h.trans ?_
  show (sharesOk x t.1 &&
    (rowFinalOk L x t.2.1 (rowState L node x t) ((rowValsShape L.d).flat (rowVals L t)) && true)) = _
  rw [Bool.and_true]

/-! ## 4. The verifier is the model's -/

/-- **A prover strategy plays a transcript.** At the challenges `u`, the strategy `P` of the model
sends the transcript's messages and `u` holds its coins: the shares, `λ, λ2`, each row round at its
prefix of `u`, the row point, the row values. -/
structure Plays (L : Shape) (P : Prover R) (u : List R) (t : Transcript R (rowSpec L)) : Prop where
  shares : V.shr L P u = t.1
  lam : t.2.1.val = [V.lam L u, V.lam2 L u]
  rounds : ScPlays L.D (fun pref => P.row (u.take (L.c3 + 2) ++ pref)) [] 0 L.n (rowRounds L t)
  point : scCoins L.D 0 L.n (rowRounds L t) = V.rpt L u
  vals : V.vals L P u = (rowValsShape L.d).flat (rowVals L t)

theorem D_pos (L : Shape) : 0 < L.D := by
  unfold Shape.D
  omega

/-- **The choreography's verifier is `V.ChkS` and `V.ChkR`.** On a transcript the model's prover
strategy plays at `u`, in the context `verify_in` has fixed, the verifier endpoint of the row
exchange accepts exactly when the model's shares check and row check hold. -/
theorem rowExchange_accepts_iff (L : Shape) (node : Nat → R) (P : Prover R) (u : List R)
    (t : Transcript R (rowSpec L)) (h : Plays L P u t) :
    (rowExchange L node (ctxOf L P u)).toPublic.accepts t = true ↔
      V.ChkS L P u ∧ V.ChkR L P node u := by
  have hl0 : t.2.1.val.getD 0 zero = V.lam L u := congrArg (fun l => l.getD 0 zero) h.lam
  have hl1 : t.2.1.val.getD 1 zero = V.lam2 L u := congrArg (fun l => l.getD 1 zero) h.lam
  have htgt : rowTarget L (ctxOf L P u) t.1 t.2.1 = V.rowT L P u := by
    unfold rowTarget V.rowT
    rw [hl0, hl1, ← h.shares]
    try rfl
  have hpt : scPoint L.D 0 L.n [] (rowRounds L t) = V.rpt L u := by
    rw [scPoint_eq, h.point]
    try rfl
  have hsumm : rowSummand L (ctxOf L P u) t.2.1 ((rowValsShape L.d).flat (rowVals L t))
      = V.summ L P u := by
    unfold rowSummand V.summ
    rw [hl0, hl1, ← h.vals]
    try rfl
  have hrun : V.runR L P node u
      = some (scClaim node L.D 0 L.n (V.rowT L P u) (rowRounds L t)) := by
    unfold V.runR
    rw [← h.point]
    exact scRun_of_plays node L.D (D_pos L) _ L.n 0 [] _ (rowRounds L t) h.rounds
  have hS : sharesOk (ctxOf L P u) t.1 = true ↔ V.ChkS L P u := by
    unfold sharesOk
    rw [decide_eq_true_eq, ← h.shares]
    exact Iff.rfl
  have hR : rowFinalOk L (ctxOf L P u) t.2.1 (rowState L node (ctxOf L P u) t)
      ((rowValsShape L.d).flat (rowVals L t)) = true ↔ V.ChkR L P node u := by
    unfold rowFinalOk rowState
    rw [decide_eq_true_eq]
    show scClaim node L.D 0 L.n (rowTarget L (ctxOf L P u) t.1 t.2.1) (rowRounds L t)
        = mul (rowSummand L (ctxOf L P u) t.2.1 ((rowValsShape L.d).flat (rowVals L t)))
          (mle (eqTab (V.τ L u)) (scPoint L.D 0 L.n [] (rowRounds L t)))
      ↔ V.runR L P node u = some (mul (V.summ L P u) (mle (eqTab (V.τ L u)) (V.rpt L u)))
    rw [htgt, hsumm, hpt, hrun]
    exact ⟨fun e => congrArg some e, fun e => Option.some.inj e⟩
  rw [rowExchange_accepts, Bool.and_eq_true]
  exact and_congr hS hR

/-- A list of a shape's size is the encoding of a message of that shape. -/
theorem exists_flat_eq (s : MsgShape) (l : List R) (h : l.length = s.size) :
    ∃ v : s.Val R, l = s.flat v := by
  obtain ⟨v, rest, hv⟩ := MsgShape.exists_flat s l (Nat.le_of_eq h.symm)
  have hr : rest = [] := by
    have h1 := congrArg List.length hv
    rw [List.length_append, MsgShape.length_flat] at h1
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hr, List.append_nil] at hv
  exact ⟨v, hv⟩

/-- **What the model accepts is a transcript.** When the model's row check holds and the row
values have their `2 + 2 d` elements, the strategy's messages form a transcript of the exchange:
the row rounds have `D` values each because `scRunNodes` accepted them. -/
theorem plays_exists (L : Shape) (node : Nat → R) (P : Prover R) (u : List R)
    (hu : L.c4 ≤ u.length) (hR : V.ChkR L P node u) (hv : (V.vals L P u).length = 2 + 2 * L.d) :
    ∃ t : Transcript R (rowSpec L), Plays L P u t := by
  have hlen : (V.rpt L u).length = L.n := by
    have hc : L.c4 = L.c3 + 2 + L.n := rfl
    unfold V.rpt
    exact seg_length u (L.c3 + 2) L.n (by omega)
  obtain ⟨tr, hp, hc⟩ := scPlays_exists node L.D (fun pref => P.row (u.take (L.c3 + 2) ++ pref))
    L.n (V.rpt L u) 0 [] (V.rowT L P u) _ hlen hR
  obtain ⟨v, hvv⟩ := exists_flat_eq (rowValsShape L.d) (V.vals L P u) (by
    have hs : (rowValsShape L.d).size = 1 + (1 + (L.d + L.d)) := rfl
    omega)
  refine ⟨(V.shr L P u, ((⟨[V.lam L u, V.lam2 L u], rfl⟩ : Vec R 2),
    Transcript.append (roundsSpec (scRound L.D) 0 L.n) [Move.send (rowValsShape L.d)] tr (v, ()))),
    ?_⟩
  exact
    { shares := rfl
      lam := rfl
      rounds := Eq.mpr (congrArg (ScPlays L.D _ [] 0 L.n) (Transcript.take_append _ _ tr _)) hp
      point := (congrArg (scCoins L.D 0 L.n) (Transcript.take_append _ _ tr _)).trans hc
      vals := hvv.trans (congrArg
        (fun w : Transcript R [Move.send (rowValsShape L.d)] => (rowValsShape L.d).flat w.1)
        (Transcript.drop_append (roundsSpec (scRound L.D) 0 L.n) [Move.send (rowValsShape L.d)]
          tr (v, ())).symm) }

/-- **The model's row checks, with the row values' length, are the choreography's verifier.** For a
strategy and challenges that reach the end of the row rounds: `V.ChkS`, `V.ChkR` and
`(V.vals L P u).length = 2 + 2 d` hold exactly when the strategy plays a transcript of the exchange
that the choreography's verifier accepts. -/
theorem rowChecks_iff (L : Shape) (node : Nat → R) (P : Prover R) (u : List R)
    (hu : L.c4 ≤ u.length) :
    (V.ChkS L P u ∧ V.ChkR L P node u ∧ (V.vals L P u).length = 2 + 2 * L.d) ↔
      ∃ t : Transcript R (rowSpec L), Plays L P u t ∧
        (rowExchange L node (ctxOf L P u)).toPublic.accepts t = true := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := plays_exists L node P u hu h.2.1 h.2.2
    exact ⟨t, ht, (rowExchange_accepts_iff L node P u t ht).mpr ⟨h.1, h.2.1⟩⟩
  · intro h
    obtain ⟨t, ht, hacc⟩ := h
    have hSR := (rowExchange_accepts_iff L node P u t ht).mp hacc
    refine ⟨hSR.1, hSR.2, ?_⟩
    have hs : (rowValsShape L.d).size = 1 + (1 + (L.d + L.d)) := rfl
    rw [ht.vals, MsgShape.length_flat]
    omega

/-! ## 5. Both endpoints, and the order -/

theorem sentLen_append : ∀ (p q : Spec), sentLen (p ++ q) = sentLen p + sentLen q
  | [], q => (Nat.zero_add _).symm
  | .send s :: p, q => by
    show s.size + sentLen (p ++ q) = s.size + sentLen p + sentLen q
    rw [sentLen_append p q, Nat.add_assoc]
  | .coins _ :: p, q => sentLen_append p q

theorem sentLen_scRounds (D : Nat) : ∀ (n i : Nat), sentLen (roundsSpec (scRound D) i n) = n * D
  | 0, _ => (Nat.zero_mul D).symm
  | n + 1, i => by
    show D + sentLen (roundsSpec (scRound D) (i + 1) n) = (n + 1) * D
    rw [sentLen_scRounds D n (i + 1), Nat.add_one_mul, Nat.add_comm]

/-- The prover of the row exchange sends `2 + n D + (2 + 2 d)` field elements. -/
theorem sentLen_rowSpec (L : Shape) : sentLen (rowSpec L) = 2 + L.n * L.D + (2 + 2 * L.d) := by
  show 2 + sentLen (roundsSpec (scRound L.D) 0 L.n ++ [Move.send (rowValsShape L.d)]) = _
  rw [sentLen_append, sentLen_scRounds]
  show 2 + (L.n * L.D + (1 + (1 + (L.d + L.d)) + 0)) = _
  omega

/-- **Both endpoints of the row exchange.** For every prover and every coin supply: the prover
endpoint puts `2 + n D + (2 + 2 d)` field elements on the wire; the verifier endpoint decodes them
into the joint run's transcript, and returns the joint run's verdict. -/
theorem rowExchange_wire (L : Shape) (node : Nat → R) (x : RowCtx R) (w : RowProver R L)
    (cs : CoinSupply R (rowSpec L)) :
    ((rowExchange L node x).wire w cs).length = 2 + L.n * L.D + (2 + 2 * L.d) ∧
    Transcript.read (rowSpec L) cs ((rowExchange L node x).wire w cs)
      = some ((rowExchange L node x).jointRun w cs).transcript ∧
    (rowExchange L node x).toPublic.verifyFlat cs ((rowExchange L node x).wire w cs)
      = some ((rowExchange L node x).jointRun w cs).verdict :=
  ⟨(Choreo.length_wire (rowExchange L node x) w cs).trans (sentLen_rowSpec L),
    Choreo.read_wire (rowExchange L node x) w cs, Choreo.verifyFlat_wire (rowExchange L node x) w cs⟩

/-- A flat list of any other length is rejected by the verifier endpoint before a check. -/
theorem rowExchange_rejects_length (L : Shape) (node : Nat → R) (x : RowCtx R)
    (cs : CoinSupply R (rowSpec L)) (l : List R)
    (h : l.length ≠ 2 + L.n * L.D + (2 + 2 * L.d)) :
    (rowExchange L node x).toPublic.verifyFlat cs l = none :=
  Public.verifyFlat_eq_none_of_length _ cs l (by rw [sentLen_rowSpec]; exact h)

/-- **The shares are bound above `λ, λ2`.** In every run of the exchange they are the prover's
shares, whatever coins are drawn. -/
theorem rowExchange_shares (L : Shape) (node : Nat → R) (x : RowCtx R) (w : RowProver R L)
    (cs : CoinSupply R (rowSpec L)) :
    ((rowExchange L node x).jointRun w cs).transcript.1 = w.shares :=
  rfl

/-- The shares of two runs of one prover on any two coin supplies are the same message
(`Choreo.msg_causal` at the first message, above which no coin is bound). -/
theorem rowExchange_shares_causal (L : Shape) (node : Nat → R) (x : RowCtx R) (w : RowProver R L)
    (cs cs' : CoinSupply R (rowSpec L)) :
    Transcript.msg (rowSpec L) ((rowExchange L node x).jointRun w cs).transcript 0
      = Transcript.msg (rowSpec L) ((rowExchange L node x).jointRun w cs').transcript 0 :=
  Dsig.Spine.Choreo.Choreo.msg_causal (rowExchange L node x) w cs cs' 0 rfl

#assert_std_axioms scRounds_bind_eval scRun_of_plays scPlays_exists rowExchange_eval
  rowExchange_accepts_iff plays_exists rowChecks_iff rowExchange_wire rowExchange_rejects_length
  rowExchange_shares rowExchange_shares_causal sentLen_rowSpec

end Dsig.Spine.Choreo.RowLink
