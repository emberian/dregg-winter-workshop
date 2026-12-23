-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.ChoreoTranscript
import Dsig.Piop.TwistMultilinear

/-!
# `Dsig.Spine.ChoreoTranscriptRbr` — the round-by-round error of a protocol, summed over its coin moves

Round-by-round soundness for a protocol of `Dsig.Spine.ChoreoTranscript`, counted as
`Dsig.Piop.Twist.rbr_count` and `Dsig.Spine.IntMulSound.Red.Sound` count: coins from a list `S`, a
Boolean state on prefixes, and a bound on the coins that turn a dead state live.

* `RbrTree S p e cur accepts`: a **state function along the protocol** `p`, from the state `cur`,
  for the acceptance predicate `accepts` on full transcripts, with total error `e`. At a `send` the
  next state is a function of the message, and no message revives a dead state (`hmove`). At
  `coins n` the next state is a function of the coins, and from a dead state the coin vectors of
  `S^n` with a live next state number at most `err / |S|` of the `|S|^n` (`hflip`, in the form of
  `Dsig.Piop.PointerLink.lambda_separation` and `Dsig.Piop.PointerLink.grid_zero_count`); the node
  adds `err` to the total. At the end a dead state does not accept (`hfull`).
* `runs S p adv`: the transcripts of a prover endpoint `adv` (its messages functions of the coins
  before them, `ProverEndpoint R Unit p`) against every choice of coins from `S`;
  `length_runs`: there are `|S| ^ coinLen p` of them.
* `rbrTree_accept_count_le`: from a dead state, for every prover endpoint, the accepting runs
  are at most `e / |S|` of all: `|accepting| · |S| ≤ e · |S| ^ coinLen p`. The error is the sum of
  the coin moves' errors; a coin move of `n` coins is counted once, with the bound its own theorem
  gives for the `n` coins together.

A coin move's vectors are `vecs S n`, the lists of `Dsig.Piop.Twist.tuples S n` with their length
(`vecs_val`); `length_filter_vecs` moves a count over `tuples` to one over `vecs`.
-/

namespace Dsig.Spine.Choreo

set_option autoImplicit false

open Dsig.Piop.Twist (tuples tuples_length sum_split sum_map_le length_filter_flatMap)

variable {R : Type}

/-! ## 1. The coin vectors of a coin move -/

/-- The coin vectors of length `n` over `S`: `tuples S n` with the length in the type. -/
def vecs (S : List R) (n : Nat) : List (Vec R n) :=
  (tuples S n).attach.map fun x => (⟨x.val, tuples_length S n x.val x.property⟩ : Vec R n)

theorem vecs_val (S : List R) (n : Nat) : (vecs S n).map Subtype.val = tuples S n := by
  unfold vecs
  rw [List.map_map]
  exact List.attach_map_subtype_val (tuples S n)

/-- A count over the coin vectors is the count over `tuples`. -/
theorem length_filter_vecs (S : List R) (n : Nat) (f : List R → Bool) :
    ((vecs S n).filter fun c => f c.val).length = ((tuples S n).filter f).length := by
  have h := congrArg List.length (List.filter_map (f := Subtype.val) (p := f) (l := vecs S n))
  rw [List.length_map, vecs_val] at h
  exact h.symm

theorem sum_map_const {α : Type} (c : Nat) : ∀ S : List α, (S.map fun _ => c).sum = S.length * c
  | [] => by rw [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
  | _ :: S => by
    rw [List.map_cons, List.sum_cons, sum_map_const c S, List.length_cons, Nat.add_one_mul]
    exact Nat.add_comm _ _

theorem length_tuples (S : List R) : ∀ n : Nat, (tuples S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    show (S.flatMap fun r => (tuples S n).map fun rs => r :: rs).length = S.length ^ (n + 1)
    have hc : (fun r : R => ((tuples S n).map fun rs => r :: rs).length) = fun _ => S.length ^ n :=
      funext fun r => (List.length_map _).trans (length_tuples S n)
    rw [List.length_flatMap, hc, sum_map_const, Nat.pow_succ, Nat.mul_comm]

theorem length_vecs (S : List R) (n : Nat) : (vecs S n).length = S.length ^ n := by
  have h := congrArg List.length (vecs_val S n)
  rw [List.length_map] at h
  rw [h, length_tuples]

/-! ## 2. The state function along a protocol -/

/-- **A round-by-round state function along a protocol**, with its total error `e`: from the state
`cur`, for the acceptance predicate `accepts`, with coins in `S`. -/
inductive RbrTree (S : List R) : (p : Spec) → Nat → Bool → (Transcript R p → Bool) → Type where
  /-- The end: a dead state does not accept. -/
  | done {cur : Bool} {accepts : Transcript R [] → Bool} (hfull : cur = false → accepts () = false) :
      RbrTree S [] 0 cur accepts
  /-- A message: whatever is sent, a dead state stays dead. -/
  | send {s : MsgShape} {p : Spec} {e : Nat} {cur : Bool}
      {accepts : Transcript R (Move.send s :: p) → Bool}
      (next : s.Val R → Bool) (hmove : cur = false → ∀ x, next x = false)
      (k : ∀ x : s.Val R, RbrTree S p e (next x) fun t => accepts (x, t)) :
      RbrTree S (Move.send s :: p) e cur accepts
  /-- A coin move: from a dead state, at most `err / |S|` of the `|S|^n` coin vectors make the next
  state live. -/
  | coins {n : Nat} {p : Spec} {e : Nat} {cur : Bool}
      {accepts : Transcript R (Move.coins n :: p) → Bool}
      (err : Nat) (next : Vec R n → Bool)
      (hflip : cur = false → ((vecs S n).filter next).length * S.length ≤ err * S.length ^ n)
      (k : ∀ c : Vec R n, RbrTree S p e (next c) fun t => accepts (c, t)) :
      RbrTree S (Move.coins n :: p) (err + e) cur accepts

/-- The transcripts of a prover endpoint against every choice of coins from `S`. -/
def runs (S : List R) : (p : Spec) → ProverEndpoint R Unit p → List (Transcript R p)
  | [], _ => [()]
  | .send _ :: p, adv => (runs S p adv.2).map fun t => (adv.1, t)
  | .coins n :: p, adv => (vecs S n).flatMap fun c => (runs S p (adv c)).map fun t => (c, t)

/-- A prover endpoint has one run per choice of coins: `|S| ^ coinLen p` of them. -/
theorem length_runs (S : List R) : ∀ (p : Spec) (adv : ProverEndpoint R Unit p),
    (runs S p adv).length = S.length ^ coinLen p
  | [], _ => rfl
  | .send _ :: p, adv => (List.length_map _).trans (length_runs S p adv.2)
  | .coins n :: p, adv => by
    show ((vecs S n).flatMap fun c => (runs S p (adv c)).map fun t => (c, t)).length
      = S.length ^ (n + coinLen p)
    have hc : (fun c : Vec R n => ((runs S p (adv c)).map fun t => (c, t)).length)
        = fun _ => S.length ^ coinLen p :=
      funext fun c => (List.length_map _).trans (length_runs S p (adv c))
    rw [List.length_flatMap, hc, sum_map_const, length_vecs, Nat.pow_add]

/-- The arithmetic of one coin move: the live coins carry everything, the dead ones the rest's
error. -/
private theorem flip_arith (total good len err e s sn A : Nat)
    (hsplit : total * s ≤ good * (A * s) + len * (e * A)) (hgood : good * s ≤ err * sn)
    (hlen : len ≤ sn) : total * s ≤ (err + e) * (sn * A) := by
  have h1 : good * (A * s) ≤ err * (sn * A) :=
    calc good * (A * s) = (good * s) * A := by rw [Nat.mul_comm A s, Nat.mul_assoc]
      _ ≤ (err * sn) * A := Nat.mul_le_mul_right A hgood
      _ = err * (sn * A) := Nat.mul_assoc _ _ _
  have h2 : len * (e * A) ≤ e * (sn * A) :=
    calc len * (e * A) ≤ sn * (e * A) := Nat.mul_le_mul_right _ hlen
      _ = e * (sn * A) := Nat.mul_left_comm _ _ _
  rw [Nat.add_mul]
  exact Nat.le_trans hsplit (Nat.add_le_add h1 h2)

/-- **The summed round-by-round bound.** With a state function of total error `e` along `p`, from
a dead state: whatever the prover endpoint, its accepting runs are at most `e / |S|` of its
`|S| ^ coinLen p` runs. -/
theorem rbrTree_accept_count_le {S : List R} : {p : Spec} → {e : Nat} → {cur : Bool} →
    {accepts : Transcript R p → Bool} → RbrTree S p e cur accepts → cur = false →
    (adv : ProverEndpoint R Unit p) →
    ((runs S p adv).filter accepts).length * S.length ≤ e * S.length ^ coinLen p
  | _, _, _, accepts, .done hfull, hcur, _ => by
    have h : accepts () = false := hfull hcur
    show (List.filter accepts [()]).length * S.length ≤ 0 * S.length ^ coinLen []
    rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), List.filter_nil,
      List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | _, _, _, accepts, .send next hmove k, hcur, adv => by
    have ih := rbrTree_accept_count_le (k adv.1) (hmove hcur adv.1) adv.2
    have hc : ((runs S _ adv).filter accepts).length
        = ((runs S _ adv.2).filter fun t => accepts (adv.1, t)).length :=
      (congrArg List.length List.filter_map).trans (List.length_map _)
    rw [hc]
    exact ih
  | _, _, _, _, @RbrTree.coins _ _ n p e _ accepts err next hflip k, hcur, adv => by
    have hsum : ((runs S (Move.coins n :: p) adv).filter accepts).length
        = ((vecs S n).map fun c =>
            ((runs S p (adv c)).filter fun t => accepts (c, t)).length).sum := by
      show (((vecs S n).flatMap fun c => (runs S p (adv c)).map fun t => (c, t)).filter
        accepts).length = _
      rw [length_filter_flatMap]
      congr 1
      apply List.map_congr_left
      intro c _
      exact (congrArg List.length List.filter_map).trans (List.length_map _)
    have hA : ∀ c, c ∈ vecs S n →
        ((runs S p (adv c)).filter fun t => accepts (c, t)).length ≤ S.length ^ coinLen p :=
      fun c _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_runs S p (adv c)))
    have hB : ∀ c, c ∈ vecs S n → next c = false →
        ((runs S p (adv c)).filter fun t => accepts (c, t)).length * S.length
          ≤ e * S.length ^ coinLen p :=
      fun c _ hc => rbrTree_accept_count_le (k c) hc (adv c)
    have hsplit := sum_split (vecs S n) next
      (fun c => ((runs S p (adv c)).filter fun t => accepts (c, t)).length)
      (S.length ^ coinLen p) (e * S.length ^ coinLen p) S.length hA hB
    rw [hsum]
    show _ ≤ (err + e) * S.length ^ (n + coinLen p)
    rw [Nat.pow_add]
    exact flip_arith _ _ _ err e _ _ _ hsplit (hflip hcur) (Nat.le_of_eq (length_vecs S n))

#assert_std_axioms rbrTree_accept_count_le length_runs length_filter_vecs length_vecs

end Dsig.Spine.Choreo
