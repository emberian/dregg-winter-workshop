import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningRbr` — the opening's round-by-round state function, with adaptive messages

A Fiat–Shamir verifier draws each round's coin from a hash of everything before it, so a prover
may try many messages and coins for one round before going on. What carries interactive
soundness over is a *round-by-round* bound: a state function on transcript prefixes, false
(doomed) on a false statement, such that from every doomed prefix and **whatever message the prover
sends next**, few coins of the round make it live, and an accepting transcript is live. With it the
Fiat–Shamir error is at most `t · ε_rbr` plus the hash terms (`Dsig.Spine.classicalRomEnvelope`).

* `FlipBound S state N err`: that bound, over every message, for rounds `0 .. N - 1` with coins in
  `S`. `Twist.rbr_count`'s `hflip` is the special case where the message is fixed by the coins.
* `rbr_count_adaptive`: from a `FlipBound` and a doomed start, every prover strategy (its message
  in each round a function of the coins before it, `transcriptOf`) ends live on at most
  `degSum err 0 N / |S|` of the `|S|^N` coin tuples.

**The opening's state function (`openState`).** The opening (`binPcsVerifyAt`) runs, with coins in
`GF(2^320)^2`: round `0`, the prover sends the 64 lane values per claim (`laneEvals`) and the
verifier draws `(η, α)` (batching and ring switch); rounds `1 .. wordVars`, the prover sends a round
message `(q, e)` and the verifier draws `(a, b)` (the first `totalFolds` are fold rounds, whose coins
also fold the code); then the final polynomial, the grinding word and the queries. A transcript
message carries both a lane table and a round message (`Msg`); each round reads its own part.
`openState` is live after the ring switch and a run of the sum-check when the column checks pass
and, for some list member `m`, the sum-check's claim is `m`'s true partial sum at the coins so far.

`openState_flip` proves the `FlipBound` of rounds `0 .. wordVars` from the theorems the interactive
statement already uses (`binPcs_ring_switch_bad`, `affine_flip_bound`), under the same hypotheses
as `binPcs_opening_sound`'s ring and sum-check part: every member honest (`BinPcsMember.Honest`) and
false on some claim. Per round, with `l` members, `K` claims and `q = 2^320`: round `0`,
`l (K - 1 + 319) q` of the `q^2` coin pairs; each sum-check round, `l · 2q`. `openState_count`
is the resulting count for every adaptive strategy.

**What stays open** (the rounds after the sum-check, which the interactive statement covers through
`CWYZ26_AffineBaseFoldSound`):

* the fold rounds' proximity errors per round. `[CWYZ26]` Theorem 4.10 bounds the bad coins of each
  fold (`N_j / q^2`, summed in `BinPcsShape.mcaNum`), but `CWYZ26_AffineBaseFoldSound` states only
  the union, a set `badFold` of whole fold tuples. A round-by-round bound needs, per fold round and
  for every prefix not yet bad, the fraction of that round's coins that make it bad; the
  hypothesis has to be restated per round (a predicate on prefixes, monotone, with a per-step
  count) before the fold rounds have a `FlipBound`;
* the last round (final polynomial, grinding word, queries): from a doomed state whose fold coins
  are not bad, the accepted queries are within `goodFib`, a `theta^queries` fraction
  (`fiber_queries_agreement_le`), which `CWYZ26_AffineBaseFoldSound` gives; it has its own coin set
  and is not counted here;
* the η and α rounds are one round here: `binPcs_ring_switch_bad` bounds the pair. The accounting
  (`binPcsRbrErrorPow`) charges them as two rounds, `l (K - 1) / q` and `319 l / q`; splitting
  needs the batching and ring-switch bad sets separately.
-/

namespace Dsig.Spine.OpeningRbr

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine
open Dsig.Piop.Twist (tuples countLive countLive_eq_filter_length rbr_count degSum degSum_const
  length_filter_mono)

/-! ## Round-by-round counting with adaptive messages -/

section Adaptive

variable {M C : Type}

/-- The transcript a prover strategy `P` makes along the coins: each round's message is `P` of the
coins before it (`done` the coins already drawn). -/
def transcriptOf (P : List C → M) (done : List C) : List C → List (M × C)
  | [] => []
  | c :: cs => (P done, c) :: transcriptOf P (done ++ [c]) cs

theorem transcriptOf_snoc (P : List C → M) :
    ∀ (cs done : List C) (c : C),
      transcriptOf P done (cs ++ [c]) = transcriptOf P done cs ++ [(P (done ++ cs), c)]
  | [], done, c => by simp [transcriptOf]
  | d :: cs, done, c => by
    simp only [List.cons_append, transcriptOf, transcriptOf_snoc P cs (done ++ [d]) c,
      List.append_assoc, List.nil_append]

theorem length_transcriptOf (P : List C → M) :
    ∀ (cs done : List C), (transcriptOf P done cs).length = cs.length
  | [], _ => rfl
  | _ :: cs, done => by simp [transcriptOf, length_transcriptOf P cs]

/-- **The flip bound with adaptive messages.** From every doomed prefix of fewer than `N` rounds,
whatever message comes next, at most `err i` of the coins in `S` make round `i`'s state live. -/
def FlipBound (S : List C) (state : List (M × C) → Bool) (N : Nat) (err : Nat → Nat) : Prop :=
  ∀ pref : List (M × C), pref.length < N → state pref = false → ∀ m : M,
    (S.filter fun c => state (pref ++ [(m, c)])).length ≤ err pref.length

/-- **Round-by-round counting for every strategy.** Under `FlipBound` from a doomed empty
transcript, every prover strategy `P` reaches a live state on at most `degSum err 0 N / |S|` of the
coin tuples. -/
theorem rbr_count_adaptive (S : List C) (state : List (M × C) → Bool) (N : Nat) (err : Nat → Nat)
    (hflip : FlipBound S state N err) (hdead : state [] = false) (P : List C → M) :
    ((tuples S N).filter fun cs => state (transcriptOf P [] cs)).length * S.length ≤
      degSum err 0 N * S.length ^ N := by
  have h := rbr_count S (fun cs => state (transcriptOf P [] cs)) err N
    (fun pref hlen hd => by
      have hf := hflip (transcriptOf P [] pref) (by rw [length_transcriptOf]; exact hlen) hd
        (P ([] ++ pref))
      rw [length_transcriptOf] at hf
      refine Nat.le_trans (Nat.le_of_eq ?_) hf
      congr 1
      exact List.filter_congr fun c _ => by rw [transcriptOf_snoc])
    N [] (by simp) hdead
  rw [countLive_eq_filter_length] at h
  simpa only [List.nil_append, List.length_nil] using h

end Adaptive

/-! ## The opening's state function -/

abbrev E := BinExt320

/-- A round's message: a lane table (read in round `0`) and a round message `(q, e)` (read in the
sum-check rounds). -/
abbrev Msg := (Nat → Nat → E) × (UniPoly E × UniPoly E)

/-- The message read where the prover sent none. -/
def noMsg : Msg := (fun _ _ => zero, (⟨[]⟩, ⟨[]⟩))

/-- The column checks of a lane table (`binPcsVerifyAt`'s `colsOk`). -/
def colsOkOf (claims : List (Claim E)) (laneEvals : Nat → Nat → E) : Bool :=
  (List.range claims.length).all fun i =>
    let cl := claims.getD i ([], zero)
    decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)

/-- The ring-switched claim of a lane table at `(η, α)` (`binPcsVerifyAt`'s `sig`). -/
def sigOf (K : Nat) (laneEvals : Nat → Nat → E) (η α : E) : E :=
  sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane K laneEvals η) k)) α

/-- The sum-check rounds' messages as `affRun`'s strategy: round `i`'s message is `msgs[i]`. -/
def roundsOf (msgs : List Msg) (y : List (E × E)) : UniPoly E × UniPoly E :=
  (msgs.getD y.length noMsg).2

/-- **The opening's state.** Doomed before round `0`. After round `0` (lane table `m0`, coins
`(η, α)`) and the sum-check rounds `rest`: live when `m0` passes the column checks and, for some
member `m`, the sum-check run on `rest`'s messages and coins from the ring-switched claim ends at
`m`'s true partial sum. -/
def openState (folds : Nat) (claims : List (Claim E)) (members : List BinPcsMember) :
    List (Msg × (E × E)) → Bool
  | [] => false
  | (m0, ηα) :: rest =>
    colsOkOf claims m0.1 && members.any fun m =>
      decide (affRun (roundsOf (rest.map Prod.fst)) folds [] (sigOf claims.length m0.1 ηα.1 ηα.2)
        (rest.map Prod.snd) = some (m.Tsum ηα.1 ηα.2 (rest.map Prod.snd)))

/-- `affRun` reads its strategy only at the prefixes it runs through. -/
theorem affRun_congr (P P' : List (E × E) → UniPoly E × UniPoly E) (folds : Nat) :
    ∀ (xs pref : List (E × E)) (c : E),
      (∀ y : List (E × E), y.length < pref.length + xs.length → P y = P' y) →
      affRun P folds pref c xs = affRun P' folds pref c xs
  | [], _, _, _ => rfl
  | x :: xs, pref, c, h => by
    have h0 : P pref = P' pref := h pref (by simp)
    simp only [affRun, h0]
    split
    · exact affRun_congr P P' folds xs (pref ++ [x]) _ fun y hy =>
        h y (by simp only [List.length_append, List.length_cons, List.length_nil] at hy ⊢; omega)
    · rfl

/-- The per-round counts: round `0` the ring switch, `l (K - 1 + 319) q` coin pairs; each
sum-check round `l · 2q`, with `l` members, `K` claims and `q = 2^320`. -/
def openErr (l K : Nat) (i : Nat) : Nat :=
  if i = 0 then l * ((K - 1 + 319) * 2 ^ 320) else l * (2 * 2 ^ 320)

/-- **The flip bound of the ring switch and the sum-check, with adaptive messages.** For claims on
`6 + wordVars` variables and list members that are honest and each false on some claim: from every
doomed prefix of at most `wordVars` rounds, whatever message the prover sends next, at most
`openErr` coin pairs make `openState` live. -/
theorem openState_flip (p : BinPcsShape) (claims : List (Claim E))
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars) (members : List BinPcsMember)
    (finalEval : List E → List E → E) (wEval : E → E → List E → E)
    (hhonest : ∀ m ∈ members, m.Honest p claims finalEval wEval)
    (hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) :
    FlipBound (coinPairs BinExt320.elems BinExt320.elems) (openState p.totalFolds claims members)
      (1 + p.wordVars) (openErr members.length claims.length) := by
  intro pref hlen hdead msg
  cases pref with
  | nil =>
    -- Round 0: the ring switch.
    simp only [List.nil_append, List.length_nil, openErr, ↓reduceIte]
    by_cases hcols : colsOkOf claims msg.1 = true
    · have hB : ∀ m ∈ members,
          (((coinPairs BinExt320.elems BinExt320.elems).filter fun c =>
            decide (sigOf claims.length msg.1 c.1 c.2 = m.Tsum c.1 c.2 [])).length * 1 ≤
            (claims.length - 1 + 319) * 2 ^ 320) := by
        intro m hm
        obtain ⟨bad, hbad, hout⟩ := binPcs_ring_switch_bad p.wordVars m.wTable claims hclLen msg.1
          (fun η α => m.Tsum η α []) (hhonest m hm).1 hcols (hfalse m hm)
        rw [Nat.mul_one]
        refine Nat.le_trans (length_filter_mono _ _ _ fun c _ hc => ?_) hbad
        cases hb : bad c with
        | true => rfl
        | false =>
          exact absurd (of_decide_eq_true hc) (hout c.1 c.2 (by simpa using hb))
      have h := length_filter_any_mul_le (coinPairs BinExt320.elems BinExt320.elems) members
        (fun m c => decide (sigOf claims.length msg.1 c.1 c.2 = m.Tsum c.1 c.2 [])) 1
        ((claims.length - 1 + 319) * 2 ^ 320) hB
      rw [Nat.mul_one] at h
      refine Nat.le_trans (length_filter_mono _ _ _ fun c _ hc => ?_) h
      simp only [openState, List.map_nil, affRun, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq, Option.some.injEq] at hc ⊢
      exact hc.2
    · rw [List.filter_eq_nil_iff.mpr fun c _ => by
        simp only [openState, Bool.and_eq_true, not_and]
        exact fun h => absurd h hcols]
      exact Nat.zero_le _
  | cons x rest =>
    obtain ⟨m0, η, α⟩ := x
    simp only [List.length_cons] at hlen
    have hrl : rest.length < p.wordVars := by omega
    simp only [List.length_cons, openErr, Nat.add_one_ne_zero, ↓reduceIte, List.cons_append]
    by_cases hcols : colsOkOf claims m0.1 = true
    · let coins := rest.map Prod.snd
      let sig := sigOf claims.length m0.1 η α
      let P' := roundsOf (rest.map Prod.fst ++ [msg])
      have hcl : coins.length = rest.length := List.length_map _
      -- The extended strategy agrees with the transcript's on the rounds already run.
      have hagree :
          affRun P' p.totalFolds [] sig coins = affRun (roundsOf (rest.map Prod.fst)) p.totalFolds [] sig coins :=
        affRun_congr _ _ _ coins [] sig fun y hy => by
          simp only [List.length_nil, Nat.zero_add, hcl] at hy
          simp only [P', roundsOf, List.getD_eq_getElem?_getD, List.getElem?_append_left
            (show y.length < (rest.map Prod.fst).length by rw [List.length_map]; exact hy)]
      have hdeadM : ∀ m ∈ members, affLive P' p.totalFolds (m.Tsum η α) sig coins = false := by
        intro m hm
        have hd := hdead
        simp only [openState, hcols, Bool.true_and, List.any_eq_false] at hd
        unfold affLive
        rw [hagree]
        exact decide_eq_false fun h => hd m hm (decide_eq_true h)
      have hB : ∀ m ∈ members,
          ((coinPairs BinExt320.elems BinExt320.elems).filter fun c =>
            affLive P' p.totalFolds (m.Tsum η α) sig (coins ++ [c])).length * 1 ≤
            2 * 2 ^ 320 := by
        intro m hm
        obtain ⟨_, _, hQ, hE, hsum, hstep, _⟩ := hhonest m hm
        rw [Nat.mul_one, ← BinExt320.length_elems]
        exact affine_flip_bound BinExt320.elems BinExt320.nodup_elems p.wordVars p.totalFolds
          (m.Tsum η α) (m.Q η α) (m.E η α) (hQ η α) (hE η α) (hsum η α) (hstep η α) P' sig coins
          (by rw [hcl]; exact hrl) (hdeadM m hm)
      have h := length_filter_any_mul_le (coinPairs BinExt320.elems BinExt320.elems) members
        (fun m c => affLive P' p.totalFolds (m.Tsum η α) sig (coins ++ [c])) 1 (2 * 2 ^ 320) hB
      rw [Nat.mul_one] at h
      refine Nat.le_trans (length_filter_mono _ _ _ fun c _ hc => ?_) h
      simp only [openState, List.map_append, List.map_cons, List.map_nil, Bool.and_eq_true] at hc
      exact hc.2
    · rw [List.filter_eq_nil_iff.mpr fun c _ => by
        simp only [openState, Bool.and_eq_true, not_and]
        exact fun h => absurd h hcols]
      exact Nat.zero_le _

theorem degSum_openErr_gen (l K w q : Nat) :
    degSum (fun i => if i = 0 then l * ((K - 1 + 319) * q) else l * (2 * q)) 0 (1 + w) =
      l * (K - 1 + 319 + 2 * w) * q := by
  rw [Nat.add_comm 1 w]
  show l * ((K - 1 + 319) * q) +
      degSum (fun i => if i = 0 then l * ((K - 1 + 319) * q) else l * (2 * q)) (0 + 1) w = _
  rw [degSum_const _ (l * (2 * q)) w (0 + 1) (fun i _ => by simp)]
  generalize K - 1 + 319 = a
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]

theorem degSum_openErr (l K w : Nat) :
    degSum (openErr l K) 0 (1 + w) = l * (K - 1 + 319 + 2 * w) * 2 ^ 320 :=
  degSum_openErr_gen l K w (2 ^ 320)

/-- **The ring switch and the sum-check, round by round, for every adaptive strategy.** Under the
hypotheses of `openState_flip`, every prover strategy `P` (its lane table and round messages as
functions of the coins before them) reaches a live `openState` after the ring switch and the
`wordVars` sum-check rounds on at most `l (K - 1 + 319 + 2 wordVars) / 2^320` of the coin
tuples. -/
theorem openState_count (p : BinPcsShape) (claims : List (Claim E))
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars) (members : List BinPcsMember)
    (finalEval : List E → List E → E) (wEval : E → E → List E → E)
    (hhonest : ∀ m ∈ members, m.Honest p claims finalEval wEval)
    (hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable))
    (P : List (E × E) → Msg) :
    let S2 := coinPairs BinExt320.elems BinExt320.elems
    ((tuples S2 (1 + p.wordVars)).filter fun cs =>
        openState p.totalFolds claims members (transcriptOf P [] cs)).length * S2.length ≤
      members.length * (claims.length - 1 + 319 + 2 * p.wordVars) * 2 ^ 320 *
        S2.length ^ (1 + p.wordVars) := by
  intro S2
  have h := rbr_count_adaptive S2 (openState p.totalFolds claims members) (1 + p.wordVars)
    (openErr members.length claims.length)
    (openState_flip p claims hclLen members finalEval wEval hhonest hfalse) rfl P
  have hsum := degSum_openErr members.length claims.length p.wordVars
  rw [hsum] at h
  exact h

#assert_std_axioms transcriptOf_snoc rbr_count_adaptive affRun_congr openState_flip openState_count

end Dsig.Spine.OpeningRbr
