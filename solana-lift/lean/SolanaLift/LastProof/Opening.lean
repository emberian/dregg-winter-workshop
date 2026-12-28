-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Opens
import Dsig.LastProof.Ext
import SolanaLift.LastProof.Verifier
import Dsig.ConcreteSecurity.Whir
import Dsig.Tooth

/-!
# `SolanaLift.LastProof.Opening` — the last proof's opening as an oracle protocol, and what is assumed of it

`Dsig.LastProof.opened_iff` reduces what `AcceptsH` takes as true of the table to one claim: `Σ_y W y · T y = v` over the
`2^n` cells, `n = 11 + k`. The program's opening (`SolanaLift.LastProof.Verifier`: `openingG`, `queriesF`, `closingG`) proves
such a claim about the table its commitment opens to. Here it is a public-coin protocol with its Merkle trees replaced by the
rows they commit to (`accepts`), the table a committed word is close to (`Close`), and the one named hypothesis on it
(`OpeningSound`).

**The words** (`encRow`). Round `i` commits to `2^{k_i}` Reed–Solomon words on the `2^{D_i}` powers of `ω D_i`, one for each
value of the first `k_i` unbound variables; a leaf is a row, symbol `b` of each. Word `b` of a table `T` of `m` variables is
the univariate polynomial whose coefficients are the monomial coefficients of the multilinear extension of `T (b + 2^k ·)`,
so its value at `y` is that extension at `(y, y^2, y^4, …)` (`powPt`). The first round's table is the proof's table of cells;
its symbols `27 .. 31` and `59 .. 63` are the circuit's fixed words, read from the tree whose commitment the program holds.

**The phases** (`phases`), each a message and a coin, in the program's order:

| phase | message | coin |
|---|---|---|
| `fold i j`, `j < k_i` | `(c0, c2)` of the round polynomial (`c1` is what makes `h(0) + h(1)` the claim) | `α`, the variable's value |
| `ood i`, rounds before the last | the next word, as its rows | `ζ`, its out-of-domain point |
| `query i` | the next word's value at `(ζ, ζ^2, …)`; in the last round the last table's `2^fin` coefficients | the proof-of-work word's ground bits and the `t_i` drawn places |
| `gam i`, rounds before the last | none | `g`, which adds the rows' combinations and the out-of-domain value to the claim |
| `fin j`, `j < fin` | `(c0, c2)` | `α` |

At a query the rows at the drawn places are combined by `eq(α, ·)` of the round's challenges; in the last round each must be
the last table at the place's point. At the end the claim must be `sent · weight`: `sent` the last table at the last
challenges (`mono`), `weight` the claim's weight table at all challenges (`mle W x`) plus each batch's out-of-domain and
query weights (`eqPow`). This is `closingG`'s check, with the weight `mle W x` that `mainG` computes in closed forms.

**The hypothesis** (`OpeningSound`): round-by-round soundness of this protocol, with each phase's bad coins counted by the
plan's own terms (`queriesOk`, `foldOk`, `separateOk`, the bounds `Plan.sound` checks): for any committed word, weight and
claim there are bad sets of coins, each a function of the transcript before it, such that an accepted transcript is of a
claim true of a table the word is close to, or drew a bad coin, or the trees had a SHA-256 collision.

**What is proved.**
* `query_term`: where a word agrees with no close table on more than the Johnson fraction of places, the query coins that
  pass the proof of work and land every place in the agreement are at most `2^-128` of all, from `queriesOk` alone.
* `plans_terms` supplies one list parameter for all three checks in each supported round.
  `msOf` computes the first common witness. `phase_count` applies all three checks to
  the actual challenge space, enumerating each element of the field exactly once.
* `opened_of_opening`: with the hypothesis and an oracle-accepted opening of the combined claim `combine γ (valuesH …)` with the
  weight `weightH`, `AcceptsH`'s `opened` holds of a close table, or a bad coin was drawn.
  This oracle result uses the actual field and plan, independently of Merkle binding.

**The remaining premise.** `OpeningRbr` supplies the list bound and reduces
`OpeningSound` for the supported plans to mutual correlated agreement on a line of interleaved
words. See its statement and citation for the exact threshold and exceptional set.
-/

namespace SolanaLift.LastProof.Opening

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.LastProof (Fits weightH wsum combine opened_iff valuesH truthsH CoinsH SentH Limbs)

set_option autoImplicit false

section Model

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- `(y, y^2, y^4, …)`, `n` coordinates. -/
def powPt (y : E) : Nat → List E
  | 0 => []
  | n + 1 => y :: powPt (CommRingOps.mul y y) n

/-- Symbol `b` of a row: word `b` of the table `T` of `k + dim` variables at `y`. -/
def encRow (T : Nat → E) (k dim : Nat) (y : E) : List E :=
  (List.range (2 ^ k)).map fun b => mle (fun j => T (b + 2 ^ k * j)) (powPt y dim)

/-- `Π_i ((1 - x_i) + y^(2^i) (2 x_i - 1))`: `eq` of `x` and the powers of `y`, the weight at `x` of a value at `y`. -/
def eqPow (y : E) : List E → E
  | [] => one
  | x :: xs => CommRingOps.mul (CommRingOps.add (CommRingOps.sub one x) (CommRingOps.mul y (CommRingOps.sub (CommRingOps.add x x) one))) (eqPow (CommRingOps.mul y y) xs)

/-- Monomial `j` at `x`: `Π_i (bit i of j ? x_i : 1)`. -/
def mono : List E → Nat → E
  | [], _ => one
  | x :: xs, j => CommRingOps.mul (if j % 2 = 1 then x else one) (mono xs (j / 2))

/-- The claim after a round sent as `(c0, c2)`: `c1 = claim - c0 - c0 - c2`, then `(c2 r + c1) r + c0` (`roundF 2`). -/
def step2 (claim c0 c2 r : E) : E :=
  CommRingOps.add (CommRingOps.mul (CommRingOps.add (CommRingOps.mul c2 r) (CommRingOps.sub (CommRingOps.sub (CommRingOps.sub claim c0) c0) c2)) r) c0

/-- What a batch adds: `((Σ_q g^q w_q) g + y) g` (`openingG`, and the same of the weights in `closingG`). -/
def batchTerm (g : E) (ws : List E) (y : E) : E := CommRingOps.mul (CommRingOps.add (CommRingOps.mul (UniPoly.evalCoeffs ws g) g) y) g

inductive Phase where
  | fold (i j : Nat)
  | ood (i : Nat)
  | query (i : Nat)
  | gam (i : Nat)
  | fin (j : Nat)
  deriving DecidableEq, Inhabited

open SolanaLift.LastProof in
/-- The phases of a plan's opening, in the order of its transcript. -/
def phases (p : Plan) : List Phase :=
  ((List.range p.rounds.length).flatMap fun i =>
    ((List.range (p.rounds[i]!).k).map (Phase.fold i)) ++
      (if i + 1 < p.rounds.length then [Phase.ood i, Phase.query i, Phase.gam i] else [Phase.query i])) ++
  (List.range p.fin).map Phase.fin

inductive Msg (E : Type) where
  | none
  | poly (c0 c2 : E)
  | word (rows : Nat → List E)
  | val (y : E)
  | final (cs : List E)

inductive Coin (E : Type) where
  | fe (x : E)
  /-- The proof-of-work word's ground bits, and the drawn places. -/
  | q (work : Nat) (places : List Nat)

/-- The verifier's state. -/
structure VSt (E : Type) where
  claim : E
  /-- The values of the variables bound so far. -/
  alpha : List E
  /-- The rows of the word of the round. -/
  word : Nat → List E
  /-- The next word, its out-of-domain point and value. -/
  next : Nat → List E
  zeta : E
  oodv : E
  /-- The round's rows combined, and their points. -/
  vals : List E
  pts : List E
  table : List E
  /-- Each round before the last: `g`, the out-of-domain point, the points, the variables bound before its next word. -/
  batches : List (E × E × List E × Nat)
  ok : Bool

open SolanaLift.LastProof in
/-- One phase. `root D` is the generator of the `2^D` points of a round's words. -/
def vstep (p : Plan) (root : Nat → E) (st : VSt E) : Phase → Msg E → Coin E → VSt E
  | .fold _ _, .poly c0 c2, .fe a => { st with claim := step2 st.claim c0 c2 a, alpha := st.alpha ++ [a] }
  | .fin _, .poly c0 c2, .fe a => { st with claim := step2 st.claim c0 c2 a, alpha := st.alpha ++ [a] }
  | .ood _, .word f, .fe z => { st with next := f, zeta := z }
  | .query i, m, .q w places =>
    let r := p.rounds[i]!
    let last := decide (i + 1 = p.rounds.length)
    let a := (st.alpha.drop (p.bound i)).take r.k
    let rowOk := places.all fun x => decide (x < 2 ^ r.D) && decide ((st.word x).length = 2 ^ r.k)
    let vals := places.map fun x => sumTo (fun b => CommRingOps.mul (eqTab a b) ((st.word x).getD b zero)) (2 ^ r.k)
    let pts := places.map fun x => ringPow (root r.D) x
    let shape := decide (w = 0) && decide (places.length = r.t) && rowOk
    match last, m with
    | false, .val y => { st with vals := vals, pts := pts, oodv := y, ok := st.ok && shape }
    | true, .final cs =>
      let agrees := (List.range places.length).all fun q => decide (vals.getD q zero = UniPoly.evalCoeffs cs (pts.getD q zero))
      let okv := st.ok && shape && decide (cs.length = 2 ^ p.fin) && agrees
      { st with vals := vals, pts := pts, table := cs, ok := okv }
    | _, _ => { st with ok := false }
  | .gam i, .none, .fe g =>
    let bs := st.batches ++ [(g, st.zeta, st.pts, p.bound (i + 1))]
    { st with claim := CommRingOps.add st.claim (batchTerm g st.vals st.oodv), word := st.next, batches := bs }
  | _, _, _ => { st with ok := false }

open SolanaLift.LastProof in
/-- **The opening accepts** the claim `Σ_y W y · T y = v` of the table its first word `f0` commits to, on the transcript
`tr`, a message and a coin for each phase. -/
def accepts (p : Plan) (root : Nat → E) (f0 : Nat → List E) (W : Nat → E) (v : E) (tr : List (Msg E × Coin E)) : Bool :=
  let st0 : VSt E := ⟨v, [], f0, fun _ => [], zero, zero, [], [], [], [], true⟩
  let st := ((phases p).zip tr).foldl (fun st pm => vstep p root st pm.1 pm.2.1 pm.2.2) st0
  let x := st.alpha
  let sent := sumTo (fun j => CommRingOps.mul (st.table.getD j zero) (mono (x.drop (p.bound p.rounds.length)) j)) (2 ^ p.fin)
  let weight := st.batches.foldl (fun w bt => CommRingOps.add w (batchTerm bt.1 (bt.2.2.1.map fun y => eqPow y (x.drop bt.2.2.2))
    (eqPow bt.2.1 (x.drop bt.2.2.2)))) (mle W x)
  st.ok && decide (tr.length = (phases p).length) && decide (x.length = p.n) && decide (CommRingOps.mul sent weight = st.claim)

open SolanaLift.LastProof in
/-- **The table `T` is close to the first word `f0`**: on at least the Johnson fraction `√ρ (1 + 1/(2m))` of the first
round's `2^D` places, `ρ = 2^-e`, the row is `T`'s; in whole numbers `a^2 (2m)^2 2^e ≥ (2m + 1)^2 2^(2D)`. -/
def Close (p : Plan) (root : Nat → E) (m : Nat) (f0 : Nat → List E) (T : Nat → E) : Prop :=
  let r := p.rounds[0]!
  let dim := p.n - r.k
  let a := (List.range (2 ^ r.D)).countP fun x => decide (f0 x = encRow T r.k dim (ringPow (root r.D) x))
  (2 * m + 1) ^ 2 * 2 ^ (2 * r.D) ≤ a ^ 2 * (2 * m) ^ 2 * 2 ^ (r.D - dim)

/-- The coins of a phase. `S` lists the field's elements. -/
def coinsOf (p : SolanaLift.LastProof.Plan) (S : List E) : Phase → List (Coin E)
  | .query i => (Dsig.ConcreteSecurity.Whir.groundChallenges p.grind
      (Dsig.ConcreteSecurity.words (2 ^ (p.rounds[i]!).D) (p.rounds[i]!).t)).map fun c => Coin.q c.1 c.2
  | _ => S.map Coin.fe

open SolanaLift.LastProof in
/-- The terms of round `i` at list parameter `m`: `l = m 2^e` words in the list, `dim` variables after its folds. -/
def roundE (p : Plan) (i : Nat) : Nat := (p.rounds[i]!).D - (p.n - p.bound (i + 1))

open SolanaLift.LastProof in
/-- **What each phase's bad coins may be**, by the plan's terms at the list parameters `ms`. A fold coin: at most
`(2^D (2m+1)^3 2^e + 9 m 2^e) / 3` of `|E|` (`foldOk`). An out-of-domain point for round `i`'s next word (round `i + 1`):
`l_{i+1}^2 2^(dim_i)`; a batching coin for round `i + 1`: `l_{i+1} (t_i + 2)` (together checked by `plans_next_sep`).
A query: within the proof of work and an agreement set of at most the Johnson fraction
(`queriesOk`). A last fold: at most `2`, the degree of its round polynomial. -/
def PhaseBound (p : Plan) (S : List E) (ms : Nat → Nat) (ph : Phase) (bad : Coin E → Bool) : Prop :=
  match ph with
  | .fold i _ =>
    let r := p.rounds[i]!
    (coinsOf p S ph).countP bad * 3 ≤ 2 ^ r.D * (2 * ms i + 1) ^ 3 * 2 ^ roundE p i + 9 * ms i * 2 ^ roundE p i
  | .ood i =>
    (coinsOf p S ph).countP bad ≤ (ms (i + 1) * 2 ^ roundE p (i + 1)) ^ 2 * 2 ^ (p.n - p.bound (i + 1))
  | .gam i =>
    let r := p.rounds[i]!
    (coinsOf p S ph).countP bad ≤ ms (i + 1) * 2 ^ roundE p (i + 1) * (r.t + 2)
  | .query i =>
    let r := p.rounds[i]!
    ∃ (good : Nat → Bool) (a : Nat), (List.range (2 ^ r.D)).countP good ≤ a ∧
      a ^ 2 * (2 * ms i) ^ 2 * 2 ^ roundE p i ≤ (2 * ms i + 1) ^ 2 * 2 ^ (2 * r.D) ∧
      ∀ w places, bad (Coin.q w places) = true → w = 0 ∧ places.all good = true
  | .fin _ => (coinsOf p S ph).countP bad ≤ 2

open SolanaLift.LastProof in
/-- **Named hypothesis: the last proof's opening is sound round by round** (WHIR, ePrint 2024/1586, on interleaved words,
with the Johnson-regime list and correlated-agreement bounds of ePrint 2026/2056 Thm 5.12). Over the field listed by `S`,
with the generators `root D` and the plan's list parameters `ms`: unless `collision` (two byte strings with one SHA-256,
which is what an accepted opening of a tree would need to show rows other than those committed), for every first word
`f0`, weight table `W` and claim `v` there are bad coins for each phase, each set a function of the transcript before it
and within `PhaseBound`, such that an accepted transcript is of a claim true of a table close to `f0`, or drew a bad coin. -/
def OpeningSound (p : Plan) (S : List E) (root : Nat → E) (ms : Nat → Nat) (collision : Prop) : Prop :=
  ¬ collision → ∀ (f0 : Nat → List E) (W : Nat → E) (v : E),
    ∃ bad : Nat → List (Msg E × Coin E) → Msg E → Coin E → Bool,
      (∀ tr, accepts p root f0 W v tr = true →
        (∃ T, Close p root (ms 0) f0 T ∧ wsum W T (2 ^ p.n) = v) ∨
        ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true) ∧
      ∀ i pre m, i < (phases p).length → PhaseBound p S ms ((phases p)[i]!) (bad i pre m)

end Model

/-! ## The terms are the plan's -/

open SolanaLift.LastProof in
/-- **The query term**: where the agreement set has at most the Johnson fraction of the places, the query coins that pass
the proof of work and land every place in it are at most `2^-128` of all, by `queriesOk`. -/
theorem query_term (D e m t g a : Nat) (good : Nat → Bool) (hm : 1 ≤ m) (hg : g ≤ 128)
    (hq : queriesOk e m t g = true) (ha : (List.range (2 ^ D)).countP good ≤ a)
    (hj : a ^ 2 * (2 * m) ^ 2 * 2 ^ e ≤ (2 * m + 1) ^ 2 * 2 ^ (2 * D)) :
    (Dsig.ConcreteSecurity.Whir.groundChallenges g (Dsig.ConcreteSecurity.words (2 ^ D) t)).countP
        (fun c => c.1 == 0 && c.2.all good) * 2 ^ 128 ≤
      (Dsig.ConcreteSecurity.Whir.groundChallenges g (Dsig.ConcreteSecurity.words (2 ^ D) t)).length := by
  have hgc := Dsig.ConcreteSecurity.Whir.groundChallenges_countP g (Dsig.ConcreteSecurity.words (2 ^ D) t)
    (fun l => l.all good)
  rw [hgc, Dsig.ConcreteSecurity.Whir.groundChallenges_length, Dsig.ConcreteSecurity.countP_all_words,
    Dsig.ConcreteSecurity.length_words]
  have hq' : (2 * m + 1) ^ (2 * t) * 2 ^ (2 * (128 - g)) ≤ 2 ^ (e * t) * (2 * m) ^ (2 * t) := of_decide_eq_true hq
  have sq (x t : Nat) : (x ^ 2) ^ t = (x ^ t) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have tw (x t : Nat) : x ^ (2 * t) = (x ^ t) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  have d2 : 2 ^ (2 * D) = (2 ^ D) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [d2] at hj
  have hMpos : 0 < 2 * m := by omega
  generalize hM : 2 * m = M at hj hq' hMpos
  generalize hB : 2 ^ D = B at hj
  have h1 := Nat.pow_le_pow_left hj t
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, sq, sq, sq, sq] at h1
  rw [tw, tw, tw, Nat.pow_mul] at hq'
  have key : ∀ (A M Q P Er Dd : Nat), 0 < M → 0 < Er → A ^ 2 * M ^ 2 * Er ≤ Q ^ 2 * Dd ^ 2 →
      Q ^ 2 * P ^ 2 ≤ Er * M ^ 2 → A * P ≤ Dd := by
    intro A M Q P Er Dd hM hE h1 h2
    have h3 : (A ^ 2 * P ^ 2) * (Er * M ^ 2) ≤ Dd ^ 2 * (Er * M ^ 2) :=
      calc (A ^ 2 * P ^ 2) * (Er * M ^ 2) = (A ^ 2 * M ^ 2 * Er) * P ^ 2 := by ac_rfl
        _ ≤ (Q ^ 2 * Dd ^ 2) * P ^ 2 := Nat.mul_le_mul_right _ h1
        _ = Dd ^ 2 * (Q ^ 2 * P ^ 2) := by ac_rfl
        _ ≤ Dd ^ 2 * (Er * M ^ 2) := Nat.mul_le_mul_left _ h2
    have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos hE (Nat.pow_pos hM))
    rw [← Nat.mul_pow] at h4
    exact (Nat.pow_le_pow_iff_left (by decide)).mp h4
  have h4 : a ^ t * 2 ^ (128 - g) ≤ B ^ t :=
    key _ _ _ _ _ _ (Nat.pow_pos hMpos) (Nat.pow_pos (Nat.pow_pos (by decide))) h1 hq'
  have hc : (List.range B).countP good ^ t ≤ a ^ t := by rw [← hB]; exact Nat.pow_le_pow_left ha t
  have e128 : 2 ^ 128 = 2 ^ (128 - g) * 2 ^ g := by rw [← Nat.pow_add, Nat.sub_add_cancel hg]
  rw [e128, ← Nat.mul_assoc, Nat.mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hc) h4)

open SolanaLift.LastProof in
/-- The fold term is at most `2^-128` of `|E| = p^6`, by `foldOk`. -/
theorem fold_bound_of_foldOk (D e m : Nat) (h : foldOk D e m = true) :
    2 ^ 128 * (2 ^ D * (2 * m + 1) ^ 3 * 2 ^ e + 9 * m * 2 ^ e) ≤ 3 * prime ^ 6 := by
  simpa [foldOk] using h

open SolanaLift.LastProof in
/-- The separation terms, together, are at most `2^-128` of `|E|`, by `separateOk`. -/
theorem separation_bound_of_separateOk (dim e m t : Nat) (h : separateOk dim e m t = true) :
    2 ^ 128 * ((m * 2 ^ e) ^ 2 * 2 ^ dim + m * 2 ^ e * (t + 2)) ≤ prime ^ 6 := by
  simpa [separateOk] using h

private def candidate (p : Plan) (i j : Nat) : Bool :=
  let m := j + 3
  let r := p.rounds[i]!
  queriesOk (roundE p i) m r.t p.grind && foldOk r.D (roundE p i) m &&
    separateOk (p.n - p.bound (i + 1) + r.k) (roundE p i) m r.t

/-- The first common witness of the plan's three tests, in the same order as
`Plan.roundOk`. The fallback is unreachable for every phase of a supported plan. -/
def msOf (p : Plan) (i : Nat) : Nat :=
  ((List.range 60).find? (candidate p i)).getD 0 + 3

/-- Each supported round has all three bounds at the *same computed* parameter. -/
theorem msOf_spec (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length) :
    3 ≤ msOf p i ∧ msOf p i ≤ 62 ∧
      queriesOk (roundE p i) (msOf p i) (p.rounds[i]!).t p.grind = true ∧
      foldOk (p.rounds[i]!).D (roundE p i) (msOf p i) = true ∧
      separateOk (p.n - p.bound (i + 1) + (p.rounds[i]!).k) (roundE p i) (msOf p i) (p.rounds[i]!).t = true := by
  have hs : p.sound = true := List.all_eq_true.mp plans_sound p hp
  simp only [Plan.sound, Bool.and_eq_true, List.all_eq_true] at hs
  have hw := hs.2 i (List.mem_range.mpr hi)
  simp only [Plan.roundOk, Bool.and_eq_true] at hw
  have hr : (List.range 60).any (candidate p i) = true := hw.2
  unfold msOf
  cases h : (List.range 60).find? (candidate p i) with
  | none =>
    obtain ⟨j, hj, good⟩ := List.any_eq_true.mp hr
    have := List.find?_eq_none.mp h j hj
    simp [good] at this
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have good := List.find?_some h
    simp only [candidate, Bool.and_eq_true] at good
    simp only [Option.getD_some]
    exact ⟨by omega, by omega, good.1.1, good.1.2, good.2⟩

/-- Every supported round has a common witness for its three tests. -/
theorem plans_terms (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length) :
    ∃ m, 3 ≤ m ∧ queriesOk ((p.rounds[i]!).D - (p.n - p.bound (i + 1))) m (p.rounds[i]!).t p.grind = true ∧
      foldOk (p.rounds[i]!).D ((p.rounds[i]!).D - (p.n - p.bound (i + 1))) m = true ∧
      separateOk (p.n - p.bound (i + 1) + (p.rounds[i]!).k) ((p.rounds[i]!).D - (p.n - p.bound (i + 1))) m
        (p.rounds[i]!).t = true := by
  obtain ⟨hm, _, h⟩ := msOf_spec p hp i hi
  exact ⟨msOf p i, hm, h⟩

/-- For every round transition `i → i + 1` in a supported plan, the next round's list size
`msOf p (i + 1) * 2^(roundE p (i + 1))` meets the `2^-128` OOD and batching separation bound
against round `i`'s `t_i` queries and `p.n - p.bound (i + 1)` remaining variables. -/
theorem plans_next_sep (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i + 1 < p.rounds.length) :
    separateOk (p.n - p.bound (i + 1)) (roundE p (i + 1)) (msOf p (i + 1)) (p.rounds[i]!).t = true := by
  have hall : plans.all (fun q => (List.range (q.rounds.length - 1)).all fun j =>
      separateOk (q.n - q.bound (j + 1)) (roundE q (j + 1)) (msOf q (j + 1)) (q.rounds[j]!).t) = true := by
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp hall p hp) i (List.mem_range.mpr (by omega))

/-- A single list parameter for the query test, the number of bad fold coins
and the *sum* of the bad out-of-domain and batching coin counts (using round `i + 1`'s list size).
The two predicates may depend on different transcript prefixes. -/
theorem plans_phase_counts {E : Type} (p : Plan) (hp : p ∈ plans) (i : Nat)
    (hi : i < p.rounds.length) (S : List E) :
    ∃ m, 3 ≤ m ∧ queriesOk (roundE p i) m (p.rounds[i]!).t p.grind = true ∧
      ∀ ms : Nat → Nat, ms i = m → (i + 1 < p.rounds.length → ms (i + 1) = msOf p (i + 1)) →
        (∀ j bad, PhaseBound p S ms (.fold i j) bad →
          2 ^ 128 * ((coinsOf p S (.fold i j)).countP bad) ≤ prime ^ 6) ∧
        (i + 1 < p.rounds.length →
          ∀ ood gam, PhaseBound p S ms (.ood i) ood → PhaseBound p S ms (.gam i) gam →
            2 ^ 128 * ((coinsOf p S (.ood i)).countP ood + (coinsOf p S (.gam i)).countP gam) ≤ prime ^ 6) := by
  obtain ⟨m, hm, hq, hf, _⟩ := plans_terms p hp i hi
  refine ⟨m, hm, hq, fun ms he he1 => ⟨?_, ?_⟩⟩
  · intro j bad hb
    have h := fold_bound_of_foldOk _ (roundE p i) _ hf
    simp only [PhaseBound, he] at hb
    have := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 128) hb) h
    omega
  · intro hi1 ood gam ho hg
    have h := separation_bound_of_separateOk _ _ _ _ (plans_next_sep p hp i hi1)
    simp only [PhaseBound, he1 hi1] at ho hg
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add ho hg)) h

/-! ## The actual challenge space -/

section Alphabet
open Dsig.LastProof.Ext (Fp Ext elems length_elems mem_elems nodup_elems)

private structure Enumeration (α : Type) (n : Nat) where
  items : List α
  count : items.length = n
  once : items.Nodup
  full : ∀ a, a ∈ items

private noncomputable def prependFp {α : Type} {n : Nat} (s : Enumeration α n) :
    Enumeration (Fp × α) (prime * n) where
  items := elems.flatMap fun x => s.items.map (Prod.mk x)
  count := by
    have aux (L : List Fp) : (L.flatMap fun x => s.items.map (Prod.mk x)).length = L.length * n := by
      induction L with
      | nil => simp
      | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
          s.count, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [aux, length_elems]
    rfl
  once := by
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr (s.once.imp fun h e => h (congrArg Prod.snd e))
    · refine nodup_elems.imp fun h u hu v hv e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact h (congrArg Prod.fst e)
  full := fun x => List.mem_flatMap.mpr ⟨x.1, mem_elems _, List.mem_map.mpr ⟨x.2, s.full _, rfl⟩⟩

private noncomputable def sextuples :
    Enumeration (Fp × Fp × Fp × Fp × Fp × Fp) (prime ^ 6) :=
  prependFp (prependFp (prependFp (prependFp (prependFp
    (⟨elems, length_elems, nodup_elems, mem_elems⟩ : Enumeration Fp prime)))))

private def asExt (x : Fp × Fp × Fp × Fp × Fp × Fp) : Ext :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

/-- The full field, with each coefficient ranging over the prime residues once. -/
noncomputable def alphabet : List Ext := sextuples.items.map asExt

theorem alphabet_length : alphabet.length = prime ^ 6 := by
  rw [alphabet, List.length_map, sextuples.count]

theorem alphabet_nodup : alphabet.Nodup := by
  apply List.pairwise_map.mpr
  exact sextuples.once.imp fun h e => h (congrArg (fun a : Ext => (a.c0, a.c1, a.c2, a.c3, a.c4, a.c5)) e)

theorem mem_alphabet (x : Ext) : x ∈ alphabet :=
  List.mem_map.mpr ⟨(x.c0, x.c1, x.c2, x.c3, x.c4, x.c5), sextuples.full _, rfl⟩

private theorem grind_bound (p : Plan) (hp : p ∈ plans) : p.grind ≤ 128 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show plans.all (fun q => decide (q.grind ≤ 128)) = true by decide +kernel) p hp)

private theorem round_phase_count (p : Plan) (hp : p ∈ plans) (i : Nat) (hi : i < p.rounds.length)
    (ph : Phase) (hph : (∃ j, ph = .fold i j) ∨ (i + 1 < p.rounds.length ∧ ph = .ood i) ∨
      ph = .query i ∨ (i + 1 < p.rounds.length ∧ ph = .gam i))
    (bad : Coin Ext → Bool) (hb : PhaseBound p alphabet (msOf p) ph bad) :
    2 ^ 128 * (coinsOf p alphabet ph).countP bad ≤ (coinsOf p alphabet ph).length := by
  obtain ⟨hm, _, hq, hf, _⟩ := msOf_spec p hp i hi
  rcases hph with ⟨j, rfl⟩ | ⟨hi1, rfl⟩ | rfl | ⟨hi1, rfl⟩
  · have fold := fold_bound_of_foldOk _ _ _ hf
    simp only [PhaseBound, coinsOf] at hb
    simp only [coinsOf, List.length_map, alphabet_length]
    have := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 128) hb) fold
    omega
  · have sep := separation_bound_of_separateOk _ _ _ _ (plans_next_sep p hp i hi1)
    simp only [PhaseBound, coinsOf] at hb
    simp only [coinsOf, List.length_map, alphabet_length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.le_add_right _ _))) sep
  · obtain ⟨good, a, ha, hj, hbad⟩ := hb
    have bound := query_term (p.rounds[i]!).D _ _ _ _ a good (by omega) (grind_bound p hp) hq ha hj
    rw [Nat.mul_comm]
    simp only [coinsOf, List.countP_map, List.length_map]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) bound
    intro c _ hc
    obtain ⟨hw, hgood⟩ := hbad c.1 c.2 hc
    simp [hw, hgood]
  · have sep := separation_bound_of_separateOk _ _ _ _ (plans_next_sep p hp i hi1)
    simp only [PhaseBound, coinsOf] at hb
    simp only [coinsOf, List.length_map, alphabet_length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.le_add_left _ _))) sep

/-- For every phase the designated bad set takes at most a `2^-128`
fraction of the actual challenge space. This is a count for uniform
public coins, with no distributional assertion about hashes. -/
theorem phase_count (p : Plan) (hp : p ∈ plans) (ph : Phase) (hph : ph ∈ phases p)
    (bad : Coin Ext → Bool) (hb : PhaseBound p alphabet (msOf p) ph bad) :
    2 ^ 128 * (coinsOf p alphabet ph).countP bad ≤ (coinsOf p alphabet ph).length := by
  rcases List.mem_append.mp hph with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    refine round_phase_count p hp i (List.mem_range.mp hi) ph ?_ bad hb
    rcases List.mem_append.mp h with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨j, rfl⟩
    · right
      split at h <;> rename_i hlt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with rfl | rfl | rfl
        · exact .inl ⟨hlt, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨hlt, rfl⟩)
      · exact .inr (.inl h)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    simp only [PhaseBound, coinsOf] at hb
    simp only [coinsOf, List.length_map, alphabet_length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (by decide +kernel)

/-- A set marking every coin as bad cannot satisfy the bound at any phase. -/
#tooth tooth_all_bad : ∀ (p : Plan), p ∈ plans → ∀ ph ∈ phases p,
    ¬ PhaseBound p alphabet (msOf p) ph (fun _ => true) := by
  intro p hp ph hph h
  have hc := phase_count p hp ph hph _ h
  rw [List.countP_true] at hc
  have pos : 0 < (coinsOf p alphabet ph).length := by
    cases ph <;> simp only [coinsOf, List.length_map, alphabet_length,
      Dsig.ConcreteSecurity.Whir.groundChallenges_length, Dsig.ConcreteSecurity.length_words]
    all_goals first | exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
                    | exact Nat.pow_pos (by decide)
  omega

end Alphabet

/-! ## What the opening gives `AcceptsH` -/

section Use

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

open SolanaLift.LastProof in
/-- Oracle acceptance for this first word, weight and combined claim gives
`AcceptsH`'s `opened` of a close table, a bad coin on that same transcript or
a collision. A machine application must first identify the word and decode
an accepting transcript from the verifier input. -/
theorem opening_reduction (p : Plan) (S : List E) (root : Nat → E) (ms : Nat → Nat) (collision : Prop)
    (H : OpeningSound p S root ms collision) {k nch : Nat} {pub : Nat → Limbs} {cols : Option (Nat × Nat)} {c : CoinsH E}
    (sent : SentH E) (hf : Fits k nch cols c) (hn : p.n = 11 + k) (f0 : Nat → List E) :
    collision ∨ ∃ bad : Nat → List (Msg E × Coin E) → Msg E → Coin E → Bool,
      (∀ i pre m, i < (phases p).length → PhaseBound p S ms ((phases p)[i]!) (bad i pre m)) ∧
      ∀ tr, accepts p root f0 (weightH k nch cols c) (combine c.gamma (valuesH nch pub cols c sent)) tr = true →
        (∃ T, Close p root (ms 0) f0 T ∧
          combine c.gamma (valuesH nch pub cols c sent) = combine c.gamma (truthsH k nch T cols c)) ∨
        ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true := by
  by_cases hc : collision
  · exact .inl hc
  · right
    obtain ⟨bad, hacc, hb⟩ := H hc f0 (weightH k nch cols c) (combine c.gamma (valuesH nch pub cols c sent))
    refine ⟨bad, hb, fun tr ht => ?_⟩
    rcases hacc tr ht with ⟨T, hT, hw⟩ | hbad
    · refine .inl ⟨T, hT, ?_⟩
      rw [opened_iff sent hf T, ← hn]
      exact hw.symm
    · exact .inr hbad

/-- Appending even one message and coin to an accepted transcript fails. -/
#tooth tooth_extra_phase : ∀ {p : Plan} {root : Nat → E} {f0 : Nat → List E} {W : Nat → E}
    {v : E} {tr : List (Msg E × Coin E)}, accepts p root f0 W v tr = true →
    ∀ x, accepts p root f0 W v (tr ++ [x]) ≠ true := by
  intro p root f0 W v tr good x extra
  have length (xs : List (Msg E × Coin E)) (h : accepts p root f0 W v xs = true) :
      xs.length = (phases p).length := by
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have l := length _ good
  have l' := length _ extra
  rw [List.length_append, l, List.length_singleton] at l'
  omega

end Use

open Dsig.LastProof.Ext (Ext)

/-- The field generators used by the emitted verifier. -/
def generators (d : Nat) : Ext := natToRing (root d)

/-- A supported plan's oracle opening, with the field, roots and all list
parameters fixed. At this layer the oracle supplies the very words opened,
so WHIR has no Merkle escape clause. SHA-256 collisions are handled where
the byte-level openings are bound to these words. The bad sets are chosen
before the transcript, and the count is for every prefix and message. -/
theorem opened_of_opening (p : Plan) (hp : p ∈ plans)
    (H : OpeningSound p alphabet generators (msOf p) False)
    {pub : Nat → Limbs} {c : CoinsH Ext} (sent : SentH Ext) (hf : Fits p.k p.nch p.cols c)
    (f0 : Nat → List Ext) :
    ∃ bad : Nat → List (Msg Ext × Coin Ext) → Msg Ext → Coin Ext → Bool,
      (∀ i pre m, i < (phases p).length →
        let cs := coinsOf p alphabet ((phases p)[i]!)
        PhaseBound p alphabet (msOf p) ((phases p)[i]!) (bad i pre m) ∧
          2 ^ 128 * cs.countP (bad i pre m) ≤ cs.length) ∧
      ∀ tr, accepts p generators f0 (weightH p.k p.nch p.cols c)
        (combine c.gamma (valuesH p.nch pub p.cols c sent)) tr = true →
        (∃ T, Close p generators (msOf p 0) f0 T ∧
          combine c.gamma (valuesH p.nch pub p.cols c sent) = combine c.gamma (truthsH p.k p.nch T p.cols c)) ∨
        ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true := by
  obtain ⟨bad, hb, ha⟩ := (opening_reduction (pub := pub) p alphabet generators (msOf p) False
    H sent hf rfl f0).resolve_left id
  refine ⟨bad, fun i pre m hi => ⟨hb i pre m hi, ?_⟩, ha⟩
  apply phase_count p hp _ _ _ (hb i pre m hi)
  rw [getElem!_def, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

end SolanaLift.LastProof.Opening

#assert_std_axioms SolanaLift.LastProof.Opening.query_term SolanaLift.LastProof.Opening.fold_bound_of_foldOk
  SolanaLift.LastProof.Opening.separation_bound_of_separateOk SolanaLift.LastProof.Opening.plans_terms SolanaLift.LastProof.Opening.opened_of_opening
  SolanaLift.LastProof.Opening.plans_phase_counts SolanaLift.LastProof.Opening.tooth_extra_phase
#assert_std_axioms SolanaLift.LastProof.Opening.msOf_spec SolanaLift.LastProof.Opening.plans_next_sep
  SolanaLift.LastProof.Opening.alphabet_length
  SolanaLift.LastProof.Opening.alphabet_nodup SolanaLift.LastProof.Opening.mem_alphabet
  SolanaLift.LastProof.Opening.phase_count SolanaLift.LastProof.Opening.tooth_all_bad
  SolanaLift.LastProof.Opening.opening_reduction
