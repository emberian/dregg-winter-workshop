import Dsig.ConcreteSecurity.Frac
import Dsig.ConcreteSecurity.Counting

/-!
# WHIR schedules: round-by-round error terms as exact fractions

This file mirrors the soundness calculator `crates/dsig-whir/src/schedule.rs`. A `Schedule` is
the data the protocol depends on (per round: fold size, domain, code dimension, queries,
out-of-domain samples). `terms` lists the calculator's round-by-round error terms as exact
fractions over the true field size `|E| = p^5`, `p = 2^61 - 2^54 + 1`, and `check` decides, in
`Nat` arithmetic, that every term is at most `budget k`, the largest round-by-round error for
which the QROM envelope at `2^64` queries is at most `2^-128`.

## What is proved and what is assumed

Proved here: the arithmetic. For a schedule with `check s = true`, every fraction in `terms s`
is at most `budget (kBound s)`, which is below `2^-264`, and the envelope evaluated at that
budget is at most `2^-128`.

Assumed, as explicit hypotheses about the uninterpreted quantities of `Unmodelled` (Reed-Solomon
codes, the WHIR protocol and quantum adversaries are not modelled in this development):

* `BCIKS20_Thm1_4_UniqueDecoding`, `BCIKS20_Thm1_5_Johnson`, `DKT26_Thm5_12_JohnsonLinear_Preprint`:
  list size and mutual correlated agreement error of Reed-Solomon codes in a proximity regime;
* `ACFY24_Thm5_2_RbrTerms`: the WHIR round-by-round soundness error is at most the largest of
  `terms`, given list sizes and correlated agreement errors of the round codes;
* `CDHZ25_QromEnvelope`: the QROM soundness error of the compiled argument from its
  round-by-round error;
* `RomEnvelope_AsStated`: the classical random-oracle analogue.

Each formula is transcribed from the module documentation of `schedule.rs`, which cites the
papers; none is checked against the papers here. `Unmodelled.zero` shows only that the hypotheses
are jointly consistent.

Related, not linked: `Dsig.Piop.Core` defines round-by-round errors of its own public-coin
protocols as counts (`schwartzZippel_roots_le_deg` and the `RatProb` errors built on it), and
`Dsig.Crypto.StraightLineExtractor` proves an agreement-count bound for polynomials. `Unmodelled`
is not connected to either. The one term proved from a count here is the query term
(`query_term_count`).

Square roots: the Johnson regimes use `sqrt rho`. Here `sLo` and `sHi` are fractions with
`sLo^2 ≤ rho ≤ sHi^2`, and the analysis distance is `1 - sHi (1 + j / 1024)`, at most the
calculator's `1 - sqrt rho (1 + j / 1024)`; the list and agreement bounds are the calculator's
for `eta = sqrt rho * j / 1024`, with `rho^(3/2)` replaced by the smaller `rho * sLo`.
-/

-- OPEN: not covered by this file or by `WhirShipped`:
--  * The link from `Unmodelled.rbr`, `qrom`, `rom` to the protocol: no model of the WHIR
--    verifier or of its compiled argument defines them, and `ACFY24_Thm5_2_RbrTerms`,
--    `CDHZ25_QromEnvelope` and `RomEnvelope_AsStated` are the only constraints on them. A bound
--    such as `rbr ≤ 2^-264` is the exact arithmetic of the formula those hypotheses assume, not
--    a property of the verifier in `crates/dsig-whir/src/verifier.rs`. Reed-Solomon codes are
--    modelled in `lean-real` (`DsigReal.ReedSolomon`), where every list-size bound the three
--    regimes use is proved (unique decoding, the Johnson bound) and the agreement errors are named
--    hypotheses about defined codes: `BCIKS20_Thm4_1` (unique decoding; its proof needs
--    Berlekamp-Welch over `F(Z)` and the corrected Polishchuk-Spielman lemma),
--    `BCGM25_L9_3_JohnsonMca` and `DKT26_Thm5_12_JohnsonLinearMca_Preprint`. None is proved.
--  * `Regime::ChaiFan` (no call site selects it).
--  * The sponge terms `qipm_sponge_collision_bits`, `qipm_sponge_preimage_bits` and
--    `qrom_cpo_bits` of `schedule.rs` (used there in tests only).
--  * Schedules for `n` outside `7..30`, fold factors other than the default, targets other than
--    128 bits.
--  * The shape conditions of `Schedule::from_plan` (final variables in `2..=8`, domain larger
--    than the fold, two-adicity) and the proof-size bound.
--  * Zero knowledge: the blinding cells and `ZK_OOD` are mirrored as data; hiding is not stated.

namespace Dsig.ConcreteSecurity.Whir

open Dsig.ConcreteSecurity

/-! ## Field and constants -/

/-- `p = 2^61 - 2^54 + 1` (`dsig_field::fp::P`). -/
def fieldP : Nat := 2 ^ 61 - 2 ^ 54 + 1
/-- `|E| = p^5`. -/
def fieldE : Nat := fieldP ^ 5

theorem fieldE_pos : 0 < fieldE := by decide

/-- `MAX_CLAIMS`. -/
def maxClaims : Nat := 2 ^ 16
/-- `ZK_OOD`. -/
def zkOod : Nat := 2
/-- `log2` of the adversary's query budget (`LOG_QUERY_BUDGET`). -/
def logQueryBudget : Nat := 64
/-- Target QROM bits (`DEFAULT_TARGET_BITS`). -/
def targetBits : Nat := 128

/-- `x / |E|`. -/
def overE (x : Nat) : Frac := ⟨x, fieldE, fieldE_pos⟩

/-! ## Schedules -/

inductive Regime
  | uniqueDecoding
  | johnson
  | johnsonLinear
  deriving DecidableEq, Repr

/-- One WHIR round (`RoundSpec`): the oracle on `2^logDomain` points with code dimension `dim`
is folded by `2^fold` and queried `queries` times; `oodNext` out-of-domain samples of the next
oracle. `eta` is the numerator `j` of `eta = sqrt rho * j / 1024` (Johnson regimes; `0`
otherwise); it is an analysis parameter, not protocol data. -/
structure Round where
  fold : Nat
  logDomain : Nat
  dim : Nat
  queries : Nat
  oodNext : Nat
  eta : Nat
  deriving DecidableEq, Repr

structure Schedule where
  regime : Regime
  numVars : Nat
  zk : Bool
  ood0 : Nat
  rounds : List Round
  deriving DecidableEq, Repr

/-- `ceil (x / 2^k)`. -/
def ceilDivPow2 (x k : Nat) : Nat := (x + 2 ^ k - 1) / 2 ^ k

/-- `ceil (a / b)`, and `0` when `b = 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Rates of the codes met while folding by `2^0, ..., 2^k`, the largest kept (`max_rate`). -/
def maxRateAux (dim logDomain : Nat) : Nat → Frac
  | 0 => ⟨dim, 2 ^ logDomain, Nat.pow_pos (by decide)⟩
  | j + 1 => Frac.max (maxRateAux dim logDomain j)
      ⟨ceilDivPow2 dim (j + 1), 2 ^ (logDomain - (j + 1)), Nat.pow_pos (by decide)⟩

/-- The rate a round is analysed at. -/
def rate (r : Round) : Frac := maxRateAux r.dim r.logDomain r.fold

/-! ## Proximity parameters per regime -/

/-- Agreement fraction `1 - delta`, list size bound, and bounds on the mutual correlated
agreement error on the round's domain and on its folded domain. -/
structure Rad where
  theta : Frac
  list : Nat
  mca : Frac
  mcaFolded : Frac

/-- Unique decoding: `1 - delta = (1 + rho) / 2`. -/
def udTheta (rho : Frac) : Frac := ⟨rho.num + rho.den, 2 * rho.den, Nat.mul_pos (by decide) rho.pos⟩
/-- Unique decoding: `err* = n / |E|` on `n = 2^d` points. -/
def udMca (d : Nat) : Frac := overE (2 ^ d)

/-- Bitwise integer square root: `fuel` bits from the top. -/
def isqrtAux (x : Nat) : Nat → Nat → Nat
  | 0, r => r
  | b + 1, r => isqrtAux x b (if (r + 2 ^ b) * (r + 2 ^ b) ≤ x then r + 2 ^ b else r)

def isqrt (x : Nat) : Nat := isqrtAux x (x.log2 / 2 + 1) 0

/-- A fraction at most `sqrt rho` (certified by `roundCert`, not by this definition). -/
def sqrtLo (rho : Frac) : Frac :=
  ⟨isqrt (rho.num * rho.den * 2 ^ 128), rho.den * 2 ^ 64, Nat.mul_pos rho.pos (Nat.pow_pos (by decide))⟩
/-- A fraction at least `sqrt rho` (certified by `roundCert`). -/
def sqrtHi (rho : Frac) : Frac :=
  ⟨isqrt (rho.num * rho.den * 2 ^ 128) + 1, rho.den * 2 ^ 64, Nat.mul_pos rho.pos (Nat.pow_pos (by decide))⟩

/-- Johnson regimes: `1 - delta = s (1 + j / 1024)` for `s ≥ sqrt rho`. -/
def johnsonTheta (sHi : Frac) (j : Nat) : Frac := ⟨sHi.num * (1024 + j), sHi.den * 1024, Nat.mul_pos sHi.pos (by decide)⟩
/-- Johnson list size `ceil (1 / (2 eta sqrt rho)) = ceil (512 / (j rho))`. -/
def johnsonList (rho : Frac) (j : Nat) : Nat := ceilDiv (512 * rho.den) (j * rho.num)
/-- `m = max (ceil (sqrt rho / (2 eta)), 3) = max (ceil (512 / j), 3)`. -/
def johnsonM (j : Nat) : Nat := Nat.max (ceilDiv 512 j) 3
/-- `[BCIKS20]` Theorem 1.5 shape: `(m + 1/2)^7 n^2 / (3 rho^(3/2) |E|)` on `n = 2^d` points,
with `rho^(3/2)` replaced by `rho * sLo`, `sLo ≤ sqrt rho`. -/
def johnsonMca (d : Nat) (rho sLo : Frac) (j : Nat) : Frac :=
  Frac.ofDiv ((2 * johnsonM j + 1) ^ 7 * (2 ^ d) ^ 2 * rho.den * sLo.den)
    (2 ^ 7 * 3 * rho.num * sLo.num * fieldE)
/-- Linear-`n` form: `(8/3) n (m + 1/2)^3 / (rho |E|)` on `n = 2^d` points. -/
def johnsonLinearMca (d : Nat) (rho : Frac) (j : Nat) : Frac :=
  Frac.ofDiv ((2 * johnsonM j + 1) ^ 3 * 2 ^ d * rho.den) (3 * rho.num * fieldE)

/-- The proximity parameters the calculator uses for a round. -/
def radOf (regime : Regime) (r : Round) : Rad :=
  let rho := rate r
  match regime with
  | .uniqueDecoding => ⟨udTheta rho, 1, udMca r.logDomain, udMca (r.logDomain - r.fold)⟩
  | .johnson =>
    ⟨johnsonTheta (sqrtHi rho) r.eta, johnsonList rho r.eta,
      johnsonMca r.logDomain rho (sqrtLo rho) r.eta, johnsonMca (r.logDomain - r.fold) rho (sqrtLo rho) r.eta⟩
  | .johnsonLinear =>
    ⟨johnsonTheta (sqrtHi rho) r.eta, johnsonList rho r.eta,
      johnsonLinearMca r.logDomain rho r.eta, johnsonLinearMca (r.logDomain - r.fold) rho r.eta⟩

/-- The side conditions of the proximity hypotheses for a round, as a decidable check. -/
def roundCert (regime : Regime) (r : Round) : Bool :=
  let rho := rate r
  match regime with
  | .uniqueDecoding => decide (0 < rho.num) && decide (rho.num < rho.den)
  | .johnson | .johnsonLinear =>
    decide (0 < rho.num) && decide (sqrtLo rho * sqrtLo rho ≤ rho) && decide (rho ≤ sqrtHi rho * sqrtHi rho)
      && decide (0 < (sqrtLo rho).num) && decide (1 ≤ r.eta) && decide (r.eta < 1024)
      && decide (johnsonTheta (sqrtHi rho) r.eta < 1)

/-! ## Round-by-round terms -/

/-- Out-of-domain term `l^2 / 2 * (D / |E|)^s`; absent (zero) when the list size is at most 1. -/
def oodTerm (list dim samples : Nat) : Frac :=
  if list ≤ 1 then 0 else ⟨list ^ 2 * dim ^ samples, 2 * fieldE ^ samples, Nat.mul_pos (by decide) (Nat.pow_pos fieldE_pos)⟩

/-- Claim combination `l (c + s) / |E|` with `c = MAX_CLAIMS`. -/
def combineTerm (list ood0 : Nat) : Frac := overE (list * (maxClaims + ood0))

/-- Sumcheck / fold variable: `3 l / |E| + err*`. -/
def foldTerm (x : Rad) : Frac := overE (3 * x.list) + x.mca

/-- Mask line (zero-knowledge, round 0): `err*` on the folded domain plus `(l + 1) / |E|`. -/
def maskTerm (x : Rad) : Frac := x.mcaFolded + overE (x.list + 1)

/-- Shift queries: `(1 - delta)^t + l' (t + s' + 1) / |E|`. -/
def shiftTerm (x : Rad) (r : Round) (nextList : Nat) : Frac :=
  x.theta ^ r.queries + overE (nextList * (r.queries + r.oodNext + 1))

/-- Final queries: `(1 - delta)^t`. -/
def finalTerm (x : Rad) (r : Round) : Frac := x.theta ^ r.queries

/-- Terms of the rounds from a given one on; `first` marks round 0. -/
def roundsTerms (zk : Bool) : Bool → List (Round × Rad) → List Frac
  | _, [] => []
  | first, [p] =>
    List.replicate p.1.fold (foldTerm p.2) ++ (if zk && first then [maskTerm p.2] else [])
      ++ [finalTerm p.2 p.1]
  | first, p :: q :: rest =>
    List.replicate p.1.fold (foldTerm p.2) ++ (if zk && first then [maskTerm p.2] else [])
      ++ [oodTerm q.2.list q.1.dim p.1.oodNext, shiftTerm p.2 p.1 q.2.list]
      ++ roundsTerms zk false (q :: rest)

/-- Every round-by-round term of a schedule, for given proximity parameters per round. -/
def termsWith (s : Schedule) (rads : List Rad) : List Frac :=
  match s.rounds.zip rads with
  | [] => []
  | p :: rest =>
    [oodTerm p.2.list p.1.dim s.ood0, combineTerm p.2.list s.ood0] ++ roundsTerms s.zk true (p :: rest)

/-- The proximity parameters of every round in the schedule's regime. -/
def rads (s : Schedule) : List Rad := s.rounds.map (radOf s.regime)

/-- The calculator's round-by-round terms. -/
def terms (s : Schedule) : List Frac := termsWith s (rads s)

/-- **The query term as a count.** Of the `n^t` ways to draw `t` query positions from a domain
of `n` points, exactly `a^t` land in an agreement set of `a` points every time; when
`a / n ≤ theta` that is at most a `theta^t` fraction. This is the `(1 - delta)^t` of
`shiftTerm` and `finalTerm` for a word at relative distance at least `delta = 1 - theta` from
the code; the rest of those terms is covered by `ACFY24_Thm5_2_RbrTerms`, not by this count. -/
theorem query_term_count (n t : Nat) (agree : Nat → Bool) (theta : Frac)
    (h : (List.range n).countP agree * theta.den ≤ theta.num * n) :
    (words n t).countP (fun w => w.all agree) * theta.den ^ t ≤ theta.num ^ t * n ^ t := by
  rw [countP_all_words, ← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h t

/-! ## The envelopes -/

/-- Numerator of the envelope slack over `10^6`: `slack = 1.016071 ≥ 2^0.023`. -/
def slackNum : Nat := 1016071
def slack : Frac := ⟨slackNum, 10 ^ 6, by decide⟩

/-- `slack ≥ 2^0.023`, as `slack^1000 ≥ 2^23`. -/
theorem slack_pow : 2 ^ 23 * (10 ^ 6) ^ 1000 ≤ slackNum ^ 1000 := by decide +kernel

/-- `2^0.023 (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^400)` with `t = 2^logT`, `2^0.023`
rounded up to `slack`. -/
def qromEnvelope (logT k : Nat) (eps : Frac) : Frac :=
  slack * (((320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) : Nat) : Frac) * eps
    + ⟨6380 * (2 ^ logT) ^ 3, 2 ^ 400, Nat.pow_pos (by decide)⟩)

/-- `t eps + 4 t^2 / 2^400` with `t = 2^logT`. -/
def romEnvelope (logT : Nat) (eps : Frac) : Frac :=
  ((2 ^ logT : Nat) : Frac) * eps + ⟨4 * (2 ^ logT) ^ 2, 2 ^ 400, Nat.pow_pos (by decide)⟩

/-- The largest round-by-round error for which `qromEnvelope 64 k` is at most `2^-128`:
`(10^6 2^-128 / slackNum - 6380 t^3 / 2^400) / (320 (t + k + 1)(t + k))`, `t = 2^64`. -/
def budget (k : Nat) : Frac :=
  ⟨10 ^ 6 * 2 ^ (400 - targetBits) - 6380 * (2 ^ logQueryBudget) ^ 3 * slackNum,
    slackNum * 2 ^ 400 * 320 * ((2 ^ logQueryBudget + k + 1) * (2 ^ logQueryBudget + k)),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)))⟩

/-- `challenge_round_bound`: the bound on challenge rounds the calculator sizes the target with. -/
def kBound (s : Schedule) : Nat :=
  2 + (s.rounds.map (·.fold)).sum + s.zk.toNat + 3 * s.rounds.length

/-- `challenge_rounds`: the challenge rounds of the schedule. -/
def challengeRounds (s : Schedule) : Nat :=
  (if 0 < s.ood0 then 1 else 0) + 1 + s.zk.toNat
    + (s.rounds.map fun r => r.fold + (if 0 < r.oodNext then 1 else 0) + 2).sum

def verifierQueries (s : Schedule) : Nat := (s.rounds.map (·.queries)).sum

/-- Deepest Merkle tree: `max (logDomain - fold)`. -/
def maxDepth (s : Schedule) : Nat := (s.rounds.map fun r => r.logDomain - r.fold).foldl Nat.max 0

/-- The hypotheses of the QROM envelope on the schedule's shape. -/
def sideOk (s : Schedule) : Bool :=
  decide (challengeRounds s < 2 ^ 9) && decide (verifierQueries s + challengeRounds s ≤ 2 ^ 15)
    && decide (maxDepth s ≤ 28)

/-- Every term is at most the budget. -/
def termsOk (s : Schedule) : Bool := (terms s).all fun t => decide (t ≤ budget (kBound s))

/-- Everything the bounds below need from a schedule, decided in `Nat` arithmetic. -/
def check (s : Schedule) : Bool :=
  s.rounds.all (roundCert s.regime) && termsOk s && sideOk s
    && decide (budget (kBound s) ≤ Frac.twoNeg 264)
    && decide (qromEnvelope logQueryBudget (challengeRounds s) (budget (kBound s)) ≤ Frac.twoNeg targetBits)
    && decide (romEnvelope logQueryBudget (budget (kBound s)) ≤ Frac.twoNeg 200)

/-! ## The quantities this development does not define, and the hypotheses about them -/

/-- **Uninterpreted quantities.** Nothing in this development defines Reed-Solomon codes, the
WHIR interactive oracle proof or its compiled argument; these fields stand for:

* `list d rho theta`: the largest number of codewords of a Reed-Solomon code over `E` of rate
  at most `rho` on a domain of `2^d` points within relative distance `1 - theta` of one word;
* `mca d rho theta`: the least `err*` for which that code has mutual correlated agreement at
  relative distance `1 - theta`, that is the largest fraction of bad challenges;
* `rbr s`: the round-by-round soundness error of the WHIR IOP run with schedule `s`;
* `qrom s logT`: the soundness error of the compiled non-interactive argument against an
  adversary making `2^logT` quantum random-oracle queries;
* `rom s logT`: the same against `2^logT` classical queries.

`rbr`, `qrom` and `rom` are not tied to any model of the protocol: the named hypotheses below are
the only constraints on them. -/
structure Unmodelled where
  list : Nat → Frac → Frac → Nat
  mca : Nat → Frac → Frac → Frac
  rbr : Schedule → Frac
  qrom : Schedule → Nat → Frac
  rom : Schedule → Nat → Frac

/-- **Named hypothesis (not proved here).** Unique-decoding regime, `delta = (1 - rho) / 2`:
list size `1` and mutual correlated agreement error `n / |E|` on `n = 2^d` points. Source:
Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, "Proximity Gaps for Reed-Solomon Codes" (FOCS 2020,
ePrint 2020/654), Theorem 1.4, whose unique-decoding part is their Theorem 4.1, stated for
`delta ≤ (1 - rho)/2` with `rho` the code's dimension over `n`; in mutual form by the argument
of WHIR (ePrint 2024/1586) Lemma 4.10. WHIR's Corollary 4.11 states the mutual form only for
`delta < (1 - rho)/2`; this hypothesis is at the endpoint, which Theorem 4.1 covers.

For `U.list` and `U.mca` the list size and mutual correlated agreement error of Reed-Solomon
codes over `GF(p^5)`, this follows from Theorem 4.1 alone: `DsigReal.WhirUD.ud_of_BCIKS20_Thm4_1`
in the Mathlib package `lean-real`. -/
def BCIKS20_Thm1_4_UniqueDecoding (U : Unmodelled) : Prop :=
  ∀ (d : Nat) (rho : Frac), 0 < rho.num → rho.num < rho.den →
    U.list d rho (udTheta rho) ≤ 1 ∧ U.mca d rho (udTheta rho) ≤ udMca d

/-- **Named hypothesis (not proved here).** Johnson regime at relative distance
`1 - sHi (1 + j / 1024)` with `sLo ≤ sqrt rho ≤ sHi`: list size `ceil (512 / (j rho))` and mutual
correlated agreement error `(m + 1/2)^7 n^2 / (3 rho sLo |E|)`, `m = max (ceil (512 / j), 3)`.
Source: `[BCIKS20]` Theorem 1.5 in its mutual form, the reference `schedule.rs` cites as
`[BCGM25]` Lemma 9.3, with `eta = sqrt rho * j / 1024` (reading of `schedule.rs`). The
statement at the slightly smaller distance and with `rho sLo ≤ rho^(3/2)` is implied by the one
at `1 - sqrt rho - eta` when list size and agreement error are monotone in the distance. For
Reed-Solomon codes over `GF(p^5)` the list-size half is the Johnson bound,
`DsigReal.WhirJohnson.rsList_johnson` in `lean-real`. -/
def BCIKS20_Thm1_5_Johnson (U : Unmodelled) : Prop :=
  ∀ (d : Nat) (rho sLo sHi : Frac) (j : Nat), 0 < rho.num → sLo * sLo ≤ rho → rho ≤ sHi * sHi →
    0 < sLo.num → 1 ≤ j → j < 1024 → johnsonTheta sHi j < 1 →
    U.list d rho (johnsonTheta sHi j) ≤ johnsonList rho j
      ∧ U.mca d rho (johnsonTheta sHi j) ≤ johnsonMca d rho sLo j

/-- **Named hypothesis (a 2026 preprint; not proved here).** Johnson regime with the linear-`n`
mutual correlated agreement error `(8/3) n (m + 1/2)^3 / (rho |E|)` and the Johnson list size.
Source: Dao, Kominers, Thaler, ePrint 2026/2056, Theorem 5.12, as cited by `schedule.rs`
(`Regime::JohnsonLinear`, for which `is_proven` is `false`). For Reed-Solomon codes over
`GF(p^5)` the list-size half is the Johnson bound, `DsigReal.WhirJohnson.rsList_johnson`. -/
def DKT26_Thm5_12_JohnsonLinear_Preprint (U : Unmodelled) : Prop :=
  ∀ (d : Nat) (rho sLo sHi : Frac) (j : Nat), 0 < rho.num → sLo * sLo ≤ rho → rho ≤ sHi * sHi →
    0 < sLo.num → 1 ≤ j → j < 1024 → johnsonTheta sHi j < 1 →
    U.list d rho (johnsonTheta sHi j) ≤ johnsonList rho j
      ∧ U.mca d rho (johnsonTheta sHi j) ≤ johnsonLinearMca d rho j

/-- The proximity facts a round's parameters claim. -/
def RadOk (U : Unmodelled) (r : Round) (x : Rad) : Prop :=
  U.list r.logDomain (rate r) x.theta ≤ x.list ∧ U.mca r.logDomain (rate r) x.theta ≤ x.mca
    ∧ U.mca (r.logDomain - r.fold) (rate r) x.theta ≤ x.mcaFolded

/-- **Named hypothesis (not proved here).** WHIR round-by-round soundness: if every round's
code has list size at most `l` and mutual correlated agreement error at most `err*` at the
round's distance, on its domain and on its folded domain, then the round-by-round soundness
error is at most the largest of the terms `termsWith`: out-of-domain `l^2/2 (D/|E|)^s`, claim
combination `l (c + s)/|E|`, each fold variable `3 l/|E| + err*`, the mask line
`err*(folded) + (l + 1)/|E|` in zero-knowledge mode, shift queries
`(1 - delta)^t + l' (t + s' + 1)/|E|`, final queries `(1 - delta)^t`. Source: Arnon, Chiesa,
Fenzi, Yogev, "WHIR" (ePrint 2024/1586), Theorem 5.2, as transcribed in the module documentation
of `schedule.rs`; the mask-line term is that file's own analysis of its zero-knowledge variant
(`crates/dsig-whir/src/zk.rs`), not a statement of the paper. -/
def ACFY24_Thm5_2_RbrTerms (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (rs : List Rad) (eps : Frac), rs.length = s.rounds.length →
    (∀ p ∈ s.rounds.zip rs, RadOk U p.1 p.2) → (∀ t ∈ termsWith s rs, t ≤ eps) → U.rbr s ≤ eps

/-- **Named hypothesis (not proved here).** QROM soundness of the compiled argument:
`eps_QROM(t) ≤ 2^0.023 (320 (t + k + 1)(t + k) eps_RBR + 6380 t^3 / 2^400)` for 400-bit digests,
`k < 2^9` challenge rounds, at most `2^15` verifier queries plus challenge rounds, Merkle depth
at most 28 and `t ≥ 2^24`. Source: the reference `schedule.rs` cites as `[CDHZ25]`, Theorems
6.10, 8.3 and 11.3, with the constants that file takes from its donor instantiation. `qromEnvelope`
rounds `2^0.023` up to `slack` (`slack_pow`), so this is implied by the statement with
`2^0.023`. -/
def CDHZ25_QromEnvelope (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (eps : Frac) (logT : Nat), 24 ≤ logT → U.rbr s ≤ eps → sideOk s = true →
    U.qrom s logT ≤ qromEnvelope logT (challengeRounds s) eps

/-- **Named hypothesis (not proved here).** Classical random-oracle soundness
`t eps_RBR + 4 t^2 / 2^400`, as `classical_bits` in `schedule.rs` states it (the shape of the
BCS transformation's bound; that file gives no theorem number). -/
def RomEnvelope_AsStated (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (eps : Frac) (logT : Nat), U.rbr s ≤ eps → U.rom s logT ≤ romEnvelope logT eps

/-- The all-zero interpretation. It has nothing to do with WHIR; it shows that the hypotheses
above do not contradict each other. No interpretation tied to the protocol is constructed. -/
def Unmodelled.zero : Unmodelled := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

theorem hypotheses_consistent :
    BCIKS20_Thm1_4_UniqueDecoding .zero ∧ BCIKS20_Thm1_5_Johnson .zero
      ∧ DKT26_Thm5_12_JohnsonLinear_Preprint .zero ∧ ACFY24_Thm5_2_RbrTerms .zero
      ∧ CDHZ25_QromEnvelope .zero ∧ RomEnvelope_AsStated .zero :=
  ⟨fun _ _ _ _ => ⟨Nat.zero_le _, Frac.zero_le _⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨Nat.zero_le _, Frac.zero_le _⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨Nat.zero_le _, Frac.zero_le _⟩,
   fun _ _ _ _ _ _ => Frac.zero_le _, fun _ _ _ _ _ _ => Frac.zero_le _, fun _ _ _ _ => Frac.zero_le _⟩

/-! ## From the check to the bounds -/

theorem radOk_uniqueDecoding {U : Unmodelled} (h : BCIKS20_Thm1_4_UniqueDecoding U) (r : Round)
    (hc : roundCert .uniqueDecoding r = true) : RadOk U r (radOf .uniqueDecoding r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨(h r.logDomain (rate r) hc.1 hc.2).1, (h r.logDomain (rate r) hc.1 hc.2).2,
    (h (r.logDomain - r.fold) (rate r) hc.1 hc.2).2⟩

theorem radOk_johnson {U : Unmodelled} (h : BCIKS20_Thm1_5_Johnson U) (r : Round)
    (hc : roundCert .johnson r = true) : RadOk U r (radOf .johnson r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨(h r.logDomain (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).1,
    (h r.logDomain (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).2,
    (h (r.logDomain - r.fold) (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).2⟩

theorem radOk_johnsonLinear {U : Unmodelled} (h : DKT26_Thm5_12_JohnsonLinear_Preprint U) (r : Round)
    (hc : roundCert .johnsonLinear r = true) : RadOk U r (radOf .johnsonLinear r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨(h r.logDomain (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).1,
    (h r.logDomain (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).2,
    (h (r.logDomain - r.fold) (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7).2⟩

theorem mem_zip_map {α β} (f : α → β) : ∀ (l : List α) (p : α × β), p ∈ l.zip (l.map f) → p.1 ∈ l ∧ p.2 = f p.1
  | [], p, h => by simp at h
  | a :: l, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨by simp, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_zip_map f l p h
      exact ⟨by simp [h1], h2⟩

/-- A proximity hypothesis in the form the bounds consume: it validates the calculator's
parameters for every round that passes `roundCert`. -/
def ProximityFor (U : Unmodelled) (regime : Regime) : Prop :=
  ∀ r : Round, roundCert regime r = true → RadOk U r (radOf regime r)

structure Checked (s : Schedule) : Prop where
  certs : s.rounds.all (roundCert s.regime) = true
  terms : termsOk s = true
  side : sideOk s = true
  budget264 : budget (kBound s) ≤ Frac.twoNeg 264
  qrom : qromEnvelope logQueryBudget (challengeRounds s) (budget (kBound s)) ≤ Frac.twoNeg targetBits
  rom : romEnvelope logQueryBudget (budget (kBound s)) ≤ Frac.twoNeg 200

theorem checked_of_check {s : Schedule} (h : check s = true) : Checked s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Every term of a checked schedule is at most the budget: the arithmetic, with no hypothesis. -/
theorem terms_le_budget {s : Schedule} (h : check s = true) : ∀ t ∈ terms s, t ≤ budget (kBound s) := by
  have := (checked_of_check h).terms
  simp only [termsOk, List.all_eq_true, decide_eq_true_eq] at this
  exact this

/-- **Round-by-round error.** Under the WHIR round-by-round claim and the regime's proximity
claim, a checked schedule has round-by-round soundness error at most `budget (kBound s)`. -/
theorem rbr_le_budget (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : check s = true) : U.rbr s ≤ budget (kBound s) := by
  have hc := checked_of_check h
  refine hW s (rads s) _ (by simp [rads]) ?_ (terms_le_budget h)
  intro p hp
  obtain ⟨hmem, heq⟩ := mem_zip_map (radOf s.regime) s.rounds p hp
  rw [heq]
  exact hP p.1 (List.all_eq_true.mp hc.certs p.1 hmem)

/-- The round-by-round soundness error of a checked schedule is at most `2^-264`. -/
theorem rbr_le_264 (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : check s = true) : U.rbr s ≤ Frac.twoNeg 264 :=
  Frac.le_trans (rbr_le_budget U hW s hP h) (checked_of_check h).budget264

/-- **QROM level.** Under the three claims, a checked schedule has soundness error at most
`2^-128` against `2^64` quantum random-oracle queries. -/
theorem qrom_le (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hQ : CDHZ25_QromEnvelope U) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : check s = true) :
    U.qrom s logQueryBudget ≤ Frac.twoNeg targetBits :=
  Frac.le_trans (hQ s _ logQueryBudget (by decide) (rbr_le_budget U hW s hP h) (checked_of_check h).side)
    (checked_of_check h).qrom

/-- **Classical level.** A checked schedule has soundness error at most `2^-200` against `2^64`
classical random-oracle queries. -/
theorem rom_le (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hR : RomEnvelope_AsStated U) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : check s = true) :
    U.rom s logQueryBudget ≤ Frac.twoNeg 200 :=
  Frac.le_trans (hR s _ logQueryBudget (rbr_le_budget U hW s hP h)) (checked_of_check h).rom

/-! ## Building a schedule from its plan, and its descriptor line -/

/-- Rounds from the first round's dimension and domain and the per-round
`(fold, queries, oodNext, eta)`: the dimension is divided by `2^fold` rounding up and the domain
halves each round. -/
def buildRounds : Nat → Nat → List (Nat × Nat × Nat × Nat) → List Round
  | _, _, [] => []
  | dim, d, (k, t, o, j) :: rest => ⟨k, d, dim, t, o, j⟩ :: buildRounds (ceilDivPow2 dim k) (d - 1) rest

/-- Blinding cells of zero-knowledge mode: `(min t0 fibers + 5 ZK_OOD) 2^k0`. -/
def blindCells (zk : Bool) (logDomain0 : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | (k, t, _, _) :: _ => if zk then (Nat.min t (2 ^ (logDomain0 - k)) + 5 * zkOod) * 2 ^ k else 0
  | [] => 0

def build (regime : Regime) (n : Nat) (zk : Bool) (logDomain0 ood0 : Nat)
    (plan : List (Nat × Nat × Nat × Nat)) : Schedule :=
  ⟨regime, n, zk, ood0, buildRounds (2 ^ n + blindCells zk logDomain0 plan) logDomain0 plan⟩

/-- Smallest `e` with `x ≤ 2^e`. -/
def clog2 (x : Nat) : Nat := if x ≤ 1 then 0 else (x - 1).log2 + 1

def Regime.name : Regime → String
  | .uniqueDecoding => "UD"
  | .johnson => "J"
  | .johnsonLinear => "JL"

/-- `floor (-16 log2 t)` for a term `0 < t ≤ 1`: its level in sixteenths of a bit. -/
def sixteenthBits (t : Frac) : Nat := (t.den ^ 16 / t.num ^ 16).log2

/-- `floor (16 * rbr_bits)` of the calculator: the least level over the nonzero terms. -/
def rbrSixteenthBits (s : Schedule) : Nat :=
  match ((terms s).filter fun t => decide (0 < t.num)).map sixteenthBits with
  | [] => 0
  | b :: bs => bs.foldl Nat.min b

/-- The descriptor line compared with the Rust calculator's schedule. -/
def line (plan : String) (s : Schedule) : String :=
  let dim0 := (s.rounds.head?.map (·.dim)).getD 0
  let blind := dim0 - 2 ^ s.numVars
  let vars := Nat.max (clog2 dim0) (s.numVars + s.zk.toNat)
  let folds := (s.rounds.map (·.fold)).sum
  let finalDim := (s.rounds.getLast?.map fun r => ceilDivPow2 r.dim r.fold).getD 0
  let mask := if s.zk then ((s.rounds.drop 1).head?.map (·.dim)).getD finalDim else 0
  let rs := s.rounds.map fun r => s!"{r.fold}:{r.logDomain}:{r.dim}:{r.queries}:{r.oodNext}:{r.eta}"
  s!"whir regime={s.regime.name} plan={plan} n={s.numVars} zk={s.zk.toNat} vars={vars} blind={blind} mask={mask} ood0={s.ood0} final={vars - folds}/{finalDim} k={challengeRounds s} rbr_sixteenths={rbrSixteenthBits s} rounds={",".intercalate rs}"

/-! ## Weakened schedules, for the teeth -/

def mapNth {α} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, a :: l => f a :: l
  | i + 1, a :: l => a :: mapNth f i l

/-- One query fewer in round `i`. -/
def fewerQueries (s : Schedule) (i : Nat) : Schedule :=
  { s with rounds := mapNth (fun r => { r with queries := r.queries - 1 }) i s.rounds }

/-- One out-of-domain sample fewer after round `i`. -/
def fewerOod (s : Schedule) (i : Nat) : Schedule :=
  { s with rounds := mapNth (fun r => { r with oodNext := r.oodNext - 1 }) i s.rounds }

/-- One initial out-of-domain sample fewer. -/
def fewerOod0 (s : Schedule) : Schedule := { s with ood0 := s.ood0 - 1 }

/-- The same protocol data analysed in another regime. -/
def asRegime (regime : Regime) (s : Schedule) : Schedule := { s with regime := regime }

/-- Every round with one query fewer fails the term check. -/
def queriesTight (s : Schedule) : Bool :=
  (List.range s.rounds.length).all fun i => !termsOk (fewerQueries s i)

/-- Every round with an out-of-domain sample, given one fewer, fails the term check. -/
def oodTight (s : Schedule) : Bool :=
  (List.range s.rounds.length).all fun i =>
    ((s.rounds.drop i).head?.map (·.oodNext)).getD 0 == 0 || !termsOk (fewerOod s i)

end Dsig.ConcreteSecurity.Whir
