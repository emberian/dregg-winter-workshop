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
  `terms`, given list sizes and correlated agreement errors of the round codes (schedules
  without proof of work);
* `ProofOfWork_RbrTerms_AsAnalysed`: the same for WHIR with `grind` bits of proof of work on
  every query challenge, whose query terms carry a factor `2^-grind`; the counting step behind
  that factor is proved (`groundChallenges_fraction`);
* `CDHZ25_QromEnvelope`: the QROM soundness error of the compiled argument from its
  round-by-round error;
* `RomEnvelope_AsStated`: the classical random-oracle analogue.

Each formula is transcribed from the module documentation of `schedule.rs`, which cites the
papers; none is checked against the papers here. `Unmodelled.consistencyWitness` is a toy
positive-lower-bound witness (`list = 1`, `mca = udMca d`, `rbr = (maxClaims + ood0) / |E|`, plus
the monotone `[CDHZ25]` QROM and classical ROM envelopes) showing ONLY that the external
literature hypotheses are jointly satisfiable (do not imply `False`); it is NOT a concrete proof
of Reed-Solomon proximity or WHIR security.

Related, not linked: `Dsig.Piop.Core` defines round-by-round errors of its own public-coin
protocols as counts (`schwartzZippel_roots_le_deg` and the `RatProb` errors built on it).
`Unmodelled` is not connected to them. The one term proved from a count here is the query term
(`query_term_count`), and the factor proof of work puts on it is proved from a count too
(`groundChallenges_fraction`).

Square roots: the Johnson regimes use `sqrt rho`. Here `sLo` and `sHi` are fractions with
`sLo^2 ≤ rho ≤ sHi^2`, and the analysis distance is `1 - sHi (1 + j / 1024)`, at most the
calculator's `1 - sqrt rho (1 + j / 1024)`; the list bound and the Johnson agreement bound are
the calculator's for `eta = sqrt rho * j / 1024`, with `rho^(3/2)` replaced by the smaller
`rho * sLo`. The Johnson-linear agreement bound is instead evaluated at this file's agreement
`theta = sHi (1 + j / 1024)` itself, with `sqrtHi rho_-` for `sqrt rho_-` (`jlM`): it is a valid
`[DKT26]` bound at `theta`, the agreement the query terms use too, but it is not the
calculator's `f64` value at `sqrt rho (1 + j / 1024)`; the two agree on every pinned line (the
gate compares the query counts and levels they give), which is checked, not proved.

Codes per round: a round folding a dimension-`D` code on `2^L` points by `2^k` meets `k + 1`
codes, code `i` of dimension `ceil (D / 2^i)` on `2^(L - i)` points (`foldCodes`). Agreement
errors are per exact code (`Unmodelled.mca d k`), and a round's `err*` is a bound for each of its
codes. Unique decoding bounds every code by its domain size; the Johnson regime requires the codes
to have the round's rate exactly (`roundCert`); the Johnson-linear regime charges each code with
its own `rho_- = (dim - 1) / n`, as `[DKT26]` Theorem 5.12 states it (`jlCodeMca`), and keeps the
largest.
-/

-- OPEN: not covered by this file or by `WhirShipped`:
--  * The link from `Unmodelled.qrom`, `rom` to the compiled argument: `CDHZ25_QromEnvelope` and
--    `RomEnvelope_AsStated` are the only constraints on them. `rbr` has a model: the protocol of
--    `Dsig.Crypto.WhirProtocol`, whose round-by-round error is at most the largest of `termsWith`
--    under bounds on the round codes at the dimensions the verifier enforces
--    (`Dsig.Crypto.WhirProtocolSound`: `protocolRbr_le`, `protocol_qrom_le`). Reed-Solomon codes are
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

/-- `grind`: proof-of-work bits on every query challenge (`RoundSpec::grind_bits`, one value per
schedule as in the plan table); `0` is plain WHIR. -/
structure Schedule where
  regime : Regime
  numVars : Nat
  zk : Bool
  ood0 : Nat
  rounds : List Round
  grind : Nat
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

/-- The codes a round meets while folding by `2^0, ..., 2^fold`, as `(log of the domain size,
dimension)`: code `i` has dimension `ceil (dim / 2^i)` on `2^(logDomain - i)` points. -/
def foldCodes (r : Round) : List (Nat × Nat) :=
  (List.range (r.fold + 1)).map fun i => (r.logDomain - i, ceilDivPow2 r.dim i)

/-- The largest of a list of fractions, `0` for the empty list. -/
def maxList : List Frac → Frac
  | [] => 0
  | a :: l => Frac.max a (maxList l)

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
  | b + 1, r =>
    bif Nat.ble ((r + 2 ^ b) * (r + 2 ^ b)) x then isqrtAux x b (r + 2 ^ b) else isqrtAux x b r

/-- The bitwise integer square root, one bit per step from bit `log2 x / 2`. -/
def isqrtBits (x : Nat) : Nat := isqrtAux x (x.log2 / 2 + 1) 0

/-- Newton's step `y ↦ (y + n / y) / 2` from above, while it decreases. -/
def isqrtNewton (n : Nat) : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => bif Nat.blt ((y + n / y) / 2) y then isqrtNewton n k ((y + n / y) / 2) else y

/-- `log2 x` by halving shift distances, for Newton's starting point (`isqrt` checks the result,
so nothing rests on this being exact). -/
def log2Guess (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    bif Nat.beq (x >>> (acc + 2 ^ k)) 0 then log2Guess x k acc else log2Guess x k (acc + 2 ^ k)

/-- The integer square root (`isqrt_spec`, `isqrt_eq_isqrtBits`): Newton's iteration, kept when
it passes the defining check, else the bitwise root. The kernel evaluates thousands of these in
`decide +kernel` over the schedules; Newton takes a few integer divisions where the bitwise root
takes one step per bit and `Nat.log2` one per bit as well. -/
def isqrt (x : Nat) : Nat :=
  let r := isqrtNewton x 64 (2 ^ (log2Guess x 10 0 / 2 + 1))
  bif Nat.ble (r * r) x && Nat.blt x ((r + 1) * (r + 1)) then r else isqrtBits x

theorem isqrtAux_spec (x : Nat) : ∀ (b r : Nat), r * r ≤ x → x < (r + 2 ^ b) * (r + 2 ^ b) →
    isqrtAux x b r * isqrtAux x b r ≤ x ∧ x < (isqrtAux x b r + 1) * (isqrtAux x b r + 1)
  | 0, r, hA, hB => ⟨hA, by simpa [isqrtAux] using hB⟩
  | b + 1, r, hA, hB => by
    have e : r + 2 ^ (b + 1) = r + 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
    rw [e] at hB
    unfold isqrtAux
    cases h : Nat.ble ((r + 2 ^ b) * (r + 2 ^ b)) x with
    | true =>
      simp only [Bool.cond_true]
      exact isqrtAux_spec x b (r + 2 ^ b) (Nat.le_of_ble_eq_true h) hB
    | false =>
      simp only [Bool.cond_false]
      have h' : x < (r + 2 ^ b) * (r + 2 ^ b) :=
        Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
      exact isqrtAux_spec x b r hA h'

theorem isqrtBits_spec (x : Nat) :
    isqrtBits x * isqrtBits x ≤ x ∧ x < (isqrtBits x + 1) * (isqrtBits x + 1) := by
  refine isqrtAux_spec x _ 0 (by simp) ?_
  rw [Nat.zero_add, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem isqrt_spec (x : Nat) : isqrt x * isqrt x ≤ x ∧ x < (isqrt x + 1) * (isqrt x + 1) := by
  unfold isqrt
  dsimp only
  generalize isqrtNewton x 64 (2 ^ (log2Guess x 10 0 / 2 + 1)) = r
  cases h : (Nat.ble (r * r) x && Nat.blt x ((r + 1) * (r + 1))) with
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    simp only [Bool.cond_true]
    exact h
  | false =>
    simp only [Bool.cond_false]
    exact isqrtBits_spec x

/-- Two integer square roots of `x` are equal. -/
theorem isqrt_unique {x r s : Nat} (hr : r * r ≤ x ∧ x < (r + 1) * (r + 1))
    (hs : s * s ≤ x ∧ x < (s + 1) * (s + 1)) : r = s := by
  have h1 : r < s + 1 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hr.1 hs.2)
  have h2 : s < r + 1 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hs.1 hr.2)
  omega

theorem isqrt_eq_isqrtBits (x : Nat) : isqrt x = isqrtBits x :=
  isqrt_unique (isqrt_spec x) (isqrtBits_spec x)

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
/-- `rho_- = (k - 1) / 2^d`: the degree bound over the domain size of a dimension-`k` code on
`2^d` points (`johnsonRhoMinus n D` of `[DKT26]`/ArkLib, with `D = k - 1`, `n = 2^d`). -/
def rhoMinus (d k : Nat) : Frac := ⟨k - 1, 2 ^ d, Nat.pow_pos (by decide)⟩

/-- `[DKT26]` Theorem 5.12's multiplicity at agreement `theta` for the dimension-`k` code on
`2^d` points: `max (ceil (sqrt rho_- / (2 eta_0)), 3)` with `eta_0 = theta - sqrt rho_-`, here
with `sqrt rho_-` replaced by `s = sqrtHi rho_-`. For `s < theta` the ratio `x / (2 (theta - x))`
grows with `x`, so this is at least the theorem's multiplicity. As fractions `s = a / b`,
`theta = c / e`: `s / (2 (theta - s)) = a e / (2 (c b - a e))`. -/
def jlM (d k : Nat) (theta : Frac) : Nat :=
  let s := sqrtHi (rhoMinus d k)
  Nat.max (ceilDiv (s.num * theta.den) (2 * (theta.num * s.den - s.num * theta.den))) 3

/-- `[DKT26]` Theorem 5.12, linear-`n` mutual correlated agreement error of the dimension-`k`
code on `n = 2^d` points at agreement `theta`: `(8/3) n (m + 1/2)^3 / (rho_- |E|)
= (2 m + 1)^3 n^2 / (3 (k - 1) |E|)`, `m = jlM d k theta`. -/
def jlCodeMca (d k : Nat) (theta : Frac) : Frac :=
  Frac.ofDiv ((2 * jlM d k theta + 1) ^ 3 * (2 ^ d) ^ 2) (3 * (k - 1) * fieldE)

/-- The side conditions of `[DKT26]` Theorem 5.12 for the dimension-`k` code on `2^d` points at
agreement `theta`: degree `D = k - 1` with `1 ≤ D ≤ n - 2`, `sqrtHi rho_-` certified at least
`sqrt rho_-`, `eta_0 = theta - sqrt rho_- > 0` and agreement at most `1`. -/
def jlCodeCert (d k : Nat) (theta : Frac) : Bool :=
  decide (2 ≤ k) && decide (k + 1 ≤ 2 ^ d)
    && decide (rhoMinus d k ≤ sqrtHi (rhoMinus d k) * sqrtHi (rhoMinus d k))
    && decide (sqrtHi (rhoMinus d k) < theta) && decide (theta ≤ 1)

/-- The proximity parameters the calculator uses for a round. -/
def radOf (regime : Regime) (r : Round) : Rad :=
  let rho := rate r
  match regime with
  | .uniqueDecoding => ⟨udTheta rho, 1, udMca r.logDomain, udMca (r.logDomain - r.fold)⟩
  | .johnson =>
    ⟨johnsonTheta (sqrtHi rho) r.eta, johnsonList rho r.eta,
      johnsonMca r.logDomain rho (sqrtLo rho) r.eta, johnsonMca (r.logDomain - r.fold) rho (sqrtLo rho) r.eta⟩
  | .johnsonLinear =>
    let theta := johnsonTheta (sqrtHi rho) r.eta
    ⟨theta, johnsonList rho r.eta, maxList ((foldCodes r).map fun c => jlCodeMca c.1 c.2 theta),
      jlCodeMca (r.logDomain - r.fold) (ceilDivPow2 r.dim r.fold) theta⟩

/-- The side conditions of the proximity hypotheses for a round, as a decidable check. -/
def roundCert (regime : Regime) (r : Round) : Bool :=
  let rho := rate r
  match regime with
  | .uniqueDecoding => decide (0 < rho.num) && decide (rho.num < rho.den)
  | .johnson =>
    decide (0 < rho.num) && decide (sqrtLo rho * sqrtLo rho ≤ rho) && decide (rho ≤ sqrtHi rho * sqrtHi rho)
      && decide (0 < (sqrtLo rho).num) && decide (1 ≤ r.eta) && decide (r.eta < 1024)
      && decide (johnsonTheta (sqrtHi rho) r.eta < 1)
      && (foldCodes r).all fun c => decide (c.2 * rho.den = rho.num * 2 ^ c.1)
  | .johnsonLinear =>
    decide (0 < rho.num) && decide (rho ≤ sqrtHi rho * sqrtHi rho) && decide (1 ≤ r.eta)
      && decide (r.eta < 1024) && decide (johnsonTheta (sqrtHi rho) r.eta < 1)
      && (foldCodes r).all fun c => jlCodeCert c.1 c.2 (johnsonTheta (sqrtHi rho) r.eta)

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

/-- Shift queries: `(1 - delta)^t 2^-grind + l' (t + s' + 1) / |E|` (the query part behind
`grind` bits of proof of work, the combination part not). -/
def shiftTerm (x : Rad) (r : Round) (nextList grind : Nat) : Frac :=
  x.theta ^ r.queries * Frac.twoNeg grind + overE (nextList * (r.queries + r.oodNext + 1))

/-- Final queries: `(1 - delta)^t 2^-grind`. -/
def finalTerm (x : Rad) (r : Round) (grind : Nat) : Frac := x.theta ^ r.queries * Frac.twoNeg grind

/-- Terms of the rounds from a given one on; `first` marks round 0. -/
def roundsTerms (zk : Bool) (grind : Nat) : Bool → List (Round × Rad) → List Frac
  | _, [] => []
  | first, [p] =>
    List.replicate p.1.fold (foldTerm p.2) ++ (if zk && first then [maskTerm p.2] else [])
      ++ [finalTerm p.2 p.1 grind]
  | first, p :: q :: rest =>
    List.replicate p.1.fold (foldTerm p.2) ++ (if zk && first then [maskTerm p.2] else [])
      ++ [oodTerm q.2.list q.1.dim p.1.oodNext, shiftTerm p.2 p.1 q.2.list grind]
      ++ roundsTerms zk grind false (q :: rest)

/-- Every round-by-round term of a schedule, for given proximity parameters per round. -/
def termsWith (s : Schedule) (rads : List Rad) : List Frac :=
  match s.rounds.zip rads with
  | [] => []
  | p :: rest =>
    [oodTerm p.2.list p.1.dim s.ood0, combineTerm p.2.list s.ood0] ++ roundsTerms s.zk s.grind true (p :: rest)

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

/-- The challenges of a query round with proof of work: a `g`-bit word `w` and a challenge `c`
of `C` (the queries); the verifier rejects unless `w = 0`. -/
def groundChallenges {α} (g : Nat) (C : List α) : List (Nat × α) :=
  (List.range (2 ^ g)).flatMap fun w => C.map fun c => (w, c)

theorem groundChallenges_length {α} (g : Nat) (C : List α) :
    (groundChallenges g C).length = 2 ^ g * C.length := by
  unfold groundChallenges
  induction (2 ^ g) with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]

/-- The bad challenges with proof of work are the pairs `(0, c)` with `c` bad: as many as the bad
challenges without it. -/
theorem groundChallenges_countP {α} (g : Nat) (C : List α) (bad : α → Bool) :
    (groundChallenges g C).countP (fun p => p.1 == 0 && bad p.2) = C.countP bad := by
  unfold groundChallenges
  have hpos : 0 < 2 ^ g := Nat.pow_pos (by decide)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ g = m + 1 := ⟨2 ^ g - 1, by omega⟩
  rw [hm, List.range_succ_eq_map, List.flatMap_cons, List.countP_append]
  have hrest : ((List.map Nat.succ (List.range m)).flatMap fun w => C.map fun c => (w, c)).countP
      (fun p => p.1 == 0 && bad p.2) = 0 := by
    rw [List.countP_eq_zero]
    intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨w, ⟨i, _, rfl⟩, c, _, rfl⟩ := hp
    simp
  rw [hrest, Nat.add_zero, List.countP_map]
  congr 1

/-- **Proof of work, counted.** If at most a `theta` fraction of the query challenges `C` is bad
(for `shiftTerm` and `finalTerm`, `theta^t` by `query_term_count`), at most a `theta 2^-g`
fraction of the challenges with a `g`-bit proof-of-work word is bad: the word must be `0`. This
is the factor `2^-grind` of those terms, an absolute fraction of all challenges, which is what a
round-by-round error bounds (`[CDHZ25]` Definition 3.4). -/
theorem groundChallenges_fraction {α} (g : Nat) (C : List α) (bad : α → Bool) (theta : Frac)
    (h : C.countP bad * theta.den ≤ theta.num * C.length) :
    (groundChallenges g C).countP (fun p => p.1 == 0 && bad p.2) * (theta * Frac.twoNeg g).den
      ≤ (theta * Frac.twoNeg g).num * (groundChallenges g C).length := by
  rw [groundChallenges_countP, groundChallenges_length]
  show C.countP bad * (theta.den * 2 ^ g) ≤ theta.num * 1 * (2 ^ g * C.length)
  calc C.countP bad * (theta.den * 2 ^ g) = (C.countP bad * theta.den) * 2 ^ g := by rw [Nat.mul_assoc]
    _ ≤ (theta.num * C.length) * 2 ^ g := Nat.mul_le_mul_right _ h
    _ = theta.num * 1 * (2 ^ g * C.length) := by rw [Nat.mul_one, Nat.mul_comm (2 ^ g), Nat.mul_assoc]

/-! ## The envelopes -/

/-- Numerator of the envelope slack over `10^6`: `slack = 1.016071 ≥ 2^0.023`. -/
def slackNum : Nat := 1016071
def slack : Frac := ⟨slackNum, 10 ^ 6, by decide⟩

/-- `slack ≥ 2^0.023`, as `slack^1000 ≥ 2^23`. -/
theorem slack_pow : 2 ^ 23 * (10 ^ 6) ^ 1000 ≤ slackNum ^ 1000 := by decide +kernel

/-- `2^0.023 (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^400)` with `t = 2^logT`, `2^0.023`
rounded up to `slack`: `[CDHZ25]` Theorems 6.10, 8.3, 11.3 for 400-bit (`50 B`) `TurboSHAKE256`
Merkle trees, explicitly charging the quantum BHT Merkle collision term `6380 t^3 / 2^400`. -/
def qromEnvelope (logT k : Nat) (eps : Frac) : Frac :=
  slack * (((320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) : Nat) : Frac) * eps
    + ⟨6380 * (2 ^ logT) ^ 3, 2 ^ 400, Nat.pow_pos (by decide)⟩)

/-- Quantum BHT Merkle collision error `6380 t^3 / 2^400` of 400-bit (`50 B`) `TurboSHAKE256`
Merkle trees (`≤ 2^-195` at `t = 2^64`), included directly inside `qromEnvelope`. -/
def merkle400CollisionBound (logT : Nat) : Frac :=
  ⟨6380 * (2 ^ logT) ^ 3, 2 ^ 400, Nat.pow_pos (by decide)⟩

set_option exponentiation.threshold 512 in
theorem merkle400Collision_le_195 :
    merkle400CollisionBound logQueryBudget ≤ Frac.twoNeg 195 := by decide

/-- `t eps + 4 t^2 / 2^400` with `t = 2^logT` for 400-bit (`50 B`) Merkle digests (`classical_bits`
in `schedule.rs`). At `t = 2^64` and `eps ≤ 2^-264`, both terms combine to `≤ 2^-200`. -/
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

/-- Subgroup inclusion across consecutive rounds: every round has `fold < logDomain`, and each
next round's domain satisfies `r.logDomain - r.fold ≤ next.logDomain < r.logDomain`, so
`L_i^(2^k_i) ⊆ L_{i+1} ⊂ L_i`. -/
def domainsOk : List Round → Bool
  | [] => true
  | [r] => decide (r.fold < r.logDomain)
  | r :: next :: rest =>
    decide (r.fold < r.logDomain)
      && decide (r.logDomain - r.fold ≤ next.logDomain)
      && decide (next.logDomain < r.logDomain)
      && domainsOk (next :: rest)

/-- The hypotheses of the QROM envelope on the schedule's shape, plus domain subgroup inclusion. -/
def sideOk (s : Schedule) : Bool :=
  decide (challengeRounds s < 2 ^ 9) && decide (verifierQueries s + challengeRounds s ≤ 2 ^ 15)
    && decide (maxDepth s ≤ 28) && domainsOk s.rounds

/-- Every term is at most the budget. -/
def termsOk (s : Schedule) : Bool := (terms s).all fun t => decide (t ≤ budget (kBound s))

/-- Everything the bounds below need from a schedule, decided in `Nat` arithmetic. -/
def check (s : Schedule) : Bool :=
  !s.rounds.isEmpty && s.rounds.all (roundCert s.regime) && termsOk s && sideOk s
    && decide (budget (kBound s) ≤ Frac.twoNeg 264)
    && decide (qromEnvelope logQueryBudget (challengeRounds s) (budget (kBound s)) ≤ Frac.twoNeg targetBits)
    && decide (romEnvelope logQueryBudget (budget (kBound s)) ≤ Frac.twoNeg 200)

/-! ## The quantities this development does not define, and the hypotheses about them -/

/-- **Uninterpreted quantities.** Nothing in this development defines Reed-Solomon codes, the
WHIR interactive oracle proof or its compiled argument; these fields stand for:

* `list d rho theta`: the largest number of codewords of a Reed-Solomon code over `E` of rate
  at most `rho` on a domain of `2^d` points within relative distance `1 - theta` of one word;
* `mca d k theta`: the least `err*` for which the Reed-Solomon code over `E` of dimension `k` on
  a domain of `2^d` points has mutual correlated agreement at relative distance `1 - theta`, that
  is the largest fraction of bad challenges. It is per exact code: the error is not monotone in
  the dimension, and the Johnson-linear bound grows as the dimension falls;
* `rbr s`: the round-by-round soundness error of the WHIR IOP run with schedule `s`;
* `qrom s logT`: the soundness error of the compiled non-interactive argument against an
  adversary making `2^logT` quantum random-oracle queries;
* `rom s logT`: the same against `2^logT` classical queries.

`rbr`, `qrom` and `rom` are not tied to any model of the protocol: the named hypotheses below are
the only constraints on them. -/
structure Unmodelled where
  list : Nat → Frac → Frac → Nat
  mca : Nat → Nat → Frac → Frac
  rbr : Schedule → Frac
  qrom : Schedule → Nat → Frac
  rom : Schedule → Nat → Frac

/-- **Named hypothesis (not proved here).** Unique-decoding regime, `delta = (1 - rho) / 2`:
list size `1` and mutual correlated agreement error `n / |E|` on `n = 2^d` points. Source:
Ben-Sasson, Carmon, Ishai, Kopparty, Saraf, "Proximity Gaps for Reed-Solomon Codes" (FOCS 2020,
ePrint 2020/654), Theorem 1.4, whose unique-decoding part is their Theorem 4.1, stated for
`delta ≤ (1 - rho)/2` with `rho` the code's dimension over `n` (here every code of dimension
`k ≤ rho n`, for which `(1 - rho)/2` is within its own radius); in mutual form by the argument
of WHIR (ePrint 2024/1586) Lemma 4.10. WHIR's Corollary 4.11 states the mutual form only for
`delta < (1 - rho)/2`; this hypothesis is at the endpoint, which Theorem 4.1 covers.

For `U.list` and `U.mca` the list size and mutual correlated agreement error of Reed-Solomon
codes over `GF(p^5)`, this follows from Theorem 4.1 alone: `DsigReal.WhirUD.ud_of_BCIKS20_Thm4_1`
in the Mathlib package `lean-real`. -/
def BCIKS20_Thm1_4_UniqueDecoding (U : Unmodelled) : Prop :=
  (∀ (d : Nat) (rho : Frac), 0 < rho.num → rho.num < rho.den → U.list d rho (udTheta rho) ≤ 1)
  ∧ ∀ (d k : Nat) (rho : Frac), 0 < rho.num → rho.num < rho.den → k * rho.den ≤ rho.num * 2 ^ d →
      U.mca d k (udTheta rho) ≤ udMca d

/-- **Named hypothesis (not proved here).** Johnson regime at relative distance
`1 - sHi (1 + j / 1024)` with `sLo ≤ sqrt rho ≤ sHi`: list size `ceil (512 / (j rho))` and mutual
correlated agreement error `(m + 1/2)^7 n^2 / (3 rho sLo |E|)`, `m = max (ceil (512 / j), 3)`.
Source: `[BCIKS20]` Theorem 1.5 in its mutual form, the reference `schedule.rs` cites as
`[BCGM25]` Lemma 9.3, with `eta = sqrt rho * j / 1024` (reading of `schedule.rs`). The
statement at the slightly smaller distance and with `rho sLo ≤ rho^(3/2)` is implied by the one
at `1 - sqrt rho - eta` when list size and agreement error are monotone in the distance. For
Reed-Solomon codes over `GF(p^5)` the list-size half is the Johnson bound,
`DsigReal.WhirJohnson.rsList_johnson` in `lean-real`. The agreement half is per code of rate
exactly `rho` (dimension `k` with `k / 2^d = rho`). -/
def BCIKS20_Thm1_5_Johnson (U : Unmodelled) : Prop :=
  (∀ (d : Nat) (rho sLo sHi : Frac) (j : Nat), 0 < rho.num → sLo * sLo ≤ rho → rho ≤ sHi * sHi →
    0 < sLo.num → 1 ≤ j → j < 1024 → johnsonTheta sHi j < 1 →
    U.list d rho (johnsonTheta sHi j) ≤ johnsonList rho j)
  ∧ ∀ (d k : Nat) (rho sLo sHi : Frac) (j : Nat), k * rho.den = rho.num * 2 ^ d → 0 < rho.num →
    sLo * sLo ≤ rho → rho ≤ sHi * sHi → 0 < sLo.num → 1 ≤ j → j < 1024 → johnsonTheta sHi j < 1 →
    U.mca d k (johnsonTheta sHi j) ≤ johnsonMca d rho sLo j

/-- **Named hypothesis here (a 2026 preprint).** Johnson regime with the linear-`n` mutual
correlated agreement error of each exact code: the Johnson list size at agreement
`sHi (1 + j / 1024)`, and for the dimension-`k` code on `n = 2^d` points at any agreement `theta`
meeting `jlCodeCert`, `err* ≤ (8/3) n (m + 1/2)^3 / (rho_- |E|)` with `rho_- = (k - 1) / n` and
`m = jlM d k theta` (`jlCodeMca`). Source: Dao, Kominers, Thaler, ePrint 2026/2056, Theorem 5.12
(degree `D = k - 1`, agreement `sqrt rho_- + eta_0`, at most `8 n t^3 / (3 rho_-)` exceptional
challenges, `t = m + 1/2`), in the form `schedule.rs` charges it (`Regime::JohnsonLinear`), here at
the agreement `theta` of the analysis rather than at the calculator's `f64` agreement.

For Reed-Solomon codes over `GF(p^5)`, the list half is the Johnson bound
(`DsigReal.WhirJohnson.rsList_johnson` in `lean-real`), while the agreement half corresponds to
upstream ArkLib's `ReedSolomon.johnson_lineMCA_probability` with
`HiddenDerivative.johnsonE0_lt_closed` and remains a named hypothesis here. -/
def DKT26_Thm5_12_JohnsonLinear_Preprint (U : Unmodelled) : Prop :=
  (∀ (d : Nat) (rho sHi : Frac) (j : Nat), 0 < rho.num → rho ≤ sHi * sHi → 1 ≤ j →
    U.list d rho (johnsonTheta sHi j) ≤ johnsonList rho j)
  ∧ ∀ (d k : Nat) (theta : Frac), jlCodeCert d k theta = true → U.mca d k theta ≤ jlCodeMca d k theta

/-- The proximity facts a round's parameters claim: the list size of the round's code, the
agreement error of every code met while folding (`foldCodes`), and that of the folded code. -/
def RadOk (U : Unmodelled) (r : Round) (x : Rad) : Prop :=
  U.list r.logDomain (rate r) x.theta ≤ x.list ∧ (∀ c ∈ foldCodes r, U.mca c.1 c.2 x.theta ≤ x.mca)
    ∧ U.mca (r.logDomain - r.fold) (ceilDivPow2 r.dim r.fold) x.theta ≤ x.mcaFolded

/-- **Named hypothesis (not proved here).** WHIR round-by-round soundness, for a schedule with at
least one round (with none, `termsWith` is empty and the statement would force `rbr = 0`): if
every round's
code has list size at most `l`, every code met while folding it has mutual correlated agreement
error at most `err*` at the round's distance, and the folded code at most `err*(folded)`, then the round-by-round soundness
error is at most the largest of the terms `termsWith`: out-of-domain `l^2/2 (D/|E|)^s`, claim
combination `l (c + s)/|E|`, each fold variable `3 l/|E| + err*`, the mask line
`err*(folded) + (l + 1)/|E|` in zero-knowledge mode, shift queries
`(1 - delta)^t + l' (t + s' + 1)/|E|`, final queries `(1 - delta)^t`. Source: Arnon, Chiesa,
Fenzi, Yogev, "WHIR" (ePrint 2024/1586), Theorem 5.2, as transcribed in the module documentation
of `schedule.rs`; the mask-line term is that file's own analysis of its zero-knowledge variant
(`crates/dsig-whir/src/zk.rs`), not a statement of the paper. Stated for plain WHIR
(`grind = 0`); proof of work is `ProofOfWork_RbrTerms_AsAnalysed`. -/
def ACFY24_Thm5_2_RbrTerms (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (rs : List Rad) (eps : Frac), s.grind = 0 → s.rounds ≠ [] → rs.length = s.rounds.length →
    (∀ p ∈ s.rounds.zip rs, RadOk U p.1 p.2) → (∀ t ∈ termsWith s rs, t ≤ eps) → U.rbr s ≤ eps

/-- **Named hypothesis (not proved here).** WHIR with `grind > 0` bits of proof of work on every
query challenge (`crates/dsig-whir/src/verifier.rs`, `check_grinding`: the prover absorbs a nonce
and the next squeezed word must end in `grind` zero bits, the queries coming from the rest of
that squeeze) has round-by-round soundness error at most the largest of `termsWith`, whose shift
and final terms carry the factor `2^-grind` on their query part. This repository's analysis
(`Schedule::from_plan_grinding`), not a statement of a paper: the query challenge becomes
`(w, queries)` with `w` a uniform `grind`-bit word and the verifier rejecting unless `w = 0`; the
state function of `ACFY24_Thm5_2_RbrTerms` with `w = 0` conjoined is one for this protocol, and
the fraction of challenges moving it from 0 to 1 is the old fraction times `2^-grind`, counted by
`groundChallenges_fraction` (a round-by-round error is an absolute fraction of the verifier's
coins, `[CDHZ25]` Definition 3.4). No other term changes, and the nonce adds no challenge round. -/
def ProofOfWork_RbrTerms_AsAnalysed (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (rs : List Rad) (eps : Frac), 0 < s.grind → s.rounds ≠ [] → rs.length = s.rounds.length →
    (∀ p ∈ s.rounds.zip rs, RadOk U p.1 p.2) → (∀ t ∈ termsWith s rs, t ≤ eps) → U.rbr s ≤ eps

/-- **Named hypothesis (not proved here).** QROM soundness envelope of the compiled argument:
`eps_QROM(t) ≤ 2^0.023 * (320 (t + k + 1)(t + k) eps_RBR + 6380 t^3 / 2^400)` for 400-bit (`50 B`)
`TurboSHAKE256` Merkle digests, `k < 2^9` challenge rounds, at most `2^15` verifier queries plus
challenge rounds, Merkle depth at most 28 and `t ≥ 2^24`. Source: `[CDHZ25]` Theorems 6.10, 8.3,
and 11.3 with `2^0.023` rounded up to `slack` (`slack_pow`). -/
def CDHZ25_QromEnvelope (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (eps : Frac) (logT : Nat), 24 ≤ logT → U.rbr s ≤ eps → sideOk s = true →
    U.qrom s logT ≤ qromEnvelope logT (challengeRounds s) eps

/-- **Named hypothesis (not proved here).** Classical random-oracle soundness
`t eps_RBR + 4 t^2 / 2^400`, as `classical_bits` in `schedule.rs` states it for 400-bit Merkle
digests (the shape of the BCS transformation's bound; that file gives no theorem number). -/
def RomEnvelope_AsStated (U : Unmodelled) : Prop :=
  ∀ (s : Schedule) (eps : Frac) (logT : Nat), U.rbr s ≤ eps → U.rom s logT ≤ romEnvelope logT eps

/-- Monotonicity of multiplication on `Frac`. -/
theorem Frac.mul_le_mul_left (c : Frac) {a b : Frac} (h : a ≤ b) : c * a ≤ c * b := by
  rw [Frac.le_def] at *
  show c.num * a.num * (c.den * b.den) ≤ c.num * b.num * (c.den * a.den)
  have hm := Nat.mul_le_mul_left (c.num * c.den) h
  calc c.num * a.num * (c.den * b.den) = c.num * c.den * (a.num * b.den) := by ac_rfl
    _ ≤ c.num * c.den * (b.num * a.den) := hm
    _ = c.num * b.num * (c.den * a.den) := by ac_rfl

/-- `qromEnvelope` is monotone in its RBR error argument `eps`. -/
theorem qromEnvelope_mono (logT k : Nat) {a b : Frac} (h : a ≤ b) :
    qromEnvelope logT k a ≤ qromEnvelope logT k b :=
  Frac.mul_le_mul_left slack
    (Frac.add_le_add (Frac.mul_le_mul_left _ h) (Frac.le_refl _))

/-- `romEnvelope` is monotone in its RBR error argument `eps`. -/
theorem romEnvelope_mono (logT : Nat) {a b : Frac} (h : a ≤ b) :
    romEnvelope logT a ≤ romEnvelope logT b :=
  Frac.add_le_add (Frac.mul_le_mul_left _ h) (Frac.le_refl _)

/-- Toy lower-bound RBR floor `(maxClaims + ood0) / |E|` used solely inside
`Unmodelled.consistencyWitness` to witness satisfiability of the external literature hypotheses
(NOT a proof of WHIR RBR soundness). -/
def toyFloorRbr (s : Schedule) : Frac :=
  if s.rounds.isEmpty then 0 else overE (maxClaims + s.ood0)

/-- Toy `[CDHZ25]` QROM envelope evaluated at `toyFloorRbr s` (consistency witness only). -/
def toyFloorQrom (s : Schedule) (logT : Nat) : Frac :=
  qromEnvelope logT (challengeRounds s) (toyFloorRbr s)

/-- Toy classical ROM envelope evaluated at `toyFloorRbr s` (consistency witness only). -/
def toyFloorRom (s : Schedule) (logT : Nat) : Frac :=
  romEnvelope logT (toyFloorRbr s)

/-- **Toy lower-bound consistency witness (`Unmodelled.consistencyWitness`) — NOT a security proof.**
Instantiates the uninterpreted `Unmodelled` record with trivial positive lower-bound constants
(`list = 1`, `mca = udMca d`, `rbr = toyFloorRbr`, `qrom = toyFloorQrom`, `rom = toyFloorRom`)
solely to verify that the external literature hypotheses (`BCIKS20`, `DKT26`, `ACFY24`,
`ProofOfWork`, `CDHZ25`, `RomEnvelope`) are mutually consistent (do not entail `False`). Actual
Reed-Solomon proximity and WHIR soundness depend strictly on those external literature theorems. -/
def Unmodelled.consistencyWitness : Unmodelled :=
  ⟨fun _ _ _ => 1, fun d _ _ => udMca d, toyFloorRbr, toyFloorQrom, toyFloorRom⟩

theorem overE_mono {a b : Nat} (h : a ≤ b) : overE a ≤ overE b := by
  rw [Frac.le_def]
  exact Nat.mul_le_mul_right fieldE h

theorem one_le_johnsonList (rho : Frac) (j : Nat) (h0 : 0 < rho.num) (hj : 1 ≤ j) :
    1 ≤ johnsonList rho j := by
  unfold johnsonList ceilDiv
  have hden : 0 < j * rho.num := Nat.mul_pos (by omega) h0
  have hnum : 0 < 512 * rho.den := Nat.mul_pos (by decide) rho.pos
  have hle : j * rho.num ≤ 512 * rho.den + j * rho.num - 1 := by omega
  exact (Nat.le_div_iff_mul_le hden).mpr (by simpa using hle)

theorem udMca_le_johnsonMca (d : Nat) (rho sLo sHi : Frac) (j : Nat) (h0 : 0 < rho.num)
    (hlo : sLo * sLo ≤ rho) (hhi : rho ≤ sHi * sHi) (hsLo : 0 < sLo.num) (hj : 1 ≤ j)
    (hth : johnsonTheta sHi j < 1) : udMca d ≤ johnsonMca d rho sLo j := by
  have hsHi_lt : sHi.num < sHi.den := by
    have hth' : sHi.num * (1024 + j) * 1 < 1 * (sHi.den * 1024) := hth
    have hle : sHi.num * 1024 ≤ sHi.num * (1024 + j) := Nat.mul_le_mul_left _ (by omega)
    have hlt : sHi.num * 1024 < sHi.den * 1024 := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hrho_lt : rho.num < rho.den := by
    have hhi' : rho.num * (sHi.den * sHi.den) ≤ sHi.num * sHi.num * rho.den := hhi
    have hsq : sHi.num * sHi.num < sHi.den * sHi.den := Nat.mul_lt_mul'' hsHi_lt hsHi_lt
    have h1 : rho.num * (sHi.den * sHi.den) < sHi.den * sHi.den * rho.den :=
      Nat.lt_of_le_of_lt hhi' (Nat.mul_lt_mul_of_pos_right hsq rho.pos)
    rw [Nat.mul_comm (sHi.den * sHi.den) rho.den] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hsLo_lt : sLo.num < sLo.den := by
    have hlo' : sLo.num * sLo.num * rho.den ≤ rho.num * (sLo.den * sLo.den) := hlo
    have h1 : sLo.num * sLo.num * rho.den < rho.den * (sLo.den * sLo.den) :=
      Nat.lt_of_le_of_lt hlo' (Nat.mul_lt_mul_of_pos_right hrho_lt (Nat.mul_pos sLo.pos sLo.pos))
    rw [Nat.mul_comm rho.den (sLo.den * sLo.den)] at h1
    have hsq : sLo.num * sLo.num < sLo.den * sLo.den := Nat.lt_of_mul_lt_mul_right h1
    refine Nat.lt_of_not_ge (fun hge => ?_)
    have := Nat.mul_le_mul hge hge
    omega
  have hden_pos : 0 < 2 ^ 7 * 3 * rho.num * sLo.num * fieldE :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2 ^ 7 * 3) h0) hsLo) fieldE_pos
  unfold udMca overE johnsonMca Frac.ofDiv
  simp only [hden_pos, ↓reduceDIte]
  rw [Frac.le_def]
  dsimp only
  have hm : 3 ≤ johnsonM j := Nat.le_max_right _ _
  have hpow : 7 ^ 7 ≤ (2 * johnsonM j + 1) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hnum_le : 2 ^ 7 * 3 * rho.num * sLo.num ≤ (2 * johnsonM j + 1) ^ 7 * 2 ^ d * rho.den * sLo.den := by
    have h1 : rho.num * sLo.num ≤ rho.den * sLo.den := Nat.mul_le_mul (Nat.le_of_lt hrho_lt) (Nat.le_of_lt hsLo_lt)
    have h2 : 2 ^ 7 * 3 ≤ (2 * johnsonM j + 1) ^ 7 * 2 ^ d := by
      have h7 : 2 ^ 7 * 3 ≤ 7 ^ 7 := by decide
      calc 2 ^ 7 * 3 ≤ 7 ^ 7 := h7
        _ ≤ (2 * johnsonM j + 1) ^ 7 := hpow
        _ = (2 * johnsonM j + 1) ^ 7 * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * johnsonM j + 1) ^ 7 * 2 ^ d := Nat.mul_le_mul_left _ h2d
    calc 2 ^ 7 * 3 * rho.num * sLo.num = (2 ^ 7 * 3) * (rho.num * sLo.num) := by ac_rfl
      _ ≤ ((2 * johnsonM j + 1) ^ 7 * 2 ^ d) * (rho.den * sLo.den) := Nat.mul_le_mul h2 h1
      _ = (2 * johnsonM j + 1) ^ 7 * 2 ^ d * rho.den * sLo.den := by ac_rfl
  calc 2 ^ d * (2 ^ 7 * 3 * rho.num * sLo.num * fieldE)
      = (2 ^ 7 * 3 * rho.num * sLo.num) * (2 ^ d * fieldE) := by ac_rfl
    _ ≤ ((2 * johnsonM j + 1) ^ 7 * 2 ^ d * rho.den * sLo.den) * (2 ^ d * fieldE) :=
        Nat.mul_le_mul_right _ hnum_le
    _ = (2 * johnsonM j + 1) ^ 7 * (2 ^ d) ^ 2 * rho.den * sLo.den * fieldE := by
        rw [Nat.pow_two]; ac_rfl

theorem udMca_le_jlCodeMca (d k : Nat) (theta : Frac) (hcert : jlCodeCert d k theta = true) :
    udMca d ≤ jlCodeMca d k theta := by
  simp only [jlCodeCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨hk2, hkd⟩, _⟩, _⟩, _⟩ := hcert
  have hden_pos : 0 < 3 * (k - 1) * fieldE :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) fieldE_pos
  unfold udMca overE jlCodeMca Frac.ofDiv
  simp only [hden_pos, ↓reduceDIte]
  rw [Frac.le_def]
  dsimp only
  have hm : 3 ≤ jlM d k theta := Nat.le_max_right _ _
  have hpow : 7 ^ 3 ≤ (2 * jlM d k theta + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hle : 3 * (k - 1) ≤ (2 * jlM d k theta + 1) ^ 3 * 2 ^ d := by
    have h3 : 3 ≤ (2 * jlM d k theta + 1) ^ 3 := Nat.le_trans (by decide : 3 ≤ 7 ^ 3) hpow
    exact Nat.mul_le_mul h3 (by omega)
  calc 2 ^ d * (3 * (k - 1) * fieldE)
      = (3 * (k - 1)) * (2 ^ d * fieldE) := by ac_rfl
    _ ≤ ((2 * jlM d k theta + 1) ^ 3 * 2 ^ d) * (2 ^ d * fieldE) := Nat.mul_le_mul_right _ hle
    _ = (2 * jlM d k theta + 1) ^ 3 * (2 ^ d) ^ 2 * fieldE := by rw [Nat.pow_two]; ac_rfl

private theorem toyFloorRbr_le_of_terms (s : Schedule) (rs : List Rad) (eps : Frac)
    (hne : s.rounds ≠ []) (hlen : rs.length = s.rounds.length)
    (hrad : ∀ p ∈ s.rounds.zip rs, RadOk Unmodelled.consistencyWitness p.1 p.2)
    (hterms : ∀ t ∈ termsWith s rs, t ≤ eps) :
    toyFloorRbr s ≤ eps := by
  cases hs : s.rounds with
  | nil => exact absurd hs hne
  | cons r0 rest =>
    cases hrs : rs with
    | nil => rw [hs, hrs] at hlen; simp at hlen
    | cons x0 xrest =>
      have hmem_zip : (r0, x0) ∈ s.rounds.zip rs := by rw [hs, hrs]; exact List.mem_cons_self
      have hlist : 1 ≤ x0.list := (hrad (r0, x0) hmem_zip).1
      have hcomb_mem : combineTerm x0.list s.ood0 ∈ termsWith s rs := by
        unfold termsWith
        rw [hs, hrs]
        simp
      have hle_comb : overE (maxClaims + s.ood0) ≤ combineTerm x0.list s.ood0 := by
        unfold combineTerm
        apply overE_mono
        calc maxClaims + s.ood0 = 1 * (maxClaims + s.ood0) := (Nat.one_mul _).symm
          _ ≤ x0.list * (maxClaims + s.ood0) := Nat.mul_le_mul_right _ hlist
      unfold toyFloorRbr
      rw [hs]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      exact Frac.le_trans hle_comb (hterms _ hcomb_mem)

theorem Unmodelled.consistencyWitness_rbr_pos (s : Schedule) (hne : s.rounds ≠ []) :
    (0 : Frac) < Unmodelled.consistencyWitness.rbr s := by
  cases hs : s.rounds with
  | nil => exact absurd hs hne
  | cons _ _ =>
    show (0 : Frac) < toyFloorRbr s
    unfold toyFloorRbr overE
    rw [hs]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Frac.lt_def]
    show 0 * fieldE < (maxClaims + s.ood0) * 1
    unfold maxClaims; omega

/-- Consistency check ONLY: the external literature hypotheses do not entail `False`, witnessed by
the toy lower-bound model `Unmodelled.consistencyWitness`. -/
theorem hypotheses_consistent :
    BCIKS20_Thm1_4_UniqueDecoding .consistencyWitness ∧ BCIKS20_Thm1_5_Johnson .consistencyWitness
      ∧ DKT26_Thm5_12_JohnsonLinear_Preprint .consistencyWitness ∧ ACFY24_Thm5_2_RbrTerms .consistencyWitness
      ∧ ProofOfWork_RbrTerms_AsAnalysed .consistencyWitness
      ∧ CDHZ25_QromEnvelope .consistencyWitness ∧ RomEnvelope_AsStated .consistencyWitness :=
  ⟨⟨fun _ _ _ _ => Nat.le_refl 1, fun d _ _ _ _ _ => Frac.le_refl (udMca d)⟩,
   ⟨fun _ rho _ _ j h0 _ _ _ hj _ _ => one_le_johnsonList rho j h0 hj,
    fun d _ rho sLo sHi j _ h0 hlo hhi hsLo hj _ hth =>
      udMca_le_johnsonMca d rho sLo sHi j h0 hlo hhi hsLo hj hth⟩,
   ⟨fun _ rho _ j h0 _ hj => one_le_johnsonList rho j h0 hj,
    fun d k theta hcert => udMca_le_jlCodeMca d k theta hcert⟩,
   fun s rs eps _ hne hlen hrad hterms => toyFloorRbr_le_of_terms s rs eps hne hlen hrad hterms,
   fun s rs eps _ hne hlen hrad hterms => toyFloorRbr_le_of_terms s rs eps hne hlen hrad hterms,
   fun s _ logT _ hrbr _ => qromEnvelope_mono logT (challengeRounds s) hrbr,
   fun _ _ logT hrbr => romEnvelope_mono logT hrbr⟩

/-! ## From the check to the bounds -/

theorem Frac.le_max_left (a b : Frac) : a ≤ Frac.max a b := by
  unfold Frac.max
  split
  · assumption
  · exact Frac.le_refl a

theorem Frac.le_max_right (a b : Frac) : b ≤ Frac.max a b := by
  unfold Frac.max
  split
  · exact Frac.le_refl b
  · rename_i h
    rw [Frac.le_def] at h ⊢
    omega

theorem le_maxList : ∀ {l : List Frac} {a : Frac}, a ∈ l → a ≤ maxList l
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Frac.le_max_left _ _
    · exact Frac.le_trans (le_maxList h) (Frac.le_max_right _ _)

theorem Frac.ofDiv_mono {a b : Nat} (c : Nat) (h : a ≤ b) : Frac.ofDiv a c ≤ Frac.ofDiv b c := by
  unfold Frac.ofDiv
  split
  · exact Nat.mul_le_mul_right _ h
  · exact Frac.le_refl _

/-- Every code met while folding has rate at most the round's rate. -/
theorem maxRateAux_ge (dim L : Nat) : ∀ k i : Nat, i ≤ k →
    (⟨ceilDivPow2 dim i, 2 ^ (L - i), Nat.pow_pos (by decide)⟩ : Frac) ≤ maxRateAux dim L k
  | 0, i, h => by
    obtain rfl : i = 0 := by omega
    rw [Frac.le_def]
    simp [maxRateAux, ceilDivPow2]
  | k + 1, i, h => by
    rcases Nat.lt_or_ge i (k + 1) with hi | hi
    · exact Frac.le_trans (maxRateAux_ge dim L k i (by omega)) (Frac.le_max_left _ _)
    · obtain rfl : i = k + 1 := by omega
      exact Frac.le_max_right _ _

theorem mem_foldCodes {r : Round} {c : Nat × Nat} (h : c ∈ foldCodes r) :
    ∃ i, i ≤ r.fold ∧ c = (r.logDomain - i, ceilDivPow2 r.dim i) := by
  simp only [foldCodes, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩

theorem foldCodes_folded (r : Round) : (r.logDomain - r.fold, ceilDivPow2 r.dim r.fold) ∈ foldCodes r :=
  List.mem_map.mpr ⟨r.fold, List.mem_range.mpr (by omega), rfl⟩

theorem foldCodes_rate {r : Round} {c : Nat × Nat} (h : c ∈ foldCodes r) :
    c.2 * (rate r).den ≤ (rate r).num * 2 ^ c.1 := by
  obtain ⟨i, hi, rfl⟩ := mem_foldCodes h
  exact (Frac.le_def _ _).mp (maxRateAux_ge r.dim r.logDomain r.fold i hi)

theorem foldCodes_le {r : Round} {c : Nat × Nat} (h : c ∈ foldCodes r) : c.1 ≤ r.logDomain := by
  obtain ⟨i, _, rfl⟩ := mem_foldCodes h
  exact Nat.sub_le _ _

theorem udMca_mono {a b : Nat} (h : a ≤ b) : udMca a ≤ udMca b :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem johnsonMca_mono {a b : Nat} (h : a ≤ b) (rho sLo : Frac) (j : Nat) :
    johnsonMca a rho sLo j ≤ johnsonMca b rho sLo j :=
  Frac.ofDiv_mono _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) 2))))

theorem radOk_uniqueDecoding {U : Unmodelled} (h : BCIKS20_Thm1_4_UniqueDecoding U) (r : Round)
    (hc : roundCert .uniqueDecoding r = true) : RadOk U r (radOf .uniqueDecoding r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨h.1 _ _ hc.1 hc.2, fun c hcm => ?_, h.2 _ _ _ hc.1 hc.2 (foldCodes_rate (foldCodes_folded r))⟩
  exact Frac.le_trans (h.2 _ _ _ hc.1 hc.2 (foldCodes_rate hcm)) (udMca_mono (foldCodes_le hcm))

theorem radOk_johnson {U : Unmodelled} (h : BCIKS20_Thm1_5_Johnson U) (r : Round)
    (hc : roundCert .johnson r = true) : RadOk U r (radOf .johnson r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  refine ⟨h.1 r.logDomain (rate r) _ _ r.eta h1 h2 h3 h4 h5 h6 h7, fun c hcm => ?_,
    h.2 _ _ (rate r) _ _ r.eta (h8 _ (foldCodes_folded r)) h1 h2 h3 h4 h5 h6 h7⟩
  exact Frac.le_trans (h.2 c.1 c.2 (rate r) _ _ r.eta (h8 c hcm) h1 h2 h3 h4 h5 h6 h7)
    (johnsonMca_mono (foldCodes_le hcm) _ _ _)

theorem radOk_johnsonLinear {U : Unmodelled} (h : DKT26_Thm5_12_JohnsonLinear_Preprint U) (r : Round)
    (hc : roundCert .johnsonLinear r = true) : RadOk U r (radOf .johnsonLinear r) := by
  simp only [roundCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, hcodes⟩ := hc
  have key : ∀ c ∈ foldCodes r, U.mca c.1 c.2 (johnsonTheta (sqrtHi (rate r)) r.eta)
      ≤ jlCodeMca c.1 c.2 (johnsonTheta (sqrtHi (rate r)) r.eta) :=
    fun c hcm => h.2 c.1 c.2 (johnsonTheta (sqrtHi (rate r)) r.eta) (hcodes c hcm)
  refine ⟨h.1 r.logDomain (rate r) (sqrtHi (rate r)) r.eta h1 h2 h3, fun c hcm => ?_,
    key _ (foldCodes_folded r)⟩
  exact Frac.le_trans (key c hcm) (le_maxList (List.mem_map.mpr ⟨c, hcm, rfl⟩))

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
  nonempty : s.rounds ≠ []
  certs : s.rounds.all (roundCert s.regime) = true
  terms : termsOk s = true
  side : sideOk s = true
  budget264 : budget (kBound s) ≤ Frac.twoNeg 264
  qrom : qromEnvelope logQueryBudget (challengeRounds s) (budget (kBound s)) ≤ Frac.twoNeg targetBits
  rom : romEnvelope logQueryBudget (budget (kBound s)) ≤ Frac.twoNeg 200

theorem checked_of_check {s : Schedule} (h : check s = true) : Checked s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Every term of a checked schedule is at most the budget: the arithmetic, with no hypothesis. -/
theorem terms_le_budget {s : Schedule} (h : check s = true) : ∀ t ∈ terms s, t ≤ budget (kBound s) := by
  have := (checked_of_check h).terms
  simp only [termsOk, List.all_eq_true, decide_eq_true_eq] at this
  exact this

/-- **Round-by-round error.** Under the WHIR round-by-round claims (plain and with proof of
work) and the regime's proximity claim, a checked schedule has round-by-round soundness error at
most `budget (kBound s)`. -/
theorem rbr_le_budget (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (s : Schedule) (hP : ProximityFor U s.regime) (h : check s = true) : U.rbr s ≤ budget (kBound s) := by
  have hc := checked_of_check h
  have hrad : ∀ p ∈ s.rounds.zip (rads s), RadOk U p.1 p.2 := by
    intro p hp
    obtain ⟨hmem, heq⟩ := mem_zip_map (radOf s.regime) s.rounds p hp
    rw [heq]
    exact hP p.1 (List.all_eq_true.mp hc.certs p.1 hmem)
  rcases Nat.eq_zero_or_pos s.grind with hz | hz
  · exact hW s (rads s) _ hz hc.nonempty (by simp [rads]) hrad (terms_le_budget h)
  · exact hG s (rads s) _ hz hc.nonempty (by simp [rads]) hrad (terms_le_budget h)

/-- The round-by-round soundness error of a checked schedule is at most `2^-264`. -/
theorem rbr_le_264 (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (s : Schedule) (hP : ProximityFor U s.regime) (h : check s = true) : U.rbr s ≤ Frac.twoNeg 264 :=
  Frac.le_trans (rbr_le_budget U hW hG s hP h) (checked_of_check h).budget264

/-- **QROM level.** Under the three claims, a checked schedule has soundness error at most
`2^-128` against `2^64` quantum random-oracle queries. -/
theorem qrom_le (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U) (s : Schedule) (hP : ProximityFor U s.regime) (h : check s = true) :
    U.qrom s logQueryBudget ≤ Frac.twoNeg targetBits :=
  Frac.le_trans (hQ s _ logQueryBudget (by decide) (rbr_le_budget U hW hG s hP h) (checked_of_check h).side)
    (checked_of_check h).qrom

/-- **Classical level.** A checked schedule has soundness error at most `2^-200` against `2^64`
classical random-oracle queries (`t eps_RBR + 4 t^2 / 2^400` on 400-bit Merkle digests). -/
theorem rom_le (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U) (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hR : RomEnvelope_AsStated U) (s : Schedule) (hP : ProximityFor U s.regime) (h : check s = true) :
    U.rom s logQueryBudget ≤ Frac.twoNeg 200 :=
  Frac.le_trans (hR s _ logQueryBudget (rbr_le_budget U hW hG s hP h)) (checked_of_check h).rom

/-! ## Building a schedule from its plan, and its descriptor line -/

/-- Rounds from the first round's dimension and domain and the per-round
`(fold, queries, oodNext, eta)`: the dimension is divided by `2^fold` rounding up and the domain
halves each round. -/
def buildRounds : Nat → Nat → List (Nat × Nat × Nat × Nat) → List Round
  | _, _, [] => []
  | dim, d, (k, t, o, j) :: rest => ⟨k, d, dim, t, o, j⟩ :: buildRounds (ceilDivPow2 dim k) (d - 1) rest

/-- Rounds from the first round's dimension and per-round `(fold, logDomain, queries, oodNext, eta)`,
supporting adaptive domain shrinkage (`logDomain` may step down by up to `fold` per round). -/
def buildRoundsAt : Nat → List (Nat × Nat × Nat × Nat × Nat) → List Round
  | _, [] => []
  | dim, (k, d, t, o, j) :: rest => ⟨k, d, dim, t, o, j⟩ :: buildRoundsAt (ceilDivPow2 dim k) rest

/-- Blinding cells of zero-knowledge mode: `(min t0 fibers + 5 ZK_OOD) 2^k0`, before `dim0Of` raises
the committed dimension to a multiple of `2^folds`. -/
def blindCells (zk : Bool) (logDomain0 : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | (k, t, _, _) :: _ => if zk then (Nat.min t (2 ^ (logDomain0 - k)) + 5 * zkOod) * 2 ^ k else 0
  | [] => 0

def blindCellsAt (zk : Bool) : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | (k, d, t, _, _) :: _ => if zk then (Nat.min t (2 ^ (d - k)) + 5 * zkOod) * 2 ^ k else 0
  | [] => 0

/-- The committed dimension: `2^n` coefficients and `b` blinding cells, raised to a multiple of
`2^folds` with the extra cells blinders too. The verifier fixes only the final polynomial's length,
so it holds a round to that length times `2^(folds left)`; with the raise every round's dimension
is the next one's times `2^fold`, and those are the dimensions the rounds are analysed at. -/
def dim0Of (n b folds : Nat) : Nat := ceilDivPow2 (2 ^ n + b) folds * 2 ^ folds

def build (regime : Regime) (n : Nat) (zk : Bool) (logDomain0 ood0 : Nat)
    (plan : List (Nat × Nat × Nat × Nat)) (grind : Nat := 0) : Schedule :=
  ⟨regime, n, zk, ood0,
    buildRounds (dim0Of n (blindCells zk logDomain0 plan) (plan.map (·.1)).sum) logDomain0 plan, grind⟩

def buildWithDomains (regime : Regime) (n : Nat) (zk : Bool) (ood0 : Nat)
    (plan : List (Nat × Nat × Nat × Nat × Nat)) (grind : Nat := 0) : Schedule :=
  ⟨regime, n, zk, ood0, buildRoundsAt (dim0Of n (blindCellsAt zk plan) (plan.map (·.1)).sum) plan, grind⟩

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
  let pow := if s.grind = 0 then "" else s!" grind={s.grind}"
  s!"whir regime={s.regime.name} plan={plan} n={s.numVars} zk={s.zk.toNat} vars={vars} blind={blind} mask={mask} ood0={s.ood0} final={vars - folds}/{finalDim} k={challengeRounds s} rbr_sixteenths={rbrSixteenthBits s} rounds={",".intercalate rs}{pow}"

/-! ## Pair openings

A pair opening (`PairSchedule` of `schedule.rs`, `dsig_whir::pair`) opens two commitments made
with the same round 0 and then one stacked oracle `G`: round 0 (fold `k0`) of each commitment, a
combination challenge `xi`, and the rounds of `G`, whose first code has dimension
`2 ceil (D_0 / 2^k0)` on `2^(d_0 - 1)` points. Its round-by-round terms (`pairTermsWith`) are the
single schedule's round-0 terms except the shift (out-of-domain, combination, the `k0` fold
terms, the mask line), the `Batch` term `l_0^2 / |E|`, the round-0 shift with the query part
charged twice and `l_G (2 t_0 + s_G + 1) / |E|` for the new constraints on `G`, and the terms of
`G`'s rounds as a schedule without zero knowledge. -/

structure PairSchedule where
  regime : Regime
  numVars : Nat
  zk : Bool
  ood0 : Nat
  r0 : Round
  gOod : Nat
  g : List Round
  /-- Proof-of-work bits on every query challenge (the shared round-0 queries and `G`'s). -/
  grind : Nat
  deriving DecidableEq, Repr

/-- Every round's dimension is divisible by `2^fold`. The verifier fixes only the final
polynomial's length and holds a round to that length times `2^(folds left)`; for rounds whose
dimensions are chained by `ceilDivPow2` (`buildRoundsAt`), those are the rounds' own dimensions
exactly when every division is exact. -/
def roundsExact (rs : List Round) : Bool := rs.all fun r => decide (r.dim % 2 ^ r.fold = 0)

/-- A pair's dimensions are the ones its verifier enforces: round 0's and `G`'s divisions are
exact, and `G` starts at twice round 0's folded dimension. -/
def PairSchedule.dimsExact (p : PairSchedule) : Bool :=
  roundsExact (p.r0 :: p.g) && decide ((p.g.head?.map (·.dim)) = some (2 * (p.r0.dim / 2 ^ p.r0.fold)))

/-- The rounds of `G` as a schedule (no zero knowledge; its out-of-domain samples first). -/
def PairSchedule.gSchedule (p : PairSchedule) : Schedule := ⟨p.regime, p.numVars, false, p.gOod, p.g, p.grind⟩

/-- The pair's terms for given proximity parameters of round 0 and of `G`'s rounds. -/
def pairTermsWith (p : PairSchedule) (x : Rad) (gs : List Rad) : List Frac :=
  let lG := (gs.head?.map (·.list)).getD 0
  [oodTerm x.list p.r0.dim p.ood0, combineTerm x.list p.ood0] ++ List.replicate p.r0.fold (foldTerm x)
    ++ (if p.zk then [maskTerm x] else [])
    ++ [overE (x.list ^ 2),
        (2 : Frac) * x.theta ^ p.r0.queries * Frac.twoNeg p.grind + overE (lG * (2 * p.r0.queries + p.gOod + 1))]
    ++ termsWith p.gSchedule gs

def pairTerms (p : PairSchedule) : List Frac :=
  pairTermsWith p (radOf p.regime p.r0) (rads p.gSchedule)

/-- The challenge-round bound the pair's target is sized with. -/
def pairKBound (p : PairSchedule) : Nat :=
  2 * (p.r0.fold + 3) + 1 + 3 + (p.g.map (·.fold)).sum + 3 * p.g.length

/-- Challenge rounds: per commitment out-of-domain, gamma, `k0` sumcheck rounds and the mask;
then `xi`; then `G`'s. -/
def pairChallengeRounds (p : PairSchedule) : Nat :=
  2 * ((if 0 < p.ood0 then 1 else 0) + 1 + p.r0.fold + p.zk.toNat) + 1 + challengeRounds p.gSchedule

/-- The shape conditions of the QROM envelope: challenge rounds, both openings' queries, depth,
and domain subgroup inclusion across round 0 and `G`. -/
def pairSideOk (p : PairSchedule) : Bool :=
  decide (pairChallengeRounds p ≤ pairKBound p) && decide (pairChallengeRounds p < 2 ^ 9)
    && decide (2 * (p.r0.queries + verifierQueries p.gSchedule) + pairChallengeRounds p ≤ 2 ^ 15)
    && decide (Nat.max (p.r0.logDomain - p.r0.fold) (maxDepth p.gSchedule) ≤ 28)
    && domainsOk (p.r0 :: p.g)

def pairCheck (p : PairSchedule) : Bool :=
  !p.g.isEmpty && roundCert p.regime p.r0 && p.g.all (roundCert p.regime)
    && (pairTerms p).all (fun t => decide (t ≤ budget (pairKBound p))) && pairSideOk p
    && decide (budget (pairKBound p) ≤ Frac.twoNeg 264)
    && decide (qromEnvelope logQueryBudget (pairChallengeRounds p) (budget (pairKBound p)) ≤ Frac.twoNeg targetBits)

/-- **Named hypothesis (not proved here).** The round-by-round soundness of a pair opening, as
`schedule.rs` (`PairSchedule::new`) analyses it: if round 0's code and every code met while
folding it, and the codes of `G`'s rounds, have the claimed list sizes and agreement errors, the
pair's round-by-round error is at most the largest of `pairTermsWith`. The pair is this
repository's construction (`crates/dsig-whir/src/pair.rs`); the statement extends ACFY24
Theorem 5.2 by the batching step and is not a theorem of a paper. `rbrPair` is not tied to the
verifier `verify_pair`. Like `ACFY24_Thm5_2_RbrTerms` it is stated for every pair with a round of
`G` and no proof of work, including shapes `PairSchedule::new` refuses (fold sizes, final
variables), which `pairCheck` does not test. -/
def PairRbrTerms_AsAnalysed (U : Unmodelled) (rbrPair : PairSchedule → Frac) : Prop :=
  ∀ (p : PairSchedule) (x : Rad) (gs : List Rad) (eps : Frac), p.grind = 0 → p.g ≠ [] → gs.length = p.g.length →
    RadOk U p.r0 x → (∀ q ∈ p.g.zip gs, RadOk U q.1 q.2) → (∀ t ∈ pairTermsWith p x gs, t ≤ eps) →
    rbrPair p ≤ eps

/-- **Named hypothesis (not proved here).** `PairRbrTerms_AsAnalysed` for a pair with
`grind > 0` bits of proof of work on every query challenge (`PairSchedule::with_grinding`): the
round-0 shift term's query part and the shift and final terms of `G` carry `2^-grind`, by the
step of `ProofOfWork_RbrTerms_AsAnalysed` (counted by `groundChallenges_fraction`). -/
def PairProofOfWork_RbrTerms_AsAnalysed (U : Unmodelled) (rbrPair : PairSchedule → Frac) : Prop :=
  ∀ (p : PairSchedule) (x : Rad) (gs : List Rad) (eps : Frac), 0 < p.grind → p.g ≠ [] → gs.length = p.g.length →
    RadOk U p.r0 x → (∀ q ∈ p.g.zip gs, RadOk U q.1 q.2) → (∀ t ∈ pairTermsWith p x gs, t ≤ eps) →
    rbrPair p ≤ eps

/-- **Named hypothesis (not proved here).** The QROM envelope of `CDHZ25_QromEnvelope` for the
compiled pair opening, with the pair's challenge rounds and both openings' queries in the side
conditions (`pairSideOk`); the same source and constants as the single-opening statement. -/
def PairQromEnvelope (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac) : Prop :=
  ∀ (p : PairSchedule) (eps : Frac) (logT : Nat), 24 ≤ logT → rbrPair p ≤ eps → pairSideOk p = true →
    qromPair p logT ≤ qromEnvelope logT (pairChallengeRounds p) eps

theorem pair_rbr_le_budget (U : Unmodelled) (rbrPair : PairSchedule → Frac)
    (hW : PairRbrTerms_AsAnalysed U rbrPair) (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair) (p : PairSchedule)
    (hP : ProximityFor U p.regime) (h : pairCheck p = true) : rbrPair p ≤ budget (pairKBound p) := by
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩ := h
  have hrad : ∀ q ∈ p.g.zip (rads p.gSchedule), RadOk U q.1 q.2 := by
    intro q hq
    obtain ⟨hmem, heq⟩ := mem_zip_map (radOf p.regime) p.g q hq
    rw [heq]
    exact hP q.1 (h2 q.1 hmem)
  rcases Nat.eq_zero_or_pos p.grind with hz | hz
  · exact hW p _ (rads p.gSchedule) _ hz h0 (by simp [rads, PairSchedule.gSchedule]) (hP p.r0 h1) hrad h3
  · exact hG p _ (rads p.gSchedule) _ hz h0 (by simp [rads, PairSchedule.gSchedule]) (hP p.r0 h1) hrad h3

/-- **Pair, round-by-round.** Under the pair analyses and the regime's proximity claim, a pair
passing `pairCheck` has round-by-round error at most `budget (pairKBound p) ≤ 2^-264`. -/
theorem pair_rbr_le_264 (U : Unmodelled) (rbrPair : PairSchedule → Frac)
    (hW : PairRbrTerms_AsAnalysed U rbrPair) (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair) (p : PairSchedule)
    (hP : ProximityFor U p.regime) (h : pairCheck p = true) : rbrPair p ≤ Frac.twoNeg 264 := by
  have hb := pair_rbr_le_budget U rbrPair hW hG p hP h
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Frac.le_trans hb h.1.2

/-- **Pair, QROM level.** Under the pair analysis, its QROM envelope and the regime's proximity
claim, a pair passing `pairCheck` has soundness error at most `2^-128` against `2^64` quantum
random-oracle queries. -/
theorem pair_qrom_le (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac)
    (hW : PairRbrTerms_AsAnalysed U rbrPair) (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair)
    (hQ : PairQromEnvelope rbrPair qromPair) (p : PairSchedule)
    (hP : ProximityFor U p.regime) (h : pairCheck p = true) :
    qromPair p logQueryBudget ≤ Frac.twoNeg targetBits := by
  have hb := pair_rbr_le_budget U rbrPair hW hG p hP h
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Frac.le_trans (hQ p _ logQueryBudget (by decide) hb h.1.1.2) h.2

/-- Toy lower-bound RBR floor `(maxClaims + ood0) / |E|` for a pair schedule (consistency witness
only — NOT a proof of pair WHIR soundness). -/
def toyPairFloorRbr (p : PairSchedule) : Frac :=
  if p.g.isEmpty then 0 else overE (maxClaims + p.ood0)

/-- Toy `[CDHZ25]` QROM envelope evaluated at `toyPairFloorRbr p` (consistency witness only). -/
def toyPairFloorQrom (p : PairSchedule) (logT : Nat) : Frac :=
  qromEnvelope logT (pairChallengeRounds p) (toyPairFloorRbr p)

private theorem toyPairFloorRbr_le_of_terms (p : PairSchedule) (x : Rad) (gs : List Rad)
    (eps : Frac) (hne : p.g ≠ []) (hr0 : RadOk Unmodelled.consistencyWitness p.r0 x)
    (hterms : ∀ t ∈ pairTermsWith p x gs, t ≤ eps) :
    toyPairFloorRbr p ≤ eps := by
  cases hg : p.g with
  | nil => exact absurd hg hne
  | cons _ _ =>
    have hlist : 1 ≤ x.list := hr0.1
    have hcomb_mem : combineTerm x.list p.ood0 ∈ pairTermsWith p x gs := by
      unfold pairTermsWith
      simp
    have hle_comb : overE (maxClaims + p.ood0) ≤ combineTerm x.list p.ood0 := by
      unfold combineTerm
      apply overE_mono
      calc maxClaims + p.ood0 = 1 * (maxClaims + p.ood0) := (Nat.one_mul _).symm
        _ ≤ x.list * (maxClaims + p.ood0) := Nat.mul_le_mul_right _ hlist
    unfold toyPairFloorRbr
    rw [hg]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact Frac.le_trans hle_comb (hterms _ hcomb_mem)

/-- Consistency check ONLY: the pair literature hypotheses are jointly satisfiable by the toy
lower-bound model (`Unmodelled.consistencyWitness`, `toyPairFloorRbr`, `toyPairFloorQrom`). -/
theorem pair_hypotheses_consistent :
    PairRbrTerms_AsAnalysed .consistencyWitness toyPairFloorRbr
      ∧ PairProofOfWork_RbrTerms_AsAnalysed .consistencyWitness toyPairFloorRbr
      ∧ PairQromEnvelope toyPairFloorRbr toyPairFloorQrom :=
  ⟨fun p x gs eps _ hne _ hr0 _ hterms => toyPairFloorRbr_le_of_terms p x gs eps hne hr0 hterms,
   fun p x gs eps _ hne _ hr0 _ hterms => toyPairFloorRbr_le_of_terms p x gs eps hne hr0 hterms,
   fun p _ logT _ hrbr _ => qromEnvelope_mono logT (pairChallengeRounds p) hrbr⟩

/-- Pair rounds from the plan: round 0 `(k0, t0, eta0)` on `2^d0` points with the zero-knowledge
blinding of a single schedule, raised to a multiple of `2^(k0 + folds of G - 1)` (`dim0Of`; `G`'s
first fold takes the stacking variable), then `G`'s rounds from dimension `2 (D_0 / 2^k0)` on
`2^(d0 - 1)` points. -/
def buildPair (regime : Regime) (n : Nat) (zk : Bool) (d0 ood0 : Nat) (r0 : Nat × Nat × Nat)
    (gOod : Nat) (gplan : List (Nat × Nat × Nat × Nat)) (grind : Nat := 0) : PairSchedule :=
  let (k0, t0, j0) := r0
  let dim0 := dim0Of n (blindCells zk d0 [(k0, t0, 0, j0)]) (k0 + (gplan.map (·.1)).sum - 1)
  ⟨regime, n, zk, ood0, ⟨k0, d0, dim0, t0, 0, j0⟩, gOod, buildRounds (2 * ceilDivPow2 dim0 k0) (d0 - 1) gplan, grind⟩

/-- Pair rounds with explicit per-round `logDomain` for `G` (supporting adaptive domain shrinkage). -/
def buildPairWithDomains (regime : Regime) (n : Nat) (zk : Bool) (d0 ood0 : Nat) (r0 : Nat × Nat × Nat)
    (gOod : Nat) (gplan : List (Nat × Nat × Nat × Nat × Nat)) (grind : Nat := 0) : PairSchedule :=
  let (k0, t0, j0) := r0
  let dim0 := dim0Of n (blindCells zk d0 [(k0, t0, 0, j0)]) (k0 + (gplan.map (·.1)).sum - 1)
  ⟨regime, n, zk, ood0, ⟨k0, d0, dim0, t0, 0, j0⟩, gOod, buildRoundsAt (2 * ceilDivPow2 dim0 k0) gplan, grind⟩

def sixteenthsOf (l : List Frac) : Nat :=
  match (l.filter fun t => decide (0 < t.num)).map sixteenthBits with
  | [] => 0
  | b :: bs => bs.foldl Nat.min b

/-- The descriptor line compared with the Rust calculator's pair. -/
def pairLine (p : PairSchedule) : String :=
  let blind := p.r0.dim - 2 ^ p.numVars
  let vars := Nat.max (clog2 p.r0.dim) (p.numVars + p.zk.toNat)
  let gVars := vars - p.r0.fold + 1
  let finalDim := (p.g.getLast?.map fun r => ceilDivPow2 r.dim r.fold).getD 0
  let rs := p.g.map fun r => s!"{r.fold}:{r.logDomain}:{r.dim}:{r.queries}:{r.oodNext}:{r.eta}"
  let r := p.r0
  let pow := if p.grind = 0 then "" else s!" grind={p.grind}"
  s!"whir-pair regime={p.regime.name} n={p.numVars} zk={p.zk.toNat} vars={vars} blind={blind} ood0={p.ood0} g_ood={p.gOod} final={gVars - (p.g.map (·.fold)).sum}/{finalDim} k={pairChallengeRounds p} rbr_sixteenths={sixteenthsOf (pairTerms p)} r0={r.fold}:{r.logDomain}:{r.dim}:{r.queries}:{r.eta} rounds={",".intercalate rs}{pow}"

/-! ## Weakened schedules, for the falsifiers -/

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

/-- One query fewer in round 0 (`i = 0`) or in round `i - 1` of `G`. -/
def PairSchedule.fewerQueries (p : PairSchedule) : Nat → PairSchedule
  | 0 => { p with r0 := { p.r0 with queries := p.r0.queries - 1 } }
  | i + 1 => { p with g := mapNth (fun r => { r with queries := r.queries - 1 }) i p.g }

/-- Round `i` analysed with `eta` index one lower (`j - 1`): a smaller agreement, so a larger
list and a larger `[DKT26]` multiplicity. The calculator takes the least `j` that reaches the
round's query count, so at `j - 1` a field-size term (fold, mask, out-of-domain or combination)
must fail. -/
def smallerEta (s : Schedule) (i : Nat) : Schedule :=
  { s with rounds := mapNth (fun r => { r with eta := r.eta - 1 }) i s.rounds }

/-- Every round with `eta` index above `1`, analysed at one lower, fails the term check. -/
def etaTight (s : Schedule) : Bool :=
  (List.range s.rounds.length).all fun i =>
    ((s.rounds.drop i).head?.map (·.eta)).getD 0 ≤ 1 || !termsOk (smallerEta s i)

/-- Round `i` of a pair (`0` the shared round 0, `i + 1` round `i` of `G`) analysed with `eta`
index one lower. -/
def PairSchedule.smallerEta (p : PairSchedule) : Nat → PairSchedule
  | 0 => { p with r0 := { p.r0 with eta := p.r0.eta - 1 } }
  | i + 1 => { p with g := mapNth (fun r => { r with eta := r.eta - 1 }) i p.g }

def pairTermsOk (p : PairSchedule) : Bool := (pairTerms p).all fun t => decide (t ≤ budget (pairKBound p))

/-- Every round of `G` with `eta` index above `1`, analysed at one lower, fails the pair's term
check. (Round 0 is excluded: `PairSchedule::new` sizes it one target bit higher, so it has slack
at the pair's budget by construction.) -/
def pairEtaTight (p : PairSchedule) : Bool :=
  (List.range p.g.length).all fun i =>
    ((p.g.drop i).head?.map (·.eta)).getD 0 ≤ 1 || !pairTermsOk (p.smallerEta (i + 1))

end Dsig.ConcreteSecurity.Whir
