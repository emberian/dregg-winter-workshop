import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.HidingRows
import Dsig.ConcreteSecurity.SolanaOpening
import Dsig.Spine.IntMulExponent
import Dsig.Piop.TwistSumcheck
import Dsig.Tactics.StdAxioms
import Dsig.Piop.LinearCapabilityChannel

/-!
# The challenge field's width by tier: which widths each target admits, and the term that binds

The binary-field proof system draws its challenges from the target's challenge field
(`Target.fieldBits`, `Dsig.BinField.ChallengeField`: `GF(2^192)` at Common128 and Everyday80,
`GF(2^320)` at the others). Every soundness term with the field's size `q`
in its denominator is a count of bad challenges over `q`; at a width of `b` bits the same counts
stand over `2^b`. This module states the accounting the row sets use (`Row.levelOk`: every round at
most `2^-rbrBits`, and the target's envelope at most `2^-soundnessBits`) at any width `b`, and the
terms outside the opening at their counted numerators, so that each target's least width is
computed, not estimated.

## The opening (`Row`, the row sets of `Dsig.ConcreteSecurity`)

`rbrAt b r` (`Dsig.ConcreteSecurity.BinPcsPlan.rbrAt`) is `binPcsRbrErrorPow` with `q = 2^b`:
`max(l (K - 1)/q, (b - 1) l/q, 2 l/q, theta^t 2^-credit + mca_b/q^2)`, where

* `l (K - 1)` is the claim batch (`K = Row.maxClaims = 1024` claims combined by powers of one
  challenge `eta`, `Dsig.Spine.Batch`);
* `(b - 1) l` is the ring switch: the combined lanes' `b` bits as a polynomial of degree below `b`
  in `alpha` (`binPcs_ring_switch_sound`: at most `319` values of `alpha` at `b = 320`);
* `2 l` the fold rounds' degree-2 sum-check (`affOk`);
* `mca_b = BinPcsAffine.mcaSumAt b`: `[CWYZ26]` Theorem 4.10's numerator `l_B q + D^2 + ...` at
  every level with `q = 2^b` (its hypotheses do not involve `q`; `max(q, C(n, 2)) = q` needs
  `q >= 2^128`, true for every width here).

`Row.rbr` is `rbrAt r.target.fieldBits r` (`Dsig.ConcreteSecurity.BinPcsPlan.rbrAt`), and
`levelOkAt_fieldBits`: `levelOkAt` at the target's width is `Row.levelOk`. So every statement here
at a target's width is the kernel-checked accounting of the row sets: `everyday80_chain_192` and
`everyday80_offchain_192` are `Row.levelOk` of the Everyday80 rows (`Target.fieldBits everyday80 =
192`), and the Common128 rows' `_check` theorems hold at `192` bits the same way.

`bindingTerm b r` names the largest of the terms no query count lowers (the three field terms and
`mca_b/q^2`). `levelOkAt_false_of_narrow`: below `b = rbrBits + 10` the claim batch alone
(`1023 l / 2^b`) exceeds the level, whatever the query count; `narrow_fields_fail` is that for
`Classical128` at `192` bits and `Qrom128` and `Qrom148` at `256`.

## Outside the opening (`CoTerm`): the counted theorems' numerators

Each is the numerator of a counted soundness theorem over `GF(2^320)`; as a round-by-round
bound it is the sum over the sub-protocol's rounds, which bounds each round's (conservative by at
most the round count):

* the multiplier (`chain_count_field`): `IntMulExponent.errorNumerator n m mm kb G K D0 D1`;
* the hash coprocessor's skip zerocheck (`ArxSkipSound.skipZerocheck_count`):
  `(V - min 8 V) + (M - 1) + 255 + 3 V`;
* the channel (`LinearCapabilityChannel.ufd_channel_eval_sound_bound`): `max(|emits|, |recvs|)`,
  ONE challenge `gamma` against a product of degree `N` in it: the only term here that grows
  with the table rather than with its logarithm;
* the hiding opening's public-input batch (`UniformZkVerifySound`): `64 |pubIo| - 1`; its zero-check
  and degree-3 sum-check: `4 (rowVars + 6)`;
* Twist memory (`TwistSumcheck.twist_error_numerator`): `twistErrorNumerator kappa tau d wide links`;
* the link's one-hot check (`PointerLinkBatch`): `2 w + m + Q`.

`CoTerm.admitsAt b t numer`: `numer / 2^b` is at most the target's level and its envelope (at
`k = 256` challenge rounds, the most `Row.rounds_le_256_of_meets` allows) at most the target's
bound.
-/

namespace Dsig.Cost.FieldWidth

set_option autoImplicit false
set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.Spine (binPcsQueryTerm binPcsRbrErrorPow binPcsFieldSize classicalEnvelopeAt qromEnvelopeAt)

/-! ## The opening's round-by-round error at width `b`

`Dsig.ConcreteSecurity.BinPcsPlan.rbrAt` (with `BinPcsShape.proximityAt`), of which `Row.rbr` is the value at
the target's width. -/

/-- The opening's round terms at `q = 2^b` from `(l, mca)`: the claim batch `l (K - 1)`, the ring
switch `(b - 1) l`, the sum-check `2 l`, and the query round with the proximity gap. -/
def termsAt (b : Nat) (lm : Nat × Nat) : List (String × Frac) :=
  [ ("claim batch", ⟨lm.1 * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩),
    ("ring switch", ⟨(b - 1) * lm.1, 2 ^ b, Nat.two_pow_pos b⟩),
    ("sum-check", ⟨2 * lm.1, 2 ^ b, Nat.two_pow_pos b⟩),
    ("proximity gap", ⟨lm.2, 2 ^ (2 * b), Nat.two_pow_pos _⟩) ]

/-- The largest of the round terms no query count lowers, by name (`none` when the analysis
fails at the row's witness). -/
def bindingTerm (b : Nat) (r : Row) : String :=
  match r.shape.proximityAt b with
  | none => "no proximity witness"
  | some lm => ((termsAt b lm).foldl (fun (acc : String × Frac) x => if acc.2 < x.2 then x else acc)
      ("none", 0)).1

/-- The target's envelope over an error `eps` at its digest width (`Row.soundness` with `eps` for
`r.rbr`). -/
def envelope (t : Target) (k : Nat) (eps : Frac) : Frac :=
  match t with
  | .classical128 => Dsig.Spine.classicalEnvelopeAt (8 * t.digestBytes) eps
  | .qrom128 | .qrom148 => Dsig.Spine.qromEnvelopeAt 64 k (8 * t.digestBytes) eps
  | .common128 => eps
  | .everyday80 => Row.everyday80Envelope (8 * t.digestBytes) k eps

theorem envelope_rbr (r : Row) : envelope r.target r.challengeRounds r.rbr = r.soundness := by
  unfold envelope Row.soundness; cases r.target <;> rfl

/-- `Row.levelOk` at width `b`. -/
def levelOkAt (b : Nat) (r : Row) : Bool :=
  decide (rbrAt b r ≤ Frac.twoNeg r.rbrBits) &&
    decide (envelope r.target r.challengeRounds (rbrAt b r) ≤ Frac.twoNeg r.soundnessBits)

/-- `levelOkAt` at the target's width is `Row.levelOk`: the row sets' kernel-checked accounting. -/
theorem levelOkAt_fieldBits (r : Row) : levelOkAt r.target.fieldBits r = r.levelOk := by
  unfold levelOkAt Row.levelOk
  rw [← envelope_rbr]
  rfl

/-- **Below `rbrBits + 10` bits no query count meets the level.** The claim batch alone,
`1023 l / 2^b`, exceeds `2^-rbrBits` when `2^b < 1023 · 2^rbrBits` and the analysis at `b` gives a
list bound `l ≥ 1`. -/
theorem rbrAt_gt_of_narrow (b : Nat) (r : Row) (l mca : Nat) (hp : r.shape.proximityAt b = some (l, mca))
    (hl : 1 ≤ l) (hb : 2 ^ b < 1023 * 2 ^ r.rbrBits) : ¬ rbrAt b r ≤ Frac.twoNeg r.rbrBits := by
  intro h
  unfold rbrAt at h
  rw [hp] at h
  simp only [Option.getD_some] at h
  have h1 := Frac.le_trans (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _)) h
  rw [Frac.le_def] at h1
  simp only [Frac.twoNeg, Row.maxClaims, Nat.one_mul] at h1
  have h2 : 1023 * 2 ^ r.rbrBits ≤ l * (1024 - 1) * 2 ^ r.rbrBits :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem levelOkAt_false_of_narrow (b : Nat) (r : Row) (l mca : Nat)
    (hp : r.shape.proximityAt b = some (l, mca)) (hl : 1 ≤ l) (hb : 2 ^ b < 1023 * 2 ^ r.rbrBits) :
    levelOkAt b r = false := by
  unfold levelOkAt
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inl (rbrAt_gt_of_narrow b r l mca hp hl hb)

/-- **`Classical128` at `GF(2^192)`, `Qrom128` and `Qrom148` at `GF(2^256)`: no row, at any query
count, grinding or schedule, meets the level** once its list holds a member. -/
theorem narrow_fields_fail (r : Row) (b l mca : Nat) (hp : r.shape.proximityAt b = some (l, mca))
    (hl : 1 ≤ l)
    (hw : (r.target = .classical128 ∧ b = 192) ∨ (r.target = .qrom128 ∧ b = 256) ∨
      (r.target = .qrom148 ∧ b = 256)) :
    levelOkAt b r = false := by
  apply levelOkAt_false_of_narrow b r l mca hp hl
  rcases hw with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;> simp only [Row.rbrBits, ht] <;> decide

/-- The least query count in `1 .. 1024` meeting the level at width `b` (the level is monotone in
the count), by bisection; `none` when even `1024` queries miss it. -/
def leastQueriesAt (b : Nat) (r : Row) : Option Nat := Id.run do
  let ok := fun t => levelOkAt b { r with queries := t }
  if !ok 1024 then return none
  let mut x := 1
  let mut y := 1024
  for _ in [0:12] do
    if x < y then
      let mid := x + (y - x) / 2
      if ok mid then y := mid else x := mid + 1
  return some x

/-- The least width in `64 .. 512` at which some query count meets the row's target, by bisection
(every term falls as the width grows). -/
def leastWidth (r : Row) : Option Nat := Id.run do
  let ok := fun b => (leastQueriesAt b r).isSome
  if !ok 512 then return none
  let mut x := 64
  let mut y := 512
  for _ in [0:10] do
    if x < y then
      let mid := x + (y - x) / 2
      if ok mid then y := mid else x := mid + 1
  return some x

/-! ## Terms outside the opening -/

/-- A counted term outside the opening: its name and its numerator over `q`. -/
structure CoTerm where
  name : String
  numer : Nat
  deriving Repr

/-- Rounds the whole-proof envelope charges for a term outside the opening: the most a row allows
(`Row.rounds_le_256_of_meets`). -/
def coRounds : Nat := 256

/-- `numer / 2^b` meets target `t`'s level and its envelope. -/
def CoTerm.admitsAt (b : Nat) (t : Target) (c : CoTerm) : Bool :=
  let r : Row := ⟨0, t, 0, [], 0, 0, 0, 0, 0, 0⟩
  let e : Frac := ⟨c.numer, 2 ^ b, Nat.two_pow_pos b⟩
  decide (e ≤ Frac.twoNeg r.rbrBits) && decide (envelope t coRounds e ≤ Frac.twoNeg r.soundnessBits)

/-- The largest numerator a term may have at width `b` and target `t` (bisection over
`0 .. 2^b`). -/
def CoTerm.maxNumerAt (b : Nat) (t : Target) : Nat := Id.run do
  let ok := fun n => CoTerm.admitsAt b t ⟨"", n⟩
  if !ok 0 then return 0
  let mut x := 0
  let mut y := 2 ^ b
  for _ in [0:b + 2] do
    if x < y then
      let mid := x + (y - x + 1) / 2
      if ok mid then x := mid else y := mid - 1
  return x

/-- The terms outside the opening at a proof of `2^n` committed bits, each at the largest value its
parameters take at that size: the multiplier with `2^(n-6)` rows and segment words, `64` groups and
products, `10` batching coordinates and trees `9` and `4` layers deep; the skip zerocheck over
`2^(n-6)` rows in `n` regions; a channel with one entry per committed 64-bit word; `2^16` public
words; Twist at `kappa = tau = n` with degree `3`; a link of `n` variables and `64` slots. -/
def coTerms (n : Nat) : List CoTerm :=
  let v := n - 6
  [ ⟨"multiplier", Dsig.Spine.IntMulExponent.errorNumerator v v v 10 64 64 9 4⟩,
    ⟨"skip zerocheck", (v - min 8 v) + (n - 1) + 255 + 3 * v⟩,
    ⟨"channel grand product", 2 ^ v⟩,
    ⟨"public-input batch", 64 * 2 ^ 16 - 1⟩,
    ⟨"hiding zero-check", 4 * (v + 6)⟩,
    ⟨"twist", Dsig.Piop.Twist.twistErrorNumerator n n 3 0 0⟩,
    ⟨"link one-hot", 2 * n + n + 64⟩ ]

/-! ## The row sets at the narrower fields, by the kernel

Each row at its own query count, grinding and schedule: `Everyday80`'s four sets at `GF(2^192)`,
the `Classical128` hiding rows at `GF(2^256)`. Every row keeps its query count. -/

/-- At the checked width the row file has already proved the level bound.
Only the width projection needs to be evaluated for each row. -/
private theorem levelsAtTarget {rs : List Row} {b : Nat}
    (checked : rs.all (fun r => r.meets && r.tight) = true)
    (width : rs.all (fun r => r.target.fieldBits == b) = true) :
    rs.all (levelOkAt b) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hw : r.target.fieldBits = b := eq_of_beq (List.all_eq_true.mp width r hr)
  rw [← hw, levelOkAt_fieldBits]
  have hm := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).1
  exact (Bool.and_eq_true_iff.mp hm).2

theorem everyday80_chain_192 :
    (everydayChainRows ++ everydayHidingChainRows).all (levelOkAt 192) = true := by
  apply levelsAtTarget
  · rw [List.all_append, everydayChainRows_check, everydayHidingChainRows_check]
    rfl
  · decide +kernel

theorem everyday80_offchain_192 :
    (everydayOffchainRows ++ everydayHidingOffchainRows).all (levelOkAt 192) = true := by
  apply levelsAtTarget
  · rw [List.all_append, everydayOffchainRows_check, everydayHidingOffchainRows_check]
    rfl
  · decide +kernel

/-- At `180` bits some `Everyday80` chain row misses its level: the rows' least widths are `181`
to `186` bits. -/
example : everydayChainRows.all (levelOkAt 180) = false := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem classical128_hidingRows_256 :
    (hidingRows.filter fun r => r.target == .classical128).all (levelOkAt 256) = true := by
  decide +kernel


/-! ## The channel's grand product at `GF(2^192)`

The channel's balance draws one challenge `γ` against a product of degree `N` in it
(`LinearCapabilityChannel.ufd_channel_eval_sound_bound`), so its term grows with the table. At
`192` bits Everyday80 admits a balance of at most `13,209,483` entries (`channel_admits_192`, and
one more is refused): a balance holds at most that many, and a longer run is split into balances
(by time, a table spanning one continuation segment) each with its own `γ`. -/

/-- The most entries one balance holds at Everyday80 in `GF(2^192)`. -/
def channelMaxEntries192 : Nat := 13209483

set_option maxRecDepth 16384 in
theorem channel_admits_192 :
    CoTerm.admitsAt 192 .everyday80 ⟨"channel grand product", channelMaxEntries192⟩ = true := by
  decide +kernel

set_option maxRecDepth 16384 in
example : CoTerm.admitsAt 192 .everyday80 ⟨"channel grand product", channelMaxEntries192 + 1⟩ = false := by
  decide +kernel

open Dsig.Piop.LinearCapabilityChannel in
/-- **A balance of at most `channelMaxEntries192` entries in `GF(2^192)` meets Everyday80.** If the
active emitted and received multisets differ, at most `channelMaxEntries192` of the `2^192`
challenges make the products agree, and that numerator over `2^192` meets the level and the
envelope (`channel_admits_192`). Hypothesis `hN` by the balance's split (who builds the channel). -/
theorem channel_everyday80_192 (emits recvs : List (CapRow Dsig.BinField.bin192.E))
    (hne : ¬ (activeCaps emits).Perm (activeCaps recvs))
    (hN : max (activeCaps emits).length (activeCaps recvs).length ≤ channelMaxEntries192) :
    (Dsig.BinField.bin192.elems.filter fun γ =>
        decide (evalCapProduct γ emits = evalCapProduct γ recvs)).length ≤ channelMaxEntries192 ∧
      Dsig.BinField.bin192.elems.length = 2 ^ 192 ∧
      CoTerm.admitsAt 192 .everyday80 ⟨"channel grand product", channelMaxEntries192⟩ = true := by
  obtain ⟨h1, h2⟩ := ufd_channel_eval_sound_bound_field Dsig.BinField.bin192 emits recvs hne
  exact ⟨Nat.le_trans h1 hN, h2, channel_admits_192⟩

#assert_std_axioms envelope_rbr levelOkAt_fieldBits channel_admits_192 channel_everyday80_192
  rbrAt_gt_of_narrow levelOkAt_false_of_narrow narrow_fields_fail everyday80_chain_192 everyday80_offchain_192
  classical128_hidingRows_256

end Dsig.Cost.FieldWidth
