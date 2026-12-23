import Dsig.Spine.BinPcsBridge
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.ConcreteSecurity.SolanaOpening
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` plan rows: the accounting, in exact arithmetic, and the opening at each row

A row of the transparent opening's plan table (`crates/dsig-binfield/src/pcs_plan.rs`,
`BinPlan`), the shape `BinPcsParams::for_target` deploys for its size and target, is the size and
target with every integer the opening's wire and its proximity analysis depend on: the rate
`2^-logInvRate`, a fold per stage, `2^finalVars` final coefficients, the grinding bits, the
proximity witness (query agreement `agreement / 2^20` and the interpolation pair `(mcaM, mcaD)`)
and the query count. Its shape `Row.shape` is a `Dsig.Spine.BinPcsShape`, the shape the opening's
model in `Dsig.Spine.Batch` is stated over.

`Row.soundness` is the accounting of `BinPcsParams` (`pcs.rs`, `build_params`;
`crates/dsig-binfield/src/accounting.rs`) over exact fractions:

* the proximity analysis `Row.shape.proximity` (`Dsig.ConcreteSecurity.BinPcsAffine.proximity`):
  `[CWYZ26]` Theorem 4.10's hypotheses at every fold with the row's `(m, D)`, the folds' MCA error
  `mca / q^2`, and the list bound `l` (Lemma 3.2) at level `0`;
* the round-by-round error `binPcsRbrErrorPow` at `l` list members and `1024` claims (the most
  `bind_pcs_statement` accepts): `max(l (K - 1)/q, 319 l/q, 2 l/q, theta^t 2^-credit + mca/q^2)`;
* the grinding credit: the full `powBits` classically, `⌊powBits / 2⌋` in the QROM;
* `Classical128`: `classicalEnvelopeAt 384` (`t eps + 4 t^2 / 2^384` at `t = 2^64`) at most `2^-128`;
* `Qrom128`: `qromEnvelopeAt 64 k 384` (`slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^384)`) at most
  `2^-128`, with `k = Row.challengeRounds`, the same function of the shape as
  `BinPcsParams::challenge_rounds_of`;
* `Qrom148`: the same envelope at most `2^-148` (`accounting::meets_qrom_bits` at `148`).

`Row.meets` decides the shape limits of `BinPcsParams::new_with_schedule`, that the proximity
analysis holds at the row's witness, the round-by-round level (`2^-192` classical, `2^-264` QROM,
`2^-284` QROM-148; `accounting::meets`, `meets_qrom_bits`) and the target (`2^-soundnessBits`); `Row.tight` that one query fewer misses that level or the
target (the row's count is the least `least_affine_queries` admits). The generated module
`Dsig.ConcreteSecurity.BinPcsShipped` holds the rows and proves both for each by kernel reduction;
`Dsig.ConcreteSecurity.BinPcsShippedTeeth` checks that every row's agreement is inside the Johnson
radius and outside unique decoding.

`rows_opening_sound` is the verifier statement at each row's shape and grinding, over any challenge
field at least as wide as `Target.fieldBits` (`Dsig.BinField.ChallengeField`: `bin320`, and `bin192` at
`common128` and `everyday80`; `rbrAt_antitone`): under `CWYZ26_AffineBaseFoldSound` at the row's shape, for any committed word whose list
members all fail some claim, the verifier accepts on at most `2^-184` (classical), `2^-256` (QROM),
`2^-276` (QROM-148), `2^-120` (common) or `2^-160` (Everyday80) of the joint grinding words and
coins. -/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity
open Dsig.Spine (BinPcsShape binPcsRbrErrorPow classicalEnvelopeAt qromEnvelopeAt)

/-- The security targets (`BinTarget::Classical128`, `BinTarget::Qrom128`, `BinTarget::Qrom148`).
`qrom148` is the QROM target with `20` bits of headroom for a recursive `DagPcd` causal cone of at
most `2^20` nodes; `BinPcsParams::for_target` gives it the `qrom128` row's shape and witness with
the query count sized here.

`common128` is the level other deployed hash-based proof systems report and the Ethereum
Foundation's zkEVM requirement asks (128-bit provable security as `soundcalc` estimates it, by the
end of 2026): every round's round-by-round error at most `2^-128` in a proven decoding regime (here
the Johnson radius with the `[CWYZ26]` affine fold), grinding credited in full on the query round,
256-bit digests, and no adversary query budget charged against the level. It asks less than
`classical128`, which holds the same error to `2^-192` so that `2^64` hash queries leave `2^-128`.
It is a comparison profile; no deployment defaults to it.

`everyday80` is the `Everyday80` tier by its definition (`accounting::EVERYDAY80`,
`Dsig.ConcreteSecurity.SecurityTier`): soundness at most `2^-80` against `2^40` quantum queries
(`[CDHZ25]`) and at most `2^-104` against `2^64` classical queries, with 256-bit (32-byte) Merkle
digests; both query budgets are charged. Its rows' round-by-round error is about `2^-168`, against
the `2^-192` of the `classical128` rows the tier ran on before. It is the default hiding tier. -/
inductive Target
  | classical128
  | qrom128
  | qrom148
  | common128
  | everyday80
  deriving DecidableEq, Repr

/-- The target's code in descriptor lines and the measurement table: `c`, `q`, `q148`. -/
def Target.code : Target → String
  | .classical128 => "c"
  | .qrom128 => "q"
  | .qrom148 => "q148"
  | .common128 => "common128"
  | .everyday80 => "e80"

/-- The Merkle digest width of the target's openings, in bytes: 48, and 32 at `common128` and
`everyday80`. -/
def Target.digestBytes : Target → Nat
  | .common128 | .everyday80 => 32
  | _ => 48

/-- The least width in bits of the target's challenge field (`BinTarget::field_bits`,
`Dsig.BinField.ChallengeField`): `192`, `GF(2^192)` (`Dsig.BinField.bin192`), at `common128` and
`everyday80`; `320`, `GF(2^320)` (`Dsig.BinField.bin320`), at the others, where the claim batch alone
rules `192` and `256` out (`Dsig.Cost.FieldWidth.narrow_fields_fail`). A row's level is checked at
this width (`Row.rbr`), and `Row.OpeningSound` holds over every challenge field at least this wide
(`rbrAt_antitone`): a `common128` or `everyday80` row is sound over `bin192` and over `bin320`. -/
def Target.fieldBits : Target → Nat
  | .common128 | .everyday80 => 192
  | .classical128 | .qrom128 | .qrom148 => 320

/-- Every target's challenge field has at least `2^128` elements, so at a domain of at most `2^64`
points `[CWYZ26]` Theorem 4.10's `max(q, C(n, 2))` is `q`
(`Dsig.ConcreteSecurity.BinPcsAffine.max_pow_pairs`). -/
theorem Target.le_fieldBits (t : Target) : 128 ≤ t.fieldBits := by
  cases t <;> decide

theorem Target.fieldBits_le_320 (t : Target) : t.fieldBits ≤ 320 := by
  cases t <;> decide

/-- One plan row (`BinPlan`). -/
structure Row where
  bitVars : Nat
  target : Target
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  powBits : Nat
  agreement : Nat
  mcaM : Nat
  mcaD : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

/-- The opening's shape. -/
def shape (r : Row) : BinPcsShape :=
  ⟨r.bitVars, r.logInvRate, r.folds, r.finalVars, r.agreement, r.mcaM, r.mcaD, r.queries⟩

def wordVars (r : Row) : Nat := r.shape.wordVars

/-- The challenge rounds the QROM envelope charges (`BinPcsParams::challenge_rounds_of`): the
shape's (`eta` and `alpha`, a round per variable of the sum-check, one per tree, the query
challenge and one more) and the grinding challenge when there is one. -/
def challengeRounds (r : Row) : Nat :=
  r.shape.challengeRounds + (if 0 < r.powBits then 1 else 0)

/-- Grinding bits credited: all of them classically, `⌊powBits / 2⌋` in the QROM (Grover).
`everyday80` charges both of its envelopes at the QROM credit, which only strengthens the classical
one. -/
def credit (r : Row) : Nat :=
  match r.target with
  | .classical128 | .common128 => r.powBits
  | .qrom128 | .qrom148 | .everyday80 => r.powBits / 2

/-- The most claims one opening accepts (`bind_pcs_statement`, `MAX_CLAIMS`). -/
def maxClaims : Nat := 1024

end Row

/-! ## The round-by-round error at a width `b`

The opening's accounting with the challenge field's size `q = 2^b`:
`max(l (K - 1)/q, (b - 1) l/q, 2 l/q, theta^t 2^-credit + mca_b/q^2)`, where `l (K - 1)` is the
claim batch, `(b - 1) l` the ring switch (the combined lanes' `b` bits as a polynomial of degree
below `b` in `alpha`), `2 l` the fold rounds' sum-check, and `mca_b = BinPcsAffine.mcaSumAt b`
`[CWYZ26]` Theorem 4.10's numerator at every level with `q = 2^b` (its hypotheses do not involve
`q`; its list term is `l_B max(q, C(n, 2))`, which is `l_B q` from `b = 128` on and is kept as the
maximum below, `BinPcsAffine.levelBoundAt`). `Row.rbr` is `rbrAt` at
the target's width `Target.fieldBits`; at every width `b` it is `binPcsRbrErrorPow b` (`rbrAt_eq`),
the accounting the opening's model over a challenge field of `b` bits (`Dsig.Spine.Batch`) is
proved against. -/

section Width

open Dsig.Spine (binPcsQueryTerm binPcsRbrErrorPow)


/-- The opening's round-by-round error at `q = 2^b` (at the list bound and `mca_b` the analysis
gives, `BinPcsShape.proximityAt`; `0` and `0` when it fails, as `listBound` and `mcaNumAt` are). -/
def rbrAt (b : Nat) (r : Row) : Frac :=
  let lm := (r.shape.proximityAt b).getD (0, 0)
  Frac.max (Frac.max ⟨lm.1 * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
      ⟨(b - 1) * lm.1, 2 ^ b, Nat.two_pow_pos b⟩)
    (Frac.max ⟨2 * lm.1, 2 ^ b, Nat.two_pow_pos b⟩
      (binPcsQueryTerm r.shape * Frac.twoNeg r.credit + ⟨lm.2, 2 ^ (2 * b), Nat.two_pow_pos _⟩))

/-- At every width `b`, `rbrAt` is the opening's accounting `binPcsRbrErrorPow b` over a field of
`b` bits, at the row's list bound and `1024` claims. -/
theorem rbrAt_eq (b : Nat) (r : Row) :
    rbrAt b r = binPcsRbrErrorPow b r.shape r.credit r.shape.listBound Row.maxClaims := by
  have key : (r.shape.proximityAt b).getD (0, 0) = (r.shape.listBound, r.shape.mcaNumAt b) := by
    cases hp : r.shape.proximity with
    | none =>
      have h0 : r.shape.proximityAt b = none := by
        unfold Dsig.Spine.BinPcsShape.proximityAt; rw [hp]
      unfold Dsig.Spine.BinPcsShape.listBound Dsig.Spine.BinPcsShape.mcaNumAt
      rw [h0, hp]; rfl
    | some lm =>
      obtain ⟨l, mca⟩ := lm
      rw [Dsig.Spine.BinPcsShape.proximityAt_eq_some r.shape b hp]
      unfold Dsig.Spine.BinPcsShape.listBound; rw [hp]; rfl
  unfold rbrAt binPcsRbrErrorPow
  dsimp only
  rw [key]; rfl

/-! ### A wider field only lowers the error

From `b = 128` on a level's domain (at most `2^64` points) has fewer pairs than the field has
elements, so Theorem 4.10's numerator there is `big - l_B 2^320 + l_B 2^b` (`levelBoundAt_wide`),
the folds' numerator is `C + L 2^b` with `C` and `L` the same at every such width
(`mcaSumAt_split`), and `mca_b / 2^(2b) = C / 2^(2b) + L / 2^b` falls as `b` grows. So do the claim
batch, the ring switch (`(b - 1) / 2^b`) and the sum-check: `rbrAt_antitone`. A row at its level at
`b` bits is at it over every wider field, which is how `Row.OpeningSound` reads `Target.fieldBits`:
the least width the row is certified at, at least `128` at every target (`Target.le_fieldBits`). -/

open Dsig.ConcreteSecurity.BinPcsAffine (levelBound levelBoundAt mcaSumAt level logField
  johnsonList_of_levelBound levelBoundAt_isSome levelBoundAt_wide)

theorem levelBoundAt_split (n d a m bigD b x : Nat) (hb : 128 ≤ b) (h : levelBoundAt b n d a m bigD = some x) :
    ∃ C L, x = C + L * 2 ^ b ∧
      ∀ b', 128 ≤ b' → levelBoundAt b' n d a m bigD = some (C + L * 2 ^ b') := by
  cases hl : levelBound n d a m bigD with
  | none =>
    have hs := levelBoundAt_isSome b n d a m bigD
    rw [h, hl] at hs
    cases hs
  | some big =>
    obtain ⟨lB, hj, _⟩ := johnsonList_of_levelBound hl
    refine ⟨big - lB * 2 ^ logField, lB, ?_, fun b' hb' => levelBoundAt_wide hb' hl hj⟩
    rw [levelBoundAt_wide hb hl hj] at h
    exact (Option.some.inj h).symm

/-- The step of `mcaSumAt`'s fold at a level `lv` (`BinPcsAffine.level`'s value), kept a variable so
that no proof below reduces `level`. -/
def mcaStepAt (m bigD b : Nat) (lv : Option (Nat × Nat × Nat)) (acc : Option Nat) : Option Nat :=
  match acc, lv with
  | some s, some (n, d, a) => (levelBoundAt b n d a m bigD).map (s + ·)
  | _, _ => none

/-- The step of `mcaSumAt`'s fold over the levels. -/
def mcaStep (w r f c m bigD b : Nat) (acc : Option Nat) (i : Nat) : Option Nat :=
  mcaStepAt m bigD b (level w r f c (i + 1)) acc

theorem foldl_congr_pointwise {α β : Type} (F G : α → β → α) (hFG : ∀ a i, F a i = G a i) :
    ∀ (L : List β) (a : α), L.foldl F a = L.foldl G a
  | [], _ => rfl
  | i :: L, a => by rw [List.foldl_cons, List.foldl_cons, hFG a i]; exact foldl_congr_pointwise F G hFG L _

theorem mcaSumAt_eq_foldl (w r f c m bigD b : Nat) :
    mcaSumAt b w r f c m bigD = (List.range (w - f)).foldl (mcaStep w r f c m bigD b) (some 0) := by
  unfold mcaSumAt
  refine foldl_congr_pointwise _ _ (fun acc i => ?_) _ _
  unfold mcaStep mcaStepAt
  rcases acc with _ | s <;> rcases level w r f c (i + 1) with _ | ⟨n, d, a⟩ <;> rfl

/-- A fold whose step keeps `none` and takes `C0 + L0 2^b` to some `C + L 2^b`, the same `C` and
`L` at every `b` from `lo` on, ends at some `C + L 2^b` in the same way. -/
theorem foldl_split_of_step (step : Nat → Option Nat → Nat → Option Nat) (lo : Nat)
    (hnone : ∀ b i, step b none i = none)
    (hsome : ∀ b i C0 L0 y, lo ≤ b → step b (some (C0 + L0 * 2 ^ b)) i = some y →
      ∃ C L, y = C + L * 2 ^ b ∧
        ∀ b', lo ≤ b' → step b' (some (C0 + L0 * 2 ^ b')) i = some (C + L * 2 ^ b'))
    (b : Nat) (hb : lo ≤ b) (Ls : List Nat) :
    ∀ (C0 L0 x : Nat), Ls.foldl (step b) (some (C0 + L0 * 2 ^ b)) = some x →
      ∃ C L, x = C + L * 2 ^ b ∧
        ∀ b', lo ≤ b' → Ls.foldl (step b') (some (C0 + L0 * 2 ^ b')) = some (C + L * 2 ^ b') := by
  have hn : ∀ e (L : List Nat), L.foldl (step e) none = none := by
    intro e L
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.foldl_cons, hnone]; exact ih
  induction Ls with
  | nil => exact fun C0 L0 x h => ⟨C0, L0, (Option.some.inj h).symm, fun _ _ => rfl⟩
  | cons i Ls ih =>
    intro C0 L0 x h
    rw [List.foldl_cons] at h
    cases hy : step b (some (C0 + L0 * 2 ^ b)) i with
    | none => rw [hy, hn] at h; cases h
    | some y =>
      rw [hy] at h
      obtain ⟨C1, L1, rfl, hall⟩ := hsome b i C0 L0 y hb hy
      obtain ⟨C, L, hx, hrest⟩ := ih C1 L1 x h
      exact ⟨C, L, hx, fun b' hb' => by rw [List.foldl_cons, hall b' hb']; exact hrest b' hb'⟩

theorem mcaStepAt_none (m bigD b : Nat) (lv : Option (Nat × Nat × Nat)) : mcaStepAt m bigD b lv none = none := by
  rcases lv with _ | ⟨n, d, a⟩ <;> rfl

theorem mcaStepAt_some (m bigD b C0 L0 y : Nat) (lv : Option (Nat × Nat × Nat)) (hb : 128 ≤ b)
    (h : mcaStepAt m bigD b lv (some (C0 + L0 * 2 ^ b)) = some y) :
    ∃ C L, y = C + L * 2 ^ b ∧
      ∀ b', 128 ≤ b' → mcaStepAt m bigD b' lv (some (C0 + L0 * 2 ^ b')) = some (C + L * 2 ^ b') := by
  rcases lv with _ | ⟨n, d, a⟩
  · cases h
  · change (levelBoundAt b n d a m bigD).map (C0 + L0 * 2 ^ b + ·) = some y at h
    cases hy : levelBoundAt b n d a m bigD with
    | none => rw [hy] at h; cases h
    | some z =>
      rw [hy] at h
      obtain ⟨C1, L1, rfl, hall⟩ := levelBoundAt_split n d a m bigD b z hb hy
      refine ⟨C0 + C1, L0 + L1, ?_, fun b' hb' => ?_⟩
      · rw [← Option.some.inj h, Nat.add_mul, Nat.add_add_add_comm]
      · change (levelBoundAt b' n d a m bigD).map (C0 + L0 * 2 ^ b' + ·) = some _
        rw [hall b' hb', Option.map_some, Nat.add_mul, Nat.add_add_add_comm]

/-- **The folds' numerator is `C + L 2^b`**, `C` and `L` the same at every width from `128` bits
on, where no level's domain has more pairs than the field has elements. -/
theorem mcaSumAt_split (w r f c m bigD b x : Nat) (hb : 128 ≤ b) (h : mcaSumAt b w r f c m bigD = some x) :
    ∃ C L, x = C + L * 2 ^ b ∧
      ∀ b', 128 ≤ b' → mcaSumAt b' w r f c m bigD = some (C + L * 2 ^ b') := by
  have h0 : ∀ e, (some 0 : Option Nat) = some (0 + 0 * 2 ^ e) := fun e => by
    rw [Nat.zero_mul, Nat.zero_add]
  rw [mcaSumAt_eq_foldl, h0 b] at h
  obtain ⟨C, L, hx, hall⟩ := foldl_split_of_step (mcaStep w r f c m bigD) 128
    (fun _ i => mcaStepAt_none m bigD _ (level w r f c (i + 1)))
    (fun _ i C0 L0 y hb h => mcaStepAt_some m bigD _ C0 L0 y (level w r f c (i + 1)) hb h) b hb _ 0 0 x h
  exact ⟨C, L, hx, fun b' hb' => by rw [mcaSumAt_eq_foldl, h0 b']; exact hall b' hb'⟩

/-- `(b' - 1) / 2^b' ≤ (b - 1) / 2^b` from `b = 2` on. -/
theorem pred_mul_pow_le {b : Nat} (hb : 2 ≤ b) : ∀ k, (b + k - 1) * 2 ^ b ≤ (b - 1) * 2 ^ (b + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := pred_mul_pow_le hb k
    have hX : 2 ^ b ≤ 2 ^ (b + k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b k)
    have hY : 2 ^ (b + k) ≤ (b - 1) * 2 ^ (b + k) := Nat.le_mul_of_pos_left _ (by omega)
    have hs : b + (k + 1) - 1 = (b + k - 1) + 1 := by omega
    calc (b + (k + 1) - 1) * 2 ^ b = (b + k - 1) * 2 ^ b + 2 ^ b := by rw [hs, Nat.succ_mul]
      _ ≤ (b - 1) * 2 ^ (b + k) + (b - 1) * 2 ^ (b + k) := Nat.add_le_add ih (Nat.le_trans hX hY)
      _ = (b - 1) * 2 ^ (b + (k + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ]; rw [Nat.mul_two, Nat.mul_add]

/-- The opening's round terms at two widths, from list bound `l`, query term `Q` and numerators
`mca'` (at `b'`) and `mca` (at `b`) with `mca' / 2^(2b') ≤ mca / 2^(2b)`. -/
theorem rbrTerms_antitone (Q : Frac) (l mca mca' b b' : Nat) (hb : 2 ≤ b) (hbb : b ≤ b')
    (hq : mca' * 2 ^ (2 * b) ≤ mca * 2 ^ (2 * b')) :
    Frac.max (Frac.max ⟨l * (Row.maxClaims - 1), 2 ^ b', Nat.two_pow_pos b'⟩
        ⟨(b' - 1) * l, 2 ^ b', Nat.two_pow_pos b'⟩)
      (Frac.max ⟨2 * l, 2 ^ b', Nat.two_pow_pos b'⟩ (Q + ⟨mca', 2 ^ (2 * b'), Nat.two_pow_pos _⟩)) ≤
    Frac.max (Frac.max ⟨l * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
        ⟨(b - 1) * l, 2 ^ b, Nat.two_pow_pos b⟩)
      (Frac.max ⟨2 * l, 2 ^ b, Nat.two_pow_pos b⟩ (Q + ⟨mca, 2 ^ (2 * b), Nat.two_pow_pos _⟩)) := by
  have hp : 2 ^ b ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) hbb
  have hden : ∀ x : Nat, (⟨x, 2 ^ b', Nat.two_pow_pos b'⟩ : Frac) ≤ ⟨x, 2 ^ b, Nat.two_pow_pos b⟩ := by
    intro x; rw [Frac.le_def]; exact Nat.mul_le_mul_left _ hp
  have hsw : (⟨(b' - 1) * l, 2 ^ b', Nat.two_pow_pos b'⟩ : Frac) ≤ ⟨(b - 1) * l, 2 ^ b, Nat.two_pow_pos b⟩ := by
    rw [Frac.le_def]
    show (b' - 1) * l * 2 ^ b ≤ (b - 1) * l * 2 ^ b'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbb
    have := Nat.mul_le_mul_right l (pred_mul_pow_le hb k)
    calc (b + k - 1) * l * 2 ^ b = (b + k - 1) * 2 ^ b * l := Nat.mul_right_comm _ _ _
      _ ≤ (b - 1) * 2 ^ (b + k) * l := this
      _ = (b - 1) * l * 2 ^ (b + k) := Nat.mul_right_comm _ _ _
  have hmca : Q + (⟨mca', 2 ^ (2 * b'), Nat.two_pow_pos _⟩ : Frac) ≤ Q + ⟨mca, 2 ^ (2 * b), Nat.two_pow_pos _⟩ :=
    Frac.add_le_add (Frac.le_refl Q) (by rw [Frac.le_def]; exact hq)
  have L1 := Whir.Frac.le_max_left (Frac.max ⟨l * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
      ⟨(b - 1) * l, 2 ^ b, Nat.two_pow_pos b⟩)
    (Frac.max ⟨2 * l, 2 ^ b, Nat.two_pow_pos b⟩ (Q + ⟨mca, 2 ^ (2 * b), Nat.two_pow_pos _⟩))
  have L2 := Whir.Frac.le_max_right (Frac.max ⟨l * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
      ⟨(b - 1) * l, 2 ^ b, Nat.two_pow_pos b⟩)
    (Frac.max ⟨2 * l, 2 ^ b, Nat.two_pow_pos b⟩ (Q + ⟨mca, 2 ^ (2 * b), Nat.two_pow_pos _⟩))
  simp only [Dsig.Tactics.SoundnessBound.Frac.max_le_iff]
  refine ⟨⟨Frac.le_trans (Frac.le_trans (hden _) (Whir.Frac.le_max_left _ _)) L1,
      Frac.le_trans (Frac.le_trans hsw (Whir.Frac.le_max_right _ _)) L1⟩,
    Frac.le_trans (Frac.le_trans (hden _) (Whir.Frac.le_max_left _ _)) L2,
    Frac.le_trans (Frac.le_trans hmca (Whir.Frac.le_max_right _ _)) L2⟩

/-- **A wider field only lowers the opening's error**: from `b = 128` on, where `[CWYZ26]`
Theorem 4.10's `max(q, C(n, 2))` is `q` at every level, `rbrAt` is antitone in the width. -/
theorem rbrAt_antitone (r : Row) {b b' : Nat} (hb : 128 ≤ b) (hbb : b ≤ b') : rbrAt b' r ≤ rbrAt b r := by
  have hb2 : 2 ≤ b := Nat.le_trans (by decide) hb
  unfold rbrAt
  cases hp : r.shape.proximity with
  | none =>
    have h1 : ∀ e, r.shape.proximityAt e = none := fun e => by
      unfold Dsig.Spine.BinPcsShape.proximityAt; rw [hp]
    simp only [h1, Option.getD_none]
    exact rbrTerms_antitone _ 0 0 0 b b' hb2 hbb (by simp)
  | some lm =>
    obtain ⟨l, mca0⟩ := lm
    have hat : ∀ e, r.shape.proximityAt e = (mcaSumAt e r.shape.wordVars r.shape.logInvRate
        r.shape.finalVars r.shape.agreement r.shape.mcaM r.shape.mcaD).map fun mca => (l, mca) := fun e => by
      unfold Dsig.Spine.BinPcsShape.proximityAt; rw [hp]
    rw [hat b, hat b']
    cases hm : mcaSumAt b r.shape.wordVars r.shape.logInvRate r.shape.finalVars r.shape.agreement
        r.shape.mcaM r.shape.mcaD with
    | none =>
      have hm' : mcaSumAt b' r.shape.wordVars r.shape.logInvRate r.shape.finalVars r.shape.agreement
          r.shape.mcaM r.shape.mcaD = none := by
        have e1 := Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt_isSome b r.shape.wordVars r.shape.logInvRate
          r.shape.finalVars r.shape.agreement r.shape.mcaM r.shape.mcaD
        have e2 := Dsig.ConcreteSecurity.BinPcsAffine.mcaSumAt_isSome b' r.shape.wordVars r.shape.logInvRate
          r.shape.finalVars r.shape.agreement r.shape.mcaM r.shape.mcaD
        rw [hm, ← e2] at e1
        cases h' : mcaSumAt b' r.shape.wordVars r.shape.logInvRate r.shape.finalVars r.shape.agreement
            r.shape.mcaM r.shape.mcaD with
        | none => rfl
        | some _ => simp [h'] at e1
      rw [hm']
      simp only [Option.map_none, Option.getD_none]
      exact rbrTerms_antitone _ 0 0 0 b b' hb2 hbb (by simp)
    | some x =>
      obtain ⟨C, L, rfl, hall⟩ := mcaSumAt_split _ _ _ _ _ _ b x hb hm
      rw [hall b' (Nat.le_trans hb hbb)]
      simp only [Option.map_some, Option.getD_some]
      refine rbrTerms_antitone _ l _ _ b b' hb2 hbb ?_
      have h2 : 2 * b ≤ 2 * b' := Nat.mul_le_mul_left 2 hbb
      have h3 : b' + 2 * b ≤ b + 2 * b' := by omega
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3))

end Width

namespace Row

/-- The round-by-round error of the row under the accounting, at the row's list bound and its
target's field width. -/
def rbr (r : Row) : Frac := rbrAt r.target.fieldBits r

/-- The row's error is the opening's accounting over a field of the target's width. -/
theorem rbr_eq (r : Row) :
    r.rbr = binPcsRbrErrorPow r.target.fieldBits r.shape r.credit r.shape.listBound maxClaims :=
  rbrAt_eq _ r

/-- The round-by-round level the targets are held to: `2^-192` classical, `2^-264` QROM, `2^-284`
QROM-148 (`2^-(148 + 136)`), `2^-128` common, `2^-168` Everyday80 (`104 + 64`; its envelopes,
checked by `soundness`, ask slightly more). -/
def rbrBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 192
  | .qrom128 => 264
  | .qrom148 => 284
  | .common128 => 128
  | .everyday80 => 168

/-- The verifier's accepting fraction on a false claim, `2^-(rbrBits - 8)`: `2^-184`, `2^-256`,
`2^-276`, `2^-120` and `2^-160`. -/
def openingBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 184
  | .qrom128 => 256
  | .qrom148 => 276
  | .common128 => 120
  | .everyday80 => 160

/-- The soundness the target asks at `2^64` adversary queries: `2^-128`, or `2^-148` for QROM-148.
At `common128` it is the round-by-round level itself: the common convention charges no queries.
At `everyday80`, `2^-80` (see `soundness`). -/
def soundnessBits (r : Row) : Nat :=
  match r.target with
  | .classical128 | .qrom128 | .common128 => 128
  | .qrom148 => 148
  | .everyday80 => 80

/-- `Everyday80`'s two envelopes at `digestBits`-bit digests (`256`: 32 bytes), as one number
against `2^-80`: the larger of the `[CDHZ25]` QROM envelope at `2^40` queries and the classical ROM
envelope at `2^64` queries times `2^24` (so that it is at most `2^-80` exactly when the classical
envelope is at most `2^-104`). -/
def everyday80Envelope (digestBits k : Nat) (eps : Frac) : Frac :=
  Frac.max (Dsig.Spine.qromEnvelopeAt 40 k digestBits eps)
    (⟨2 ^ 24, 1, Nat.one_pos⟩ * Dsig.Spine.classicalEnvelopeAt digestBits eps)

theorem everyday80Envelope_mono {digestBits k : Nat} {e₁ e₂ : Frac} (he : e₁ ≤ e₂) :
    everyday80Envelope digestBits k e₁ ≤ everyday80Envelope digestBits k e₂ := by
  unfold everyday80Envelope
  rw [Dsig.Tactics.SoundnessBound.Frac.max_le_iff]
  constructor
  · refine Frac.le_trans ?_ (Dsig.ConcreteSecurity.Whir.Frac.le_max_left _ _)
    unfold Dsig.Spine.qromEnvelopeAt
    apply Dsig.Spine.frac_mul_le_mul (Frac.le_refl _)
    exact Frac.add_le_add (Dsig.Spine.frac_mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)
  · refine Frac.le_trans ?_ (Dsig.ConcreteSecurity.Whir.Frac.le_max_right _ _)
    apply Dsig.Spine.frac_mul_le_mul (Frac.le_refl _)
    unfold Dsig.Spine.classicalEnvelopeAt
    exact Frac.add_le_add (Dsig.Spine.frac_mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)

/-- The soundness error at `2^64` adversary queries for the row's target, its digests the target's
width (`8 * Target.digestBytes` bits); at `common128`, the round-by-round error, with no envelope;
at `everyday80`, `everyday80Envelope`. -/
def soundness (r : Row) : Frac :=
  match r.target with
  | .classical128 => classicalEnvelopeAt (8 * r.target.digestBytes) r.rbr
  | .qrom128 | .qrom148 => qromEnvelopeAt 64 r.challengeRounds (8 * r.target.digestBytes) r.rbr
  | .common128 => r.rbr
  | .everyday80 => everyday80Envelope (8 * r.target.digestBytes) r.challengeRounds r.rbr

/-- The shape limits of `BinPcsParams::new_with_schedule`, and at least one query. -/
def shapeOk (r : Row) : Bool :=
  decide (1 ≤ r.logInvRate) && decide (r.logInvRate ≤ 9)
    && decide (6 ≤ r.finalVars) && decide (r.finalVars ≤ 12)
    && decide (7 + r.finalVars ≤ r.bitVars) && decide (r.bitVars + r.logInvRate ≤ 66)
    && !r.folds.isEmpty && decide (r.folds.length ≤ 64)
    && r.folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 8))
    && decide (r.folds.sum + r.finalVars = r.wordVars)
    && decide (r.powBits ≤ 63) && decide (0 < r.queries)

/-- The accounting's level and target at the row's query count (`accounting::meets`). -/
def levelOk (r : Row) : Bool :=
  decide (r.rbr ≤ Frac.twoNeg r.rbrBits) && decide (r.soundness ≤ Frac.twoNeg r.soundnessBits)

/-- The row is a valid shape, every fold's `[CWYZ26]` Theorem 4.10 hypotheses hold at its witness
and the list is bounded (`proximity`), its round-by-round error is at most `2^-rbrBits`, and it
meets its target. -/
def meets (r : Row) : Bool :=
  r.shapeOk && r.shape.proximity.isSome && r.levelOk

/-- One query fewer misses the level or the target: the row's count is the least the accounting
admits. -/
def tight (r : Row) : Bool := !{ r with queries := r.queries - 1 }.levelOk

/-- The descriptor line the gate test `crates/dsig-binfield/tests/lean_binpcs_plan.rs` recomputes. -/
def line (r : Row) : String :=
  s!"binpcs n={r.bitVars} target={r.target.code} rate={r.logInvRate} folds={",".intercalate (r.folds.map toString)} final={r.finalVars} pow={r.powBits} theta={r.agreement} m={r.mcaM} D={r.mcaD} q={r.queries} k={r.challengeRounds}"

theorem rbr_le_of_meets {r : Row} (h : r.meets = true) : r.rbr ≤ Frac.twoNeg r.rbrBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

theorem rbr_le_of_levelOk {r : Row} (h : r.levelOk = true) : r.rbr ≤ Frac.twoNeg r.rbrBits := by
  unfold levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- At its level a row's soundness error is at most `2^-128` when its target asks at least that
(`soundnessBits ≥ 128`: every target but `everyday80`; for a concrete row `decide` shows it). -/
theorem soundness_le_of_levelOk {r : Row} (h : r.levelOk = true)
    (h128 : 128 ≤ r.soundnessBits := by decide) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Frac.le_trans h.2 ?_
  rw [Frac.le_def]
  simp only [Frac.twoNeg, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h128

theorem soundness_le_soundnessBits_of_meets {r : Row} (h : r.meets = true) :
    r.soundness ≤ Frac.twoNeg r.soundnessBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

theorem soundness_le_of_meets {r : Row} (h : r.meets = true)
    (h128 : 128 ≤ r.soundnessBits := by decide) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold meets at h
  simp only [Bool.and_eq_true] at h
  exact soundness_le_of_levelOk h.2 h128

/-- A valid shape has at most `256` rounds (`wordVars ≤ 59`). -/
theorem rounds_le_256_of_meets {r : Row} (h : r.meets = true) : 3 + r.shape.wordVars ≤ 256 := by
  unfold meets shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show 3 + (r.bitVars - 6) ≤ 256
  omega

theorem soundness_of_classical {r : Row} (h : r.target = .classical128) :
    r.soundness = classicalEnvelopeAt 384 r.rbr := by
  unfold soundness; rw [h]; rfl

theorem rbrBits_eq (r : Row) : r.rbrBits = r.openingBits + 8 := by
  unfold rbrBits openingBits; cases r.target <;> rfl

end Row

/-! ## The opening at a row's shape -/

section Opening

open Dsig.Spine
open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

/-- **The verifier statement at a row.** Over every challenge field `F` at least as wide as the
row's target asks (`Target.fieldBits ≤ F.bits`: `bin320` at every target, and `bin192` at
`common128` and `everyday80`), for every
list of claims on `6 + wordVars` variables and optional claim on the committed words `wc`, at most
`1024` together, every prover strategy, every `N > 0` (the `N · 2^powBits` grinding words), and
every committed word with list `members` (each with its honest sum-check data): if the strategy's
BaseFold acceptance satisfies `CWYZ26_AffineBaseFoldSound` at the row's shape (which also bounds
`members.length` by the row's list bound), every member fails some claim or the word claim, and no
Merkle collision occurs, the grinding check and `binPcsVerifyAt` together accept on at most a
`2^-openingBits` fraction of the joint words and verifier coins. -/
def Row.OpeningSound (r : Row) : Prop :=
  ∀ (F : ChallengeField) (_ : r.target.fieldBits ≤ F.bits) (N : Nat) (_ : 0 < N)
    (claims : List (Claim F.E)) (wc : Option (WordClaimOn F.E))
    (_ : claims.length + wordCount wc ≤ Row.maxClaims)
    (_ : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (laneEvals : Nat → Nat → F.E)
    (ringP : F.E → F.E → List (F.E × F.E) → UniPoly F.E × UniPoly F.E)
    (finalOf : F.E → F.E → List (F.E × F.E) → List F.E)
    (finalEval : List F.E → List F.E → F.E)
    (wEval : F.E → F.E → List F.E → F.E)
    (baseFoldAccepts : F.E → F.E → List (F.E × F.E) → List F.E → List Nat → Bool)
    (merkleCollision : Prop) (members : List (BinPcsMember F))
    (_ : ∀ m ∈ members, m.Honest r.shape claims wc finalEval wEval)
    (_ : ∀ η α, CWYZ26_AffineBaseFoldSound F r.shape (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (_ : ∀ m ∈ members, (∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) ∨
      ∃ w ∈ wc, w.2 ≠ wordTrue m.wTable w.1)
    (_ : ¬ merkleCollision),
    let p := r.shape
    let S := F.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt F p claims wc laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits

theorem Row.credit_le (r : Row) : r.credit ≤ r.powBits := by
  unfold Row.credit; cases r.target
  · exact Nat.le_refl _
  · exact Nat.div_le_self _ _
  · exact Nat.div_le_self _ _
  · exact Nat.le_refl _
  · exact Nat.div_le_self _ _

/-- The conditional verifier argument uses the error and round bounds.
Keeping those premises explicit allows a research schedule to be checked
without expanding the production constructor's accepted shapes. The row's error is taken at its
target's width; over a wider field it is no larger (`rbrAt_antitone`). -/
theorem Row.openingSound_of_bounds {r : Row}
    (herr : r.rbr ≤ Frac.twoNeg r.rbrBits)
    (hrounds : 3 + r.shape.wordVars ≤ 256) : r.OpeningSound := by
  intro F hF N hN claims wc hK hclLen laneEvals ringP finalOf finalEval wEval baseFoldAccepts
    merkleCollision members hhonest hbf hfalse hnocoll
  intro p S AllCoins AllCoinsPow accPow
  have hpow := binPcs_pow_opening_sound F r.shape r.powBits r.credit r.credit_le N hN claims wc hclLen
    laneEvals ringP finalOf finalEval wEval baseFoldAccepts merkleCollision members hhonest hbf
    hfalse hnocoll
  have hl : members.length ≤ r.shape.listBound := by
    have h := (hbf zero zero).1
    rwa [List.length_map] at h
  have hbridge := binPcsSoundnessErrorPow_le_rounds_mul_rbr F.bits r.shape r.credit members.length
    (claims.length + wordCount wc)
  have hrbr : binPcsRbrErrorPow F.bits r.shape r.credit members.length (claims.length + wordCount wc) ≤
      Frac.twoNeg (r.openingBits + 8) := by
    rw [← Row.rbrBits_eq]
    refine Frac.le_trans (binPcsRbrErrorPow_mono F.bits r.shape r.credit hl hK) ?_
    rw [← rbrAt_eq]
    exact Frac.le_trans (rbrAt_antitone r r.target.le_fieldBits hF) herr
  exact Frac.le_trans hpow (Frac.le_trans hbridge
    (rounds_mul_twoNeg _ r.openingBits hrounds _ hrbr))

/-- **`Row.openingSound_of_meets`.** A row that meets its target has the verifier statement:
`binPcs_pow_opening_sound` at the row's shape, the list size (at most the row's list bound, by
the `CWYZ26` hypothesis) and the claim count, the bridge to the round-by-round error
(`binPcsSoundnessErrorPow_le_rounds_mul_rbr`, `3 + wordVars` rounds), and the row's level. -/
theorem Row.openingSound_of_meets {r : Row} (h : r.meets = true) : r.OpeningSound :=
  Row.openingSound_of_bounds (Row.rbr_le_of_meets h) (Row.rounds_le_256_of_meets h)

/-- **`rows_opening_sound`.** Every row of a list whose rows all `meet` has the verifier
statement `Row.OpeningSound`. -/
theorem rows_opening_sound (rows : List Row) (h : rows.all Row.meets = true) :
    ∀ r ∈ rows, r.OpeningSound :=
  fun r hr => Row.openingSound_of_meets (List.all_eq_true.mp h r hr)

end Opening

#assert_std_axioms Row.openingSound_of_meets Row.openingSound_of_bounds rows_opening_sound Row.rbr_eq
  rbrAt_eq rbrAt_antitone mcaSumAt_split levelBoundAt_split Target.le_fieldBits Target.fieldBits_le_320

end Dsig.ConcreteSecurity.BinPcsPlan
