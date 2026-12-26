-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.Piop.Core

/-!
# S03 and ExitP soundness obligations

Use the exact envelopes of dsig-binfield/src/accounting.rs, with no grinding
credit. These are targets for a whole argument, including the outer checks.
Neither Plonky3's readings_security(1, false) nor NativePaymentSound.native_sound
provides the required bound at **every prefix**. The latter counts a complete
interactive experiment for one trace. The former prices an opening and leaves
a list of candidates for the caller's draws.

This file proves a root count over that list and composes it with explicit
PCS and Fiat–Shamir hypotheses. The state function of the S03 and ExitP
verifier, with a list of one polynomial at every outer prefix, is
`NativePaymentRbr.covered`. No reduction for the Keccak transcript is proved
here. The Standard128 design also changes both widths.
-/
namespace Dreggference.Evm.P3SoundnessBudget
set_option autoImplicit false
set_option exponentiation.threshold 512
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinZkPlan Dsig.Piop
open Dsig.Spine (qromEnvelopeAt classicalEnvelopeAt)

inductive Relation where
  | s03 | exitP

def Relation.gateVars : Relation → Nat
  | .s03 => 22
  | .exitP => 20

/-- Equality point, gate sumcheck, gamma, eta, wiring sumcheck. -/
def Relation.outer (r : Relation) := 3 * r.gateVars + 3

/-- Per-draw degree caps from p3_native_gate, the quadratic projection in
gamma, the linear mask in eta, and wiring with a linear first message. -/
def Relation.degree (r : Relation) (i : Nat) : Nat :=
  let n := r.gateVars
  if i < n then 1
  else if i = n then 5
  else if i < 2*n then 3
  else if i = 2*n then 2
  else if i ≤ 2*n + 2 then 1
  else 2

theorem degree_le (r : Relation) (i : Nat) : r.degree i ≤ 5 := by
  unfold Relation.degree
  dsimp
  repeat' first | decide | split

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

def hits (ps : List (UniPoly R)) (x : R) : Bool :=
  ps.any fun p => decide (p.eval x = CommRingOps.zero)

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem union_count (S : List R) (a b : R → Bool) :
    (S.filter fun x => a x || b x).length ≤ (S.filter a).length + (S.filter b).length := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    cases ha : a x <;> cases hb : b x <;> simp [ha, hb] <;> omega

/-- Each candidate may induce a different nonzero residual, chosen after the
prefix and before the next draw. There is no independence requirement. -/
theorem list_roots (S : List R) (hS : S.Nodup) (d : Nat) (ps : List (UniPoly R))
    (hp : ∀ p ∈ ps, p.coeffs.length ≤ d + 1 ∧ ∃ c ∈ p.coeffs, c ≠ CommRingOps.zero) :
    (S.filter (hits ps)).length ≤ ps.length * d := by
  induction ps with
  | nil => simp [hits]
  | cons p ps ih =>
    obtain ⟨hd, hn⟩ := hp p (by simp)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (union_count S (fun x => decide (p.eval x = CommRingOps.zero)) (hits ps))
      (Nat.add_le_add (schwartzZippel_roots_le_deg d p S hS hd hn)
        (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-- Parameters charged to the reduction, including all challenge rounds
and all verifier queries. Counting transcript digests alone is insufficient. -/
structure Shape where
  rounds : Nat
  queries : Nat
  depth : Nat

def Shape.valid (s : Shape) (r : Relation) : Prop :=
  r.outer < s.rounds ∧ s.rounds < 2^9 ∧ s.queries + s.rounds ≤ 2^15 ∧ s.depth ≤ 28

/-- Draw ledger from P3NativeTranscript.profile at rate 8 and
P3ExitTranscript.profile with the private request. Count each PCS field
element, each grinding sample (ExitP's two) and each row index separately. This tests geometry only. A reduction
must justify its round convention (several draws can share a digest) and
its verifier query count. -/
def Relation.drawLedger (r : Relation) : Shape :=
  let (fields, rows, depth) := match r with
    | .s03 => (32, 27+22+17, 21)
    | .exitP => (28+2, 23+17, 18)
  ⟨r.outer + fields + rows, rows, depth⟩

theorem draw_ledger (r : Relation) : r.drawLedger.valid r ∧
    r.drawLedger.rounds = (match r with | .s03 => 167 | .exitP => 133) := by
  unfold Shape.valid
  cases r <;> decide +kernel

/-- For each verifier draw, index *all* eligible histories including adversarial
messages. transition gives the conditional probability of changing the
soundness state from 0 to 1. The two final probabilities concern the same
false-statement game at their respective oracle budgets. -/
structure Game (s : Shape) where
  History : Fin s.rounds → Type
  transition : (i : Fin s.rounds) → History i → Frac
  rom : Frac
  qrom : Frac

variable {s : Shape}

def Game.rbr (g : Game s) (eps : Frac) : Prop := ∀ i h, g.transition i h ≤ eps

/-- Required per-prefix link to the argument. Outer draws are uniform on
the duplicate-free field list S. Supply at most L live residuals covering
every bad next draw. Later rounds include the ring switch and WHIR. -/
def Covered (g : Game s) (r : Relation) (S : List R) (L : Nat) (pcs : Frac) : Prop :=
  ∀ i h, if i.val < r.outer then
    ∃ ps : List (UniPoly R), ps.length ≤ L ∧
      (∀ p ∈ ps, p.coeffs.length ≤ r.degree i.val + 1 ∧
        ∃ c ∈ p.coeffs, c ≠ CommRingOps.zero) ∧
      g.transition i h ≤ Frac.ofDiv (S.filter (hits ps)).length S.length
  else g.transition i h ≤ pcs

/-- Transfers a local algebraic cover to a uniform RBR bound. The two kinds
of transitions occur in separate rounds, so both must fit the same cap. -/
theorem compose {g : Game s} {r : Relation} {S : List R} {L bits : Nat} {pcs eps : Frac}
    (hS : S.Nodup) (size : S.length = 2^bits) (cover : Covered g r S L pcs)
    (outer : Frac.ofDiv (L * 5) (2^bits) ≤ eps) (inner : pcs ≤ eps) : g.rbr eps := by
  intro i h
  specialize cover i h
  split at cover
  · obtain ⟨ps, hl, hp, ht⟩ := cover
    refine Frac.le_trans ht (Frac.le_trans ?_ outer)
    have count := Nat.le_trans (list_roots S hS _ ps hp) (Nat.mul_le_mul hl (degree_le r i.val))
    have pos : 0 < (2:Nat)^bits := Nat.pow_pos (by decide)
    rw [size, Frac.ofDiv, Frac.ofDiv, dite_eq_left pos, dite_eq_left pos]
    exact Nat.mul_le_mul_right _ count
  · exact Frac.le_trans cover inner

/-- External obligations for this specific transcript, state function, hash
width and adversary model. A single bound on both reductions costs no PoW. -/
structure Reductions (g : Game s) (r : Relation) (p : Profile) : Prop where
  shape : s.valid r
  classical : ∀ e, g.rbr e → g.rom ≤ classicalEnvelopeAt p.target.digestBits e
  quantum : ∀ e, g.rbr e →
    g.qrom ≤ qromEnvelopeAt p.target.logQromQueries s.rounds p.target.digestBits e

def Meets (g : Game s) (p : Profile) : Prop :=
  g.rom ≤ Frac.twoNeg p.target.classicalBits ∧ g.qrom ≤ Frac.twoNeg p.target.qromBits

/-- Test both exact fractions, for any candidate RBR bound. -/
def Fits (p : Profile) (k : Nat) (e : Frac) : Prop :=
  classicalEnvelopeAt p.target.digestBits e ≤ Frac.twoNeg p.target.classicalBits ∧
  qromEnvelopeAt p.target.logQromQueries k p.target.digestBits e ≤ Frac.twoNeg p.target.qromBits

instance (p : Profile) (k : Nat) (e : Frac) : Decidable (Fits p k e) := by
  unfold Fits
  infer_instance

private theorem qmono {k k' : Nat} (hk : k ≤ k') (logT digest : Nat) (e : Frac) :
    qromEnvelopeAt logT k digest e ≤ qromEnvelopeAt logT k' digest e := by
  let t := 2^logT
  have h := Nat.add_le_add_left hk t
  have hp := Nat.mul_le_mul_left 320 (Nat.mul_le_mul (Nat.add_le_add_right h 1) h)
  unfold qromEnvelopeAt
  rw [Frac.le_def]
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 1016071 (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right e.num hp)) _))

/-- Invert the quantum envelope after reserving the full hash term.
For these two profiles this also suffices for the classical envelope. -/
def cap (p : Profile) (k : Nat) : Frac :=
  let t := 2^p.target.logQromQueries
  let D := 2^p.target.digestBits
  let B := 2^p.target.qromBits
  let A := 320 * ((t+k+1) * (t+k))
  ⟨10^6 * D - 1016071 * (6380 * t^3) * B, 1016071 * (A * D) * B, by
    have ht : 0 < t+k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) ht))
        (Nat.pow_pos (by decide)))) (Nat.pow_pos (by decide))⟩

private theorem quantum_iff (p : Profile) (k : Nat) (e : Frac) :
    qromEnvelopeAt p.target.logQromQueries k p.target.digestBits e ≤
      Frac.twoNeg p.target.qromBits ↔ e ≤ cap p k := by
  let t := 2^p.target.logQromQueries
  let D := 2^p.target.digestBits
  let B := 2^p.target.qromBits
  let A := 320 * ((t+k+1) * (t+k))
  let H := 6380 * t^3
  have room : 1016071 * H * B ≤ 10^6 * D := by
    unfold H B D t
    cases p <;> decide +kernel
  rw [Frac.le_twoNeg_iff, Frac.le_def]
  change 1016071 * (A * e.num * D + H * (1 * e.den)) * B ≤ 10^6 * (1 * e.den * D) ↔
    e.num * (1016071 * (A * D) * B) ≤ (10^6 * D - 1016071 * H * B) * e.den
  rw [Nat.one_mul, Nat.sub_mul, Nat.le_sub_iff_add_le (Nat.mul_le_mul_right e.den room),
    Nat.mul_add, Nat.add_mul]
  apply iff_of_eq
  ac_rfl

/-- Exact necessary and sufficient condition on the *accounting input*.
Failure says nothing about the existence of a successful adversary. -/
theorem fits_iff (p : Profile) (k : Nat) (e : Frac) : Fits p k e ↔ e ≤ cap p k := by
  refine ⟨fun h => (quantum_iff p k e).mp h.2, fun h => ?_⟩
  have hq := (quantum_iff p k e).mpr h
  have h0 := (quantum_iff p 0 e).mp (Frac.le_trans (qmono (Nat.zero_le k) _ _ _) hq)
  refine ⟨Frac.le_trans ?_ (show classicalEnvelopeAt p.target.digestBits (cap p 0) ≤
    Frac.twoNeg p.target.classicalBits by cases p <;> decide +kernel), hq⟩
  apply Frac.add_le_add _ (Frac.le_refl _)
  rw [Frac.le_def] at h0 ⊢
  change 2^64 * e.num * (1 * (cap p 0).den) ≤ 2^64 * (cap p 0).num * (1 * e.den)
  rw [Nat.one_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h0

theorem cap_antitone (p : Profile) {k k' : Nat} (hk : k ≤ k') : cap p k' ≤ cap p k :=
  (quantum_iff _ _ _).mp (Frac.le_trans (qmono hk _ _ _)
    ((quantum_iff _ _ _).mpr (Frac.le_refl _)))

/-- Without rounding the per-round cap to a power of two, these are
exactly the list sizes whose degree-five bound fits on Poly192. The
integer cutoff is unchanged across the permitted round range. -/
theorem everyday_list_iff (k L : Nat) (hk : k < 2^9) :
    Frac.ofDiv (L * 5) (2^192) ≤ cap .everyday80 k ↔ L ≤ 2641896 := by
  have mono {a b : Nat} (h : a ≤ b) :
      Frac.ofDiv (a * 5) (2^192) ≤ Frac.ofDiv (b * 5) (2^192) := by
    rw [Frac.ofDiv, Frac.ofDiv, dite_eq_left (by decide), dite_eq_left (by decide)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 5 h)
  constructor
  · intro h
    by_cases le : L ≤ 2641896
    · exact le
    have bad : ¬ Frac.ofDiv (2641897 * 5) (2^192) ≤ cap .everyday80 0 := by decide +kernel
    exact False.elim (bad (Frac.le_trans (mono (show 2641897 ≤ L by omega))
      (Frac.le_trans h (cap_antitone _ (Nat.zero_le k)))))
  · intro h
    have good : Frac.ofDiv (2641896 * 5) (2^192) ≤ cap .everyday80 511 := by decide +kernel
    exact Frac.le_trans (mono h) (Frac.le_trans good (cap_antitone _ (by omega)))

/-- Tight integer-bit thresholds for the two profiles. -/
def requiredBits : Profile → Nat
  | .everyday80 => 169
  | .standard128 => 265

theorem threshold (p : Profile) (k : Nat) (hk : k < 2^9) :
    Fits p k (Frac.twoNeg (requiredBits p)) ∧
    ¬ Fits p k (Frac.twoNeg (requiredBits p - 1)) := by
  have good : Fits p 511 (Frac.twoNeg (requiredBits p)) := by cases p <;> decide +kernel
  have bad : ¬ Fits p 0 (Frac.twoNeg (requiredBits p - 1)) := by cases p <;> decide +kernel
  exact ⟨⟨good.1, Frac.le_trans (qmono (show k ≤ 511 by omega) _ _ _) good.2⟩,
    fun h => bad ⟨h.1, Frac.le_trans (qmono (Nat.zero_le k) _ _ _) h.2⟩⟩

/-- Even giving the PCS and algebra zero error cannot rescue Standard128
with 256-bit digests under this accounting. This concerns the envelope only. -/
theorem digest_floor (k : Nat) :
    ¬ classicalEnvelopeAt 256 0 ≤ Frac.twoNeg 200 ∧
    ¬ qromEnvelopeAt 64 k 256 0 ≤ Frac.twoNeg 128 := by
  exact ⟨by decide +kernel, fun h =>
    (show ¬ qromEnvelopeAt 64 0 256 0 ≤ Frac.twoNeg 128 by decide +kernel)
      (Frac.le_trans (qmono (Nat.zero_le k) _ _ _) h)⟩

theorem budget {g : Game s} {r : Relation} {p : Profile} {S : List R}
    {L bits : Nat} {pcs eps : Frac}
    (red : Reductions g r p) (hS : S.Nodup) (size : S.length = 2^bits)
    (cover : Covered g r S L pcs) (outer : Frac.ofDiv (L * 5) (2^bits) ≤ eps)
    (inner : pcs ≤ eps) (fits : Fits p s.rounds eps) : Meets g p := by
  have hr := compose hS size cover outer inner
  exact ⟨Frac.le_trans (red.classical eps hr) fits.1,
    Frac.le_trans (red.quantum eps hr) fits.2⟩

/-- Direct design test. Both inequalities use the residual budget after
paying for hash collisions, with no rounding to integer bits. -/
theorem at_cap {g : Game s} {r : Relation} {p : Profile} {S : List R}
    {L bits : Nat} {pcs : Frac}
    (red : Reductions g r p) (hS : S.Nodup) (size : S.length = 2^bits)
    (cover : Covered g r S L pcs)
    (outer : Frac.ofDiv (L * 5) (2^bits) ≤ cap p s.rounds)
    (inner : pcs ≤ cap p s.rounds) : Meets g p :=
  budget red hS size cover outer inner ((fits_iff _ _ _).mpr (Frac.le_refl _))

/-- The obligations at the current field and digest widths. -/
theorem everyday {g : Game s} {r : Relation} {S : List R} {L : Nat} {pcs : Frac}
    (red : Reductions g r .everyday80) (hS : S.Nodup) (size : S.length = 2^192)
    (cover : Covered g r S L pcs) (list : L ≤ 2641896)
    (inner : pcs ≤ cap .everyday80 s.rounds) :
    g.rom ≤ Frac.twoNeg 104 ∧ g.qrom ≤ Frac.twoNeg 80 :=
  at_cap red hS size cover ((everyday_list_iff _ _ red.shape.2.1).mpr list) inner

/-- The degree budget fails for Standard128 on Poly192 even with only
one candidate, independently of the opening and with a 384-bit digest. -/
theorem field_floor (k : Nat) :
    ¬ Frac.ofDiv (1 * 5) (2^192) ≤ cap .standard128 k := by
  intro h
  have hc := ((fits_iff _ _ _).mpr h).1
  exact (show ¬ classicalEnvelopeAt 384 (Frac.ofDiv (1 * 5) (2^192)) ≤
    Frac.twoNeg 200 by decide +kernel) hc

/-- Sufficient list limits for the common per-round cap. -/
def listLimit : Profile → Nat
  | .everyday80 => 2^23 / 5
  | .standard128 => 2^55 / 5

def fieldBits : Profile → Nat
  | .everyday80 => 192
  | .standard128 => 320

theorem list_limit_iff (p : Profile) (L : Nat) :
    Frac.ofDiv (L * 5) (2^fieldBits p) ≤ Frac.twoNeg (requiredBits p) ↔ L ≤ listLimit p := by
  have pos : 0 < (2:Nat)^fieldBits p := Nat.pow_pos (by decide)
  rw [Frac.ofDiv, dite_eq_left pos, Frac.le_twoNeg_iff]
  change L * 5 * 2 ^ requiredBits p ≤ 2 ^ fieldBits p ↔ _
  cases p <;> simp only [requiredBits, fieldBits, listLimit] <;> omega

/-- Conditional targets for either route. The PCS cap is required at
each eligible history, including the reduction from bits to field elements.
The Standard128 instance is a design constraint for a wider protocol. -/
theorem target {g : Game s} {r : Relation} {p : Profile} {S : List R} {L : Nat} {pcs : Frac}
    (red : Reductions g r p) (hS : S.Nodup) (size : S.length = 2^fieldBits p)
    (cover : Covered g r S L pcs) (list : L ≤ listLimit p)
    (inner : pcs ≤ Frac.twoNeg (requiredBits p)) : Meets g p :=
  budget red hS size cover ((list_limit_iff p L).mpr list) inner
    (threshold p s.rounds red.shape.2.1).1

#assert_std_axioms list_roots compose draw_ledger fits_iff everyday_list_iff threshold digest_floor field_floor
  budget at_cap everyday list_limit_iff target
end Dreggference.Evm.P3SoundnessBudget
