-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CheckedWeight
import SolanaLift.LastProof.ClosingClaim
import SolanaLift.LastProof.ClosingFrame

/-!
# The last comparison for the plan selected by the emitter

`planOf` substitutes the circuit's column rows into a listed plan. This changes
the opening's starting address, the digest, and the weight, but leaves the
number of challenges and the phase bounds unchanged. Use the actual plan
throughout the execution. Keep a wrong weight at a nonzero polynomial
separate from both the row conflicts and the counted draws.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open Sections (claimState sentAddr weightAddr)
open OracleView (Words)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable {p : Plan} {cap : ByteArray} {I : Bytes}

theorem listed_of_multi (hp : MultiPlan p) : ClosingFrame.Listed p := by
  obtain ⟨q, hq, eq⟩ := hp
  exact ⟨q, List.mem_append_right [plan6, plan7, plan8] hq, eq⟩

/-- The prefix, message and coin may depend on the column positions.
The bound counts the same challenge space. -/
theorem listed_phase_count (hp : ClosingFrame.Listed p) (ph : Opening.Phase) (hph : ph ∈ Opening.phases p)
    (bad : Opening.Coin Ext → Bool) (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) ph bad) :
    let cs := Opening.coinsOf p Opening.alphabet ph
    2 ^ 128 * cs.countP bad ≤ cs.length := by
  obtain ⟨q, hq, eq⟩ := hp
  rw [eq] at hph hb ⊢
  exact Opening.phase_count q hq ph hph bad hb

theorem multi_phase_count (hp : MultiPlan p) (ph : Opening.Phase) (hph : ph ∈ Opening.phases p)
    (bad : Opening.Coin Ext → Bool) (hb : Opening.PhaseBound p Opening.alphabet (Opening.msOf p) ph bad) :
    let cs := Opening.coinsOf p Opening.alphabet ph
    2 ^ 128 * cs.countP bad ≤ cs.length :=
  listed_phase_count (listed_of_multi hp) ph hph bad hb

private theorem dimensions (hp : ClosingFrame.Listed p) :
    0 < p.rounds.length ∧ p.bound p.rounds.length + p.fin = p.n := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  change 0 < q.rounds.length ∧ q.bound q.rounds.length + q.fin = q.n
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem final_phases (p : Plan) (I : Bytes) (W : Words) (d : Block) (s : Opening.VSt Ext)
    (k : Nat) :
    let u := play p I W ((List.range k).map Opening.Phase.fin) d s
    u.ok = s.ok ∧ u.alpha.length = s.alpha.length + k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, play_append]
    refine ⟨ih.1, ?_⟩
    change ((play p I W ((List.range k).map Opening.Phase.fin) d s).alpha ++ [_]).length = _
    rw [List.length_append, ih.2, List.length_singleton, Nat.add_assoc]

/-- The external reference uses the closed form for *both* sides of
the columns check. Its computation is independent of the oracle rows. -/
theorem listed_weight (hp : ClosingFrame.Listed p) (name : List UInt64) (I : Bytes)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    {x : List Ext} (hx : x.length = p.n) :
    mle (OracleView.weight p name I) x = baseWeight p name I x := by
  let c := Front.coins p name I
  let X : Weigh.Pt Ext := ⟨x.take 5, (x.drop 5).take 6, (x.drop 5).drop 6⟩
  have fit := Front.fits p (ClosingFrame.layout p hp) name I bounds
  have xi : c.xi.length = 4 := by simp only [c, Front.coins, coinsXi, List.length_map, List.length_range]
  have he : X.all = x := by simp only [X, Weigh.Pt.all, List.take_append_drop]
  unfold Plan.n at hx
  have hw : X.w.length = 5 := by simp only [X, List.length_take, hx]; omega
  have hq : X.p.length = 6 := by simp only [X, List.length_take, List.length_drop, hx]; omega
  have hr : X.r.length = p.k := by simp only [X, List.length_drop, List.length_drop, hx]; omega
  have all (S : Weigh.Split p.k c) :
      mle (OracleView.weight p name I) x = Dsig.LastProof.combine c.gamma (Weigh.closedH p.k p.nch p.cols c X S) :=
    (congrArg (mle (OracleView.weight p name I)) he.symm).trans
      (Weigh.weight_closed fit X hw hq hr S xi aligned)
  unfold baseWeight
  apply all

theorem multi_weight (hp : MultiPlan p) (name : List UInt64) (I : Bytes)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    {x : List Ext} (hx : x.length = p.n) :
    mle (OracleView.weight p name I) x = baseWeight p name I x :=
  listed_weight (listed_of_multi hp) name I bounds aligned hx

/-- The two reads that would distinguish a verifier success from an
accepted oracle transcript in the absence of a query conflict. -/
def WeightMismatch (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  let s := beforeClose p cap I
  s.elts (sentAddr p cap) ≠ some CommRingOps.zero ∧
    s.elts (weightAddr p cap) ≠ some (inputWeight p (circuitName p cap) I)

attribute [local irreducible] runV mainSteps claimState beforeClose sentAddr weightAddr

/-- Recover the phase flag, the exact point length and both saved operands.
No term of the weight is assumed in this result. -/
theorem listed_operands (hp : ClosingFrame.Listed p) (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (clear : ¬ collisionAt p cap I) :
    let u := ending p cap I
    let s := beforeClose p cap I
    u.ok = true ∧ u.alpha.length = p.n ∧
      s.elts (sentAddr p cap) = some (lastValue p u) ∧ s.elts Front.claim = some u.claim := by
  obtain ⟨pos, size⟩ := dimensions hp
  have layout := ClosingFrame.layout p hp
  obtain ⟨good, facts, claim, dig⟩ := opening_checked layout ok hf
  let W := oracle p I
  let v := OracleView.value p (circuitName p cap) I
  let t := claimState p cap I
  let E := envOf p cap false
  have sep := claim_separated p
  have pre := previous_ok (p := p) (E := E) (I := I) (L := layoutOf p) (claim := Front.claim) (σ := t)
    rfl good facts sep loaded.roots clear v p.rounds.length (Nat.le_refl _)
  have endp := final_phases p I W (after p I W (previous p p.rounds.length) t.dig)
    (play p I W (previous p p.rounds.length) t.dig (start W v)) p.fin
  have phases : let u := play p I W (Opening.phases p) t.dig (start W v)
                u.ok = true ∧ u.alpha.length = p.n := by
    rw [Opening.phases, play_append]
    exact ⟨endp.1.trans pre.1, endp.2.trans ((congrArg (· + p.fin) pre.2.1).trans size)⟩
  have folded := (folded_claim (p := p) (E := E) (I := I) (s := t) rfl good facts loaded.roots v claim).resolve_left clear
  have table := opening_value (p := p) (L := layoutOf p) (c := Front.claim) (E := E)
    (I := I) (s := t) (i := p.rounds.length - 1) rfl good (by omega) sep W v
  have d : t.dig = Sections.publicDigest p (circuitName p cap) I := dig
  rw [d] at phases folded table
  refine ⟨phases.1, phases.2, (ClosingFrame.saved p hp cap I _ (.inr rfl)).trans ?_,
    (ClosingFrame.saved p hp cap I _ (.inl rfl)).trans folded⟩
  rw [Sections.sentAddr_eq p cap layout]
  exact table

theorem multi_operands (hp : MultiPlan p) (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (clear : ¬ collisionAt p cap I) :
    let u := ending p cap I
    let s := beforeClose p cap I
    u.ok = true ∧ u.alpha.length = p.n ∧
      s.elts (sentAddr p cap) = some (lastValue p u) ∧ s.elts Front.claim = some u.claim :=
  listed_operands (listed_of_multi hp) loaded ok hf clear

set_option maxHeartbeats 850000 in
/-- On the actual layout, a discrepancy at zero is immaterial. At a
nonzero evaluation the emitted multiplication forces the reference weight
exactly when this very transcript accepts. -/
theorem listed_decoded_iff (hp : ClosingFrame.Listed p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (clear : ¬ collisionAt p cap I) :
    decoded p cap I ↔ ¬ WeightMismatch p cap I := by
  obtain ⟨go, size, sent, claim⟩ := listed_operands hp loaded ok hf clear
  obtain ⟨⟨_, present, _⟩, prod⟩ := emitted_product (ClosingFrame.layout p hp) ok hf
  let s := beforeClose p cap I
  let u := ending p cap I
  let name := circuitName p cap
  have read : s.elts (weightAddr p cap) = some (s.val (weightAddr p cap)) := by
    change (s.elts (weightAddr p cap)).isSome = true at present
    unfold VSt.val
    cases h : s.elts (weightAddr p cap) with
    | none => rw [h] at present; contradiction
    | some _ => rfl
  have len : (trOf p cap I).length = (Opening.phases p).length :=
    decode_length p I (oracle p I) _ (Sections.publicDigest p name I)
  have ref : inputWeight p name I = totalWeight (OracleView.weight p name I) u := by
    rw [inputWeight_eq p name I (oracle p I) (OracleView.value p name I)]
    change referenceWeight p name I u = _
    unfold referenceWeight totalWeight
    rw [listed_weight hp name I bounds aligned size]
  rw [VSt.val_of _ sent, VSt.val_of _ claim] at prod
  change CommRingOps.mul (lastValue p u) (s.val (weightAddr p cap)) = u.claim at prod
  change (u.ok && decide ((trOf p cap I).length = (Opening.phases p).length) &&
    decide (u.alpha.length = p.n) &&
    decide (CommRingOps.mul (lastValue p u) (totalWeight (OracleView.weight p name I) u) = u.claim)) = true ↔
      ¬ (s.elts (sentAddr p cap) ≠ some CommRingOps.zero ∧ s.elts (weightAddr p cap) ≠ some (inputWeight p name I))
  change u.ok = true at go
  change u.alpha.length = p.n at size
  change s.elts _ = some (lastValue p u) at sent
  rw [sent, read, ref, go, len, size]
  simp only [decide_true, Bool.true_and, decide_eq_true_eq, ne_eq, Option.some.injEq]
  constructor
  · rintro eq ⟨nz, ne⟩
    exact ne (LawfulIntegralDomain.mul_left_cancel nz (prod.trans eq.symm))
  · intro good
    by_cases z : lastValue p u = CommRingOps.zero
    · rw [z, LawfulCommRing.zero_mul] at prod ⊢
      exact prod
    · have eq : s.val (weightAddr p cap) = totalWeight (OracleView.weight p name I) u :=
        Classical.byContradiction fun ne => good ⟨z, ne⟩
      rw [← eq]
      exact prod

theorem multi_decoded_iff (hp : MultiPlan p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (clear : ¬ collisionAt p cap I) :
    decoded p cap I ↔ ¬ WeightMismatch p cap I :=
  listed_decoded_iff (listed_of_multi hp) bounds aligned loaded ok hf clear

#assert_std_axioms listed_of_multi listed_phase_count multi_phase_count
  listed_weight multi_weight listed_operands multi_operands listed_decoded_iff multi_decoded_iff

end SolanaLift.LastProof.OpeningRun
