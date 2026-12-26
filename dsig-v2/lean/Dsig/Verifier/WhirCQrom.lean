-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirShippedField
import Dsig.Verifier.WhirCTree

/-!
# The QROM envelope on outcomes of the compiled WHIR verifier

Number the actual challenge values reconstructed by `trOf`. The compiled
verifier's acceptance then reduces to a transition of the protocol's state
function or a collision at a committed tree. The transform bound on those
events is external. The supplied opening assignments must be committed, and
a custom first-round callback must authenticate its result.
-/

namespace Dsig.Verifier.WhirCModel

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto.Whir
open Dsig.Crypto.LiftWhir (tuples)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.Whir (Schedule check groundChallenges logQueryBudget targetBits rads)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]

private theorem tuple_mem (points : List F) (full : ∀ x, x ∈ points) (xs : List F) :
    xs ∈ tuples points xs.length := by
  induction xs with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a xs ih =>
    rw [List.length_cons, tuples]
    exact List.mem_flatMap.mpr ⟨xs, ih, List.mem_map.mpr ⟨a, full a, rfl⟩⟩

private theorem queries_mem (n : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < n) :
    xs ∈ Dsig.ConcreteSecurity.words n xs.length := by
  induction xs with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a xs ih =>
    rw [List.length_cons, Dsig.ConcreteSecurity.words]
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (h a List.mem_cons_self),
      List.mem_map.mpr ⟨xs, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), rfl⟩⟩

private theorem draws_append (points : List F) (P : Params F) {ps qs tr ur}
    (h : LegalDraws points P ps tr) (g : LegalDraws points P qs ur) :
    LegalDraws points P (ps ++ qs) (tr ++ ur) := by
  induction ps generalizing tr with
  | nil => cases tr with
    | nil => exact g
    | cons _ _ => exact False.elim h
  | cons ph ps ih =>
    cases tr with
    | nil => exact False.elim h
    | cons a tr => exact ⟨h.1, ih h.2⟩

private theorem draws_flatMap (points : List F) (P : Params F) (ps : Nat → List Phase)
    (tr : Nat → List (Msg F × Coin F)) (is : List Nat)
    (h : ∀ i ∈ is, LegalDraws points P (ps i) (tr i)) :
    LegalDraws points P (is.flatMap ps) (is.flatMap tr) := by
  induction is with
  | nil => exact trivial
  | cons i is ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact draws_append _ _ (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem draws_folds (points : List F) (full : ∀ x, x ∈ points) (P : Params F)
    (i : Nat) (xs : List (F × F × F)) :
    LegalDraws points P (List.replicate xs.length (.fold i)) (xs.map scPair) := by
  induction xs with
  | nil => exact trivial
  | cons a xs ih =>
    rw [List.length_cons, List.replicate_succ, List.map_cons]
    exact ⟨List.mem_map.mpr ⟨a.2.2, full _, rfl⟩, ih⟩

private theorem pow_word_lt (words Wd : List UInt64) (i : Nat) (hg : grN words ≤ 30) :
    pwOf words Wd i < 2 ^ grN words := by
  have pos := Nat.two_pow_pos (grN words)
  unfold pwOf
  split
  · have bound : 2 ^ grN words ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hg
    have hs : ((1 : UInt64) <<< UInt64.ofNat (grN words)).toNat = 2 ^ grN words := by
      rw [UInt64.toNat_shiftLeft, toNat_one, mrk_ofNat_toNat _ (by omega),
        Nat.mod_eq_of_lt (show grN words < 64 by omega), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2
      (by rw [hs, toNat_one]; omega)), hs, toNat_one, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ pos
  · exact pos

section Draws

variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F))
    (pf : Proof F Dg) (E : List F) (Wd : List UInt64)

private theorem draws_round (points : List F) (full : ∀ x, x ∈ points)
    (g : Nat → Nat → F) (hw : wordsOk (V W words claims pf) = true)
    (i : Nat) (hi : i < nR words) :
    let P := paramsW W words claims pf
    LegalDraws points P (roundScript P.zk (P.rounds.length - 1) i (kN words i))
      (roundTr W words pf E Wd g i) := by
  intro P
  obtain ⟨_, _, _, _, _, _, _, hg, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨_, hkd, hd, _, _⟩ := hk i hi
  have rd := paramsW_rd W words claims pf i hi
  have hqs : rawQs words Wd i ∈ Dsig.ConcreteSecurity.words (P.fibers i) (P.rd i).t := by
    unfold Params.fibers P
    rw [rd]
    have hlen : (rawQs words Wd i).length = tN words i := by simp [rawQs]
    change rawQs words Wd i ∈ Dsig.ConcreteSecurity.words (2 ^ (dN words i - kN words i)) (tN words i)
    rw [← hlen]
    exact queries_mem _ _ (fun x hx => qsOf_lt words Wd i hkd hd x ((mem_sortDedup _ _).2 hx))
  have hpw : (pwOf words Wd i, rawQs words Wd i) ∈
      groundChallenges P.grind (Dsig.ConcreteSecurity.words (P.fibers i) (P.rd i).t) :=
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (pow_word_lt words Wd i hg),
      List.mem_map.mpr ⟨_, hqs, rfl⟩⟩
  have ho : omegasOf words E i ∈ tuples points (P.rd i).s := by
    have hl : (omegasOf words E i).length = (P.rd i).s := by
      unfold P
      rw [rd]
      simp [omegasOf]
    rw [← hl]
    exact tuple_mem points full _
  unfold roundScript roundTr
  apply draws_append
  · apply draws_append
    · rw [← scSteps_len W words pf E i]
      exact draws_folds _ full _ _ _
    · unfold P
      rw [zk_mask]
      simp only [decide_eq_true_eq]
      split
      · exact ⟨List.mem_map.mpr ⟨_, full _, rfl⟩, trivial⟩
      · exact trivial
  · have e : (i < P.rounds.length - 1) = (i + 1 < nR words) := by
      unfold P
      rw [paramsW_len]
      apply propext; omega
    simp only [e]
    split
    · exact ⟨List.mem_map.mpr ⟨_, ho, rfl⟩, List.mem_map.mpr ⟨_, hpw, rfl⟩,
        List.mem_map.mpr ⟨_, full _, rfl⟩, trivial⟩
    · exact ⟨List.mem_map.mpr ⟨_, hpw, rfl⟩, trivial⟩

/-- All replayed challenges are in the challenge sets of their own phases,
including grinding bits and raw (possibly repeated) fiber indices. -/
theorem trOf_legal (points : List F) (full : ∀ x, x ∈ points)
    (g : Nat → Nat → F) (hw : wordsOk (V W words claims pf) = true) :
    LegalDraws points (paramsW W words claims pf) (script (paramsW W words claims pf))
      (trOf W words pf E Wd g) := by
  unfold script trOf
  rw [paramsW_ks, List.range_eq_range', roundsScript_flat]
  apply draws_append
  · have ho : omegas0 words E ∈ tuples points (paramsW W words claims pf).ood0 := by
      have hl : (omegas0 words E).length = (paramsW W words claims pf).ood0 := by
        simp [omegas0, paramsW]
      rw [← hl]
      exact tuple_mem points full _
    exact ⟨List.mem_map.mpr ⟨_, ho, rfl⟩, List.mem_map.mpr ⟨_, full _, rfl⟩, trivial⟩
  · apply draws_flatMap
    intro i hi
    rw [← List.range_eq_range'] at hi
    exact draws_round W words claims pf E Wd points full g hw i (List.mem_range.mp hi)

end Draws

/-- A measured receiver input, with the extracted base and round words and
the trees under which those words are committed. -/
structure ReceiverRun (F Dg S : Type) where
  world : World F Dg S
  words : List UInt64
  claims : List (List F × F)
  proof : Proof F Dg
  start : Tok F Dg S
  queries : Nat
  base : Nat → UInt64
  salts : Nat → List UInt8
  mask : Nat → F
  g : Nat → Nat → F
  trees : Nat → Nat → Dg

namespace ReceiverRun

variable (t : ReceiverRun F Dg S)

/-- The verifier decision, before any assumption about extracted words. -/
def accepts : Prop :=
  (verifyC (H := V t.world t.words t.claims t.proof) t.start).err = 0

def elems : List F :=
  (coins (H := V t.world t.words t.claims t.proof) t.start).s.drop t.start.s.length

def draws : List UInt64 :=
  (coins (H := V t.world t.words t.claims t.proof) t.start).ws.drop t.start.ws.length

def statement : Stmt F := ⟨t.g 0, t.mask, t.claims⟩

def transcript : List (Msg F × Coin F) :=
  trOf t.world t.words t.proof t.elems t.draws t.g

def broken : Prop :=
  ∃ i, i < nR t.words ∧
    ((wholeB t.world t.words t.claims t.proof i = true ∧
      RoundBroken t.world t.words t.proof t.draws t.base t.salts t.mask t.g t.trees i) ∨
     (wholeB t.world t.words t.claims t.proof i = false ∧
      CmpBroken t.world t.words t.claims t.proof t.draws t.elems t.g t.trees i))

/-- Conditions on the verifier instance, scratch capacity and commitment extraction.
The first-round caller contract is discharged by `callerBinds_builtin` in built-in mode. -/
structure Fits (P : Params F) : Prop where
  params : paramsW t.world t.words t.claims t.proof = P
  layout : wordsOk (V t.world t.words t.claims t.proof) = true
  emb : EmbHom t.world
  callback : CallerBinds t.world t.words t.claims t.proof
  size : t.claims.length < 2 ^ 64
  points : ∀ cl ∈ t.claims, cl.1.length < 2 ^ 64
  fields : t.start.s.length < cap
  digests : t.start.ds.length = t.start.ws.length
  capacity : t.start.ws.length + ((List.range (nR t.words)).map
    fun j => grindsN t.words + tN t.words j).sum < cap
  baseEq : t.g 0 = fun x => t.world.emb (t.base x)
  committed : Committed t.world t.words t.proof t.base t.salts t.mask t.g t.trees

/-- The standard receiver starts with empty scratch arrays. Its layout checks
and the public claim shape suffice for the machine bounds. In particular,
neither an extra scratch assumption nor a callback premise is needed here. -/
theorem fits_builtin (P : Params F)
    (hparams : paramsW t.world t.words t.claims t.proof = P)
    (hw : wordsOk (V t.world t.words t.claims t.proof) = true)
    (hemb : EmbHom t.world) (hb : custom (V t.world t.words t.claims t.proof) 0 = false)
    (hK : t.claims.length ≤ P.maxClaims) (hpt : ∀ cl ∈ t.claims, cl.1.length = P.n)
    (hs : t.start.s = []) (hd : t.start.ds = []) (hws : t.start.ws = [])
    (hg : t.g 0 = fun x => t.world.emb (t.base x))
    (hc : Committed t.world t.words t.proof t.base t.salts t.mask t.g t.trees) :
    t.Fits P := by
  obtain ⟨_, hn, hnm, hm, _, _, _, _, _, _, hk, _⟩ :=
    wordsOk_nat t.world t.words t.claims t.proof hw
  refine ⟨hparams, hw, hemb, callerBinds_builtin _ _ _ _ hb, ?_, ?_, ?_, ?_, ?_, hg, hc⟩
  · rw [← hparams] at hK
    exact Nat.lt_of_le_of_lt hK (by change 65536 < 2 ^ 64; decide)
  · intro cl hcl
    rw [hpt cl hcl, ← hparams]
    change nV t.words < 2 ^ 64
    omega
  · rw [hs, List.length_nil]
    decide
  · simp [hd, hws]
  · rw [hws, List.length_nil, Nat.zero_add]
    have hi : grindsN t.words ≤ 1 := by unfold grindsN; split <;> decide
    have hsum := lay_sum_le (fun j => grindsN t.words + tN t.words j) 1048576
      (nR t.words) (fun j hj => by
        have ht := (hk j hj).2.2.2.1
        omega)
    unfold cap
    omega

theorem replay (P : Params F) (h : t.Fits P) (h2 : (add one one : F) ≠ zero)
    (ha : t.accepts) : t.broken ∨ whirVerifyAt P t.statement t.transcript = true := by
  obtain ⟨E, Wd, he, hw, hacc⟩ := verifyC_commits t.world t.words t.claims t.proof h.emb
    h.callback h.size h.points h2 t.start h.fields h.digests h.capacity ha
  have he' : t.elems = E := by unfold elems; rw [he, List.drop_left]
  have hw' : t.draws = Wd := by unfold draws; rw [hw, List.drop_left]
  unfold broken transcript
  rw [he', hw', ← h.params]
  exact (hacc t.base t.salts t.mask t.g t.trees h.baseEq h.committed).symm

def experiment (runs : List (ReceiverRun F Dg S)) (hp : 0 < runs.length) :
    MeasuredRuns F (ReceiverRun F Dg S) :=
  ⟨runs, hp, queries, statement, transcript, broken⟩

end ReceiverRun

/-- Bound the fraction of measured outcomes where the compiled verifier itself
ends live on a false statement. The named transform hypothesis is on flips and
the specific collisions from `verifyC_commits`. The event here tests `verifyC`. -/
theorem verifyC_qrom_le (points : List F) (full : ∀ x, x ∈ points)
    (hlen : points.length = Dsig.ConcreteSecurity.Whir.fieldE)
    (s : Schedule) (hc : check s = true) (P : Params F) (an : Ana)
    (hX : Prox points P an) (hL : Linked s P an) (hF : Fits s (rads s) an)
    (hforms : formsOk P = true) (h2 : (add one one : F) ≠ zero)
    (runs : List (ReceiverRun F Dg S)) (hp : 0 < runs.length)
    (hfit : ∀ t ∈ runs, t.Fits P)
    (hQ : QromTransform (ReceiverRun.experiment runs hp) points s P an)
    (hT : ∀ t ∈ runs, t.queries ≤ 2 ^ logQueryBudget) :
    (ReceiverRun.experiment runs hp).frequency
      (fun t => ¬ InLang P an t.statement ∧ t.accepts) ≤ Frac.twoNeg targetBits := by
  let E := ReceiverRun.experiment runs hp
  have legal : ∀ t ∈ E.outcomes, LegalDraws points P (script P) (E.transcript t) := by
    intro t ht
    have h := hfit t ht
    rw [← h.params]
    exact trOf_legal t.world t.words t.claims t.proof t.elems t.draws points full t.g h.layout
  have bound := protocol_qrom_le points hlen s hc P an hX hL hF hforms E hQ hT
    (fun t ht _ => legal t ht)
  refine Frac.le_trans (MeasuredRuns.frequency_mono E ?_) bound
  intro t ht ha
  exact ⟨ha.1, t.replay P (hfit t ht) h2 ha.2⟩

open Dsig.Crypto.CarryExact (points points_spec)
open Dsig.ConcreteSecurity.Whir (BCIKS20_Thm1_4_UniqueDecoding BCIKS20_Thm1_5_Johnson
  DKT26_Thm5_12_JohnsonLinear_Preprint)

/-- The same bound over the complete Ext5 challenge domain at each shipped
schedule. The regime estimate, measured-query transform, and receiver layout
and commitment hypotheses remain explicit. -/
theorem shipped_verifyC_qrom_le {p : String × Schedule} (hp : p ∈ shippedPlain ++ shippedZk)
    (est : match p.2.regime with
      | .uniqueDecoding => BCIKS20_Thm1_4_UniqueDecoding ShippedField.counts
      | .johnson => BCIKS20_Thm1_5_Johnson ShippedField.counts
      | .johnsonLinear => DKT26_Thm5_12_JohnsonLinear_Preprint ShippedField.counts)
    (runs : List (ReceiverRun Ext5 Dg S)) (hne : 0 < runs.length)
    (hfit : ∀ t ∈ runs, t.Fits (paramsOf p.2 ShippedField.gen (mOf p.2)))
    (hQ : QromTransform (ReceiverRun.experiment runs hne) points p.2
      (paramsOf p.2 ShippedField.gen (mOf p.2)) (anOf p.2 (rads p.2)))
    (hT : ∀ t ∈ runs, t.queries ≤ 2 ^ logQueryBudget) :
    (ReceiverRun.experiment runs hne).frequency
      (fun t => ¬ InLang (paramsOf p.2 ShippedField.gen (mOf p.2)) (anOf p.2 (rads p.2))
        t.statement ∧ t.accepts) ≤ Frac.twoNeg targetBits := by
  have ok : protocolOk p.2 = true := by
    rcases List.mem_append.mp hp with h | h
    · exact List.all_eq_true.mp shippedPlain_ok p h
    · exact List.all_eq_true.mp shippedZk_ok p h
  simp only [protocolOk, Bool.and_eq_true] at ok
  obtain ⟨⟨hc, hs⟩, hf⟩ := ok
  have hx := prox_paramsOf points points_spec.1 ShippedField.two_ne_zero ShippedField.gen
    p.2 (ShippedField.shipped_generators hp) _ hs (ShippedField.shipped_codes hp est)
  exact verifyC_qrom_le points points_spec.2.2 ShippedField.points_length p.2 hc _ _ hx
    (linked_paramsOf p.2 _ _ hs) (fits_anOf p.2 _) (formsOk_paramsOf p.2 _ _ hf)
    ShippedField.two_ne_zero runs hne hfit hQ hT

/-- Dropping the mask challenge from a one-phase replay destroys its legality. -/
#tooth tooth_qrom_mask_draw :
    ∀ (points : List F) (P : Params F) (m : Msg F) (b : F), b ∈ points →
      LegalDraws points P [.mask] [(m, ⟨[b], 0, []⟩)] ∧
      ¬ LegalDraws points P [.mask] [(m, ⟨[], 0, []⟩)] := by
  intro points P m b hb
  refine ⟨⟨List.mem_map.mpr ⟨_, hb, rfl⟩, trivial⟩, ?_⟩
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h.1
  cases hx

private theorem frequency_num_pos {Ω : Type} (E : MeasuredRuns F Ω) (event : Ω → Prop)
    (t : Ω) (ht : t ∈ E.outcomes) (hhit : event t) :
    1 ≤ (E.frequency event).num := by
  classical
  unfold MeasuredRuns.frequency
  rw [List.countP_eq_length_filter]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hhit⟩)

/-- A single false live token in a sample smaller than the inverse error
budget refutes the measured bound. Multiplicity is counted at the receiver. -/
#tooth tooth_qrom_false_live :
    ∀ (P : Params F) (an : Ana) (runs : List (ReceiverRun F Dg S))
      (hp : 0 < runs.length) (t : ReceiverRun F Dg S),
      runs.length < 2 ^ targetBits → t ∈ runs → ¬ InLang P an t.statement → t.accepts →
      ¬ (ReceiverRun.experiment runs hp).frequency
        (fun u => ¬ InLang P an u.statement ∧ u.accepts) ≤ Frac.twoNeg targetBits := by
  intro P an runs hp t hs ht hbad ha hle
  have oneHit := frequency_num_pos (ReceiverRun.experiment runs hp)
    (fun u => ¬ InLang P an u.statement ∧ u.accepts) t ht ⟨hbad, ha⟩
  rw [Frac.le_def] at hle
  have he := Nat.le_trans (Nat.mul_le_mul_right (2 ^ targetBits) oneHit) hle
  change 1 * 2 ^ targetBits ≤ 1 * runs.length at he
  rw [Nat.one_mul, Nat.one_mul] at he
  exact Nat.not_le.mpr hs he

#assert_std_axioms trOf_legal ReceiverRun.fits_builtin ReceiverRun.replay verifyC_qrom_le shipped_verifyC_qrom_le
  tooth_qrom_mask_draw tooth_qrom_false_live

section PhaseCounts

open Dsig.ConcreteSecurity.Whir (challengeRounds qromEnvelope slack)

variable {Ω : Type}

/-- Did the measured transcript draw a member of a specified set at position
`r`? The set can depend on the statement, entire prefix and current message. -/
def hitsAt (E : MeasuredRuns F Ω) (points : List F) (P : Params F) (r : Nat)
    (bad : Stmt F → List (Msg F × Nat) → Msg F → Nat → Prop) (ω : Ω) : Prop :=
  ∃ pre m c post, pre.length = r ∧
    InRange points P (script P) (pre ++ (m, c) :: post) ∧
    decode points P (script P) (pre ++ (m, c) :: post) = E.transcript ω ∧
    bad (E.statement ω) pre m c

private theorem range_length (points : List F) (P : Params F) :
    ∀ ps tr, InRange points P ps tr → tr.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: ps, _ :: tr, h => congrArg Nat.succ (range_length points P ps tr h.2)

private theorem count_any {I : Type} (trials : List Ω) (test : I → Ω → Bool) (d a : Nat)
    (rate : ∀ i, trials.countP (test i) * d ≤ a) (is : List I) :
    trials.countP (fun ω => is.any fun i => test i ω) * d ≤ is.length * a := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    have h := Nat.mul_le_mul_right d (Dsig.ConcreteSecurity.countP_or_le trials
      (test i) (fun ω => is.any fun j => test j ω))
    rw [Nat.add_mul] at h
    exact Nat.le_trans h (by have := rate i; omega)

private theorem count_phases (E : MeasuredRuns F Ω) {n : Nat} (A : Fin n → Ω → Prop)
    (event : Ω → Prop) (eps : Frac)
    (cover : ∀ ω ∈ E.outcomes, event ω → ∃ i, A i ω)
    (rate : ∀ i, E.frequency (A i) ≤ eps) :
    E.frequency event ≤ (n : Frac) * eps := by
  classical
  let test := fun i ω => decide (A i ω)
  have h := count_any E.outcomes test eps.den (eps.num * E.outcomes.length) rate (List.finRange n)
  rw [List.length_finRange, ← Nat.mul_assoc] at h
  change E.outcomes.countP (fun ω => decide (event ω)) * (1 * eps.den) ≤
    n * eps.num * E.outcomes.length
  rw [Nat.one_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) h
  intro ω hω he
  obtain ⟨i, hi⟩ := cover ω hω (of_decide_eq_true he)
  exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩

private theorem phase_budget (n k logT : Nat) (hn : n ≤ 2 ^ 24)
    (ht : 24 ≤ logT) (eps : Frac) : (n : Frac) * eps ≤ qromEnvelope logT k eps := by
  let a := 320 * ((2 ^ logT + k + 1) * (2 ^ logT + k))
  have hna : n ≤ a := by
    have h₁ : 2 ^ 24 ≤ 2 ^ logT := Nat.pow_le_pow_right (by decide) ht
    have h₂ := Nat.mul_le_mul_right (2 ^ logT + k) (show 1 ≤ 2 ^ logT + k + 1 by omega)
    rw [Nat.one_mul] at h₂
    unfold a
    omega
  have mul : (n : Frac) * eps ≤ (a : Frac) * eps := by
    exact Nat.mul_le_mul_right (1 * eps.den) (Nat.mul_le_mul_right eps.num hna)
  have add (x y : Frac) : x ≤ x + y := by
    change x.num * (x.den * y.den) ≤ (x.num * y.den + y.num * x.den) * x.den
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_right _ _)
  have scale (x : Frac) : x ≤ slack * x := by
    change x.num * (slack.den * x.den) ≤ slack.num * x.num * x.den
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show slack.den ≤ slack.num by decide))
  exact Frac.le_trans (Frac.le_trans mul (add _ _)) (scale _)

/-- One sufficient sampling law for the transform. In a collision-free
experiment each phase hits a set of at most `b` challenges with frequency
at most `b / card`, even with a different set for every prefix and message.
Apply this local law to the round flip sets and union-bound the positions.
This case covers ordinary uniform conditional sampling. A general quantum
experiment still requires the separate transform assumption. -/
theorem qromTransform_of_phase_sampling (E : MeasuredRuns F Ω) (points : List F)
    (s : Schedule) (P : Params F) (an : Ana) (hsteps : (script P).length ≤ 2 ^ 24)
    (hhash : ∀ ω ∈ E.outcomes, ¬ E.broken ω)
    (hsample : ∀ (r : Fin (script P).length) (b : Nat)
        (bad : Stmt F → List (Msg F × Nat) → Msg F → Nat → Prop),
      (∀ x pre m, pre.length = r.val →
        ∀ L : List (Fin (chal points P ((script P).get r)).length), L.Nodup →
          (∀ c ∈ L, bad x pre m c.val) → L.length ≤ b) →
      (E.frequency (hitsAt E points P r.val bad)).num *
        (chal points P ((script P).get r)).length ≤ b * E.outcomes.length) :
    QromTransform E points s P an := by
  intro logT ht _ _ pos sf eps hrates
  let bad := fun x pre m c => ¬ sf.Live x pre ∧ sf.Live x (pre ++ [(m, c)])
  let A := fun r : Fin (script P).length => hitsAt E points P r.val bad
  refine Frac.le_trans (count_phases E A _ eps ?_ ?_)
    (phase_budget _ (challengeRounds s) _ hsteps ht _)
  · intro ω hω h
    obtain ⟨_, hbroken | ⟨ns, hn, hd, pre, ⟨m, c⟩, post, he, hdead, hlive⟩⟩ := h
    · exact (hhash ω hω hbroken).elim
    subst ns
    have hl := range_length points P _ _ hn
    rw [List.length_append, List.length_cons] at hl
    exact ⟨⟨pre.length, by omega⟩, pre, m, c, post, rfl, hn, hd, hdead, hlive⟩
  · intro r
    have hb := hsample r (sf.badCard r) bad (by
      intro x pre m hpre L nd sub
      by_cases h : sf.Live x pre
      · cases L with
        | nil => exact Nat.zero_le _
        | cons c cs => exact ((sub c List.mem_cons_self).1 h).elim
      · exact sf.round_flip_bound x r pre m hpre h L nd (fun c hc hno => hno (sub c hc).2))
    let card := (chal points P ((script P).get r)).length
    have hp : 0 < card := (whirIop points P an pos).h_chal_pos r
    have hr : sf.badCard r * eps.den ≤ eps.num * card := hrates r
    change (E.frequency (A r)).num * eps.den ≤ eps.num * E.outcomes.length
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = (E.frequency (A r)).num * card * eps.den := by ac_rfl
      _ ≤ sf.badCard r * E.outcomes.length * eps.den := Nat.mul_le_mul_right _ hb
      _ = sf.badCard r * eps.den * E.outcomes.length := by ac_rfl
      _ ≤ eps.num * card * E.outcomes.length := Nat.mul_le_mul_right _ hr
      _ = _ := by ac_rfl

#assert_std_axioms qromTransform_of_phase_sampling

end PhaseCounts

namespace CallerExample

/-- Measure the checked one-fiber custom opening, using the tree built from its
masked word. Changing the root leaves the supplied assignment unchanged. -/
def receiver (r : UInt64) : ReceiverRun Fp61 UInt64 Nat where
  world := model r
  words := spec
  claims := stmt
  proof := opening
  start := ⟨0, [], [], [], [], 0⟩
  queries := 1
  base := fun _ => 0
  salts := fun _ => []
  mask := fun _ => zero
  g := fun _ _ => zero
  trees := wordTrees (model r) spec (fun _ => 0) (fun _ => []) (fun _ => zero) (fun _ _ => zero)

theorem receiver_fits : (receiver 0).Fits (paramsW (model 0) spec stmt opening) := by
  refine ⟨rfl, ?_, emb 0, callerBinds_merkle (world 0) spec stmt opening 0,
    ?_, ?_, ?_, ?_, ?_, ?_, merkle_committed⟩
  · decide +kernel
  · decide +kernel
  · intro cl hcl
    change cl ∈ stmt at hcl
    obtain rfl := List.mem_singleton.mp hcl
    decide +kernel
  · decide +kernel
  · rfl
  · decide +kernel
  · funext x
    rfl

/-- A live custom receiver, and an otherwise identical receiver that the
compiled verifier rejects after changing the public root. -/
#tooth receiver_root :
    (receiver 0).accepts ∧ ¬ (receiver 1).accepts := by
  refine ⟨custom_verify_live.2.1, ?_⟩
  change run (model 1) ≠ 0
  rw [custom_verify_live.2.2.1]
  decide

theorem receiver_replay :
    (receiver 0).broken ∨ whirVerifyAt (paramsW (model 0) spec stmt opening)
      (receiver 0).statement (receiver 0).transcript = true :=
  (receiver 0).replay _ receiver_fits (by decide) receiver_root.1

#assert_std_axioms receiver_fits receiver_root receiver_replay

end CallerExample

end Dsig.Verifier.WhirCModel
