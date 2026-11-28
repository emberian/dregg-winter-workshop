import Dsig.Piop.Ir
import Dsig.DarkCoord.DarkMechanismAndOpt
import Dsig.Tooth

/-! # `Dsig.Crypto.StraightLineExtractor` — Classical Random-Oracle Fiat–Shamir: Straight-Line `QueryLog` Extraction and `RatProb` Counting Bounds

Everything here is about a CLASSICAL, lazily-sampled random oracle: the oracle is a uniformly
sampled function revealed one point at a time (`runOracleCompRO`, cache `ROLog`), and an
adversary is an `OracleComp` decision tree with a bound on its number of classical queries
(`QueryBounded`). Quantum (superposition) access to the oracle is not modelled and no statement
in this file covers it.

1. **`FinDist` and `OracleComp`** (§1–§3): finite weighted distributions valued in `RatProb`,
   oracle computations (`evalOracleComp`, `queryLog`, `QueryBounded`, `pinOracle`), lazy
   execution `runOracleCompRO`, the step-hit accumulator `runOracleCompRO_bad_bound` and the
   birthday bound `oracleCompRO_collision_ratProb`.
2. **Straight-line extractor** (§4): `extractFromLog` maps an accepting Fiat–Shamir proof, a
   fixed oracle and a query log to a `Type`-valued `ExtractionOutcome`: a valid witness, an
   in-log collision, an unqueried guess, or a round-by-round state flip at a logged challenge.
3. **False-statement soundness** (§5): `straightLine_fs_soundness_ratProb` bounds the acceptance
   probability of any `Q`-query adversary on a statement with no valid witness by
   `(Q(Q-1) + Q·B + 1 + numRounds·B) / C`. §6 holds a smoke test (`toyZeroSpec`) and the
   non-vacuity check `nonvacuity_dial_full_domain`.
4. **`BoundEnvelope` / `GuardedHolePort` log classifiers** (§7).
5. **Reachable outcomes and state restoration** (§8–§9): `RunsTo`, `runOracleCompRO_support`,
   and `stateRestoration_freshHit_ratProb`, the per-step bound `Q·b/|cod|` for bad sets that
   depend on the adversary's whole view.
6. **Sumcheck instance** (§10–§11): the root bound `poly_roots_bound` / `agree_count_le` for
   polynomials modulo any prime, the two-round sumcheck `sumcheckSpec` over `F_p` with hash
   range `p·k`, its per-round bad-set bound `sumcheck_flip_count_le`, the closed bounds
   `sumcheck_flat_fs_invalidOpening_ratProb` and `sumcheck_stateRestoration_ratProb`, and
   completeness.
7. **Merkle-committed opening** (§12–§13): a two-leaf Merkle tree hashed by the same oracle
   (`merkleVerifyComp`), the generic bound `merkle_fs_invalidOpening_ratProb`, its sumcheck
   instance `sumcheck_merkle_fs_invalidOpening_ratProb`, completeness, and falsifiers for a
   dropped round check and a dropped root check.

Scope limits of the instance: every proof carries its full opening (the whole coefficient
table), so the commitment is opened in full rather than at one leaf, and the Merkle tree has
exactly two leaves.
-/
namespace Dsig.Crypto

open Dsig.Piop
open Dsig.DarkCoord

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Constructive Discrete Probability Distributions (`FinDist α`) -/

def weightSum {α : Type} : List (α × Nat) → Nat
  | [] => 0
  | (_, w) :: xs => w + weightSum xs

def eventMass {α : Type} (p : α → Bool) : List (α × Nat) → Nat
  | [] => 0
  | (a, w) :: xs => (if p a then w else 0) + eventMass p xs

structure FinDist (α : Type) where
  support : List (α × Nat)
  total_pos : 0 < weightSum support

namespace FinDist

def totalWeight {α : Type} (d : FinDist α) : Nat := weightSum d.support

def probEvent {α : Type} (d : FinDist α) (p : α → Bool) : RatProb :=
  ⟨eventMass p d.support, d.totalWeight, d.total_pos⟩

theorem weightSum_append {α : Type} (xs ys : List (α × Nat)) :
    weightSum (xs ++ ys) = weightSum xs + weightSum ys := by
  induction xs with
  | nil => simp [weightSum]
  | cons _ _ ih => simp [weightSum, ih, Nat.add_assoc]

theorem eventMass_append {α : Type} (p : α → Bool) (xs ys : List (α × Nat)) :
    eventMass p (xs ++ ys) = eventMass p xs + eventMass p ys := by
  induction xs with
  | nil => simp [eventMass]
  | cons _ _ ih => simp [eventMass, ih, Nat.add_assoc]

theorem eventMass_le_weightSum {α : Type} (p : α → Bool) (xs : List (α × Nat)) :
    eventMass p xs ≤ weightSum xs := by
  induction xs with
  | nil => exact Nat.zero_le 0
  | cons _ _ ih =>
    simp only [eventMass, weightSum]
    split <;> omega

theorem eventMass_zero {α : Type} (xs : List (α × Nat)) :
    eventMass (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [eventMass, ih]

def scaleSupport {α : Type} (c : Nat) : List (α × Nat) → List (α × Nat)
  | [] => []
  | (a, w) :: xs => (a, c * w) :: scaleSupport c xs

theorem weightSum_scaleSupport {α : Type} (c : Nat) (xs : List (α × Nat)) :
    weightSum (scaleSupport c xs) = c * weightSum xs := by
  induction xs with
  | nil => simp [scaleSupport, weightSum]
  | cons _ _ ih => simp [scaleSupport, weightSum, ih, Nat.mul_add]

theorem eventMass_scaleSupport {α : Type} (p : α → Bool) (c : Nat) (xs : List (α × Nat)) :
    eventMass p (scaleSupport c xs) = c * eventMass p xs := by
  induction xs with
  | nil => simp [scaleSupport, eventMass]
  | cons hd _ ih =>
    rcases hd with ⟨a, _⟩
    simp only [scaleSupport, eventMass, ih, Nat.mul_add]
    cases p a <;> simp

def pure {α : Type} (x : α) : FinDist α := ⟨[(x, 1)], by simp [weightSum]⟩

theorem weightSum_map {α β : Type} (f : α → β) (xs : List (α × Nat)) :
    weightSum (xs.map (fun x => (f x.1, x.2))) = weightSum xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [weightSum, ih]

theorem eventMass_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List (α × Nat)) :
    eventMass p (xs.map (fun x => (f x.1, x.2))) = eventMass (p ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [eventMass, ih]

def map {α β : Type} (f : α → β) (d : FinDist α) : FinDist β where
  support := d.support.map (fun x => (f x.1, x.2))
  total_pos := by rw [weightSum_map]; exact d.total_pos

theorem probEvent_map {α β : Type} (f : α → β) (d : FinDist α) (p : β → Bool) :
    (d.map f).probEvent p = d.probEvent (p ∘ f) := by
  unfold probEvent map totalWeight
  congr 1
  · exact eventMass_map f p d.support
  · exact weightSum_map f d.support

def bindRaw {α β : Type} : List (α × Nat) → (α → FinDist β) → List (β × Nat) × Nat
  | [], _ => ([], 1)
  | (a, w) :: rest, k =>
    let (outRest, denRest) := bindRaw rest k
    let da := k a
    let ta := da.totalWeight
    (scaleSupport (w * denRest) da.support ++ scaleSupport ta outRest, ta * denRest)

theorem bindRaw_den_pos {α β : Type} (xs : List (α × Nat)) (k : α → FinDist β) :
    0 < (bindRaw xs k).2 := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons hd _ ih => exact Nat.mul_pos (k hd.1).total_pos ih

theorem bindRaw_weightSum {α β : Type} (xs : List (α × Nat)) (k : α → FinDist β) :
    weightSum (bindRaw xs k).1 = weightSum xs * (bindRaw xs k).2 := by
  induction xs with
  | nil => simp [bindRaw, weightSum]
  | cons hd rest ih =>
    rcases hd with ⟨a, w⟩
    simp only [bindRaw, weightSum, weightSum_append, weightSum_scaleSupport, ih, totalWeight]
    rw [Nat.add_mul]
    have h1 : w * (bindRaw rest k).2 * weightSum (k a).support =
        w * (weightSum (k a).support * (bindRaw rest k).2) := by
      rw [Nat.mul_assoc, Nat.mul_comm (bindRaw rest k).2, ← Nat.mul_assoc]
    have h2 : weightSum (k a).support * (weightSum rest * (bindRaw rest k).2) =
        weightSum rest * (weightSum (k a).support * (bindRaw rest k).2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (weightSum (k a).support), Nat.mul_assoc]
    rw [h1, h2]

def bind {α β : Type} (d : FinDist α) (k : α → FinDist β) : FinDist β where
  support := (bindRaw d.support k).1
  total_pos := by rw [bindRaw_weightSum]; exact Nat.mul_pos d.total_pos (bindRaw_den_pos d.support k)

def uniform {α : Type} (xs : List α) (hne : xs ≠ []) : FinDist α where
  support := xs.map (fun x => (x, 1))
  total_pos := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp [weightSum]; omega

theorem uniform_weightSum {α : Type} (xs : List α) :
    weightSum (xs.map (fun x => (x, 1))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [weightSum, ih]; omega

theorem uniform_eventMass {α : Type} (p : α → Bool) (xs : List α) :
    eventMass p (xs.map (fun x => (x, 1))) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, eventMass, List.filter, ih]
    cases p x <;> simp <;> omega

/-- Conditional / split union bound on `FinDist.bind`:
    if `bad : α → Bool` holds with probability `≤ ε₁` on `d`, and for every `a` with `bad a = false`
    the continuation `k a` triggers `p` with probability `≤ ⟨num₂, den, hDen⟩`, where `ε₁ = ⟨num₁, den, hDen⟩`,
    then `(d.bind k).probEvent p ≤ ⟨num₁ + num₂, den, hDen⟩`. -/
theorem bind_split_bad_le {α β : Type} (d : FinDist α) (k : α → FinDist β)
    (bad : α → Bool) (p : β → Bool)
    {num₁ num₂ den : Nat} (hDen : 0 < den)
    (hBad : RatProb.le (d.probEvent bad) ⟨num₁, den, hDen⟩)
    (hGood : ∀ a : α, bad a = false → RatProb.le ((k a).probEvent p) ⟨num₂, den, hDen⟩) :
    RatProb.le ((d.bind k).probEvent p) ⟨num₁ + num₂, den, hDen⟩ := by
  unfold RatProb.le probEvent bind totalWeight at *
  dsimp only at *
  rw [bindRaw_weightSum]
  have aux : ∀ (xs : List (α × Nat)),
      eventMass p (bindRaw xs k).1 * den ≤
        (eventMass bad xs * den + weightSum xs * num₂) * (bindRaw xs k).2 := by
    intro xs
    induction xs with
    | nil => simp [bindRaw, eventMass, weightSum]
    | cons hd rest ih =>
      rcases hd with ⟨a, w⟩
      simp only [bindRaw, eventMass_append, eventMass_scaleSupport, totalWeight, eventMass, weightSum]
      let Ea := eventMass p (k a).support
      let Ta := weightSum (k a).support
      let Erest := eventMass p (bindRaw rest k).1
      let Drest := (bindRaw rest k).2
      let Brest := eventMass bad rest
      let Wrest := weightSum rest
      cases hba : bad a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hGa := hGood a hba
        rw [Nat.add_mul]
        have t1 : w * Drest * Ea * den ≤ w * Drest * (num₂ * Ta) := by
          rw [Nat.mul_assoc (w * Drest) Ea den]
          exact Nat.mul_le_mul_left (w * Drest) hGa
        have t2 : Ta * Erest * den ≤ Ta * ((Brest * den + Wrest * num₂) * Drest) := by
          rw [Nat.mul_assoc Ta Erest den]
          exact Nat.mul_le_mul_left Ta ih
        have hSum := Nat.add_le_add t1 t2
        have hRhs : w * Drest * (num₂ * Ta) + Ta * ((Brest * den + Wrest * num₂) * Drest) =
            (Brest * den + (w + Wrest) * num₂) * (Ta * Drest) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have e1 : w * Drest * (num₂ * Ta) = w * num₂ * (Ta * Drest) := by
            rw [← Nat.mul_assoc (w * Drest) num₂ Ta, Nat.mul_assoc w Drest num₂,
                Nat.mul_comm Drest num₂, ← Nat.mul_assoc w num₂ Drest,
                Nat.mul_assoc (w * num₂) Drest Ta, Nat.mul_comm Drest Ta]
          have e2 : Ta * (Brest * den * Drest) = Brest * den * (Ta * Drest) := by
            rw [← Nat.mul_assoc, Nat.mul_comm Ta (Brest * den), Nat.mul_assoc]
          have e3 : Ta * (Wrest * num₂ * Drest) = Wrest * num₂ * (Ta * Drest) := by
            rw [← Nat.mul_assoc, Nat.mul_comm Ta (Wrest * num₂), Nat.mul_assoc]
          rw [e1, e2, e3]
          omega
        exact hRhs ▸ hSum
      · simp only [↓reduceIte]
        rw [Nat.add_mul]
        have t1 : w * Drest * Ea * den ≤ w * Drest * Ta * den :=
          Nat.mul_le_mul_right den (Nat.mul_le_mul_left (w * Drest) (eventMass_le_weightSum p (k a).support))
        have t2 : Ta * Erest * den ≤ Ta * ((Brest * den + Wrest * num₂) * Drest) := by
          rw [Nat.mul_assoc Ta Erest den]
          exact Nat.mul_le_mul_left Ta ih
        have hSum := Nat.add_le_add t1 t2
        have hRhs : w * Drest * Ta * den + Ta * ((Brest * den + Wrest * num₂) * Drest) ≤
            ((w + Brest) * den + (w + Wrest) * num₂) * (Ta * Drest) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have e1 : w * Drest * Ta * den = w * den * (Ta * Drest) := by
            rw [Nat.mul_assoc w Drest Ta, Nat.mul_comm Drest Ta,
                Nat.mul_assoc w (Ta * Drest) den, Nat.mul_comm (Ta * Drest) den, ← Nat.mul_assoc]
          have e2 : Ta * (Brest * den * Drest) = Brest * den * (Ta * Drest) := by
            rw [← Nat.mul_assoc, Nat.mul_comm Ta (Brest * den), Nat.mul_assoc]
          have e3 : Ta * (Wrest * num₂ * Drest) = Wrest * num₂ * (Ta * Drest) := by
            rw [← Nat.mul_assoc, Nat.mul_comm Ta (Wrest * num₂), Nat.mul_assoc]
          rw [e1, e2, e3]
          omega
        exact Nat.le_trans hSum hRhs
  have hMain := aux d.support
  have hBound1 : eventMass bad d.support * den + weightSum d.support * num₂ ≤
      (num₁ + num₂) * weightSum d.support := by
    rw [Nat.add_mul, Nat.mul_comm (weightSum d.support) num₂]
    exact Nat.add_le_add_right hBad _
  calc eventMass p (bindRaw d.support k).1 * den
    _ ≤ (eventMass bad d.support * den + weightSum d.support * num₂) * (bindRaw d.support k).2 := hMain
    _ ≤ ((num₁ + num₂) * weightSum d.support) * (bindRaw d.support k).2 :=
      Nat.mul_le_mul_right _ hBound1
    _ = (num₁ + num₂) * (weightSum d.support * (bindRaw d.support k).2) := Nat.mul_assoc _ _ _

end FinDist

def finRangeList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    ⟨0, Nat.zero_lt_succ n⟩ ::
      (finRangeList n).map (fun i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem finRangeList_length : ∀ n : Nat, (finRangeList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finRangeList, finRangeList_length n]

theorem finRangeList_ne_nil {n : Nat} (h : 0 < n) : finRangeList n ≠ [] := by
  intro he
  have hl := finRangeList_length n
  rw [he] at hl
  simp at hl
  omega

theorem finRangeList_nodup : ∀ n : Nat, (finRangeList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [finRangeList]
    have hTail : ((finRangeList n).map (fun i => (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)))).Nodup :=
      List.Pairwise.map _
        (fun a b hab hEq => hab (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))))
        (finRangeList_nodup n)
    refine List.nodup_cons.mpr ⟨?_, hTail⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨j, _, hEq⟩
    exact Nat.succ_ne_zero j.1 (congrArg Fin.val hEq)

/-! ## 2. `OracleComp` with `QueryLog`, `QueryBounded`, and Slice Reprogramming (`pinOracle`) -/

inductive OracleComp (Dom Cod α : Type) : Type where
  | pure (ret : α)
  | query (q : Dom) (next : Cod → OracleComp Dom Cod α)

def OracleComp.bind {Dom Cod α β : Type} :
    OracleComp Dom Cod α → (α → OracleComp Dom Cod β) → OracleComp Dom Cod β
  | .pure a, k => k a
  | .query q next, k => .query q (fun y => OracleComp.bind (next y) k)

def evalOracleComp {Dom Cod α : Type} (H : Dom → Cod) : OracleComp Dom Cod α → α
  | .pure ret => ret
  | .query q next => evalOracleComp H (next (H q))

def queryLog {Dom Cod α : Type} (H : Dom → Cod) : OracleComp Dom Cod α → List Dom
  | .pure _ => []
  | .query q next => q :: queryLog H (next (H q))

def QueryBounded {Dom Cod α : Type} : Nat → OracleComp Dom Cod α → Prop
  | _, .pure _ => True
  | 0, .query _ _ => False
  | Q + 1, .query _ next => ∀ y : Cod, QueryBounded Q (next y)

theorem queryLog_length_le {Dom Cod α : Type} (H : Dom → Cod) :
    ∀ {Q : Nat} {prog : OracleComp Dom Cod α}, QueryBounded Q prog → (queryLog H prog).length ≤ Q
  | _, .pure _, _ => Nat.zero_le _
  | 0, .query _ _, h => False.elim h
  | Q + 1, .query q next, h => by
    simp only [queryLog, List.length_cons]
    have ih := queryLog_length_le H (h (H q))
    omega

def pinOracle {Dom Cod : Type} [DecidableEq Dom] (H : Dom → Cod) (x₀ : Dom) (v : Cod) : Dom → Cod :=
  fun x => if x = x₀ then v else H x

theorem evalOracleComp_pin_untouched {Dom Cod α : Type} [DecidableEq Dom]
    (H : Dom → Cod) (x₀ : Dom) (v : Cod) :
    ∀ (prog : OracleComp Dom Cod α), x₀ ∉ queryLog H prog →
      evalOracleComp (pinOracle H x₀ v) prog = evalOracleComp H prog ∧
      queryLog (pinOracle H x₀ v) prog = queryLog H prog
  | .pure _, _ => ⟨rfl, rfl⟩
  | .query q next, hNotMem => by
    simp only [queryLog, List.mem_cons, not_or] at hNotMem
    have hqNe : q ≠ x₀ := fun hEq => hNotMem.1 hEq.symm
    have hPinQ : pinOracle H x₀ v q = H q := by simp [pinOracle, hqNe]
    simp only [evalOracleComp, queryLog, hPinQ]
    obtain ⟨hEval, hLog⟩ := evalOracleComp_pin_untouched H x₀ v (next (H q)) hNotMem.2
    exact ⟨hEval, congrArg (q :: ·) hLog⟩

/-! ## 3. Lazily-Sampled Classical Random Oracle (`runOracleCompRO`) & Generic Step-Hit Accumulator -/

abbrev ROLog (Dom Cod : Type) := List (Dom × Cod)

def roLookup {Dom Cod : Type} [DecidableEq Dom] (x : Dom) : ROLog Dom Cod → Option Cod
  | [] => none
  | (k, v) :: rest => if k == x then some v else roLookup x rest

def runOracleCompRO {Dom Cod α : Type} [DecidableEq Dom]
    (cod : List Cod) (hne : cod ≠ []) :
    ∀ {Q : Nat} (prog : OracleComp Dom Cod α), QueryBounded Q prog → ROLog Dom Cod →
      FinDist (α × ROLog Dom Cod)
  | _, .pure ret, _, log => FinDist.pure (ret, log)
  | 0, .query _ _, hB, _ => False.elim hB
  | _ + 1, .query q next, hB, log =>
    match roLookup q log with
    | some y => runOracleCompRO cod hne (next y) (hB y) log
    | none =>
      (FinDist.uniform cod hne).bind fun y =>
        runOracleCompRO cod hne (next y) (hB y) ((q, y) :: log)

theorem runOracleCompRO_q_irrel {Dom Cod α : Type} [DecidableEq Dom]
    (cod : List Cod) (hne : cod ≠ []) :
    ∀ {Q₁ Q₂ : Nat} (prog : OracleComp Dom Cod α)
      (hB₁ : QueryBounded Q₁ prog) (hB₂ : QueryBounded Q₂ prog) (log : ROLog Dom Cod),
      runOracleCompRO cod hne prog hB₁ log = runOracleCompRO cod hne prog hB₂ log
  | _, _, .pure _, _, _, _ => by simp [runOracleCompRO]
  | 0, _, .query _ _, hB₁, _, _ => False.elim hB₁
  | _, 0, .query _ _, _, hB₂, _ => False.elim hB₂
  | _ + 1, _ + 1, .query q next, hB₁, hB₂, log => by
    rw [runOracleCompRO, runOracleCompRO]
    cases roLookup q log with
    | some y => exact runOracleCompRO_q_irrel cod hne (next y) (hB₁ y) (hB₂ y) log
    | none =>
      dsimp only
      congr 1; funext y
      exact runOracleCompRO_q_irrel cod hne (next y) (hB₁ y) (hB₂ y) ((q, y) :: log)

def hasLogCollision {Dom Cod : Type} [DecidableEq Dom] [DecidableEq Cod] : ROLog Dom Cod → Bool
  | [] => false
  | (x, y) :: rest => rest.any (fun (x', y') => (x != x') && (y == y')) || hasLogCollision rest

theorem filter_mem_length_le_of_nodup {Cod : Type} [DecidableEq Cod]
    {dom : List Cod} (hNodup : dom.Nodup) (ys : List Cod) :
    (dom.filter (fun y => ys.any (· == y))).length ≤ ys.length := by
  induction ys with
  | nil => simp
  | cons y₀ rest ih =>
    have hCnt : ∀ (xs : List Cod), xs.Nodup → (xs.filter (· == y₀)).length ≤ 1 := by
      intro xs
      induction xs with
      | nil => intros; exact Nat.zero_le 1
      | cons x xs ihX =>
        intro hNd
        rcases List.nodup_cons.mp hNd with ⟨hNot, hNdR⟩
        simp only [List.filter]
        by_cases hxy : x = y₀
        · subst hxy
          have hZ : (xs.filter (· == x)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz
            simp only [beq_iff_eq]
            exact fun hzx => hNot (hzx ▸ hz)
          simp [hZ]
        · simp [beq_eq_false_iff_ne.mpr hxy, ihX hNdR]
    have hSub : ∀ (xs : List Cod),
        (xs.filter (fun y => (y₀ == y) || rest.any (· == y))).length ≤
          (xs.filter (· == y₀)).length + (xs.filter (fun y => rest.any (· == y))).length := by
      intro xs
      induction xs with
      | nil => exact Nat.zero_le 0
      | cons x xs ihS =>
        by_cases hx : x = y₀
        · subst hx
          have hSelf : (x == x) = true := beq_self_eq_true x
          cases hAny : rest.any (· == x) <;>
            simp only [List.filter, hSelf, hAny, Bool.true_or, List.length_cons] <;> omega
        · have h1 : (y₀ == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
          have h2 : (x == y₀) = false := beq_eq_false_iff_ne.mpr hx
          cases hAny : rest.any (· == x) <;>
            simp only [List.filter, h1, h2, hAny, Bool.false_or, List.length_cons] <;> omega
    have := hSub dom
    have := hCnt dom hNodup
    simp only [List.any_cons, List.length_cons]
    omega

theorem filter_or_le {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter (fun x => p x || q x)).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter]
    cases p x <;> cases q x <;> simp at ih ⊢ <;> omega

theorem filter_imp_le {α : Type} {p q : α → Bool} (xs : List α)
    (hImp : ∀ x, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · rw [hImp x hp]
      simp only [List.length_cons]
      omega

/-- Generic step-wise bad-event accumulator over `runOracleCompRO`:
    if every fresh query `q` from `bad log = false` triggers `bad ((q, y) :: log) = true`
    for at most `2 * c * L + b` values of `y ∈ cod`, then after `Q` queries from `log` (`log.length ≤ L`),
    `Pr[bad finalLog] ≤ (2 * c * Q * L + c * Q * (Q - 1) + Q * b) / |cod|`. -/
theorem runOracleCompRO_bad_bound {Dom Cod α : Type} [DecidableEq Dom]
    (cod : List Cod) (hne : cod ≠ [])
    (bad : ROLog Dom Cod → Bool)
    (c b : Nat)
    (hStepHits : ∀ (q : Dom) (log : ROLog Dom Cod) (L : Nat),
      bad log = false → roLookup q log = none → log.length ≤ L →
      (cod.filter (fun y => bad ((q, y) :: log))).length ≤ 2 * c * L + b) :
    ∀ {Q : Nat} (prog : OracleComp Dom Cod α) (hB : QueryBounded Q prog)
      (log : ROLog Dom Cod) (L : Nat),
      log.length ≤ L →
      RatProb.le
        ((runOracleCompRO cod hne prog hB log).probEvent (fun (_, lf) => bad lf))
        (if bad log then RatProb.one
         else ⟨2 * c * Q * L + c * Q * (Q - 1) + Q * b,
               cod.length,
               by cases cod with | nil => exact False.elim (hne rfl) | cons _ _ => simp⟩)
  | _, .pure _, _, log, _, _ => by
    simp only [runOracleCompRO, FinDist.pure, FinDist.probEvent, FinDist.totalWeight,
      eventMass, weightSum, Nat.add_zero]
    cases bad log <;> simp [RatProb.le, RatProb.one]
  | 0, .query _ _, hB, _, _, _ => False.elim hB
  | Q + 1, .query q next, hB, log, L, hLen => by
    have hStepArith : 2 * c * L + b + (2 * c * Q * (L + 1) + c * Q * (Q - 1) + Q * b) =
        2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b := by
      have hQ : 2 * Q + Q * (Q - 1) = (Q + 1) * Q := by
        cases Q with
        | zero => rfl
        | succ m => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]; omega
      have e1 : 2 * c * Q * (L + 1) = 2 * c * Q * L + c * (2 * Q) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 c Q, Nat.mul_comm 2 (c * Q),
            Nat.mul_assoc c Q 2, Nat.mul_comm Q 2]
      have e2 : 2 * c * L + 2 * c * Q * L = 2 * c * (Q + 1) * L := by
        rw [Nat.mul_add (2 * c) Q 1, Nat.mul_one, Nat.add_mul, Nat.add_comm (2 * c * Q * L)]
      have e3 : c * (2 * Q) + c * Q * (Q - 1) = c * (Q + 1) * Q := by
        rw [Nat.mul_assoc c Q (Q - 1), ← Nat.mul_add c (2 * Q), hQ, ← Nat.mul_assoc]
      have e4 : b + Q * b = (Q + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    by_cases hBad0 : bad log = true
    · simp only [hBad0, ↓reduceIte]
      unfold RatProb.le FinDist.probEvent RatProb.one
      dsimp [FinDist.totalWeight]
      simpa using FinDist.eventMass_le_weightSum _ _
    · have hBadF : bad log = false := Bool.eq_false_iff.mpr hBad0
      simp only [hBad0, Bool.false_eq_true, ↓reduceIte, runOracleCompRO]
      cases hLook : roLookup q log with
      | some y =>
        simp only []
        have ih := runOracleCompRO_bad_bound cod hne bad c b hStepHits (next y) (hB y) log L hLen
        simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at ih
        have hMono : 2 * c * Q * L + c * Q * (Q - 1) + Q * b ≤
            2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b := by
          rw [← hStepArith]
          have : 2 * c * Q * L ≤ 2 * c * Q * (L + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        exact RatProb.le_trans ih (Nat.mul_le_mul_right cod.length hMono)
      | none =>
        simp only []
        let M := cod.length
        let remNum := 2 * c * Q * (L + 1) + c * Q * (Q - 1) + Q * b
        have hHits := hStepHits q log L hBadF hLook hLen
        let fK : Cod → FinDist (α × ROLog Dom Cod) :=
          fun y => runOracleCompRO cod hne (next y) (hB y) ((q, y) :: log)
        unfold RatProb.le FinDist.probEvent FinDist.bind FinDist.uniform FinDist.totalWeight
        dsimp only
        rw [FinDist.bindRaw_weightSum, FinDist.uniform_weightSum]
        have auxU : ∀ (ys : List Cod),
            eventMass (fun (_, lf) => bad lf) (FinDist.bindRaw (ys.map (fun y => (y, 1))) fK).1 * M ≤
              ((ys.filter (fun y => bad ((q, y) :: log))).length * M + ys.length * remNum) *
                (FinDist.bindRaw (ys.map (fun y => (y, 1))) fK).2 := by
          intro ys
          induction ys with
          | nil => simp [FinDist.bindRaw, eventMass]
          | cons y ys ihY =>
            have hBr := runOracleCompRO_bad_bound cod hne bad c b hStepHits
              (next y) (hB y) ((q, y) :: log) (L + 1) (by simp; omega)
            simp only [List.map_cons, FinDist.bindRaw, Nat.one_mul, FinDist.eventMass_append,
              FinDist.eventMass_scaleSupport, FinDist.totalWeight, List.length_cons, List.filter]
            let dy := fK y
            let Ey := eventMass (fun (_, lf) => bad lf) dy.support
            let Ty := weightSum dy.support
            let B := eventMass (fun (_, lf) => bad lf) (FinDist.bindRaw (ys.map (fun z => (z, 1))) fK).1
            let D := (FinDist.bindRaw (ys.map (fun z => (z, 1))) fK).2
            let cy := (ys.filter (fun z => bad ((q, z) :: log))).length
            cases hBy : bad ((q, y) :: log)
            · simp only [hBy, Bool.false_eq_true, ↓reduceIte] at hBr
              unfold RatProb.le FinDist.probEvent FinDist.totalWeight at hBr
              dsimp only at hBr
              have hStep : (D * Ey + Ty * B) * M ≤ D * (remNum * Ty) + Ty * ((cy * M + ys.length * remNum) * D) := by
                rw [Nat.add_mul]
                apply Nat.add_le_add
                · rw [Nat.mul_assoc D Ey M]
                  exact Nat.mul_le_mul_left D hBr
                · rw [Nat.mul_assoc Ty B M]
                  exact Nat.mul_le_mul_left Ty ihY
              have hId : D * (remNum * Ty) + Ty * ((cy * M + ys.length * remNum) * D) =
                  (cy * M + (ys.length + 1) * remNum) * (Ty * D) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
                have e1 : D * (remNum * Ty) = remNum * (Ty * D) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm D remNum, Nat.mul_assoc, Nat.mul_comm D Ty]
                have e2 : Ty * (cy * M * D) = cy * M * (Ty * D) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm Ty (cy * M), Nat.mul_assoc]
                have e3 : Ty * (ys.length * remNum * D) = ys.length * remNum * (Ty * D) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm Ty (ys.length * remNum), Nat.mul_assoc]
                rw [e1, e2, e3]
                omega
              exact hId ▸ hStep
            · simp only [List.length_cons]
              have hStep : (D * Ey + Ty * B) * M ≤ D * Ty * M + Ty * ((cy * M + ys.length * remNum) * D) := by
                rw [Nat.add_mul]
                apply Nat.add_le_add
                · exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left D (FinDist.eventMass_le_weightSum _ _))
                · rw [Nat.mul_assoc Ty B M]
                  exact Nat.mul_le_mul_left Ty ihY
              have hLeR : D * Ty * M + Ty * ((cy * M + ys.length * remNum) * D) ≤
                  ((cy + 1) * M + (ys.length + 1) * remNum) * (Ty * D) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
                have e1 : D * Ty * M = M * (Ty * D) := by
                  rw [Nat.mul_comm D Ty, Nat.mul_comm (Ty * D) M]
                have e2 : Ty * (cy * M * D) = cy * M * (Ty * D) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm Ty (cy * M), Nat.mul_assoc]
                have e3 : Ty * (ys.length * remNum * D) = ys.length * remNum * (Ty * D) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm Ty (ys.length * remNum), Nat.mul_assoc]
                rw [e1, e2, e3]
                omega
              exact Nat.le_trans hStep hLeR
        have hDom := auxU cod
        let Ddom := (FinDist.bindRaw (cod.map (fun y => (y, 1))) fK).2
        have hNum : (cod.filter (fun y => bad ((q, y) :: log))).length * M + M * remNum ≤
            (2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b) * M := by
          have h1 : (cod.filter (fun y => bad ((q, y) :: log))).length * M + M * remNum ≤
              (2 * c * L + b + remNum) * M := by
            rw [Nat.add_mul, Nat.mul_comm M remNum]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right M hHits) (remNum * M)
          rwa [hStepArith] at h1
        calc eventMass (fun (_, lf) => bad lf) (FinDist.bindRaw (cod.map (fun y => (y, 1))) fK).1 * M
          _ ≤ ((cod.filter (fun y => bad ((q, y) :: log))).length * M + M * remNum) * Ddom := hDom
          _ ≤ ((2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b) * M) * Ddom :=
            Nat.mul_le_mul_right Ddom hNum
          _ = (2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b) * (M * Ddom) := Nat.mul_assoc _ _ _

/-- Birthday bound: a `Q`-query `OracleComp` against the lazily-sampled classical oracle with
    range `Fin C` produces two distinct queries with equal answers with probability at most
    `Q(Q-1)/C`. -/
theorem oracleCompRO_collision_ratProb {Dom α : Type} [DecidableEq Dom]
    (C : Nat) (hCPos : 0 < C) {Q : Nat}
    (prog : OracleComp Dom (Fin C) α) (hB : QueryBounded Q prog) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil hCPos) prog hB []).probEvent
        (fun (_, lf) => hasLogCollision lf))
      ⟨Q * (Q - 1), C, hCPos⟩ := by
  have hGen := runOracleCompRO_bad_bound (finRangeList C) (finRangeList_ne_nil hCPos)
    hasLogCollision 1 0
    (fun q log L hBadF _ hLen => by
      have hImp : ∀ y : Fin C,
          hasLogCollision ((q, y) :: log) = true → (log.map Prod.snd).any (· == y) = true := by
        intro y hy
        simp only [hasLogCollision, hBadF, Bool.or_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
        rcases hy with ⟨⟨x', y'⟩, hMem, _, rfl⟩
        exact List.any_eq_true.mpr ⟨y, List.mem_map.mpr ⟨(x', y), hMem, rfl⟩, beq_self_eq_true y⟩
      have h1 := filter_imp_le (finRangeList C) hImp
      have h2 := filter_mem_length_le_of_nodup (finRangeList_nodup C) (log.map Prod.snd)
      simp only [List.length_map] at h2
      omega)
    prog hB [] 0 (Nat.le_refl 0)
  simpa [hasLogCollision, finRangeList_length] using hGen

/-! ## 4. `Type`-Valued Straight-Line `QueryLog` Extractor (`extractFromLog`) -/

/-- Domain-separated input alphabet of the classical random oracle: commitment hashes and
    Fiat–Shamir challenge derivations. -/
inductive FsDomain (Stmt OpenInput Msg : Type) (numRounds : Nat) : Type where
  | commit (inp : OpenInput)
  | challenge (stmt : Stmt) (anchor : Nat) (round : Fin numRounds)
      (pref : List (Msg × Nat)) (msg : Msg)
  deriving DecidableEq, Repr

/-- Non-interactive Fiat–Shamir proof carrying commitment anchor, opening preimage, and round messages. -/
structure FsProof (OpenInput Msg : Type) (C : Nat) where
  anchor : Fin C
  openInput : OpenInput
  messages : List Msg
  deriving DecidableEq, Repr

/-- A hash-free round-by-round IOP specification, compiled by Fiat–Shamir into a non-interactive
    proof system analysed against a classical random oracle. The proof carries the full opening
    `OpenInput`, hashed once into the anchor. -/
structure FsIopSpec (Stmt OpenInput W Msg : Type) (numRounds C : Nat) where
  hCPos : 0 < C
  decodeWitness : OpenInput → W
  validWitness : Stmt → W → Bool
  verifyIop : Stmt → OpenInput → List (Msg × Nat) → Bool
  liveState : Stmt → W → List (Msg × Nat) → Bool
  badCardMax : Nat
  doomed_if_invalid :
    ∀ (stmt : Stmt) (w : W), validWitness stmt w = false → liveState stmt w [] = false
  accept_implies_live :
    ∀ (stmt : Stmt) (inp : OpenInput) (tr : List (Msg × Nat)),
      tr.length = numRounds → verifyIop stmt inp tr = true →
      liveState stmt (decodeWitness inp) tr = true
  flip_count_le :
    ∀ (stmt : Stmt) (w : W) (_r : Fin numRounds) (pref : List (Msg × Nat)) (m : Msg),
      ((finRangeList C).filter fun ch =>
        !liveState stmt w pref && liveState stmt w (pref ++ [(m, ch.1)])).length ≤ badCardMax

namespace FsIopSpec

def isBadChallenge {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (w : W) (_r : Fin numRounds) (pref : List (Msg × Nat))
    (m : Msg) (ch : Fin C) : Bool :=
  !spec.liveState stmt w pref && spec.liveState stmt w (pref ++ [(m, ch.1)])

end FsIopSpec

/-- Deterministic Fiat–Shamir transcript builder against concrete oracle `H`. -/
def buildFsTranscript {Stmt OpenInput Msg : Type} {numRounds C : Nat}
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (anchor : Nat) :
    (cur : Nat) → List (Msg × Nat) → List Msg → Option (List (Msg × Nat))
  | _, pref, [] => some pref
  | cur, pref, m :: ms =>
    if hLt : cur < numRounds then
      let ch := H (.challenge stmt anchor ⟨cur, hLt⟩ pref m)
      buildFsTranscript H stmt anchor (cur + 1) (pref ++ [(m, ch.1)]) ms
    else
      none

private theorem buildFsTranscript_length {Stmt OpenInput Msg : Type} {numRounds C : Nat}
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (anchor : Nat) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg) (tr : List (Msg × Nat)),
      buildFsTranscript H stmt anchor cur pref ms = some tr →
      tr.length = pref.length + ms.length
  | _, pref, [], tr, h => by
    simp only [buildFsTranscript, Option.some.injEq] at h
    subst h; simp
  | cur, pref, m :: ms, tr, h => by
    simp only [buildFsTranscript] at h
    by_cases hLt : cur < numRounds
    · simp only [hLt, ↓reduceDIte] at h
      have ih := buildFsTranscript_length H stmt anchor (cur + 1)
        (pref ++ [(m, (H (.challenge stmt anchor ⟨cur, hLt⟩ pref m)).1)]) ms tr h
      simp at ih ⊢
      omega
    · simp [hLt] at h

/-- Deterministic non-interactive Fiat–Shamir verifier against `H`. -/
def verifyFs {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C) : Bool :=
  decide (H (.commit π.openInput) = π.anchor) &&
  decide (π.messages.length = numRounds) &&
  match buildFsTranscript H stmt π.anchor.1 0 [] π.messages with
  | some tr => spec.verifyIop stmt π.openInput tr
  | none => false

/-- Computable search for a concrete collision `(x₁, x₂)` inside `log : List Dom`. -/
def findLogCollisionPair {Dom Cod : Type} [DecidableEq Dom] [DecidableEq Cod]
    (H : Dom → Cod) :
    (log : List Dom) →
    Option { p : Dom × Dom // p.1 ∈ log ∧ p.2 ∈ log ∧ p.1 ≠ p.2 ∧ H p.1 = H p.2 }
  | [] => none
  | x :: rest =>
    let rec findPartner : (ys : List Dom) →
        Option { y : Dom // y ∈ ys ∧ x ≠ y ∧ H x = H y }
      | [] => none
      | y :: ys =>
        if hne : x ≠ y then
          if heq : H x = H y then
            some ⟨y, List.mem_cons_self, hne, heq⟩
          else
            match findPartner ys with
            | some ⟨z, hz, hne', heq'⟩ => some ⟨z, List.mem_cons_of_mem y hz, hne', heq'⟩
            | none => none
        else
          match findPartner ys with
          | some ⟨z, hz, hne', heq'⟩ => some ⟨z, List.mem_cons_of_mem y hz, hne', heq'⟩
          | none => none
    match findPartner rest with
    | some ⟨y, hy, hne, heq⟩ =>
      some ⟨(x, y), List.mem_cons_self, List.mem_cons_of_mem x hy, hne, heq⟩
    | none =>
      match findLogCollisionPair H rest with
      | some ⟨p, h1, h2, hne, heq⟩ =>
        some ⟨p, List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2, hne, heq⟩
      | none => none

/-- **Constructive `Type`-Valued Straight-Line Extraction Outcome (`ExtractionOutcome`)**:
    Every accepting execution of `verifyFs` deterministically yields either a valid witness `w`
    or one of the three concrete cryptographic bad events on `log`—all in `Type`. -/
inductive ExtractionOutcome {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt)
    (log : List (FsDomain Stmt OpenInput Msg numRounds)) : Type where
  | validWitness (w : W) (hValid : spec.validWitness stmt w = true)
  | concreteLogCollision
      (x₁ x₂ : FsDomain Stmt OpenInput Msg numRounds)
      (h₁ : x₁ ∈ log) (h₂ : x₂ ∈ log) (hne : x₁ ≠ x₂) (heq : H x₁ = H x₂)
  | unqueriedGuess
      (q : FsDomain Stmt OpenInput Msg numRounds) (target : Fin C)
      (hFresh : q ∉ log) (hHit : H q = target)
  | rbrBadStep
      (r : Fin numRounds) (pref : List (Msg × Nat)) (m : Msg) (ch : Fin C)
      (anchor : Nat) (w : W)
      (hInLog : FsDomain.challenge stmt anchor r pref m ∈ log)
      (hHit : H (.challenge stmt anchor r pref m) = ch)
      (hBad : spec.isBadChallenge stmt w r pref m ch = true)

private def extractRoundFlip {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (anchor : Nat) (w : W)
    (log : List (FsDomain Stmt OpenInput Msg numRounds)) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg) (finalTr : List (Msg × Nat)),
      buildFsTranscript H stmt anchor cur pref ms = some finalTr →
      spec.liveState stmt w pref = false →
      spec.liveState stmt w finalTr = true →
      ExtractionOutcome spec H stmt log
  | _, pref, [], finalTr, hBuild, hPrefFalse, hFinalTrue =>
    False.elim (by
      simp only [buildFsTranscript, Option.some.injEq] at hBuild
      subst hBuild
      rw [hPrefFalse] at hFinalTrue
      cases hFinalTrue)
  | cur, pref, m :: ms, finalTr, hBuild, hPrefFalse, hFinalTrue =>
    if hLt : cur < numRounds then
      let r : Fin numRounds := ⟨cur, hLt⟩
      let q : FsDomain Stmt OpenInput Msg numRounds := .challenge stmt anchor r pref m
      let ch : Fin C := H q
      if hInLog : q ∈ log then
        let nextPref := pref ++ [(m, ch.1)]
        if hNextLive : spec.liveState stmt w nextPref = true then
          .rbrBadStep r pref m ch anchor w hInLog rfl (by
            dsimp only [nextPref] at hNextLive
            simp [FsIopSpec.isBadChallenge, hPrefFalse, hNextLive])
        else
          have hNextFalse : spec.liveState stmt w nextPref = false :=
            Bool.eq_false_iff.mpr hNextLive
          have hBuildStep : buildFsTranscript H stmt anchor (cur + 1) nextPref ms = some finalTr := by
            simpa only [buildFsTranscript, hLt, ↓reduceDIte] using hBuild
          extractRoundFlip spec H stmt anchor w log (cur + 1) nextPref ms finalTr
            hBuildStep hNextFalse hFinalTrue
      else
        .unqueriedGuess q ch hInLog rfl
    else
      False.elim (by simp [buildFsTranscript, hLt] at hBuild)

/-- **Computable, Deterministic `Type`-Valued Straight-Line Extractor (`extractFromLog`)**:
    Given ANY deterministic oracle `H`, query log `log`, and proof `π` passing `verifyFs`,
    `extractFromLog` deterministically computes a typed `ExtractionOutcome` without rewinding. -/
def extractFromLog {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C)
    (log : List (FsDomain Stmt OpenInput Msg numRounds))
    (hAccept : verifyFs spec H stmt π = true) :
    ExtractionOutcome spec H stmt log :=
  match findLogCollisionPair H log with
  | some ⟨(x₁, x₂), h₁, h₂, hne, heq⟩ =>
    .concreteLogCollision x₁ x₂ h₁ h₂ hne heq
  | none =>
    have hUnpack : (H (.commit π.openInput) = π.anchor ∧ π.messages.length = numRounds) ∧
        (match buildFsTranscript H stmt π.anchor.1 0 [] π.messages with
         | some tr => spec.verifyIop stmt π.openInput tr
         | none => false) = true := by
      simpa only [verifyFs, Bool.and_eq_true, decide_eq_true_eq] using hAccept
    if hCommitInLog : FsDomain.commit π.openInput ∈ log then
      let w := spec.decodeWitness π.openInput
      if hValid : spec.validWitness stmt w = true then
        .validWitness w hValid
      else
        have hDoomed0 : spec.liveState stmt w [] = false :=
          spec.doomed_if_invalid stmt w (Bool.eq_false_iff.mpr hValid)
        match hTr : buildFsTranscript H stmt π.anchor.1 0 [] π.messages with
        | none =>
          False.elim (by
            have hMatch := hUnpack.2
            rw [hTr] at hMatch
            cases hMatch)
        | some tr =>
          have hVerTr : spec.verifyIop stmt π.openInput tr = true := by
            have hMatch := hUnpack.2
            rwa [hTr] at hMatch
          have hTrLen : tr.length = numRounds := by
            have hl := buildFsTranscript_length H stmt π.anchor.1 0 [] π.messages tr hTr
            simp [hUnpack.1.2] at hl
            exact hl
          have hLiveEnd : spec.liveState stmt w tr = true :=
            spec.accept_implies_live stmt π.openInput tr hTrLen hVerTr
          extractRoundFlip spec H stmt π.anchor.1 w log 0 [] π.messages tr
            hTr hDoomed0 hLiveEnd
    else
      .unqueriedGuess (.commit π.openInput) π.anchor hCommitInLog hUnpack.1.1

/-- On any false statement (`∀ w, spec.validWitness stmt w = false`), the `.validWitness` branch
    of `ExtractionOutcome` is constructively uninhabited, forcing one of the three concrete bad events. -/
theorem extractFromLog_false_stmt_bad_event {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (hFalse : ∀ w : W, spec.validWitness stmt w = false)
    (π : FsProof OpenInput Msg C)
    (log : List (FsDomain Stmt OpenInput Msg numRounds))
    (hAccept : verifyFs spec H stmt π = true) :
    match extractFromLog spec H stmt π log hAccept with
    | .validWitness _ _ => False
    | .concreteLogCollision x₁ x₂ _ _ _ _ => x₁ ∈ log ∧ x₂ ∈ log ∧ x₁ ≠ x₂ ∧ H x₁ = H x₂
    | .unqueriedGuess q target _ _ => q ∉ log ∧ H q = target
    | .rbrBadStep r pref m ch anchor w _ _ _ =>
        FsDomain.challenge stmt anchor r pref m ∈ log ∧
        H (.challenge stmt anchor r pref m) = ch ∧
        spec.isBadChallenge stmt w r pref m ch = true := by
  cases hOut : extractFromLog spec H stmt π log hAccept with
  | validWitness w hV =>
    rw [hFalse w] at hV
    cases hV
  | concreteLogCollision x₁ x₂ h₁ h₂ hne heq => exact ⟨h₁, h₂, hne, heq⟩
  | unqueriedGuess q target hFresh hHit => exact ⟨hFresh, hHit⟩
  | rbrBadStep r pref m ch anchor w hInLog hHit hBad => exact ⟨hInLog, hHit, hBad⟩

/-! ## 5. Classical-ROM False-Statement Soundness Bound (`straightLine_fs_soundness_ratProb`) -/

/-- Oracle-query representation of `verifyFs` making `1 + numRounds` RO queries. -/
def verifyFsRoundsComp {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (inp : OpenInput) (anchor : Nat) :
    Nat → List (Msg × Nat) → List Msg →
    OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) Bool
  | _, pref, [] => .pure (spec.verifyIop stmt inp pref)
  | cur, pref, m :: ms =>
    if hLt : cur < numRounds then
      .query (.challenge stmt anchor ⟨cur, hLt⟩ pref m) fun ch =>
        verifyFsRoundsComp spec stmt inp anchor (cur + 1) (pref ++ [(m, ch.1)]) ms
    else
      .pure false

def verifyFsComp {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C) :
    OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) Bool :=
  if π.messages.length == numRounds then
    .query (.commit π.openInput) fun cAnchor =>
      if cAnchor == π.anchor then
        verifyFsRoundsComp spec stmt π.openInput π.anchor.1 0 [] π.messages
      else
        .pure false
  else
    .pure false

theorem verifyFsRoundsComp_bounded {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (inp : OpenInput) (anchor : Nat) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg),
      QueryBounded ms.length (verifyFsRoundsComp spec stmt inp anchor cur pref ms)
  | _, _, [] => trivial
  | cur, pref, m :: ms => by
    simp only [verifyFsRoundsComp, List.length_cons]
    by_cases hLt : cur < numRounds
    · simp only [hLt, ↓reduceDIte]
      exact fun ch => verifyFsRoundsComp_bounded spec stmt inp anchor
        (cur + 1) (pref ++ [(m, ch.1)]) ms
    · simp [hLt, QueryBounded]

theorem verifyFsComp_bounded {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C) :
    QueryBounded (numRounds + 1) (verifyFsComp spec stmt π) := by
  unfold verifyFsComp
  by_cases hLen : π.messages.length = numRounds
  · simp only [beq_iff_eq.mpr hLen, ↓reduceIte]
    intro cAnchor
    by_cases hEq : cAnchor = π.anchor
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      simpa only [hLen] using verifyFsRoundsComp_bounded spec stmt π.openInput π.anchor.1 0 [] π.messages
    · simp [beq_eq_false_iff_ne.mpr hEq, QueryBounded]
  · simp only [beq_eq_false_iff_ne.mpr hLen, Bool.false_eq_true, ↓reduceIte, QueryBounded]

theorem evalOracleComp_verifyFsComp_eq {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C) :
    evalOracleComp H (verifyFsComp spec stmt π) = verifyFs spec H stmt π := by
  have aux : ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg),
      evalOracleComp H (verifyFsRoundsComp spec stmt π.openInput π.anchor.1 cur pref ms) =
        match buildFsTranscript H stmt π.anchor.1 cur pref ms with
        | some tr => spec.verifyIop stmt π.openInput tr
        | none => false := by
    intro cur pref ms
    induction ms generalizing cur pref with
    | nil => rfl
    | cons m ms ih =>
      simp only [verifyFsRoundsComp, buildFsTranscript]
      by_cases hLt : cur < numRounds
      · simp [hLt, evalOracleComp, ih]
      · simp [hLt, evalOracleComp]
  unfold verifyFsComp verifyFs
  by_cases hLen : π.messages.length = numRounds
  · simp only [beq_iff_eq.mpr hLen, decide_eq_true hLen, ↓reduceIte, Bool.and_true, evalOracleComp]
    by_cases hAnc : H (.commit π.openInput) = π.anchor
    · simp [beq_iff_eq.mpr hAnc, decide_eq_true hAnc, aux]
    · simp [beq_eq_false_iff_ne.mpr hAnc, decide_eq_false hAnc, evalOracleComp]
  · simp [beq_eq_false_iff_ne.mpr hLen, decide_eq_false hLen, evalOracleComp]

private def findCommitByAnchor {Stmt OpenInput Msg : Type} {numRounds C : Nat}
    (anchor : Nat) : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C) → Option OpenInput
  | [] => none
  | (.commit inp, y) :: rest =>
    if y.1 == anchor then some inp else findCommitByAnchor anchor rest
  | (.challenge _ _ _ _ _, _) :: rest => findCommitByAnchor anchor rest

private def challengeAnchors {Stmt OpenInput Msg : Type} {numRounds C : Nat} :
    ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C) → List Nat
  | [] => []
  | (.commit _, _) :: rest => challengeAnchors rest
  | (.challenge _ anchor _ _ _, _) :: rest => anchor :: challengeAnchors rest

private theorem challengeAnchors_length_le {Stmt OpenInput Msg : Type} {numRounds C : Nat} :
    ∀ (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
      (challengeAnchors log).length ≤ log.length
  | [] => Nat.le_refl 0
  | (.commit _, _) :: rest =>
    Nat.le_trans (challengeAnchors_length_le rest) (Nat.le_succ _)
  | (.challenge _ _ _ _ _, _) :: rest =>
    Nat.succ_le_succ (challengeAnchors_length_le rest)

/-- Bad-log invariant tracking collisions, out-of-order anchor hits, and RBR challenge flips. -/
private def fsBadLog {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) (stmt : Stmt) :
    ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C) → Bool
  | [] => false
  | (q, y) :: rest =>
    let collHead := rest.any (fun (x', y') => (q != x') && (y == y'))
    let orderOrRbrHead :=
      match q with
      | .commit _ => (challengeAnchors rest).any (· == y.1)
      | .challenge s anchor r pref m =>
        (s == stmt) &&
        match findCommitByAnchor anchor rest with
        | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
        | none => false
    collHead || orderOrRbrHead || fsBadLog spec stmt rest

private theorem fsBadLog_step_hits {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) (stmt : Stmt)
    (q : FsDomain Stmt OpenInput Msg numRounds)
    (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)) (L : Nat)
    (hGood : fsBadLog spec stmt log = false)
    (_hFresh : roLookup q log = none)
    (hLen : log.length ≤ L) :
    ((finRangeList C).filter (fun y => fsBadLog spec stmt ((q, y) :: log))).length ≤
      2 * 1 * L + spec.badCardMax := by
  have hNd := finRangeList_nodup C
  have hCollLe : ((finRangeList C).filter (fun y => log.any (fun (x', y') => (q != x') && (y == y')))).length ≤ L := by
    have hImp : ∀ y : Fin C,
        log.any (fun (x', y') => (q != x') && (y == y')) = true →
          (log.map Prod.snd).any (· == y) = true := by
      intro y hy
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
      rcases hy with ⟨⟨x', y'⟩, hMem, _, rfl⟩
      exact List.any_eq_true.mpr ⟨y, List.mem_map.mpr ⟨(x', y), hMem, rfl⟩, beq_self_eq_true y⟩
    have h1 := filter_imp_le (finRangeList C) hImp
    have h2 := filter_mem_length_le_of_nodup hNd (log.map Prod.snd)
    simp only [List.length_map] at h2
    omega
  cases q with
  | commit inp =>
    have hEqPred : (fun y : Fin C => fsBadLog spec stmt ((.commit inp, y) :: log)) =
        (fun y => log.any (fun (x', y') => ((.commit inp : FsDomain Stmt OpenInput Msg numRounds) != x') && (y == y')) ||
          (challengeAnchors log).any (· == y.1)) := by
      funext y
      simp [fsBadLog, hGood]
    rw [hEqPred]
    have hSplit := filter_or_le
      (fun y : Fin C => log.any (fun (x', y') => ((.commit inp : FsDomain Stmt OpenInput Msg numRounds) != x') && (y == y')))
      (fun y : Fin C => (challengeAnchors log).any (· == y.1)) (finRangeList C)
    have hAncLe : ((finRangeList C).filter (fun y : Fin C => (challengeAnchors log).any (· == y.1))).length ≤ L := by
      let finAncs : List (Fin C) := (challengeAnchors log).filterMap
        (fun a => if ha : a < C then some ⟨a, ha⟩ else none)
      have hFinLen : finAncs.length ≤ (challengeAnchors log).length := by
        dsimp [finAncs]
        exact List.length_filterMap_le _ _
      have hImp : ∀ y : Fin C,
          (challengeAnchors log).any (· == y.1) = true → finAncs.any (· == y) = true := by
        intro y hy
        simp only [List.any_eq_true, beq_iff_eq] at hy
        rcases hy with ⟨a, haMem, rfl⟩
        exact List.any_eq_true.mpr ⟨y, List.mem_filterMap.mpr ⟨y.1, haMem, by simp [y.2]⟩, beq_self_eq_true y⟩
      have h1 := filter_imp_le (finRangeList C) hImp
      have h2 := filter_mem_length_le_of_nodup hNd finAncs
      have h3 := challengeAnchors_length_le log
      omega
    omega
  | challenge s anchor r pref m =>
    have hEqPred : (fun y : Fin C => fsBadLog spec stmt ((.challenge s anchor r pref m, y) :: log)) =
        (fun y => log.any (fun (x', y') =>
            ((.challenge s anchor r pref m : FsDomain Stmt OpenInput Msg numRounds) != x') && (y == y')) ||
          ((s == stmt) &&
           match findCommitByAnchor anchor log with
           | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
           | none => false)) := by
      funext y
      simp [fsBadLog, hGood]
    rw [hEqPred]
    have hSplit := filter_or_le
      (fun y : Fin C => log.any (fun (x', y') =>
        ((.challenge s anchor r pref m : FsDomain Stmt OpenInput Msg numRounds) != x') && (y == y')))
      (fun y : Fin C => (s == stmt) &&
        match findCommitByAnchor anchor log with
        | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
        | none => false) (finRangeList C)
    have hRbrLe : ((finRangeList C).filter (fun y : Fin C => (s == stmt) &&
        match findCommitByAnchor anchor log with
        | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
        | none => false)).length ≤ spec.badCardMax := by
      cases findCommitByAnchor anchor log with
      | none =>
        have hZero : (finRangeList C).filter (fun _ : Fin C => (s == stmt) && false) = [] := by
          rw [List.filter_eq_nil_iff]
          intro _ _; simp
        rw [hZero]; exact Nat.zero_le _
      | some inp =>
        by_cases hs : s = stmt
        · subst hs
          simpa [FsIopSpec.isBadChallenge] using
            spec.flip_count_le s (spec.decodeWitness inp) r pref m
        · have hZero : (finRangeList C).filter (fun y : Fin C =>
              (s == stmt) && spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y) = [] := by
            rw [List.filter_eq_nil_iff]
            intro _ _; simp [beq_eq_false_iff_ne.mpr hs]
          rw [hZero]; exact Nat.zero_le _
    omega

private theorem roLookup_commit_implies_findCommit {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    {spec : FsIopSpec Stmt OpenInput W Msg numRounds C} {stmt : Stmt}
    {inp : OpenInput} {anchor : Fin C} :
    ∀ (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
      fsBadLog spec stmt log = false →
      roLookup (.commit inp) log = some anchor →
      findCommitByAnchor anchor.1 log = some inp
  | [], _, hLook => by simp [roLookup] at hLook
  | (q, y) :: rest, hGood, hLook => by
    simp only [fsBadLog, Bool.or_eq_false_iff] at hGood
    obtain ⟨⟨hNoColl, _⟩, hRestGood⟩ := hGood
    cases q with
    | challenge s a r pref m =>
      have hNe : (FsDomain.challenge s a r pref m == FsDomain.commit inp) = false := by simp
      simp only [roLookup, hNe, Bool.false_eq_true, ↓reduceIte] at hLook
      exact roLookup_commit_implies_findCommit rest hRestGood hLook
    | commit inp' =>
      by_cases hEqInp : inp' = inp
      · subst hEqInp
        simp only [roLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLook
        subst hLook
        simp [findCommitByAnchor]
      · have hNeQ : (FsDomain.commit inp' : FsDomain Stmt OpenInput Msg numRounds) ≠ .commit inp :=
          fun h => hEqInp (FsDomain.commit.inj h)
        simp only [roLookup, beq_eq_false_iff_ne.mpr hNeQ, Bool.false_eq_true, ↓reduceIte] at hLook
        by_cases hEqY : y.1 = anchor.1
        · exfalso
          have hYEq : y = anchor := Fin.ext hEqY
          subst hYEq
          have hMemInRest : ∀ (zs : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
              roLookup (.commit inp) zs = some y → (.commit inp, y) ∈ zs := by
            intro zs
            induction zs with
            | nil => intro h; simp [roLookup] at h
            | cons hd tl ihZ =>
              rcases hd with ⟨k, v⟩
              simp only [roLookup]
              by_cases hk : k = .commit inp
              · subst hk
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
                intro hv; subst hv; exact List.mem_cons_self
              · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte]
                exact fun h => List.mem_cons_of_mem _ (ihZ h)
          have hCollTrue : rest.any (fun (x', y') =>
              ((.commit inp' : FsDomain Stmt OpenInput Msg numRounds) != x') && (y == y')) = true :=
            List.any_eq_true.mpr ⟨(.commit inp, y), hMemInRest rest hLook,
              by simp [bne_iff_ne, hNeQ]⟩
          rw [hNoColl] at hCollTrue
          cases hCollTrue
        · simp [findCommitByAnchor, beq_eq_false_iff_ne.mpr hEqY,
            roLookup_commit_implies_findCommit rest hRestGood hLook]

private theorem no_bad_challenge_in_good_log {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    {spec : FsIopSpec Stmt OpenInput W Msg numRounds C} {stmt : Stmt}
    {inp : OpenInput} {anchor : Fin C} {r : Fin numRounds}
    {pref : List (Msg × Nat)} {m : Msg} {ch : Fin C} :
    ∀ (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
      fsBadLog spec stmt log = false →
      roLookup (.commit inp) log = some anchor →
      roLookup (.challenge stmt anchor.1 r pref m) log = some ch →
      spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m ch = false
  | [], _, hC, _ => by simp [roLookup] at hC
  | (q, y) :: rest, hGood, hC, hCh => by
    simp only [fsBadLog, Bool.or_eq_false_iff] at hGood
    obtain ⟨⟨hNoColl, hHeadOk⟩, hRestGood⟩ := hGood
    by_cases hqC : q = .commit inp
    · subst hqC
      simp only [roLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hC
      subst hC
      have hNe : (FsDomain.commit inp == FsDomain.challenge stmt y.1 r pref m) = false := by simp
      simp only [roLookup, hNe, Bool.false_eq_true, ↓reduceIte] at hCh
      exfalso
      have hAncIn : ∀ (zs : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
          roLookup (.challenge stmt y.1 r pref m) zs = some ch → y.1 ∈ challengeAnchors zs := by
        intro zs
        induction zs with
        | nil => intro h; simp [roLookup] at h
        | cons hd tl ihZ =>
          rcases hd with ⟨k, v⟩
          cases k with
          | commit i' =>
            have hne' : (FsDomain.commit i' == FsDomain.challenge stmt y.1 r pref m) = false := by simp
            simp only [roLookup, hne', Bool.false_eq_true, ↓reduceIte, challengeAnchors]
            exact ihZ
          | challenge s' a' r' p' m' =>
            simp only [challengeAnchors, List.mem_cons]
            by_cases hk : FsDomain.challenge s' a' r' p' m' =
                (.challenge stmt y.1 r pref m : FsDomain Stmt OpenInput Msg numRounds)
            · injection hk with _ ha _ _ _
              exact fun _ => .inl ha.symm
            · simp only [roLookup, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte]
              exact fun h => .inr (ihZ h)
      have hAnyTrue : (challengeAnchors rest).any (· == y.1) = true :=
        List.any_eq_true.mpr ⟨y.1, hAncIn rest hCh, beq_self_eq_true y.1⟩
      dsimp only at hHeadOk
      rw [hHeadOk] at hAnyTrue
      cases hAnyTrue
    · simp only [roLookup, beq_eq_false_iff_ne.mpr hqC, Bool.false_eq_true, ↓reduceIte] at hC
      by_cases hqCh : q = .challenge stmt anchor.1 r pref m
      · subst hqCh
        simp only [roLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hCh
        subst hCh
        have hFind := roLookup_commit_implies_findCommit rest hRestGood hC
        simpa [hFind] using hHeadOk
      · simp only [roLookup, beq_eq_false_iff_ne.mpr hqCh, Bool.false_eq_true, ↓reduceIte] at hCh
        exact no_bad_challenge_in_good_log rest hRestGood hC hCh

private theorem verifyFsRoundsComp_good_bound {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (inp : OpenInput) (anchor : Fin C) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg)
      (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
      pref.length + ms.length = numRounds →
      (∀ (r' : Fin numRounds) (p' : List (Msg × Nat)) (m' : Msg) (ch' : Fin C),
        cur ≤ r'.1 →
        roLookup (.challenge stmt anchor.1 r' p' m') log = some ch' →
        spec.isBadChallenge stmt (spec.decodeWitness inp) r' p' m' ch' = false) →
      spec.liveState stmt (spec.decodeWitness inp) pref = false →
      RatProb.le
        ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil spec.hCPos)
          (verifyFsRoundsComp spec stmt inp anchor.1 cur pref ms)
          (verifyFsRoundsComp_bounded spec stmt inp anchor.1 cur pref ms)
          log).probEvent Prod.fst)
        ⟨ms.length * spec.badCardMax, C, spec.hCPos⟩
  | _, pref, [], log, hTotLen, _, hPrefDoomed => by
    simp only [List.length_nil, Nat.add_zero] at hTotLen
    have hRej : spec.verifyIop stmt inp pref = false := by
      cases hv : spec.verifyIop stmt inp pref
      · rfl
      · exfalso
        have hLive := spec.accept_implies_live stmt inp pref hTotLen hv
        rw [hPrefDoomed] at hLive
        cases hLive
    simp [verifyFsRoundsComp, runOracleCompRO, FinDist.pure, FinDist.probEvent,
      eventMass, hRej, RatProb.le]
  | cur, pref, m :: ms, log, hTotLen, hNoBadAhead, hPrefDoomed => by
    simp only [verifyFsRoundsComp]
    by_cases hLt : cur < numRounds
    · simp only [hLt, ↓reduceDIte, runOracleCompRO]
      let r : Fin numRounds := ⟨cur, hLt⟩
      let q : FsDomain Stmt OpenInput Msg numRounds := .challenge stmt anchor.1 r pref m
      let w := spec.decodeWitness inp
      cases hLook : roLookup q log with
      | some ch =>
        simp only []
        have hNotBad := hNoBadAhead r pref m ch (Nat.le_refl cur) hLook
        have hNextDoomed : spec.liveState stmt w (pref ++ [(m, ch.1)]) = false := by
          simp [FsIopSpec.isBadChallenge, hPrefDoomed] at hNotBad
          exact hNotBad
        have ih := verifyFsRoundsComp_good_bound spec stmt inp anchor (cur + 1)
          (pref ++ [(m, ch.1)]) ms log
          (by simp at hTotLen ⊢; omega)
          (fun r' p' m' ch' hGe => hNoBadAhead r' p' m' ch' (by omega))
          hNextDoomed
        exact RatProb.le_trans ih (Nat.mul_le_mul_right C (by simp [Nat.add_mul]))
      | none =>
        simp only []
        let cod := finRangeList C
        let hne := finRangeList_ne_nil spec.hCPos
        let uDist := FinDist.uniform cod hne
        let badCh : Fin C → Bool := fun ch => spec.liveState stmt w (pref ++ [(m, ch.1)])
        have hBadChProb : RatProb.le (uDist.probEvent badCh) ⟨spec.badCardMax, C, spec.hCPos⟩ := by
          dsimp only [RatProb.le, FinDist.probEvent, FinDist.uniform, FinDist.totalWeight, uDist]
          rw [FinDist.uniform_eventMass, FinDist.uniform_weightSum, finRangeList_length]
          have hFiltEq : cod.filter badCh =
              cod.filter (fun ch => !spec.liveState stmt w pref && spec.liveState stmt w (pref ++ [(m, ch.1)])) := by
            apply List.filter_congr
            intro ch _
            dsimp only [badCh, w]
            rw [hPrefDoomed]
            simp
          rw [hFiltEq]
          exact Nat.mul_le_mul_right C (spec.flip_count_le stmt w r pref m)
        have hSplit := FinDist.bind_split_bad_le uDist
          (fun ch => runOracleCompRO cod hne
            (verifyFsRoundsComp spec stmt inp anchor.1 (cur + 1) (pref ++ [(m, ch.1)]) ms)
            (verifyFsRoundsComp_bounded spec stmt inp anchor.1 (cur + 1) (pref ++ [(m, ch.1)]) ms)
            ((q, ch) :: log))
          badCh Prod.fst spec.hCPos hBadChProb
          (fun ch hGoodCh => by
            have hAheadNext : ∀ (r' : Fin numRounds) (p' : List (Msg × Nat)) (m' : Msg) (ch' : Fin C),
                cur + 1 ≤ r'.1 →
                roLookup (.challenge stmt anchor.1 r' p' m') ((q, ch) :: log) = some ch' →
                spec.isBadChallenge stmt w r' p' m' ch' = false := by
              intro r' p' m' ch' hGe hLook'
              have hNeR : r ≠ r' := fun hEq => by
                have hv := congrArg Fin.val hEq
                dsimp [r] at hv
                omega
              have hNeQ : q ≠ .challenge stmt anchor.1 r' p' m' :=
                fun hEq => hNeR (by injection hEq)
              simp only [roLookup, beq_eq_false_iff_ne.mpr hNeQ, Bool.false_eq_true, ↓reduceIte] at hLook'
              exact hNoBadAhead r' p' m' ch' (by omega) hLook'
            exact verifyFsRoundsComp_good_bound spec stmt inp anchor (cur + 1)
              (pref ++ [(m, ch.1)]) ms ((q, ch) :: log)
              (by simp at hTotLen ⊢; omega)
              hAheadNext hGoodCh)
        have hEqNum : spec.badCardMax + ms.length * spec.badCardMax =
            (m :: ms).length * spec.badCardMax := by
          simp [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact hEqNum ▸ hSplit
    · simp [hLt, runOracleCompRO, FinDist.pure, FinDist.probEvent, eventMass, RatProb.le]

private theorem verifyFsComp_good_bound {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (hFalse : ∀ w : W, spec.validWitness stmt w = false)
    (π : FsProof OpenInput Msg C)
    (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C))
    (hGood : fsBadLog spec stmt log = false) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil spec.hCPos)
        (verifyFsComp spec stmt π)
        (verifyFsComp_bounded spec stmt π)
        log).probEvent Prod.fst)
      ⟨1 + numRounds * spec.badCardMax, C, spec.hCPos⟩ := by
  let cod := finRangeList C
  let hne := finRangeList_ne_nil spec.hCPos
  have hGenB : ∀ (hb : QueryBounded (numRounds + 1) (verifyFsComp spec stmt π)),
      RatProb.le
        ((runOracleCompRO cod hne (verifyFsComp spec stmt π) hb log).probEvent Prod.fst)
        ⟨1 + numRounds * spec.badCardMax, C, spec.hCPos⟩ := by
    intro hb
    unfold verifyFsComp at hb ⊢
    by_cases hLen : π.messages.length = numRounds
    · simp only [beq_iff_eq.mpr hLen, ↓reduceIte] at hb ⊢
      unfold runOracleCompRO
      cases hCommitLook : roLookup (.commit π.openInput) log with
      | some cAnchor =>
        by_cases hAncEq : cAnchor = π.anchor
        · have hSub := hb cAnchor
          subst hAncEq
          dsimp only
          simp only [beq_self_eq_true, ↓reduceIte] at hSub ⊢
          have hDoomed0 : spec.liveState stmt (spec.decodeWitness π.openInput) [] = false :=
            spec.doomed_if_invalid stmt _ (hFalse _)
          have hRounds := verifyFsRoundsComp_good_bound spec stmt π.openInput π.anchor 0 [] π.messages log
            (by simp [hLen])
            (fun r' p' m' ch' _ hLookCh => no_bad_challenge_in_good_log log hGood hCommitLook hLookCh)
            hDoomed0
          rw [runOracleCompRO_q_irrel cod hne _ _
            (verifyFsRoundsComp_bounded spec stmt π.openInput π.anchor.1 0 [] π.messages)]
          exact RatProb.le_trans hRounds (Nat.mul_le_mul_right C (by dsimp; rw [hLen]; omega))
        · simp [beq_eq_false_iff_ne.mpr hAncEq, runOracleCompRO, FinDist.pure,
            FinDist.probEvent, eventMass, RatProb.le]
      | none =>
        let uDist := FinDist.uniform cod hne
        have hHitProb : RatProb.le (uDist.probEvent (fun y => y == π.anchor)) ⟨1, C, spec.hCPos⟩ := by
          dsimp only [RatProb.le, FinDist.probEvent, FinDist.uniform, FinDist.totalWeight, uDist]
          rw [FinDist.uniform_eventMass, FinDist.uniform_weightSum, finRangeList_length]
          have hFilt1 : (cod.filter (fun y => y == π.anchor)).length ≤ 1 := by
            have hImp : ∀ y : Fin C, (y == π.anchor) = true → [π.anchor].any (· == y) = true := by
              intro y hy
              simp only [beq_iff_eq] at hy
              subst hy; simp
            have h1 := filter_imp_le (finRangeList C) hImp
            have h2 := filter_mem_length_le_of_nodup (finRangeList_nodup C) [π.anchor]
            have hLen1 : [π.anchor].length = 1 := rfl
            dsimp only [cod]
            omega
          exact Nat.mul_le_mul_right C hFilt1
        have hSplit := FinDist.bind_split_bad_le (num₂ := 0) uDist
          (fun cAnchor =>
            runOracleCompRO cod hne
              (if cAnchor == π.anchor then
                 verifyFsRoundsComp spec stmt π.openInput π.anchor.1 0 [] π.messages
               else .pure false)
              (hb cAnchor)
              ((.commit π.openInput, cAnchor) :: log))
          (fun y => y == π.anchor) Prod.fst spec.hCPos hHitProb
          (fun cAnchor hNotEq => by
            simp [hNotEq, runOracleCompRO, FinDist.pure, FinDist.probEvent, eventMass, RatProb.le])
        exact RatProb.le_trans hSplit
          (Nat.mul_le_mul_right C (Nat.add_le_add_left (Nat.zero_le _) 1))
    · simp [beq_eq_false_iff_ne.mpr hLen, runOracleCompRO, FinDist.pure,
        FinDist.probEvent, eventMass, RatProb.le]
  exact hGenB (verifyFsComp_bounded spec stmt π)

/-- Classical-ROM Fiat–Shamir soundness experiment: run `adv` (at most `Q` classical queries)
    against the lazily-sampled oracle, then `verifyFsComp` on its output with the same cache;
    the outcome is the verdict. -/
def fsSoundnessDist {Stmt OpenInput W Msg : Type} [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt)
    (adv : OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) (FsProof OpenInput Msg C))
    (hAdv : QueryBounded Q adv) : FinDist Bool :=
  let cod := finRangeList C
  let hne := finRangeList_ne_nil spec.hCPos
  ((runOracleCompRO cod hne adv hAdv []).bind fun (π, logA) =>
    runOracleCompRO cod hne (verifyFsComp spec stmt π) (verifyFsComp_bounded spec stmt π) logA).map
    Prod.fst

/-- **False-statement soundness against a classical random oracle.** For any `Q`-query
    `OracleComp` adversary against a uniform, lazily-sampled oracle with range `Fin C`, and any
    statement with no valid witness (`∀ w, spec.validWitness stmt w = false`), the probability
    that `verifyFs` accepts the adversary's output is at most
    `(Q * (Q - 1) + Q * badCardMax + 1 + numRounds * badCardMax) / C`. For a spec in which
    every statement has some valid witness this hypothesis is unsatisfiable; use
    `straightLine_fs_invalidOpening_ratProb`. -/
theorem straightLine_fs_soundness_ratProb {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (stmt : Stmt) (hFalse : ∀ w : W, spec.validWitness stmt w = false)
    (adv : OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) (FsProof OpenInput Msg C))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((fsSoundnessDist spec stmt adv hAdv).probEvent id)
      ⟨Q * (Q - 1) + Q * spec.badCardMax + (1 + numRounds * spec.badCardMax), C, spec.hCPos⟩ := by
  let cod := finRangeList C
  let hne := finRangeList_ne_nil spec.hCPos
  unfold fsSoundnessDist
  rw [FinDist.probEvent_map]
  have hAdvBad : RatProb.le
      ((runOracleCompRO cod hne adv hAdv []).probEvent (fun p => fsBadLog spec stmt p.2))
      ⟨Q * (Q - 1) + Q * spec.badCardMax, C, spec.hCPos⟩ := by
    have hGen := runOracleCompRO_bad_bound cod hne (fsBadLog spec stmt) 1 spec.badCardMax
      (fsBadLog_step_hits spec stmt) adv hAdv [] 0 (Nat.le_refl 0)
    dsimp only [cod] at hGen
    simp only [fsBadLog, Bool.false_eq_true, ↓reduceIte, finRangeList_length,
      Nat.mul_zero, Nat.one_mul, Nat.zero_add] at hGen
    exact hGen
  exact FinDist.bind_split_bad_le
    (runOracleCompRO cod hne adv hAdv [])
    (fun (π, logA) => runOracleCompRO cod hne (verifyFsComp spec stmt π) (verifyFsComp_bounded spec stmt π) logA)
    (fun p => fsBadLog spec stmt p.2)
    Prod.fst spec.hCPos hAdvBad
    (fun (π, logA) hGood => verifyFsComp_good_bound spec stmt hFalse π logA hGood)

/-! ## 6. Non-Vacuity Dial Test at `Q = |Dom|` & `#tooth` Falsifier -/

/-- Exhaustive `Q = |Dom| = D` oracle query program scanning all `k : Fin D` for `H k == target`. -/
def exhaustiveSearchAux (D : Nat) {C : Nat} (target : Fin C) :
    (rem : Nat) → rem ≤ D → OracleComp (Fin D) (Fin C) Bool
  | 0, _ => .pure false
  | k + 1, hk =>
    .query ⟨D - (k + 1), by omega⟩ fun y =>
      if y == target then .pure true
      else exhaustiveSearchAux D target k (by omega)

def exhaustiveSearchComp (D : Nat) {C : Nat} (target : Fin C) : OracleComp (Fin D) (Fin C) Bool :=
  exhaustiveSearchAux D target D (Nat.le_refl D)

theorem exhaustiveSearchComp_bounded (D : Nat) {C : Nat} (target : Fin C) :
    QueryBounded D (exhaustiveSearchComp D target) := by
  have aux : ∀ (rem : Nat) (h : rem ≤ D),
      QueryBounded rem (exhaustiveSearchAux D target rem h) := by
    intro rem
    induction rem with
    | zero => intro _; trivial
    | succ k ih =>
      intro hk y
      change QueryBounded k (if y == target then .pure true else exhaustiveSearchAux D target k _)
      by_cases hy : y == target
      · simp [hy, QueryBounded]
      · simp [hy]
        exact ih (by omega)
  exact aux D (Nat.le_refl D)

/-- **Planted Preimage Completeness at `Q = |Dom|`**:
    If ANY `x₀ : Fin D` maps to `target`, `exhaustiveSearchComp D target` (`Q = D = |Dom|`)
    deterministically finds it and returns `true`! -/
theorem exhaustiveSearchComp_planted_true {D C : Nat} (H : Fin D → Fin C)
    (target : Fin C) (x₀ : Fin D) :
    evalOracleComp (pinOracle H x₀ target) (exhaustiveSearchComp D target) = true := by
  have aux : ∀ (rem : Nat) (h : rem ≤ D),
      D - rem ≤ x₀.1 →
      evalOracleComp (pinOracle H x₀ target) (exhaustiveSearchAux D target rem h) = true := by
    intro rem
    induction rem with
    | zero =>
      intro _ hGe
      have := x₀.2
      omega
    | succ k ih =>
      intro hk hGe
      simp only [exhaustiveSearchAux, evalOracleComp]
      let cur : Fin D := ⟨D - (k + 1), by omega⟩
      by_cases hEq : cur = x₀
      · have hPin : pinOracle H x₀ target ⟨D - (k + 1), by omega⟩ = target := by
          dsimp [cur] at hEq; simp [pinOracle, hEq]
        rw [hPin]; simp [evalOracleComp]
      · by_cases hHit : pinOracle H x₀ target ⟨D - (k + 1), by omega⟩ == target
        · rw [hHit]; simp [evalOracleComp]
        · simp only [hHit, Bool.false_eq_true, ↓reduceIte]
          have hValNe : D - (k + 1) ≠ x₀.1 := fun hv => hEq (Fin.ext hv)
          exact ih (by omega) (by omega)
  exact aux D (Nat.le_refl D) (by simp)

/-- **Non-Vacuity Dial Test at `Q = |Dom|` (`nonvacuity_dial_full_domain`)**:
    On any non-empty domain `Fin D` (`0 < D`) and codomain `Fin C` (`0 < C`), dialing `Q = D = |Dom|`
    with `exhaustiveSearchComp D target` (`QueryBounded D`) yields a winning `RatProb` with strictly
    positive numerator and denominator (`¬ RatProb.le winProb RatProb.zero`), whereas a `0`-query
    blind program (`OracleComp.pure false`) gets numerator `0`! -/
theorem nonvacuity_dial_full_domain {D C : Nat} (hD : 0 < D) (hC : 0 < C) (target : Fin C) :
    let cod := finRangeList C
    let hne := finRangeList_ne_nil hC
    let winProbAtFullDom :=
      (runOracleCompRO cod hne (exhaustiveSearchComp D target)
        (exhaustiveSearchComp_bounded D target) []).probEvent Prod.fst
    let zeroQueryProb :=
      (runOracleCompRO (Q := 0) cod hne (OracleComp.pure false : OracleComp (Fin D) (Fin C) Bool)
        trivial []).probEvent Prod.fst
    QueryBounded D (exhaustiveSearchComp D target) ∧
    0 < winProbAtFullDom.num ∧
    0 < winProbAtFullDom.den ∧
    ¬ RatProb.le winProbAtFullDom RatProb.zero ∧
    zeroQueryProb.num = 0 := by
  let cod := finRangeList C
  let hne := finRangeList_ne_nil hC
  let winProbAtFullDom :=
    (runOracleCompRO cod hne (exhaustiveSearchComp D target)
      (exhaustiveSearchComp_bounded D target) []).probEvent Prod.fst
  have hPosNum : 0 < winProbAtFullDom.num := by
    cases D with
    | zero => omega
    | succ d =>
      dsimp only [winProbAtFullDom, exhaustiveSearchComp]
      simp only [exhaustiveSearchAux, roLookup, runOracleCompRO, FinDist.probEvent, FinDist.bind]
      have hMemTarget : target ∈ cod := by
        have auxMem : ∀ {n : Nat} (z : Fin n), z ∈ finRangeList n := by
          intro n
          induction n with
          | zero => intro z; exact Fin.elim0 z
          | succ m ih =>
            intro ⟨v, hv⟩
            cases v with
            | zero => exact List.mem_cons_self
            | succ v' =>
              exact List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨⟨v', Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩)
        exact auxMem target
      let kCont : Fin C → FinDist (Bool × ROLog (Fin (d + 1)) (Fin C)) := fun y =>
        runOracleCompRO cod hne
          (if y == target then .pure true else exhaustiveSearchAux (d + 1) target d (by omega))
          (by
            by_cases hy : y == target
            · simp [hy, QueryBounded]
            · simp [hy]
              have hb := exhaustiveSearchComp_bounded (d + 1) target
              unfold exhaustiveSearchComp exhaustiveSearchAux at hb
              simpa [hy] using hb y)
          [(⟨(d + 1) - (d + 1), by omega⟩, y)]
      have hPosOnCod : ∀ (ys : List (Fin C)), target ∈ ys →
          0 < eventMass Prod.fst (FinDist.bindRaw (ys.map (fun y => (y, 1))) kCont).1 := by
        intro ys
        induction ys with
        | nil => intro hm; cases hm
        | cons y ys ihY =>
          intro hm
          simp only [List.map_cons, FinDist.bindRaw, Nat.one_mul,
            FinDist.eventMass_append, FinDist.eventMass_scaleSupport]
          rcases List.mem_cons.mp hm with rfl | hTail
          · have hKy : kCont target = FinDist.pure (true, [(⟨(d + 1) - (d + 1), by omega⟩, target)]) := by
              dsimp only [kCont]
              simp only [beq_self_eq_true, ↓reduceIte, runOracleCompRO]
            rw [hKy]
            dsimp only [FinDist.pure, FinDist.totalWeight, eventMass, weightSum]
            simp only [↓reduceIte, Nat.add_zero]
            have hDenPos := FinDist.bindRaw_den_pos (ys.map (fun z => (z, 1))) kCont
            omega
          · have hRec := ihY hTail
            have hTotPos : 0 < (kCont y).totalWeight := (kCont y).total_pos
            have hMulPos := Nat.mul_pos hTotPos hRec
            omega
      exact hPosOnCod cod hMemTarget
  dsimp +zetaDelta only
  refine ⟨exhaustiveSearchComp_bounded D target, hPosNum, winProbAtFullDom.den_pos, ?_, rfl⟩
  intro hLeZero
  unfold RatProb.le RatProb.zero at hLeZero
  simp only [Nat.mul_one, Nat.zero_mul] at hLeZero
  change winProbAtFullDom.num ≤ 0 at hLeZero
  omega

/-- Smoke test only: a one-round toy spec (accept iff the single challenge is `0`) used to
    exercise `extractFromLog` below. The real instance is `sumcheckSpec`. -/
def toyZeroSpec : FsIopSpec Unit Nat Nat Unit 1 4 where
  hCPos := by decide
  decodeWitness := id
  validWitness := fun _ w => decide (w = 1)
  verifyIop := fun _ _ tr =>
    match tr with
    | [((), ch)] => decide (ch = 0)
    | _ => false
  liveState := fun _ w tr =>
    match tr with
    | [] => decide (w = 1)
    | [((), ch)] => decide (w = 1) || decide (ch = 0)
    | _ => false
  badCardMax := 1
  doomed_if_invalid := fun _ w hw => hw
  accept_implies_live := fun _ _ tr hLen hv => by
    cases tr with
    | nil => simp at hLen
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨_, ch⟩
        dsimp only at hv
        simp [hv]
      | cons _ _ => simp at hLen
  flip_count_le := fun _ w _ pref _ => by
    cases pref with
    | nil =>
      by_cases hw : w = 1 <;> simp [hw, finRangeList]
    | cons hd tl =>
      cases tl with
      | nil =>
        rcases hd with ⟨_, ch₀⟩
        by_cases hw : w = 1 <;> by_cases hc : ch₀ = 0 <;> simp [hw, hc, finRangeList]
      | cons _ _ =>
        simp [finRangeList]

/-- On the smoke-test spec, a commitment forgery with an empty query log that happens to satisfy
    `H (.commit 99) = 0` is classified by `extractFromLog` as `.unqueriedGuess`. -/
#tooth tooth_unqueried_forgery_classified_as_unqueriedGuess :
    let H : FsDomain Unit Nat Unit 1 → Fin 4 := fun _ => ⟨0, by decide⟩
    let forgedProof : FsProof Nat Unit 4 := ⟨⟨0, by decide⟩, 99, [()]⟩
    ∃ (hAcc : verifyFs toyZeroSpec H () forgedProof = true),
      match extractFromLog toyZeroSpec H () forgedProof [] hAcc with
      | .unqueriedGuess (.commit 99) _ _ _ => True
      | _ => False := by
  refine ⟨by decide, ?_⟩
  simp [extractFromLog, findLogCollisionPair]

/-! ## 7. Layer-2 `QueryLog` Witness-Extractor Upgrades for `BoundEnvelope` & `GuardedHolePort` -/

/-- `Type`-valued `QueryLog` splice classification for `BoundEnvelope`:
    either the spliced payload is rejected (`= false`), or `splicedPayload ∉ log` (unqueried guess),
    or `extractBoundEnvelopeSpliceFromLog` returns an explicit in-log `ConcreteCollision` pair! -/
inductive BoundEnvelopeLogOutcome {P W : Type}
    (expectedVk expectedCommit : WideAnchor)
    (commitFn : P → WideAnchor)
    (checkRel : WideAnchor → WideAnchor → W → Bool)
    (splicedPayload : P) (env : BoundEnvelope W) (log : List P) : Type where
  | rejected (hRej : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env = false)
  | unqueriedSplice (hFresh : splicedPayload ∉ log) (hHit : commitFn splicedPayload = expectedCommit)
  | inLogCollision
      (p₁ p₂ : P) (h₁ : p₁ ∈ log) (h₂ : p₂ ∈ log)
      (hne : p₁ ≠ p₂) (heq : commitFn p₁ = commitFn p₂)

def extractBoundEnvelopeSpliceFromLog {P W : Type} [DecidableEq P]
    {expectedVk expectedCommit : WideAnchor}
    {commitFn : P → WideAnchor}
    {checkRel : WideAnchor → WideAnchor → W → Bool}
    {payload splicedPayload : P} {env : BoundEnvelope W}
    (log : List P)
    (hPayloadInLog : payload ∈ log)
    (hAcc : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel payload env = true)
    (hNe : payload ≠ splicedPayload) :
    BoundEnvelopeLogOutcome expectedVk expectedCommit commitFn checkRel splicedPayload env log :=
  match hSplice : verifyBoundEnvelope expectedVk expectedCommit commitFn checkRel splicedPayload env with
  | false => .rejected hSplice
  | true =>
    if hSplicedIn : splicedPayload ∈ log then
      .inLogCollision payload splicedPayload hPayloadInLog hSplicedIn hNe
        ((verifyBoundEnvelope_sound hAcc).2.2.1.trans (verifyBoundEnvelope_sound hSplice).2.2.1.symm)
    else
      .unqueriedSplice hSplicedIn (verifyBoundEnvelope_sound hSplice).2.2.1

/-- `RatProb` bound on `BoundEnvelope` commitment collisions against a classical random oracle. -/
theorem boundEnvelope_ro_collision_ratProb {P α : Type} [DecidableEq P]
    (C : Nat) (hCPos : 0 < C) {Q : Nat}
    (adv : OracleComp P (Fin C) α) (hB : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil hCPos) adv hB []).probEvent
        (fun (_, lf) => hasLogCollision lf))
      ⟨Q * (Q - 1), C, hCPos⟩ :=
  oracleCompRO_collision_ratProb C hCPos adv hB

/-- Domain-separated RO queries for `GuardedHolePort` (`Sum.inl h` freezes shape; `Sum.inr inp` commits value). -/
abbrev PortRoDomain (Y : Type) := Sum GuardedHole (PortCommitInput Y)

/-- `Type`-valued `QueryLog` outcome for joining two `GuardedHolePort` openings. -/
inductive GuardedHoleLogOutcome {Y : Type}
    (H : PortRoDomain Y → WideAnchor)
    (port : GuardedHolePort)
    (h h' : GuardedHole) (v v' : LeakView) (y z : Y)
    (log : List (PortRoDomain Y)) : Type where
  | matched (hh : h = h') (hv : v = v') (hy : y = z)
  | unqueriedOpening (q : PortRoDomain Y) (target : WideAnchor) (hFresh : q ∉ log) (hHit : H q = target)
  | inLogCollision
      (q₁ q₂ : PortRoDomain Y) (h₁ : q₁ ∈ log) (h₂ : q₂ ∈ log)
      (hne : q₁ ≠ q₂) (heq : H q₁ = H q₂)

/-- **Computable `Type`-Valued `GuardedHolePort` `QueryLog` Extractor (`extractGuardedHolePortFromLog`)**. -/
def extractGuardedHolePortFromLog {Y : Type} [DecidableEq Y]
    (H : PortRoDomain Y → WideAnchor)
    {port : GuardedHolePort}
    {h h' : GuardedHole} {v v' : LeakView} {s t : Nat} {y z : Y}
    (log : List (PortRoDomain Y))
    (l : OpensPort (fun g => H (.inl g)) (fun p => H (.inr p)) port h v s y)
    (r : OpensPort (fun g => H (.inl g)) (fun p => H (.inr p)) port h' v' t z) :
    GuardedHoleLogOutcome H port h h' v v' y z log :=
  match extractPortJoin l r with
  | .matched hh hv hy => .matched hh hv hy
  | .freezeCollision col =>
    if hl : (Sum.inl col.fst : PortRoDomain Y) ∈ log then
      if hr : (Sum.inl col.snd : PortRoDomain Y) ∈ log then
        .inLogCollision (.inl col.fst) (.inl col.snd) hl hr
          (fun hEq => col.ne (Sum.inl.inj hEq)) col.eq_digest
      else
        .unqueriedOpening (.inl col.snd) (H (.inl col.fst)) hr col.eq_digest.symm
    else
      .unqueriedOpening (.inl col.fst) (H (.inl col.snd)) hl col.eq_digest
  | .commitCollision col =>
    if hl : (Sum.inr col.fst : PortRoDomain Y) ∈ log then
      if hr : (Sum.inr col.snd : PortRoDomain Y) ∈ log then
        .inLogCollision (.inr col.fst) (.inr col.snd) hl hr
          (fun hEq => col.ne (Sum.inr.inj hEq)) col.eq_digest
      else
        .unqueriedOpening (.inr col.snd) (H (.inr col.fst)) hr col.eq_digest.symm
    else
      .unqueriedOpening (.inr col.fst) (H (.inr col.snd)) hl col.eq_digest

/-- `RatProb` bound on `GuardedHolePort` collisions of a classical random oracle across both
    `freeze` and `commit`. -/
theorem guardedHolePort_ro_collision_ratProb {Y α : Type} [DecidableEq Y]
    (C : Nat) (hCPos : 0 < C) {Q : Nat}
    (adv : OracleComp (PortRoDomain Y) (Fin C) α) (hB : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil hCPos) adv hB []).probEvent
        (fun (_, lf) => hasLogCollision lf))
      ⟨Q * (Q - 1), C, hCPos⟩ :=
  oracleCompRO_collision_ratProb C hCPos adv hB

/-! ## 8. Reachable Outcomes of the Lazily-Sampled Classical Random Oracle -/

namespace FinDist

theorem scaleSupport_map_fst {α : Type} (c : Nat) (xs : List (α × Nat)) :
    (scaleSupport c xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨a, w⟩
    simp [scaleSupport, ih]

/-- Every outcome of `d.bind k` comes from an outcome `a` of `d` and an outcome of `k a`. -/
theorem mem_bindRaw_fst {α β : Type} (k : α → FinDist β) (b : β) :
    ∀ (xs : List (α × Nat)), b ∈ (bindRaw xs k).1.map Prod.fst →
      ∃ a, a ∈ xs.map Prod.fst ∧ b ∈ (k a).support.map Prod.fst
  | [], h => by simp [bindRaw] at h
  | (a, w) :: rest, h => by
    simp only [bindRaw, List.map_append, List.mem_append, scaleSupport_map_fst] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', hb⟩ := mem_bindRaw_fst k b rest h
      exact ⟨a', List.mem_cons_of_mem _ ha', hb⟩

/-- Event monotonicity on the support: if `p` implies `q` on every outcome of `d`,
    then `Pr[p] ≤ Pr[q]`. -/
theorem probEvent_le_of_imp {α : Type} (d : FinDist α) (p q : α → Bool)
    (hImp : ∀ a, a ∈ d.support.map Prod.fst → p a = true → q a = true) :
    RatProb.le (d.probEvent p) (d.probEvent q) := by
  have aux : ∀ (xs : List (α × Nat)),
      (∀ a, a ∈ xs.map Prod.fst → p a = true → q a = true) →
      eventMass p xs ≤ eventMass q xs := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.le_refl _
    | cons hd tl ih =>
      rcases hd with ⟨a, w⟩
      intro h
      have hTl := ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
      have hHd := h a List.mem_cons_self
      simp only [eventMass]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
      · rw [hHd hp]
        simp only [↓reduceIte]
        omega
  exact Nat.mul_le_mul_right _ (aux d.support hImp)

end FinDist

theorem QueryBounded.mono {Dom Cod α : Type} :
    ∀ {Q Q' : Nat} {prog : OracleComp Dom Cod α}, QueryBounded Q prog → Q ≤ Q' →
      QueryBounded Q' prog
  | _, _, .pure _, _, _ => by simp [QueryBounded]
  | 0, _, .query _ _, h, _ => False.elim h
  | _ + 1, 0, .query _ _, _, hLe => by omega
  | _ + 1, _ + 1, .query _ _, h, hLe => fun y => QueryBounded.mono (h y) (by omega)

theorem queryBounded_bind {Dom Cod α β : Type} {V : Nat}
    (k : α → OracleComp Dom Cod β) (hK : ∀ x, QueryBounded V (k x)) :
    ∀ {Q : Nat} (a : OracleComp Dom Cod α), QueryBounded Q a → QueryBounded (Q + V) (a.bind k)
  | _, .pure x, _ => QueryBounded.mono (hK x) (by omega)
  | 0, .query _ _, h => False.elim h
  | Q + 1, .query _ next, h => by
    have hEq : Q + 1 + V = (Q + V) + 1 := by omega
    rw [hEq]
    exact fun y => queryBounded_bind k hK (next y) (h y)

/-- `RunsTo prog log ret lf`: some sequence of answers to the fresh (uncached) queries takes the
    lazily-sampled execution of `prog` from cache `log` to return value `ret` and final cache `lf`.
    Cached queries are answered from `log`, exactly as in `runOracleCompRO`. -/
def RunsTo {Dom Cod α : Type} [DecidableEq Dom] :
    OracleComp Dom Cod α → ROLog Dom Cod → α → ROLog Dom Cod → Prop
  | .pure r, log, ret, lf => ret = r ∧ lf = log
  | .query q next, log, ret, lf =>
    match roLookup q log with
    | some y => RunsTo (next y) log ret lf
    | none => ∃ y, RunsTo (next y) ((q, y) :: log) ret lf

/-- Every outcome in the support of `runOracleCompRO` is reachable in the sense of `RunsTo`. -/
theorem runOracleCompRO_support {Dom Cod α : Type} [DecidableEq Dom]
    (cod : List Cod) (hne : cod ≠ []) :
    ∀ {Q : Nat} (prog : OracleComp Dom Cod α) (hB : QueryBounded Q prog) (log : ROLog Dom Cod)
      (x : α × ROLog Dom Cod),
      x ∈ (runOracleCompRO cod hne prog hB log).support.map Prod.fst → RunsTo prog log x.1 x.2
  | _, .pure r, _, log, x, h => by
    simp only [runOracleCompRO, FinDist.pure, List.map_cons, List.map_nil,
      List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl⟩
  | 0, .query _ _, hB, _, _, _ => False.elim hB
  | Q + 1, .query q next, hB, log, x, h => by
    simp only [runOracleCompRO] at h
    simp only [RunsTo]
    cases hLook : roLookup q log with
    | some y =>
      simp only [hLook] at h ⊢
      exact runOracleCompRO_support cod hne (next y) (hB y) log x h
    | none =>
      simp only [hLook] at h ⊢
      obtain ⟨y, _, hy⟩ := FinDist.mem_bindRaw_fst _ x _ h
      exact ⟨y, runOracleCompRO_support cod hne (next y) (hB y) ((q, y) :: log) x hy⟩

theorem roLookup_some_mem {Dom Cod : Type} [DecidableEq Dom] (q : Dom) (y : Cod) :
    ∀ (log : ROLog Dom Cod), roLookup q log = some y → (q, y) ∈ log
  | [], h => by simp [roLookup] at h
  | (k, v) :: rest, h => by
    simp only [roLookup] at h
    by_cases hk : k = q
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (roLookup_some_mem q y rest h)

/-- The cache only grows along a run. -/
theorem runsTo_subset {Dom Cod α : Type} [DecidableEq Dom] :
    ∀ (prog : OracleComp Dom Cod α) (log : ROLog Dom Cod) (ret : α) (lf : ROLog Dom Cod),
      RunsTo prog log ret lf → ∀ e, e ∈ log → e ∈ lf
  | .pure _, _, _, _, h, e, he => by
    simp only [RunsTo] at h
    rw [h.2]
    exact he
  | .query q next, log, ret, lf, h, e, he => by
    simp only [RunsTo] at h
    cases hLook : roLookup q log with
    | some y =>
      simp only [hLook] at h
      exact runsTo_subset (next y) log ret lf h e he
    | none =>
      simp only [hLook] at h
      obtain ⟨y, hy⟩ := h
      exact runsTo_subset (next y) _ ret lf hy e (List.mem_cons_of_mem _ he)

/-- A run through a query records that query's answer `y` in the final cache and continues
    with `next y`. -/
theorem runsTo_query {Dom Cod α : Type} [DecidableEq Dom]
    {q : Dom} {next : Cod → OracleComp Dom Cod α} {log : ROLog Dom Cod} {ret : α}
    {lf : ROLog Dom Cod} (h : RunsTo (.query q next) log ret lf) :
    ∃ y log', (q, y) ∈ lf ∧ RunsTo (next y) log' ret lf := by
  simp only [RunsTo] at h
  cases hLook : roLookup q log with
  | some y =>
    simp only [hLook] at h
    exact ⟨y, log, runsTo_subset _ _ _ _ h _ (roLookup_some_mem q y log hLook), h⟩
  | none =>
    simp only [hLook] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, (q, y) :: log, runsTo_subset _ _ _ _ hy _ List.mem_cons_self, hy⟩

/-- A run of `a.bind k` splits into a run of `a` followed by a run of the continuation. -/
theorem runsTo_bind {Dom Cod α β : Type} [DecidableEq Dom] (k : α → OracleComp Dom Cod β) :
    ∀ (a : OracleComp Dom Cod α) (log : ROLog Dom Cod) (ret : β) (lf : ROLog Dom Cod),
      RunsTo (a.bind k) log ret lf → ∃ x l₁, RunsTo a log x l₁ ∧ RunsTo (k x) l₁ ret lf
  | .pure x, log, _, _, h => ⟨x, log, ⟨rfl, rfl⟩, h⟩
  | .query q next, log, ret, lf, h => by
    simp only [OracleComp.bind, RunsTo] at h ⊢
    cases hLook : roLookup q log with
    | some y =>
      simp only [hLook] at h ⊢
      exact runsTo_bind k (next y) log ret lf h
    | none =>
      simp only [hLook] at h ⊢
      obtain ⟨y, hy⟩ := h
      obtain ⟨x, l₁, h₁, h₂⟩ := runsTo_bind k (next y) _ ret lf hy
      exact ⟨x, l₁, ⟨y, h₁⟩, h₂⟩

/-! ## 9. State-Restoration Step Bound over the Classical Random Oracle -/

/-- `anyFreshHit badAt lf`: some entry `(q, y)` of the final cache `lf` was sampled into the bad
    set `badAt rest q` determined by the cache `rest` as it stood when `q` was first asked. -/
def anyFreshHit {Dom Cod : Type} (badAt : ROLog Dom Cod → Dom → Cod → Bool) :
    ROLog Dom Cod → Bool
  | [] => false
  | (q, y) :: rest => badAt rest q y || anyFreshHit badAt rest

/-- **State-restoration step bound (classical, lazily-sampled oracle).**
    The adversary is an arbitrary `OracleComp` tree: it may ask any domain point at any time, so
    it can return to any earlier partial transcript and extend it differently. The cache at the
    time of a fresh query is the whole of the adversary's view, and the bad set `badAt log q` may
    depend on it. If every such bad set has at most `b` elements of `cod`, then the probability
    that any fresh answer among at most `Q` queries lands in its bad set is at most
    `Q * b / |cod|`. -/
theorem stateRestoration_freshHit_ratProb {Dom Cod α : Type} [DecidableEq Dom]
    (cod : List Cod) (hne : cod ≠ [])
    (badAt : ROLog Dom Cod → Dom → Cod → Bool) (b : Nat)
    (hBadCard : ∀ (log : ROLog Dom Cod) (q : Dom), roLookup q log = none →
      (cod.filter (badAt log q)).length ≤ b)
    {Q : Nat} (prog : OracleComp Dom Cod α) (hB : QueryBounded Q prog) :
    RatProb.le
      ((runOracleCompRO cod hne prog hB []).probEvent (fun x => anyFreshHit badAt x.2))
      ⟨Q * b, cod.length, List.length_pos_iff.mpr hne⟩ := by
  have hGen := runOracleCompRO_bad_bound cod hne (anyFreshHit badAt) 0 b
    (fun q log L hGood hFresh _ => by
      have hEq : (fun y => anyFreshHit badAt ((q, y) :: log)) = badAt log q := by
        funext y
        simp [anyFreshHit, hGood]
      rw [hEq]
      have := hBadCard log q hFresh
      omega)
    prog hB [] 0 (Nat.le_refl 0)
  simpa [anyFreshHit] using hGen

/-! ## 10. Univariate Polynomials Modulo a Prime: Agreement-Count Bound -/

/-- Primality as used here: `p ≥ 2` and the only divisors of `p` are `1` and `p`. -/
def PrimeNat (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

theorem PrimeNat.int_dvd_mul {p : Nat} (hp : PrimeNat p) {u v : Int}
    (h : (p : Int) ∣ u * v) (hu : ¬ (p : Int) ∣ u) : (p : Int) ∣ v := by
  rw [Int.ofNat_dvd_left] at h hu ⊢
  rw [Int.natAbs_mul] at h
  have hCop : Nat.Coprime p u.natAbs := by
    rcases hp.2 _ (Nat.gcd_dvd_left p u.natAbs) with h1 | hpEq
    · exact h1
    · have hd : p.gcd u.natAbs ∣ u.natAbs := Nat.gcd_dvd_right p u.natAbs
      rw [hpEq] at hd
      exact absurd hd hu
  exact Nat.Coprime.dvd_of_dvd_mul_left hCop h

/-- Horner evaluation of a coefficient list (constant term first) over `Int`. -/
def pEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * pEval cs x

def pAdd : List Int → List Int → List Int
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: pAdd u v

def pScale (a : Int) (u : List Int) : List Int := u.map (a * ·)

theorem pEval_pAdd : ∀ (u v : List Int) (x : Int),
    pEval (pAdd u v) x = pEval u x + pEval v x
  | [], v, x => by simp [pAdd, pEval]
  | a :: u, [], x => by simp [pAdd, pEval]
  | a :: u, b :: v, x => by
    simp only [pAdd, pEval, pEval_pAdd u v x, Int.mul_add]
    omega

theorem pEval_pScale (a : Int) : ∀ (u : List Int) (x : Int),
    pEval (pScale a u) x = a * pEval u x
  | [], x => by simp [pScale, pEval]
  | c :: u, x => by
    have ih := pEval_pScale a u x
    simp only [pScale, List.map_cons, pEval] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_left_comm]

theorem pAdd_length_le : ∀ (n : Nat) (u v : List Int),
    u.length ≤ n → v.length ≤ n → (pAdd u v).length ≤ n
  | _, [], v, _, hv => by simpa [pAdd] using hv
  | _, a :: u, [], hu, _ => by simpa [pAdd] using hu
  | 0, a :: u, b :: v, hu, _ => by simp at hu
  | n + 1, a :: u, b :: v, hu, hv => by
    simp only [pAdd, List.length_cons] at hu hv ⊢
    have := pAdd_length_le n u v (by omega) (by omega)
    omega

theorem pScale_length (a : Int) (u : List Int) : (pScale a u).length = u.length := by
  simp [pScale]

/-- Quotient of `f` by `X - a` (synthetic division). -/
def pQuot (a : Int) : List Int → List Int
  | [] => []
  | _ :: cs => pAdd cs (pScale a (pQuot a cs))

theorem pEval_pQuot (a : Int) : ∀ (f : List Int) (x : Int),
    pEval f x - pEval f a = (x - a) * pEval (pQuot a f) x
  | [], x => by simp [pEval, pQuot]
  | c :: cs, x => by
    have ih := pEval_pQuot a cs x
    have hGa : pEval cs a = pEval cs x - (x - a) * pEval (pQuot a cs) x := by omega
    simp only [pEval, pQuot, pEval_pAdd, pEval_pScale]
    rw [hGa]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_left_comm]
    omega

theorem pQuot_length_le (a : Int) : ∀ (f : List Int), (pQuot a f).length ≤ f.length - 1
  | [] => by simp [pQuot]
  | _ :: cs => by
    have ih := pQuot_length_le a cs
    simp only [pQuot, List.length_cons, Nat.add_sub_cancel]
    exact pAdd_length_le cs.length cs _ (Nat.le_refl _) (by rw [pScale_length]; omega)

/-- **Root bound modulo a prime.** A coefficient list of length `≤ n + 1` (degree `≤ n`) that
    vanishes modulo `p` at `n + 1` pairwise incongruent points vanishes modulo `p` everywhere. -/
theorem poly_roots_bound {p : Nat} (hp : PrimeNat p) :
    ∀ (n : Nat) (f : List Int), f.length ≤ n + 1 →
      ∀ (roots : List Int), roots.length = n + 1 →
        roots.Pairwise (fun a b => ¬ (p : Int) ∣ a - b) →
        (∀ a, a ∈ roots → (p : Int) ∣ pEval f a) →
        ∀ x, (p : Int) ∣ pEval f x
  | 0, f, hf, roots, hLen, _, hRoot, x => by
    match f, hf with
    | [], _ => simp [pEval]
    | [c], _ =>
      match roots, hLen with
      | [a], _ =>
        have h := hRoot a List.mem_cons_self
        simpa [pEval] using h
    | _ :: _ :: _, hf => simp at hf
  | n + 1, f, hf, roots, hLen, hPw, hRoot, x => by
    match roots, hLen, hPw, hRoot with
    | a :: rest, hLen, hPw, hRoot =>
      have hPw' := List.pairwise_cons.mp hPw
      have hQLen : (pQuot a f).length ≤ n + 1 := by
        have := pQuot_length_le a f
        omega
      have hQ : ∀ y, (p : Int) ∣ pEval (pQuot a f) y :=
        poly_roots_bound hp n (pQuot a f) hQLen rest (by simpa using hLen) hPw'.2
          (fun b hb => by
            have hFb := hRoot b (List.mem_cons_of_mem _ hb)
            have hFa := hRoot a List.mem_cons_self
            have hDiff : (p : Int) ∣ (b - a) * pEval (pQuot a f) b := by
              rw [← pEval_pQuot]
              exact Int.dvd_sub hFb hFa
            have hNe : ¬ (p : Int) ∣ b - a := fun h => hPw'.1 b hb (by
              have hNeg : a - b = -(b - a) := by omega
              rw [hNeg]
              exact Int.dvd_neg.mpr h)
            exact hp.int_dvd_mul hDiff hNe)
      have hEq : pEval f x = pEval f a + (x - a) * pEval (pQuot a f) x := by
        have := pEval_pQuot a f x
        omega
      rw [hEq]
      exact Int.dvd_add (hRoot a List.mem_cons_self)
        (Int.dvd_trans (hQ x) (Int.dvd_mul_left _ _))

/-- Congruence modulo `p` as a Boolean test. -/
def congB (p : Nat) (a b : Int) : Bool := (a - b) % (p : Int) == 0

theorem congB_iff {p : Nat} {a b : Int} : congB p a b = true ↔ (p : Int) ∣ a - b := by
  simp [congB, Int.dvd_iff_emod_eq_zero]

/-- Number of `i < n` with `R i = true`. -/
def countBelow : (Nat → Bool) → Nat → Nat
  | _, 0 => 0
  | R, n + 1 => (if R 0 then 1 else 0) + countBelow (fun i => R (i + 1)) n

theorem finRangeList_filter_length : ∀ (n : Nat) (R : Nat → Bool),
    ((finRangeList n).filter (fun i => R i.1)).length = countBelow R n
  | 0, _ => rfl
  | n + 1, R => by
    have ih := finRangeList_filter_length n (fun i => R (i + 1))
    simp only [finRangeList, List.filter_cons, List.filter_map, countBelow]
    cases R 0 <;> simp [Function.comp_def, ih] <;> omega

theorem countBelow_add : ∀ (a b : Nat) (R : Nat → Bool),
    countBelow R (a + b) = countBelow R a + countBelow (fun i => R (i + a)) b
  | 0, b, R => by simp [countBelow]
  | a + 1, b, R => by
    have ih := countBelow_add a b (fun i => R (i + 1))
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq]
    simp only [countBelow, ih]
    have hFun : (fun i => R (i + a + 1)) = (fun i => R (i + (a + 1))) := rfl
    rw [hFun]
    omega

theorem countBelow_congr : ∀ (n : Nat) (R R' : Nat → Bool),
    (∀ i, i < n → R i = R' i) → countBelow R n = countBelow R' n
  | 0, _, _, _ => rfl
  | n + 1, R, R', h => by
    simp only [countBelow, h 0 (by omega)]
    rw [countBelow_congr n (fun i => R (i + 1)) (fun i => R' (i + 1))
      (fun i hi => h (i + 1) (by omega))]

theorem countBelow_periodic (p : Nat) (R : Nat → Bool) : ∀ (k : Nat),
    countBelow (fun i => R (i % p)) (p * k) = k * countBelow R p
  | 0 => by simp [countBelow]
  | k + 1 => by
    have hEq : p * (k + 1) = p + p * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hEq, countBelow_add]
    have hShift : (fun i => R ((i + p) % p)) = (fun i => R (i % p)) := by
      funext i
      rw [Nat.add_mod_right]
    rw [hShift, countBelow_periodic p R k,
      countBelow_congr p (fun i => R (i % p)) R (fun i hi => by rw [Nat.mod_eq_of_lt hi]),
      Nat.succ_mul]
    omega

/-- Counting over a `p * k`-element hash range through residues modulo `p`: a predicate that
    only depends on `ch % p` and holds for at most `d` residues holds for at most `d * k`
    hash values. -/
theorem residue_filter_count_le {p k d : Nat} (R : Nat → Bool) (hR : countBelow R p ≤ d)
    (P : Fin (p * k) → Bool) (hP : ∀ ch, P ch = true → R (ch.1 % p) = true) :
    ((finRangeList (p * k)).filter P).length ≤ d * k := by
  have h1 := filter_imp_le (finRangeList (p * k)) hP
  have h2 := finRangeList_filter_length (p * k) (fun i => R (i % p))
  have h3 := countBelow_periodic p R k
  have h4 : k * countBelow R p ≤ d * k := by
    rw [Nat.mul_comm d k]
    exact Nat.mul_le_mul_left k hR
  omega

/-- **Agreement-count bound (univariate Schwartz–Zippel modulo a prime).** Two coefficient lists
    of length `≤ d + 1` that are incongruent modulo `p` at some point agree modulo `p` on at most
    `d` of the residues `0, …, p - 1`. -/
theorem agree_count_le {p : Nat} (hp : PrimeNat p) (d : Nat) (f g : List Int)
    (hf : f.length ≤ d + 1) (hg : g.length ≤ d + 1)
    (hNe : ∃ x : Int, ¬ (p : Int) ∣ pEval f x - pEval g x) :
    countBelow (fun i => congB p (pEval f (i : Int)) (pEval g (i : Int))) p ≤ d := by
  apply Nat.le_of_not_lt
  intro hGt
  let R : Nat → Bool := fun i => congB p (pEval f (i : Int)) (pEval g (i : Int))
  let D : List Int := pAdd f (pScale (-1) g)
  have hDEval : ∀ x, pEval D x = pEval f x - pEval g x := by
    intro x
    simp only [D, pEval_pAdd, pEval_pScale]
    omega
  have hDLen : D.length ≤ d + 1 := pAdd_length_le (d + 1) f _ hf (by rw [pScale_length]; exact hg)
  let L := (finRangeList p).filter (fun i => R i.1)
  have hLLen : L.length = countBelow R p := finRangeList_filter_length p R
  let roots : List Int := (L.take (d + 1)).map (fun i => (i.1 : Int))
  have hRootsLen : roots.length = d + 1 := by
    have hLe : d + 1 ≤ L.length := by
      rw [hLLen]
      exact hGt
    show ((L.take (d + 1)).map (fun i => (i.1 : Int))).length = d + 1
    rw [List.length_map, List.length_take]
    exact Nat.min_eq_left hLe
  have hPw : roots.Pairwise (fun a b => ¬ (p : Int) ∣ a - b) := by
    refine List.Pairwise.map _ ?_
      ((finRangeList_nodup p).sublist ((List.take_sublist _ _).trans List.filter_sublist))
    intro i j hij hDvd
    have hZero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hDvd (by
      have := i.2
      have := j.2
      omega)
    exact hij (Fin.ext (by omega))
  have hRoot : ∀ a, a ∈ roots → (p : Int) ∣ pEval D a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hiL : i ∈ L := List.mem_of_mem_take hi
    have hRi : R i.1 = true := (List.mem_filter.mp hiL).2
    rw [hDEval]
    exact congB_iff.mp hRi
  obtain ⟨x, hx⟩ := hNe
  exact hx (hDEval x ▸ poly_roots_bound hp d D hDLen roots hRootsLen hPw hRoot x)

/-! ## 11. Two-Round Sumcheck over a Committed Coefficient Table as an `FsIopSpec` -/

theorem filter_length_le_of_witness {α : Type} (xs : List α) (P : α → Bool) (n : Nat)
    (h : ∀ x, P x = true → (xs.filter P).length ≤ n) : (xs.filter P).length ≤ n := by
  cases hF : xs.filter P with
  | nil => exact Nat.zero_le n
  | cons x rest =>
    have hx : x ∈ xs.filter P := by rw [hF]; exact List.mem_cons_self
    have hLe := h x (List.mem_filter.mp hx).2
    rw [hF] at hLe
    exact hLe

theorem int_dvd_sub_symm {q a b : Int} (h : q ∣ a - b) : q ∣ b - a := by
  have hNeg : b - a = -(a - b) := by omega
  rw [hNeg]
  exact Int.dvd_neg.mpr h

theorem int_dvd_sub_trans {q a b c : Int} (h₁ : q ∣ a - b) (h₂ : q ∣ b - c) : q ∣ a - c := by
  have hSum : a - c = (a - b) + (b - c) := by omega
  rw [hSum]
  exact Int.dvd_add h₁ h₂

theorem int_dvd_sub_add {q a a' b b' : Int} (h₁ : q ∣ a - a') (h₂ : q ∣ b - b') :
    q ∣ (a + b) - (a' + b') := by
  have hSum : (a + b) - (a' + b') = (a - a') + (b - b') := by omega
  rw [hSum]
  exact Int.dvd_add h₁ h₂

/-- `w(x₁, x₂) = Σ_i x₁^i · row_i(x₂)` for a table `w` of coefficient rows. -/
def bivEval (w : List (List Int)) (x₁ x₂ : Int) : Int :=
  pEval (w.map (fun row => pEval row x₂)) x₁

/-- Sum of `w` over the Boolean square `{0,1}²`. -/
def cubeSum (w : List (List Int)) : Int :=
  bivEval w 0 0 + bivEval w 0 1 + bivEval w 1 0 + bivEval w 1 1

/-- Individual degree `≤ d` in both variables: at most `d + 1` rows of at most `d + 1`
    coefficients each. -/
def tableShapeOk (d : Nat) (w : List (List Int)) : Bool :=
  decide (w.length ≤ d + 1) && w.all (fun row => decide (row.length ≤ d + 1))

theorem tableShapeOk_iff {d : Nat} {w : List (List Int)} :
    tableShapeOk d w = true ↔ w.length ≤ d + 1 ∧ ∀ row, row ∈ w → row.length ≤ d + 1 := by
  simp [tableShapeOk, List.all_eq_true]

/-- The round-1 polynomial `X ↦ w(X, 0) + w(X, 1)`. -/
def round1Poly (w : List (List Int)) : List Int :=
  w.map (fun row => pEval row 0 + pEval row 1)

/-- The round-2 polynomial `X ↦ w(r₁, X)`. -/
def round2Poly (r₁ : Int) : List (List Int) → List Int
  | [] => []
  | row :: rest => pAdd row (pScale r₁ (round2Poly r₁ rest))

theorem pEval_round1Poly : ∀ (w : List (List Int)) (x : Int),
    pEval (round1Poly w) x = bivEval w x 0 + bivEval w x 1
  | [], x => by simp [round1Poly, bivEval, pEval]
  | row :: rest, x => by
    have ih := pEval_round1Poly rest x
    simp only [round1Poly, bivEval, List.map_cons, pEval] at ih ⊢
    rw [ih, Int.mul_add]
    omega

theorem pEval_round2Poly (r₁ : Int) : ∀ (w : List (List Int)) (x : Int),
    pEval (round2Poly r₁ w) x = bivEval w r₁ x
  | [], x => by simp [round2Poly, bivEval, pEval]
  | row :: rest, x => by
    have ih := pEval_round2Poly r₁ rest x
    simp only [round2Poly, pEval_pAdd, pEval_pScale, ih, bivEval, List.map_cons, pEval]

theorem round2Poly_length_le (n : Nat) (r₁ : Int) : ∀ (w : List (List Int)),
    (∀ row, row ∈ w → row.length ≤ n) → (round2Poly r₁ w).length ≤ n
  | [], _ => Nat.zero_le n
  | row :: rest, h => by
    simp only [round2Poly]
    refine pAdd_length_le n row _ (h row List.mem_cons_self) ?_
    rw [pScale_length]
    exact round2Poly_length_le n r₁ rest (fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- Field challenge derived from a hash output: reduction modulo `p`. -/
def fch (p ch : Nat) : Int := ((ch % p : Nat) : Int)

/-- Round-1 check: degree bound and `s₁(0) + s₁(1) ≡ c`. -/
def scRound1Ok (p d : Nat) (c : Int) (s₁ : List Int) : Bool :=
  decide (s₁.length ≤ d + 1) && congB p (pEval s₁ 0 + pEval s₁ 1) c

/-- Round-2 check: degree bound and `s₂(0) + s₂(1) ≡ s₁(r₁)`. -/
def scRound2Ok (p d : Nat) (s₁ : List Int) (r₁ : Int) (s₂ : List Int) : Bool :=
  decide (s₂.length ≤ d + 1) && congB p (pEval s₂ 0 + pEval s₂ 1) (pEval s₁ r₁)

/-- Final evaluation check against the opened table: `s₂(r₂) ≡ w(r₁, r₂)`. -/
def scFinalOk (p : Nat) (w : List (List Int)) (r₁ : Int) (s₂ : List Int) (r₂ : Int) : Bool :=
  congB p (pEval s₂ r₂) (bivEval w r₁ r₂)

/-- The sumcheck relation: `w` has individual degree `≤ d` and sums to `c` modulo `p` over
    `{0,1}²`. -/
def sumcheckValid (p d : Nat) (c : Int) (w : List (List Int)) : Bool :=
  tableShapeOk d w && congB p (cubeSum w) c

/-- The two-round sumcheck verifier on a full transcript `[(s₁, ch₁), (s₂, ch₂)]`. -/
def sumcheckVerify (p d : Nat) (c : Int) (w : List (List Int)) :
    List (List Int × Nat) → Bool
  | [(s₁, c₁), (s₂, c₂)] =>
    tableShapeOk d w && scRound1Ok p d c s₁ && scRound2Ok p d s₁ (fch p c₁) s₂ &&
      scFinalOk p w (fch p c₁) s₂ (fch p c₂)
  | _ => false

/-- Round-by-round state: the checks so far pass and the current reduced claim is true of `w`. -/
def sumcheckLive (p d : Nat) (c : Int) (w : List (List Int)) :
    List (List Int × Nat) → Bool
  | [] => sumcheckValid p d c w
  | [(s₁, c₁)] =>
    tableShapeOk d w && scRound1Ok p d c s₁ &&
      congB p (pEval s₁ (fch p c₁)) (bivEval w (fch p c₁) 0 + bivEval w (fch p c₁) 1)
  | [a, b] => sumcheckVerify p d c w [a, b]
  | _ => false

/-- **Per-round bad sets of the sumcheck.** For any table `w`, prefix and next message `m`, the
    hash values in `Fin (p * k)` whose residue modulo `p` turns a dead round-by-round state
    live number at most `d * k`: such a residue is an agreement point of the prover's polynomial
    `m` with the true round polynomial, and the two differ modulo `p`. -/
theorem sumcheck_flip_count_le {p k d : Nat} (hp : PrimeNat p) (c : Int) (w : List (List Int))
    (pref : List (List Int × Nat)) (m : List Int) :
    ((finRangeList (p * k)).filter fun ch =>
      !sumcheckLive p d c w pref && sumcheckLive p d c w (pref ++ [(m, ch.1)])).length ≤ d * k := by
  apply filter_length_le_of_witness
  intro ch₀ h₀
  match pref, h₀ with
  | [], h₀ =>
    simp only [List.nil_append, sumcheckLive, Bool.and_eq_true, Bool.not_eq_true'] at h₀
    obtain ⟨hV, ⟨hS, hR1⟩, _⟩ := h₀
    simp only [scRound1Ok, Bool.and_eq_true, decide_eq_true_eq, congB_iff] at hR1
    obtain ⟨hmLen, hmSum⟩ := hR1
    have hgLen : (round1Poly w).length ≤ d + 1 := by
      simpa [round1Poly] using (tableShapeOk_iff.mp hS).1
    have hNe : ∃ x : Int, ¬ (p : Int) ∣ pEval m x - pEval (round1Poly w) x := by
      by_cases h0 : (p : Int) ∣ pEval m 0 - pEval (round1Poly w) 0
      · by_cases h1 : (p : Int) ∣ pEval m 1 - pEval (round1Poly w) 1
        · exfalso
          have hG : (p : Int) ∣ (pEval (round1Poly w) 0 + pEval (round1Poly w) 1) - c :=
            int_dvd_sub_trans (int_dvd_sub_symm (int_dvd_sub_add h0 h1)) hmSum
          have hCube : cubeSum w = pEval (round1Poly w) 0 + pEval (round1Poly w) 1 := by
            rw [pEval_round1Poly, pEval_round1Poly]
            simp only [cubeSum]
            omega
          have hValid : sumcheckValid p d c w = true := by
            simp only [sumcheckValid, hS, Bool.true_and]
            exact congB_iff.mpr (hCube ▸ hG)
          rw [hV] at hValid
          cases hValid
        · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
    refine residue_filter_count_le _ (agree_count_le hp d m (round1Poly w) hmLen hgLen hNe) _ ?_
    intro ch hch
    simp only [List.nil_append, sumcheckLive, Bool.and_eq_true] at hch
    have hAgree := hch.2.2
    rw [← pEval_round1Poly] at hAgree
    exact hAgree
  | [(s₁, c₁)], h₀ =>
    simp only [List.cons_append, List.nil_append, sumcheckLive, sumcheckVerify, Bool.and_eq_true,
      Bool.not_eq_true'] at h₀
    obtain ⟨hDead, ⟨⟨hS, hR1⟩, hR2⟩, _⟩ := h₀
    have hDead' : congB p (pEval s₁ (fch p c₁))
        (bivEval w (fch p c₁) 0 + bivEval w (fch p c₁) 1) = false := by
      simpa [hS, hR1] using hDead
    simp only [scRound2Ok, Bool.and_eq_true, decide_eq_true_eq, congB_iff] at hR2
    obtain ⟨hmLen, hmSum⟩ := hR2
    have hgLen : (round2Poly (fch p c₁) w).length ≤ d + 1 :=
      round2Poly_length_le (d + 1) _ w (tableShapeOk_iff.mp hS).2
    have hNe : ∃ x : Int, ¬ (p : Int) ∣ pEval m x - pEval (round2Poly (fch p c₁) w) x := by
      by_cases h0 : (p : Int) ∣ pEval m 0 - pEval (round2Poly (fch p c₁) w) 0
      · by_cases h1 : (p : Int) ∣ pEval m 1 - pEval (round2Poly (fch p c₁) w) 1
        · exfalso
          have hG := int_dvd_sub_trans (int_dvd_sub_symm hmSum) (int_dvd_sub_add h0 h1)
          rw [pEval_round2Poly, pEval_round2Poly] at hG
          rw [congB_iff.mpr hG] at hDead'
          cases hDead'
        · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
    refine residue_filter_count_le _
      (agree_count_le hp d m (round2Poly (fch p c₁) w) hmLen hgLen hNe) _ ?_
    intro ch hch
    simp only [List.cons_append, List.nil_append, sumcheckLive, sumcheckVerify, Bool.and_eq_true,
      scFinalOk] at hch
    have hAgree := hch.2.2
    rw [← pEval_round2Poly] at hAgree
    exact hAgree
  | a :: b :: rest, h₀ =>
    exfalso
    cases rest with
    | nil => simp [sumcheckLive] at h₀
    | cons _ _ => simp [sumcheckLive] at h₀

/-- Two-round, two-variable sumcheck of individual degree `≤ d` over `F_p`, with hash range
    `p * k` and challenges obtained by reducing hash outputs modulo `p`. The statement is the
    claimed sum `c`; the committed opening and the witness are the coefficient table `w`. -/
def sumcheckSpec (p k d : Nat) (hp : PrimeNat p) (hk : 0 < k) :
    FsIopSpec Int (List (List Int)) (List (List Int)) (List Int) 2 (p * k) where
  hCPos := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hp.1) hk
  decodeWitness := id
  validWitness := sumcheckValid p d
  verifyIop := sumcheckVerify p d
  liveState := sumcheckLive p d
  badCardMax := d * k
  doomed_if_invalid := fun _ _ h => h
  accept_implies_live := fun c w tr hLen hv => by
    match tr, hLen with
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], _ => exact hv
    | _ :: _ :: _ :: _, h => simp at h
  flip_count_le := fun c w _ pref m => sumcheck_flip_count_le hp c w pref m

/-- Knowledge-soundness wrapper. `spec.invalidOpeningVariant` accepts exactly when `spec`
    accepts and the opened input does not decode to a valid witness, and it declares every
    statement false. Applying a false-statement soundness theorem to it bounds the event
    "verifier accepts and the opened witness is invalid" for the original `spec`. -/
def FsIopSpec.invalidOpeningVariant {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) :
    FsIopSpec Stmt OpenInput W Msg numRounds C where
  hCPos := spec.hCPos
  decodeWitness := spec.decodeWitness
  validWitness := fun _ _ => false
  verifyIop := fun stmt inp tr =>
    spec.verifyIop stmt inp tr && !spec.validWitness stmt (spec.decodeWitness inp)
  liveState := fun stmt w tr => spec.liveState stmt w tr && !spec.validWitness stmt w
  badCardMax := spec.badCardMax
  doomed_if_invalid := fun stmt w _ => by
    cases hv : spec.validWitness stmt w
    · simp [spec.doomed_if_invalid stmt w hv]
    · simp
  accept_implies_live := fun stmt inp tr hLen hv => by
    simp only [Bool.and_eq_true] at hv ⊢
    exact ⟨spec.accept_implies_live stmt inp tr hLen hv.1, hv.2⟩
  flip_count_le := fun stmt w r pref m => by
    cases hv : spec.validWitness stmt w
    · simpa using spec.flip_count_le stmt w r pref m
    · simp only [Bool.not_true, Bool.and_false]
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]
      exact Nat.zero_le _

theorem verifyFs_invalidOpeningVariant {Stmt OpenInput W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C)
    (H : FsDomain Stmt OpenInput Msg numRounds → Fin C)
    (stmt : Stmt) (π : FsProof OpenInput Msg C) :
    verifyFs spec.invalidOpeningVariant H stmt π =
      (verifyFs spec H stmt π &&
        !spec.validWitness stmt (spec.decodeWitness π.openInput)) := by
  unfold verifyFs
  cases buildFsTranscript H stmt π.anchor.1 0 [] π.messages with
  | none => simp
  | some tr => simp [FsIopSpec.invalidOpeningVariant, Bool.and_assoc]

/-- **Classical-ROM bound on "accept with an invalid opening" for any `FsIopSpec`.**
    The experiment `fsSoundnessDist spec.invalidOpeningVariant` outputs `true` exactly when the
    Fiat–Shamir verifier of `spec` accepts the adversary's proof and the opened input is not a
    valid witness (`verifyFs_invalidOpeningVariant`). No hypothesis on the statement. -/
theorem straightLine_fs_invalidOpening_ratProb {Stmt OpenInput W Msg : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) (stmt : Stmt)
    (adv : OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) (FsProof OpenInput Msg C))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((fsSoundnessDist spec.invalidOpeningVariant stmt adv hAdv).probEvent id)
      ⟨Q * (Q - 1) + Q * spec.badCardMax + (1 + numRounds * spec.badCardMax), C, spec.hCPos⟩ :=
  straightLine_fs_soundness_ratProb spec.invalidOpeningVariant stmt (fun _ => rfl) adv hAdv

/-- **Sumcheck with a flat hash commitment, classical ROM.** For every prime `p`, every `k ≥ 1`
    (hash range `p * k`), every degree bound `d`, every claimed sum `c` and every `Q`-query
    adversary, the probability that the Fiat–Shamir sumcheck verifier accepts while the opened
    coefficient table is not a degree-`≤ d` table summing to `c` is at most
    `(Q(Q-1) + Q·d·k + 1 + 2·d·k) / (p·k)`. -/
theorem sumcheck_flat_fs_invalidOpening_ratProb {p k d Q : Nat} (hp : PrimeNat p) (hk : 0 < k)
    (c : Int)
    (adv : OracleComp (FsDomain Int (List (List Int)) (List Int) 2) (Fin (p * k))
      (FsProof (List (List Int)) (List Int) (p * k)))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((fsSoundnessDist (sumcheckSpec p k d hp hk).invalidOpeningVariant c adv hAdv).probEvent id)
      ⟨Q * (Q - 1) + Q * (d * k) + (1 + 2 * (d * k)), p * k, (sumcheckSpec p k d hp hk).hCPos⟩ :=
  straightLine_fs_invalidOpening_ratProb (sumcheckSpec p k d hp hk) c adv hAdv

/-- The honest sumcheck messages pass every verifier check, whatever the challenges. -/
theorem sumcheck_honest_verify {p d : Nat} {c : Int} {w : List (List Int)}
    (hValid : sumcheckValid p d c w = true) (c₁ c₂ : Nat) :
    sumcheckVerify p d c w
      [(round1Poly w, c₁), (round2Poly (fch p c₁) w, c₂)] = true := by
  simp only [sumcheckValid, Bool.and_eq_true] at hValid
  obtain ⟨hS, hSum⟩ := hValid
  have hShape := tableShapeOk_iff.mp hS
  have hCube : cubeSum w = pEval (round1Poly w) 0 + pEval (round1Poly w) 1 := by
    rw [pEval_round1Poly, pEval_round1Poly]
    simp only [cubeSum]
    omega
  have h1 : scRound1Ok p d c (round1Poly w) = true := by
    simp only [scRound1Ok, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simpa [round1Poly] using hShape.1, hCube ▸ hSum⟩
  have h2 : scRound2Ok p d (round1Poly w) (fch p c₁) (round2Poly (fch p c₁) w) = true := by
    simp only [scRound2Ok, Bool.and_eq_true, decide_eq_true_eq, congB_iff]
    refine ⟨round2Poly_length_le (d + 1) _ w hShape.2, ?_⟩
    rw [pEval_round2Poly, pEval_round2Poly, pEval_round1Poly, Int.sub_self]
    exact Int.dvd_zero _
  have h3 : scFinalOk p w (fch p c₁) (round2Poly (fch p c₁) w) (fch p c₂) = true := by
    simp only [scFinalOk, congB_iff]
    rw [pEval_round2Poly, Int.sub_self]
    exact Int.dvd_zero _
  simp [sumcheckVerify, hS, h1, h2, h3]

/-- The honest Fiat–Shamir prover for `sumcheckSpec` against a fixed oracle `H`. -/
def sumcheckHonestProof (p k : Nat)
    (H : FsDomain Int (List (List Int)) (List Int) 2 → Fin (p * k))
    (c : Int) (w : List (List Int)) : FsProof (List (List Int)) (List Int) (p * k) :=
  let anchor := H (.commit w)
  let s₁ := round1Poly w
  let r₁ := fch p (H (.challenge c anchor.1 ⟨0, by decide⟩ [] s₁)).1
  ⟨anchor, w, [s₁, round2Poly r₁ w]⟩

/-- **Completeness (flat commitment).** For every oracle `H` and every valid table `w`, the
    honest proof verifies. -/
theorem sumcheck_flat_completeness {p k d : Nat} (hp : PrimeNat p) (hk : 0 < k)
    (H : FsDomain Int (List (List Int)) (List Int) 2 → Fin (p * k))
    (c : Int) (w : List (List Int)) (hValid : sumcheckValid p d c w = true) :
    verifyFs (sumcheckSpec p k d hp hk) H c (sumcheckHonestProof p k H c w) = true := by
  simp [verifyFs, sumcheckHonestProof, buildFsTranscript, sumcheckSpec,
    sumcheck_honest_verify hValid]

/-- State-dependent bad set of a fresh Fiat–Shamir challenge query: the answers that flip the
    round-by-round state of the witness committed under the query's anchor in the current
    cache `log`. Commitment queries have an empty bad set. -/
def fsChallengeBadAt {Stmt OpenInput W Msg : Type} [DecidableEq Stmt] {numRounds C : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) (stmt : Stmt)
    (log : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)) :
    FsDomain Stmt OpenInput Msg numRounds → Fin C → Bool
  | .commit _, _ => false
  | .challenge s anchor r pref m, y =>
    (s == stmt) &&
    match findCommitByAnchor anchor log with
    | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
    | none => false

/-- **State-restoration bound for any `FsIopSpec` (classical ROM).** A `Q`-query adversary may
    query partial transcripts `(anchor, round, prefix, message)` in any order and as often as it
    likes. The probability that some fresh challenge lands in the bad set of the witness
    committed under its anchor at that moment is at most `Q * badCardMax / C`. -/
theorem fs_stateRestoration_ratProb {Stmt OpenInput W Msg α : Type}
    [DecidableEq Stmt] [DecidableEq OpenInput] [DecidableEq Msg]
    {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) (stmt : Stmt)
    (adv : OracleComp (FsDomain Stmt OpenInput Msg numRounds) (Fin C) α)
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil spec.hCPos) adv hAdv []).probEvent
        (fun x => anyFreshHit (fsChallengeBadAt spec stmt) x.2))
      ⟨Q * spec.badCardMax, C, spec.hCPos⟩ := by
  have hGen := stateRestoration_freshHit_ratProb (finRangeList C)
    (finRangeList_ne_nil spec.hCPos) (fsChallengeBadAt spec stmt) spec.badCardMax
    (fun log q _ => by
      cases q with
      | commit inp =>
        rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [fsChallengeBadAt])]
        exact Nat.zero_le _
      | challenge s anchor r pref m =>
        by_cases hs : s = stmt
        · subst hs
          cases hFind : findCommitByAnchor anchor log with
          | none =>
            rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [fsChallengeBadAt, hFind])]
            exact Nat.zero_le _
          | some inp =>
            have hLe := spec.flip_count_le s (spec.decodeWitness inp) r pref m
            have hEq : fsChallengeBadAt spec s log (.challenge s anchor r pref m) =
                fun ch => !spec.liveState s (spec.decodeWitness inp) pref &&
                  spec.liveState s (spec.decodeWitness inp) (pref ++ [(m, ch.1)]) := by
              funext ch
              simp [fsChallengeBadAt, hFind, FsIopSpec.isBadChallenge]
            rw [hEq]
            exact hLe
        · rw [List.filter_eq_nil_iff.mpr (fun _ _ => by
            simp [fsChallengeBadAt, beq_eq_false_iff_ne.mpr hs])]
          exact Nat.zero_le _)
    adv hAdv
  simpa [finRangeList_length] using hGen

/-- **State-restoration bound for the sumcheck: the `Q * d / p` term.** Against the two-round
    sumcheck over `F_p` with hash range `p * k`, the probability that any of at most `Q` queries
    draws a fresh challenge at which a wrong round polynomial agrees with the true one for the
    table committed under the query's anchor is at most `Q * d / p`. -/
theorem sumcheck_stateRestoration_ratProb {α : Type} {p k d Q : Nat}
    (hp : PrimeNat p) (hk : 0 < k) (c : Int)
    (adv : OracleComp (FsDomain Int (List (List Int)) (List Int) 2) (Fin (p * k)) α)
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList (p * k))
          (finRangeList_ne_nil (sumcheckSpec p k d hp hk).hCPos) adv hAdv []).probEvent
        (fun x => anyFreshHit (fsChallengeBadAt (sumcheckSpec p k d hp hk) c) x.2))
      ⟨Q * d, p, Nat.lt_of_lt_of_le (by decide) hp.1⟩ := by
  refine RatProb.le_trans (fs_stateRestoration_ratProb (sumcheckSpec p k d hp hk) c adv hAdv) ?_
  show Q * (d * k) * p ≤ Q * d * (p * k)
  exact Nat.le_of_eq (by ac_rfl)

/-! ## 12. Two-Leaf Merkle Commitment Hashed by the Same Classical Random Oracle -/

/-- Hash inputs of a two-leaf Merkle tree: a leaf, or an inner node holding two child digests. -/
inductive MerkleNode (Leaf : Type) : Type where
  | leaf (l : Leaf)
  | inner (dl dr : Nat)
  deriving DecidableEq, Repr

/-- Oracle domain of the Merkle-committed protocol: the commitment slot of `FsDomain` carries
    Merkle nodes, so leaf hashes, the node hash and the Fiat–Shamir challenges are all answered
    by one random oracle. -/
abbrev MerkleFsDomain (Stmt Leaf Msg : Type) (numRounds : Nat) : Type :=
  FsDomain Stmt (MerkleNode Leaf) Msg numRounds

/-- Fiat–Shamir round loop of the Merkle-committed verifier, with challenges bound to `root`. -/
def merkleRoundsComp {Stmt Leaf Msg : Type} {numRounds C : Nat}
    (fin : List (Msg × Nat) → Bool) (stmt : Stmt) (root : Nat) :
    Nat → List (Msg × Nat) → List Msg →
    OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C) Bool
  | _, pref, [] => .pure (fin pref)
  | cur, pref, m :: ms =>
    if hLt : cur < numRounds then
      .query (.challenge stmt root ⟨cur, hLt⟩ pref m) fun ch =>
        merkleRoundsComp fin stmt root (cur + 1) (pref ++ [(m, ch.1)]) ms
    else
      .pure false

/-- Verifier of the Merkle-committed Fiat–Shamir protocol. The proof opens both leaves; the
    verifier hashes each leaf, hashes the two digests, compares the result with the claimed
    root, and then runs the Fiat–Shamir rounds bound to that root (`numRounds + 3` queries). -/
def merkleVerifyComp {Stmt Leaf W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C)
    (stmt : Stmt) (π : FsProof (Leaf × Leaf) Msg C) :
    OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C) Bool :=
  if π.messages.length == numRounds then
    .query (.commit (.leaf π.openInput.1)) fun da =>
    .query (.commit (.leaf π.openInput.2)) fun db =>
    .query (.commit (.inner da.1 db.1)) fun root =>
      if root == π.anchor then
        merkleRoundsComp (spec.verifyIop stmt π.openInput) stmt π.anchor.1 0 [] π.messages
      else
        .pure false
  else
    .pure false

theorem merkleRoundsComp_bounded {Stmt Leaf Msg : Type} {numRounds C : Nat}
    (fin : List (Msg × Nat) → Bool) (stmt : Stmt) (root : Nat) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg),
      QueryBounded ms.length
        (merkleRoundsComp (Leaf := Leaf) (numRounds := numRounds) (C := C) fin stmt root cur pref ms)
  | _, _, [] => trivial
  | cur, pref, m :: ms => by
    simp only [merkleRoundsComp, List.length_cons]
    by_cases hLt : cur < numRounds
    · simp only [hLt, ↓reduceDIte]
      exact fun ch => merkleRoundsComp_bounded fin stmt root (cur + 1) (pref ++ [(m, ch.1)]) ms
    · simp [hLt, QueryBounded]

theorem merkleVerifyComp_bounded {Stmt Leaf W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C)
    (stmt : Stmt) (π : FsProof (Leaf × Leaf) Msg C) :
    QueryBounded (numRounds + 3) (merkleVerifyComp spec stmt π) := by
  unfold merkleVerifyComp
  by_cases hLen : π.messages.length = numRounds
  · simp only [beq_iff_eq.mpr hLen, ↓reduceIte]
    intro da db root
    by_cases hEq : root = π.anchor
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      simpa only [hLen] using
        merkleRoundsComp_bounded (spec.verifyIop stmt π.openInput) stmt π.anchor.1 0 [] π.messages
    · simp [beq_eq_false_iff_ne.mpr hEq, QueryBounded]
  · simp only [beq_eq_false_iff_ne.mpr hLen, Bool.false_eq_true, ↓reduceIte, QueryBounded]

/-- The whole experiment as one oracle computation: run the adversary, then the verifier on its
    output, and return the proof together with the verdict. -/
def merkleFsExperiment {Stmt Leaf W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (adv : OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)
      (FsProof (Leaf × Leaf) Msg C)) :
    OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)
      (FsProof (Leaf × Leaf) Msg C × Bool) :=
  adv.bind fun π => (merkleVerifyComp spec stmt π).bind fun b => .pure (π, b)

theorem merkleFsExperiment_bounded {Stmt Leaf W Msg : Type} {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (adv : OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)
      (FsProof (Leaf × Leaf) Msg C))
    (hAdv : QueryBounded Q adv) :
    QueryBounded (Q + (numRounds + 3)) (merkleFsExperiment spec stmt adv) :=
  queryBounded_bind _ (fun π =>
    queryBounded_bind (V := 0) _ (fun _ => by simp [QueryBounded])
      (merkleVerifyComp spec stmt π) (merkleVerifyComp_bounded spec stmt π)) adv hAdv

/-- Digests that a query commits to having seen: the children of an inner node, and the root a
    challenge query is bound to. -/
def digestMentions {Stmt Leaf Msg : Type} {numRounds : Nat} :
    MerkleFsDomain Stmt Leaf Msg numRounds → List Nat
  | .commit (.leaf _) => []
  | .commit (.inner dl dr) => [dl, dr]
  | .challenge _ root _ _ _ => [root]

/-- Most recent query in the cache whose answer is the digest `d`. -/
def findKeyByDigest {Dom : Type} {C : Nat} (d : Nat) : ROLog Dom (Fin C) → Option Dom
  | [] => none
  | (q, y) :: rest => if y.1 == d then some q else findKeyByDigest d rest

/-- Straight-line extractor: read the two leaves under `root` off the query cache. -/
def merkleExtract {Stmt Leaf Msg : Type} {numRounds C : Nat} (root : Nat)
    (log : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)) : Option (Leaf × Leaf) :=
  match findKeyByDigest root log with
  | some (.commit (.inner dl dr)) =>
    match findKeyByDigest dl log, findKeyByDigest dr log with
    | some (.commit (.leaf a)), some (.commit (.leaf b)) => some (a, b)
    | _, _ => none
  | _ => none

/-- Bad set of a fresh query given the cache `rest`: for a challenge query on `stmt`, the
    answers that flip the round-by-round state of the witness extracted under its root. -/
def merkleFlipHead {Stmt Leaf W Msg : Type} [DecidableEq Stmt] {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (rest : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)) :
    MerkleFsDomain Stmt Leaf Msg numRounds → Fin C → Bool
  | .commit _, _ => false
  | .challenge s root r pref m, y =>
    (s == stmt) &&
    match merkleExtract root rest with
    | some ab => spec.isBadChallenge stmt (spec.decodeWitness ab) r pref m y
    | none => false

/-- Bad event on a query cache (newest entry first): some fresh answer repeated an earlier
    answer, or equalled a digest already mentioned by an earlier query, or landed in the
    challenge bad set `merkleFlipHead`. -/
def merkleBadLog {Stmt Leaf W Msg : Type} [DecidableEq Stmt] {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt) :
    ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C) → Bool
  | [] => false
  | (q, y) :: rest =>
    rest.any (fun e => e.2 == y) ||
    rest.any (fun e => (digestMentions e.1).any (· == y.1)) ||
    merkleFlipHead spec stmt rest q y ||
    merkleBadLog spec stmt rest

theorem filter_fin_val_any_le {C : Nat} (ns : List Nat) :
    ((finRangeList C).filter (fun y : Fin C => ns.any (· == y.1))).length ≤ ns.length := by
  let finNs : List (Fin C) := ns.filterMap (fun a => if ha : a < C then some ⟨a, ha⟩ else none)
  have hFinLen : finNs.length ≤ ns.length := List.length_filterMap_le _ _
  have hImp : ∀ y : Fin C, ns.any (· == y.1) = true → finNs.any (· == y) = true := by
    intro y hy
    simp only [List.any_eq_true, beq_iff_eq] at hy
    rcases hy with ⟨a, haMem, rfl⟩
    exact List.any_eq_true.mpr
      ⟨y, List.mem_filterMap.mpr ⟨y.1, haMem, by simp [y.2]⟩, beq_self_eq_true y⟩
  have h1 := filter_imp_le (finRangeList C) hImp
  have h2 := filter_mem_length_le_of_nodup (finRangeList_nodup C) finNs
  omega

private theorem merkleBadLog_step_hits {Stmt Leaf W Msg : Type}
    [DecidableEq Stmt] [DecidableEq Leaf] [DecidableEq Msg] {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (q : MerkleFsDomain Stmt Leaf Msg numRounds)
    (log : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)) (L : Nat)
    (hGood : merkleBadLog spec stmt log = false)
    (_hFresh : roLookup q log = none)
    (hLen : log.length ≤ L) :
    ((finRangeList C).filter (fun y => merkleBadLog spec stmt ((q, y) :: log))).length ≤
      2 * 2 * L + spec.badCardMax := by
  have hEqPred : (fun y : Fin C => merkleBadLog spec stmt ((q, y) :: log)) =
      (fun y => (log.any (fun e => e.2 == y) ||
        log.any (fun e => (digestMentions e.1).any (· == y.1))) ||
        merkleFlipHead spec stmt log q y) := by
    funext y
    simp only [merkleBadLog, hGood, Bool.or_false]
  rw [hEqPred]
  have hSplit₁ := filter_or_le
    (fun y : Fin C => log.any (fun e => e.2 == y) ||
      log.any (fun e => (digestMentions e.1).any (· == y.1)))
    (fun y : Fin C => merkleFlipHead spec stmt log q y) (finRangeList C)
  have hSplit₂ := filter_or_le
    (fun y : Fin C => log.any (fun e => e.2 == y))
    (fun y : Fin C => log.any (fun e => (digestMentions e.1).any (· == y.1))) (finRangeList C)
  have hCollLe : ((finRangeList C).filter (fun y : Fin C => log.any (fun e => e.2 == y))).length
      ≤ L := by
    have hImp : ∀ y : Fin C, log.any (fun e => e.2 == y) = true →
        (log.map Prod.snd).any (· == y) = true := by
      intro y hy
      simp only [List.any_eq_true, beq_iff_eq] at hy
      rcases hy with ⟨e, hMem, rfl⟩
      exact List.any_eq_true.mpr ⟨e.2, List.mem_map.mpr ⟨e, hMem, rfl⟩, beq_self_eq_true _⟩
    have h1 := filter_imp_le (finRangeList C) hImp
    have h2 := filter_mem_length_le_of_nodup (finRangeList_nodup C) (log.map Prod.snd)
    simp only [List.length_map] at h2
    omega
  have hMentLe : ((finRangeList C).filter
      (fun y : Fin C => log.any (fun e => (digestMentions e.1).any (· == y.1)))).length
      ≤ 2 * L := by
    let ns : List Nat := log.flatMap (fun e => digestMentions e.1)
    have hNsLen : ∀ (l : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)),
        (l.flatMap (fun e => digestMentions e.1)).length ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        have hE : (digestMentions e.1).length ≤ 2 := by
          rcases e with ⟨k, _⟩
          cases k with
          | commit n => cases n <;> simp [digestMentions]
          | challenge _ _ _ _ _ => simp [digestMentions]
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    have hImp : ∀ y : Fin C, log.any (fun e => (digestMentions e.1).any (· == y.1)) = true →
        ns.any (· == y.1) = true := by
      intro y hy
      simp only [List.any_eq_true, beq_iff_eq] at hy
      rcases hy with ⟨e, hMem, a, haMem, haEq⟩
      exact List.any_eq_true.mpr
        ⟨a, List.mem_flatMap.mpr ⟨e, hMem, haMem⟩, by simp [haEq]⟩
    have h1 := filter_imp_le (finRangeList C) hImp
    have h2 := filter_fin_val_any_le (C := C) ns
    have h3 : ns.length ≤ 2 * log.length := hNsLen log
    omega
  have hFlipLe : ((finRangeList C).filter
      (fun y : Fin C => merkleFlipHead spec stmt log q y)).length ≤ spec.badCardMax := by
    cases q with
    | commit n =>
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [merkleFlipHead])]
      exact Nat.zero_le _
    | challenge s root r pref m =>
      by_cases hs : s = stmt
      · subst hs
        cases hExt : merkleExtract root log with
        | none =>
          rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [merkleFlipHead, hExt])]
          exact Nat.zero_le _
        | some ab =>
          have hLe := spec.flip_count_le s (spec.decodeWitness ab) r pref m
          have hEq : (fun y : Fin C => merkleFlipHead spec s log (.challenge s root r pref m) y) =
              fun ch => !spec.liveState s (spec.decodeWitness ab) pref &&
                spec.liveState s (spec.decodeWitness ab) (pref ++ [(m, ch.1)]) := by
            funext ch
            simp [merkleFlipHead, hExt, FsIopSpec.isBadChallenge]
          rw [hEq]
          exact hLe
      · rw [List.filter_eq_nil_iff.mpr (fun _ _ => by
          simp [merkleFlipHead, beq_eq_false_iff_ne.mpr hs])]
        exact Nat.zero_le _
  omega

private theorem merkleBadLog_suffix {Stmt Leaf W Msg : Type} [DecidableEq Stmt]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt) :
    ∀ (s t : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)),
      merkleBadLog spec stmt (s ++ t) = false → merkleBadLog spec stmt t = false
  | [], _, h => h
  | (_, _) :: s, t, h => by
    simp only [List.cons_append, merkleBadLog, Bool.or_eq_false_iff] at h
    exact merkleBadLog_suffix spec stmt s t h.2

/-- In a cache that is not bad, an entry whose answer is mentioned by a query lying in the
    suffix `t` (the older part) itself lies in `t`: digests are produced before they are used. -/
private theorem merkle_mention_older {Stmt Leaf W Msg : Type} [DecidableEq Stmt]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (k : MerkleFsDomain Stmt Leaf Msg numRounds) (v : Fin C)
    (q : MerkleFsDomain Stmt Leaf Msg numRounds) (y : Fin C)
    (hMent : y.1 ∈ digestMentions k) :
    ∀ (s t : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)),
      merkleBadLog spec stmt (s ++ t) = false → (k, v) ∈ t → (q, y) ∈ s ++ t → (q, y) ∈ t
  | [], _, _, _, hMem => hMem
  | (q', y') :: s, t, hBad, hK, hMem => by
    simp only [List.cons_append, merkleBadLog, Bool.or_eq_false_iff] at hBad
    obtain ⟨⟨⟨_, hNoMent⟩, _⟩, hRest⟩ := hBad
    rcases List.mem_cons.mp hMem with hEq | hIn
    · exfalso
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hTrue : (s ++ t).any (fun e => (digestMentions e.1).any (· == y.1)) = true :=
        List.any_eq_true.mpr ⟨(k, v), List.mem_append_right s hK,
          List.any_eq_true.mpr ⟨y.1, hMent, beq_self_eq_true _⟩⟩
      rw [hNoMent] at hTrue
      cases hTrue
    · exact merkle_mention_older spec stmt k v q y hMent s t hRest hK hIn

private theorem findKeyByDigest_of_mem {Stmt Leaf W Msg : Type} [DecidableEq Stmt]
    {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (q : MerkleFsDomain Stmt Leaf Msg numRounds) (y : Fin C) :
    ∀ (log : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)),
      merkleBadLog spec stmt log = false → (q, y) ∈ log → findKeyByDigest y.1 log = some q
  | [], _, h => by cases h
  | (q', y') :: rest, hBad, hMem => by
    simp only [merkleBadLog, Bool.or_eq_false_iff] at hBad
    obtain ⟨⟨⟨hNoColl, _⟩, _⟩, hRest⟩ := hBad
    simp only [findKeyByDigest]
    rcases List.mem_cons.mp hMem with hEq | hIn
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      simp
    · by_cases hy : y'.1 = y.1
      · exfalso
        have hyEq : y' = y := Fin.ext hy
        subst hyEq
        have hTrue : rest.any (fun e => e.2 == y') = true :=
          List.any_eq_true.mpr ⟨(q, y'), hIn, by simp⟩
        rw [hNoColl] at hTrue
        cases hTrue
      · simp only [beq_eq_false_iff_ne.mpr hy, Bool.false_eq_true, ↓reduceIte]
        exact findKeyByDigest_of_mem spec stmt q y rest hRest hIn

/-- An accepting run of the round loop from a dead state passes through a challenge entry of
    the final cache that flipped the state. -/
private theorem merkleRounds_flip {Stmt Leaf W Msg : Type}
    [DecidableEq Stmt] [DecidableEq Leaf] [DecidableEq Msg] {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (inp : Leaf × Leaf) (root : Nat) :
    ∀ (cur : Nat) (pref : List (Msg × Nat)) (ms : List Msg)
      (log lf : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)),
      pref.length + ms.length = numRounds →
      RunsTo (merkleRoundsComp (spec.verifyIop stmt inp) stmt root cur pref ms) log true lf →
      spec.liveState stmt (spec.decodeWitness inp) pref = false →
      ∃ (r : Fin numRounds) (pref' : List (Msg × Nat)) (m : Msg) (ch : Fin C),
        ((FsDomain.challenge stmt root r pref' m : MerkleFsDomain Stmt Leaf Msg numRounds), ch) ∈ lf ∧
        spec.isBadChallenge stmt (spec.decodeWitness inp) r pref' m ch = true
  | _, pref, [], _, _, hLen, hRun, hDead => by
    exfalso
    simp only [merkleRoundsComp, RunsTo] at hRun
    have hLive := spec.accept_implies_live stmt inp pref (by simpa using hLen) hRun.1.symm
    rw [hDead] at hLive
    cases hLive
  | cur, pref, m :: ms, _, lf, hLen, hRun, hDead => by
    simp only [merkleRoundsComp] at hRun
    by_cases hLt : cur < numRounds
    · simp only [hLt, ↓reduceDIte] at hRun
      obtain ⟨ch, log', hMem, hNext⟩ := runsTo_query hRun
      by_cases hLive : spec.liveState stmt (spec.decodeWitness inp) (pref ++ [(m, ch.1)]) = true
      · exact ⟨⟨cur, hLt⟩, pref, m, ch, hMem, by simp [FsIopSpec.isBadChallenge, hDead, hLive]⟩
      · exact merkleRounds_flip spec stmt inp root (cur + 1) _ ms log' lf
          (by simp at hLen ⊢; omega) hNext (Bool.eq_false_iff.mpr hLive)
    · simp only [hLt, ↓reduceDIte, RunsTo] at hRun
      cases hRun.1

/-- Deterministic core: if the Merkle verifier accepts a proof whose opened leaves do not decode
    to a valid witness, the final query cache is bad. -/
private theorem merkle_accept_invalid_bad {Stmt Leaf W Msg : Type}
    [DecidableEq Stmt] [DecidableEq Leaf] [DecidableEq Msg] {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (π : FsProof (Leaf × Leaf) Msg C)
    (l₁ lf : ROLog (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C))
    (hRun : RunsTo (merkleVerifyComp spec stmt π) l₁ true lf)
    (hInv : spec.validWitness stmt (spec.decodeWitness π.openInput) = false) :
    merkleBadLog spec stmt lf = true := by
  cases hBad : merkleBadLog spec stmt lf with
  | true => rfl
  | false =>
    exfalso
    unfold merkleVerifyComp at hRun
    by_cases hLen : π.messages.length = numRounds
    · simp only [beq_iff_eq.mpr hLen, ↓reduceIte] at hRun
      obtain ⟨da, _, hA, hRun⟩ := runsTo_query hRun
      obtain ⟨db, _, hB, hRun⟩ := runsTo_query hRun
      obtain ⟨root, _, hN, hRun⟩ := runsTo_query hRun
      by_cases hRoot : root = π.anchor
      · subst hRoot
        simp only [beq_self_eq_true, ↓reduceIte] at hRun
        obtain ⟨r, pref, m, ch, hC, hFlip⟩ := merkleRounds_flip spec stmt π.openInput π.anchor.1 0 []
          π.messages _ lf (by simpa using hLen) hRun (spec.doomed_if_invalid stmt _ hInv)
        obtain ⟨s, t, hSplit⟩ := List.append_of_mem hC
        rw [hSplit] at hBad hA hB hN
        have hBadCt := merkleBadLog_suffix spec stmt s _ hBad
        have hN' := merkle_mention_older spec stmt _ ch _ π.anchor (by simp [digestMentions])
          s _ hBad List.mem_cons_self hN
        have hNt : ((FsDomain.commit (.inner da.1 db.1) :
            MerkleFsDomain Stmt Leaf Msg numRounds), π.anchor) ∈ t := by
          rcases List.mem_cons.mp hN' with h | h
          · cases (Prod.mk.inj h).1
          · exact h
        have hLf : s ++ ((FsDomain.challenge stmt π.anchor.1 r pref m :
            MerkleFsDomain Stmt Leaf Msg numRounds), ch) :: t =
            (s ++ [((FsDomain.challenge stmt π.anchor.1 r pref m :
              MerkleFsDomain Stmt Leaf Msg numRounds), ch)]) ++ t := by simp
        rw [hLf] at hBad hA hB
        have hAt := merkle_mention_older spec stmt _ π.anchor _ da (by simp [digestMentions])
          _ t hBad hNt hA
        have hBt := merkle_mention_older spec stmt _ π.anchor _ db (by simp [digestMentions])
          _ t hBad hNt hB
        simp only [merkleBadLog, Bool.or_eq_false_iff] at hBadCt
        obtain ⟨⟨_, hFlipF⟩, hBadt⟩ := hBadCt
        have e₁ := findKeyByDigest_of_mem spec stmt _ π.anchor t hBadt hNt
        have e₂ := findKeyByDigest_of_mem spec stmt _ da t hBadt hAt
        have e₃ := findKeyByDigest_of_mem spec stmt _ db t hBadt hBt
        have hExt : merkleExtract π.anchor.1 t = some π.openInput := by
          simp [merkleExtract, e₁, e₂, e₃]
        simp [merkleFlipHead, hExt, hFlip] at hFlipF
      · simp only [beq_eq_false_iff_ne.mpr hRoot, Bool.false_eq_true, ↓reduceIte, RunsTo] at hRun
        cases hRun.1
    · simp only [beq_eq_false_iff_ne.mpr hLen, Bool.false_eq_true, ↓reduceIte, RunsTo] at hRun
      cases hRun.1

/-- **Merkle-committed Fiat–Shamir, classical ROM: "accept with an invalid opening" bound.**
    For every `FsIopSpec` whose opening is a pair of leaves, every statement and every `Q`-query
    adversary against one lazily-sampled random oracle that answers leaf hashes, the node hash
    and the round challenges, the probability that `merkleVerifyComp` accepts while the opened
    leaves do not decode to a valid witness is at most
    `(2·T·(T-1) + T·badCardMax) / C` with `T = Q + numRounds + 3` (adversary plus verifier
    queries). -/
theorem merkle_fs_invalidOpening_ratProb {Stmt Leaf W Msg : Type}
    [DecidableEq Stmt] [DecidableEq Leaf] [DecidableEq Msg] {numRounds C Q : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C) (stmt : Stmt)
    (adv : OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C)
      (FsProof (Leaf × Leaf) Msg C))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil spec.hCPos)
          (merkleFsExperiment spec stmt adv)
          (merkleFsExperiment_bounded spec stmt adv hAdv) []).probEvent
        (fun x => x.1.2 && !spec.validWitness stmt (spec.decodeWitness x.1.1.openInput)))
      ⟨2 * (Q + (numRounds + 3)) * (Q + (numRounds + 3) - 1) +
          (Q + (numRounds + 3)) * spec.badCardMax, C, spec.hCPos⟩ := by
  have hBadBound := runOracleCompRO_bad_bound (finRangeList C) (finRangeList_ne_nil spec.hCPos)
    (merkleBadLog spec stmt) 2 spec.badCardMax (merkleBadLog_step_hits spec stmt)
    (merkleFsExperiment spec stmt adv) (merkleFsExperiment_bounded spec stmt adv hAdv)
    [] 0 (Nat.le_refl 0)
  simp only [merkleBadLog, Bool.false_eq_true, ↓reduceIte, finRangeList_length,
    Nat.mul_zero, Nat.zero_add] at hBadBound
  refine RatProb.le_trans (FinDist.probEvent_le_of_imp _ _ _ ?_) hBadBound
  intro x hx hEv
  show merkleBadLog spec stmt x.2 = true
  have hRun := runOracleCompRO_support _ _ _ _ [] x hx
  obtain ⟨π, l₁, _, hRun₂⟩ := runsTo_bind _ adv [] x.1 x.2 hRun
  obtain ⟨b, l₂, hV, hPure⟩ := runsTo_bind _ (merkleVerifyComp spec stmt π) l₁ x.1 x.2 hRun₂
  simp only [RunsTo] at hPure
  obtain ⟨hx₁, hl₂⟩ := hPure
  rw [hx₁] at hEv
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hEv
  obtain ⟨hb, hInv⟩ := hEv
  subst hb
  rw [← hl₂] at hV
  exact merkle_accept_invalid_bad spec stmt π l₁ x.2 hV hInv

/-! ## 13. Sumcheck with the Merkle-Committed Opening: Closed Bound, Completeness, Falsifiers -/

/-- Re-read the opening through `f`: the same IOP over a differently shaped opened input. -/
def FsIopSpec.comapOpen {Stmt OpenInput O' W Msg : Type} {numRounds C : Nat}
    (f : O' → OpenInput) (spec : FsIopSpec Stmt OpenInput W Msg numRounds C) :
    FsIopSpec Stmt O' W Msg numRounds C where
  hCPos := spec.hCPos
  decodeWitness := fun inp => spec.decodeWitness (f inp)
  validWitness := spec.validWitness
  verifyIop := fun stmt inp tr => spec.verifyIop stmt (f inp) tr
  liveState := spec.liveState
  badCardMax := spec.badCardMax
  doomed_if_invalid := spec.doomed_if_invalid
  accept_implies_live := fun stmt inp tr hLen hv =>
    spec.accept_implies_live stmt (f inp) tr hLen hv
  flip_count_le := spec.flip_count_le

/-- `sumcheckSpec` with the coefficient table split into two Merkle leaves (two blocks of
    rows); the table is their concatenation. -/
def sumcheckMerkleSpec (p k d : Nat) (hp : PrimeNat p) (hk : 0 < k) :
    FsIopSpec Int (List (List Int) × List (List Int)) (List (List Int)) (List Int) 2 (p * k) :=
  (sumcheckSpec p k d hp hk).comapOpen (fun ab => ab.1 ++ ab.2)

/-- **Sumcheck + two-leaf Merkle commitment + Fiat–Shamir, classical ROM.** For every prime
    `p`, every `k ≥ 1` (hash range `p * k`), every degree bound `d`, every claimed sum `c` and
    every `Q`-query adversary, the probability that the verifier accepts while the opened leaves
    do not concatenate to a degree-`≤ d` coefficient table summing to `c` modulo `p` is at most
    `(2·(Q+5)·(Q+4) + (Q+5)·d·k) / (p·k)`. -/
theorem sumcheck_merkle_fs_invalidOpening_ratProb {p k d Q : Nat} (hp : PrimeNat p) (hk : 0 < k)
    (c : Int)
    (adv : OracleComp (MerkleFsDomain Int (List (List Int)) (List Int) 2) (Fin (p * k))
      (FsProof (List (List Int) × List (List Int)) (List Int) (p * k)))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList (p * k))
          (finRangeList_ne_nil (sumcheckMerkleSpec p k d hp hk).hCPos)
          (merkleFsExperiment (sumcheckMerkleSpec p k d hp hk) c adv)
          (merkleFsExperiment_bounded (sumcheckMerkleSpec p k d hp hk) c adv hAdv) []).probEvent
        (fun x => x.1.2 && !sumcheckValid p d c (x.1.1.openInput.1 ++ x.1.1.openInput.2)))
      ⟨2 * (Q + 5) * (Q + 5 - 1) + (Q + 5) * (d * k), p * k,
        (sumcheckMerkleSpec p k d hp hk).hCPos⟩ :=
  merkle_fs_invalidOpening_ratProb (sumcheckMerkleSpec p k d hp hk) c adv hAdv

theorem primeNat_p61 : PrimeNat p61 := ⟨by decide, p61_isPrime⟩

/-- The bound of `sumcheck_merkle_fs_invalidOpening_ratProb` at the 61-bit prime `p61`, with
    hash range equal to the field (`k = 1`). -/
theorem sumcheck_merkle_fs_invalidOpening_p61 {d Q : Nat} (c : Int)
    (adv : OracleComp (MerkleFsDomain Int (List (List Int)) (List Int) 2) (Fin (p61 * 1))
      (FsProof (List (List Int) × List (List Int)) (List Int) (p61 * 1)))
    (hAdv : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList (p61 * 1))
          (finRangeList_ne_nil (sumcheckMerkleSpec p61 1 d primeNat_p61 Nat.one_pos).hCPos)
          (merkleFsExperiment (sumcheckMerkleSpec p61 1 d primeNat_p61 Nat.one_pos) c adv)
          (merkleFsExperiment_bounded
            (sumcheckMerkleSpec p61 1 d primeNat_p61 Nat.one_pos) c adv hAdv) []).probEvent
        (fun x => x.1.2 && !sumcheckValid p61 d c (x.1.1.openInput.1 ++ x.1.1.openInput.2)))
      ⟨2 * (Q + 5) * (Q + 4) + (Q + 5) * d, p61, by decide⟩ := by
  have h := sumcheck_merkle_fs_invalidOpening_ratProb (d := d) primeNat_p61 Nat.one_pos c adv hAdv
  refine RatProb.le_trans h ?_
  show (2 * (Q + 5) * (Q + 5 - 1) + (Q + 5) * (d * 1)) * p61 ≤
    (2 * (Q + 5) * (Q + 4) + (Q + 5) * d) * (p61 * 1)
  rw [Nat.mul_one, Nat.mul_one]
  exact Nat.le_refl _

/-- The honest prover of the Merkle-committed sumcheck against a fixed oracle `H`, for a table
    split into leaves `a` and `b`. -/
def sumcheckMerkleHonestProof (p k : Nat)
    (H : MerkleFsDomain Int (List (List Int)) (List Int) 2 → Fin (p * k))
    (c : Int) (a b : List (List Int)) :
    FsProof (List (List Int) × List (List Int)) (List Int) (p * k) :=
  let root := H (.commit (.inner (H (.commit (.leaf a))).1 (H (.commit (.leaf b))).1))
  let s₁ := round1Poly (a ++ b)
  let r₁ := fch p (H (.challenge c root.1 ⟨0, by decide⟩ [] s₁)).1
  ⟨root, (a, b), [s₁, round2Poly r₁ (a ++ b)]⟩

/-- **Completeness (Merkle commitment).** For every oracle `H` and every table `a ++ b` valid
    for the claim `c`, the verifier accepts the honest proof. -/
theorem sumcheck_merkle_completeness {p k d : Nat} (hp : PrimeNat p) (hk : 0 < k)
    (H : MerkleFsDomain Int (List (List Int)) (List Int) 2 → Fin (p * k))
    (c : Int) (a b : List (List Int)) (hValid : sumcheckValid p d c (a ++ b) = true) :
    evalOracleComp H (merkleVerifyComp (sumcheckMerkleSpec p k d hp hk) c
      (sumcheckMerkleHonestProof p k H c a b)) = true := by
  simp [merkleVerifyComp, sumcheckMerkleHonestProof, merkleRoundsComp, evalOracleComp,
    sumcheckMerkleSpec, FsIopSpec.comapOpen, sumcheckSpec, sumcheck_honest_verify hValid]

theorem primeNat_seven : PrimeNat 7 :=
  ⟨by decide, fun m hm =>
    (by decide : ∀ m, m ≤ 7 → m ∣ 7 → m = 1 ∨ m = 7) m (Nat.le_of_dvd (by decide) hm) hm⟩

/-- Concrete completeness check over `F_7`: for `w = 1 + 2·x₂ + 3·x₁ + 4·x₁·x₂` (sum `18` over
    `{0,1}²`) the honest proof verifies for the claim `18` and the same messages are rejected
    for the claim `19`, against the constant oracle `3`. -/
#tooth tooth_sumcheck_honest_accepts_true_claim_only :
    let H : FsDomain Int (List (List Int)) (List Int) 2 → Fin (7 * 1) := fun _ => ⟨3, by decide⟩
    let spec := sumcheckSpec 7 1 1 primeNat_seven (by decide)
    let w : List (List Int) := [[1, 2], [3, 4]]
    verifyFs spec H 18 (sumcheckHonestProof 7 1 H 18 w) = true ∧
    verifyFs spec H 19 (sumcheckHonestProof 7 1 H 19 w) = false := by
  decide

/-- The sumcheck verifier with the round-2 consistency check `s₂(0) + s₂(1) ≡ s₁(r₁)` removed. -/
def sumcheckVerifyNoRound2 (p d : Nat) (c : Int) (w : List (List Int)) :
    List (List Int × Nat) → Bool
  | [(s₁, c₁), (s₂, c₂)] =>
    tableShapeOk d w && scRound1Ok p d c s₁ && scFinalOk p w (fch p c₁) s₂ (fch p c₂)
  | _ => false

/-- Falsifier for the round check. Over `F_7` with the constant oracle `3`, the table `w = 5`
    (sum `20 ≢ 1`) with messages `s₁ = 4`, `s₂ = 5` is a correctly committed proof of the false
    claim `1` that the verifier without the round-2 check accepts and `verifyFs` rejects. -/
#tooth tooth_sumcheck_dropping_round_check_admits_forgery :
    let H : FsDomain Int (List (List Int)) (List Int) 2 → Fin (7 * 1) := fun _ => ⟨3, by decide⟩
    let spec := sumcheckSpec 7 1 1 primeNat_seven (by decide)
    let π : FsProof (List (List Int)) (List Int) (7 * 1) := ⟨⟨3, by decide⟩, [[5]], [[4, 0], [5]]⟩
    sumcheckValid 7 1 1 π.openInput = false ∧
    H (.commit π.openInput) = π.anchor ∧
    (match buildFsTranscript H (1 : Int) π.anchor.1 0 [] π.messages with
     | some tr => sumcheckVerifyNoRound2 7 1 1 π.openInput tr
     | none => false) = true ∧
    verifyFs spec H 1 π = false := by
  decide

/-- `merkleVerifyComp` with the comparison of the recomputed Merkle root against the claimed
    root removed. -/
def merkleVerifyCompNoRootCheck {Stmt Leaf W Msg : Type} {numRounds C : Nat}
    (spec : FsIopSpec Stmt (Leaf × Leaf) W Msg numRounds C)
    (stmt : Stmt) (π : FsProof (Leaf × Leaf) Msg C) :
    OracleComp (MerkleFsDomain Stmt Leaf Msg numRounds) (Fin C) Bool :=
  if π.messages.length == numRounds then
    .query (.commit (.leaf π.openInput.1)) fun da =>
    .query (.commit (.leaf π.openInput.2)) fun db =>
    .query (.commit (.inner da.1 db.1)) fun _ =>
      merkleRoundsComp (spec.verifyIop stmt π.openInput) stmt π.anchor.1 0 [] π.messages
  else
    .pure false

/-- Falsifier for the Merkle check. Over `F_7` with the constant oracle `3`, the claimed root
    `0` is not the hash of the opened leaves, and the opened table `5` (sum `20 ≢ 1`) was fitted
    to the challenges after the fact: every sumcheck check passes, so the verifier without the
    root comparison accepts this proof of the false claim `1`, and `merkleVerifyComp` rejects. -/
#tooth tooth_merkle_dropping_root_check_admits_forgery :
    let H : MerkleFsDomain Int (List (List Int)) (List Int) 2 → Fin (7 * 1) :=
      fun _ => ⟨3, by decide⟩
    let spec := sumcheckMerkleSpec 7 1 1 primeNat_seven (by decide)
    let π : FsProof (List (List Int) × List (List Int)) (List Int) (7 * 1) :=
      ⟨⟨0, by decide⟩, ([[5]], []), [[0, 1], [5, 0]]⟩
    sumcheckValid 7 1 1 (π.openInput.1 ++ π.openInput.2) = false ∧
    evalOracleComp H (merkleVerifyCompNoRootCheck spec 1 π) = true ∧
    evalOracleComp H (merkleVerifyComp spec 1 π) = false := by
  decide

end Dsig.Crypto
