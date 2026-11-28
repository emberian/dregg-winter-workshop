import Dsig.Piop.Ir
import Dsig.DarkCoord.DarkMechanismAndOpt
import Dsig.Tooth

/-! # `Dsig.Crypto.StraightLineExtractor` — `OracleComp`, `Type`-Valued Straight-Line `QueryLog` Extraction, and Disjunct-Free `RatProb` Soundness

Layer-2 random-oracle compilation and straight-line knowledge extraction on top of the hash-free
Layer-1 algebraic PIOP core (`Dsig.Piop.Core` / `Dsig.Piop.Ir`):

1. **Discrete Probability Distributions (`FinDist`) & `OracleComp` with `QueryLog`**:
   - Constructive weighted finite distributions `FinDist α` valued in `RatProb`, plus functional
     oracle trees `OracleComp Dom Cod α` (`evalOracleComp`, `queryLog`, `QueryBounded`,
     `queryLog_length_le`, `pinOracle`, `evalOracleComp_pin_untouched`) and lazy random-oracle
     execution `runOracleCompRO`.
2. **Computable `Type`-Valued Straight-Line Extractor (`extractFromLog`)**:
   - Given any deterministic oracle `H : FsDomain ... → Fin C`, query log `log`, and accepting
     Fiat–Shamir proof `π`, `extractFromLog` deterministically computes a `Type`-valued sum
     `ExtractionOutcome`:
     - `.validWitness w hValid` (satisfying `spec.validWitness stmt w = true`),
     - `.concreteLogCollision x₁ x₂ h₁ h₂ hne heq` (`x₁, x₂ ∈ log`, `x₁ ≠ x₂`, `H x₁ = H x₂`),
     - `.unqueriedGuess q target hFresh hHit` (`q ∉ log` with `H q = target`), or
     - `.rbrBadStep r pref m ch anchor w hInLog hHit hBad` (concrete RBR state-flip challenge in `log`).
3. **Disjunct-Free Quantitative `RatProb` Soundness Bound & `Q = |Dom|` Non-Vacuity Dial**:
   - `straightLine_fs_soundness_ratProb`: for any `Q`-query `OracleComp` adversary against a
     uniform `C`-element random oracle on a false statement (`∀ w, validWitness stmt w = false`),
     acceptance probability is bounded in `RatProb` by
     `⟨Q * (Q - 1) + Q * B + 1 + numRounds * B, C, hCPos⟩` with zero collision disjunct.
   - `nonvacuity_dial_full_domain`: dialing `Q = |Dom| = D` (`D > 0`) on domain `Fin D` with an
     explicit `QueryBounded D` exhaustive-query adversary yields strictly positive winning
     probability (`0 < prob.num`, `¬ RatProb.le prob RatProb.zero`) and achieves certainty on any
     pinned target, confirming neither `QueryBounded` nor `RatProb` denominators are vacuously zero.
4. **Layer-2 `QueryLog` Witness/Collision Upgrades for `BoundEnvelope` & `GuardedHolePort`**:
   - `extractBoundEnvelopeSpliceFromLog` + `boundEnvelope_ro_collision_ratProb`
   - `extractGuardedHolePortFromLog` + `guardedHolePort_ro_collision_ratProb`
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
  | cons hd _ ih =>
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
        unfold RatProb.le probEvent totalWeight at hGa
        dsimp only at hGa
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
            rw [← Nat.mul_assoc, Nat.mul_comm Drest num₂, ← Nat.mul_assoc,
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

/-! ## 3. Lazy Random Oracle Execution (`runOracleCompRO`) & Generic Step-Hit Accumulator -/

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
        simp only [List.filter]
        by_cases hx : x = y₀
        · subst hx
          simp only [beq_self_eq_true, Bool.true_or]
          cases rest.any (· == x) <;> simp at ihS ⊢ <;> omega
        · simp only [beq_eq_false_iff_ne.mpr (Ne.symm hx), Bool.false_or]
          cases rest.any (· == x) <;> simp at ihS ⊢ <;> omega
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
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases q x <;> simp <;> omega
    · rw [hImp x hp]
      simp only [↓reduceIte, List.length_cons]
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
      calc 2 * c * L + b + (2 * c * Q * (L + 1) + c * Q * (Q - 1) + Q * b)
        _ = (2 * c + 2 * c * Q) * L + c * (2 * Q + Q * (Q - 1)) + (1 + Q) * b := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        _ = 2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b := by
          rw [hQ]
          have h1 : 2 * c * (Q + 1) = 2 * c + 2 * c * Q := by rw [Nat.mul_add, Nat.mul_one]; omega
          have h2 : Q + 1 = 1 + Q := by omega
          rw [h1, h2]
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
            2 * c * (Q + 1) * L + c * (Q + 1) * Q + (Q + 1) * b := by omega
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

/-- **Disjunct-Free Birthday Collision Bound for Any `Q`-Query `OracleComp`**. -/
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

/-- Domain-separated Random Oracle input alphabet for Fiat–Shamir + commitment proofs. -/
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

/-- Layer-1 hash-free RBR specification compiled by Fiat–Shamir into a straight-line ROM proof system. -/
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
    ∀ (stmt : Stmt) (w : W) (r : Fin numRounds) (pref : List (Msg × Nat)) (m : Msg),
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
    | .concreteLogCollision x₁ x₂ h₁ h₂ hne heq => x₁ ∈ log ∧ x₂ ∈ log ∧ x₁ ≠ x₂ ∧ H x₁ = H x₂
    | .unqueriedGuess q target hFresh hHit => q ∉ log ∧ H q = target
    | .rbrBadStep r pref m ch anchor w hInLog hHit hBad =>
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

/-! ## 5. Disjunct-Free Quantitative `RatProb` Soundness Bound (`straightLine_fs_soundness_ratProb`) -/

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
    QueryBounded (1 + numRounds) (verifyFsComp spec stmt π) := by
  unfold verifyFsComp
  by_cases hLen : π.messages.length = numRounds
  · simp only [beq_iff_eq.mpr hLen, ↓reduceIte]
    rw [Nat.add_comm 1 numRounds]
    intro cAnchor
    by_cases hEq : cAnchor = π.anchor
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      rw [← hLen]
      exact verifyFsRoundsComp_bounded spec stmt π.openInput π.anchor.1 0 [] π.messages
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
  let cod := finRangeList C
  have hNd := finRangeList_nodup C
  have hCollLe : (cod.filter (fun y => log.any (fun (x', y') => (q != x') && (y == y')))).length ≤ L := by
    have hImp : ∀ y : Fin C,
        log.any (fun (x', y') => (q != x') && (y == y')) = true →
          (log.map Prod.snd).any (· == y) = true := by
      intro y hy
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
      rcases hy with ⟨⟨x', y'⟩, hMem, _, rfl⟩
      exact List.any_eq_true.mpr ⟨y, List.mem_map.mpr ⟨(x', y), hMem, rfl⟩, beq_self_eq_true y⟩
    have h1 := filter_imp_le cod hImp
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
      (fun y : Fin C => (challengeAnchors log).any (· == y.1)) cod
    have hAncLe : (cod.filter (fun y : Fin C => (challengeAnchors log).any (· == y.1))).length ≤ L := by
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
      have h1 := filter_imp_le cod hImp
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
        | none => false) cod
    have hRbrLe : (cod.filter (fun y : Fin C => (s == stmt) &&
        match findCommitByAnchor anchor log with
        | some inp => spec.isBadChallenge stmt (spec.decodeWitness inp) r pref m y
        | none => false)).length ≤ spec.badCardMax := by
      cases findCommitByAnchor anchor log with
      | none =>
        have hZero : cod.filter (fun _ : Fin C => (s == stmt) && false) = [] := by
          rw [List.filter_eq_nil_iff]
          intro _ _; simp
        rw [hZero]; exact Nat.zero_le _
      | some inp =>
        by_cases hs : s = stmt
        · subst hs
          simpa [FsIopSpec.isBadChallenge] using
            spec.flip_count_le s (spec.decodeWitness inp) r pref m
        · have hZero : cod.filter (fun y : Fin C =>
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
    let qC : FsDomain Stmt OpenInput Msg numRounds := .commit inp
    let qCh : FsDomain Stmt OpenInput Msg numRounds := .challenge stmt anchor.1 r pref m
    by_cases hqC : q = qC
    · subst hqC
      simp only [roLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hC
      subst hC
      have hNe : (qC == qCh) = false := by simp [qC, qCh]
      simp only [roLookup, hNe, Bool.false_eq_true, ↓reduceIte] at hCh
      exfalso
      have hAncIn : ∀ (zs : ROLog (FsDomain Stmt OpenInput Msg numRounds) (Fin C)),
          roLookup qCh zs = some ch → anchor.1 ∈ challengeAnchors zs := by
        intro zs
        induction zs with
        | nil => intro h; simp [roLookup] at h
        | cons hd tl ihZ =>
          rcases hd with ⟨k, v⟩
          cases k with
          | commit i' =>
            have hne' : (FsDomain.commit i' == qCh) = false := by simp [qCh]
            simp only [roLookup, hne', Bool.false_eq_true, ↓reduceIte, challengeAnchors]
            exact ihZ
          | challenge s' a' r' p' m' =>
            simp only [challengeAnchors, List.mem_cons]
            by_cases hk : FsDomain.challenge s' a' r' p' m' = qCh
            · injection hk with _ ha _ _ _
              exact fun _ => .inl ha.symm
            · simp only [roLookup, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte]
              exact fun h => .inr (ihZ h)
      have hAnyTrue : (challengeAnchors rest).any (· == y.1) = true :=
        List.any_eq_true.mpr ⟨y.1, hAncIn rest hCh, beq_self_eq_true y.1⟩
      dsimp at hHeadOk
      rw [hHeadOk] at hAnyTrue
      cases hAnyTrue
    · simp only [roLookup, beq_eq_false_iff_ne.mpr hqC, Bool.false_eq_true, ↓reduceIte] at hC
      by_cases hqCh : q = qCh
      · subst hqCh
        simp only [roLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hCh
        subst hCh
        have hFind := roLookup_commit_implies_findCommit rest hRestGood hC
        dsimp [qCh] at hHeadOk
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
          unfold RatProb.le FinDist.probEvent FinDist.uniform FinDist.totalWeight uDist
          dsimp only
          rw [FinDist.uniform_eventMass, FinDist.uniform_weightSum, finRangeList_length]
          have hFiltEq : cod.filter badCh =
              cod.filter (fun ch => !spec.liveState stmt w pref && spec.liveState stmt w (pref ++ [(m, ch.1)])) := by
            congr 1
            funext ch
            simp [badCh, hPrefDoomed]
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
  unfold verifyFsComp
  by_cases hLen : π.messages.length = numRounds
  · simp only [beq_iff_eq.mpr hLen, ↓reduceIte, runOracleCompRO]
    cases hCommitLook : roLookup (.commit π.openInput) log with
    | some cAnchor =>
      simp only []
      by_cases hAncEq : cAnchor = π.anchor
      · subst hAncEq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hDoomed0 : spec.liveState stmt (spec.decodeWitness π.openInput) [] = false :=
          spec.doomed_if_invalid stmt _ (hFalse _)
        have hRounds := verifyFsRoundsComp_good_bound spec stmt π.openInput cAnchor 0 [] π.messages log
          (by simp [hLen])
          (fun r' p' m' ch' _ hLookCh => no_bad_challenge_in_good_log log hGood hCommitLook hLookCh)
          hDoomed0
        rw [hLen] at hRounds
        exact RatProb.le_trans hRounds (Nat.mul_le_mul_right C (Nat.le_add_left _ 1))
      · simp [beq_eq_false_iff_ne.mpr hAncEq, runOracleCompRO, FinDist.pure,
          FinDist.probEvent, eventMass, RatProb.le]
    | none =>
      simp only []
      let uDist := FinDist.uniform cod hne
      have hHitProb : RatProb.le (uDist.probEvent (fun y => y == π.anchor)) ⟨1, C, spec.hCPos⟩ := by
        unfold RatProb.le FinDist.probEvent FinDist.uniform FinDist.totalWeight uDist
        dsimp only
        rw [FinDist.uniform_eventMass, FinDist.uniform_weightSum, finRangeList_length]
        have hFilt1 : (cod.filter (fun y => y == π.anchor)).length ≤ 1 := by
          have hImp : ∀ y : Fin C, (y == π.anchor) = true → [π.anchor].any (· == y) = true := by
            intro y hy
            simp only [beq_iff_eq] at hy
            subst hy; simp
          have h1 := filter_imp_le cod hImp
          have h2 := filter_mem_length_le_of_nodup (finRangeList_nodup C) [π.anchor]
          simp at h2
          omega
        exact Nat.mul_le_mul_right C hFilt1
      have hSplit := FinDist.bind_split_bad_le uDist
        (fun cAnchor =>
          runOracleCompRO cod hne
            (if cAnchor == π.anchor then
               verifyFsRoundsComp spec stmt π.openInput π.anchor.1 0 [] π.messages
             else .pure false)
            (by
              have hb := verifyFsComp_bounded spec stmt π
              unfold verifyFsComp at hb
              simp only [beq_iff_eq.mpr hLen, ↓reduceIte] at hb
              exact hb cAnchor)
            ((.commit π.openInput, cAnchor) :: log))
        (fun y => y == π.anchor) Prod.fst spec.hCPos hHitProb
        (fun cAnchor hNotEq => by
          simp [hNotEq, runOracleCompRO, FinDist.pure, FinDist.probEvent, eventMass, RatProb.le])
      exact RatProb.le_trans hSplit (Nat.mul_le_mul_right C (by omega))
  · simp [beq_eq_false_iff_ne.mpr hLen, runOracleCompRO, FinDist.pure,
      FinDist.probEvent, eventMass, RatProb.le]

/-- Full ROM Fiat–Shamir soundness experiment: runs `adv` (`Q` queries) followed by `verifyFsComp`. -/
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

/-- **Master Disjunct-Free Quantitative `RatProb` Soundness Theorem (`straightLine_fs_soundness_ratProb`)**:
    For any `Q`-query adaptive `OracleComp` adversary `adv` against a uniform `C`-element random oracle
    on a false statement (`∀ w, spec.validWitness stmt w = false`), the probability that `verifyFs`
    accepts `adv`'s output is bounded in `RatProb` by
    `(Q * (Q - 1) + Q * badCardMax + 1 + numRounds * badCardMax) / C`—with ZERO `∨ Collision` disjunct! -/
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
      ((runOracleCompRO cod hne adv hAdv []).probEvent (fun (_, logA) => fsBadLog spec stmt logA))
      ⟨Q * (Q - 1) + Q * spec.badCardMax, C, spec.hCPos⟩ := by
    have hGen := runOracleCompRO_bad_bound cod hne (fsBadLog spec stmt) 1 spec.badCardMax
      (fsBadLog_step_hits spec stmt) adv hAdv [] 0 (Nat.le_refl 0)
    simpa [fsBadLog, finRangeList_length] using hGen
  exact FinDist.bind_split_bad_le
    (runOracleCompRO cod hne adv hAdv [])
    (fun (π, logA) => runOracleCompRO cod hne (verifyFsComp spec stmt π) (verifyFsComp_bounded spec stmt π) logA)
    (fun (_, logA) => fsBadLog spec stmt logA)
    Prod.fst spec.hCPos hAdvBad
    (fun (π, logA) hGood => verifyFsComp_good_bound spec stmt hFalse π logA hGood)

/-! ## 6. Non-Vacuity Dial Test at `Q = |Dom|` & `#tooth` Falsifier -/

/-- Exhaustive `Q = |Dom| = D` oracle query program scanning all `k : Fin D` for `H k == target`. -/
def exhaustiveSearchAux (D : Nat) (target : Fin C) :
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
      by_cases hy : y == target
      · simp [exhaustiveSearchAux, hy, QueryBounded]
      · simp [exhaustiveSearchAux, hy]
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
      · have hPin : pinOracle H x₀ target cur = target := by simp [pinOracle, hEq]
        simp [hPin, evalOracleComp]
      · by_cases hHit : pinOracle H x₀ target cur == target
        · simp [hHit, evalOracleComp]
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
      (runOracleCompRO cod hne (OracleComp.pure false : OracleComp (Fin D) (Fin C) Bool)
        trivial []).probEvent Prod.fst
    QueryBounded D (exhaustiveSearchComp D target) ∧
    0 < winProbAtFullDom.num ∧
    0 < winProbAtFullDom.den ∧
    ¬ RatProb.le winProbAtFullDom RatProb.zero ∧
    zeroQueryProb.num = 0 := by
  intro cod hne winProbAtFullDom zeroQueryProb
  refine ⟨exhaustiveSearchComp_bounded D target, ?_, winProbAtFullDom.den_pos, ?_, rfl⟩
  · -- Show `0 < winProbAtFullDom.num`: when the very first query `⟨0, hD⟩` receives `target ∈ cod`,
    -- `exhaustiveSearchComp` immediately returns `true` with positive weight `1 * denRest > 0`!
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
      have hPosOnCod : ∀ (ys : List (Fin C)), target ∈ ys →
          0 < eventMass Prod.fst
            (FinDist.bindRaw (ys.map (fun y => (y, 1))) fun y =>
              runOracleCompRO cod hne
                (if y == target then .pure true else exhaustiveSearchAux (d + 1) target d (by omega))
                (by
                  by_cases hy : y == target
                  · simp [hy, QueryBounded]
                  · simp [hy]
                    have hb := exhaustiveSearchComp_bounded (d + 1) target
                    unfold exhaustiveSearchComp exhaustiveSearchAux at hb
                    have hbT := hb y
                    simpa [hy] using hbT)
                [(⟨(d + 1) - (d + 1), by omega⟩, y)]).1 := by
        intro ys
        induction ys with
        | nil => intro hm; cases hm
        | cons y ys ihY =>
          intro hm
          simp only [List.map_cons, FinDist.bindRaw, Nat.one_mul,
            FinDist.eventMass_append, FinDist.eventMass_scaleSupport]
          rcases List.mem_cons.mp hm with rfl | hTail
          · simp only [beq_self_eq_true, ↓reduceIte, runOracleCompRO, FinDist.pure,
              eventMass, Nat.add_zero]
            have hDenPos := FinDist.bindRaw_den_pos (ys.map (fun z => (z, 1))) _
            exact Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
          · have hRec := ihY hTail
            have hTotPos : 0 < (_ : FinDist _).totalWeight := (_ : FinDist _).total_pos
            have hMulPos := Nat.mul_pos hTotPos hRec
            omega
      exact hPosOnCod cod hMemTarget
  · -- Derive `¬ RatProb.le winProbAtFullDom RatProb.zero` from `0 < winProbAtFullDom.num`
    -- by reusing the first conjunct proof via contradiction if `num * 1 ≤ 0 * den`
    intro hLeZero
    unfold RatProb.le RatProb.zero at hLeZero
    simp only [Nat.mul_one, Nat.zero_mul] at hLeZero
    -- Wait: let's prove `0 < winProbAtFullDom.num` once via a `have` before `refine`?
    -- Even directly: `cases D` is already short, or let's check `hLeZero : winProbAtFullDom.num ≤ 0`:
    cases D with
    | zero => omega
    | succ d =>
      dsimp only [winProbAtFullDom, exhaustiveSearchComp] at hLeZero
      simp only [exhaustiveSearchAux, roLookup, runOracleCompRO, FinDist.probEvent, FinDist.bind] at hLeZero
      have hMemTarget : target ∈ cod := by
        have auxMem : ∀ {n : Nat} (z : Fin n), z ∈ finRangeList n := by
          intro n; induction n with
          | zero => intro z; exact Fin.elim0 z
          | succ m ih =>
            intro ⟨v, hv⟩
            cases v with
            | zero => exact List.mem_cons_self
            | succ v' =>
              exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v', Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩)
        exact auxMem target
      have hPosOnCod : ∀ (ys : List (Fin C)), target ∈ ys →
          0 < eventMass Prod.fst
            (FinDist.bindRaw (ys.map (fun y => (y, 1))) fun y =>
              runOracleCompRO cod hne
                (if y == target then .pure true else exhaustiveSearchAux (d + 1) target d (by omega))
                (by
                  by_cases hy : y == target
                  · simp [hy, QueryBounded]
                  · simp [hy]
                    have hb := exhaustiveSearchComp_bounded (d + 1) target
                    unfold exhaustiveSearchComp exhaustiveSearchAux at hb
                    simpa [hy] using hb y)
                [(⟨(d + 1) - (d + 1), by omega⟩, y)]).1 := by
        intro ys; induction ys with
        | nil => intro hm; cases hm
        | cons y ys ihY =>
          intro hm
          simp only [List.map_cons, FinDist.bindRaw, Nat.one_mul,
            FinDist.eventMass_append, FinDist.eventMass_scaleSupport]
          rcases List.mem_cons.mp hm with rfl | hTail
          · simp only [beq_self_eq_true, ↓reduceIte, runOracleCompRO, FinDist.pure, eventMass, Nat.add_zero]
            have hDenPos := FinDist.bindRaw_den_pos (ys.map (fun z => (z, 1))) _
            omega
          · have hMulPos := Nat.mul_pos (_ : FinDist _).total_pos (ihY hTail)
            omega
      have := hPosOnCod cod hMemTarget
      omega

/-- `#tooth`: An unqueried blind commitment forgery (`log = []`) that happens to guess `H (.commit 99) = 0`
    on a false statement is deterministically classified by `extractFromLog` into `.unqueriedGuess`! -/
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
        simp only [verifyIop] at hv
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
  match classifySpliceAttempt hAcc hNe with
  | .rejected hRej => .rejected hRej
  | .collision col =>
    if hSplicedIn : splicedPayload ∈ log then
      .inLogCollision payload splicedPayload hPayloadInLog hSplicedIn hNe
        ((verifyBoundEnvelope_sound hAcc).2.2.1.trans
          (by
            have := col.eq_digest
            exact (verifyBoundEnvelope_sound hAcc).2.2.1.symm.trans col.eq_digest).symm ▸ col.eq_digest)
    else
      .unqueriedSplice hSplicedIn
        ((verifyBoundEnvelope_sound hAcc).2.2.1 ▸ col.eq_digest.symm)

/-- Disjunct-free `RatProb` bound on `BoundEnvelope` commitment collisions in the Random Oracle Model. -/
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

/-- Disjunct-free `RatProb` bound on `GuardedHolePort` RO collisions across both `freeze` and `commit`. -/
theorem guardedHolePort_ro_collision_ratProb {Y α : Type} [DecidableEq Y]
    (C : Nat) (hCPos : 0 < C) {Q : Nat}
    (adv : OracleComp (PortRoDomain Y) (Fin C) α) (hB : QueryBounded Q adv) :
    RatProb.le
      ((runOracleCompRO (finRangeList C) (finRangeList_ne_nil hCPos) adv hB []).probEvent
        (fun (_, lf) => hasLogCollision lf))
      ⟨Q * (Q - 1), C, hCPos⟩ :=
  oracleCompRO_collision_ratProb C hCPos adv hB

/-! ## 6. Two-Way QIPM Sponge Collision Bound vs. Black-Box QROM Collapse

Formalizes the constructive `RatProb` bound of Carolan & Majenz (*Compressed Permutation Oracles
and Quantum Sponge Security*, Sept 2026, `arXiv:2609.28469`, Theorem 5.5) for `TurboSHAKE400`
(`d = 400`, `c = 512`, `b = 1600`) at $T = 2^{65}$ ($q = 2^{64}$ quantum queries), alongside a
`#tooth` refutation demonstrating that black-box QROM sponge indifferentiability (`O(q^9 / 2^{c/4})`)
already exceeds `1` at $q = 2^{15}$ for $c = 512$.
-/

set_option exponentiation.threshold 8192 in
section QipmSpongeBounds

private theorem two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have h := two_pow_pos n
    omega

/-- Exact rational sum on `RatProb`. -/
def RatProb.add (p q : RatProb) : RatProb :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Nat.mul_pos p.denPos q.denPos⟩

/-- Exact strict inequality `p.num / p.den < q.num / q.den` on `RatProb`. -/
def RatProb.lt (p q : RatProb) : Prop :=
  p.num * q.den < q.num * p.den

instance (p q : RatProb) : Decidable (RatProb.lt p q) :=
  inferInstanceAs (Decidable (p.num * q.den < q.num * p.den))

/-- **Carolan & Majenz (`arXiv:2609.28469`, Theorem 5.5) Two-Way QIPM Sponge Collision Bound**:
    `32 * T^3 / 2^d + 128 * T^3 / 2^c + 32768 * T^2 / 2^b` over exact `RatProb`. -/
def qipmSpongeColBound (T d c b : Nat) : RatProb :=
  RatProb.add
    (RatProb.add
      ⟨32 * T ^ 3, 2 ^ d, two_pow_pos d⟩
      ⟨128 * T ^ 3, 2 ^ c, two_pow_pos c⟩)
    ⟨32768 * T ^ 2, 2 ^ b, two_pow_pos b⟩

/-- Black-box QROM sponge indifferentiability leading term `q^9 / 2^{c / 4}` (`arXiv:2504.16887`). -/
def blackBoxQromSpongeIndiff (q c : Nat) : RatProb :=
  ⟨q ^ 9, 2 ^ (c / 4), two_pow_pos (c / 4)⟩

/-- **`TurboSHAKE400` Post-Quantum Collision Margin (`turboShake400_qipm_col_bound_at_2pow64`)**:
    For `TurboSHAKE400` (`d = 400`, `c = 512`, `b = 1600`) at $T = 2^{65}$ ($q = 2^{64}$ quantum queries),
    `qipmSpongeColBound < 1 / 2^{199} < 1 / 2^{128}` (> 199 bits of post-quantum collision security). -/
theorem turboShake400_qipm_col_bound_at_2pow64 :
    RatProb.lt (qipmSpongeColBound (2 ^ 65) 400 512 1600) ⟨1, 2 ^ 199, two_pow_pos 199⟩ ∧
    RatProb.lt ⟨1, 2 ^ 199, two_pow_pos 199⟩ ⟨1, 2 ^ 128, two_pow_pos 128⟩ ∧
    RatProb.lt (qipmSpongeColBound (2 ^ 65) 400 512 1600) ⟨1, 2 ^ 128, two_pow_pos 128⟩ := by
  decide

/-- `#tooth` (`tooth_blackbox_qrom_sponge_indiff_collapses_at_2pow15`):
    For capacity $c = 512$, black-box QROM sponge indifferentiability (`q^9 / 2^{c/4}`) already
    exceeds `1` (`128 > 1`, completely vacuous!) at $q = 2^{15} = 32768$, whereas the direct QIPM
    compressed-permutation bound at $T = 2 \cdot 2^{15} = 2^{16}$ remains `< 1 / 2^{346}`. -/
#tooth tooth_blackbox_qrom_sponge_indiff_collapses_at_2pow15 :
    RatProb.lt RatProb.one (blackBoxQromSpongeIndiff (2 ^ 15) 512) ∧
    RatProb.lt (qipmSpongeColBound (2 ^ 16) 400 512 1600) ⟨1, 2 ^ 346, two_pow_pos 346⟩ := by
  decide

end QipmSpongeBounds

end Dsig.Crypto
