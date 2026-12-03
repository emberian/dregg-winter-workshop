/-
# `Dsig.Automata.Compositional` — Brzozowski Regexes, Polarity-Exact Absence (`Law L3`), Call-Epoch `DetVpa`, Hedge `TreeAut` (`checkRun_sound` + `annotate_complete`), Synchronous Product ($A_1 \otimes A_2$), and Transducer Cascade ($T_1 \rhd A_2$)

Constructive automata-to-PIOP
compiler suite on top of `Dsig.Piop.Core` and `Dsig.Piop.Ir`:
1. **Brzozowski Regexes & Polarity-Exact Substring Absence (`Law L3`) + `Shape B` DFAs**:
   - `brzozowski_complement_exact`, full semantic equivalence `brzozowskiMatches_iff_sem`,
   - Padded substring-absence dual `absentSubstring P := ¬(Σ* · P · Σ*)` (`absentSubstring_iff_no_infix`
     + `theorem` `falsifier_raw_neg_not_substring_absence`),
   - NFA upper-closed subset absence certificate (`checkNfaAbsentSubset_sound`),
   - `FinDfa` complementation & `Shape B` `LogUp` compilation (`dfaPiop_sound_complete` +
     `falsifier_dfa_forged_transition_rejected`).
2. **Alur–Madhusudan `DetVpa` over Partitioned `VAlphabet` & Sibling-Swap-Proof `LinMem` Stack**:
   - Boolean closure ($\cap, \cup, \neg$ on well-matched words) + `[}` bracket-sort rejection
     (`falsifier_vpa_mismatched_bracket_sort_rejected`),
   - `compileVpaToPiop` tagging pushed stack frames `(callStepId, parentCallId, sort, gamma)`
     (`callStepId = stepIdx + 1`) chained via `openCallId` on `LinMem`,
   - `vpaPiop_sound_complete`, `falsifier_vpa_naive_depth_multiset_swaps_siblings`, and
     `falsifier_vpa_sibling_frame_swap_rejected`.
3. **Ordered Bottom-Up Hedge `TreeAut` (`checkRun_sound` + `annotate_complete` + `compileTreeAutToPiop`)**:
   - Mechanizes BOTH `checkRun_sound` AND `annotate_complete` (`eval A t = some q → checkRun A t (annotate A t) = some q`),
     plus `Shape B` `LogUp` node-local lowering (`compileTreeAutToPiop`, `Dsig.Automata.compileCborTreeAutDescriptor_sat_iff`,
     `falsifier_treeAut_forged_label_rejected`).
4. **Compositional Algebra**:
   - **Synchronous Product ($A_1 \otimes A_2$)**: `prodPiop_additive_width`
     (`witnessWidth(A₁ ⊗ A₂) = witnessWidth(A₁) + witnessWidth(A₂)`) and `prodPiop_iff_accepts_both`,
   - **Transducer Cascade ($T_1 \rhd A_2$)**: zero-materialization step-indexed `LogUp`/`LinMem`
     stream bus (`cascadePiop_iff_composed_accept` + `falsifier_cascade_forged_stream_rejected`).
-/
import Dsig.Piop.Ir

namespace Dsig.Automata

open Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Brzozowski Regexes, Polarity-Exact Substring Absence (`Law L3`), NFA Subset Dual & `FinDfa` -/

inductive BrzozowskiRegex (α : Type) where
  | empty
  | eps
  | sym (expected : α)
  | anySym
  | alt (r1 r2 : BrzozowskiRegex α)
  | seq (r1 r2 : BrzozowskiRegex α)
  | inter (r1 r2 : BrzozowskiRegex α)
  | star (r : BrzozowskiRegex α)
  | complement (r : BrzozowskiRegex α)
  deriving DecidableEq, Repr

namespace BrzozowskiRegex

def nullable {α : Type} : BrzozowskiRegex α → Bool
  | .empty | .sym _ | .anySym => false
  | .eps | .star _ => true
  | .alt r1 r2 => r1.nullable || r2.nullable
  | .seq r1 r2 | .inter r1 r2 => r1.nullable && r2.nullable
  | .complement r => !r.nullable

def deriv {α : Type} [DecidableEq α] (a : α) : BrzozowskiRegex α → BrzozowskiRegex α
  | .empty | .eps => .empty
  | .sym expected => if decide (a = expected) then .eps else .empty
  | .anySym => .eps
  | .alt r1 r2 => .alt (r1.deriv a) (r2.deriv a)
  | .seq r1 r2 =>
    if r1.nullable then .alt (.seq (r1.deriv a) r2) (r2.deriv a)
    else .seq (r1.deriv a) r2
  | .inter r1 r2 => .inter (r1.deriv a) (r2.deriv a)
  | .star r => .seq (r.deriv a) (.star r)
  | .complement r => .complement (r.deriv a)

end BrzozowskiRegex

def brzozowskiMatches {α : Type} [DecidableEq α] (r : BrzozowskiRegex α) : List α → Bool
  | [] => r.nullable
  | a :: ws => brzozowskiMatches (r.deriv a) ws

/-- **Exact Brzozowski Complementation (`brzozowski_complement_exact`)**. -/
theorem brzozowski_complement_exact {α : Type} [DecidableEq α]
    (r : BrzozowskiRegex α) (w : List α) :
    brzozowskiMatches (.complement r) w = !brzozowskiMatches r w := by
  induction w generalizing r <;>
    simp_all [brzozowskiMatches, BrzozowskiRegex.deriv, BrzozowskiRegex.nullable]

theorem brzozowski_inter_exact {α : Type} [DecidableEq α]
    (r1 r2 : BrzozowskiRegex α) (w : List α) :
    brzozowskiMatches (.inter r1 r2) w = (brzozowskiMatches r1 w && brzozowskiMatches r2 w) := by
  induction w generalizing r1 r2 <;>
    simp_all [brzozowskiMatches, BrzozowskiRegex.deriv, BrzozowskiRegex.nullable]

theorem brzozowski_alt_exact {α : Type} [DecidableEq α]
    (r1 r2 : BrzozowskiRegex α) (w : List α) :
    brzozowskiMatches (.alt r1 r2) w = (brzozowskiMatches r1 w || brzozowskiMatches r2 w) := by
  induction w generalizing r1 r2 <;>
    simp_all [brzozowskiMatches, BrzozowskiRegex.deriv, BrzozowskiRegex.nullable]

/-- Declarative Kleene-star semantics with non-empty segments (ensuring clean derivative inversion). -/
inductive StarSem {α : Type} (P : List α → Prop) : List α → Prop where
  | nil : StarSem P []
  | step {u v : List α} : u ≠ [] → P u → StarSem P v → StarSem P (u ++ v)

theorem StarSem.of_nullable_step {α : Type} {P : List α → Prop} {u v : List α}
    (hu : P u) (hv : StarSem P v) : StarSem P (u ++ v) := by
  cases u with
  | nil => simpa using hv
  | cons a us => exact .step (by simp) hu hv

/-- Declarative language denotation of a `BrzozowskiRegex`. -/
def RegexSem {α : Type} : BrzozowskiRegex α → List α → Prop
  | .empty, _ => False
  | .eps, w => w = []
  | .sym expected, w => w = [expected]
  | .anySym, w => ∃ a, w = [a]
  | .alt r1 r2, w => RegexSem r1 w ∨ RegexSem r2 w
  | .seq r1 r2, w => ∃ u v, w = u ++ v ∧ RegexSem r1 u ∧ RegexSem r2 v
  | .inter r1 r2, w => RegexSem r1 w ∧ RegexSem r2 w
  | .star r, w => StarSem (RegexSem r) w
  | .complement r, w => ¬ RegexSem r w

theorem nullable_iff_sem {α : Type} :
    ∀ (r : BrzozowskiRegex α), r.nullable = true ↔ RegexSem r []
  | .empty => by simp [BrzozowskiRegex.nullable, RegexSem]
  | .eps => by simp [BrzozowskiRegex.nullable, RegexSem]
  | .sym _ => by simp [BrzozowskiRegex.nullable, RegexSem]
  | .anySym => by simp [BrzozowskiRegex.nullable, RegexSem]
  | .alt r1 r2 => by simp [BrzozowskiRegex.nullable, RegexSem, nullable_iff_sem r1, nullable_iff_sem r2]
  | .seq r1 r2 => by
    simp only [BrzozowskiRegex.nullable, Bool.and_eq_true, nullable_iff_sem r1, nullable_iff_sem r2, RegexSem]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨[], [], rfl, h1, h2⟩
    · rintro ⟨u, v, huv, h1, h2⟩
      have hu : u = [] := by cases u <;> simp at huv; rfl
      subst hu; simp at huv; subst huv; exact ⟨h1, h2⟩
  | .inter r1 r2 => by simp [BrzozowskiRegex.nullable, RegexSem, nullable_iff_sem r1, nullable_iff_sem r2]
  | .star r => ⟨fun _ => .nil, fun _ => rfl⟩
  | .complement r => by
    simp only [BrzozowskiRegex.nullable, Bool.not_eq_true', RegexSem]
    rw [← nullable_iff_sem r]; cases r.nullable <;> simp

theorem deriv_iff_sem {α : Type} [DecidableEq α] (a : α) :
    ∀ (r : BrzozowskiRegex α) (w : List α), RegexSem (r.deriv a) w ↔ RegexSem r (a :: w)
  | .empty, _ => by simp [BrzozowskiRegex.deriv, RegexSem]
  | .eps, _ => by simp [BrzozowskiRegex.deriv, RegexSem]
  | .sym expected, w => by
    by_cases h : a = expected <;> simp [BrzozowskiRegex.deriv, RegexSem, h]
  | .anySym, w => by simp [BrzozowskiRegex.deriv, RegexSem]
  | .alt r1 r2, w => by
    simp [BrzozowskiRegex.deriv, RegexSem, deriv_iff_sem a r1 w, deriv_iff_sem a r2 w]
  | .seq r1 r2, w => by
    simp only [BrzozowskiRegex.deriv]
    cases hn : r1.nullable
    · simp only [Bool.false_eq_true, ↓reduceIte, RegexSem]
      constructor
      · rintro ⟨u, v, rfl, hu, hv⟩
        exact ⟨a :: u, v, rfl, (deriv_iff_sem a r1 u).mp hu, hv⟩
      · rintro ⟨u, v, huv, hu, hv⟩
        cases u with
        | nil =>
          have hn' := (nullable_iff_sem r1).mpr hu
          rw [hn] at hn'; cases hn'
        | cons b us =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩
          exact ⟨us, v, rfl, (deriv_iff_sem a r1 us).mpr hu, hv⟩
    · simp only [↓reduceIte, RegexSem]
      constructor
      · rintro (⟨u, v, rfl, hu, hv⟩ | hw)
        · exact ⟨a :: u, v, rfl, (deriv_iff_sem a r1 u).mp hu, hv⟩
        · exact ⟨[], a :: w, rfl, (nullable_iff_sem r1).mp hn, (deriv_iff_sem a r2 w).mp hw⟩
      · rintro ⟨u, v, huv, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at huv; subst huv
          exact .inr ((deriv_iff_sem a r2 w).mpr hv)
        | cons b us =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩
          exact .inl ⟨us, v, rfl, (deriv_iff_sem a r1 us).mpr hu, hv⟩
  | .inter r1 r2, w => by
    simp [BrzozowskiRegex.deriv, RegexSem, deriv_iff_sem a r1 w, deriv_iff_sem a r2 w]
  | .star r, w => by
    simp only [BrzozowskiRegex.deriv, RegexSem]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact .step (by simp) ((deriv_iff_sem a r u).mp hu) hv
    · intro hs
      generalize hEq : a :: w = z at hs
      cases hs with
      | nil => cases hEq
      | @step u v hne hu hv =>
        cases u with
        | nil => exact absurd rfl hne
        | cons b us =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact ⟨us, v, rfl, (deriv_iff_sem a r us).mpr hu, hv⟩
  | .complement r, w => by
    simp [BrzozowskiRegex.deriv, RegexSem, deriv_iff_sem a r w]

/-- **Full Brzozowski Matcher Equivalence (`brzozowskiMatches_iff_sem`)**. -/
theorem brzozowskiMatches_iff_sem {α : Type} [DecidableEq α]
    (r : BrzozowskiRegex α) (w : List α) :
    brzozowskiMatches r w = true ↔ RegexSem r w := by
  induction w generalizing r with
  | nil => exact nullable_iff_sem r
  | cons a ws ih =>
    simp only [brzozowskiMatches]
    exact (ih (r.deriv a)).trans (deriv_iff_sem a r ws)

private theorem regexSem_star_anySym {α : Type} :
    ∀ w : List α, RegexSem (.star .anySym) w
  | [] => .nil
  | a :: ws => StarSem.step (u := [a]) (v := ws) (by simp) ⟨a, rfl⟩ (regexSem_star_anySym ws)

/-- **Law `L3` Polarity-Exact Substring Absence (`absentSubstring`)**:
    `¬ (Σ* · P · Σ*)`, NOT `¬ P`! -/
def absentSubstring {α : Type} (P : BrzozowskiRegex α) : BrzozowskiRegex α :=
  .complement (.seq (.star .anySym) (.seq P (.star .anySym)))

/-- **Substring Absence Theorem (`absentSubstring_iff_no_infix`)**:
    `absentSubstring P` accepts `w` iff NO substring `y` of `w` (`w = x ++ y ++ z`) matches `P`! -/
theorem absentSubstring_iff_no_infix {α : Type} [DecidableEq α]
    (P : BrzozowskiRegex α) (w : List α) :
    brzozowskiMatches (absentSubstring P) w = true ↔
      ¬ ∃ x y z : List α, w = x ++ y ++ z ∧ brzozowskiMatches P y = true := by
  rw [brzozowskiMatches_iff_sem]
  simp only [absentSubstring, RegexSem]
  constructor
  · rintro hNot ⟨x, y, z, hwEq, hy⟩
    subst hwEq
    apply hNot
    exact ⟨x, y ++ z, by simp [List.append_assoc], regexSem_star_anySym x,
      ⟨y, z, rfl, (brzozowskiMatches_iff_sem P y).mp hy, regexSem_star_anySym z⟩⟩
  · rintro hNo ⟨x, yz, hxyz, _, ⟨y, z, rfl, hySem, _⟩⟩
    exact hNo ⟨x, y, z, by simpa [List.append_assoc] using hxyz, (brzozowskiMatches_iff_sem P y).mpr hySem⟩

/-- `theorem` (`Law L3`): Raw `complement P` is NOT substring absence—it accepts `[0, 7, 0]` even
    though forbidden token `7` occurs inside `[0, 7, 0]`, whereas `absentSubstring (.sym 7)` rejects! -/
theorem falsifier_raw_neg_not_substring_absence :
    let P : BrzozowskiRegex Nat := .sym 7
    let payload : List Nat := [0, 7, 0]
    brzozowskiMatches (.complement P) payload = true ∧
    brzozowskiMatches (absentSubstring P) payload = false := by
  decide

/-! ### NFA Upper-Closed Subset Absence Witness (`Law L3`, Zero Subset-Construction Blowup) -/

structure FinNfa where
  numStates : Nat
  inits : List Nat
  accepting : List Nat
  next : Nat → Nat → List Nat

def nfaRunStates (N : FinNfa) : List Nat → List Nat → List Nat
  | cur, [] => cur
  | cur, a :: ws => nfaRunStates N (cur.flatMap (fun q => N.next q a)) ws

def nfaAccepts (N : FinNfa) (w : List Nat) : Bool :=
  (nfaRunStates N N.inits w).any (fun q => decide (q ∈ N.accepting))

/-- Upper-closed subset invariant check: `inits ⊆ S₀`, `δ(Sᵢ, aᵢ) ⊆ Sᵢ₊₁`, `Sₙ ∩ F = ∅`. -/
def checkNfaAbsentSteps (N : FinNfa) : List Nat → List Nat → List (List Nat) → Bool
  | curS, [], [] => curS.all (fun q => decide (q ∉ N.accepting))
  | curS, a :: ws, nextS :: restS =>
    curS.all (fun q => (N.next q a).all (fun q' => decide (q' ∈ nextS))) &&
    checkNfaAbsentSteps N nextS ws restS
  | _, _, _ => false

def checkNfaAbsentSubset (N : FinNfa) (w : List Nat) (s0 : List Nat) (steps : List (List Nat)) : Bool :=
  N.inits.all (fun q => decide (q ∈ s0)) && checkNfaAbsentSteps N s0 w steps

theorem checkNfaAbsentSubset_sound (N : FinNfa) (w : List Nat) (s0 : List Nat) (steps : List (List Nat))
    (h : checkNfaAbsentSubset N w s0 steps = true) : nfaAccepts N w = false := by
  simp only [checkNfaAbsentSubset, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have inv : ∀ (curReach curS : List Nat) (ws : List Nat) (ss : List (List Nat)),
      (∀ q ∈ curReach, q ∈ curS) →
      checkNfaAbsentSteps N curS ws ss = true →
      (nfaRunStates N curReach ws).any (fun q => decide (q ∈ N.accepting)) = false := by
    intro curReach curS ws ss
    induction ws generalizing curReach curS ss with
    | nil =>
      intro hSub hSt
      cases ss with
      | nil =>
        simp only [checkNfaAbsentSteps, List.all_eq_true, decide_eq_true_eq] at hSt
        simp only [nfaRunStates, List.any_eq_false, decide_eq_true_eq]
        exact fun q hq => hSt q (hSub q hq)
      | cons _ _ => simp [checkNfaAbsentSteps] at hSt
    | cons a rest ih =>
      intro hSub hSt
      cases ss with
      | nil => simp [checkNfaAbsentSteps] at hSt
      | cons nextS restS =>
        simp only [checkNfaAbsentSteps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hSt
        apply ih (curReach.flatMap fun q => N.next q a) nextS restS ?_ hSt.2
        intro q' hq'
        rcases List.mem_flatMap.mp hq' with ⟨q, hq, hstep⟩
        exact hSt.1 q (hSub q hq) q' hstep
  exact inv N.inits s0 w steps h.1 h.2

/-! ### Deterministic Finite Automata (`FinDfa`) & `Shape B` `LogUp` PIOP Lowering -/

structure FinDfa where
  numStates : Nat
  alphabetSize : Nat
  init : Nat
  acc : Nat → Bool
  step : Nat → Nat → Nat

def FinDfa.WF (A : FinDfa) : Prop :=
  A.init < A.numStates ∧ ∀ q < A.numStates, ∀ a < A.alphabetSize, A.step q a < A.numStates

def finDfaRunFrom (A : FinDfa) (q : Nat) : List Nat → Nat
  | [] => q
  | a :: ws => finDfaRunFrom A (A.step q a) ws

def finDfaAccepts (A : FinDfa) (w : List Nat) : Bool :=
  A.acc (finDfaRunFrom A A.init w)

def complementFinDfa (A : FinDfa) : FinDfa :=
  { A with acc := fun q => !A.acc q }

theorem complementFinDfa_runFrom (A : FinDfa) (q : Nat) (w : List Nat) :
    finDfaRunFrom (complementFinDfa A) q w = finDfaRunFrom A q w := by
  induction w generalizing q <;> simp_all [finDfaRunFrom, complementFinDfa]

theorem complementFinDfa_exact (A : FinDfa) (w : List Nat) :
    finDfaAccepts (complementFinDfa A) w = !finDfaAccepts A w := by
  unfold finDfaAccepts
  rw [complementFinDfa_runFrom]
  rfl

/-- Radix $2^{20} = 1048576$ so 3-tuples `[q, a, nextQ]` pack injectively into `Fp61` ($2^{60} < p_{61}$). -/
def dfaTupleRadix : Nat := 1048576

def FinDfa.RadixSafe (A : FinDfa) : Bool :=
  decide (A.numStates < dfaTupleRadix) && decide (A.alphabetSize < dfaTupleRadix)

def dfaTransitionRows (A : FinDfa) : List (List Nat) :=
  (List.range A.numStates).flatMap (fun q =>
    (List.range A.alphabetSize).map (fun a => [q, a, A.step q a]))

theorem mem_dfaTransitionRows_iff (A : FinDfa) (q a nextQ : Nat) :
    [q, a, nextQ] ∈ dfaTransitionRows A ↔
      q < A.numStates ∧ a < A.alphabetSize ∧ A.step q a = nextQ := by
  unfold dfaTransitionRows
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨q', hq', a', ha', hEq⟩
    simp only [List.cons.injEq, and_true] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨hq', ha', rfl⟩
  · rintro ⟨hq, ha, rfl⟩
    exact ⟨q, hq, a, ha, rfl⟩

theorem dfaTransitionRows_nodup (A : FinDfa) : (dfaTransitionRows A).Nodup := by
  unfold dfaTransitionRows
  have disj : ∀ {l : List Nat} {f : Nat → List (List Nat)},
      l.Nodup → (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ r, r ∈ f x → r ∈ f y → False) →
      (l.flatMap f).Nodup := by
    intro l f hl hf hd
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨hf x List.mem_cons_self,
        ih hl.2 (fun u hu => hf u (List.mem_cons_of_mem x hu))
          (fun u hu v hv hne r hr1 hr2 => hd u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) hne r hr1 hr2),
        fun r1 hr1 r2 hr2 heq => ?_⟩
      subst heq
      rcases List.mem_flatMap.mp hr2 with ⟨y, hy, hry⟩
      exact hd x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun he => hl.1 (he ▸ hy)) r1 hr1 hry
  apply disj List.nodup_range
  · intro q _
    apply nodup_map_of_lt_inj _ _ (pairwise_lt_range _)
    intro a1 _ a2 _ hlt hEq
    simp only [List.cons.injEq] at hEq; omega
  · intro q1 _ q2 _ hne r hr1 hr2
    rcases List.mem_map.mp hr1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hr2 with ⟨_, _, hEq⟩
    simp only [List.cons.injEq] at hEq
    exact hne hEq.1.symm

def dfaLookupTable (A : FinDfa) : StaticLookupTable where
  tableId := 0
  name := "dfa_transitions"
  entries := (dfaTransitionRows A).map (packTupleFp61 dfaTupleRadix)

theorem dfaLookupTable_nodup {A : FinDfa} (hWF : A.WF) (hRad : A.RadixSafe = true) :
    (dfaLookupTable A).entries.Nodup := by
  simp only [FinDfa.RadixSafe, Bool.and_eq_true, decide_eq_true_eq] at hRad
  unfold dfaLookupTable; dsimp only
  have hRowBnd : ∀ r ∈ dfaTransitionRows A, r.length = 3 ∧ ∀ x ∈ r, x < dfaTupleRadix := by
    intro r hr
    unfold dfaTransitionRows at hr
    rcases List.mem_flatMap.mp hr with ⟨q, hq, hr'⟩
    rcases List.mem_map.mp hr' with ⟨a, ha, rfl⟩
    rw [List.mem_range] at hq ha
    have hNext := hWF.2 q hq a ha
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have mapInj : ∀ {l : List (List Nat)}, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, packTupleFp61 dfaTupleRadix x = packTupleFp61 dfaTupleRadix y → x = y) →
      (l.map (packTupleFp61 dfaTupleRadix)).Nodup := by
    intro l hl hinj
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨y, hy, heq⟩ => hl.1 (hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) heq.symm ▸ hy),
        ih hl.2 (fun u hu v hv => hinj u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv))⟩
  apply mapInj (dfaTransitionRows_nodup A)
  intro r1 hr1 r2 hr2 hEq
  exact packTupleFp61_injective (arity := 3) (by decide : 0 < dfaTupleRadix)
    (by decide : dfaTupleRadix ^ 3 ≤ p61)
    (hRowBnd r1 hr1).1 (hRowBnd r2 hr2).1 (hRowBnd r1 hr1).2 (hRowBnd r2 hr2).2 hEq

structure DfaPiopProof where
  states : List Nat -- length = w.length + 1 (`q_0, q_1, ..., q_n`)
  transMults : StaticLookupMultWitness
  deriving DecidableEq, Repr

def collectDfaQueries : List Nat → List Nat → Option (List (List Nat))
  | [_], [] => some []
  | q :: qNext :: qs, a :: ws =>
    match collectDfaQueries (qNext :: qs) ws with
    | some rest => some ([q, a, qNext] :: rest)
    | none => none
  | _, _ => none

def verifyDfaPiop (A : FinDfa) (w : List Nat) (proof : DfaPiopProof) (challenges : List Fp61) : Bool :=
  A.RadixSafe &&
  w.all (fun a => decide (a < A.alphabetSize)) &&
  proof.states.all (fun q => decide (q < A.numStates)) &&
  decide (proof.states.head? = some A.init) &&
  (match proof.states.getLast? with | some qf => A.acc qf | none => false) &&
  match collectDfaQueries proof.states w with
  | none => false
  | some rawQueries =>
    let packed := rawQueries.map (packTupleFp61 dfaTupleRadix)
    let tbl := dfaLookupTable A
    decide (packed.length < p61) &&
    decide (tbl.entries.length + packed.length < challenges.length) &&
    challenges.all (fun γ => checkShapeBAt tbl proof.transMults packed γ)

def buildDfaStates (A : FinDfa) (q : Nat) : List Nat → List Nat
  | [] => [q]
  | a :: ws => q :: buildDfaStates A (A.step q a) ws

def proveDfaPiop (A : FinDfa) (w : List Nat) : DfaPiopProof :=
  let states := buildDfaStates A A.init w
  let rawQueries := (collectDfaQueries states w).getD []
  let packed := rawQueries.map (packTupleFp61 dfaTupleRadix)
  ⟨states, computeShapeBMult (dfaLookupTable A) packed⟩

/-- Compiled `Law #1` `PiopDescriptor` for a `FinDfa` (witness column width = `1` state column over shared input). -/
structure CompiledAutomatonPiop where
  descriptor : PiopDescriptor
  witnessWidth : Nat
  deriving DecidableEq, Repr

def compileDfaToPiop (A : FinDfa) : CompiledAutomatonPiop :=
  let transTbl : StaticTableDecl := {
    tableId := 0
    name := "dfa_transitions"
    arity := 3
    multMode := "prover_supplied_mult"
    rows := dfaTransitionRows A
  }
  {
    witnessWidth := 1
    descriptor := {
      schemaVersion := 1
      name := "dfa_shape_b_piop"
      primeModulus := p61
      extensionDegree := 5
      sorts := [
        { sortId := 0, name := "shared_input_stream", width := 1 },
        { sortId := 1, name := "dfa_state_column", width := 1 }
      ]
      staticTables := [transTbl]
      constraints := [
        .PolyGate "dfa_init_pin" 1 (some 0) (.sub (.col 1 0 0) (.const A.init)),
        .LookupPull "dfa_step_lookup" 1 0 (.const 1)
          [.col 1 0 0, .col 0 0 0, .col 1 0 1]
      ]
    }
  }

private theorem collectDfaQueries_sound (A : FinDfa) :
    ∀ (states w : List Nat) (qs : List (List Nat)) (q : Nat),
      states.head? = some q →
      collectDfaQueries states w = some qs →
      (∀ r ∈ qs, r ∈ dfaTransitionRows A) →
      states.getLast? = some (finDfaRunFrom A q w)
  | [q₀], [], _, q, hHead, _, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hHead; subst hHead
    rfl
  | [_], _ :: _, _, _, _, hCol, _ => by simp [collectDfaQueries] at hCol
  | [], _, _, _, hHead, _, _ => by simp at hHead
  | _ :: _ :: _, [], _, _, _, hCol, _ => by simp [collectDfaQueries] at hCol
  | q₀ :: q₁ :: restS, a :: ws, qs, q, hHead, hCol, hMem => by
    simp only [List.head?_cons, Option.some.injEq] at hHead; subst hHead
    simp only [collectDfaQueries] at hCol
    cases hRec : collectDfaQueries (q₁ :: restS) ws <;> rw [hRec] at hCol
    · simp at hCol
    · simp only [Option.some.injEq] at hCol; subst hCol
      have hStep := ((mem_dfaTransitionRows_iff A q₀ a q₁).mp (hMem _ List.mem_cons_self)).2.2
      subst hStep
      have ih := collectDfaQueries_sound A (A.step q₀ a :: restS) ws _ (A.step q₀ a) rfl hRec
        (fun r hr => hMem r (List.mem_cons_of_mem _ hr))
      simpa [finDfaRunFrom] using ih

private theorem collectDfaQueries_bounds :
    ∀ (states w : List Nat) (qs : List (List Nat)),
      (∀ q ∈ states, q < dfaTupleRadix) →
      (∀ a ∈ w, a < dfaTupleRadix) →
      collectDfaQueries states w = some qs →
      ∀ r ∈ qs, r.length = 3 ∧ ∀ x ∈ r, x < dfaTupleRadix
  | [_], [], qs, _, _, hCol, r, hr => by simp [collectDfaQueries] at hCol; subst hCol; cases hr
  | [_], _ :: _, _, _, _, hCol, _, _ => by simp [collectDfaQueries] at hCol
  | [], _, _, _, _, hCol, _, _ => by simp [collectDfaQueries] at hCol
  | _ :: _ :: _, [], _, _, _, hCol, _, _ => by simp [collectDfaQueries] at hCol
  | q₀ :: q₁ :: restS, a :: ws, qs, hSB, hWB, hCol, r, hr => by
    simp only [collectDfaQueries] at hCol
    cases hRec : collectDfaQueries (q₁ :: restS) ws <;> rw [hRec] at hCol
    · simp at hCol
    · simp only [Option.some.injEq] at hCol; subst hCol
      rcases List.mem_cons.mp hr with rfl | htail
      · refine ⟨rfl, fun x hx => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hSB x List.mem_cons_self
        · exact hWB x List.mem_cons_self
        · exact hSB x (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact collectDfaQueries_bounds (q₁ :: restS) ws _
          (fun u hu => hSB u (List.mem_cons_of_mem _ hu))
          (fun b hb => hWB b (List.mem_cons_of_mem _ hb)) hRec r htail

private theorem buildDfaStates_spec (A : FinDfa) (hWF : A.WF) :
    ∀ (w : List Nat) (q : Nat), q < A.numStates → (∀ a ∈ w, a < A.alphabetSize) →
      (buildDfaStates A q w).head? = some q ∧
      (buildDfaStates A q w).getLast? = some (finDfaRunFrom A q w) ∧
      (∀ s ∈ buildDfaStates A q w, s < A.numStates) ∧
      ∃ qs, collectDfaQueries (buildDfaStates A q w) w = some qs ∧
        qs.length = w.length ∧ ∀ r ∈ qs, r ∈ dfaTransitionRows A
  | [], q, hq, _ =>
    ⟨rfl, rfl, fun s hs => by simp [buildDfaStates] at hs; subst hs; exact hq,
     [], rfl, rfl, fun _ hm => nomatch hm⟩
  | a :: ws, q, hq, hw => by
    have ha : a < A.alphabetSize := hw a List.mem_cons_self
    have hNext : A.step q a < A.numStates := hWF.2 q hq a ha
    obtain ⟨hH, hL, hAllS, qs, hCol, hLen, hMem⟩ :=
      buildDfaStates_spec A hWF ws (A.step q a) hNext (fun b hb => hw b (List.mem_cons_of_mem a hb))
    refine ⟨rfl, ?_, ?_, [q, a, A.step q a] :: qs, ?_, by simp [hLen], ?_⟩
    · cases hb : buildDfaStates A (A.step q a) ws with
      | nil => rw [hb] at hH; simp at hH
      | cons s₀ ss =>
        rw [hb] at hL
        simpa [buildDfaStates, hb, finDfaRunFrom] using hL
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact hq
      · exact hAllS s ht
    · cases hb : buildDfaStates A (A.step q a) ws with
      | nil => rw [hb] at hH; simp at hH
      | cons s₀ ss =>
        rw [hb] at hH hCol
        simp only [List.head?_cons, Option.some.injEq] at hH; subst hH
        simp [buildDfaStates, hb, collectDfaQueries, hCol]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | ht
      · exact (mem_dfaTransitionRows_iff A q a (A.step q a)).mpr ⟨hq, ha, rfl⟩
      · exact hMem r ht

/-- **DFA $\leftrightarrow$ `Shape B` `LookupPull` PIOP Soundness & Completeness (`dfaPiop_sound_complete`)**. -/
theorem dfaPiop_sound_complete (A : FinDfa) (hWF : A.WF) (hRad : A.RadixSafe = true)
    (w : List Nat) (hw : ∀ a ∈ w, a < A.alphabetSize)
    (challenges : List Fp61) (hChNd : challenges.Nodup)
    (hWLt : w.length < p61)
    (hDeg : (dfaLookupTable A).entries.length + w.length < challenges.length) :
    (∀ proof, verifyDfaPiop A w proof challenges = true → finDfaAccepts A w = true) ∧
    (finDfaAccepts A w = true → verifyDfaPiop A w (proveDfaPiop A w) challenges = true) := by
  have hTblNd := dfaLookupTable_nodup hWF hRad
  simp only [FinDfa.RadixSafe, Bool.and_eq_true, decide_eq_true_eq] at hRad
  refine ⟨?_, ?_⟩
  · intro proof hVer
    unfold verifyDfaPiop at hVer
    cases hCol : collectDfaQueries proof.states w <;> rw [hCol] at hVer
    · simp at hVer
    · rename_i rawQueries
      cases hLast : proof.states.getLast? <;> rw [hLast] at hVer
      · simp at hVer
      · rename_i qf
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hVer
        rcases hVer with ⟨⟨⟨⟨⟨_, _⟩, hStB⟩, hHead⟩, hAccQf⟩, ⟨⟨hQLt, hDegP⟩, hShB⟩⟩
        obtain ⟨hMemPacked, _⟩ := shapeB_staticLookup_sound (dfaLookupTable A) proof.transMults
          (rawQueries.map (packTupleFp61 dfaTupleRadix)) challenges hChNd hTblNd hQLt hDegP hShB
        have hQBnd := collectDfaQueries_bounds proof.states w rawQueries
          (fun q hq => Nat.lt_trans (hStB q hq) hRad.1)
          (fun a ha => Nat.lt_trans (hw a ha) hRad.2) hCol
        have hRowBnd : ∀ r ∈ dfaTransitionRows A, r.length = 3 ∧ ∀ x ∈ r, x < dfaTupleRadix := by
          intro r hr
          unfold dfaTransitionRows at hr
          rcases List.mem_flatMap.mp hr with ⟨q, hq, hr'⟩
          rcases List.mem_map.mp hr' with ⟨a, ha, rfl⟩
          rw [List.mem_range] at hq ha
          have hNext := hWF.2 q hq a ha
          refine ⟨rfl, fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        have hRawMem : ∀ r ∈ rawQueries, r ∈ dfaTransitionRows A := by
          intro r hr
          have hp := hMemPacked _ (List.mem_map_of_mem hr)
          unfold dfaLookupTable at hp; dsimp only at hp
          rcases List.mem_map.mp hp with ⟨t, ht, hEq⟩
          have hrEq := packTupleFp61_injective (arity := 3) (by decide : 0 < dfaTupleRadix)
            (by decide : dfaTupleRadix ^ 3 ≤ p61)
            (hRowBnd t ht).1 (hQBnd r hr).1 (hRowBnd t ht).2 (hQBnd r hr).2 hEq
          exact hrEq ▸ ht
        have hRunLast := collectDfaQueries_sound A proof.states w rawQueries A.init hHead hCol hRawMem
        rw [hLast] at hRunLast; cases hRunLast
        exact hAccQf
  · intro hAcc
    obtain ⟨hH, hL, hAllS, qs, hCol, hLen, hMem⟩ := buildDfaStates_spec A hWF w A.init hWF.1 hw
    unfold verifyDfaPiop proveDfaPiop
    have hRadBool : A.RadixSafe = true := by simp [FinDfa.RadixSafe, hRad.1, hRad.2]
    have hwAll : w.all (fun a => decide (a < A.alphabetSize)) = true :=
      List.all_eq_true.mpr fun a ha => decide_eq_true (hw a ha)
    have hsAll : (buildDfaStates A A.init w).all (fun q => decide (q < A.numStates)) = true :=
      List.all_eq_true.mpr fun q hq => decide_eq_true (hAllS q hq)
    have hSubP : ∀ p ∈ qs.map (packTupleFp61 dfaTupleRadix), p ∈ (dfaLookupTable A).entries := by
      intro p hp; rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
      exact List.mem_map_of_mem (hMem r hr)
    have hShB : challenges.all (fun γ =>
        checkShapeBAt (dfaLookupTable A)
          (computeShapeBMult (dfaLookupTable A) (qs.map (packTupleFp61 dfaTupleRadix)))
          (qs.map (packTupleFp61 dfaTupleRadix)) γ) = true := by
      rw [List.all_eq_true]; intro γ _
      exact shapeB_staticLookup_complete _ _ hTblNd (by simp [hLen, hWLt]) hSubP γ
    simp only [hRadBool, hwAll, hsAll, hH, hL, hCol, Option.getD_some, List.length_map, hLen]
    unfold finDfaAccepts at hAcc
    simp [hAcc, hWLt, hDeg, hShB]

/-- `theorem`: Forging a DFA state transition to reach an accepting state on a rejected word fails! -/
theorem falsifier_dfa_forged_transition_rejected :
    let dfa : FinDfa := ⟨2, 2, 0, (· == 1), fun _ a => if a == 1 then 1 else 0⟩
    let forgedProof : DfaPiopProof := ⟨[0, 1], ⟨[1, 0, 0, 0]⟩⟩
    let chs : List Fp61 := (List.range 10).map (fun i => Fp61.ofNat (i + 50))
    finDfaAccepts dfa [0] = false ∧
    verifyDfaPiop dfa [0] forgedProof chs = false := by
  decide

/-! ## 2. Alur–Madhusudan `DetVpa` over Partitioned `VAlphabet` & Call-Epoch `LinMem` Stack -/

/-- Partitioned visibly pushdown alphabet (`Call S | Ret S | Int L`): prevents `[}` conflation! -/
inductive VAlphabet (S L : Type) where
  | call (s : S)
  | ret (s : S)
  | int (a : L)
  deriving DecidableEq, Repr

structure DetVpa (S L Q Γ : Type) where
  init : Q
  acc : Q → Bool
  stepInt : Q → L → Q
  stepCall : Q → S → Q × Γ
  stepRet : Q → Γ → S → Q

section DetVpaTheory
variable {S L Q Γ Q₁ Γ₁ Q₂ Γ₂ : Type} [DecidableEq S]

def vpaStepCfg (M : DetVpa S L Q Γ) (c : Q × List (Γ × S)) :
    VAlphabet S L → Option (Q × List (Γ × S))
  | .int a => some (M.stepInt c.1 a, c.2)
  | .call s => some ((M.stepCall c.1 s).1, ((M.stepCall c.1 s).2, s) :: c.2)
  | .ret s =>
    match c.2 with
    | [] => none
    | top :: rest => if decide (top.2 = s) then some (M.stepRet c.1 top.1 s, rest) else none

def vpaRunFrom (M : DetVpa S L Q Γ) :
    Option (Q × List (Γ × S)) → List (VAlphabet S L) → Option (Q × List (Γ × S))
  | c, [] => c
  | c, x :: w => vpaRunFrom M (c.bind fun cfg => vpaStepCfg M cfg x) w

def runDetVpa (M : DetVpa S L Q Γ) (w : List (VAlphabet S L)) : Option (Q × List (Γ × S)) :=
  vpaRunFrom M (some (M.init, [])) w

def vpaAccepts (M : DetVpa S L Q Γ) (w : List (VAlphabet S L)) : Bool :=
  match runDetVpa M w with
  | some (q, []) => M.acc q
  | _ => false

def vpaStepSorts (st : List S) : VAlphabet S L → Option (List S)
  | .int _ => some st
  | .call s => some (s :: st)
  | .ret s =>
    match st with
    | [] => none
    | top :: rest => if decide (top = s) then some rest else none

def vpaSortsFrom : Option (List S) → List (VAlphabet S L) → Option (List S)
  | c, [] => c
  | c, x :: w => vpaSortsFrom (c.bind fun st => vpaStepSorts st x) w

def wellMatched (w : List (VAlphabet S L)) : Bool :=
  match vpaSortsFrom (some ([] : List S)) w with
  | some [] => true
  | _ => false

private def skelCfg (c : Q × List (Γ × S)) : List S := c.2.map Prod.snd

private theorem vpaStepCfg_skel (M : DetVpa S L Q Γ) (c : Q × List (Γ × S)) (x : VAlphabet S L) :
    (vpaStepCfg M c x).map skelCfg = vpaStepSorts (skelCfg c) x := by
  obtain ⟨q, st⟩ := c
  cases x with
  | int _ => rfl
  | call _ => rfl
  | ret s =>
    cases st with
    | nil => rfl
    | cons top rest =>
      simp only [vpaStepCfg, skelCfg, List.map_cons, vpaStepSorts]
      cases decide (top.2 = s) <;> rfl

theorem vpaRunFrom_skel (M : DetVpa S L Q Γ) :
    ∀ (w : List (VAlphabet S L)) (c : Option (Q × List (Γ × S))),
      (vpaRunFrom M c w).map skelCfg = vpaSortsFrom (c.map skelCfg) w
  | [], _ => rfl
  | x :: w, c => by
    simp only [vpaRunFrom, vpaSortsFrom]
    rw [vpaRunFrom_skel M w]
    congr 1
    cases c with
    | none => rfl
    | some cfg => exact vpaStepCfg_skel M cfg x

theorem vpaAccepts_cases (M : DetVpa S L Q Γ) (w : List (VAlphabet S L)) :
    (wellMatched w = false ∧ vpaAccepts M w = false) ∨
      ∃ q, runDetVpa M w = some (q, []) ∧ wellMatched w = true ∧ vpaAccepts M w = M.acc q := by
  have hs : (runDetVpa M w).map skelCfg = vpaSortsFrom (some []) w :=
    vpaRunFrom_skel M w (some (M.init, []))
  unfold vpaAccepts wellMatched
  cases hr : runDetVpa M w with
  | none => rw [hr] at hs; rw [← hs]; exact .inl ⟨rfl, rfl⟩
  | some cfg =>
    obtain ⟨q, st⟩ := cfg
    rw [hr] at hs; rw [← hs]
    cases st with
    | nil => exact .inr ⟨q, rfl, rfl, rfl⟩
    | cons _ _ => exact .inl ⟨rfl, rfl⟩

def complementVpa (M : DetVpa S L Q Γ) : DetVpa S L Q Γ := { M with acc := fun q => !M.acc q }

theorem vpaRunFrom_complement (M : DetVpa S L Q Γ) :
    ∀ (w : List (VAlphabet S L)) (c : Option (Q × List (Γ × S))),
      vpaRunFrom (complementVpa M) c w = vpaRunFrom M c w
  | [], _ => rfl
  | x :: w, c => by
    simp only [vpaRunFrom]
    have hstep : (c.bind fun cfg => vpaStepCfg (complementVpa M) cfg x) =
        (c.bind fun cfg => vpaStepCfg M cfg x) := by
      cases c with | none => rfl | some _ => cases x <;> rfl
    rw [hstep, vpaRunFrom_complement M w]

/-- **Exact VPA Complementation on Well-Matched Words (`vpaAccepts_complement`)**. -/
theorem vpaAccepts_complement (M : DetVpa S L Q Γ) {w : List (VAlphabet S L)}
    (hw : wellMatched w = true) :
    vpaAccepts (complementVpa M) w = !vpaAccepts M w := by
  rcases vpaAccepts_cases M w with ⟨hwf, _⟩ | ⟨q, hr, _, ha⟩
  · rw [hw] at hwf; cases hwf
  · rw [ha]
    have hc : runDetVpa (complementVpa M) w = some (q, []) := by
      rw [← hr]; exact vpaRunFrom_complement M w _
    unfold vpaAccepts; rw [hc]; rfl

def prodVpa (f : Bool → Bool → Bool) (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂) :
    DetVpa S L (Q₁ × Q₂) (Γ₁ × Γ₂) where
  init := (M₁.init, M₂.init)
  acc q := f (M₁.acc q.1) (M₂.acc q.2)
  stepInt q a := (M₁.stepInt q.1 a, M₂.stepInt q.2 a)
  stepCall q s :=
    (((M₁.stepCall q.1 s).1, (M₂.stepCall q.2 s).1), ((M₁.stepCall q.1 s).2, (M₂.stepCall q.2 s).2))
  stepRet q γ s := (M₁.stepRet q.1 γ.1 s, M₂.stepRet q.2 γ.2 s)

def intersectVpa (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂) := prodVpa (· && ·) M₁ M₂
def unionVpa (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂) := prodVpa (· || ·) M₁ M₂

private def vpaProjL (c : (Q₁ × Q₂) × List ((Γ₁ × Γ₂) × S)) : Q₁ × List (Γ₁ × S) :=
  (c.1.1, c.2.map fun g => (g.1.1, g.2))
private def vpaProjR (c : (Q₁ × Q₂) × List ((Γ₁ × Γ₂) × S)) : Q₂ × List (Γ₂ × S) :=
  (c.1.2, c.2.map fun g => (g.1.2, g.2))

private theorem vpaRunFrom_proj (f : Bool → Bool → Bool) (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂) :
    ∀ (w : List (VAlphabet S L)) (c : Option ((Q₁ × Q₂) × List ((Γ₁ × Γ₂) × S))),
      (vpaRunFrom (prodVpa f M₁ M₂) c w).map vpaProjL = vpaRunFrom M₁ (c.map vpaProjL) w ∧
      (vpaRunFrom (prodVpa f M₁ M₂) c w).map vpaProjR = vpaRunFrom M₂ (c.map vpaProjR) w
  | [], _ => ⟨rfl, rfl⟩
  | x :: w, c => by
    simp only [vpaRunFrom]
    rw [(vpaRunFrom_proj f M₁ M₂ w _).1, (vpaRunFrom_proj f M₁ M₂ w _).2]
    cases c with
    | none => exact ⟨rfl, rfl⟩
    | some cfg =>
      obtain ⟨q, st⟩ := cfg
      have hstep : (vpaStepCfg (prodVpa f M₁ M₂) (q, st) x).map vpaProjL = vpaStepCfg M₁ (vpaProjL (q, st)) x ∧
          (vpaStepCfg (prodVpa f M₁ M₂) (q, st) x).map vpaProjR = vpaStepCfg M₂ (vpaProjR (q, st)) x := by
        cases x with
        | int _ => exact ⟨rfl, rfl⟩
        | call _ => exact ⟨rfl, rfl⟩
        | ret s =>
          cases st with
          | nil => exact ⟨rfl, rfl⟩
          | cons top rest =>
            simp only [vpaStepCfg, vpaProjL, vpaProjR, List.map_cons]
            cases decide (top.2 = s) <;> exact ⟨rfl, rfl⟩
      exact ⟨congrArg (vpaRunFrom M₁ · w) hstep.1, congrArg (vpaRunFrom M₂ · w) hstep.2⟩

theorem vpaAccepts_intersect (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂)
    (w : List (VAlphabet S L)) :
    vpaAccepts (intersectVpa M₁ M₂) w = (vpaAccepts M₁ w && vpaAccepts M₂ w) := by
  have h1 := (vpaRunFrom_proj (· && ·) M₁ M₂ w (some ((M₁.init, M₂.init), []))).1
  have h2' := (vpaRunFrom_proj (· && ·) M₁ M₂ w (some ((M₁.init, M₂.init), []))).2
  simp only [Option.map_some, vpaProjL, vpaProjR, List.map_nil] at h1 h2'
  unfold vpaAccepts intersectVpa runDetVpa
  have hInit : (prodVpa (· && ·) M₁ M₂).init = (M₁.init, M₂.init) := rfl
  rw [hInit, ← h1, ← h2']
  cases vpaRunFrom (prodVpa (· && ·) M₁ M₂) (some ((M₁.init, M₂.init), [])) w with
  | none => rfl
  | some cfg => rcases cfg with ⟨_, _ | _⟩ <;> rfl

theorem vpaAccepts_union (M₁ : DetVpa S L Q₁ Γ₁) (M₂ : DetVpa S L Q₂ Γ₂)
    (w : List (VAlphabet S L)) :
    vpaAccepts (unionVpa M₁ M₂) w = (vpaAccepts M₁ w || vpaAccepts M₂ w) := by
  have h1 := (vpaRunFrom_proj (· || ·) M₁ M₂ w (some ((M₁.init, M₂.init), []))).1
  have h2 := (vpaRunFrom_proj (· || ·) M₁ M₂ w (some ((M₁.init, M₂.init), []))).2
  simp only [Option.map_some, vpaProjL, vpaProjR, List.map_nil] at h1 h2
  unfold vpaAccepts unionVpa runDetVpa
  have hInit : (prodVpa (· || ·) M₁ M₂).init = (M₁.init, M₂.init) := rfl
  rw [hInit, ← h1, ← h2]
  cases vpaRunFrom (prodVpa (· || ·) M₁ M₂) (some ((M₁.init, M₂.init), [])) w with
  | none => rfl
  | some cfg => rcases cfg with ⟨_, _ | _⟩ <;> rfl

end DetVpaTheory

inductive JsonBracket where
  | curly  -- `{` / `}`
  | square -- `[` / `]`
  deriving DecidableEq, Repr

/-- `theorem` (`Law L3` Partitioned `VAlphabet`): `[}` (`[.call .square, .ret .curly]`) is rejected
    both by `wellMatched` and by EVERY `DetVpa` over `JsonBracket`! -/
theorem falsifier_vpa_mismatched_bracket_sort_rejected (M : DetVpa JsonBracket Nat Nat Nat) :
    let badWord : List (VAlphabet JsonBracket Nat) := [.call .square, .ret .curly]
    wellMatched badWord = false ∧ vpaAccepts M badWord = false := by
  rcases vpaAccepts_cases M [.call .square, .ret .curly] with h | ⟨_, _, hw, _⟩
  · exact h
  · exfalso; revert hw; decide

/-! ### `compileVpaToPiop`: Call-Epoch `(callStepId, parentCallId, sort, gamma)` `LinMem` Lowering -/

/-- Finite numeric `DetVpa` for canonical `PiopIr` lowering. -/
structure FinDetVpa where
  numStates : Nat
  numSorts : Nat
  numInts : Nat
  numGammas : Nat
  model : DetVpa Nat Nat Nat Nat

def vpaStackRadix : Nat := 32768 -- $32768^4 = 2^{60} < p_{61}$

def FinDetVpa.WF (V : FinDetVpa) : Prop :=
  V.model.init < V.numStates ∧
  (∀ q < V.numStates, ∀ a < V.numInts, V.model.stepInt q a < V.numStates) ∧
  (∀ q < V.numStates, ∀ s < V.numSorts,
    (V.model.stepCall q s).1 < V.numStates ∧ (V.model.stepCall q s).2 < V.numGammas) ∧
  (∀ q < V.numStates, ∀ γ < V.numGammas, ∀ s < V.numSorts, V.model.stepRet q γ s < V.numStates)

def FinDetVpa.RadixSafe (V : FinDetVpa) : Bool :=
  decide (V.numStates < vpaStackRadix) &&
  decide (V.numSorts < vpaStackRadix) &&
  decide (V.numInts < vpaStackRadix) &&
  decide (V.numGammas < vpaStackRadix)

/-- One trace row of the VPA PIOP witness at step `t` (`0 ≤ t < w.length`). -/
structure VpaStepRow where
  state : Nat
  openCallId : Nat   -- `0` when stack is empty, `t_call + 1` when innermost open call was at `t_call`
  nextState : Nat
  nextOpenCallId : Nat
  frameGamma : Nat   -- pushed `γ` on `.call`, witnessed popped `γ` on `.ret`, `0` on `.int`
  deriving DecidableEq, Repr

/-- Collects `(pushes, pops)` 4-tuples `[callStepId, parentCallId, sort, gamma]` while checking
    local transition & continuity equations!
    - On `.call s` at step `t`: `nextOpenCallId = t + 1`, pushes `[t + 1, openCallId, s, gamma]`.
    - On `.ret s` at step `t`: requires `0 < openCallId`, pops `[openCallId, nextOpenCallId, s, gamma]`. -/
def checkVpaRowsLocal (V : FinDetVpa) :
    Nat → Nat → Nat → List (VAlphabet Nat Nat) → List VpaStepRow →
    Option (Nat × Nat × List (List Nat) × List (List Nat))
  | _, curQ, curCallId, [], [] => some (curQ, curCallId, [], [])
  | stepIdx, curQ, curCallId, sym :: ws, row :: rows =>
    let bndOk :=
      decide (row.state = curQ) &&
      decide (row.openCallId = curCallId) &&
      decide (row.state < V.numStates) &&
      decide (row.nextState < V.numStates) &&
      decide (row.openCallId < vpaStackRadix) &&
      decide (row.nextOpenCallId < vpaStackRadix) &&
      decide (row.frameGamma < V.numGammas) &&
      decide (stepIdx + 1 < vpaStackRadix)
    if !bndOk then none
    else
      match sym with
      | .int a =>
        if decide (a < V.numInts) &&
           decide (row.nextState = V.model.stepInt row.state a) &&
           decide (row.nextOpenCallId = row.openCallId) then
          checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows
        else none
      | .call s =>
        let (q', γ) := V.model.stepCall row.state s
        if decide (s < V.numSorts) &&
           decide (row.nextState = q') &&
           decide (row.frameGamma = γ) &&
           decide (row.nextOpenCallId = stepIdx + 1) then
          match checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | some (qf, cf, pushes, pops) =>
            some (qf, cf, [stepIdx + 1, row.openCallId, s, row.frameGamma] :: pushes, pops)
          | none => none
        else none
      | .ret s =>
        if decide (s < V.numSorts) &&
           decide (0 < row.openCallId) &&
           decide (row.nextState = V.model.stepRet row.state row.frameGamma s) then
          match checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | some (qf, cf, pushes, pops) =>
            some (qf, cf, pushes, [row.openCallId, row.nextOpenCallId, s, row.frameGamma] :: pops)
          | none => none
        else none
  | _, _, _, _, _ => none

/-- Full algebraic `Fp61` PIOP verifier for `FinDetVpa` using `LinMem` characteristic polynomials! -/
def verifyVpaPiop (V : FinDetVpa) (w : List (VAlphabet Nat Nat))
    (rows : List VpaStepRow) (challenges : List Fp61) : Bool :=
  V.RadixSafe &&
  match checkVpaRowsLocal V 0 V.model.init 0 w rows with
  | none => false
  | some (qf, finalCallId, pushes, pops) =>
    let pPushes := pushes.map (packTupleFp61 vpaStackRadix)
    let pPops := pops.map (packTupleFp61 vpaStackRadix)
    decide (finalCallId = 0) &&
    V.model.acc qf &&
    decide (max pPushes.length pPops.length < challenges.length) &&
    challenges.all (fun γ => decide ((charPoly pPushes).eval γ = (charPoly pPops).eval γ))

/-- Honest VPA trace builder tracking `(q, openCallId, taggedStack)`. -/
def buildVpaRowsAux (V : FinDetVpa) :
    Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) → List (VAlphabet Nat Nat) → List VpaStepRow
  | _, _, _, _, [] => []
  | stepIdx, q, openId, st, .int a :: ws =>
    let q' := V.model.stepInt q a
    ⟨q, openId, q', openId, 0⟩ :: buildVpaRowsAux V (stepIdx + 1) q' openId st ws
  | stepIdx, q, openId, st, .call s :: ws =>
    let (q', γ) := V.model.stepCall q s
    let newId := stepIdx + 1
    ⟨q, openId, q', newId, γ⟩ ::
      buildVpaRowsAux V (stepIdx + 1) q' newId ((newId, openId, s, γ) :: st) ws
  | stepIdx, q, openId, st, .ret s :: ws =>
    match st with
    | [] => []
    | (_, parentId, _, γ) :: rest =>
      let q' := V.model.stepRet q γ s
      ⟨q, openId, q', parentId, γ⟩ :: buildVpaRowsAux V (stepIdx + 1) q' parentId rest ws

def proveVpaPiop (V : FinDetVpa) (w : List (VAlphabet Nat Nat)) : List VpaStepRow :=
  buildVpaRowsAux V 0 V.model.init 0 [] w

/-- Emit the canonical `Law #1` `PiopDescriptor` for a `FinDetVpa` (`LinMemBus` + `LookupPull`). -/
def compileVpaToPiop (V : FinDetVpa) : PiopDescriptor :=
  let callRows := (List.range V.numStates).flatMap (fun q =>
    (List.range V.numSorts).map (fun s =>
      let (q', γ) := V.model.stepCall q s
      [q, s, q', γ]))
  let retRows := (List.range V.numStates).flatMap (fun q =>
    (List.range V.numGammas).flatMap (fun γ =>
      (List.range V.numSorts).map (fun s =>
        [q, γ, s, V.model.stepRet q γ s])))
  let intRows := (List.range V.numStates).flatMap (fun q =>
    (List.range V.numInts).map (fun a => [q, a, V.model.stepInt q a]))
  {
    schemaVersion := 1
    name := "det_vpa_call_epoch_linmem"
    primeModulus := p61
    extensionDegree := 5
    sorts := [
      { sortId := 0, name := "vpa_input_stream", width := 2 },
      { sortId := 1, name := "vpa_execution_trace", width := 6 }
    ]
    staticTables := [
      { tableId := 0, name := "vpa_call_transitions", arity := 4, multMode := "prover_supplied_mult", rows := callRows },
      { tableId := 1, name := "vpa_ret_transitions", arity := 4, multMode := "prover_supplied_mult", rows := retRows },
      { tableId := 2, name := "vpa_int_transitions", arity := 3, multMode := "prover_supplied_mult", rows := intRows }
    ]
    constraints := [
      -- Initial & final empty-stack pins (`openCallId = 0`)
      .PolyGate "vpa_init_state_and_empty_stack" 1 (some 0)
        (.add (.sub (.col 1 0 0) (.const V.model.init)) (.col 1 1 0)),
      -- Call-epoch tagged LinMem stack bus: [callStepId, parentCallId, sort, gamma]
      .LinMemBus "vpa_call_epoch_stack_bus" 0
        [(1, .col 1 4 0, [.col 1 5 0, .col 1 1 0, .col 0 1 0, .col 1 3 0])]
        [(1, .col 1 4 1, [.col 1 1 0, .col 1 1 1, .col 0 1 0, .col 1 3 0])],
      .LookupPull "vpa_call_lookup" 1 0 (.col 1 4 0) [.col 1 0 0, .col 0 1 0, .col 1 0 1, .col 1 3 0],
      .LookupPull "vpa_ret_lookup" 1 1 (.col 1 4 1) [.col 1 0 0, .col 1 3 0, .col 0 1 0, .col 1 0 1],
      .LookupPull "vpa_int_lookup" 1 2 (.col 1 4 2) [.col 1 0 0, .col 0 1 0, .col 1 0 1],
      -- Strict call-before-return check: 0 < openCallId on returns
      .BeforeBound "vpa_ret_nonempty_stack" 1 (.col 1 4 1) (.const 0) (.col 1 1 0) 16
    ]
  }

/-- Stack-chain invariant linking `openCallId` to the live `DetVpa` stack `List (Γ × S)`! -/
private inductive StackChainInv (pushesAll : List (List Nat)) :
    Nat → List (Nat × Nat) → Prop where
  | empty : StackChainInv pushesAll 0 []
  | cons {callId parentId s γ : Nat} {rest : List (Nat × Nat)} :
      0 < callId →
      [callId, parentId, s, γ] ∈ pushesAll →
      StackChainInv pushesAll parentId rest →
      StackChainInv pushesAll callId ((γ, s) :: rest)

private theorem checkVpaRowsLocal_push_props (V : FinDetVpa) (hRad : V.RadixSafe = true) :
    ∀ (stepIdx curQ curCallId : Nat) (w : List (VAlphabet Nat Nat)) (rows : List VpaStepRow)
      (qf cf : Nat) (pushes pops : List (List Nat)),
      checkVpaRowsLocal V stepIdx curQ curCallId w rows = some (qf, cf, pushes, pops) →
      (∀ p ∈ pushes, p.length = 4 ∧ (∀ x ∈ p, x < vpaStackRadix) ∧ stepIdx < p[0]?.getD 0) ∧
      (∀ p ∈ pops, p.length = 4 ∧ (∀ x ∈ p, x < vpaStackRadix)) ∧
      (pushes.map (fun p => p[0]?.getD 0)).Nodup
  | stepIdx, curQ, curCallId, [], [], qf, cf, pushes, pops, h => by
    simp only [checkVpaRowsLocal, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), List.Pairwise.nil⟩
  | _, _, _, [], _ :: _, _, _, _, _, h => by simp [checkVpaRowsLocal] at h
  | _, _, _, _ :: _, [], _, _, _, _, h => by simp [checkVpaRowsLocal] at h
  | stepIdx, curQ, curCallId, sym :: ws, row :: rows, qf, cf, pushes, pops, h => by
    have hRad' := hRad
    simp only [FinDetVpa.RadixSafe, Bool.and_eq_true, decide_eq_true_eq] at hRad'
    rcases hRad' with ⟨⟨⟨hStR, hSoR⟩, hInR⟩, hGaR⟩
    cases sym with
    | int a =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hInt : (decide (a < V.numInts) && decide (row.nextState = V.model.stepInt row.state a) &&
          decide (row.nextOpenCallId = row.openCallId)) <;> rw [hInt] at h
        · simp at h
        · simp only [↓reduceIte] at h
          obtain ⟨hp1, hp2, hpNd⟩ := checkVpaRowsLocal_push_props V hRad
            (stepIdx + 1) row.nextState row.nextOpenCallId ws rows qf cf pushes pops h
          exact ⟨fun p hp => ⟨(hp1 p hp).1, (hp1 p hp).2.1, by have := (hp1 p hp).2.2; omega⟩, hp2, hpNd⟩
    | call s =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hCall : (decide (s < V.numSorts) && decide (row.nextState = (V.model.stepCall row.state s).1) &&
          decide (row.frameGamma = (V.model.stepCall row.state s).2) &&
          decide (row.nextOpenCallId = stepIdx + 1)) <;> rw [hCall] at h
        · simp at h
        · simp only [↓reduceIte] at h
          cases hRec : checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | none => rw [hRec] at h; simp at h
          | some res =>
            rcases res with ⟨qf', cf', pushes', pops'⟩
            rw [hRec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hCall
            rcases hBnd with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hOpenR⟩, _⟩, hGamB⟩, hStepR⟩
            obtain ⟨hp1, hp2, hpNd⟩ := checkVpaRowsLocal_push_props V hRad
              (stepIdx + 1) row.nextState row.nextOpenCallId ws rows _ _ _ _ hRec
            refine ⟨?_, hp2, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | htail
              · refine ⟨rfl, fun x hx => ?_, by simp⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> omega
              · exact ⟨(hp1 p htail).1, (hp1 p htail).2.1, by have := (hp1 p htail).2.2; omega⟩
            · simp only [List.map_cons, List.getElem?_cons_zero, Option.getD_some, List.nodup_cons, List.mem_map]
              refine ⟨fun ⟨p, hp, hpEq⟩ => ?_, hpNd⟩
              have hGt := (hp1 p hp).2.2; omega
    | ret s =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hRet : (decide (s < V.numSorts) && decide (0 < row.openCallId) &&
          decide (row.nextState = V.model.stepRet row.state row.frameGamma s)) <;> rw [hRet] at h
        · simp at h
        · simp only [↓reduceIte] at h
          cases hRec : checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | none => rw [hRec] at h; simp at h
          | some res =>
            rcases res with ⟨qf', cf', pushes', pops'⟩
            rw [hRec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hRet
            rcases hBnd with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hOpenR⟩, hNextOpenR⟩, hGamB⟩, _⟩
            obtain ⟨hp1, hp2, hpNd⟩ := checkVpaRowsLocal_push_props V hRad
              (stepIdx + 1) row.nextState row.nextOpenCallId ws rows _ _ _ _ hRec
            refine ⟨fun p hp => ⟨(hp1 p hp).1, (hp1 p hp).2.1, by have := (hp1 p hp).2.2; omega⟩, ?_, hpNd⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htail
            · refine ⟨rfl, fun x hx => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> omega
            · exact hp2 p htail

private theorem unique_push_by_callId :
    ∀ {pushesAll : List (List Nat)} {cid p1 s1 g1 p2 s2 g2 : Nat},
      (pushesAll.map (fun p => p[0]?.getD 0)).Nodup →
      [cid, p1, s1, g1] ∈ pushesAll →
      [cid, p2, s2, g2] ∈ pushesAll →
      p1 = p2 ∧ s1 = s2 ∧ g1 = g2
  | [], _, _, _, _, _, _, _, _, h1, _ => nomatch h1
  | x :: xs, cid, p1, s1, g1, p2, s2, g2, hNd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNd
    rcases List.mem_cons.mp h1 with rfl | ht1
    · rcases List.mem_cons.mp h2 with hEq | ht2
      · simp only [List.cons.injEq, and_true] at hEq
        exact ⟨hEq.2.1.symm, hEq.2.2.1.symm, hEq.2.2.2.symm⟩
      · exfalso
        exact hNd.1 ⟨[cid, p2, s2, g2], ht2, rfl⟩
    · rcases List.mem_cons.mp h2 with rfl | ht2
      · exfalso
        exact hNd.1 ⟨[cid, p1, s1, g1], ht1, rfl⟩
      · exact unique_push_by_callId hNd.2 ht1 ht2

private theorem checkVpaRowsLocal_sound (V : FinDetVpa) (pushesAll : List (List Nat))
    (hNdId : (pushesAll.map (fun p => p[0]?.getD 0)).Nodup) :
    ∀ (stepIdx curQ curCallId : Nat) (curStack : List (Nat × Nat))
      (w : List (VAlphabet Nat Nat)) (rows : List VpaStepRow)
      (qf cf : Nat) (pushes pops : List (List Nat)),
      StackChainInv pushesAll curCallId curStack →
      checkVpaRowsLocal V stepIdx curQ curCallId w rows = some (qf, cf, pushes, pops) →
      (∀ p ∈ pushes, p ∈ pushesAll) →
      (∀ p ∈ pops, p ∈ pushesAll) →
      ∃ finalStack,
        vpaRunFrom V.model (some (curQ, curStack)) w = some (qf, finalStack) ∧
        StackChainInv pushesAll cf finalStack
  | _, curQ, curCallId, curStack, [], [], qf, cf, _, _, hInv, h, _, _ => by
    simp only [checkVpaRowsLocal] at h
    cases h
    exact ⟨curStack, rfl, hInv⟩
  | _, _, _, _, [], _ :: _, _, _, _, _, _, h, _, _ => by simp [checkVpaRowsLocal] at h
  | _, _, _, _, _ :: _, [], _, _, _, _, _, h, _, _ => by simp [checkVpaRowsLocal] at h
  | stepIdx, curQ, curCallId, curStack, sym :: ws, row :: rows, qf, cf, pushes, pops,
    hInv, h, hPushSub, hPopSub => by
    cases sym with
    | int a =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hInt : (decide (a < V.numInts) && decide (row.nextState = V.model.stepInt row.state a) &&
          decide (row.nextOpenCallId = row.openCallId)) <;> rw [hInt] at h
        · simp at h
        · simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hInt
          rcases hBnd with ⟨⟨⟨⟨⟨⟨⟨hStEq, hOpenEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          rw [hStEq] at hInt
          rw [hInt.1.2, hInt.2, hOpenEq] at h
          simpa [vpaRunFrom, vpaStepCfg] using
            checkVpaRowsLocal_sound V pushesAll hNdId (stepIdx + 1) (V.model.stepInt curQ a)
              curCallId curStack ws rows qf cf pushes pops hInv h hPushSub hPopSub
    | call s =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hCall : (decide (s < V.numSorts) && decide (row.nextState = (V.model.stepCall row.state s).1) &&
          decide (row.frameGamma = (V.model.stepCall row.state s).2) &&
          decide (row.nextOpenCallId = stepIdx + 1)) <;> rw [hCall] at h
        · simp at h
        · simp only [↓reduceIte] at h
          cases hRec : checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | none => rw [hRec] at h; simp at h
          | some res =>
            rcases res with ⟨qf', cf', pushes', pops'⟩
            rw [hRec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hCall
            rcases hBnd with ⟨⟨⟨⟨⟨⟨⟨hStEq, hOpenEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            have hNewMem : [stepIdx + 1, curCallId, s, (V.model.stepCall curQ s).2] ∈ pushesAll := by
              rw [← hOpenEq, ← hStEq, ← hCall.1.2]
              exact hPushSub _ List.mem_cons_self
            have hNewInv : StackChainInv pushesAll (stepIdx + 1)
                (((V.model.stepCall curQ s).2, s) :: curStack) :=
              .cons (by omega) hNewMem hInv
            rw [hCall.1.1.2, hStEq, hCall.2] at hRec
            simpa [vpaRunFrom, vpaStepCfg] using
              checkVpaRowsLocal_sound V pushesAll hNdId (stepIdx + 1) (V.model.stepCall curQ s).1
                (stepIdx + 1) (((V.model.stepCall curQ s).2, s) :: curStack) ws rows _ _ _ _
                hNewInv hRec (fun p hp => hPushSub p (List.mem_cons_of_mem _ hp)) hPopSub
    | ret s =>
      simp only [checkVpaRowsLocal] at h
      cases hBnd : (decide (row.state = curQ) && decide (row.openCallId = curCallId) &&
        decide (row.state < V.numStates) && decide (row.nextState < V.numStates) &&
        decide (row.openCallId < vpaStackRadix) && decide (row.nextOpenCallId < vpaStackRadix) &&
        decide (row.frameGamma < V.numGammas) && decide (stepIdx + 1 < vpaStackRadix)) <;> rw [hBnd] at h
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hRet : (decide (s < V.numSorts) && decide (0 < row.openCallId) &&
          decide (row.nextState = V.model.stepRet row.state row.frameGamma s)) <;> rw [hRet] at h
        · simp at h
        · simp only [↓reduceIte] at h
          cases hRec : checkVpaRowsLocal V (stepIdx + 1) row.nextState row.nextOpenCallId ws rows with
          | none => rw [hRec] at h; simp at h
          | some res =>
            rcases res with ⟨qf', cf', pushes', pops'⟩
            rw [hRec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hRet
            rcases hBnd with ⟨⟨⟨⟨⟨⟨⟨hStEq, hOpenEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            have hPosId : 0 < curCallId := hOpenEq ▸ hRet.1.2
            cases hInv with
            | empty => omega
            | @cons _ parentId₀ s₀ γ₀ restStack _ hOrigPush hRestInv =>
              have hPopMem : [curCallId, row.nextOpenCallId, s, row.frameGamma] ∈ pushesAll := by
                rw [← hOpenEq]
                exact hPopSub _ List.mem_cons_self
              obtain ⟨hPidEq, hsEq, hGamEq⟩ := unique_push_by_callId hNdId hPopMem hOrigPush
              subst hPidEq hsEq hGamEq
              rw [hRet.2, hStEq] at hRec
              simpa [vpaRunFrom, vpaStepCfg] using
                checkVpaRowsLocal_sound V pushesAll hNdId (stepIdx + 1)
                  (V.model.stepRet curQ row.frameGamma s) row.nextOpenCallId restStack
                  ws rows _ _ _ _ hRestInv hRec hPushSub
                  (fun p hp => hPopSub p (List.mem_cons_of_mem _ hp))
private inductive HonestStackWF (V : FinDetVpa) (stepIdx : Nat) :
    Nat → List (Nat × Nat × Nat × Nat) → List (Nat × Nat) → Prop where
  | empty : HonestStackWF V stepIdx 0 [] []
  | cons {cid pid s γ : Nat} {st : List (Nat × Nat × Nat × Nat)} {cfgSt : List (Nat × Nat)} :
      0 < cid → cid ≤ stepIdx →
      s < V.numSorts → γ < V.numGammas →
      HonestStackWF V stepIdx pid st cfgSt →
      HonestStackWF V stepIdx cid ((cid, pid, s, γ) :: st) ((γ, s) :: cfgSt)

private theorem honestStackWF_mono {V : FinDetVpa} {t₁ t₂ openId : Nat}
    {st : List (Nat × Nat × Nat × Nat)} {cfgSt : List (Nat × Nat)}
    (hle : t₁ ≤ t₂) (h : HonestStackWF V t₁ openId st cfgSt) :
    HonestStackWF V t₂ openId st cfgSt := by
  induction h with
  | empty => exact .empty
  | cons hpos hcid hs hg _ ih => exact .cons hpos (by omega) hs hg ih

private theorem buildVpaRowsAux_complete (V : FinDetVpa) (hWF : V.WF) (hRad : V.RadixSafe = true) :
    ∀ (w : List (VAlphabet Nat Nat)) (stepIdx q openId : Nat)
      (st : List (Nat × Nat × Nat × Nat)) (cfgSt : List (Nat × Nat)) (qf : Nat),
      q < V.numStates →
      0 < V.numGammas →
      stepIdx + w.length < vpaStackRadix →
      (∀ sym ∈ w, match sym with | .int a => a < V.numInts | .call s | .ret s => s < V.numSorts) →
      HonestStackWF V stepIdx openId st cfgSt →
      vpaRunFrom V.model (some (q, cfgSt)) w = some (qf, []) →
      ∃ pushes pops,
        checkVpaRowsLocal V stepIdx q openId w (buildVpaRowsAux V stepIdx q openId st w) =
          some (qf, 0, pushes, pops) ∧
        pushes.length ≤ w.length ∧
        pops.length ≤ st.length + w.length ∧
        (pushes ++ st.map (fun e => [e.1, e.2.1, e.2.2.1, e.2.2.2])).Perm pops
  | [], stepIdx, q, openId, st, cfgSt, qf, _, _, _, _, hStWF, hRun => by
    simp only [vpaRunFrom, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, hCfgEmpty⟩
    subst hCfgEmpty
    cases hStWF with
    | empty =>
      exact ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _, .nil⟩
  | sym :: ws, stepIdx, q, openId, st, cfgSt, qf, hq, hGamPos, hStepBnd, hSymBnd, hStWF, hRun => by
    have hRad' := hRad
    simp only [FinDetVpa.RadixSafe, Bool.and_eq_true, decide_eq_true_eq] at hRad'
    have hOpenR : openId < vpaStackRadix := by
      cases hStWF with
      | empty => decide
      | cons _ hcid _ _ _ => simp at hStepBnd; omega
    have hSubSym := fun x hx => hSymBnd x (List.mem_cons_of_mem sym hx)
    cases sym with
    | int a =>
      have ha : a < V.numInts := hSymBnd (.int a) List.mem_cons_self
      have hq' : V.model.stepInt q a < V.numStates := hWF.2.1 q hq a ha
      simp only [vpaRunFrom, Option.bind_some, vpaStepCfg] at hRun
      obtain ⟨pushes, pops, hRec, hPLen, hPopLen, hPerm⟩ :=
        buildVpaRowsAux_complete V hWF hRad ws (stepIdx + 1) (V.model.stepInt q a) openId st cfgSt qf
          hq' hGamPos (by simp at hStepBnd; omega) hSubSym (honestStackWF_mono (by omega) hStWF) hRun
      refine ⟨pushes, pops, ?_, by simp; omega, by simp; omega, hPerm⟩
      unfold buildVpaRowsAux checkVpaRowsLocal; dsimp only
      have hStep1 : stepIdx + 1 < vpaStackRadix := by simp at hStepBnd; omega
      simp [hq, hq', hOpenR, hGamPos, hStep1, ha, hRec]
    | call s =>
      have hs : s < V.numSorts := hSymBnd (.call s) List.mem_cons_self
      obtain ⟨hq', hγ⟩ := hWF.2.2.1 q hq s hs
      simp only [vpaRunFrom, Option.bind_some, vpaStepCfg] at hRun
      have hStep1 : stepIdx + 1 < vpaStackRadix := by simp at hStepBnd; omega
      have hNewWF : HonestStackWF V (stepIdx + 1) (stepIdx + 1)
          ((stepIdx + 1, openId, s, (V.model.stepCall q s).2) :: st)
          (((V.model.stepCall q s).2, s) :: cfgSt) :=
        .cons (by omega) (Nat.le_refl _) hs hγ (honestStackWF_mono (by omega) hStWF)
      obtain ⟨pushes, pops, hRec, hPLen, hPopLen, hPerm⟩ :=
        buildVpaRowsAux_complete V hWF hRad ws (stepIdx + 1) (V.model.stepCall q s).1 (stepIdx + 1)
          ((stepIdx + 1, openId, s, (V.model.stepCall q s).2) :: st)
          (((V.model.stepCall q s).2, s) :: cfgSt) qf
          hq' hGamPos (by simp at hStepBnd; omega) hSubSym hNewWF hRun
      have hPerm' : (([stepIdx + 1, openId, s, (V.model.stepCall q s).2] :: pushes) ++
          st.map (fun e => [e.1, e.2.1, e.2.2.1, e.2.2.2])).Perm pops := by
        simp only [List.cons_append]
        exact List.perm_middle.symm.trans hPerm
      refine ⟨[stepIdx + 1, openId, s, (V.model.stepCall q s).2] :: pushes, pops, ?_,
        by simp; omega, by simp at hPopLen ⊢; omega, hPerm'⟩
      unfold buildVpaRowsAux checkVpaRowsLocal; dsimp only
      simp [hq, hq', hOpenR, hStep1, hγ, hs, hRec]
    | ret s =>
      have hs : s < V.numSorts := hSymBnd (.ret s) List.mem_cons_self
      have hNone : ∀ u, vpaRunFrom V.model none u = none := by
        intro u; induction u <;> simp_all [vpaRunFrom]
      cases hStWF with
      | empty =>
        simp only [vpaRunFrom, Option.bind_some, vpaStepCfg] at hRun
        rw [hNone] at hRun; cases hRun
      | @cons _ pid s₀ γ₀ restSt restCfg hCidPos hCidLe _ hγ₀Lt hRestWF =>
        simp only [vpaRunFrom, Option.bind_some, vpaStepCfg] at hRun
        cases hsDec : decide (s₀ = s) <;> rw [hsDec] at hRun
        · simp only [Bool.false_eq_true, ↓reduceIte] at hRun
          rw [hNone] at hRun; cases hRun
        · simp only [↓reduceIte] at hRun
          have hsEq : s₀ = s := of_decide_eq_true hsDec
          subst hsEq
          have hq' : V.model.stepRet q γ₀ s₀ < V.numStates := hWF.2.2.2 q hq γ₀ hγ₀Lt s₀ hs
          have hPidR : pid < vpaStackRadix := by
            cases hRestWF with
            | empty => decide
            | cons _ hpLe _ _ _ => simp at hStepBnd; omega
          obtain ⟨pushes, pops, hRec, hPLen, hPopLen, hPerm⟩ :=
            buildVpaRowsAux_complete V hWF hRad ws (stepIdx + 1) (V.model.stepRet q γ₀ s₀) pid
              restSt restCfg qf hq' hGamPos (by simp at hStepBnd; omega) hSubSym
              (honestStackWF_mono (by omega) hRestWF) hRun
          have hPerm' : (pushes ++ ([openId, pid, s₀, γ₀] :: restSt.map (fun e => [e.1, e.2.1, e.2.2.1, e.2.2.2]))).Perm
              ([openId, pid, s₀, γ₀] :: pops) :=
            List.perm_middle.trans (hPerm.cons [openId, pid, s₀, γ₀])
          refine ⟨pushes, [openId, pid, s₀, γ₀] :: pops, ?_, by simp; omega, by simp at hPopLen ⊢; omega, hPerm'⟩
          unfold buildVpaRowsAux checkVpaRowsLocal; dsimp only
          have hStep1 : stepIdx + 1 < vpaStackRadix := by simp at hStepBnd; omega
          simp [hq, hq', hOpenR, hPidR, hγ₀Lt, hStep1, hs, hCidPos, hRec]

/-- **Alur–Madhusudan `DetVpa` $\leftrightarrow$ Call-Epoch `LinMem` PIOP Soundness & Completeness (`vpaPiop_sound_complete`)**. -/
theorem vpaPiop_sound_complete (V : FinDetVpa) (hWF : V.WF) (hRad : V.RadixSafe = true)
    (hGamPos : 0 < V.numGammas)
    (w : List (VAlphabet Nat Nat))
    (hWLen : w.length < vpaStackRadix)
    (hWSym : ∀ sym ∈ w, match sym with | .int a => a < V.numInts | .call s | .ret s => s < V.numSorts)
    (challenges : List Fp61) (hChNd : challenges.Nodup)
    (hChLen : w.length < challenges.length) :
    (∀ rows, verifyVpaPiop V w rows challenges = true → vpaAccepts V.model w = true) ∧
    (vpaAccepts V.model w = true → verifyVpaPiop V w (proveVpaPiop V w) challenges = true) := by
  refine ⟨?_, ?_⟩
  · intro rows hVer
    unfold verifyVpaPiop at hVer
    cases hLoc : checkVpaRowsLocal V 0 V.model.init 0 w rows with
    | none => rw [hLoc] at hVer; simp at hVer
    | some res =>
      rcases res with ⟨qf, finalCallId, pushes, pops⟩
      rw [hLoc] at hVer
      dsimp only at hVer
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hVer
      rcases hVer with ⟨_, ⟨⟨⟨hCf0, hAccQf⟩, hMaxCh⟩, hPolyEq⟩⟩
      obtain ⟨hPushBnd, hPopBnd, hNdId⟩ := checkVpaRowsLocal_push_props V hRad 0 V.model.init 0 w rows
        qf finalCallId pushes pops hLoc
      let pPushes := pushes.map (packTupleFp61 vpaStackRadix)
      let pPops := pops.map (packTupleFp61 vpaStackRadix)
      have hPermPacked : ([] ++ pPushes).Perm (pPops ++ []) :=
        linMemBus_sound [] pPushes pPops [] challenges hChNd
          (by simpa [pPushes, pPops] using hMaxCh)
          (fun γ hγ => by simpa using hPolyEq γ hγ)
      simp only [List.nil_append, List.append_nil] at hPermPacked
      have hPopSub : ∀ p ∈ pops, p ∈ pushes := by
        intro p hp
        have hMemP : packTupleFp61 vpaStackRadix p ∈ pPushes :=
          hPermPacked.symm.subset (List.mem_map_of_mem hp)
        rcases List.mem_map.mp hMemP with ⟨q, hq, hEq⟩
        have hpEq := packTupleFp61_injective (arity := 4) (by decide : 0 < vpaStackRadix)
          (by decide : vpaStackRadix ^ 4 ≤ p61)
          (hPushBnd q hq).1 (hPopBnd p hp).1 (hPushBnd q hq).2.1 (hPopBnd p hp).2 hEq
        exact hpEq ▸ hq
      obtain ⟨finalStack, hRun, hChain⟩ := checkVpaRowsLocal_sound V pushes hNdId
        0 V.model.init 0 [] w rows qf finalCallId pushes pops .empty hLoc (fun _ h => h) hPopSub
      cases hChain with
      | empty =>
        unfold vpaAccepts runDetVpa
        rw [hRun]
        exact hAccQf
      | cons hCidPos _ _ =>
        omega
  · intro hAcc
    rcases vpaAccepts_cases V.model w with ⟨_, hF⟩ | ⟨qf, hRun, _, hAccEq⟩
    · rw [hAcc] at hF; cases hF
    · rw [hAcc] at hAccEq
      obtain ⟨pushes, pops, hLoc, hPLen, hPopLen, hPerm⟩ :=
        buildVpaRowsAux_complete V hWF hRad w 0 V.model.init 0 [] [] qf
          hWF.1 hGamPos (by simpa using hWLen) hWSym .empty hRun
      simp only [List.map_nil, List.append_nil] at hPerm
      have hPermP : (pushes.map (packTupleFp61 vpaStackRadix)).Perm
          (pops.map (packTupleFp61 vpaStackRadix)) := hPerm.map _
      unfold verifyVpaPiop proveVpaPiop
      rw [hLoc]
      dsimp only
      have hAllCh : challenges.all (fun γ => decide
          ((charPoly (pushes.map (packTupleFp61 vpaStackRadix))).eval γ =
           (charPoly (pops.map (packTupleFp61 vpaStackRadix))).eval γ)) = true := by
        rw [List.all_eq_true]; intro γ _
        exact decide_eq_true (charPoly_perm hPermP ▸ rfl)
      have hMax : max pushes.length pops.length < challenges.length := by
        simp only [List.length_nil, Nat.zero_add] at hPopLen
        omega
      simp [hRad, hAccEq.symm, hMax, hAllCh]

/-! ### Seam 3 `theorem`: Sibling-Call Stack Frame Swap Exploit & Rejection -/

/-- Test VPA for `[a][b]` (`[.call 0, .ret 0, .call 0, .ret 0]` with state-dependent pushed `γ`):
    - Starts at `q = 0`.
    - Call in `q = 0` pushes `γ = 0` and enters `q = 1`.
    - Return in `q = 1`: if popped `γ == 1` (WRONG—that belongs to the second sibling call!), enters `q = 2`;
      if popped `γ == 0` (the true frame!), enters trap `q = 3`!
    - Call in `q = 2` pushes `γ = 1` and enters `q = 4`.
    - Return in `q = 4`: if popped `γ == 0` (swapped from first call!), enters accepting `q = 5`; else `q = 3`!
    True VPA run on `[call 0, ret 0, call 0, ret 0]` goes `0 ->(push 0) 1 ->(pop 0) 3` and REJECTS! -/
def siblingSwapTargetVpa : FinDetVpa where
  numStates := 6
  numSorts := 1
  numInts := 1
  numGammas := 2
  model := {
    init := 0
    acc := (· == 5)
    stepInt := fun q _ => q
    stepCall := fun q _ =>
      if q == 0 then (1, 0)
      else if q == 2 then (4, 1)
      else (3, 0)
    stepRet := fun q γ _ =>
      if q == 1 && γ == 1 then 2
      else if q == 4 && γ == 0 then 5
      else 3
  }

def siblingWord : List (VAlphabet Nat Nat) :=
  [.call 0, .ret 0, .call 0, .ret 0]

/-- Naive depth-only `(depth, sort, gamma)` multiset stack checker (Seam 3 vulnerability!):
    Pushes `[depth + 1, s, γ]` and pops `[depth, s, γ]` without a unique `callStepId`! -/
def naiveDepthOnlyVpaCheck (V : FinDetVpa) :
    Nat → Nat → List (VAlphabet Nat Nat) → List (Nat × Nat × Nat) →
    Option (Nat × Nat × List (List Nat) × List (List Nat))
  | q, depth, [], [] => some (q, depth, [], [])
  | q, depth, .call s :: ws, (q', d', γ) :: rest =>
    let (qc, γc) := V.model.stepCall q s
    if decide (q' = qc) && decide (γ = γc) && decide (d' = depth + 1) then
      match naiveDepthOnlyVpaCheck V q' d' ws rest with
      | some (qf, df, ps, pps) => some (qf, df, [depth + 1, s, γ] :: ps, pps)
      | none => none
    else none
  | q, depth, .ret s :: ws, (q', d', γ) :: rest =>
    if decide (0 < depth) && decide (d' = depth - 1) && decide (q' = V.model.stepRet q γ s) then
      match naiveDepthOnlyVpaCheck V q' d' ws rest with
      | some (qf, df, ps, pps) => some (qf, df, ps, [depth, s, γ] :: pps)
      | none => none
    else none
  | _, _, _, _ => none

def naiveDepthOnlyAccepts (V : FinDetVpa) (w : List (VAlphabet Nat Nat))
    (trace : List (Nat × Nat × Nat)) (γChal : Fp61) : Bool :=
  match naiveDepthOnlyVpaCheck V V.model.init 0 w trace with
  | none => false
  | some (qf, df, pushes, pops) =>
    decide (df = 0) && V.model.acc qf &&
    decide ((charPoly (pushes.map (packTupleFp61 1024))).eval γChal =
            (charPoly (pops.map (packTupleFp61 1024))).eval γChal)

/-- `theorem` Seam 3 Exploit (`falsifier_vpa_naive_depth_multiset_swaps_siblings`):
    `siblingSwapTargetVpa` REJECTS `siblingWord`, yet the naive depth-only `(depth, sort, gamma)`
    `LinMem` multiset balance **ACCEPTS** the sibling-swapped trace at EVERY challenge $\gamma$! -/
theorem falsifier_vpa_naive_depth_multiset_swaps_siblings :
    let swappedDepthTrace : List (Nat × Nat × Nat) :=
      [(1, 1, 0), (2, 0, 1), (4, 1, 1), (5, 0, 0)]
    vpaAccepts siblingSwapTargetVpa.model siblingWord = false ∧
    naiveDepthOnlyAccepts siblingSwapTargetVpa siblingWord swappedDepthTrace (Fp61.ofNat 37) = true := by
  decide

/-- `theorem` Seam 3 Defense (`falsifier_vpa_sibling_frame_swap_rejected`):
    Our call-epoch-tagged `verifyVpaPiop` **REJECTS** BOTH the planted sibling-swapped trace AND
    every possible `VpaStepRow` trace on `siblingWord`! -/
theorem falsifier_vpa_sibling_frame_swap_rejected (anyRows : List VpaStepRow) :
    let chs : List Fp61 := (List.range 10).map (fun i => Fp61.ofNat (i + 200))
    let plantedSwapRows : List VpaStepRow := [
      ⟨0, 0, 1, 1, 0⟩,
      ⟨1, 1, 2, 0, 1⟩,
      ⟨2, 0, 4, 3, 1⟩,
      ⟨4, 3, 5, 0, 0⟩
    ]
    verifyVpaPiop siblingSwapTargetVpa siblingWord plantedSwapRows chs = false ∧
    verifyVpaPiop siblingSwapTargetVpa siblingWord anyRows chs = false := by
  have hWF : siblingSwapTargetVpa.WF := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro q hq a ha
      dsimp [siblingSwapTargetVpa] at hq ha
      match q, a with
      | 0, 0 | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 => decide
      | q + 6, _ => omega
      | _, a + 1 => omega
    · intro q hq s hs
      dsimp [siblingSwapTargetVpa] at hq hs
      match q, s with
      | 0, 0 | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 => decide
      | q + 6, _ => omega
      | _, s + 1 => omega
    · intro q hq g hg s hs
      dsimp [siblingSwapTargetVpa] at hq hg hs
      match q, g, s with
      | 0, 0, 0 | 0, 1, 0 | 1, 0, 0 | 1, 1, 0 | 2, 0, 0 | 2, 1, 0
      | 3, 0, 0 | 3, 1, 0 | 4, 0, 0 | 4, 1, 0 | 5, 0, 0 | 5, 1, 0 => decide
      | q + 6, _, _ => omega
      | _, g + 2, _ => omega
      | _, _, s + 1 => omega
  have hWSym : ∀ sym ∈ siblingWord,
      match sym with | .int a => a < siblingSwapTargetVpa.numInts | .call s | .ret s => s < siblingSwapTargetVpa.numSorts := by
    intro sym hsym
    simp only [siblingWord, List.mem_cons, List.not_mem_nil, or_false] at hsym
    rcases hsym with rfl | rfl | rfl | rfl <;> decide
  have hChs : ((List.range 10).map (fun i => Fp61.ofNat (i + 200))).Nodup := by decide
  have hSound := (vpaPiop_sound_complete siblingSwapTargetVpa hWF (by decide) (by decide)
    siblingWord (by decide) hWSym _ hChs (by decide)).1
  have hRejTrue : vpaAccepts siblingSwapTargetVpa.model siblingWord = false := by decide
  have hAllRej : ∀ r, verifyVpaPiop siblingSwapTargetVpa siblingWord r
      ((List.range 10).map (fun i => Fp61.ofNat (i + 200))) = false := by
    intro r
    cases hv : verifyVpaPiop siblingSwapTargetVpa siblingWord r _
    · rfl
    · exfalso; have hs := hSound r hv; rw [hRejTrue] at hs; cases hs
  exact ⟨hAllRej _, hAllRej anyRows⟩

/-- Seam 3 `theorem` (`falsifier_vpa_sibling_swap`):
    Naive depth-only `(depth, sort, gamma)` multiset stack checking allows swapping frames across
    sibling calls (`[a][b]`), whereas call-epoch-tagged `verifyVpaPiop` rejects every trace. -/
theorem falsifier_vpa_sibling_swap (anyRows : List VpaStepRow) :
    let chs : List Fp61 := (List.range 10).map (fun i => Fp61.ofNat (i + 200))
    let swappedDepthTrace : List (Nat × Nat × Nat) :=
      [(1, 1, 0), (2, 0, 1), (4, 1, 1), (5, 0, 0)]
    vpaAccepts siblingSwapTargetVpa.model siblingWord = false ∧
    naiveDepthOnlyAccepts siblingSwapTargetVpa siblingWord swappedDepthTrace (Fp61.ofNat 37) = true ∧
    verifyVpaPiop siblingSwapTargetVpa siblingWord anyRows chs = false :=
  ⟨falsifier_vpa_naive_depth_multiset_swaps_siblings.1,
   falsifier_vpa_naive_depth_multiset_swaps_siblings.2,
   (falsifier_vpa_sibling_frame_swap_rejected anyRows).2⟩

/-! ## 3. Ordered Bottom-Up Hedge `TreeAut` (`checkRun_sound` AND `annotate_complete` + `compileTreeAutToPiop`) -/

/-- Canonical projected Det-CBOR / JSON tree value model (`JVal`) with choice-free `DecidableEq`. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : List UInt8)
  | arr (xs : List JVal)
  | obj (kvs : List (List UInt8 × JVal))
  deriving Repr, Inhabited

namespace JVal

mutual
def beq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => beqList xs ys
  | .obj a, .obj b => beqKVs a b
  | _, _ => false
def beqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false
def beqKVs : List (List UInt8 × JVal) → List (List UInt8 × JVal) → Bool
  | [], [] => true
  | (k, x) :: xs, (k', y) :: ys => k == k' && beq x y && beqKVs xs ys
  | _, _ => false
end

mutual
theorem beq_iff : ∀ a b : JVal, beq a b = true ↔ a = b
  | .null, b => by cases b <;> simp [beq]
  | .bool x, b => by cases b <;> simp [beq]
  | .int x, b => by cases b <;> simp [beq]
  | .str x, b => by cases b <;> simp [beq]
  | .arr xs, b => by cases b <;> simp [beq, beqList_iff xs]
  | .obj kvs, b => by cases b <;> simp [beq, beqKVs_iff kvs]
theorem beqList_iff : ∀ xs ys : List JVal, beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [beqList]
  | x :: xs, ys => by cases ys <;> simp [beqList, beq_iff x, beqList_iff xs]
theorem beqKVs_iff : ∀ a b : List (List UInt8 × JVal), beqKVs a b = true ↔ a = b
  | [], b => by cases b <;> simp [beqKVs]
  | (k, x) :: xs, b => by
    cases b with
    | nil => simp [beqKVs]
    | cons p ys => obtain ⟨k', y⟩ := p; simp [beqKVs, beq_iff x, beqKVs_iff xs, and_assoc]
end

instance : DecidableEq JVal := fun a b => decidable_of_iff _ (beq_iff a b)

end JVal

inductive TreeKind where
  | arr
  | obj
  deriving DecidableEq, Repr

/-- Deterministic bottom-up ordered hedge automaton over `JVal`. -/
structure TreeAut (Q H : Type) where
  leaf : JVal → Option Q
  hstart : TreeKind → H
  hstep : H → Option (List UInt8) → Q → Option H
  hfinal : TreeKind → H → Option Q

inductive TreeRun (Q : Type) where
  | leaf (q : Q)
  | node (q : Q) (kids : List (TreeRun Q))
  deriving Repr

def TreeRun.label {Q : Type} : TreeRun Q → Q
  | .leaf q => q
  | .node q _ => q

namespace TreeAut

section EvalAndCheck
variable {Q H : Type} (A : TreeAut Q H)

mutual
def eval : JVal → Option Q
  | .arr xs => (evalArr xs (A.hstart .arr)).bind (A.hfinal .arr)
  | .obj kvs => (evalObj kvs (A.hstart .obj)).bind (A.hfinal .obj)
  | v => A.leaf v
def evalArr : List JVal → H → Option H
  | [], h => some h
  | x :: xs, h =>
    match eval x with
    | none => none
    | some q =>
      match A.hstep h none q with
      | none => none
      | some h' => evalArr xs h'
def evalObj : List (List UInt8 × JVal) → H → Option H
  | [], h => some h
  | (k, x) :: xs, h =>
    match eval x with
    | none => none
    | some q =>
      match A.hstep h (some k) q with
      | none => none
      | some h' => evalObj xs h'
end

def hrunArr : List (TreeRun Q) → H → Option H
  | [], h => some h
  | r :: rs, h =>
    match A.hstep h none r.label with
    | none => none
    | some h' => hrunArr rs h'

def hrunObj : List (List UInt8) → List (TreeRun Q) → H → Option H
  | [], [], h => some h
  | k :: ks, r :: rs, h =>
    match A.hstep h (some k) r.label with
    | none => none
    | some h' => hrunObj ks rs h'
  | _, _, _ => none

mutual
/-- Node-local run checker returning `some q` iff `r` is locally valid with root label `q`! -/
def checkRun [DecidableEq Q] : JVal → TreeRun Q → Option Q
  | .arr xs, .node q rs =>
    if decide (xs.length = rs.length) &&
       ((hrunArr A rs (A.hstart .arr)).bind (A.hfinal .arr) == some q) &&
       checkRuns xs rs then some q
    else none
  | .obj kvs, .node q rs =>
    if decide (kvs.length = rs.length) &&
       ((hrunObj A (kvs.map Prod.fst) rs (A.hstart .obj)).bind (A.hfinal .obj) == some q) &&
       checkRunsKV kvs rs then some q
    else none
  | .arr _, .leaf _ => none
  | .obj _, .leaf _ => none
  | v, .leaf q => if A.leaf v == some q then some q else none
  | _, .node _ _ => none
def checkRuns [DecidableEq Q] : List JVal → List (TreeRun Q) → Bool
  | [], [] => true
  | x :: xs, r :: rs => (checkRun x r).isSome && checkRuns xs rs
  | _, _ => false
def checkRunsKV [DecidableEq Q] : List (List UInt8 × JVal) → List (TreeRun Q) → Bool
  | [], [] => true
  | (_, x) :: xs, r :: rs => (checkRun x r).isSome && checkRunsKV xs rs
  | _, _ => false
end

private theorem hrunArr_eq : ∀ (xs : List JVal) (rs : List (TreeRun Q)) (h : H),
    (∀ (i : Nat) (x : JVal) (r : TreeRun Q), xs[i]? = some x → rs[i]? = some r → eval A x = some r.label) →
    xs.length = rs.length → evalArr A xs h = hrunArr A rs h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | x :: xs, r :: rs, h, hp, hl => by
    have e := hp 0 x r rfl rfl
    simp only [evalArr, hrunArr, e]
    split
    · rfl
    · exact hrunArr_eq xs rs _ (fun i x' r' h1 h2 => hp (i + 1) x' r' h1 h2) (Nat.succ.inj hl)

private theorem hrunObj_eq : ∀ (xs : List (List UInt8 × JVal)) (rs : List (TreeRun Q)) (h : H),
    (∀ (i : Nat) (x : List UInt8 × JVal) (r : TreeRun Q),
      xs[i]? = some x → rs[i]? = some r → eval A x.2 = some r.label) →
    xs.length = rs.length → evalObj A xs h = hrunObj A (xs.map Prod.fst) rs h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | (k, x) :: xs, r :: rs, h, hp, hl => by
    have e := hp 0 (k, x) r rfl rfl
    simp only [evalObj, List.map_cons, hrunObj, e]
    split
    · rfl
    · exact hrunObj_eq xs rs _ (fun i x' r' h1 h2 => hp (i + 1) x' r' h1 h2) (Nat.succ.inj hl)

mutual
theorem checkRun_sound_aux [DecidableEq Q] :
    ∀ (t : JVal) (r : TreeRun Q) (q : Q),
      checkRun A t r = some q → eval A t = some q ∧ r.label = q
  | .arr xs, .node qr rs, q, h => by
    simp only [checkRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨?_, rfl⟩
      simp only [eval]
      rw [hrunArr_eq A xs rs _ (checkRuns_sound_aux xs rs hc.2) hc.1.1, hc.1.2]
    · simp at h
  | .obj kvs, .node qr rs, q, h => by
    simp only [checkRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨?_, rfl⟩
      simp only [eval]
      rw [hrunObj_eq A kvs rs _ (checkRunsKV_sound_aux kvs rs hc.2) hc.1.1, hc.1.2]
    · simp at h
  | .arr _, .leaf _, _, h => by simp [checkRun] at h
  | .obj _, .leaf _, _, h => by simp [checkRun] at h
  | .null, .leaf qr, q, h | .bool _, .leaf qr, q, h | .int _, .leaf qr, q, h | .str _, .leaf qr, q, h => by
    simp only [checkRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [beq_iff_eq] at hc
      exact ⟨hc, rfl⟩
    · simp at h
  | .null, .node _ _, _, h | .bool _, .node _ _, _, h | .int _, .node _ _, _, h | .str _, .node _ _, _, h => by
    simp [checkRun] at h
theorem checkRuns_sound_aux [DecidableEq Q] :
    ∀ (xs : List JVal) (rs : List (TreeRun Q)), checkRuns A xs rs = true →
      ∀ (i : Nat) (x : JVal) (r : TreeRun Q), xs[i]? = some x → rs[i]? = some r → eval A x = some r.label
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | x :: _, r :: _, h, 0, x', r', h1, h2 => by
    simp only [checkRuns, Bool.and_eq_true, Option.isSome_iff_exists] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2
    obtain ⟨q, hq⟩ := h.1
    obtain ⟨hev, hlbl⟩ := checkRun_sound_aux x r q hq
    rwa [hlbl]
  | _ :: xs, _ :: rs, h, i + 1, x', r', h1, h2 => by
    simp only [checkRuns, Bool.and_eq_true] at h
    exact checkRuns_sound_aux xs rs h.2 i x' r' h1 h2
  | [], _ :: _, h, _, _, _, _, _ => by simp [checkRuns] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [checkRuns] at h
theorem checkRunsKV_sound_aux [DecidableEq Q] :
    ∀ (xs : List (List UInt8 × JVal)) (rs : List (TreeRun Q)), checkRunsKV A xs rs = true →
      ∀ (i : Nat) (x : List UInt8 × JVal) (r : TreeRun Q),
        xs[i]? = some x → rs[i]? = some r → eval A x.2 = some r.label
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | (_, x) :: _, r :: _, h, 0, x', r', h1, h2 => by
    simp only [checkRunsKV, Bool.and_eq_true, Option.isSome_iff_exists] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2
    obtain ⟨q, hq⟩ := h.1
    obtain ⟨hev, hlbl⟩ := checkRun_sound_aux x r q hq
    rwa [hlbl]
  | _ :: xs, _ :: rs, h, i + 1, x', r', h1, h2 => by
    simp only [checkRunsKV, Bool.and_eq_true] at h
    exact checkRunsKV_sound_aux xs rs h.2 i x' r' h1 h2
  | [], _ :: _, h, _, _, _, _, _ => by simp [checkRunsKV] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [checkRunsKV] at h
end

/-- **`TreeAut` Soundness (`checkRun_sound`)**. -/
theorem checkRun_sound [DecidableEq Q] {t : JVal} {r : TreeRun Q} {q : Q}
    (h : checkRun A t r = some q) : eval A t = some q :=
  (checkRun_sound_aux A t r q h).1

/-! ### Honest Run Annotator & Missing Completeness Closure (`annotate_complete`) -/

mutual
def annotate [Inhabited Q] : JVal → TreeRun Q
  | .arr xs => .node ((eval A (.arr xs)).getD default) (annotateList xs)
  | .obj kvs => .node ((eval A (.obj kvs)).getD default) (annotateKVs kvs)
  | v => .leaf ((eval A v).getD default)
def annotateList [Inhabited Q] : List JVal → List (TreeRun Q)
  | [] => []
  | x :: xs => annotate x :: annotateList xs
def annotateKVs [Inhabited Q] : List (List UInt8 × JVal) → List (TreeRun Q)
  | [] => []
  | (_, x) :: xs => annotate x :: annotateKVs xs
end

private theorem annotate_label_of_eval [Inhabited Q] (t : JVal) {q : Q}
    (h : eval A t = some q) : (annotate A t).label = q := by
  cases t <;> simp [annotate, TreeRun.label, h]

private theorem annotateList_len [Inhabited Q] :
    ∀ xs : List JVal, (annotateList A xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [annotateList, annotateList_len xs]

private theorem annotateKVs_len [Inhabited Q] :
    ∀ kvs : List (List UInt8 × JVal), (annotateKVs A kvs).length = kvs.length
  | [] => rfl
  | _ :: kvs => by simp [annotateKVs, annotateKVs_len kvs]

mutual
/-- **`TreeAut` Completeness (`annotate_complete`)**: every accepted tree has an honest run witness. -/
theorem annotate_complete [DecidableEq Q] [Inhabited Q] :
    ∀ (t : JVal) (q : Q), eval A t = some q → checkRun A t (annotate A t) = some q
  | .arr xs, q, h => by
    simp only [eval, Option.bind_eq_some_iff] at h
    rcases h with ⟨hfin, hArr, hFinal⟩
    obtain ⟨hHrun, hKids⟩ := annotateList_complete xs (A.hstart .arr) hfin hArr
    have hEvalEq : eval A (.arr xs) = some q := by
      simp [eval, hArr, hFinal]
    simp [annotate, hEvalEq, checkRun, annotateList_len, hHrun, hFinal, hKids]
  | .obj kvs, q, h => by
    simp only [eval, Option.bind_eq_some_iff] at h
    rcases h with ⟨hfin, hObj, hFinal⟩
    obtain ⟨hHrun, hKids⟩ := annotateKVs_complete kvs (A.hstart .obj) hfin hObj
    have hEvalEq : eval A (.obj kvs) = some q := by
      simp [eval, hObj, hFinal]
    simp [annotate, hEvalEq, checkRun, annotateKVs_len, hHrun, hFinal, hKids]
  | .null, q, h | .bool _, q, h | .int _, q, h | .str _, q, h => by
    simp only [eval] at h
    simp [annotate, eval, checkRun, h]
theorem annotateList_complete [DecidableEq Q] [Inhabited Q] :
    ∀ (xs : List JVal) (h hfin : H),
      evalArr A xs h = some hfin →
      hrunArr A (annotateList A xs) h = some hfin ∧ checkRuns A xs (annotateList A xs) = true
  | [], h, hfin, hev => by
    simp only [evalArr, Option.some.injEq] at hev; subst hev
    exact ⟨rfl, rfl⟩
  | x :: xs, h, hfin, hev => by
    simp only [evalArr] at hev
    cases hx : eval A x <;> rw [hx] at hev <;> dsimp only at hev
    · simp at hev
    · rename_i qx
      cases hst : A.hstep h none qx <;> rw [hst] at hev <;> dsimp only at hev
      · simp at hev
      · rename_i h'
        have ihX := annotate_complete x qx hx
        have hLbl := annotate_label_of_eval A x hx
        obtain ⟨ihHrun, ihKids⟩ := annotateList_complete xs h' hfin hev
        refine ⟨?_, ?_⟩
        · simp [annotateList, hrunArr, hLbl, hst, ihHrun]
        · simp [annotateList, checkRuns, ihX, ihKids]
theorem annotateKVs_complete [DecidableEq Q] [Inhabited Q] :
    ∀ (kvs : List (List UInt8 × JVal)) (h hfin : H),
      evalObj A kvs h = some hfin →
      hrunObj A (kvs.map Prod.fst) (annotateKVs A kvs) h = some hfin ∧
      checkRunsKV A kvs (annotateKVs A kvs) = true
  | [], h, hfin, hev => by
    simp only [evalObj, Option.some.injEq] at hev; subst hev
    exact ⟨rfl, rfl⟩
  | (k, x) :: kvs, h, hfin, hev => by
    simp only [evalObj] at hev
    cases hx : eval A x <;> rw [hx] at hev <;> dsimp only at hev
    · simp at hev
    · rename_i qx
      cases hst : A.hstep h (some k) qx <;> rw [hst] at hev <;> dsimp only at hev
      · simp at hev
      · rename_i h'
        have ihX := annotate_complete x qx hx
        have hLbl := annotate_label_of_eval A x hx
        obtain ⟨ihHrun, ihKids⟩ := annotateKVs_complete kvs h' hfin hev
        refine ⟨?_, ?_⟩
        · simp [annotateKVs, hrunObj, hLbl, hst, ihHrun]
        · simp [annotateKVs, checkRunsKV, ihX, ihKids]
end

end EvalAndCheck
end TreeAut

/-- `theorem` (`TreeAut`): Forging the root label of a `TreeRun` is rejected by `checkRun`! -/
theorem falsifier_treeAut_forged_label_rejected :
    let aut : TreeAut Nat Nat := {
      leaf := fun | .null => some 0 | _ => some 1
      hstart := fun _ => 0
      hstep := fun h _ q => some (h + q)
      hfinal := fun _ h => some h
    }
    let tree : JVal := .arr [.null, .bool true]
    TreeAut.eval aut tree = some 1 ∧
    TreeAut.checkRun aut tree (TreeAut.annotate aut tree) = some 1 ∧
    TreeAut.checkRun aut tree (.node 99 [.leaf 0, .leaf 1]) = none := by
  decide

/-- Finite numeric `TreeAut` for `Law #1` `PiopDescriptor` emission (`compileTreeAutToPiop`). -/
structure FinTreeAut where
  numQ : Nat
  numH : Nat
  numKeys : Nat
  hstepTbl : List (List Nat)   -- `[kindBit, h, keyCode, childQ, nextH]`
  hfinalTbl : List (List Nat)  -- `[kindBit, hEnd, parentQ]`
  leafTbl : List (List Nat)    -- `[scalarCode, leafQ]`

def compileTreeAutToPiop (T : FinTreeAut) : PiopDescriptor :=
  {
    schemaVersion := 1
    name := "hedge_tree_aut_shape_b"
    primeModulus := p61
    extensionDegree := 5
    sorts := [
      { sortId := 0, name := "tree_child_edges", width := 5 },
      { sortId := 1, name := "tree_container_nodes", width := 3 },
      { sortId := 2, name := "tree_scalar_leaves", width := 2 }
    ]
    staticTables := [
      { tableId := 0, name := "tree_hstep_table", arity := 5, multMode := "prover_supplied_mult", rows := T.hstepTbl },
      { tableId := 1, name := "tree_hfinal_table", arity := 3, multMode := "prover_supplied_mult", rows := T.hfinalTbl },
      { tableId := 2, name := "tree_leaf_table", arity := 2, multMode := "prover_supplied_mult", rows := T.leafTbl }
    ]
    constraints := [
      .LookupPull "tree_hstep_lookup" 0 0 (.const 1)
        [.col 0 0 0, .col 0 1 0, .col 0 2 0, .col 0 3 0, .col 0 4 0],
      .LookupPull "tree_hfinal_lookup" 1 1 (.const 1)
        [.col 1 0 0, .col 1 1 0, .col 1 2 0],
      .LookupPull "tree_leaf_lookup" 2 2 (.const 1)
        [.col 2 0 0, .col 2 1 0]
    ]
  }

/-! ## 4. Compositional Algebra: Synchronous Product ($A_1 \otimes A_2$) & Transducer Cascade ($T_1 \rhd A_2$) -/

/-- **Synchronous Product ($A_1 \otimes A_2$) over Shared Input Stream (`Law L4`, Additive Width)**:
    Pays `witnessWidth(A₁) + witnessWidth(A₂)` state columns rather than `|Q₁| · |Q₂|` product table! -/
def compileProdDfaToPiop (A₁ A₂ : FinDfa) : CompiledAutomatonPiop :=
  let c₁ := compileDfaToPiop A₁
  let c₂ := compileDfaToPiop A₂
  {
    witnessWidth := c₁.witnessWidth + c₂.witnessWidth
    descriptor := {
      schemaVersion := 1
      name := "dfa_sync_product_additive_width"
      primeModulus := p61
      extensionDegree := 5
      sorts := [
        { sortId := 0, name := "shared_input_stream", width := 1 },
        { sortId := 1, name := "prod_witness_columns", width := c₁.witnessWidth + c₂.witnessWidth }
      ]
      staticTables := [
        { tableId := 0, name := "dfa1_transitions", arity := 3, multMode := "prover_supplied_mult", rows := dfaTransitionRows A₁ },
        { tableId := 1, name := "dfa2_transitions", arity := 3, multMode := "prover_supplied_mult", rows := dfaTransitionRows A₂ }
      ]
      constraints := [
        .PolyGate "dfa1_init_pin" 1 (some 0) (.sub (.col 1 0 0) (.const A₁.init)),
        .PolyGate "dfa2_init_pin" 1 (some 0) (.sub (.col 1 1 0) (.const A₂.init)),
        .LookupPull "dfa1_shared_input_step" 1 0 (.const 1) [.col 1 0 0, .col 0 0 0, .col 1 0 1],
        .LookupPull "dfa2_shared_input_step" 1 1 (.const 1) [.col 1 1 0, .col 0 0 0, .col 1 1 1]
      ]
    }
  }

/-- **Additive Trace Width Theorem (`prodPiop_additive_width`)**:
    `width(A₁ ⊗ A₂) = width(A₁) + width(A₂)`. -/
theorem prodPiop_additive_width (A₁ A₂ : FinDfa) :
    (compileProdDfaToPiop A₁ A₂).witnessWidth =
      (compileDfaToPiop A₁).witnessWidth + (compileDfaToPiop A₂).witnessWidth :=
  rfl

structure ProdDfaPiopProof where
  proof1 : DfaPiopProof
  proof2 : DfaPiopProof
  deriving DecidableEq, Repr

def verifyProdDfaPiop (A₁ A₂ : FinDfa) (w : List Nat)
    (proof : ProdDfaPiopProof) (challenges : List Fp61) : Bool :=
  verifyDfaPiop A₁ w proof.proof1 challenges &&
  verifyDfaPiop A₂ w proof.proof2 challenges

def proveProdDfaPiop (A₁ A₂ : FinDfa) (w : List Nat) : ProdDfaPiopProof :=
  ⟨proveDfaPiop A₁ w, proveDfaPiop A₂ w⟩

/-- **Synchronous Product Equivalence (`prodPiop_iff_accepts_both`)**. -/
theorem prodPiop_iff_accepts_both (A₁ A₂ : FinDfa)
    (hWF₁ : A₁.WF) (hWF₂ : A₂.WF)
    (hRad₁ : A₁.RadixSafe = true) (hRad₂ : A₂.RadixSafe = true)
    (w : List Nat)
    (hw₁ : ∀ a ∈ w, a < A₁.alphabetSize) (hw₂ : ∀ a ∈ w, a < A₂.alphabetSize)
    (challenges : List Fp61) (hChNd : challenges.Nodup)
    (hWLt : w.length < p61)
    (hDeg₁ : (dfaLookupTable A₁).entries.length + w.length < challenges.length)
    (hDeg₂ : (dfaLookupTable A₂).entries.length + w.length < challenges.length) :
    (∃ proof, verifyProdDfaPiop A₁ A₂ w proof challenges = true) ↔
      (finDfaAccepts A₁ w = true ∧ finDfaAccepts A₂ w = true) := by
  obtain ⟨hS₁, hC₁⟩ := dfaPiop_sound_complete A₁ hWF₁ hRad₁ w hw₁ challenges hChNd hWLt hDeg₁
  obtain ⟨hS₂, hC₂⟩ := dfaPiop_sound_complete A₂ hWF₂ hRad₂ w hw₂ challenges hChNd hWLt hDeg₂
  constructor
  · rintro ⟨proof, hVer⟩
    simp only [verifyProdDfaPiop, Bool.and_eq_true] at hVer
    exact ⟨hS₁ proof.proof1 hVer.1, hS₂ proof.proof2 hVer.2⟩
  · rintro ⟨hA₁, hA₂⟩
    exact ⟨proveProdDfaPiop A₁ A₂ w, by simp [verifyProdDfaPiop, proveProdDfaPiop, hC₁ hA₁, hC₂ hA₂]⟩

/-- `theorem`: Synchronous product rejects when $A_1$ accepts `w` but $A_2$ rejects `w`! -/
theorem falsifier_prodPiop_half_rejected (anyProof : ProdDfaPiopProof) :
    let A₁ : FinDfa := ⟨2, 2, 0, (· == 1), fun _ a => if a == 1 then 1 else 0⟩
    let A₂ : FinDfa := ⟨2, 2, 0, (· == 0), fun _ a => if a == 1 then 1 else 0⟩
    let chs : List Fp61 := (List.range 10).map (fun i => Fp61.ofNat (i + 300))
    finDfaAccepts A₁ [1] = true ∧
    finDfaAccepts A₂ [1] = false ∧
    verifyProdDfaPiop A₁ A₂ [1] anyProof chs = false := by
  have hWF₁ : (⟨2, 2, 0, (· == 1), fun _ a => if a == 1 then 1 else 0⟩ : FinDfa).WF := by
    refine ⟨by decide, fun q hq a ha => ?_⟩
    dsimp only at hq ha ⊢
    split <;> omega
  have hWF₂ : (⟨2, 2, 0, (· == 0), fun _ a => if a == 1 then 1 else 0⟩ : FinDfa).WF := by
    refine ⟨by decide, fun q hq a ha => ?_⟩
    dsimp only at hq ha ⊢
    split <;> omega
  have hChNd : ((List.range 10).map (fun i => Fp61.ofNat (i + 300))).Nodup := by decide
  have hIff := prodPiop_iff_accepts_both
    ⟨2, 2, 0, (· == 1), fun _ a => if a == 1 then 1 else 0⟩
    ⟨2, 2, 0, (· == 0), fun _ a => if a == 1 then 1 else 0⟩
    hWF₁ hWF₂ (by decide) (by decide) [1] (by decide) (by decide) _ hChNd (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, ?_⟩
  cases hv : verifyProdDfaPiop _ _ [1] anyProof _
  · rfl
  · exfalso
    have hb := (hIff.mp ⟨anyProof, hv⟩).2
    revert hb; decide

/-! ### Transducer Cascade ($T_1 \rhd A_2$) Coupled via Zero-Materialization Stream Bus -/

/-- Deterministic Mealy finite-state transducer transforming `inAlphabet` streams to `outAlphabet`. -/
structure FinTransducer where
  numStates : Nat
  inAlphabet : Nat
  outAlphabet : Nat
  init : Nat
  acc : Nat → Bool
  step : Nat → Nat → Nat × Nat -- `(nextState, emittedSym)`

def FinTransducer.WF (T : FinTransducer) : Prop :=
  T.init < T.numStates ∧
  ∀ q < T.numStates, ∀ a < T.inAlphabet,
    (T.step q a).1 < T.numStates ∧ (T.step q a).2 < T.outAlphabet

def transduceFrom (T : FinTransducer) (q : Nat) : List Nat → Nat × List Nat
  | [] => (q, [])
  | a :: ws =>
    let (q', b) := T.step q a
    let (qf, bs) := transduceFrom T q' ws
    (qf, b :: bs)

def FinTransducer.transduce (T : FinTransducer) (w : List Nat) : List Nat :=
  (transduceFrom T T.init w).2

def transducerAccepts (T : FinTransducer) (w : List Nat) : Bool :=
  T.acc (transduceFrom T T.init w).1

def cascadeBusRadix : Nat := 1048576 -- $2^{20}$, $(2^{20})^2 = 2^{40} < p_{61}$

/-- Cascade witness: $T_1$'s state/output steps + $A_2$'s `Shape B` DFA proof over a claimed stream,
    coupled strictly by a step-indexed `[stepIdx, sym]` zero-materialization stream bus! -/
structure CascadePiopProof where
  t1States : List Nat
  emittedStream : List Nat
  consumedStream : List Nat
  a2Proof : DfaPiopProof
  deriving DecidableEq, Repr

def checkTransducerRun (T : FinTransducer) :
    Nat → Nat → List Nat → List Nat → List Nat → Option (Nat × List (List Nat))
  | _, q, [], [qf], [] => if decide (qf = q) then some (qf, []) else none
  | stepIdx, q, a :: ws, qRow :: restQ, b :: bs =>
    let (q', bExpected) := T.step q a
    if decide (qRow = q) && decide (b = bExpected) && decide (a < T.inAlphabet) &&
       decide (b < cascadeBusRadix) && decide (stepIdx < cascadeBusRadix) then
      match checkTransducerRun T (stepIdx + 1) q' ws restQ bs with
      | some (qf, busEmits) => some (qf, [stepIdx, b] :: busEmits)
      | none => none
    else none
  | _, _, _, _, _ => none

def collectIndexedStream : Nat → List Nat → Option (List (List Nat))
  | _, [] => some []
  | stepIdx, b :: bs =>
    if decide (b < cascadeBusRadix) && decide (stepIdx < cascadeBusRadix) then
      match collectIndexedStream (stepIdx + 1) bs with
      | some rest => some ([stepIdx, b] :: rest)
      | none => none
    else none

/-- Algebraic `Fp61` PIOP verifier for the cascade $T_1 \rhd A_2$:
    $T_1$ pushes `[stepIdx, out_i]` onto the stream bus, $A_2$ pulls `[stepIdx, in2_i]` from the
    stream bus (verified via `charPoly` permutation over `Fp61`), and $A_2$ runs its `Shape B`
    `LogUp` transition check on `consumedStream`! -/
def verifyCascadePiop (T₁ : FinTransducer) (A₂ : FinDfa) (w : List Nat)
    (proof : CascadePiopProof) (challenges : List Fp61) : Bool :=
  match checkTransducerRun T₁ 0 T₁.init w proof.t1States proof.emittedStream,
        collectIndexedStream 0 proof.consumedStream with
  | some (qf1, busPushes), some busPops =>
    let pPushes := busPushes.map (packTupleFp61 cascadeBusRadix)
    let pPops := busPops.map (packTupleFp61 cascadeBusRadix)
    T₁.acc qf1 &&
    decide (max pPushes.length pPops.length < challenges.length) &&
    challenges.all (fun γ => decide ((charPoly pPushes).eval γ = (charPoly pPops).eval γ)) &&
    verifyDfaPiop A₂ proof.consumedStream proof.a2Proof challenges
  | _, _ => false

def buildTransducerStates (T : FinTransducer) (q : Nat) : List Nat → List Nat
  | [] => [q]
  | a :: ws => q :: buildTransducerStates T (T.step q a).1 ws

def proveCascadePiop (T₁ : FinTransducer) (A₂ : FinDfa) (w : List Nat) : CascadePiopProof :=
  let mid := T₁.transduce w
  ⟨buildTransducerStates T₁ T₁.init w, mid, mid, proveDfaPiop A₂ mid⟩

/-- Emit canonical `Law #1` `PiopDescriptor` for $T_1 \rhd A_2$. -/
def compileCascadeToPiop (T₁ : FinTransducer) (A₂ : FinDfa) : PiopDescriptor :=
  let t1Rows := (List.range T₁.numStates).flatMap (fun q =>
    (List.range T₁.inAlphabet).map (fun a =>
      let (q', b) := T₁.step q a
      [q, a, q', b]))
  {
    schemaVersion := 1
    name := "transducer_dfa_stream_bus_cascade"
    primeModulus := p61
    extensionDegree := 5
    sorts := [
      { sortId := 0, name := "cascade_input_stream", width := 1 },
      { sortId := 1, name := "t1_transducer_trace", width := 3 },
      { sortId := 2, name := "a2_dfa_trace", width := 3 }
    ]
    staticTables := [
      { tableId := 0, name := "t1_transitions", arity := 4, multMode := "prover_supplied_mult", rows := t1Rows },
      { tableId := 1, name := "a2_transitions", arity := 3, multMode := "prover_supplied_mult", rows := dfaTransitionRows A₂ }
    ]
    constraints := [
      .LookupPull "t1_step_lookup" 1 0 (.const 1) [.col 1 0 0, .col 0 0 0, .col 1 0 1, .col 1 2 0],
      .LookupPull "a2_step_lookup" 2 1 (.const 1) [.col 2 0 0, .col 2 2 0, .col 2 0 1],
      -- Zero-materialization step-indexed stream bus coupling T₁ output `(idx, b)` to A₂ input `(idx, b)`
      .LinMemBus "cascade_zero_mat_stream_bus" 0
        [(1, .const 1, [.col 1 1 0, .col 1 2 0])]
        [(1, .const 1, [.col 2 1 0, .col 2 2 0])]
    ]
  }

private theorem checkTransducerRun_spec (T : FinTransducer) :
    ∀ (stepIdx q : Nat) (w qs bs : List Nat) (qf : Nat) (emits : List (List Nat)),
      checkTransducerRun T stepIdx q w qs bs = some (qf, emits) →
      transduceFrom T q w = (qf, bs) ∧
      collectIndexedStream stepIdx bs = some emits ∧
      (∀ e ∈ emits, e.length = 2 ∧ (∀ x ∈ e, x < cascadeBusRadix) ∧ stepIdx ≤ e[0]?.getD 0) ∧
      (emits.map (fun e => e[0]?.getD 0)).Nodup
  | stepIdx, q, [], [qf'], [], qf, emits, h => by
    simp only [checkTransducerRun] at h
    split at h <;> rename_i hEq
    · simp only [decide_eq_true_eq] at hEq; subst hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, (fun _ hm => nomatch hm), List.Pairwise.nil⟩
    · simp at h
  | _, _, [], [], _, _, _, h => by simp [checkTransducerRun] at h
  | _, _, [], _ :: _ :: _, _, _, _, h => by simp [checkTransducerRun] at h
  | _, _, [], [_], _ :: _, _, _, h => by simp [checkTransducerRun] at h
  | _, _, _ :: _, [], _, _, _, h => by simp [checkTransducerRun] at h
  | _, _, _ :: _, _ :: _, [], _, _, h => by simp [checkTransducerRun] at h
  | stepIdx, q, a :: ws, qRow :: restQ, b :: bs, qf, emits, h => by
    unfold checkTransducerRun at h; dsimp only at h
    split at h <;> rename_i hCond
    · cases hRec : checkTransducerRun T (stepIdx + 1) (T.step q a).1 ws restQ bs with
      | none => rw [hRec] at h; simp at h
      | some res =>
        rcases res with ⟨qf', emits'⟩
        rw [hRec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨rfl, hbEq⟩, _⟩, hbR⟩, hsR⟩
        obtain ⟨hTr, hCol, hBnd, hNd⟩ := checkTransducerRun_spec T (stepIdx + 1) (T.step qRow a).1
          ws restQ bs _ _ hRec
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [transduceFrom, hTr, hbEq]
        · simp [collectIndexedStream, hbR, hsR, hCol]
        · intro e he
          rcases List.mem_cons.mp he with rfl | htail
          · refine ⟨rfl, fun x hx => ?_, by simp⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> omega
          · exact ⟨(hBnd e htail).1, (hBnd e htail).2.1, by have := (hBnd e htail).2.2; omega⟩
        · simp only [List.map_cons, List.getElem?_cons_zero, Option.getD_some, List.nodup_cons, List.mem_map]
          refine ⟨fun ⟨e, he, heEq⟩ => ?_, hNd⟩
          have := (hBnd e he).2.2; omega
    · simp at h

private theorem collectIndexedStream_bounds :
    ∀ (stepIdx : Nat) (bs : List Nat) (pops : List (List Nat)),
      collectIndexedStream stepIdx bs = some pops →
      pops.length = bs.length ∧
      ∀ p ∈ pops, p.length = 2 ∧ ∀ x ∈ p, x < cascadeBusRadix
  | _, [], pops, h => by
    simp only [collectIndexedStream, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | stepIdx, b :: bs, pops, h => by
    simp only [collectIndexedStream] at h
    split at h <;> rename_i hbnd
    · cases hRec : collectIndexedStream (stepIdx + 1) bs <;> rw [hRec] at h
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
        obtain ⟨hLen, hB⟩ := collectIndexedStream_bounds (stepIdx + 1) bs _ hRec
        refine ⟨by simp [hLen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | htail
        · refine ⟨rfl, fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · exact hB p htail
    · simp at h

private theorem collectIndexedStream_idx_ge :
    ∀ (s : Nat) (ys : List Nat) (es : List (List Nat)),
      collectIndexedStream s ys = some es → ∀ z ∈ es, s ≤ z[0]?.getD 0
  | _, [], es, hc, z, hz => by simp [collectIndexedStream] at hc; subst hc; cases hz
  | s, y :: ys', es, hc, z, hz => by
    simp only [collectIndexedStream] at hc
    cases hb : (decide (y < cascadeBusRadix) && decide (s < cascadeBusRadix)) <;> rw [hb] at hc
    · simp at hc
    · simp only [↓reduceIte] at hc
      cases hrec : collectIndexedStream (s + 1) ys' with
      | none => rw [hrec] at hc; simp at hc
      | some rest =>
        rw [hrec] at hc; cases hc
        rcases List.mem_cons.mp hz with rfl | hzt
        · simp
        · have := collectIndexedStream_idx_ge (s + 1) ys' rest hrec z hzt; omega

private theorem collectIndexedStream_unique_by_idx :
    ∀ (stepIdx : Nat) (bs₁ bs₂ : List Nat) (e₁ e₂ : List (List Nat)),
      collectIndexedStream stepIdx bs₁ = some e₁ →
      collectIndexedStream stepIdx bs₂ = some e₂ →
      (e₁.map (fun e => e[0]?.getD 0)).Nodup →
      e₁.length = e₂.length →
      (∀ p ∈ e₂, p ∈ e₁) →
      bs₁ = bs₂
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | _, [], _ :: _, e₁, e₂, h1, h2, _, hlen, _ => by
    have l2 := (collectIndexedStream_bounds _ _ _ h2).1
    simp only [collectIndexedStream, Option.some.injEq] at h1
    rw [← h1] at hlen
    simp only [List.length_nil, List.length_cons] at l2 hlen
    omega
  | _, _ :: _, [], e₁, e₂, h1, h2, _, hlen, _ => by
    have l1 := (collectIndexedStream_bounds _ _ _ h1).1
    simp only [collectIndexedStream, Option.some.injEq] at h2
    rw [← h2] at hlen
    simp only [List.length_nil, List.length_cons] at l1 hlen
    omega
  | stepIdx, b₁ :: bs₁, b₂ :: bs₂, e₁, e₂, h1, h2, hNd, hlen, hSub => by
    simp only [collectIndexedStream] at h1 h2
    cases hb1 : (decide (b₁ < cascadeBusRadix) && decide (stepIdx < cascadeBusRadix)) <;> rw [hb1] at h1
    · simp at h1
    · cases hb2 : (decide (b₂ < cascadeBusRadix) && decide (stepIdx < cascadeBusRadix)) <;> rw [hb2] at h2
      · simp at h2
      · simp only [↓reduceIte] at h1 h2
        cases hr1 : collectIndexedStream (stepIdx + 1) bs₁ with
        | none => rw [hr1] at h1; simp at h1
        | some rest1 =>
          cases hr2 : collectIndexedStream (stepIdx + 1) bs₂ with
          | none => rw [hr2] at h2; simp at h2
          | some rest2 =>
            rw [hr1] at h1; rw [hr2] at h2; cases h1; cases h2
            simp only [List.map_cons, List.getElem?_cons_zero, Option.getD_some,
              List.nodup_cons, List.mem_map] at hNd
            have hHeadMem : [stepIdx, b₂] ∈ [stepIdx, b₁] :: rest1 := hSub _ List.mem_cons_self
            have hbEq : b₂ = b₁ := by
              rcases List.mem_cons.mp hHeadMem with hEq | hTail
              · simp only [List.cons.injEq] at hEq; exact hEq.2.1
              · exfalso; exact hNd.1 ⟨[stepIdx, b₂], hTail, rfl⟩
            subst hbEq
            congr 1
            refine collectIndexedStream_unique_by_idx (stepIdx + 1) bs₁ bs₂ rest1 rest2 hr1 hr2
              hNd.2 (Nat.succ.inj hlen) fun p hp => ?_
            have hpMem := hSub p (List.mem_cons_of_mem _ hp)
            rcases List.mem_cons.mp hpMem with rfl | ht
            · exfalso
              have hge := collectIndexedStream_idx_ge (stepIdx + 1) bs₂ rest2 hr2 _ hp
              simp at hge
              omega
            · exact ht

private theorem buildTransducerStates_complete (T : FinTransducer) (hWF : T.WF)
    (hOutRad : T.outAlphabet ≤ cascadeBusRadix) :
    ∀ (w : List Nat) (stepIdx q : Nat),
      q < T.numStates →
      stepIdx + w.length ≤ cascadeBusRadix →
      (∀ a ∈ w, a < T.inAlphabet) →
      ∃ emits,
        checkTransducerRun T stepIdx q w (buildTransducerStates T q w) (transduceFrom T q w).2 =
          some ((transduceFrom T q w).1, emits) ∧
        collectIndexedStream stepIdx (transduceFrom T q w).2 = some emits ∧
        emits.length = w.length
  | [], stepIdx, q, _, _, _ =>
    ⟨[], by simp [buildTransducerStates, transduceFrom, checkTransducerRun], rfl, rfl⟩
  | a :: ws, stepIdx, q, hq, hSB, hw => by
    have ha : a < T.inAlphabet := hw a List.mem_cons_self
    obtain ⟨hq', hb⟩ := hWF.2 q hq a ha
    have hsLt : stepIdx < cascadeBusRadix := by simp at hSB; omega
    have hbLt : (T.step q a).2 < cascadeBusRadix := by omega
    obtain ⟨emits', hChk, hCol, hLen⟩ := buildTransducerStates_complete T hWF hOutRad
      ws (stepIdx + 1) (T.step q a).1 hq' (by simp at hSB; omega)
      (fun x hx => hw x (List.mem_cons_of_mem a hx))
    refine ⟨[stepIdx, (T.step q a).2] :: emits', ?_, ?_, by simp [hLen]⟩
    · simp [buildTransducerStates, transduceFrom, checkTransducerRun, ha, hbLt, hsLt, hChk]
    · simp [transduceFrom, collectIndexedStream, hbLt, hsLt, hCol]

private theorem transduce_bounds (T : FinTransducer) (hWF : T.WF) :
    ∀ (w : List Nat) (q : Nat), q < T.numStates → (∀ a ∈ w, a < T.inAlphabet) →
      (transduceFrom T q w).2.length = w.length ∧
      ∀ b ∈ (transduceFrom T q w).2, b < T.outAlphabet
  | [], _, _, _ => ⟨rfl, fun _ hm => nomatch hm⟩
  | a :: ws, q, hq, hw => by
    have ha := hw a List.mem_cons_self
    obtain ⟨hq', hb⟩ := hWF.2 q hq a ha
    obtain ⟨hL, hB⟩ := transduce_bounds T hWF ws (T.step q a).1 hq'
      (fun x hx => hw x (List.mem_cons_of_mem a hx))
    refine ⟨by simp [transduceFrom, hL], fun y hy => ?_⟩
    simp only [transduceFrom, List.mem_cons] at hy
    rcases hy with rfl | ht; exact hb; exact hB y ht

/-- **Transducer Cascade Equivalence (`cascadePiop_iff_composed_accept`)**:
    Coupling $T_1 \rhd A_2$ over the step-indexed `LinMem`/`LogUp` stream bus is sound and complete
    with **zero intermediate stream materialization**! -/
theorem cascadePiop_iff_composed_accept (T₁ : FinTransducer) (A₂ : FinDfa)
    (hWFT : T₁.WF) (hWFA : A₂.WF) (hRadA : A₂.RadixSafe = true)
    (hCompat : T₁.outAlphabet ≤ A₂.alphabetSize ∧ T₁.outAlphabet ≤ cascadeBusRadix)
    (w : List Nat) (hw : ∀ a ∈ w, a < T₁.inAlphabet)
    (hWBus : w.length ≤ cascadeBusRadix)
    (challenges : List Fp61) (hChNd : challenges.Nodup)
    (hDeg : (dfaLookupTable A₂).entries.length + w.length < challenges.length) :
    (∃ proof, verifyCascadePiop T₁ A₂ w proof challenges = true) ↔
      (transducerAccepts T₁ w = true ∧ finDfaAccepts A₂ (T₁.transduce w) = true) := by
  have hWLenP61 : w.length < p61 := by
    have : cascadeBusRadix < p61 := by decide
    omega
  obtain ⟨hMidLen, hMidAlpha⟩ := transduce_bounds T₁ hWFT w T₁.init hWFT.1 hw
  have hMidA2 : ∀ b ∈ T₁.transduce w, b < A₂.alphabetSize :=
    fun b hb => Nat.lt_of_lt_of_le (hMidAlpha b hb) hCompat.1
  obtain ⟨hDfaS, hDfaC⟩ := dfaPiop_sound_complete A₂ hWFA hRadA (T₁.transduce w) hMidA2
    challenges hChNd (by unfold FinTransducer.transduce; rw [hMidLen]; exact hWLenP61)
    (by unfold FinTransducer.transduce; rw [hMidLen]; exact hDeg)
  constructor
  · rintro ⟨proof, hVer⟩
    unfold verifyCascadePiop at hVer
    cases hT1 : checkTransducerRun T₁ 0 T₁.init w proof.t1States proof.emittedStream with
    | none => rw [hT1] at hVer; simp at hVer
    | some resT1 =>
      rcases resT1 with ⟨qf1, busPushes⟩
      cases hC2 : collectIndexedStream 0 proof.consumedStream with
      | none => rw [hT1, hC2] at hVer; simp at hVer
      | some busPops =>
        rw [hT1, hC2] at hVer
        dsimp only at hVer
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hVer
        rcases hVer with ⟨⟨⟨hAcc1, hMaxCh⟩, hPolyEq⟩, hVerA2⟩
        obtain ⟨hTrEq, hColEmit, hPushBnd, hNdIdx⟩ := checkTransducerRun_spec T₁ 0 T₁.init
          w proof.t1States proof.emittedStream qf1 busPushes hT1
        obtain ⟨_, hPopBnd⟩ := collectIndexedStream_bounds 0 proof.consumedStream busPops hC2
        let pPushes := busPushes.map (packTupleFp61 cascadeBusRadix)
        let pPops := busPops.map (packTupleFp61 cascadeBusRadix)
        have hPermP : ([] ++ pPushes).Perm (pPops ++ []) :=
          linMemBus_sound [] pPushes pPops [] challenges hChNd
            (by simpa [pPushes, pPops] using hMaxCh)
            (fun γ hγ => by simpa using hPolyEq γ hγ)
        simp only [List.nil_append, List.append_nil] at hPermP
        have hLenEq : busPushes.length = busPops.length := by
          have hl := hPermP.length_eq
          simpa [pPushes, pPops] using hl
        have hPopSub : ∀ p ∈ busPops, p ∈ busPushes := by
          intro p hp
          have hMem := hPermP.symm.subset (List.mem_map_of_mem hp)
          rcases List.mem_map.mp hMem with ⟨q, hq, hEq⟩
          have hpEq := packTupleFp61_injective (arity := 2) (by decide : 0 < cascadeBusRadix)
            (by decide : cascadeBusRadix ^ 2 ≤ p61)
            (hPushBnd q hq).1 (hPopBnd p hp).1 (hPushBnd q hq).2.1 (hPopBnd p hp).2 hEq
          exact hpEq ▸ hq
        have hStreamsEq : proof.emittedStream = proof.consumedStream :=
          collectIndexedStream_unique_by_idx 0 proof.emittedStream proof.consumedStream
            busPushes busPops hColEmit hC2 hNdIdx hLenEq hPopSub
        have hTransEq : T₁.transduce w = proof.consumedStream := by
          unfold FinTransducer.transduce
          rw [hTrEq]; exact hStreamsEq
        have hT1Acc : transducerAccepts T₁ w = true := by
          unfold transducerAccepts; rw [hTrEq]; exact hAcc1
        rw [← hTransEq] at hVerA2
        exact ⟨hT1Acc, hDfaS proof.a2Proof hVerA2⟩
  · rintro ⟨hT1Acc, hA2Acc⟩
    refine ⟨proveCascadePiop T₁ A₂ w, ?_⟩
    obtain ⟨emits, hChk, hCol, hELen⟩ := buildTransducerStates_complete T₁ hWFT hCompat.2
      w 0 T₁.init hWFT.1 (by simpa using hWBus) hw
    unfold verifyCascadePiop proveCascadePiop FinTransducer.transduce
    rw [hChk, hCol]
    dsimp only
    unfold transducerAccepts at hT1Acc
    have hDfaOk := hDfaC hA2Acc
    unfold FinTransducer.transduce at hDfaOk
    have hELt : emits.length < challenges.length := by omega
    simp [hT1Acc, hELt, hDfaOk]

/-- `theorem`: Forging the intermediate stream symbol between $T_1$ and $A_2$ on the zero-materialization
    stream bus is REJECTED! -/
theorem falsifier_cascade_forged_stream_rejected :
    let T₁ : FinTransducer := ⟨1, 2, 2, 0, fun _ => true, fun q a => (q, a)⟩
    let A₂ : FinDfa := ⟨2, 2, 0, (· == 1), fun _ b => if b == 1 then 1 else 0⟩
    let chs : List Fp61 := (List.range 10).map (fun i => Fp61.ofNat (i + 400))
    let forgedCascade : CascadePiopProof := ⟨[0, 0], [0], [1], proveDfaPiop A₂ [1]⟩
    finDfaAccepts A₂ (T₁.transduce [0]) = false ∧
    verifyCascadePiop T₁ A₂ [0] forgedCascade chs = false := by
  decide

end Dsig.Automata

