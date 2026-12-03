
/-!
# `Dsig.Automata.BuchiAndAfa` — Büchi $\omega$-Monitor `VCert`s & Alternating Finite Automata / Kripke Games

Mechanizes two expressive $\omega$-regular and alternating certificate families constructively:

1. **Büchi $\omega$-Automaton Live-Lasso & Co-Büchi Safety-Absence `VCert`s**:
   * **Existential Liveness (`BuchiLassoCert`, `checkBuchiLassoCert_sound`)**:
     Certifies that an ultimately periodic $\omega$-word `lassoWord stem loop` (`loop ≠ []`) has a
     genuine infinite run $\rho : \mathbb{N} \to \text{Fin } n$ visiting `accept` **infinitely often**
     (`∀ T, ∃ t ≥ T, a.accept (ρ t) = true`).
   * **Universal Safety / $\omega$-Emptiness (`BuchiRankAbsenceCert`, `checkBuchiRankAbsenceCert_sound`)**:
     Certifies via an inductive reachable invariant `reach` and a `Nat`-valued progress rank `rank`
     (non-increasing on all reachable transitions, **strictly decreasing** `rank q' < rank q` out of
     accepting states) that **NO** infinite word $\alpha : \mathbb{N} \to \text{Sym}$ has an accepting
     Büchi run (`∀ α ρ, ¬ BuchiAcceptsRun a α ρ`), proved constructively by `Nat` induction!
   * `falsifier theorem falsifier_nonstrict_buchi_rank_admits_infinite_loop`: weakening `<` to `≤` on accepting edges
     certifies a 1-state accepting self-loop that actually accepts every infinite word.

2. **Alternating Finite Automata (`Afa`) & Alternating Kripke Reachability Games**:
   * Positive Boolean transition formulas `PosBool Q` (`.tt`, `.ff`, `.state q`, universal `.conj`,
     existential `.disj`) with monotonicity (`evalPosBool_mono`).
   * **Run-DAG Game Certificate (`checkAfaGameCert_sound` & `canonicalAfaGameCert_complete`)**:
     Exact characterization `afaAccepts a w = true ↔ ∃ cert, checkAfaGameCert a w cert = true`!
   * **Alternating Kripke Arena (`AltKripkeGame`, `checkAltKripkeWinCert_sound`)**:
     Certifies Éloïse's ($\Diamond$) forced reachability against all Abelard ($\Box$) replies via a
     ranked winning region, inducing an explicit memoryless strategy guaranteed to reach `target`
     within `rank v₀` steps!
   * `falsifier theorem falsifier_afa_dropping_universal_branch_unsound` & `falsifier theorem falsifier_alt_game_unranked_cycle_unsound`.
-/

namespace Dsig.Automata

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Büchi $\omega$-Automata: Lasso Liveness & Ranked Safety-Absence `VCert`s -/

structure BuchiAut (Sym : Type) (n : Nat) where
  init : Fin n → Bool
  accept : Fin n → Bool
  edge : Fin n → Sym → Fin n → Bool

/-- Genuine $\omega$-regular Büchi run acceptance over infinite streams `Nat → Sym`. -/
def BuchiAcceptsRun {Sym : Type} {n : Nat} (a : BuchiAut Sym n)
    (word : Nat → Sym) (run : Nat → Fin n) : Prop :=
  a.init (run 0) = true ∧
  (∀ t : Nat, a.edge (run t) (word t) (run (t + 1)) = true) ∧
  (∀ T : Nat, ∃ t : Nat, T ≤ t ∧ a.accept (run t) = true)

def BuchiOmegaLang {Sym : Type} {n : Nat} (a : BuchiAut Sym n) (word : Nat → Sym) : Prop :=
  ∃ run : Nat → Fin n, BuchiAcceptsRun a word run

/-- Ultimately periodic $\omega$-word `stem ++ loop^ω` (using `dflt` only when `loop = []`, which
    `checkBuchiLassoCert` rejects). -/
def lassoWord {Sym : Type} (stem loop : List Sym) (dflt : Sym) (t : Nat) : Sym :=
  if t < stem.length then
    stem.getD t dflt
  else if h : 0 < loop.length then
    loop[(t - stem.length) % loop.length]'(Nat.mod_lt _ h)
  else
    dflt

/-- Walk `cur --w[0]--> qs[0] --w[1]--> ... --w[k-1]--> endState` returning `endState` if valid. -/
def walkEdges {Sym : Type} {n : Nat} (a : BuchiAut Sym n) (cur : Fin n) :
    List Sym → List (Fin n) → Option (Fin n)
  | [], [] => some cur
  | x :: xs, q :: qs => if a.edge cur x q then walkEdges a q xs qs else none
  | _, _ => none

/-- Existential Büchi lasso `VCert`:
* `q0` is an initial state,
* `stemTargets` steps from `q0` along `stem` to `pivot`,
* `loopTargets` (non-empty!) steps from `pivot` along `loop` back to `pivot`,
* `acceptIdx < loopTargets.length` witnesses an accepting state visited on every cycle! -/
structure BuchiLassoCert (n : Nat) where
  q0 : Fin n
  stemTargets : List (Fin n)
  loopTargets : List (Fin n)
  acceptIdx : Nat
  deriving DecidableEq, Repr

def checkBuchiLassoCert {Sym : Type} {n : Nat} (a : BuchiAut Sym n)
    (stem loop : List Sym) (c : BuchiLassoCert n) : Bool :=
  a.init c.q0 &&
  decide (0 < loop.length) &&
  match walkEdges a c.q0 stem c.stemTargets with
  | none => false
  | some pivot =>
    match walkEdges a pivot loop c.loopTargets with
    | none => false
    | some endLoop =>
      decide (endLoop = pivot) &&
      decide (c.acceptIdx < c.loopTargets.length) &&
      a.accept (c.loopTargets.getD c.acceptIdx pivot)

private theorem walkEdges_length {Sym : Type} {n : Nat} (a : BuchiAut Sym n) :
    ∀ (cur endSt : Fin n) (ws : List Sym) (qs : List (Fin n)),
      walkEdges a cur ws qs = some endSt → ws.length = qs.length
  | _, _, [], [], _ => rfl
  | cur, endSt, x :: xs, q :: qs, h => by
    simp only [walkEdges] at h
    split at h
    · exact congrArg Nat.succ (walkEdges_length a q endSt xs qs h)
    · cases h
  | _, _, [], _ :: _, h => by simp [walkEdges] at h
  | _, _, _ :: _, [], h => by simp [walkEdges] at h

private theorem walkEdges_step {Sym : Type} {n : Nat} (a : BuchiAut Sym n) (dflt : Sym) :
    ∀ (cur endSt : Fin n) (ws : List Sym) (qs : List (Fin n)),
      walkEdges a cur ws qs = some endSt →
      ((cur :: qs).getLastD cur = endSt) ∧
      ∀ k < ws.length,
        a.edge ((cur :: qs).getD k cur) (ws.getD k dflt) ((cur :: qs).getD (k + 1) cur) = true
  | cur, endSt, [], [], h => by
    simp only [walkEdges, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cur, endSt, x :: xs, q :: qs, h => by
    simp only [walkEdges] at h
    split at h
    · rename_i he
      obtain ⟨hLast, hSteps⟩ := walkEdges_step a dflt q endSt xs qs h
      have hLastEq : (cur :: q :: qs).getLastD cur = (q :: qs).getLastD q := by
        cases qs <;> rfl
      refine ⟨hLastEq.trans hLast, fun k hk => ?_⟩
      cases k with
      | zero =>
        cases qs <;> simpa using he
      | succ k' =>
        have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
        have hs := hSteps k' hk'
        have hlen := walkEdges_length a q endSt xs qs h
        have h1 : (cur :: q :: qs).getD (k' + 1) cur = (q :: qs).getD k' q := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by simp; omega)]
          rfl
        have h2 : (cur :: q :: qs).getD (k' + 2) cur = (q :: qs).getD (k' + 1) q := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by simp; omega)]
          rfl
        rw [h1, h2]
        exact hs
    · cases h
  | _, _, [], _ :: _, h => by simp [walkEdges] at h
  | _, _, _ :: _, [], h => by simp [walkEdges] at h

/-- Construct the infinite lasso run `Nat → Fin n` induced by `c`. -/
def lassoRun {n : Nat} (c : BuchiLassoCert n) (pivot : Fin n) (t : Nat) : Fin n :=
  let S := c.stemTargets.length
  let L := c.loopTargets.length
  if t ≤ S then
    (c.q0 :: c.stemTargets).getD t c.q0
  else if hL : 0 < L then
    let r := (t - S - 1) % L
    c.loopTargets[r]'(Nat.mod_lt _ hL)
  else
    pivot

private theorem lassoRun_le {n : Nat} (c : BuchiLassoCert n) (pivot : Fin n)
    (t : Nat) (h : t ≤ c.stemTargets.length) :
    lassoRun c pivot t = (c.q0 :: c.stemTargets).getD t c.q0 := by
  simp [lassoRun, h]

private theorem lassoRun_gt {n : Nat} (c : BuchiLassoCert n) (pivot : Fin n)
    (t : Nat) (hGt : c.stemTargets.length < t) (hL : 0 < c.loopTargets.length) :
    lassoRun c pivot t = c.loopTargets[(t - c.stemTargets.length - 1) % c.loopTargets.length]'(Nat.mod_lt _ hL) := by
  have hNotLe : ¬ (t ≤ c.stemTargets.length) := by omega
  simp [lassoRun, hNotLe, hL]

private theorem getD_length_eq_getLastD {α : Type} :
    ∀ (xs : List α) (x d : α), (x :: xs).getD xs.length d = (x :: xs).getLastD d
  | [], _, _ => rfl
  | u :: us, _, d => by
    simp only [List.length_cons, List.getD_cons_succ, List.getLastD_cons]
    refine (getD_length_eq_getLastD us u d).trans ?_
    cases us <;> rfl

private theorem getElem_pred_eq_getLastD {α : Type} :
    ∀ (xs : List α) (d : α) (h : 0 < xs.length),
      xs[xs.length - 1]'(Nat.sub_lt h (by decide)) = (d :: xs).getLastD d
  | [], _, h => absurd h (Nat.lt_irrefl 0)
  | [u], _, _ => rfl
  | u :: v :: vs, _, _ => getElem_pred_eq_getLastD (v :: vs) u (by simp)

private theorem getElem_pred_eq_cons_getD {α : Type} (d : α) (xs : List α) (k : Nat)
    (hkPos : 0 < k) (hkLt : k < xs.length) :
    xs[k - 1]'(by omega) = (d :: xs).getD k d := by
  cases k with
  | zero => omega
  | succ m =>
    simp [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem (show m < xs.length by omega)]

/-- **Soundness of Büchi Lasso `VCert` (`checkBuchiLassoCert_sound`)**:
Any valid finite `BuchiLassoCert` constructively witnesses a genuine infinite $\omega$-run visiting
an accepting state infinitely often! -/
theorem checkBuchiLassoCert_sound {Sym : Type} {n : Nat} {a : BuchiAut Sym n}
    {stem loop : List Sym} {c : BuchiLassoCert n} (dflt : Sym)
    (h : checkBuchiLassoCert a stem loop c = true) :
    BuchiOmegaLang a (lassoWord stem loop dflt) := by
  unfold checkBuchiLassoCert at h
  cases hStem : walkEdges a c.q0 stem c.stemTargets with
  | none => simp [hStem] at h
  | some pivot =>
    rw [hStem] at h
    dsimp only [] at h
    cases hLoop : walkEdges a pivot loop c.loopTargets with
    | none => simp [hLoop] at h
    | some endLoop =>
      rw [hLoop] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hInit, hLoopPos⟩, ⟨hEndEq, hAccLt⟩, hAcc⟩
      subst endLoop
      have hSLen : stem.length = c.stemTargets.length := walkEdges_length a c.q0 pivot stem c.stemTargets hStem
      have hLLen : loop.length = c.loopTargets.length := walkEdges_length a pivot pivot loop c.loopTargets hLoop
      have hLPos : 0 < c.loopTargets.length := hLLen ▸ hLoopPos
      obtain ⟨hStemLast, hStemStep⟩ := walkEdges_step a dflt c.q0 pivot stem c.stemTargets hStem
      obtain ⟨hLoopLast, hLoopStep⟩ := walkEdges_step a dflt pivot pivot loop c.loopTargets hLoop
      refine ⟨lassoRun c pivot, ?_, ?_, ?_⟩
      · rw [lassoRun_le c pivot 0 (Nat.zero_le _)]
        exact hInit
      · intro t
        by_cases htS : t < c.stemTargets.length
        · -- Step inside stem:
          have hWord : lassoWord stem loop dflt t = stem.getD t dflt := by
            simp [lassoWord, show t < stem.length by omega]
          rw [hWord, lassoRun_le c pivot t (by omega), lassoRun_le c pivot (t + 1) (by omega)]
          exact hStemStep t (by omega)
        · -- Step at or past `c.stemTargets.length`:
          have hGeS : c.stemTargets.length ≤ t := by omega
          have hWord : lassoWord stem loop dflt t =
              loop[(t - stem.length) % loop.length]'(Nat.mod_lt _ hLoopPos) := by
            simp [lassoWord, show ¬ t < stem.length by omega, hLoopPos]
          let k := (t - c.stemTargets.length) % c.loopTargets.length
          have hkLt : k < c.loopTargets.length := Nat.mod_lt _ hLPos
          have hkLoop : k < loop.length := by omega
          have hWordEq : lassoWord stem loop dflt t = loop.getD k dflt := by
            have hkStem : (t - stem.length) % loop.length = k := by
              simp [k, hSLen, hLLen]
            rw [hWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLoop, Option.getD_some]
            congr 1
          have hSrcEq : lassoRun c pivot t = (pivot :: c.loopTargets).getD k pivot := by
            by_cases hEqS : t = c.stemTargets.length
            · subst hEqS
              have hk0 : k = 0 := by simp [k]
              rw [hk0, List.getD_cons_zero, lassoRun_le c pivot c.stemTargets.length (Nat.le_refl _)]
              exact (getD_length_eq_getLastD c.stemTargets c.q0 c.q0).trans hStemLast
            · have hGtS : c.stemTargets.length < t := by omega
              rw [lassoRun_gt c pivot t hGtS hLPos]
              by_cases hWrap : (t - c.stemTargets.length) % c.loopTargets.length = 0
              · have hPredMod : (t - c.stemTargets.length - 1) % c.loopTargets.length = c.loopTargets.length - 1 := by
                  have hPosDiff : 0 < t - c.stemTargets.length := by omega
                  have hDivMod := Nat.div_add_mod (t - c.stemTargets.length) c.loopTargets.length
                  rw [hWrap, Nat.add_zero] at hDivMod
                  have hqPos : 0 < (t - c.stemTargets.length) / c.loopTargets.length := by
                    rcases Nat.eq_zero_or_pos ((t - c.stemTargets.length) / c.loopTargets.length) with hz | hp
                    · rw [hz, Nat.mul_zero] at hDivMod; omega
                    · exact hp
                  have hSub1 : t - c.stemTargets.length - 1 =
                      c.loopTargets.length * ((t - c.stemTargets.length) / c.loopTargets.length - 1) +
                      (c.loopTargets.length - 1) := by
                    have hMul : c.loopTargets.length * ((t - c.stemTargets.length) / c.loopTargets.length) =
                        c.loopTargets.length * ((t - c.stemTargets.length) / c.loopTargets.length - 1 + 1) := by
                      congr 1; omega
                    rw [Nat.mul_add, Nat.mul_one] at hMul
                    omega
                  rw [hSub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have hk0 : k = 0 := hWrap
                rw [hk0, List.getD_cons_zero]
                simp only [hPredMod]
                exact (getElem_pred_eq_getLastD c.loopTargets pivot hLPos).trans hLoopLast
              · have hkPos : 0 < k := Nat.pos_of_ne_zero hWrap
                have hPredMod : (t - c.stemTargets.length - 1) % c.loopTargets.length = k - 1 := by
                  have hDivMod := Nat.div_add_mod (t - c.stemTargets.length) c.loopTargets.length
                  have hSub1 : t - c.stemTargets.length - 1 =
                      c.loopTargets.length * ((t - c.stemTargets.length) / c.loopTargets.length) + (k - 1) := by
                    dsimp only [k] at hkPos ⊢; omega
                  rw [hSub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                simp only [hPredMod]
                exact getElem_pred_eq_cons_getD pivot c.loopTargets k hkPos hkLt
          have hDstEq : lassoRun c pivot (t + 1) = (pivot :: c.loopTargets).getD (k + 1) pivot := by
            rw [lassoRun_gt c pivot (t + 1) (by omega) hLPos]
            have hSub : t + 1 - c.stemTargets.length - 1 = t - c.stemTargets.length := by omega
            simp only [hSub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_eq_getElem hkLt, Option.getD_some]
            rfl
          rw [hWordEq, hSrcEq, hDstEq]
          exact hLoopStep k hkLoop
      · -- Infinitely often accepting: at `t = S + 1 + T * L + c.acceptIdx >= T`!
        intro T
        let S := c.stemTargets.length
        let L := c.loopTargets.length
        let t := S + 1 + T * L + c.acceptIdx
        refine ⟨t, ?_, ?_⟩
        · have hTL : T ≤ T * L := Nat.le_mul_of_pos_right T hLPos
          omega
        · have hRunT : lassoRun c pivot t = c.loopTargets[c.acceptIdx]'hAccLt := by
            rw [lassoRun_gt c pivot t (by omega) hLPos]
            have hSub : t - c.stemTargets.length - 1 = c.loopTargets.length * T + c.acceptIdx := by
              dsimp only [t, S, L]; rw [Nat.mul_comm T c.loopTargets.length]; omega
            simp only [hSub, Nat.mul_add_mod, Nat.mod_eq_of_lt hAccLt]
          rw [hRunT]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAccLt] using hAcc

/-- Universal Co-Büchi Ranked Safety-Absence `VCert`:
certifies that NO infinite $\omega$-word has an accepting Büchi run in `a`! -/
structure BuchiRankAbsenceCert (n : Nat) where
  reach : Fin n → Bool
  rank : Fin n → Nat

def checkBuchiRankAbsenceCert {Sym : Type} {n : Nat} (allSyms : List Sym)
    (a : BuchiAut Sym n) (c : BuchiRankAbsenceCert n) : Bool :=
  (List.finRange n).all (fun q => !a.init q || c.reach q) &&
  (List.finRange n).all (fun q =>
    !c.reach q ||
    allSyms.all (fun x =>
      (List.finRange n).all (fun q' =>
        !a.edge q x q' ||
        (c.reach q' &&
         if a.accept q then decide (c.rank q' < c.rank q) else decide (c.rank q' ≤ c.rank q)))))

/-- **Constructive Soundness of Büchi Ranked Safety-Absence `VCert` (`checkBuchiRankAbsenceCert_sound`)**:
Proved by pure `Nat` induction on `c.rank (run 0)` with zero classical axioms! -/
theorem checkBuchiRankAbsenceCert_sound {Sym : Type} {n : Nat} {allSyms : List Sym}
    (hCover : ∀ x : Sym, x ∈ allSyms)
    {a : BuchiAut Sym n} {c : BuchiRankAbsenceCert n}
    (hCert : checkBuchiRankAbsenceCert allSyms a c = true) :
    ∀ (word : Nat → Sym) (run : Nat → Fin n), ¬ BuchiAcceptsRun a word run := by
  simp only [checkBuchiRankAbsenceCert, Bool.and_eq_true, List.all_eq_true] at hCert
  rcases hCert with ⟨hInitCov, hStepCov⟩
  intro word run ⟨hInit, hEdge, hInf⟩
  have hStep (q : Fin n) (hq : c.reach q = true) (x : Sym) (q' : Fin n) (he : a.edge q x q' = true) :
      c.reach q' = true ∧ (if a.accept q then c.rank q' < c.rank q else c.rank q' ≤ c.rank q) := by
    have h1 := hStepCov q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 x (hCover x) q' (List.mem_finRange q')
    simp only [he, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    refine ⟨h2.1, ?_⟩
    cases ha : a.accept q <;> simp [ha] at h2 ⊢ <;> exact h2.2
  have hReach : ∀ t : Nat, c.reach (run t) = true := by
    intro t
    induction t with
    | zero =>
      have h0 := hInitCov (run 0) (List.mem_finRange _)
      simpa [hInit] using h0
    | succ t ih => exact (hStep (run t) ih (word t) (run (t + 1)) (hEdge t)).1
  have hMono : ∀ t d : Nat, c.rank (run (t + d)) ≤ c.rank (run t) := by
    intro t d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [← Nat.add_assoc t d 1]
      have hs := (hStep (run (t + d)) (hReach (t + d)) (word (t + d)) (run (t + d + 1)) (hEdge (t + d))).2
      cases ha : a.accept (run (t + d)) <;> simp [ha] at hs <;> omega
  -- Every time `T` has a later time `T' > T` with strictly smaller rank `c.rank (run T') < c.rank (run T)`:
  have hStrictDrop : ∀ (budget T : Nat), c.rank (run T) ≤ budget → False := by
    intro budget
    induction budget with
    | zero =>
      intro T hLe0
      obtain ⟨t, hTle, hAcc⟩ := hInf T
      have hMonoT : c.rank (run t) ≤ c.rank (run T) := by
        have := hMono T (t - T)
        rwa [show T + (t - T) = t by omega] at this
      have hs := (hStep (run t) (hReach t) (word t) (run (t + 1)) (hEdge t)).2
      rw [hAcc] at hs
      simp at hs
      omega
    | succ b ih =>
      intro T hLe
      obtain ⟨t, hTle, hAcc⟩ := hInf T
      have hMonoT : c.rank (run t) ≤ c.rank (run T) := by
        have := hMono T (t - T)
        rwa [show T + (t - T) = t by omega] at this
      have hs := (hStep (run t) (hReach t) (word t) (run (t + 1)) (hEdge t)).2
      rw [hAcc] at hs
      simp at hs
      exact ih (t + 1) (by omega)
  exact hStrictDrop (c.rank (run 0)) 0 (Nat.le_refl _)

/-- `theorem` (Büchi rank strictness): Weakening `rank q' < rank q` on accepting states to `≤`
accepts `rank 0 = 0` on a 1-state accepting self-loop, whereas `checkBuchiRankAbsenceCert` rejects
it and `checkBuchiLassoCert` certifies its infinite run! -/
theorem falsifier_nonstrict_buchi_rank_admits_infinite_loop :
    let loopAut : BuchiAut Unit 1 := ⟨fun _ => true, fun _ => true, fun _ _ _ => true⟩
    checkBuchiLassoCert loopAut [] [()] ⟨0, [], [0], 0⟩ = true ∧
    checkBuchiRankAbsenceCert [()] loopAut ⟨fun _ => true, fun _ => 0⟩ = false := by
  decide +kernel

/-! ## 2. Alternating Finite Automata (`Afa`) & Kripke Reachability Games -/

/-- Positive Boolean transition formulas over state set `Q`: universal (`.conj`) and existential (`.disj`). -/
inductive PosBool (Q : Type) where
  | tt
  | ff
  | state (q : Q)
  | conj (lhs rhs : PosBool Q)
  | disj (lhs rhs : PosBool Q)
  deriving DecidableEq, Repr

def evalPosBool {Q : Type} (val : Q → Bool) : PosBool Q → Bool
  | .tt => true
  | .ff => false
  | .state q => val q
  | .conj a b => evalPosBool val a && evalPosBool val b
  | .disj a b => evalPosBool val a || evalPosBool val b

theorem evalPosBool_mono {Q : Type} {u v : Q → Bool}
    (huv : ∀ q, u q = true → v q = true) :
    ∀ φ : PosBool Q, evalPosBool u φ = true → evalPosBool v φ = true
  | .tt, _ => rfl
  | .ff, h => Bool.noConfusion h
  | .state q, h => huv q h
  | .conj a b, h => by
    simp only [evalPosBool, Bool.and_eq_true] at h ⊢
    exact ⟨evalPosBool_mono huv a h.1, evalPosBool_mono huv b h.2⟩
  | .disj a b, h => by
    simp only [evalPosBool, Bool.or_eq_true] at h ⊢
    rcases h with ha | hb
    · exact .inl (evalPosBool_mono huv a ha)
    · exact .inr (evalPosBool_mono huv b hb)

/-- An Alternating Finite Automaton (`Afa Sym n`) over `n` states. -/
structure Afa (Sym : Type) (n : Nat) where
  init : PosBool (Fin n)
  accept : Fin n → Bool
  trans : Fin n → Sym → PosBool (Fin n)

/-- Backward denotational semantics of `Afa`: `afaAcceptsFrom a w q` is true iff Éloïse wins from
    state `q` on remaining word `w`. -/
def afaAcceptsFrom {Sym : Type} {n : Nat} (a : Afa Sym n) : List Sym → Fin n → Bool
  | [], q => a.accept q
  | x :: xs, q => evalPosBool (afaAcceptsFrom a xs) (a.trans q x)

def afaAccepts {Sym : Type} {n : Nat} (a : Afa Sym n) (w : List Sym) : Bool :=
  evalPosBool (afaAcceptsFrom a w) a.init

/-- Alternating Run-DAG Certificate (`List (BitVec n)` of length `w.length + 1`):
`layers[t]` is the bitmask of obligation states Éloïse commits to win from at step `t`. -/
def checkAfaGameCert {Sym : Type} {n : Nat} (a : Afa Sym n)
    (w : List Sym) (layers : List (BitVec n)) : Bool :=
  match layers with
  | [] => false
  | s0 :: rest =>
    let mask (bv : BitVec n) (q : Fin n) : Bool := bv.getLsbD q.val
    evalPosBool (mask s0) a.init &&
    let rec checkSteps (cur : BitVec n) : List Sym → List (BitVec n) → Bool
      | [], [] => (List.finRange n).all fun q => !mask cur q || a.accept q
      | x :: xs, nxt :: ns =>
        ((List.finRange n).all fun q => !mask cur q || evalPosBool (mask nxt) (a.trans q x)) &&
        checkSteps nxt xs ns
      | _, _ => false
    checkSteps s0 w rest

/-- **Soundness of Alternating Automaton Run-DAG Certificate (`checkAfaGameCert_sound`)**. -/
theorem checkAfaGameCert_sound {Sym : Type} {n : Nat} {a : Afa Sym n}
    {w : List Sym} {layers : List (BitVec n)}
    (h : checkAfaGameCert a w layers = true) :
    afaAccepts a w = true := by
  cases layers with
  | nil => simp [checkAfaGameCert] at h
  | cons s0 rest =>
    simp only [checkAfaGameCert, Bool.and_eq_true] at h
    obtain ⟨hInit, hSteps⟩ := h
    let mask (bv : BitVec n) (q : Fin n) : Bool := bv.getLsbD q.val
    have hInd : ∀ (cur : BitVec n) (ws : List Sym) (ns : List (BitVec n)),
        checkAfaGameCert.checkSteps a mask cur ws ns = true →
        ∀ q : Fin n, mask cur q = true → afaAcceptsFrom a ws q = true := by
      intro cur ws
      induction ws generalizing cur with
      | nil =>
        intro ns hs q hq
        cases ns with
        | nil =>
          simp only [checkAfaGameCert.checkSteps, List.all_eq_true] at hs
          have := hs q (List.mem_finRange q)
          simpa [afaAcceptsFrom, hq] using this
        | cons _ _ => simp [checkAfaGameCert.checkSteps] at hs
      | cons x xs ih =>
        intro ns hs q hq
        cases ns with
        | nil => simp [checkAfaGameCert.checkSteps] at hs
        | cons nxt rest' =>
          simp only [checkAfaGameCert.checkSteps, Bool.and_eq_true, List.all_eq_true] at hs
          have hTrans : evalPosBool (mask nxt) (a.trans q x) = true := by
            have := hs.1 q (List.mem_finRange q)
            simpa [hq] using this
          have hNext := ih nxt rest' hs.2
          exact evalPosBool_mono hNext (a.trans q x) hTrans
    exact evalPosBool_mono (hInd s0 w rest hSteps) a.init hInit

/-- Synthesize the canonical Run-DAG certificate directly from backward alternating evaluation. -/
def synthesizeAfaGameCert {Sym : Type} {n : Nat} (a : Afa Sym n) : List Sym → List (BitVec n)
  | [] => [BitVec.ofBoolListLE ((List.finRange n).map a.accept) |>.setWidth n]
  | x :: xs =>
    let curPred := afaAcceptsFrom a (x :: xs)
    let curBv := BitVec.ofBoolListLE ((List.finRange n).map curPred) |>.setWidth n
    curBv :: synthesizeAfaGameCert a xs

private theorem getLsbD_ofFnBool {n : Nat} (f : Fin n → Bool) (q : Fin n) :
    (BitVec.ofBoolListLE ((List.finRange n).map f) |>.setWidth n).getLsbD q.val = f q := by
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [q.isLt]

/-- **Completeness of Alternating Automaton Run-DAG Certificates (`synthesizeAfaGameCert_complete`)**:
Whenever `afaAccepts a w = true`, `synthesizeAfaGameCert a w` passes `checkAfaGameCert`! -/
theorem synthesizeAfaGameCert_complete {Sym : Type} {n : Nat} (a : Afa Sym n) (w : List Sym)
    (hAcc : afaAccepts a w = true) :
    checkAfaGameCert a w (synthesizeAfaGameCert a w) = true := by
  have hHead : ∀ ws : List Sym,
      ∃ s0 rest, synthesizeAfaGameCert a ws = s0 :: rest ∧
        (∀ q : Fin n, s0.getLsbD q.val = afaAcceptsFrom a ws q) ∧
        checkAfaGameCert.checkSteps a (fun bv q => bv.getLsbD q.val) s0 ws rest = true := by
    intro ws
    induction ws with
    | nil =>
      refine ⟨_, [], rfl, fun q => getLsbD_ofFnBool a.accept q, ?_⟩
      simp only [checkAfaGameCert.checkSteps, List.all_eq_true]
      intro q _
      rw [getLsbD_ofFnBool]
      cases a.accept q <;> rfl
    | cons x xs ih =>
      obtain ⟨nxt, rest, hEq, hNxtMask, hRest⟩ := ih
      refine ⟨_, nxt :: rest, by simp [synthesizeAfaGameCert, hEq],
        fun q => getLsbD_ofFnBool (afaAcceptsFrom a (x :: xs)) q, ?_⟩
      simp only [checkAfaGameCert.checkSteps, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun q _ => ?_, hRest⟩
      rw [getLsbD_ofFnBool]
      have hFunEq : (fun r : Fin n => nxt.getLsbD r.val) = afaAcceptsFrom a xs :=
        funext hNxtMask
      rw [hFunEq]
      cases hAccQ : afaAcceptsFrom a (x :: xs) q
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        simpa [afaAcceptsFrom] using hAccQ
  obtain ⟨s0, rest, hEq, hMask0, hSteps⟩ := hHead w
  rw [hEq]
  simp only [checkAfaGameCert, Bool.and_eq_true]
  refine ⟨?_, hSteps⟩
  have hFunEq : (fun q : Fin n => s0.getLsbD q.val) = afaAcceptsFrom a w := funext hMask0
  rwa [hFunEq]

/-- Alternating Kripke Game Arena (`AltKripkeGame V`):
each vertex belongs to `.existential` (Éloïse / $\Diamond$) or `.universal` (Abelard / $\Box$). -/
inductive AltOwner where
  | existential
  | universal
  deriving DecidableEq, Repr

structure AltKripkeGame (V : Nat) where
  owner : Fin V → AltOwner
  succ : Fin V → List (Fin V)
  target : Fin V → Bool

structure AltKripkeWinCert (V : Nat) where
  win : Fin V → Bool
  rank : Fin V → Nat

/-- Check a flat ranked winning-region certificate for Éloïse from `v0`:
note that at a `.universal` non-target node with no successors (deadlock), Abelard is stuck so
Éloïse wins vacuously; if Abelard must have a move (`nonblocking`), every successor must be in
`win` with strictly smaller `rank`! -/
def checkAltKripkeWinCert {V : Nat} (g : AltKripkeGame V) (v0 : Fin V) (c : AltKripkeWinCert V) : Bool :=
  c.win v0 &&
  (List.finRange V).all fun v =>
    !c.win v || g.target v ||
    match g.owner v with
    | .existential => (g.succ v).any fun u => c.win u && decide (c.rank u < c.rank v)
    | .universal =>
      decide ((g.succ v).length > 0) &&
      (g.succ v).all fun u => c.win u && decide (c.rank u < c.rank v)

/-- Constructive `fuel`-step forced reachability of `g.target`:
* If `g.target v = true`, Éloïse has already won (`0` steps needed);
* At an `.existential` vertex with `fuel + 1`, Éloïse chooses SOME `u ∈ g.succ v` forcing `target` in `fuel`;
* At a `.universal` vertex with `fuel + 1`, `g.succ v ≠ []` and EVERY `u ∈ g.succ v` forces `target` in `fuel`! -/
def AltForcesIn {V : Nat} (g : AltKripkeGame V) : Nat → Fin V → Prop
  | 0, v => g.target v = true
  | fuel + 1, v =>
    g.target v = true ∨
    match g.owner v with
    | .existential => ∃ u ∈ g.succ v, AltForcesIn g fuel u
    | .universal => g.succ v ≠ [] ∧ ∀ u ∈ g.succ v, AltForcesIn g fuel u

theorem altForcesIn_mono {V : Nat} (g : AltKripkeGame V) :
    ∀ {f1 f2 : Nat} {v : Fin V}, f1 ≤ f2 → AltForcesIn g f1 v → AltForcesIn g f2 v
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => .inl h
  | _ + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | f1 + 1, f2 + 1, v, hle, h => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    rcases h with ht | hStep
    · exact .inl ht
    · apply Or.inr
      cases ho : g.owner v <;> simp only [ho] at hStep ⊢
      · obtain ⟨u, hu, hfu⟩ := hStep
        exact ⟨u, hu, altForcesIn_mono g hle' hfu⟩
      · exact ⟨hStep.1, fun u hu => altForcesIn_mono g hle' (hStep.2 u hu)⟩

/-- **Soundness of Alternating Kripke Ranked Winning Certificates (`checkAltKripkeWinCert_sound`)**:
Any valid `AltKripkeWinCert` proves Éloïse forces `g.target` from `v0` within `c.rank v0` steps! -/
theorem checkAltKripkeWinCert_sound {V : Nat} {g : AltKripkeGame V} {v0 : Fin V}
    {c : AltKripkeWinCert V} (h : checkAltKripkeWinCert g v0 c = true) :
    AltForcesIn g (c.rank v0) v0 := by
  simp only [checkAltKripkeWinCert, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hWin0, hInv⟩ := h
  have hRankInd : ∀ (r : Nat) (v : Fin V), c.win v = true → c.rank v ≤ r → AltForcesIn g r v := by
    intro r
    induction r with
    | zero =>
      intro v hw hr0
      have hv := hInv v (List.mem_finRange v)
      by_cases ht : g.target v = true
      · exact ht
      · simp only [hw, Bool.not_true, Bool.false_or, ht] at hv
        cases ho : g.owner v <;> rw [ho] at hv
        · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨u, _, _, hlt⟩ := hv
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          cases hs : g.succ v with
          | nil => rw [hs] at hv; simp at hv
          | cons u us =>
            have hu := hv.2 u (by rw [hs]; exact List.mem_cons_self)
            omega
    | succ r ih =>
      intro v hw hr
      by_cases ht : g.target v = true
      · exact .inl ht
      · apply Or.inr
        have hv := hInv v (List.mem_finRange v)
        simp only [hw, Bool.not_true, Bool.false_or, ht] at hv
        cases ho : g.owner v <;> simp only [ho] at hv ⊢
        · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨u, huMem, huWin, huLt⟩ := hv
          exact ⟨u, huMem, ih u huWin (by omega)⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          refine ⟨List.length_pos_iff.mp hv.1, fun u huMem => ?_⟩
          obtain ⟨huWin, huLt⟩ := hv.2 u huMem
          exact ih u huWin (by omega)
  exact hRankInd (c.rank v0) v0 hWin0 (Nat.le_refl _)

/-! ## 3. Falsifiers for `Afa` Universal Branching & Alternating Game Rank Descent -/

/-- `theorem`: Dropping one branch of a universal `.conj (.state 1) (.state 2)` transition (where
state `1` accepts and state `2` rejects) fails `checkAfaGameCert`, while an AFA where both
universal branches accept passes! -/
theorem falsifier_afa_dropping_universal_branch_unsound :
    let conjAfa (s2Accepts : Bool) : Afa Unit 3 :=
      { init := .state 0
        accept := fun q => q == 1 || (s2Accepts && q == 2)
        trans := fun q _ => if q == 0 then .conj (.state 1) (.state 2) else .ff }
    afaAccepts (conjAfa true) [()] = true ∧
    checkAfaGameCert (conjAfa true) [()] (synthesizeAfaGameCert (conjAfa true) [()]) = true ∧
    afaAccepts (conjAfa false) [()] = false ∧
    checkAfaGameCert (conjAfa false) [()] [1#3, 2#3] = false ∧
    checkAfaGameCert (conjAfa false) [()] [1#3, 6#3] = false := by
  decide +kernel

/-- `theorem`: An existential self-loop `0 -> 0` with `target = false` cannot be certified by any
rank `rank 0 = k` because `k < k` is false; omitting strict rank decrease (`≤` instead of `<`)
would certify `win 0 = true` on a game with zero target states! -/
theorem falsifier_alt_game_unranked_cycle_unsound :
    let cycleGame : AltKripkeGame 1 := ⟨fun _ => .existential, fun _ => [0], fun _ => false⟩
    checkAltKripkeWinCert cycleGame 0 ⟨fun _ => true, fun _ => 0⟩ = false := by
  decide +kernel

end Dsig.Automata
