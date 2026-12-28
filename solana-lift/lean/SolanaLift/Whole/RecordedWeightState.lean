-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedPoint
import SolanaLift.LastProof.ProofInput

/-!
# All live front-end values preserved into `startState`

Every challenge and precomputed constant allocated before `openingG`
(`one`, `naught`, `zeta`, `beta`, `z`, `xi`, `powers`, `b64`, `b128`, `b256`,
`r`, `zh`, `kappa`, `a`, `r'`, `gamma`) sits below `(layoutOf p).x` and
apart from `claim`, so `claimSteps ++ openingSteps` leaves all of them intact.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist RowsSpec
open SolanaLift.LastProof.Front (hashSteps afterHash rowN hashN readN wireN ws)
open SolanaLift.LastProof.Sections (claimSteps openingSteps publicState claimState pubAt publicDigest)
open CommRingOps

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- All front-end challenges and constants needed by the weight calculation. -/
structure FrontValues (p : Plan) (name : List UInt64) (I : Bytes) (s : VSt) : Prop where
  one : s.elts cellsN = some CommRingOps.one
  naught : s.elts (cellsN + 24) = some CommRingOps.zero
  zeta : s.elts (cellsN + 48) = some (zetaC p name I)
  beta : s.elts (cellsN + 72) = some (betaC p name I)
  z : ∀ i, i < p.n → s.elts (cellsN + 120 + 24 * p.n + 24 * i) = some (zC p name I i)
  xi : ∀ i, i < 4 → s.elts (rowN p + 24 * i) = some (xiC (digCells p name I) i)
  powers : ∀ i, i < 64 → s.elts (rowsPowers p (rowN p) + 24 * i) = some (ringPow (betaC p name I) i)
  b64 : s.elts (rowsPowers p (rowN p) + 1536) = some (ringPow (betaC p name I) 64)
  b128 : s.elts (rowsPowers p (rowN p) + 1560) = some (ringPow (betaC p name I) 128)
  b256 : s.elts (rowsPowers p (rowN p) + 1584) = some (ringPow (betaC p name I) 256)
  r : ∀ i, i < p.k → s.elts (rowsR p (rowN p) + 24 * i) = some (rowsRC p I (digCells p name I) i)
  zh : ∀ i, i < p.n → s.elts (hashN p + 24 * i) = some (zhC p I (digRows p I (digCells p name I)) i)
  kappa : p.cols.isSome = true → ∀ i, i < 14 →
    s.elts (hashN p + 24 * p.n + 24 * i) = some (kappaC p I (digRows p I (digCells p name I)) i)
  a : ∀ i, i < p.k + 5 → s.elts (readN p + 24 + 24 * i) =
    some (sC p I (afterHash p I (digRows p I (digCells p name I))) i)
  r2 : ∀ i, i < p.k → s.elts (wireN p + 24 + 24 * i) =
    some (r2C p I (digReads p I (afterHash p I (digRows p I (digCells p name I)))) i)
  gamma : s.elts (pubAt p) = some (Front.coins p name I).gamma

private theorem hash_section_vals (E : Env) (I : Bytes) (p : Plan) (σ : VSt) (d : List UInt8)
    (h1 : σ.elts cellsN = some (natToRing 1)) (h0 : σ.elts (cellsN + 24) = some (natToRing 0))
    (hd : σ.dig = d) (hk : p.k ≤ 19) (hf : colAddr p + 24 ≤ 2 ^ 64) :
    let σ' := runS (Step.val E I) (hashSteps p) σ
    σ'.dig = afterHash p I d ∧
    (∀ i, i < p.n → σ'.elts (hashN p + 24 * i) = some (zhC p I d i)) ∧
    (p.cols.isSome = true → ∀ i, i < 14 →
      σ'.elts (hashN p + 24 * p.n + 24 * i) = some (kappaC p I d i)) ∧
    (∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → (x + 24 ≤ hashN p ∨ input ≤ x) →
      x < hashAddr p → σ'.elts x = σ.elts x) := by
  have := RowsSpec.heap_eq
  have := RowsSpec.input_eq
  have hN : hashN p = heap + 128 + 24 * (2 * (11 + p.k) + 14) + 24 * (2 * p.k + 89) := rfl
  have hc : Front.claim = heap + 128 + 96 := rfl
  have ho : cellsN = heap + 128 := rfl
  have hr : hashRooms p = p.n + 14 + (p.n + 94) := rfl
  have hn : p.n = 11 + p.k := rfl
  obtain ⟨a, b, c⟩ := hash_section E I p cellsN (cellsN + 24) Front.claim (hashN p) (fParts p) d σ hd h1 h0
    (by unfold Room; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf (by omega)
  dsimp only
  change (runV E I (hashSteps p) σ).dig = _ ∧
    (∀ i, i < p.n → (runV E I (hashSteps p) σ).elts (hashN p + 24 * i) = some (zhC p I d i)) ∧
    (p.cols.isSome = true → ∀ i, i < 14 →
      (runV E I (hashSteps p) σ).elts (hashN p + 24 * p.n + 24 * i) = some (kappaC p I d i)) ∧
    (∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → (x + 24 ≤ hashN p ∨ input ≤ x) →
      x < hashAddr p → (runV E I (hashSteps p) σ).elts x = σ.elts x)
  unfold hashSteps afterHash
  generalize Step.val E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) Front.claim (hashN p))) σ = t at a b c ⊢
  cases hcol : p.cols.isSome with
  | false =>
    rw [c hcol]
    exact ⟨a.digest, a.zh, by simp, fun x hx hy hz => a.frame x hx (by omega) hz⟩
  | true =>
    have u := b hcol
    have hcolA : input ≤ colAddr p := by
      have := hashAddr_ge p; have := colAddr_eq p; omega
    refine ⟨u.digest, fun i hi => ?_, fun _ => u.kappa, fun x hx hy hz => ?_⟩
    · rw [u.frame _ (.inl (by omega)) (.inl (by omega))]
      exact a.zh i hi
    · have := colAddr_eq p
      rw [u.frame x (by omega) (by omega)]
      exact a.frame x hx (by omega) hz

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
/-- Recover all front-end challenges and constants in `runV E I (Sections.steps p name) (initV I)`. -/
theorem front_values_steps (p : Plan) (hp : Front.Layout p) (name : List UInt64) (hn : name.length = 4)
    (E : Env) (I : Bytes) :
    FrontValues p name I (runV E I (Sections.steps p name) (initV I)) := by
  obtain ⟨hk5, hk, hnch, hcap, hf1, hf2, hf3, hf4, hf5⟩ := hp
  have := RowsSpec.heap_eq
  have := RowsSpec.input_eq
  have hC : cellsN = heap + 128 := rfl
  have hCl : Front.claim = cellsN + 96 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hRp : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have ha : input ≤ rowsAddr p := by have : proofAt = input + 472 := rfl; unfold rowsAddr; omega
  have hb : hashAddr p = rowsAddr p + 4 * 24 * p.k + 20 * 24 := by
    unfold hashAddr rowsAddr Plan.hashAt Plan.fe Plan.rowValues; omega
  have hc : input ≤ readsAddr p := by have : proofAt = input + 472 := rfl; unfold readsAddr; omega
  have hw : input ≤ ws p := by unfold ws; omega
  have hwA : input ≤ wiresAddr p := by have : proofAt = input + 472 := rfl; unfold wiresAddr; omega
  have aO : RoomA cellsN := by unfold RoomA; omega
  have aC : Room Front.claim 24 := by unfold Room; omega
  simp only [Sections.steps, Front.steps, runV_eq, runS_append]
  have h1 := cells_vals (flat_val E I) p name cellsN (initV I)
    (runS (Step.val E I) (cellsSteps p name) (initV I)) hn hcap hf1 (Nat.le_refl _) (by change rowN p ≤ input; omega) rfl
  generalize runS (Step.val E I) (cellsSteps p name) (initV I) = s1 at h1 ⊢
  have h2 := rows_vals (flat_val E I) p (Front.start p) (digCells p name I) (betaC p name I) Front.claim (rowN p) s1 _
    (by unfold RoomA; omega) (by unfold rowsRooms; omega) aO
    (by change cellsN + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 24); unfold RoomA; omega)
    (by change cellsN + 24 + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 72); unfold RoomA; omega)
    (by change cellsN + 72 + 24 ≤ rowN p; omega) (by unfold RoomA; omega) (by omega)
    (by change Front.claim ≠ cellsN; omega) (by change Front.claim ≠ cellsN + 24; omega)
    hf2 h1.dig h1.one h1.naught h1.beta rfl
  generalize runS (Step.val E I) (rowsL p (Front.start p) proofAt Front.claim (rowN p)) s1 = s2 at h2 ⊢
  have one2 : s2.elts cellsN = some (natToRing 1) := by
    rw [h2.frame _ (.inl aO) (.inl (by omega)) (by omega) (.inl (by omega))]; exact h1.one
  have zero2 : s2.elts (cellsN + 24) = some (natToRing 0) := by
    rw [h2.frame _ (.inl (by unfold RoomA; omega)) (.inl (by omega)) (by omega) (.inl (by omega))]; exact h1.naught
  obtain ⟨d3, zh3, kap3, x3⟩ := hash_section_vals E I p s2 (digRows p I (digCells p name I)) one2 zero2 h2.dig hk hf3
  generalize runS (Step.val E I) (hashSteps p) s2 = s3 at d3 zh3 kap3 x3 ⊢
  have rd3 : ∀ t i, t < 4 → i < 3 → input ≤ Front.rd p t i ∧ s3.elts (Front.rd p t i) = some (rdRows p I t i) := by
    intro t i ht hi
    have e : Front.rd p t i = rowsAddr p + 96 * p.k + 24 * (3 * t + i) := rfl
    refine ⟨by omega, ?_⟩
    rw [x3 _ (by omega) (by omega) (by omega)]
    have z := h2.sent (4 * p.k + (3 * t + i)) (by omega)
    rw [show rowsAddr p + 24 * (4 * p.k + (3 * t + i)) = Front.rd p t i by omega] at z
    exact z
  have h4 := reads_vals (flat_val E I) p _ (Front.rd p) (rdRows p I) (readN p) Front.claim s3 _ hnch hf4 aC
    (by omega) (by unfold readsRooms; omega) rd3 d3 rfl
  generalize runS (Step.val E I) (readsL p proofAt Front.claim (Front.rd p) (readN p)) s3 = s4 at h4 ⊢
  have one4 : s4.elts cellsN = some (natToRing 1) := by
    rw [h4.frame _ (by omega) (.inl (by omega)) (.inl (by omega)), x3 _ (by omega) (by omega) (by omega)]
    exact one2
  have r4 : ∀ i, i < p.k → s4.elts (rowsR p (rowN p) + 24 * i) = some (rowsRC p I (digCells p name I) i) := by
    intro i hi
    rw [h4.frame _ (by omega) (.inl (by omega)) (.inl (by omega)), x3 _ (by omega) (by omega) (by omega)]
    exact h2.r i hi
  have w4 : ∀ t, t < 4 → s4.elts (ws p + 24 * t) = some (wReads p I t) := by
    intro t ht
    have z := h4.sent (2 * (p.k + 5) + t) (by omega)
    rw [show readsAddr p + 24 * (2 * (p.k + 5) + t) = ws p + 24 * t by unfold ws; omega] at z
    exact z
  have h5 := wires_vals (flat_val E I) p _ (wReads p I) (rowsRC p I (digCells p name I)) cellsN Front.claim
    (rowsR p (rowN p)) (ws p) (wireN p) s4 _ hnch hf5 (by omega) (by omega) (by omega) (by omega)
    (by unfold wiresRooms; omega) hw one4 r4 w4 h4.dig rfl
  generalize runS (Step.val E I) (wiresL p proofAt cellsN Front.claim (rowsR p (rowN p)) (ws p) (wireN p)) s4 = s5 at h5 ⊢
  have keep25 : ∀ x, rowN p ≤ x → x + 24 ≤ hashN p → s5.elts x = s2.elts x := by
    intro x hx hy
    rw [h5.frame x (by omega) (.inl (by omega)) (.inl (by omega)),
      h4.frame x (by omega) (.inl (by omega)) (.inl (by omega)),
      x3 x (by omega) (.inl hy) (by omega)]
  have q : PubVals I (publicDigest p name I) (betaC p name I) (xiC (digCells p name I)) (pubAt p)
      s5 (runS (Step.val E I) (Sections.publicSteps p) s5) := by
    refine pub_vals (flat_val E I) (rowN p) (rowsPowers p (rowN p))
      (rowsPowers p (rowN p) + 1560) (rowsPowers p (rowN p) + 1584) (pubAt p)
      _ _ _ s5 _ rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      h5.dig ?_ ?_ ?_ ?_
    · intro i hi; rw [keep25 _ (by omega) (by omega)]; exact h2.xi i hi
    · intro i hi; rw [keep25 _ (by omega) (by omega)]; exact h2.powers i hi
    · rw [keep25 _ (by omega) (by omega)]; exact h2.b128
    · rw [keep25 _ (by omega) (by omega)]; exact h2.b256
  generalize runS (Step.val E I) (Sections.publicSteps p) s5 = s6 at q ⊢
  -- Frame helpers from s1, s2, s3, s4, s5 to s6
  have k56 : ∀ x, x + 24 ≤ pubAt p → s6.elts x = s5.elts x := fun x hx => q.frame x (.inl hx)
  have k46 : ∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → x + 24 ≤ wireN p → s6.elts x = s4.elts x := by
    intro x hc hx
    rw [k56 x (by omega), h5.frame x hc (.inl hx) (.inl (by omega))]
  have k36 : ∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → x + 24 ≤ readN p → s6.elts x = s3.elts x := by
    intro x hc hx
    rw [k46 x hc (by omega), h4.frame x hc (.inl hx) (.inl (by omega))]
  have k26 : ∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → x + 24 ≤ hashN p → s6.elts x = s2.elts x := by
    intro x hc hx
    rw [k36 x hc (by omega), x3 x hc (.inl hx) (by omega)]
  have k16 : ∀ x, (x + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ x) → x + 24 ≤ rowN p →
      RowsSpec.Tracked x → s6.elts x = s1.elts x := by
    intro x hc hx ht
    rw [k26 x hc (by omega), h2.frame x ht (.inl hx) (by omega) (.inl (by omega))]
  have tr_heap : ∀ x, cellsN ≤ x → x + 24 ≤ rowN p → x % 24 = 8 → RowsSpec.Tracked x := fun x hlo hhi hmod =>
    .inl (by unfold RoomA; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k16 cellsN (by omega) (by omega) (tr_heap _ (by omega) (by omega) (by omega)), h1.one, natToRing_one]
  · rw [k16 (cellsN + 24) (by omega) (by omega) (tr_heap _ (by omega) (by omega) (by omega)), h1.naught]; rfl
  · rw [k16 (cellsN + 48) (by omega) (by omega) (tr_heap _ (by omega) (by omega) (by omega)), h1.zeta]
  · rw [k16 (cellsN + 72) (by omega) (by omega) (tr_heap _ (by omega) (by omega) (by omega)), h1.beta]
  · intro i hi
    have hn : p.n = 11 + p.k := rfl
    rw [k16 _ (by omega) (by omega) (tr_heap _ (by omega) (by omega) (by omega))]
    exact h1.z i hi
  · intro i hi; rw [k26 _ (by omega) (by omega)]; exact h2.xi i hi
  · intro i hi; rw [k26 _ (by omega) (by omega)]; exact h2.powers i hi
  · rw [k26 _ (by omega) (by omega)]; exact h2.b64
  · rw [k26 _ (by omega) (by omega)]; exact h2.b128
  · rw [k26 _ (by omega) (by omega)]; exact h2.b256
  · intro i hi; rw [k26 _ (by omega) (by omega)]; exact h2.r i hi
  · intro i hi; rw [k36 _ (by omega) (by unfold Plan.n at hi; omega)]; exact zh3 i hi
  · intro hcol i hi; rw [k36 _ (by omega) (by unfold Plan.n; omega)]; exact kap3 hcol i hi
  · intro i hi; rw [k46 _ (by omega) (by omega)]; exact h4.s i hi
  · intro i hi; rw [k56 _ (by omega)]; exact h5.r2 i hi
  · exact q.gamma

/-! ## Preserving `FrontValues` through `claimSteps ++ openingSteps` -/

private def keepsBelow (c stop : Nat) : Step → Bool
  | .op _ d .. | .round _ _ d .. | .word d .. | .number d .. | .copy d ..
  | .challenge d | .dot d .. => decide (d = c ∨ stop ≤ d)
  | .canon d .. | .eqTable d .. | .monomials d ..
  | .shift _ d .. | .eqPowers d .. => decide (stop ≤ d)
  | .queries _ _ _ _ _ w sec =>
    decide (stop ≤ w.drawn ∧ stop ≤ w.nodes ∧ stop ≤ w.values ∧ stop ≤ w.points ∧
      stop ≤ (match sec with | none => stop | some f => f.nodes))
  | .part .. => false
  | _ => true

private theorem keepsBelow_step (E : Env) (I : Bytes) {c stop z : Nat}
    (hc : z + 24 ≤ c ∨ c + 24 ≤ z) (hz : z + 24 ≤ stop)
    (st : Step) (h : keepsBelow c stop st = true) (s : VSt) :
    (Step.val E I st s).elts z = s.elts z := by
  cases st with
  | part _ _ => simp [keepsBelow] at h
  | queries _ _ _ _ _ w sec =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1, queriesVal, VSt.putWords, VSt.putMany, VSt.clear, VSt.need_elts, VSt.fact_elts]
    rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    cases sec with
    | none =>
      simp only
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    | some f =>
      simp only at h ⊢
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  | eqTable d _ n =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1, VSt.putMany, VSt.need_elts]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | monomials d _ n =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1, VSt.putMany, VSt.need_elts]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | canon d _ =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1, VSt.known, VSt.need_elts]
    rw [ite_eq_right (by omega)]
  | shift _ d _ _ _ =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1]
    rw [VSt.put_far _ _ (by omega), VSt.put_far _ _ (by omega)]
    rfl
  | _ =>
    simp only [keepsBelow, decide_eq_true_eq] at h
    simp only [Step.val, Step.val1]
    try first | rfl | exact VSt.put_far _ _ (by omega)

private theorem keepsBelow_run (E : Env) (I : Bytes) {c stop z : Nat}
    (hc : z + 24 ≤ c ∨ c + 24 ≤ z) (hz : z + 24 ≤ stop)
    (l : List Step) (h : l.all (keepsBelow c stop) = true) (s : VSt) :
    (runV E I l s).elts z = s.elts z := by
  induction l generalizing s with
  | nil => rfl
  | cons st l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    change (runV E I l (Step.val E I st s)).elts z = _
    rw [ih h.2, keepsBelow_step E I hc hz st h.1]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
private theorem claim_opening_keepsBelow {p : Plan} (hp : ClosingFrame.Listed p) :
    (claimSteps p ++ openingSteps p).all (keepsBelow Front.claim (layoutOf p).x) = true := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  generalize p.cols = cols
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a, b⟩ <;> kernel_rfl

/-- All front-end challenges and constants survive into `startState p cap I`. -/
theorem startState_frontValues {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes) :
    FrontValues p (circuitName p cap) I (startState p cap I) := by
  have lay := ClosingFrame.layout p hp
  have hv := front_values_steps p lay (circuitName p cap)
    (by simp [circuitName]) (envOf p cap false) I
  have heq : startState p cap I =
      runV (envOf p cap false) I (claimSteps p ++ openingSteps p)
        (runV (envOf p cap false) I (Sections.steps p (circuitName p cap)) (initV I)) := by
    unfold startState claimState publicState
    obtain ⟨tail, h⟩ := Sections.emitted p cap lay.2.2.1
    rw [h, List.take_left]
    simp only [runV_eq, runS_append]
  have hkeep (z : Nat) (hc : z + 24 ≤ Front.claim ∨ Front.claim + 24 ≤ z)
      (hz : z + 24 ≤ (layoutOf p).x) :
      (startState p cap I).elts z = (runV (envOf p cap false) I (Sections.steps p (circuitName p cap)) (initV I)).elts z := by
    rw [heq]
    exact keepsBelow_run _ _ hc hz _ (claim_opening_keepsBelow hp) _
  have hCl : Front.claim = cellsN + 96 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hRp : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hX : (layoutOf p).x = pubAt p + 528 := rfl
  have hn : p.n = 11 + p.k := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkeep _ (by omega) (by omega)]; exact hv.one
  · rw [hkeep _ (by omega) (by omega)]; exact hv.naught
  · rw [hkeep _ (by omega) (by omega)]; exact hv.zeta
  · rw [hkeep _ (by omega) (by omega)]; exact hv.beta
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.z i hi
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.xi i hi
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.powers i hi
  · rw [hkeep _ (by omega) (by omega)]; exact hv.b64
  · rw [hkeep _ (by omega) (by omega)]; exact hv.b128
  · rw [hkeep _ (by omega) (by omega)]; exact hv.b256
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.r i hi
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.zh i hi
  · intro hcol i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.kappa hcol i hi
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.a i hi
  · intro i hi; rw [hkeep _ (by omega) (by omega)]; exact hv.r2 i hi
  · rw [hkeep _ (by omega) (by omega)]; exact hv.gamma

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.front_values_steps
  SolanaLift.LastProof.OpeningRun.Weight.startState_frontValues
