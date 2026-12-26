-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.ProofInput
import SolanaLift.LastProof.OpeningChecks

/-!
# The opening transcript of an emitted verifier

The opening starts at the emitted public claim and transcript digest.
Each recorded query reads rows from the commitments at the generated
addresses. A changed payload gives a collision on paths to the same cap.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open OpenSpec (Lay openSt roundL openL placesOf secOf oodAt rNext layOf)
open Opening (Phase Msg Coin)
open OracleView (Words Message decode)
open Sections (claimState claimSteps openingSteps pubAt)

set_option autoImplicit false

def layoutOf (p : Plan) : Lay := layOf p (pubAt p + 528)

noncomputable def oracle (p : Plan) (I : Bytes) := words p (layoutOf p) I

noncomputable def atQuery (p : Plan) (cap : ByteArray) (I : Bytes) (i : Nat) :=
  stateAt p (layoutOf p) Front.claim i (envOf p cap false) I (claimState p cap I)

noncomputable def trOf (p : Plan) (cap : ByteArray) (I : Bytes) :=
  OracleView.transcript p (circuitName p cap) I (oracle p I)

def collisionAt (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  Clash p (layoutOf p) Front.claim (envOf p cap false) I (claimState p cap I)

section
attribute [local irreducible] runV mainSteps

/-- The opening we analyze runs in the emitted program, starting from
the very state that produced the combined public claim. -/
theorem opening_checked {p : Plan} {cap : ByteArray} {I : Bytes} (hp : Front.Layout p)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    let s := claimState p cap I
    let y := runV (envOf p cap false) I (openingSteps p) s
    y.ok ∧ y.facts ∧ s.elts Front.claim = some (OracleView.value p (circuitName p cap) I) ∧
      s.dig = Sections.publicDigest p (circuitName p cap) I := by
  obtain ⟨tail, he⟩ := Sections.opening_prefix p cap hp.2.2.1
  rw [he] at ok hf
  have good := runV_append_ok _ _ _ _ _ ok
  have facts := runV_append_facts _ _ _ _ _ hf
  obtain ⟨_, dig, _, claim⟩ := Sections.claim_vals p hp cap I
  refine ⟨?_, ?_, claim, dig⟩
  all_goals
    rw [Sections.claimState_eq p cap I hp.2.2.1, he, List.append_assoc, List.take_left]
    simp only [runV_eq, runS_append] at good facts ⊢
    assumption

attribute [local irreducible] claimState stateAt words

/-- The input selects the query coin and each committed row of the
decoded transcript, even for programs with cuts between query rounds. -/
theorem emitted_queries {p : Plan} {cap : ByteArray} {I : Bytes} (hp : Front.Layout p)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨ ∀ i, i < p.rounds.length →
      let s := atQuery p cap I i
      let x := position p i (indexAddr p i) I s.dig
      ((trOf p cap I)[(beforeQuery p i).length]?).map Prod.snd =
        some (.q 0 ((List.range (p.rounds[i]!).t).map x)) ∧
      ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k →
        (oracle p I i (x q)).getD b CommRingOps.zero =
          symOf p i (indexAddr p i) (viewMem I s) q b := by
  obtain ⟨good, facts, _, dig⟩ := opening_checked (p := p) (cap := cap) (I := I) hp ok hf
  unfold openingSteps at good facts
  rcases generated_words (p := p) (E := envOf p cap false) rfl good facts with c | bound
  · exact .inl c
  right
  intro i hi
  refine ⟨?_, (bound i hi).2⟩
  have drawn := queried_transcript (p := p) (E := envOf p cap false) rfl good facts (oracle p I) i hi
  rw [dig] at drawn
  exact drawn

/-- A different sequence of positions, or a nonzero proof-of-work
residue, cannot be attributed to the emitted query. -/
#tooth tooth_wrong_draw : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}, Front.Layout p →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    ∀ i, i < p.rounds.length → ∀ work places,
    ((trOf p cap I)[(beforeQuery p i).length]?).map Prod.snd = some (.q work places) →
    work = 0 ∧ places = (List.range (p.rounds[i]!).t).map
      (position p i (indexAddr p i) I (atQuery p cap I i).dig) := by
  intro p cap I hp ok hf i hi work places mutated
  obtain ⟨good, facts, _, dig⟩ := opening_checked (p := p) (cap := cap) (I := I) hp ok hf
  unfold openingSteps at good facts
  have drawn := queried_transcript (p := p) (E := envOf p cap false) rfl good facts (oracle p I) i hi
  rw [dig] at drawn
  exact Coin.q.inj (Option.some.inj (mutated.symm.trans drawn))

end

/-- The first query of the emitted program uses both caps. Its second
cap is at the byte immediately after the loaded root table. -/
theorem first_caps (p : Plan) (I : Bytes) :
    let C := capsAt p 0 (capAddr p (layoutOf p) 0) (secOf rootTable.size (layoutOf p) 0) I
    C.first.nodes = chunks I proofAt (2 ^ (p.rounds[0]!).cap) ∧
      C.second = some ⟨chunks I 224 (2 ^ p.fixed.cap), p.ownFixed + p.fixed.m⟩ := by
  rw [rootTable_size]
  exact ⟨rfl, rfl⟩

/-! ## Running the decoded phases -/

def play (p : Plan) (I : Bytes) (W : Words) (ps : List Phase) (d : Block) (s : Opening.VSt Ext) :=
  (ps.zip (decode p I W ps d)).foldl (fun u pm => Opening.vstep p OracleView.roots u pm.1 pm.2.1 pm.2.2) s

theorem play_append (p : Plan) (I : Bytes) (W : Words) (a b : List Phase) (d : Block) (s : Opening.VSt Ext) :
    play p I W (a ++ b) d s = play p I W b (after p I W a d) (play p I W a d s) := by
  unfold play
  rw [decode_append, List.zip_append (decode_length p I W a d).symm, List.foldl_append]

def alphas (p : Plan) (i : Nat) (I : Bytes) (d : Block) (k : Nat) : List Ext :=
  (List.range k).map fun j => coinOf (rDig I (proofAt + p.roundAt i) 2 d (j + 1))

theorem folded (p : Plan) (i : Nat) (I : Bytes) (W : Words) (d : Block) (s : Opening.VSt Ext) (k : Nat) :
    let ps := (List.range k).map (Phase.fold i)
    let u := play p I W ps d s
    after p I W ps d = rDig I (proofAt + p.roundAt i) 2 d k ∧
      u.alpha = s.alpha ++ alphas p i I d k ∧ u.word = s.word ∧ u.ok = s.ok := by
  induction k with
  | zero => simp [after, play, alphas, rDig]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, after_append, play_append, ih.1]
    simp only [List.map_cons, List.map_nil]
    refine ⟨rfl, ?_, ih.2.2.1, ih.2.2.2⟩
    change (play p I W ((List.range k).map (Phase.fold i)) d s).alpha ++
      [coinOf (rDig I (proofAt + p.roundAt i) 2 d (k + 1))] = _
    rw [ih.2.1, alphas, alphas, List.range_succ (n := k), List.map_append, List.append_assoc]
    rfl

private theorem fold_elts (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes) (σ : VSt)
    (sep : claim + 24 ≤ L.x) (k : Nat) :
    let t := runV E I (foldCode p L claim i k) σ
    t.dig = rDig I (proofAt + p.roundAt i) 2 σ.dig k ∧
    ∀ j, j < k → t.elts (L.x + 24 * (p.bound i + j)) =
      some (coinOf (rDig I (proofAt + p.roundAt i) 2 σ.dig (j + 1))) := by
  induction k with
  | zero => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have step : foldCode p L claim i (k + 1) = foldCode p L claim i k ++
        [.take (proofAt + p.roundAt i + 48 * k) 48, .challenge (L.x + 24 * (p.bound i + k)),
          .round fRound2 2 claim (proofAt + p.roundAt i + 48 * k) (L.x + 24 * (p.bound i + k))] := by
      simp [foldCode, List.range_succ, List.flatMap_append]
    dsimp only at ih ⊢
    rw [step, runV_eq, runS_append, ← runV_eq E I (foldCode p L claim i k) σ]
    generalize runV E I (foldCode p L claim i k) σ = t at ih ⊢
    simp only [runS_cons, runS_nil, Step.val, Step.val1, VSt.put_dig, VSt.need_dig]
    refine ⟨by rw [ih.1]; rfl, ?_⟩
    intro j hj
    rw [VSt.put_far _ _ (.inr (by omega))]
    simp only [VSt.need_elts]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [VSt.put_far _ _ (.inl (by omega))]
      exact ih.2 _ hj
    · rw [VSt.put_self, ih.1]
      rfl


private theorem prior (p : Plan) (i : Nat) (hi : i < p.rounds.length) :
    p.bound (i + 1) = p.bound i + (p.rounds[i]!).k := by
  simp only [Plan.bound, List.take_add_one, List.getElem?_eq_getElem hi,
    getElem!_pos p.rounds i hi, Option.toList_some, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem through_eq (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (sep : claim + 24 ≤ L.x) (b : Nat) (hb : b < 2 ^ (p.rounds[i]!).k) :
    (runV E I (throughFolds p L claim i) σ).elts (L.table + 24 * b) =
      some (eqTab (alphas p i I σ.dig (p.rounds[i]!).k) b) := by
  let s := Step.val E I (.canon (proofAt + p.roundAt i) (2 * (p.rounds[i]!).k)) σ
  let t := runV E I (foldCode p L claim i (p.rounds[i]!).k) s
  have vals := (fold_elts p L claim i E I s sep (p.rounds[i]!).k).2
  have e : (List.range (p.rounds[i]!).k).map (fun j => t.val (L.x + 24 * p.bound i + 24 * j)) =
      alphas p i I σ.dig (p.rounds[i]!).k := by
    apply List.map_congr_left
    intro j hj
    rw [show L.x + 24 * p.bound i + 24 * j = L.x + 24 * (p.bound i + j) by omega]
    exact VSt.val_of _ (vals j (List.mem_range.mp hj))
  have tbl := (RowsSpec.eqTable_val E I L.table (L.x + 24 * p.bound i) (p.rounds[i]!).k t).1 b hb
  rw [e] at tbl
  rw [throughFolds, runV_eq, runS_append, runS_append, runS_cons, runS_nil, runS_cons, runS_nil]
  exact tbl

private theorem last_inputs {p : Plan} {L : Lay} {claim i : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (sep : claim + 24 ≤ L.x) (last : i + 1 = p.rounds.length) (W : Words) :
    let s := stateAt p L claim i E I σ
    let a := alphas p i I (after p I W (previous p i) σ.dig) (p.rounds[i]!).k
    (∀ b, b < 2 ^ (p.rounds[i]!).k → s.val (L.table + 24 * b) = eqTab a b) ∧
    ∀ j, j < 2 ^ p.fin → s.val (finalAddr p L i + 24 * j) = elt I (rNext p proofAt i + 24 * j) := by
  have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
  obtain ⟨tail, he⟩ := query_prefix p L claim i (by omega)
  rw [he] at ok
  have before := runV_append_ok _ _ _ _ _ (runV_append_ok _ _ _ _ _ ok)
  have through := runV_append_ok _ _ _ _ _ before
  let u := runV E I (earlier p L claim i) σ
  let t := runV E I (throughFolds p L claim i) u
  have good : t.ok := by
    rw [runV_eq, runS_append] at through
    exact through
  have room : Room L.table (24 * 2 ^ (p.rounds[i]!).k) := by
    unfold t throughFolds at good
    rw [runV_eq, runS_append, runS_cons, runS_nil] at good
    exact good.2.1
  have vals : (stateAt p L claim i E I σ).elts =
      (t.known I (rNext p proofAt i) (2 ^ p.fin)).elts := by
    unfold t u stateAt beforeDraw
    rw [sr]
    simp only [runV_eq, runS_append]
    rfl
  dsimp only
  rw [← previous_digest p L claim i E I σ W env]
  constructor
  · intro b hb
    apply VSt.val_of
    rw [vals, VSt.known_out _ _ _ _ _ (.inl ?_)]
    · exact through_eq p L claim i E I u sep b hb
    · have lower : input ≤ proofAt := by decide
      unfold rNext
      have := room.2
      omega
  · intro j hj
    have fin : finalAddr p L i = rNext p proofAt i := by rw [finalAddr, openSt, sr]
    rw [fin]
    apply VSt.val_of
    rw [vals]
    exact VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)


def finalCoeffs (p : Plan) (I : Bytes) (i : Nat) : List Ext :=
  (List.range (2 ^ p.fin)).map fun j => elt I (rNext p proofAt i + 24 * j)

/-- The last query's polynomial check, on the exact table, positions and
challenges derived from the transcript. -/
theorem last_values {p : Plan} {L : Lay} {claim i : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (sep : claim + 24 ≤ L.x) (roots : LoadedRoots I) (last : i + 1 = p.rounds.length)
    (hc : ¬ Clash p L claim E I σ) :
    let s := stateAt p L claim i E I σ
    let W := words p L I
    let a := alphas p i I (after p I W (previous p i) σ.dig) (p.rounds[i]!).k
    ∀ q, q < (p.rounds[i]!).t →
      let x := position p i (indexAddr p i) I s.dig q
      evalRow p i (capAddr p L i) (secOf rootTable.size L i) I a x =
        UniPoly.evalCoeffs (finalCoeffs p I i) (ringPow (OracleView.roots (p.rounds[i]!).D) x) := by
  have hi : i < p.rounds.length := by omega
  obtain ⟨good, facts, _⟩ := checked_prefix env ok hf i hi
  obtain ⟨tab, final⟩ := last_inputs env ok sep last (words p L I)
  let s := stateAt p L claim i E I σ
  have table : (List.range (2 ^ p.fin)).map (fun j => s.val (finalAddr p L i + 24 * j)) = finalCoeffs p I i :=
    List.map_congr_left fun j hj => final j (List.mem_range.mp hj)
  have checks := (checked_queries roots good facts _ tab).resolve_left (fun e => hc ⟨i, hi, e⟩)
  dsimp only
  intro q hq
  rw [← table]
  exact (checks q hq).2.2 last

def draws (p : Plan) (i : Nat) (I : Bytes) (s : VSt) : List Nat :=
  (List.range (p.rounds[i]!).t).map (position p i (indexAddr p i) I s.dig)

private theorem rows_valid (p : Plan) (L : Lay) (i : Nat) (I : Bytes) (s : VSt) :
    (draws p i I s).all (fun x => decide (x < 2 ^ (p.rounds[i]!).D) &&
      decide ((words p L I i x).length = 2 ^ (p.rounds[i]!).k)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  have hx : position p i (indexAddr p i) I s.dig q < 2 ^ (p.rounds[i]!).D :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [hx, decide_true, words, word, symbols, List.length_map, List.length_range, Bool.and_self]

private theorem coefficients_agree {p : Plan} {L : Lay} {claim i : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (sep : claim + 24 ≤ L.x) (roots : LoadedRoots I) (last : i + 1 = p.rounds.length)
    (hc : ¬ Clash p L claim E I σ) :
    let s := stateAt p L claim i E I σ
    let W := words p L I
    let a := alphas p i I (after p I W (previous p i) σ.dig) (p.rounds[i]!).k
    let xs := draws p i I s
    let vals := xs.map (evalRow p i (capAddr p L i) (secOf rootTable.size L i) I a)
    let pts := xs.map (ringPow (OracleView.roots (p.rounds[i]!).D))
    (List.range xs.length).all (fun q => decide
      (vals.getD q CommRingOps.zero = UniPoly.evalCoeffs (finalCoeffs p I i) (pts.getD q CommRingOps.zero))) = true := by
  dsimp only
  apply List.all_eq_true.mpr
  intro q hq
  have h : q < (p.rounds[i]!).t := by simpa [draws] using List.mem_range.mp hq
  simp only [draws, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some, decide_eq_true_eq]
  exact last_values env ok hf sep roots last hc q h

private theorem query_decoded {p : Plan} {L : Lay} {claim i : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (hi : i < p.rounds.length) :
    let W := words p L I
    let m := (OracleView.read p I W (after p I W (beforeQuery p i) σ.dig) (.query i)).1
    m.2 = .q 0 (draws p i I (stateAt p L claim i E I σ)) ∧
    m.1 = if i + 1 < p.rounds.length then .val (elt I (OpenSpec.rValue p proofAt i))
          else .final (finalCoeffs p I i) := by
  refine ⟨?_, ?_⟩
  · rw [query_draw p L claim i E I σ _ env, (checked_prefix env ok hf i hi).2.2]
    rfl
  · by_cases next : i + 1 < p.rounds.length
    · simp only [OracleView.read, List.getElem?_eq_getElem next, next, ↓reduceIte]
    · have hn : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
      simp only [OracleView.read, hn, next, ↓reduceIte, finalCoeffs]

private theorem query_ok {p : Plan} {L : Lay} {claim i : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (sep : claim + 24 ≤ L.x) (roots : LoadedRoots I) (hi : i < p.rounds.length)
    (hc : ¬ Clash p L claim E I σ) (u : Opening.VSt Ext) (hu : u.ok = true)
    (hw : u.word = words p L I i)
    (ha : (u.alpha.drop (p.bound i)).take (p.rounds[i]!).k =
      alphas p i I (after p I (words p L I) (previous p i) σ.dig) (p.rounds[i]!).k) :
    let W := words p L I
    let v := play p I W [.query i] (after p I W (beforeQuery p i) σ.dig) u
    v.ok = true ∧ v.alpha = u.alpha ∧ v.next = u.next := by
  obtain ⟨coin, msg⟩ := query_decoded env ok hf hi
  let d := after p I (words p L I) (beforeQuery p i) σ.dig
  let m := (OracleView.read p I (words p L I) d (.query i)).1
  let v := Opening.vstep p OracleView.roots u (.query i) m.1 m.2
  change v.ok = true ∧ v.alpha = u.alpha ∧ v.next = u.next
  change m.1 = _ at msg
  change m.2 = _ at coin
  have len : (draws p i I (stateAt p L claim i E I σ)).length = (p.rounds[i]!).t := by
    rw [draws, List.length_map, List.length_range]
  unfold v
  rw [msg, coin]
  by_cases next : i + 1 < p.rounds.length
  · have hn : i + 1 ≠ p.rounds.length := by omega
    simp only [next, ↓reduceIte, Opening.vstep, hn, hw, hu, len, rows_valid, decide_true,
      decide_false, Bool.and_true, true_and]
  · have last : i + 1 = p.rounds.length := by omega
    rw [ite_eq_right next]
    have chk := coefficients_agree env ok hf sep roots last hc
    have table_len : (finalCoeffs p I i).length = 2 ^ p.fin := by
      rw [finalCoeffs, List.length_map, List.length_range]
    simp only [Opening.vstep, last, hw, hu, ha, table_len, rows_valid, decide_true, Bool.and_true,
      Bool.true_and, and_true]
    rw [decide_eq_true len, Bool.true_and]
    exact chk


/-! ## All rounds and the final folds -/

def start (W : Words) (v : Ext) : Opening.VSt Ext :=
  ⟨v, [], W 0, fun _ => [], CommRingOps.zero, CommRingOps.zero, [], [], [], [], true⟩

private theorem phase_succ (p : Plan) (i : Nat) :
    previous p (i + 1) =
      beforeQuery p i ++ [.query i] ++ (if i + 1 < p.rounds.length then [.gam i] else []) := by
  unfold previous beforeQuery
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases h : i + 1 < p.rounds.length <;>
    simp only [previous, roundPhases, h, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]

private theorem read_ood (p : Plan) (i : Nat) (I : Bytes) (W : Words) (d : Block) (s : Opening.VSt Ext) :
    let ps := if i + 1 < p.rounds.length then [Phase.ood i] else []
    let t := play p I W ps d s
    t.alpha = s.alpha ∧ t.word = s.word ∧ t.ok = s.ok ∧
      (i + 1 < p.rounds.length → t.next = W (i + 1)) := by
  by_cases h : i + 1 < p.rounds.length
  · rw [ite_eq_left h]
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨rfl, rfl, rfl, fun k => absurd k h⟩

theorem previous_ok {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (sep : claim + 24 ≤ L.x) (roots : LoadedRoots I) (hc : ¬ Clash p L claim E I σ)
    (v : Ext) (n : Nat) (hn : n ≤ p.rounds.length) :
    let W := words p L I
    let u := play p I W (previous p n) σ.dig (start W v)
    u.ok = true ∧ u.alpha.length = p.bound n ∧ (n < p.rounds.length → u.word = W n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ i ih =>
    have hi : i < p.rounds.length := hn
    let W := words p L I
    let s := play p I W (previous p i) σ.dig (start W v)
    let d := after p I W (previous p i) σ.dig
    let t := play p I W (folds p i) d s
    let u := play p I W (beforeQuery p i) σ.dig (start W v)
    obtain ⟨hs, len, hw⟩ := ih (by omega)
    obtain ⟨_, ta, tw, tok⟩ := folded p i I W d s (p.rounds[i]!).k
    have bound : u.alpha = s.alpha ++ alphas p i I d (p.rounds[i]!).k ∧ u.word = W i ∧ u.ok = true ∧
        (i + 1 < p.rounds.length → u.next = W (i + 1)) := by
      unfold u beforeQuery
      rw [play_append, play_append, after_append]
      have h := read_ood p i I W (after p I W (folds p i) d) t
      exact ⟨h.1.trans ta, h.2.1.trans (tw.trans (hw hi)), h.2.2.1.trans (tok.trans hs), h.2.2.2⟩
    have size : (alphas p i I d (p.rounds[i]!).k).length = (p.rounds[i]!).k := by
      rw [alphas, List.length_map, List.length_range]
    have sl : s.alpha.length = p.bound i := len
    have ul : u.alpha.length = p.bound (i + 1) := by
      rw [bound.1, List.length_append, size, sl, prior _ _ hi]
    have ha : (u.alpha.drop (p.bound i)).take (p.rounds[i]!).k = alphas p i I d (p.rounds[i]!).k := by
      rw [bound.1, ← sl, List.drop_left, List.take_of_length_le (Nat.le_of_eq size)]
    obtain ⟨go, al, nx⟩ := query_ok env ok hf sep roots hi hc u bound.2.2.1 bound.2.1 ha
    dsimp only
    rw [phase_succ, play_append, play_append]
    by_cases next : i + 1 < p.rounds.length
    · rw [ite_eq_left next]
      exact ⟨go, (congrArg List.length al).trans ul, fun _ => nx.trans (bound.2.2.2 next)⟩
    · rw [ite_eq_right next]
      exact ⟨go, (congrArg List.length al).trans ul, fun h => absurd h next⟩

private theorem finish_ok (p : Plan) (I : Bytes) (W : Words) (d : Block) (s : Opening.VSt Ext)
    (k : Nat) :
    let u := play p I W ((List.range k).map Phase.fin) d s
    u.ok = s.ok ∧ u.alpha.length = s.alpha.length + k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, play_append]
    refine ⟨ih.1, ?_⟩
    change ((play p I W ((List.range k).map Phase.fin) d s).alpha ++ [_]).length = _
    rw [List.length_append, ih.2, List.length_singleton, Nat.add_assoc]

/-- In a supported plan, all the decoded verifier checks through the final
coefficient evaluations hold, and exactly `p.n` challenges are bound. -/
theorem checked_phases {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (hp : p ∈ plans) (env : E.p = p)
    (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (sep : claim + 24 ≤ L.x) (roots : LoadedRoots I) (v : Ext) :
    let W := words p L I
    let u := play p I W (Opening.phases p) σ.dig (start W v)
    Clash p L claim E I σ ∨ (u.ok = true ∧ u.alpha.length = p.n) := by
  by_cases hc : Clash p L claim E I σ
  · exact .inl hc
  have size : p.bound p.rounds.length + p.fin = p.n := by
    have h : p.sound = true := List.all_eq_true.mp plans_sound p hp
    simp only [Plan.sound, Plan.ok, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  obtain ⟨go, len, _⟩ := previous_ok env ok hf sep roots hc v p.rounds.length (Nat.le_refl _)
  let W := words p L I
  have fin := finish_ok p I W (after p I W (previous p p.rounds.length) σ.dig)
    (play p I W (previous p p.rounds.length) σ.dig (start W v)) p.fin
  right
  rw [Opening.phases, play_append]
  exact ⟨fin.1.trans go, fin.2.trans ((congrArg (· + p.fin) len).trans size)⟩

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.emitted_queries SolanaLift.LastProof.OpeningRun.tooth_wrong_draw
  SolanaLift.LastProof.OpeningRun.folded SolanaLift.LastProof.OpeningRun.through_eq
  SolanaLift.LastProof.OpeningRun.previous_ok
  SolanaLift.LastProof.OpeningRun.first_caps
  SolanaLift.LastProof.OpeningRun.last_values
  SolanaLift.LastProof.OpeningRun.checked_phases
