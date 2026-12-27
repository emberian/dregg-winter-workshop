-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningResult

/-!
# Evaluation of the last table in the generated opening

The last query absorbs the coefficient vector. The final folds supply its
point, in order, including the digest advance before the first fold.
The emitted monomials and dot product evaluate exactly this vector there.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open OpenSpec (Lay openSt roundL openL placesOf secOf rNext finL sentAt)
open OracleView (Words)
open Sections (sentAddr weightAddr claimState openingSteps)

set_option autoImplicit false

private theorem input_many (s : VSt) (t n x : Nat) (f : Nat → Ext)
    (ht : t + 24 * n ≤ input) (hx : input ≤ x) : (s.putMany t n f).elts x = s.elts x := by
  simp only [VSt.putMany]
  rw [ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]

private theorem input_clear (s : VSt) (t n x : Nat)
    (ht : t + n ≤ input) (hx : input ≤ x) : (s.clear t n).elts x = s.elts x := by
  simp only [VSt.clear]
  rw [ite_eq_left (Or.inr (by omega))]

theorem query_input {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {s : VSt} (hn : QueriesNeed p i cap at_ final w second I s)
    (x : Nat) (hx : input ≤ x) :
    (queriesVal p i cap at_ final w second I s).elts x = s.elts x := by
  obtain ⟨_, _, _, _, _, bound, _⟩ := hn
  have v : w.values + 24 * (p.rounds[i]!).t ≤ input :=
    (bound (w.values, 24 * (p.rounds[i]!).t) (by simp)).2
  have pt : w.points + 8 * (p.rounds[i]!).t ≤ input :=
    (bound (w.points, 8 * (p.rounds[i]!).t) (by simp)).2
  have d : w.drawn + 8 * (p.rounds[i]!).t ≤ input :=
    (bound (w.drawn, 8 * (p.rounds[i]!).t) (by simp)).2
  have n : w.nodes + 40 * ((p.rounds[i]!).t + 1) ≤ input :=
    (bound (w.nodes, 40 * ((p.rounds[i]!).t + 1)) (by simp)).2
  simp only [queriesVal, VSt.putWords]
  rw [input_clear _ _ _ _ pt hx, input_many _ _ _ _ _ v hx, input_clear _ _ _ _ _ hx,
    input_clear _ _ _ _ n hx, input_clear _ _ _ _ d hx]
  · rfl
  · cases second with
    | none => exact Nat.zero_le _
    | some f => exact (bound (f.nodes, 40 * ((p.rounds[i]!).t + 1)) (by simp)).2

def lastAddr (p : Plan) (L : Lay) : Nat :=
  (openSt p proofAt proofAt rootTable.size L p.rounds.length).2.2.2

private theorem last_addr {p : Plan} (L : Lay) {i : Nat} (last : i + 1 = p.rounds.length) :
    lastAddr p L = rNext p proofAt i := by
  have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
  rw [lastAddr, ← last, openSt, sr]

private theorem at_last {p : Plan} {L : Lay} {c i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size c L) s).ok)
    (last : i + 1 = p.rounds.length) :
    let t := runV E I (earlier p L c p.rounds.length) s
    ∀ j, j < 2 ^ p.fin → t.elts (lastAddr p L + 24 * j) = some (elt I (rNext p proofAt i + 24 * j)) := by
  have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
  have through : earlier p L c p.rounds.length = throughQuery p L c i := by
    rw [earlier, ← last, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simp only [throughQuery, earlier, throughFolds, beforeDraw, roundL, queryStep, foldCode,
      capAddr, indexAddr, finalAddr, sr, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  let q := stateAt p L c i E I s
  have eq : runV E I (earlier p L c p.rounds.length) s = afterRows p L i I q := by
    rw [through, throughQuery, runV_eq, runS_append, runS_cons, runS_nil]
    simp only [q, queryStep, Step.val, Step.val1, env, afterRows, stateAt, runV_eq]
  have hn := generated_needs env ok i (by omega)
  have hpr : input ≤ proofAt := by decide
  dsimp only
  intro j hj
  rw [eq, last_addr L last, afterRows, query_input hn _ (by unfold rNext; omega)]
  unfold stateAt beforeDraw
  rw [sr]
  simp only [runV_eq, runS_append, List.cons_append, List.nil_append, runS_cons, runS_nil, Step.val,
    Step.val1, VSt.fact_elts, VSt.need_elts]
  exact VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)

private theorem prior_len (p : Plan) (I : Bytes) (W : Words) (d : Block) (u : Opening.VSt Ext)
    (n : Nat) (hn : n ≤ p.rounds.length) :
    (play p I W (previous p n) d u).alpha.length = u.alpha.length + p.bound n := by
  induction n with
  | zero => simp [play, previous, Plan.bound]
  | succ i ih =>
    have hi : i < p.rounds.length := hn
    have h : previous p (i + 1) = previous p i ++ roundPhases p i := by
      simp [previous, List.range_succ, List.flatMap_append]
    have size : p.bound (i + 1) = p.bound i + (p.rounds[i]!).k := by
      simp only [Plan.bound, List.take_add_one, List.getElem?_eq_getElem hi,
        getElem!_pos p.rounds i hi, Option.toList_some, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    let s := play p I W (previous p i) d u
    let d' := after p I W (previous p i) d
    have f := (folded p i I W d' s (p.rounds[i]!).k).2.1
    have len : (play p I W (folds p i) d' s).alpha.length = u.alpha.length + p.bound (i + 1) := by
      rw [folds, f, List.length_append, alphas, List.length_map, List.length_range, size,
        ← Nat.add_assoc, ← ih (by omega)]
    rw [h, play_append, roundPhases, play_append]
    by_cases next : i + 1 < p.rounds.length
    · have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
        rw [List.getElem?_eq_getElem next, getElem!_pos p.rounds (i + 1) next]
      have ne : i + 1 ≠ p.rounds.length := Nat.ne_of_lt next
      rw [ite_eq_left next]
      generalize play p I W (folds p i) _ _ = v at len ⊢
      simp only [play, OracleView.decode, OracleView.read, OracleView.draw, sr, List.zip_cons_cons,
        List.zip_nil_right, List.foldl_cons, List.foldl_nil, Opening.vstep, ne, decide_false]
      exact len
    · have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
      have last : i + 1 = p.rounds.length := by omega
      rw [ite_eq_right next]
      generalize play p I W (folds p i) _ _ = v at len ⊢
      simp only [play, OracleView.decode, OracleView.read, OracleView.draw, sr, List.zip_cons_cons,
        List.zip_nil_right, List.foldl_cons, List.foldl_nil, Opening.vstep, decide_eq_true last]
      exact len

private theorem prior_table (p : Plan) (I : Bytes) (W : Words) (d : Block) (u : Opening.VSt Ext)
    {i : Nat} (last : i + 1 = p.rounds.length) :
    (play p I W (previous p p.rounds.length) d u).table = finalCoeffs p I i := by
  have h : previous p p.rounds.length = previous p i ++ folds p i ++ [.query i] := by
    simp only [previous, ← last, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, roundPhases, Nat.lt_irrefl, ↓reduceIte, List.append_assoc]
  rw [h, play_append]
  have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
  simp only [play, OracleView.decode, OracleView.read, OracleView.draw, sr, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, Opening.vstep, decide_eq_true last]
  rfl


def finalSteps (p : Plan) (L : Lay) (c n : Nat) : List Step :=
  (List.range n).flatMap fun j => (if j = 0 then [.next] else []) ++
    [.take (proofAt + p.roundAt p.rounds.length + 48 * j) 48,
     .challenge (L.x + 24 * (p.bound p.rounds.length + j)),
     .round fRound2 2 c (proofAt + p.roundAt p.rounds.length + 48 * j)
       (L.x + 24 * (p.bound p.rounds.length + j))]

def finalChallenge (p : Plan) (L : Lay) (j : Nat) : Nat :=
  L.x + 24 * (p.bound p.rounds.length + j)

private theorem digest_step (E : Env) (I : Bytes) (s : VSt) (j : Nat) :
    runS (Step.val E I) (if j = 0 then [.next] else []) s =
      { s with dig := if j = 0 then sha s.dig else s.dig } := by
  by_cases h : j = 0 <;> simp only [h, ↓reduceIte] <;> rfl

theorem final_point {p : Plan} {L : Lay} {c : Nat} {E : Env} {I : Bytes} {s : VSt}
    (sep : c + 24 ≤ L.x) (W : Words) (u : Opening.VSt Ext) (n : Nat)
    (ok : (runV E I (finalSteps p L c n) s).ok) :
    let t := runV E I (finalSteps p L c n) s
    let ps := (List.range n).map Opening.Phase.fin
    let v := play p I W ps s.dig u
    t.dig = after p I W ps s.dig ∧ v.table = u.table ∧
    v.alpha = u.alpha ++ (List.range n).map (fun j => t.val (finalChallenge p L j)) ∧
    ∀ x, input ≤ x → t.elts x = s.elts x := by
  induction n with
  | zero => simp [play, finalSteps, after, runV_eq]
  | succ j ih =>
    have eq : finalSteps p L c (j + 1) = finalSteps p L c j ++
        ((if j = 0 then [.next] else []) ++
         [.take (proofAt + p.roundAt p.rounds.length + 48 * j) 48, .challenge (finalChallenge p L j),
          .round fRound2 2 c (proofAt + p.roundAt p.rounds.length + 48 * j) (finalChallenge p L j)]) := by
      simp [finalSteps, finalChallenge, List.range_succ, List.flatMap_append]
    dsimp only
    rw [eq] at ok ⊢
    obtain ⟨dig, table, al, inp⟩ := ih (runV_append_ok _ _ _ _ _ ok)
    rw [runV_eq, runS_append, ← runV_eq E I (finalSteps p L c j) s, runS_append, digest_step] at ok ⊢
    generalize runV E I (finalSteps p L c j) s = t at ok dig al inp ⊢
    simp only [runS_cons, runS_nil, Step.val, Step.val1, VSt.put_ok, VSt.need_ok] at ok
    have chRoom : finalChallenge p L j + 24 ≤ input := ok.1.2.2
    have cRoom : c + 24 ≤ input := ok.2.2.2.1.2
    simp only [List.range_succ (n := j), List.map_append, play_append, after_append, List.map_cons,
      List.map_nil, runS_cons, runS_nil, Step.val, Step.val1, VSt.put_dig, VSt.need_dig]
    rw [dig]
    refine ⟨rfl, table, ?_, ?_⟩
    · change (play p I W ((List.range j).map Opening.Phase.fin) s.dig u).alpha ++ [_] = _
      rw [al, List.append_assoc]
      apply congrArg (u.alpha ++ ·)
      congr 1
      · apply List.map_congr_left
        intro k hk
        have hkj := List.mem_range.mp hk
        unfold VSt.val
        rw [VSt.put_far _ _ (.inr (by unfold finalChallenge; omega)), VSt.need_elts,
          VSt.put_far _ _ (.inl (by unfold finalChallenge; omega)), VSt.need_elts]
        rfl
      · simp only [List.cons.injEq, and_true]
        unfold VSt.val
        rw [VSt.put_far _ _ (.inr (by unfold finalChallenge; omega)), VSt.need_elts,
          VSt.put_self]
        rfl
    · intro x hx
      rw [VSt.put_far _ _ (.inr (by omega)), VSt.need_elts,
        VSt.put_far _ _ (.inr (by omega)), VSt.need_elts]
      exact inp x hx

def finalDot (p : Plan) (L : Lay) : List Step :=
  [.monomials L.table (L.x + 24 * p.bound p.rounds.length) p.fin,
   .dot (sentAt p L) (lastAddr p L) L.table (2 ^ p.fin)]

private theorem table_at {p : Plan} {L : Lay} {E : Env} {I : Bytes} {s : VSt}
    (ok : (runV E I (finalDot p L) s).ok)
    (u : Opening.VSt Ext) (pt : u.alpha.drop (p.bound p.rounds.length) =
      (List.range p.fin).map (fun j => s.val (finalChallenge p L j)))
    (base : input ≤ lastAddr p L)
    (cs : ∀ j, j < 2 ^ p.fin →
      s.elts (lastAddr p L + 24 * j) = some (u.table.getD j CommRingOps.zero)) :
    (runV E I (finalDot p L) s).elts (sentAt p L) = some (lastValue p u) := by
  let x := L.x + 24 * p.bound p.rounds.length
  let t := Step.val E I (.monomials L.table x p.fin) s
  have room : L.table + 24 * 2 ^ p.fin ≤ input := ok.1.2.1.2
  have m : (List.range p.fin).map (fun j => s.val (x + 24 * j)) = u.alpha.drop (p.bound p.rounds.length) := by
    rw [pt]
    exact List.map_congr_left fun j _ => by unfold finalChallenge x; rw [Nat.mul_add, Nat.add_assoc]
  have b (j : Nat) (hj : j < 2 ^ p.fin) :
      t.elts (L.table + 24 * j) = some (Opening.mono (u.alpha.drop (p.bound p.rounds.length)) j) := by
    simp only [t, Step.val, Step.val1, VSt.putMany, m]
    rw [ite_eq_left (by omega), show (L.table + 24 * j - L.table) / 24 = j by omega]
  have a (j : Nat) (hj : j < 2 ^ p.fin) :
      t.elts (lastAddr p L + 24 * j) = some (u.table.getD j CommRingOps.zero) := by
    simp only [t, Step.val, Step.val1]
    rw [input_many _ _ _ _ _ room (by omega), VSt.need_elts, cs j hj]
  change (Step.val E I (.dot (sentAt p L) (lastAddr p L) L.table (2 ^ p.fin)) t).elts _ = _
  simp only [Step.val, Step.val1, VSt.put_self, Option.some.injEq, lastValue]
  apply sumTo_congr
  intro j hj
  rw [VSt.val_of t (a j hj), VSt.val_of t (b j hj)]

theorem opening_split (p : Plan) (L : Lay) (c : Nat) :
    openL p proofAt proofAt rootTable.size c L =
      (earlier p L c p.rounds.length ++
        [.canon (proofAt + p.roundAt p.rounds.length) (2 * p.fin)]) ++
      finalSteps p L c p.fin ++ finalDot p L := by
  simp only [openL, earlier, finL, finalSteps, finalDot, lastAddr, List.append_assoc, List.cons_append,
    List.nil_append]

theorem run_append (E : Env) (I : Bytes) (a b : List Step) (s : VSt) :
    runV E I (a ++ b) s = runV E I b (runV E I a s) := by
  simp only [runV_eq, runS_append]

/-- The output of the monomials and dot product has exactly the value
of the final table in the decoded transcript. The argument uses just
read validity and is independent of every query comparison. -/
theorem opening_value {p : Plan} {L : Lay} {c i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size c L) s).ok)
    (last : i + 1 = p.rounds.length) (sep : c + 24 ≤ L.x) (W : Words) (v : Ext) :
    (runV E I (openL p proofAt proofAt rootTable.size c L) s).elts (sentAt p L) =
      some (lastValue p (play p I W (Opening.phases p) s.dig (start W v))) := by
  let u := play p I W (previous p p.rounds.length) s.dig (start W v)
  let a := runV E I (earlier p L c p.rounds.length) s
  let b := runV E I [.canon (proofAt + p.roundAt p.rounds.length) (2 * p.fin)] a
  let t := runV E I (finalSteps p L c p.fin) b
  have hpr : input ≤ proofAt := by decide
  have base : input ≤ lastAddr p L := by rw [last_addr L last]; unfold rNext; omega
  have co := at_last env ok last
  have dig : b.dig = after p I W (previous p p.rounds.length) s.dig :=
    previous_digest p L c _ E I s W env
  have al : u.alpha.length = p.bound p.rounds.length := by
    have h := prior_len p I W s.dig (start W v) p.rounds.length (Nat.le_refl _)
    rw [show (start W v).alpha.length = 0 from rfl, Nat.zero_add] at h
    exact h
  have tb : u.table = finalCoeffs p I i := prior_table p I W s.dig (start W v) last
  rw [opening_split] at ok ⊢
  have good : t.ok := by
    have h := runV_append_ok _ _ _ _ _ ok
    rw [run_append, run_append] at h
    exact h
  obtain ⟨_, table, alpha, inp⟩ := final_point (p := p) (L := L) (E := E) (I := I)
    (s := b) sep W u p.fin good
  rw [run_append, run_append, run_append] at ok ⊢
  have phases : Opening.phases p = previous p p.rounds.length ++ (List.range p.fin).map Opening.Phase.fin := rfl
  rw [phases, play_append, ← dig]
  refine table_at (s := t) ok (play p I W ((List.range p.fin).map Opening.Phase.fin) b.dig u) ?_ base ?_
  · rw [alpha, ← al, List.drop_left]
  · intro j hj
    rw [table, tb, finalCoeffs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, inp _ (by omega)]
    change (a.known I (proofAt + p.roundAt p.rounds.length) (2 * p.fin)).elts _ = _
    simp only [VSt.known]
    split
    · rw [last_addr L last]
    · exact co j hj

theorem supported_layout (p : Plan) (hp : p ∈ plans) : Front.Layout p := by
  have h : p ∈ [plan6, plan7, plan8] ++ [plan9, plan10, plan17, plan18, plan19] := hp
  rcases List.mem_append.mp h with s | m
  · exact Sections.single_layout p s
  · exact Front.dimensions p ⟨p, m, rfl⟩

theorem claim_separated (p : Plan) : Front.claim + 24 ≤ (layoutOf p).x := by
  simp only [layoutOf, OpenSpec.layOf, Sections.pubAt, Front.wireN, Front.readN,
    Front.hashN, Front.rowN, Front.claim]
  omega

attribute [local irreducible] runV mainSteps claimState

/-- The prefix of the program ending at the opening has already checked
the reads used to evaluate the emitted table. -/
theorem opening_reads {p : Plan} {cap : ByteArray} {I : Bytes} (layout : Front.Layout p)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).ok := by
  obtain ⟨tail, he⟩ := Sections.opening_prefix p cap layout.2.2.1
  rw [he] at ok
  have good := runV_append_ok _ _ _ _ _ ok
  rw [Sections.claimState_eq p cap I layout.2.2.1, he, List.append_assoc, List.take_left]
  rw [run_append] at good
  exact good

/-- At the end of the opening, the actual room used by the final
multiplication contains the decoded evaluation. -/
theorem emitted_table {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts (sentAddr p cap) =
      some (lastValue p (ending p cap I)) := by
  have layout := supported_layout p hp
  have pos : 0 < p.rounds.length := by
    simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨_, dig, _, _⟩ := Sections.claim_vals p layout cap I
  have h := opening_value (p := p) (L := layoutOf p) (c := Front.claim) (E := envOf p cap false)
    (I := I) (s := claimState p cap I) (i := p.rounds.length - 1) rfl
    (opening_reads layout ok) (by omega) (claim_separated p) (oracle p I) (OracleView.value p (circuitName p cap) I)
  rw [dig] at h
  rw [Sections.sentAddr_eq p cap layout]
  exact h

/-- Changing even the resulting field element breaks the identification
with the emitted table, independently of any query acceptance assumption. -/
#tooth changed_table_value : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}, p ∈ plans →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    ∀ y, y ≠ lastValue p (ending p cap I) →
    (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts (sentAddr p cap) ≠ some y := by
  intro p cap I hp ok y ne h
  exact ne (Option.some.inj (h.symm.trans (emitted_table hp ok)))

/-- The intervening weight code need only preserve the table room.
The equality to the polynomial is supplied by the opening itself. -/
theorem result_of_table_frame {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (frame : (beforeClose p cap I).elts (sentAddr p cap) =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts (sentAddr p cap))
    (weight : (beforeClose p cap I).elts (weightAddr p cap) = some
      (totalWeight (OracleView.weight p (circuitName p cap) I) (ending p cap I)))
    (claim : (beforeClose p cap I).elts Front.claim = some (ending p cap I).claim) :
    Result p cap I :=
  result_of_operands hp H loaded ok hf (frame.trans (emitted_table hp ok)) weight claim

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.opening_value SolanaLift.LastProof.OpeningRun.query_input
  SolanaLift.LastProof.OpeningRun.opening_split SolanaLift.LastProof.OpeningRun.run_append
  SolanaLift.LastProof.OpeningRun.final_point SolanaLift.LastProof.OpeningRun.supported_layout
  SolanaLift.LastProof.OpeningRun.claim_separated SolanaLift.LastProof.OpeningRun.opening_reads
  SolanaLift.LastProof.OpeningRun.emitted_table SolanaLift.LastProof.OpeningRun.changed_table_value
  SolanaLift.LastProof.OpeningRun.result_of_table_frame
