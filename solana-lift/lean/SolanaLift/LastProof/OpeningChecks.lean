-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningRun
import SolanaLift.LastProof.OracleDecode

/-!
# From the verifier's query checks to the oracle protocol

The machine computes field points by modular exponentiation and uses
little-endian words for its last polynomial. The oracle uses powers in
the extension field and a polynomial evaluated by Horner's rule. Relate
the two at the positions drawn by the actual transcript.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open OpenSpec (rNext rValue rNonce)
open OracleView (Words Message)

set_option autoImplicit false

private theorem eval_tail (c : Nat → Ext) (y : Ext) (b n : Nat) :
    UniPoly.evalCoeffs ((List.range n).map fun j => c (b + j)) y = tailSum c y b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, UniPoly.evalCoeffs]
    have e : (fun j => c (b + j)) ∘ Nat.succ = fun j => c (b + 1 + j) := by
      funext j
      simp only [Function.comp_apply]
      rw [show b + j.succ = b + 1 + j by omega]
    rw [e, ih, LawfulCommRing.mul_comm y, LawfulCommRing.add_comm]
    exact horner_step c y n b

private theorem eval_values (c : Nat → Ext) (y : Ext) (n : Nat) :
    UniPoly.evalCoeffs ((List.range n).map c) y =
      sumTo (fun j => CommRingOps.mul (c j) (ringPow y j)) n := by
  simpa only [tailSum, Nat.zero_add] using eval_tail c y 0 n

private theorem view_roots {I : Bytes} (σ : VSt) (root : LoadedRoots I) : LoadedRoots (viewMem I σ) := by
  intro j hj
  have eq : get64 (viewMem I σ) (adr (8 * j)) = get64 I (adr (8 * j)) := by
    apply get64_congr
    intro k hk
    apply view_out
    have hk' : k.toNat < 8 := by simpa using UInt64.lt_iff_toNat_lt.mp hk
    left
    rw [UInt64.toNat_add, toNat_adr (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eq, root j hj]

/-- Point computed by the emitted root loop for the row answering draw `numOf q`. -/
theorem point_eq {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (roots : LoadedRoots I) (hn : QueriesNeed p i cap at_ final w second I σ)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    let V := viewMem I σ
    let d := (p.rounds[i]!).D
    (natToRing (rootPowN V d (placeOf p i V (numOf at_ V q))) : Ext) =
      ringPow (OracleView.roots d) (position p i at_ I σ.dig q) := by
  have he := position_eq hn q hq
  obtain ⟨_, _, _, hd, _⟩ := hn
  dsimp only
  have hx : placeOf p i (viewMem I σ) (numOf at_ (viewMem I σ) q) < 2 ^ (p.rounds[i]!).D :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [rootPowN_power (view_roots σ roots) hd hx,
    StepsShift.natToRing_mod, StepsShift.natToRing_pow, he, OracleView.roots, (emitted_root _ hd).1]

/-- An oracle query combines the cells selected by the commitments. -/
noncomputable def evalRow (p : Plan) (i cap : Nat) (second : Option Second) (I : Bytes)
    (a : List Ext) (x : Nat) : Ext :=
  sumTo (fun b => CommRingOps.mul (eqTab a b) ((word p i cap second I x).getD b CommRingOps.zero))
    (2 ^ (p.rounds[i]!).k)

/-- The dot products of a successful query are precisely the oracle's.
At the last query the checks imply the final coefficient equality for
every row, after conversion of the *loaded* root powers. -/
theorem checked_queries {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (roots : LoadedRoots I)
    (ok : (queriesVal p i cap at_ final w second I σ).ok)
    (hf : (queriesVal p i cap at_ final w second I σ).facts)
    (a : List Ext) (tab : ∀ b, b < 2 ^ (p.rounds[i]!).k → σ.val (w.table + 24 * b) = eqTab a b) :
    RowConflict p i cap at_ second I σ ∨
      ∀ q, q < (p.rounds[i]!).t →
        let x := position p i at_ I σ.dig q
        let z := evalRow p i cap second I a x
        let out := queriesVal p i cap at_ final w second I σ
        out.elts (w.values + 24 * q) = some z ∧
          natToRing ((out.wds (w.points + 8 * q)).getD 0) = ringPow (OracleView.roots (p.rounds[i]!).D) x ∧
          (i + 1 = p.rounds.length → z = UniPoly.evalCoeffs
            ((List.range (2 ^ p.fin)).map fun j => σ.val (final + 24 * j))
            (ringPow (OracleView.roots (p.rounds[i]!).D) x)) := by
  rcases query_rows ok hf with col | rows
  · exact .inl col
  right
  intro q hq
  have hn := query_needs ok
  have vp := point_eq roots hn q hq
  let V := viewMem I σ
  let t := (p.rounds[i]!).t
  let f (q : Nat) := sumTo (fun b => CommRingOps.mul (symOf p i at_ V q b)
    (σ.val (w.table + 24 * b))) (2 ^ (p.rounds[i]!).k)
  let pt (q : Nat) := rootPowN V (p.rounds[i]!).D (placeOf p i V (numOf at_ V q))
  have val : evalRow p i cap second I a (position p i at_ I σ.dig q) = f q := by
    apply sumTo_congr
    intro b hb
    rw [rows q hq b hb, tab b hb, LawfulCommRing.mul_comm]
  have away : w.values + 24 * t ≤ w.points ∨ w.points + 8 * t ≤ w.values := by
    have h := hn.2.2.2.2.1
    exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self
  have hv (s : VSt) :
      ((s.putMany w.values t f).putWords w.points t pt).elts (w.values + 24 * q) = some (f q) := by
    change q < t at hq
    simp only [VSt.putWords, VSt.clear, VSt.putMany]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (w.values + 24 * q - w.values) / 24 = q by omega]
  have hw (s : VSt) : (s.putWords w.points t pt).wds (w.points + 8 * q) = some (pt q) := by
    change q < t at hq
    simp only [VSt.putWords]
    rw [ite_eq_left (by omega), show (w.points + 8 * q - w.points) / 8 = q by omega]
  dsimp only
  rw [val]
  refine ⟨hv _, ?_, ?_⟩
  · have hpoint : (queriesVal p i cap at_ final w second I σ).wds (w.points + 8 * q) = some (pt q) := hw _
    rw [hpoint, Option.getD_some]
    exact vp
  · intro hl
    rw [eval_values, ← vp]
    exact hf.2.2.2.2.2 hl q hq


/-! ## The query in the generated list -/

open OpenSpec (Lay openSt roundL openL placesOf secOf oodAt)

/-- The exact query function arguments at the beginning of the round. -/
def capAddr (p : Plan) (L : Lay) (i : Nat) : Nat := (openSt p proofAt proofAt rootTable.size L i).2.1
def finalAddr (p : Plan) (L : Lay) (i : Nat) : Nat := (openSt p proofAt proofAt rootTable.size L (i + 1)).2.2.2
def indexAddr (p : Plan) (i : Nat) : Nat := rNonce p proofAt i + 8

def queryStep (p : Plan) (L : Lay) (i : Nat) : Step :=
  .queries (fQueries + i) i (capAddr p L i) (indexAddr p i) (finalAddr p L i)
    (placesOf p L i) (secOf rootTable.size L i)

def foldCode (p : Plan) (L : Lay) (claim i count : Nat) : List Step :=
  (List.range count).flatMap fun j =>
    [.take (proofAt + p.roundAt i + 48 * j) 48, .challenge (L.x + 24 * (p.bound i + j)),
     .round fRound2 2 claim (proofAt + p.roundAt i + 48 * j) (L.x + 24 * (p.bound i + j))]

def beforeDraw (p : Plan) (L : Lay) (i : Nat) : List Step :=
  (match p.rounds[i + 1]? with
   | some s => [.take (rNext p proofAt i) (32 <<< s.cap), .challenge (oodAt p L i),
       .canon (rNext p proofAt i + (32 <<< s.cap)) 1, .take (rNext p proofAt i + (32 <<< s.cap)) 24]
   | none => [.canon (rNext p proofAt i) (2 ^ p.fin), .take (rNext p proofAt i) (24 <<< p.fin)]) ++
    [.take (rNonce p proofAt i) 8, .grind p.grind]

def throughFolds (p : Plan) (L : Lay) (claim i : Nat) : List Step :=
  [.canon (proofAt + p.roundAt i) (2 * (p.rounds[i]!).k)] ++
    foldCode p L claim i (p.rounds[i]!).k ++ [.eqTable L.table (L.x + 24 * p.bound i) (p.rounds[i]!).k]

def earlier (p : Plan) (L : Lay) (claim i : Nat) : List Step :=
  (List.range i).flatMap (roundL p proofAt proofAt rootTable.size claim L)

def throughQuery (p : Plan) (L : Lay) (claim i : Nat) : List Step :=
  earlier p L claim i ++ throughFolds p L claim i ++ beforeDraw p L i ++ [queryStep p L i]

theorem query_prefix (p : Plan) (L : Lay) (claim i : Nat) (hi : i < p.rounds.length) :
    ∃ tail, openL p proofAt proofAt rootTable.size claim L = throughQuery p L claim i ++ tail := by
  have split : List.range p.rounds.length = List.range i ++ [i] ++
      (List.range (p.rounds.length - (i + 1))).map (i + 1 + ·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le hi]
  unfold openL
  rw [split, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [throughQuery, earlier, throughFolds, beforeDraw, roundL, queryStep, foldCode,
    capAddr, indexAddr, finalAddr, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

noncomputable def stateAt (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes) (σ : VSt) :=
  runV E I (earlier p L claim i ++ throughFolds p L claim i ++ beforeDraw p L i) σ

noncomputable def afterRows (p : Plan) (L : Lay) (i : Nat) (I : Bytes) (σ : VSt) :=
  queriesVal p i (capAddr p L i) (indexAddr p i) (finalAddr p L i) (placesOf p L i)
    (secOf rootTable.size L i) I σ

private theorem throughQuery_eq {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (i : Nat) :
    runV E I (throughQuery p L claim i) σ = afterRows p L i I (stateAt p L claim i E I σ) := by
  rw [throughQuery, runV_eq, runS_append, runS_cons, runS_nil]
  simp only [queryStep, Step.val, Step.val1, env, afterRows, stateAt, runV_eq]

/-- Known reads for the whole generated opening imply the query obligations
at every emitted round and its own pre-query state. No successful comparison
or Merkle fact is used here. -/
theorem generated_needs {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (i : Nat) (hi : i < p.rounds.length) :
    QueriesNeed p i (capAddr p L i) (indexAddr p i) (finalAddr p L i) (placesOf p L i)
      (secOf rootTable.size L i) I (stateAt p L claim i E I σ) := by
  obtain ⟨tail, h⟩ := query_prefix p L claim i hi
  rw [h] at ok
  have good := runV_append_ok _ _ _ _ _ ok
  rw [throughQuery_eq env i] at good
  exact query_needs good

theorem checked_prefix {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts)
    (i : Nat) (hi : i < p.rounds.length) :
    let s := stateAt p L claim i E I σ
    let o := afterRows p L i I s
    o.ok ∧ o.facts ∧ get64 (memOfDigest s.dig) (adr state) &&& adr (2 ^ p.grind - 1) = 0 := by
  obtain ⟨tail, h⟩ := query_prefix p L claim i hi
  rw [h] at hf ok
  have good := runV_append_ok _ _ _ _ _ ok
  have facts := runV_append_facts _ _ _ _ _ hf
  have eq := throughQuery_eq (L := L) (claim := claim) (I := I) (σ := σ) env i
  rw [eq] at good facts
  refine ⟨good, facts, ?_⟩
  have before : (stateAt p L claim i E I σ).facts := facts.1
  unfold stateAt beforeDraw at before ⊢
  rw [← List.append_assoc, runV_eq, runS_append, runS_cons, runS_cons, runS_nil] at before ⊢
  exact before.2

/-- Only the first cap comes from the proof header. All later ones are read
where the previous round absorbed its next commitment. -/
theorem cap_source (p : Plan) (L : Lay) (i : Nat) (hi : i < p.rounds.length) :
    capAddr p L i = if i = 0 then proofAt else rNext p proofAt (i - 1) := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold capAddr
    rw [openSt, List.getElem?_eq_getElem hi]
    rfl

noncomputable def words (p : Plan) (L : Lay) (I : Bytes) : Words :=
  fun i => word p i (capAddr p L i) (secOf rootTable.size L i) I

def Clash (p : Plan) (L : Lay) (claim : Nat) (E : Env) (I : Bytes) (σ : VSt) : Prop :=
  ∃ i, i < p.rounds.length ∧ RowConflict p i (capAddr p L i) (indexAddr p i) (secOf rootTable.size L i)
    I (stateAt p L claim i E I σ)

/-- Every round retains its whole challenge table under the input and
fixed commitments, or the actual multiproof identifies a SHA-256 collision. -/
theorem generated_words {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts) :
    Clash p L claim E I σ ∨
      ∀ i, i < p.rounds.length →
        let s := stateAt p L claim i E I σ
        get64 (memOfDigest s.dig) (adr state) &&& adr (2 ^ p.grind - 1) = 0 ∧
          ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k →
            (words p L I i (position p i (indexAddr p i) I s.dig q)).getD b CommRingOps.zero =
              symOf p i (indexAddr p i) (viewMem I s) q b := by
  by_cases clash : Clash p L claim E I σ
  · exact .inl clash
  right
  intro i hi
  obtain ⟨ok', hf', grind⟩ := checked_prefix env ok hf i hi
  exact ⟨grind, (query_rows ok' hf').resolve_left fun col => clash ⟨i, hi, col⟩⟩


/-! ## Matching the transcript to the generated steps -/

open Opening (Phase Msg Coin)
open OracleView (read decode)

/-- Digest after a prefix of phases. -/
def after (p : Plan) (I : Bytes) (W : Words) (ps : List Phase) (d : Block) : Block :=
  ps.foldl (fun h ph => (read p I W h ph).2) d

theorem after_append (p : Plan) (I : Bytes) (W : Words) (a b : List Phase) (d : Block) :
    after p I W (a ++ b) d = after p I W b (after p I W a d) := List.foldl_append

theorem decode_append (p : Plan) (I : Bytes) (W : Words) (a b : List Phase) (d : Block) :
    decode p I W (a ++ b) d = decode p I W a d ++ decode p I W b (after p I W a d) := by
  induction a generalizing d with
  | nil => rfl
  | cons ph rest ih =>
    rw [List.cons_append, decode, decode, List.cons_append]
    exact congrArg _ (ih _)

theorem decode_length (p : Plan) (I : Bytes) (W : Words) (ps : List Phase) (d : Block) :
    (decode p I W ps d).length = ps.length := by
  induction ps generalizing d with
  | nil => rfl
  | cons ph rest ih => rw [decode, List.length_cons, ih, List.length_cons]

def folds (p : Plan) (i : Nat) : List Phase := (List.range (p.rounds[i]!).k).map (.fold i)

def roundPhases (p : Plan) (i : Nat) : List Phase :=
  folds p i ++ (if i + 1 < p.rounds.length then [.ood i, .query i, .gam i] else [.query i])

def previous (p : Plan) (i : Nat) : List Phase :=
  (List.range i).flatMap (roundPhases p)

def beforeQuery (p : Plan) (i : Nat) : List Phase :=
  previous p i ++ folds p i ++ (if i + 1 < p.rounds.length then [.ood i] else [])

theorem phases_split (p : Plan) (i : Nat) (hi : i < p.rounds.length) :
    ∃ tail, Opening.phases p = beforeQuery p i ++ .query i :: tail := by
  have split : List.range p.rounds.length = List.range i ++ [i] ++
      (List.range (p.rounds.length - (i + 1))).map (i + 1 + ·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le hi]
  change ∃ tail, (List.range p.rounds.length).flatMap (roundPhases p) ++
    (List.range p.fin).map Phase.fin = _
  rw [split, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases hn : i + 1 < p.rounds.length <;>
    simp only [beforeQuery, previous, roundPhases, hn, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append] <;> exact ⟨_, rfl⟩

theorem query_message (p : Plan) (i : Nat) (hi : i < p.rounds.length) (I : Bytes) (W : Words) (d : Block) :
    (decode p I W (Opening.phases p) d)[(beforeQuery p i).length]? =
      some (read p I W (after p I W (beforeQuery p i) d) (.query i)).1 := by
  obtain ⟨tail, h⟩ := phases_split p i hi
  rw [h, decode_append, List.getElem?_append_right (by rw [decode_length]; exact Nat.le_refl _), decode_length,
    Nat.sub_self, decode]
  rfl

private theorem fold_digest (p : Plan) (L : Lay) (claim i count : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (W : Words) :
    (runV E I (foldCode p L claim i count) σ).dig =
      after p I W ((List.range count).map (.fold i)) σ.dig := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [foldCode, List.range_succ, List.flatMap_append, List.map_append, after_append, runV_eq, runS_append]
    unfold foldCode at ih
    rw [runV_eq] at ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runS_cons, runS_nil]
    simp only [Step.val, Step.val1, VSt.put_dig, VSt.need_dig]
    rw [ih]
    rfl

private theorem table_digest (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (W : Words) :
    (runV E I (throughFolds p L claim i) σ).dig = after p I W (folds p i) σ.dig := by
  unfold throughFolds
  rw [runV_eq, runS_append, runS_append, runS_cons, runS_nil, runS_cons, runS_nil]
  exact fold_digest p L claim i (p.rounds[i]!).k E I (Step.val E I (.canon (proofAt + p.roundAt i) (2 * (p.rounds[i]!).k)) σ) W

private theorem horner_digest (E : Env) (I : Bytes) (d g z : Nat) (qs : List Nat) (σ : VSt) :
    (runS (Step.val E I) (qs.flatMap fun q => [.op .mul d d g, .op .add d d (z + 24 * q)]) σ).dig = σ.dig := by
  induction qs generalizing σ with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, runS_cons]
    rw [ih]
    rfl

private theorem round_digest (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (W : Words) (env : E.p = p) :
    (runV E I (roundL p proofAt proofAt rootTable.size claim L i) σ).dig =
      after p I W (roundPhases p i) σ.dig := by
  have f := fold_digest p L claim i (p.rounds[i]!).k E I
    (Step.val E I (.canon (proofAt + p.roundAt i) (2 * (p.rounds[i]!).k)) σ) W
  unfold foldCode at f
  rw [runV_eq] at f
  rw [roundPhases, after_append]
  unfold roundL
  by_cases next : i + 1 < p.rounds.length
  · have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
      rw [List.getElem?_eq_getElem next, getElem!_pos p.rounds (i + 1) next]
    simp only [sr, rValue, next, ↓reduceIte, runV_eq, List.cons_append,
      List.nil_append, runS_append, runS_cons, runS_nil]
    simp only [horner_digest, Step.val, Step.val1, VSt.put_dig, VSt.need_dig, VSt.fact_dig, VSt.known_dig,
      VSt.putMany_dig, queriesVal, VSt.putWords_dig, VSt.clear_dig, env] at f ⊢
    rw [f]
    simp only [after, List.foldl_cons, List.foldl_nil, OracleView.read, OracleView.draw, sr, rValue, folds]
    rfl
  · have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt next)
    simp only [sr, next, ↓reduceIte, runV_eq, List.cons_append,
      List.nil_append, runS_append, runS_cons, runS_nil]
    simp only [Step.val, Step.val1, VSt.need_dig, VSt.fact_dig, VSt.known_dig,
      VSt.putMany_dig, queriesVal, VSt.putWords_dig, VSt.clear_dig, env] at f ⊢
    rw [f]
    simp only [after, List.foldl_cons, List.foldl_nil, OracleView.read, OracleView.draw, sr, folds]
    rfl

theorem previous_digest (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (W : Words) (env : E.p = p) :
    (runV E I (earlier p L claim i) σ).dig = after p I W (previous p i) σ.dig := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : earlier p L claim (i + 1) =
        earlier p L claim i ++ roundL p proofAt proofAt rootTable.size claim L i := by
      simp [earlier, List.range_succ, List.flatMap_append]
    have h' : previous p (i + 1) = previous p i ++ roundPhases p i := by
      simp [previous, List.range_succ, List.flatMap_append]
    rw [h, h', runV_eq, runS_append, ← runV_eq, ← runV_eq, round_digest p L claim i E I _ W env,
      ih, after_append]

/-- The work word and the positions in the *decoded* query use precisely
the digest that the machine checks, including all earlier rounds. -/
theorem query_draw (p : Plan) (L : Lay) (claim i : Nat) (E : Env) (I : Bytes)
    (σ : VSt) (W : Words) (env : E.p = p) :
    let s := stateAt p L claim i E I σ
    let work := (get64 (memOfDigest s.dig) (adr state) &&& adr (2 ^ p.grind - 1)).toNat
    (read p I W (after p I W (beforeQuery p i) σ.dig) (.query i)).1.2 =
      .q work ((List.range (p.rounds[i]!).t).map (position p i (indexAddr p i) I s.dig)) := by
  dsimp only
  have h : stateAt p L claim i E I σ = runV E I (beforeDraw p L i)
      (runV E I (throughFolds p L claim i) (runV E I (earlier p L claim i) σ)) := by
    simp only [stateAt, runV_eq, runS_append]
  rw [h, beforeQuery, after_append, after_append, ← previous_digest p L claim i E I σ W env,
    ← table_digest p L claim i E I _ W]
  generalize runV E I (throughFolds p L claim i) _ = τ
  by_cases next : i + 1 < p.rounds.length
  · have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
      rw [List.getElem?_eq_getElem next, getElem!_pos p.rounds (i + 1) next]
    simp only [next, ↓reduceIte, beforeDraw, after, List.foldl_cons, List.foldl_nil, OracleView.read, sr, rValue]
    rfl
  · have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt next)
    simp only [next, ↓reduceIte, beforeDraw, after, List.foldl_nil, OracleView.read, sr]
    rfl

theorem queried_transcript {p : Plan} {L : Lay} {claim : Nat} {E : Env} {I : Bytes} {σ : VSt}
    (env : E.p = p) (ok : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size claim L) σ).facts) (W : Words)
    (i : Nat) (hi : i < p.rounds.length) :
    let s := stateAt p L claim i E I σ
    let tr := decode p I W (Opening.phases p) σ.dig
    (tr[(beforeQuery p i).length]?).map Prod.snd =
      some (.q 0 ((List.range (p.rounds[i]!).t).map (position p i (indexAddr p i) I s.dig))) := by
  dsimp only
  rw [query_message p i hi, Option.map_some, query_draw p L claim i E I σ W env,
    (checked_prefix env ok hf i hi).2.2]
  rfl


/-! ## The combined claim, at the committed words -/

open PanZk.Zkvm.LastProofSteps (pubOf)

theorem bound_transcript (p : Plan) (hp : p ∈ plans) (layout : Front.Layout p)
    (L : Lay) (I : Bytes) (name : List UInt64)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False) :
    let W := words p L I
    let tr := OracleView.transcript p name I W
    ∃ bad : Nat → List Message → Msg Ext → Coin Ext → Bool,
      (∀ i pre m, i < (Opening.phases p).length →
        let cs := Opening.coinsOf p Opening.alphabet ((Opening.phases p)[i]!)
        2 ^ 128 * cs.countP (bad i pre m) ≤ cs.length) ∧
      (Opening.accepts p OracleView.roots (W 0) (OracleView.weight p name I) (OracleView.value p name I) tr = true →
        (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (W 0) T ∧ Front.Opened p name I T) ∨
        ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true) := by
  have cols : p.cols = none := by
    simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fits := Front.fits p layout name I (fun D R h => by rw [cols] at h; contradiction)
  obtain ⟨bad, hb, ha⟩ := Opening.opened_of_opening (pub := pubOf (stmtOf I)) p hp H
    (Front.sent p name I) fits (words p L I 0)
  exact ⟨bad, fun i pre m hi => (hb i pre m hi).2, ha (OracleView.transcript p name I (words p L I))⟩

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.checked_queries SolanaLift.LastProof.OpeningRun.point_eq
  SolanaLift.LastProof.OpeningRun.generated_needs
  SolanaLift.LastProof.OpeningRun.cap_source SolanaLift.LastProof.OpeningRun.generated_words
  SolanaLift.LastProof.OpeningRun.query_draw SolanaLift.LastProof.OpeningRun.queried_transcript
  SolanaLift.LastProof.OpeningRun.bound_transcript
