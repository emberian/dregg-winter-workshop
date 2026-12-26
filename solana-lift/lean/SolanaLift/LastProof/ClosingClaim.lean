-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.ClosingValue

/-!
# From the emitted opening to its folded claim

Follow the claim through all quadratic rounds, the batches of row evaluations
and the last folds. The digest at a batch is the digest of its generated
prefix. The evaluations in that batch are those of the committed rows.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open OpenSpec (Lay openSt roundL openL placesOf secOf rNext finL sentAt oodAt gAt accAt roomOf rValue)
open OracleView (Words)
open Sections (sentAddr weightAddr claimState openingSteps)
open Opening (Phase)

set_option autoImplicit false
set_option maxHeartbeats 1100000

private def code (p : Plan) (L : Lay) (c i : Nat) (fin : Bool) (n : Nat) : List Step :=
  if fin then finalSteps p L c n else foldCode p L c i n

private def phase (i : Nat) (fin : Bool) (j : Nat) : Phase :=
  if fin then .fin j else .fold i j

private def atPoly (p : Plan) (i j : Nat) : Nat := proofAt + p.roundAt i + 48 * j

private def challenge (p : Plan) (L : Lay) (i j : Nat) : Nat := L.x + 24 * (p.bound i + j)

private theorem code_succ (p : Plan) (L : Lay) (c i j : Nat) (fin : Bool) (h : fin = true → i = p.rounds.length) :
    code p L c i fin (j + 1) = code p L c i fin j ++
      ((if fin = true ∧ j = 0 then [.next] else []) ++
       [.take (atPoly p i j) 48, .challenge (challenge p L i j),
        .round fRound2 2 c (atPoly p i j) (challenge p L i j)]) := by
  cases fin
  · simp [code, foldCode, atPoly, challenge, List.range_succ, List.flatMap_append]
  · rw [h rfl]
    simp [code, finalSteps, atPoly, challenge, List.range_succ, List.flatMap_append]

private def readD (d : Block) (fin : Bool) (j : Nat) := if fin = true ∧ j = 0 then sha d else d

private theorem advance (E : Env) (I : Bytes) (s : VSt) (j : Nat) (fin : Bool) :
    runS (Step.val E I) (if fin = true ∧ j = 0 then [.next] else []) s =
      { s with dig := readD s.dig fin j } := by
  by_cases h : fin = true ∧ j = 0 <;> simp only [readD, h, ↓reduceIte] <;> rfl

private theorem one_poly (p : Plan) (I : Bytes) (W : Words) (u : Opening.VSt Ext)
    (d : Block) (i j : Nat) (fin : Bool) (h : fin = true → i = p.rounds.length) :
    let a := atPoly p i j
    let d' := OracleView.absorb I (readD d fin j) a 48
    after p I W [phase i fin j] d = d' ∧
    (play p I W [phase i fin j] d u).claim =
      Opening.step2 u.claim (elt I a) (elt I (a + 24)) (coinOf d') := by
  cases fin
  · exact ⟨rfl, rfl⟩
  · rw [h rfl]
    simp only [readD, true_and]
    exact ⟨rfl, rfl⟩

private theorem two_coeffs (s : VSt) (a : Nat) (I : Bytes) (x z : Ext)
    (h0 : s.elts a = some (elt I a)) (h2 : s.elts (a + 24) = some (elt I (a + 24))) :
    roundVal x (fun j => s.val (a + 24 * j)) z 2 = Opening.step2 x (elt I a) (elt I (a + 24)) z := by
  rw [← VSt.val_of s h0, ← VSt.val_of s h2]
  rfl

private theorem eval_folds {p : Plan} {L : Lay} {c i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (sep : c + 24 ≤ L.x) (W : Words) (u : Opening.VSt Ext) (hc : s.elts c = some u.claim)
    (fin : Bool) (h : fin = true → i = p.rounds.length) (n : Nat)
    (ok : (runV E I (code p L c i fin n) s).ok)
    (co : ∀ j, j < n → s.elts (atPoly p i j) = some (elt I (atPoly p i j)) ∧
      s.elts (atPoly p i j + 24) = some (elt I (atPoly p i j + 24))) :
    let t := runV E I (code p L c i fin n) s
    let ps := (List.range n).map (phase i fin)
    t.dig = after p I W ps s.dig ∧ t.elts c = some (play p I W ps s.dig u).claim ∧
    ∀ x, input ≤ x → t.elts x = s.elts x := by
  induction n with
  | zero =>
    have e : code p L c i fin 0 = [] := by cases fin <;> rfl
    simp only [e, List.range_zero, List.map_nil]
    exact ⟨rfl, hc, fun _ _ => rfl⟩
  | succ j ih =>
    dsimp only
    rw [code_succ _ _ _ _ _ _ h] at ok ⊢
    obtain ⟨dig, cl, inp⟩ := ih (runV_append_ok _ _ _ _ _ ok) (fun k hk => co k (by omega))
    rw [run_append, runV_eq, runS_append, advance] at ok ⊢
    generalize runV E I (code p L c i fin j) s = t at ok dig cl inp ⊢
    simp only [runS_cons, runS_nil, Step.val, Step.val1, VSt.put_ok, VSt.need_ok] at ok
    have cz : challenge p L i j + 24 ≤ input := ok.1.2.2
    have cc : c + 24 ≤ input := ok.2.2.2.1.2
    have ca : c + 24 ≤ challenge p L i j := by unfold challenge; omega
    have le : input ≤ atPoly p i j := by
      have : input ≤ proofAt := by decide
      unfold atPoly
      omega
    let ps := (List.range j).map (phase i fin)
    let d := after p I W ps s.dig
    let z := coinOf (OracleView.absorb I (readD d fin j) (atPoly p i j) 48)
    let r := t.put (challenge p L i j) z
    obtain ⟨dg, value⟩ := one_poly p I W (play p I W ps s.dig u) d i j fin h
    simp only [List.range_succ (n := j), List.map_append, play_append, after_append, List.map_cons,
      List.map_nil, runS_cons, runS_nil, Step.val, Step.val1, VSt.put_dig, VSt.need_dig]
    rw [dig]
    refine ⟨dg.symm, ?_, ?_⟩
    · rw [VSt.put_self, value]
      have rc : r.elts c = some (play p I W ps s.dig u).claim := by
        unfold r
        rw [VSt.put_far _ _ (.inl ca), cl]
      have rz : r.elts (challenge p L i j) = some z := VSt.put_self _ _ _
      change some (roundVal (r.val c) (fun k => r.val (atPoly p i j + 24 * k)) (r.val (challenge p L i j)) 2) = _
      rw [VSt.val_of _ rc, VSt.val_of _ rz]
      apply congrArg some
      apply two_coeffs
      · unfold r
        rw [VSt.put_far _ _ (.inr (by omega)), inp _ le]
        exact (co j (by omega)).1
      · unfold r
        rw [VSt.put_far _ _ (.inr (by omega)), inp _ (by omega)]
        exact (co j (by omega)).2
    · intro x hx
      rw [VSt.put_far _ _ (.inr (by omega)), VSt.need_elts,
          VSt.put_far _ _ (.inr (by omega)), VSt.need_elts]
      exact inp x hx

private theorem claim_low : Front.claim + 24 ≤ input := by decide +kernel

private theorem fold_start {p : Plan} {i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (W : Words) (u : Opening.VSt Ext) (hc : s.elts Front.claim = some u.claim)
    (fin : Bool) (h : fin = true → i = p.rounds.length) (n : Nat) :
    let t := runV E I [.canon (proofAt + p.roundAt i) (2 * n)] s
    let v := runV E I (code p (layoutOf p) Front.claim i fin n) t
    v.ok → v.elts Front.claim = some (play p I W ((List.range n).map (phase i fin)) s.dig u).claim := by
  intro t v ok
  have lower : input ≤ proofAt := by decide
  have sep : Front.claim < proofAt + p.roundAt i := by have := claim_low; omega
  have hc' : t.elts Front.claim = some u.claim := by
    change (s.known I (proofAt + p.roundAt i) (2 * n)).elts _ = _
    rw [VSt.known_out _ _ _ _ _ (.inl sep), hc]
  refine (eval_folds (E := E) (I := I) (i := i) (s := t) (claim_separated p) W u hc' fin h n ok ?_).2.1
  intro j hj
  change (s.known I (proofAt + p.roundAt i) (2 * n)).elts _ = _ ∧
    (s.known I (proofAt + p.roundAt i) (2 * n)).elts _ = _
  unfold atPoly
  constructor <;> exact VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)

private theorem left_many (s : VSt) (t n x : Nat) (f : Nat → Ext) (h : x + 24 ≤ t) :
    (s.putMany t n f).elts x = s.elts x := by
  simp only [VSt.putMany]
  rw [ite_eq_right (by omega), ite_eq_left (Or.inl h)]

private theorem eq_claim {p : Plan} {i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (W : Words) (u : Opening.VSt Ext) (hc : s.elts Front.claim = some u.claim)
    (ok : (runV E I (throughFolds p (layoutOf p) Front.claim i) s).ok) :
    (runV E I (throughFolds p (layoutOf p) Front.claim i) s).elts Front.claim =
      some (play p I W (folds p i) s.dig u).claim := by
  have away : Front.claim + 24 ≤ (layoutOf p).table := by
    have b := claim_separated p
    simp only [layoutOf, OpenSpec.layOf] at b ⊢
    omega
  rw [throughFolds, run_append, run_append] at ok ⊢
  simp only [runV_eq, runS_cons, runS_nil, Step.val, Step.val1, left_many _ _ _ _ _ away, VSt.need_elts]
  exact fold_start (E := E) (I := I) (i := i) W u hc false (by simp) _ ok.1

private theorem query_claim {p : Plan} {i : Nat} (I : Bytes) (s : VSt) :
    (afterRows p (layoutOf p) i I s).elts Front.claim = s.elts Front.claim := by
  let L := layoutOf p
  have low := claim_separated p
  have away : Front.claim + 24 ≤ L.values ∧ Front.claim + 24 ≤ roomOf p L i ∧
      Front.claim + 24 ≤ L.nodes ∧ Front.claim + 24 ≤ L.drawn ∧ Front.claim + 24 ≤ L.second := by
    simp only [L, layoutOf, OpenSpec.layOf, roomOf] at low ⊢
    omega
  obtain ⟨v, a, b, d, e⟩ := away
  change (afterRows p L i I s).elts _ = _
  simp only [afterRows, queriesVal, placesOf, VSt.putWords]
  have h : ∀ (s : VSt) (n m : Nat), Front.claim + 24 ≤ n →
      (s.clear n m).elts Front.claim = s.elts Front.claim := by
    intro s n m h
    simp only [VSt.clear, ite_eq_left (Or.inl h)]
  rw [h _ _ _ a, left_many _ _ _ _ _ v]
  by_cases z : i = 0
  · simp only [secOf, ite_eq_left z]
    rw [h _ _ _ e, h _ _ _ b, h _ _ _ d]
    rfl
  · simp only [secOf, ite_eq_right z]
    have hz (s : VSt) : (s.clear 0 0).elts Front.claim = s.elts Front.claim := by
      simp [VSt.clear]
    rw [hz, h _ _ _ b, h _ _ _ d]
    rfl


private def tailOps (c a g y : Nat) : List Step :=
  [.op .mul a a g, .op .add a a y, .op .mul a a g, .op .add c c a]

private theorem tail_eval (E : Env) (I : Bytes) (s : VSt) (c a g y : Nat)
    (ca : SepN c a) (ga : SepN g a) (ya : SepN y a) :
    let t := runV E I (tailOps c a g y) s
    t.dig = s.dig ∧ t.elts c = some (CommRingOps.add (s.val c)
      (CommRingOps.mul (CommRingOps.add (CommRingOps.mul (s.val a) (s.val g)) (s.val y)) (s.val g))) := by
  refine ⟨rfl, ?_⟩
  simp only [tailOps, runV_eq, runS_cons, runS_nil, Step.val, Step.val1, FOp.val, VSt.put_self, VSt.val,
    VSt.need_elts, VSt.put_far _ _ ga, VSt.put_far _ _ ya, VSt.put_far _ _ ca, Option.getD_some]

private def horner (a g v n : Nat) : List Step :=
  .copy a (v + 24 * (n - 1)) :: (List.range (n - 1)).reverse.flatMap fun j =>
    [.op .mul a a g, .op .add a a (v + 24 * j)]

private theorem horner_eq (a g v n : Nat) (hn : 0 < n) :
    horner a g v n = OpenSpec.combineL a g ((List.range n).map (fun j => v + 24 * j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [horner, OpenSpec.combineL, List.range_succ (n := k),
    List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, ← List.map_reverse, List.flatMap_map]
  rfl

private def batch (c a g v y n : Nat) : List Step :=
  [.next, .challenge g] ++ horner a g v n ++ tailOps c a g y

private theorem batch_eval {E : Env} {I : Bytes} {s : VSt} {c a g v y n : Nat}
    (hn : 0 < n) (cv : c + 24 ≤ v) (vg : v + 24 * n ≤ g) (ga : g + 24 ≤ a)
    (yi : input ≤ y) (ok : (runV E I (batch c a g v y n) s).ok) (z : Nat → Ext)
    (rows : ∀ j, j < n → s.elts (v + 24 * j) = some (z j)) :
    let t := runV E I (batch c a g v y n) s
    t.dig = sha s.dig ∧ t.elts c = some (CommRingOps.add (s.val c)
      (Opening.batchTerm (coinOf t.dig) ((List.range n).map z) (s.val y))) := by
  have room : Room a 24 := by
    have good := runV_append_ok _ _ _ _ _ (show (runV E I
      ([.next, .challenge g] ++ horner a g v n ++ tailOps c a g y) s).ok from ok)
    rw [run_append, horner, runV_eq, runS_cons] at good
    have h := runS_ok (sv := Step.val E I) (val_ok E I) _ _ good
    exact h.2.1
  let x := runV E I [.next, .challenge g] s
  let t := runV E I (horner a g v n) x
  let vals := (List.range n).map fun j => v + 24 * j
  have keep (k : Nat) (hk : SepN k g) : x.elts k = s.elts k := VSt.put_far _ _ hk
  have xs : x.elts g = some (coinOf (sha s.dig)) := VSt.put_self _ _ _
  have valid (j : Nat) (hj : j < n) : x.elts (v + 24 * j) = some (z j) := by
    rw [keep _ (.inl (by omega)), rows j hj]
  have hv (k : Nat) (hk : k ∈ vals) : x.elts k = some (x.val k) ∧ SepN k a := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have h := List.mem_range.mp hj
    rw [VSt.val_of x (valid j h)]
    exact ⟨valid j h, .inl (by omega)⟩
  have nonempty : vals ≠ [] := by
    intro he
    have len : vals.length = n := by simp [vals]
    rw [he, List.length_nil] at len
    omega
  have eq : runS (Step.val E I) (OpenSpec.combineL a g vals) x = t := by
    rw [← runV_eq]
    unfold t
    rw [horner_eq _ _ _ _ hn]
  obtain ⟨atA, far, _, _, dig, _⟩ := OpenSpec.combine_val (flat_val E I) a g _ x.val vals x t eq
    nonempty room (.inl ga) xs hv
  have map : vals.map x.val = (List.range n).map z := by
    rw [show vals = (List.range n).map (fun j => v + 24 * j) from rfl, List.map_map]
    exact List.map_congr_left fun j hj => VSt.val_of _ (valid j (List.mem_range.mp hj))
  rw [map] at atA
  have tc : t.val c = s.val c := by
    unfold VSt.val
    rw [far c (.inl (by omega)), keep c (.inl (by omega))]
  have tg : t.val g = coinOf (sha s.dig) :=
    VSt.val_of _ ((far g (.inl ga)).trans xs)
  have ta : a + 24 ≤ y := Nat.le_trans room.2 yi
  have ty : t.val y = s.val y := by
    unfold VSt.val
    rw [far y (.inr ta), keep y (.inr (by omega))]
  have d : t.dig = sha s.dig := dig
  have e := tail_eval E I t c a g y (.inl (by omega)) (.inl ga) (.inr ta)
  dsimp only
  rw [batch, run_append, run_append]
  change (runV E I (tailOps c a g y) t).dig = _ ∧ (runV E I (tailOps c a g y) t).elts c = _
  rw [e.1, e.2, d, tc, VSt.val_of t atA, tg, ty]
  exact ⟨rfl, rfl⟩


private def combineRows (p : Plan) (L : Lay) (i : Nat) : List Step :=
  batch Front.claim (accAt p L i) (gAt p L i) L.values (rValue p proofAt i) (p.rounds[i]!).t

private theorem split_rows (p : Plan) (L : Lay) (i : Nat) :
    earlier p L Front.claim (i + 1) =
      throughQuery p L Front.claim i ++ (if i + 1 < p.rounds.length then combineRows p L i else []) := by
  rw [earlier, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases h : i + 1 < p.rounds.length
  · have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
      rw [List.getElem?_eq_getElem h, getElem!_pos p.rounds (i + 1) h]
    simp only [throughQuery, earlier, throughFolds, beforeDraw, roundL, queryStep, foldCode,
      capAddr, indexAddr, finalAddr, sr, h, ↓reduceIte, combineRows, batch, horner, tailOps,
      List.append_assoc, List.cons_append, List.nil_append]
  · have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
    simp only [throughQuery, earlier, throughFolds, beforeDraw, roundL, queryStep, foldCode,
      capAddr, indexAddr, finalAddr, sr, h, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil]

private theorem through_rows (p : Plan) (L : Lay) (i : Nat) (E : Env) (I : Bytes) (s : VSt) (env : E.p = p) :
    runV E I (throughQuery p L Front.claim i) s =
      afterRows p L i I (stateAt p L Front.claim i E I s) := by
  rw [throughQuery, runV_eq, runS_append, runS_cons, runS_nil]
  simp only [queryStep, Step.val, Step.val1, env, afterRows, stateAt, runV_eq]

private theorem room_max (l : List Nat) (n : Nat) :
    n ≤ l.foldl max n ∧ ∀ k ∈ l, k ≤ l.foldl max n := by
  induction l generalizing n with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max n a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 _ h

private theorem before_ood (p : Plan) (i : Nat) (hi : i < p.rounds.length) :
    let L := layoutOf p
    L.table + 24 * 2 ^ (p.rounds[i]!).k ≤ oodAt p L i := by
  have h : 2 ^ (p.rounds[i]!).k ≤ OpenSpec.tableRooms p := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply (room_max (p.rounds.map (·.k)) p.fin).2
    exact List.mem_map.mpr ⟨p.rounds[i]!, by rw [getElem!_pos p.rounds i hi]; exact List.getElem_mem hi, rfl⟩
  simp only [layoutOf, OpenSpec.layOf, oodAt, roomOf]
  omega

private theorem rows_inputs {p : Plan} {i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (ok : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).ok)
    (hi : i < p.rounds.length) (W : Words) (u : Opening.VSt Ext)
    (hc : (runV E I (earlier p (layoutOf p) Front.claim i) s).elts Front.claim = some u.claim) :
    let L := layoutOf p
    let q := stateAt p L Front.claim i E I s
    let d := (runV E I (earlier p L Front.claim i) s).dig
    q.elts Front.claim = some (play p I W (folds p i) d u).claim ∧
    (∀ b, b < 2 ^ (p.rounds[i]!).k →
      q.val (L.table + 24 * b) = eqTab (alphas p i I d (p.rounds[i]!).k) b) ∧
    (i + 1 < p.rounds.length → q.elts (rValue p proofAt i) = some (elt I (rValue p proofAt i))) := by
  let L := layoutOf p
  let q := stateAt p L Front.claim i E I s
  let t := runV E I (earlier p L Front.claim i) s
  let f := runV E I (throughFolds p L Front.claim i) t
  obtain ⟨tail, he⟩ := query_prefix p L Front.claim i hi
  rw [he] at ok
  have through := runV_append_ok _ _ _ _ _ (runV_append_ok _ _ _ _ _ (runV_append_ok _ _ _ _ _ ok))
  rw [run_append] at through
  have okf : f.ok := through
  have room : L.table + 24 * 2 ^ (p.rounds[i]!).k ≤ input := by
    unfold f throughFolds at okf
    rw [run_append] at okf
    exact okf.2.1.2
  have lower : input ≤ proofAt := by decide
  have qp : q = runV E I (beforeDraw p L i) f := by
    unfold q stateAt f t
    rw [run_append, run_append]
  have keep (x : Nat) (hx : x + 24 ≤ L.table + 24 * 2 ^ (p.rounds[i]!).k) :
      q.elts x = f.elts x := by
    rw [qp, beforeDraw]
    cases sr : p.rounds[i + 1]? with
    | none =>
      simp only [runV_eq, List.cons_append, List.nil_append, runS_cons, runS_nil, Step.val, Step.val1,
        VSt.fact_elts, VSt.need_elts]
      rw [VSt.known_out _ _ _ _ _ (.inl (by unfold rNext; omega))]
      rfl
    | some r =>
      simp only [runV_eq, List.cons_append, List.nil_append, runS_cons, runS_nil, Step.val, Step.val1,
        VSt.fact_elts, VSt.need_elts]
      have hxv : x < rNext p proofAt i := by unfold rNext; omega
      rw [VSt.known_out _ _ _ _ _ (.inl (Nat.lt_of_lt_of_le hxv (Nat.le_add_right _ _))), VSt.need_elts, VSt.put_far _ _ (.inl
        (Nat.le_trans hx (before_ood p i hi)))]
      rfl
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h : Front.claim + 24 ≤ L.table + 24 * 2 ^ (p.rounds[i]!).k := by
      have low := claim_separated p
      simp only [L, layoutOf, OpenSpec.layOf] at low ⊢
      omega
    exact (keep Front.claim h).trans (eq_claim W u hc through)
  · intro b hb
    exact VSt.val_of _ ((keep (L.table + 24 * b) (by omega)).trans
      (through_eq p L Front.claim i E I t (claim_separated p) b hb))
  · intro h
    have sr : p.rounds[i + 1]? = some p.rounds[i + 1]! := by
      rw [List.getElem?_eq_getElem h, getElem!_pos p.rounds (i + 1) h]
    change q.elts _ = _
    rw [qp, beforeDraw, rValue, sr]
    simp only [runV_eq, List.cons_append, List.nil_append, runS_cons, runS_nil, Step.val, Step.val1,
      VSt.fact_elts, VSt.need_elts]
    exact VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)

/-- The query's table inputs, in the draw order of the verifier. -/
private noncomputable def symbolsAt (p : Plan) (L : Lay) (i : Nat) (I : Bytes) (q : VSt)
    (a : List Ext) (j : Nat) :=
  evalRow p i (capAddr p L i) (secOf rootTable.size L i) I a (position p i (indexAddr p i) I q.dig j)

private theorem batch_at {p : Plan} {i : Nat} {E : Env} {I : Bytes} {s : VSt}
    (env : E.p = p)
    (ok : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).facts)
    (roots : LoadedRoots I) (clear : ¬ Clash p (layoutOf p) Front.claim E I s)
    (next : i + 1 < p.rounds.length)
    (a : List Ext)
    (tab : ∀ b, b < 2 ^ (p.rounds[i]!).k →
      (stateAt p (layoutOf p) Front.claim i E I s).val ((layoutOf p).table + 24 * b) = eqTab a b)
    (ood : (stateAt p (layoutOf p) Front.claim i E I s).elts (rValue p proofAt i) =
      some (elt I (rValue p proofAt i))) :
    let L := layoutOf p
    let q := stateAt p L Front.claim i E I s
    let t := runV E I (earlier p L Front.claim (i + 1)) s
    t.elts Front.claim = some (CommRingOps.add (q.val Front.claim) (Opening.batchTerm
      (coinOf t.dig) ((List.range (p.rounds[i]!).t).map (symbolsAt p L i I q a)) (elt I (rValue p proofAt i)))) := by
  let L := layoutOf p
  let q := stateAt p L Front.claim i E I s
  let u := afterRows p L i I q
  have hi : i < p.rounds.length := by omega
  obtain ⟨good, facts, _⟩ := checked_prefix env ok hf i hi
  have hn := query_needs good
  have rows := (checked_queries roots good facts a tab).resolve_left (fun e => clear ⟨i, hi, e⟩)
  have count : 0 < (p.rounds[i]!).t := hn.1
  have away : L.values + 24 * (p.rounds[i]!).t ≤ roomOf p L i ∨
      roomOf p L i + 8 * (p.rounds[i]!).t ≤ L.values :=
    (List.pairwise_cons.mp hn.2.2.2.2.1).1 _ List.mem_cons_self
  have sep : Front.claim + 24 ≤ L.values ∧ L.values + 24 * (p.rounds[i]!).t ≤ gAt p L i := by
    have hc := claim_separated p
    simp only [L, layoutOf, OpenSpec.layOf, gAt, oodAt, roomOf] at away hc ⊢
    omega
  have lower : input ≤ rValue p proofAt i := by
    have low : input ≤ proofAt := by decide
    rw [rValue, List.getElem?_eq_getElem next]
    exact Nat.le_trans (Nat.le_trans low (Nat.le_add_right _ _)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have oy : u.val (rValue p proofAt i) = elt I (rValue p proofAt i) := by
    apply VSt.val_of
    exact (query_input hn _ lower).trans ood
  have claim : u.val Front.claim = q.val Front.claim := by
    unfold u VSt.val
    rw [query_claim]
  have eq : runV E I (earlier p L Front.claim (i + 1)) s = runV E I (combineRows p L i) u := by
    rw [split_rows, ite_eq_left next, run_append, through_rows _ _ _ _ _ _ env]
  have run : (runV E I (combineRows p L i) u).ok := by
    rw [← eq]
    obtain ⟨tail, he⟩ := query_prefix p L Front.claim (i + 1) next
    rw [he] at ok
    exact runV_append_ok _ _ _ _ _ (runV_append_ok _ _ _ _ _ (runV_append_ok _ _ _ _ _
      (runV_append_ok _ _ _ _ _ ok)))
  have e := batch_eval (E := E) (I := I) (s := u) (a := accAt p L i) count sep.1 sep.2 (Nat.le_refl _)
    lower run (symbolsAt p L i I q a) (fun j hj => (rows j hj).1)
  change (runV E I (earlier p L Front.claim (i + 1)) s).elts Front.claim = _
  rw [eq]
  have final := e.2
  rw [claim, oy] at final
  exact final

private theorem protocol_batch (p : Plan) (L : Lay) (I : Bytes) (i : Nat) (d : Block)
    (u : Opening.VSt Ext) (q : VSt) (a : List Ext) (next : i + 1 < p.rounds.length)
    (hw : u.word = words p L I i)
    (ha : (u.alpha.drop (p.bound i)).take (p.rounds[i]!).k = a)
    (coin : (OracleView.read p I (words p L I) (after p I (words p L I) [.ood i] d) (.query i)).1.2 =
      .q 0 (draws p i I q)) :
    let W := words p L I
    let ps := [Phase.ood i, .query i, .gam i]
    (play p I W ps d u).claim = CommRingOps.add u.claim (Opening.batchTerm (coinOf (after p I W ps d))
      ((List.range (p.rounds[i]!).t).map (symbolsAt p L i I q a)) (elt I (rValue p proofAt i))) := by
  let W := words p L I
  let d' := after p I W [.ood i] d
  let w := play p I W [.ood i] d u
  let m := (OracleView.read p I W d' (.query i)).1
  let z := Opening.vstep p OracleView.roots w (.query i) m.1 m.2
  have msg : m.1 = .val (elt I (rValue p proofAt i)) := by
    simp only [m, OracleView.read, List.getElem?_eq_getElem next]
  have ne : i + 1 ≠ p.rounds.length := Nat.ne_of_lt next
  have cw : w.claim = u.claim := rfl
  have ww : w.word = words p L I i := hw
  have aw : (w.alpha.drop (p.bound i)).take (p.rounds[i]!).k = a := ha
  change m.2 = _ at coin
  have zs : z.claim = u.claim ∧ z.vals = (List.range (p.rounds[i]!).t).map (symbolsAt p L i I q a) ∧
      z.oodv = elt I (rValue p proofAt i) := by
    unfold z
    rw [msg, coin]
    simp only [Opening.vstep, ne, decide_false, cw, ww, aw, draws, List.map_map]
    simp only [true_and, and_true] <;> rfl
  let g := coinOf (after p I W [.ood i, .query i, .gam i] d)
  change CommRingOps.add z.claim (Opening.batchTerm g z.vals z.oodv) = _
  rw [zs.1, zs.2.1, zs.2.2]


private theorem last_claim (p : Plan) (I : Bytes) (W : Words) (d : Block)
    (u : Opening.VSt Ext) (i : Nat) (last : i + 1 = p.rounds.length) :
    (play p I W [.query i] d u).claim = u.claim := by
  have sr : p.rounds[i + 1]? = none := List.getElem?_eq_none (by omega)
  simp only [play, OracleView.decode, OracleView.read, OracleView.draw, sr, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, Opening.vstep, decide_eq_true last]

private theorem all_rounds {p : Plan} {E : Env} {I : Bytes} {s : VSt}
    (env : E.p = p)
    (ok : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).facts)
    (roots : LoadedRoots I) (clear : ¬ Clash p (layoutOf p) Front.claim E I s)
    (v : Ext) (hv : s.elts Front.claim = some v) (n : Nat) (hn : n ≤ p.rounds.length) :
    let L := layoutOf p
    let W := words p L I
    (runV E I (earlier p L Front.claim n) s).elts Front.claim =
      some (play p I W (previous p n) s.dig (start W v)).claim := by
  induction n with
  | zero => exact hv
  | succ i ih =>
    let L := layoutOf p
    let W := words p L I
    let d := after p I W (previous p i) s.dig
    let u := play p I W (previous p i) s.dig (start W v)
    let f := play p I W (folds p i) d u
    let d' := after p I W (folds p i) d
    let q := stateAt p L Front.claim i E I s
    let a := alphas p i I d (p.rounds[i]!).k
    have hi : i < p.rounds.length := hn
    obtain ⟨claim, tab, ood⟩ := rows_inputs ok hi W u (ih (by omega))
    rw [previous_digest _ _ _ _ _ _ _ W env] at claim tab
    have prev : previous p (i + 1) = previous p i ++ folds p i ++
        (if i + 1 < p.rounds.length then [.ood i, .query i, .gam i] else [.query i]) := by
      simp only [previous, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, roundPhases, List.append_assoc]
    dsimp only
    rw [prev, play_append, play_append, after_append]
    by_cases next : i + 1 < p.rounds.length
    · rw [ite_eq_left next]
      obtain ⟨_, len, word⟩ := previous_ok env ok hf (claim_separated p) roots clear v i (by omega)
      obtain ⟨_, al, ww, _⟩ := folded p i I W d u (p.rounds[i]!).k
      have hw : f.word = W i := ww.trans (word hi)
      have ha : (f.alpha.drop (p.bound i)).take (p.rounds[i]!).k = a := by
        have l : u.alpha.length = p.bound i := len
        have size : (alphas p i I d (p.rounds[i]!).k).length = (p.rounds[i]!).k := by
          rw [alphas, List.length_map, List.length_range]
        change f.alpha = u.alpha ++ a at al
        change a.length = _ at size
        rw [al, ← l, List.drop_left, List.take_of_length_le (Nat.le_of_eq size)]
      have draw := query_draw p L Front.claim i E I s W env
      have grind := (checked_prefix env ok hf i hi).2.2
      dsimp only at draw
      rw [grind, beforeQuery, ite_eq_left next, after_append, after_append] at draw
      have prot := protocol_batch p L I i d' f q a next hw ha draw
      have e := batch_at env ok hf roots clear next a tab (ood next)
      have dig : (runV E I (earlier p L Front.claim (i + 1)) s).dig =
          after p I W [.ood i, .query i, .gam i] d' := by
        rw [previous_digest _ _ _ _ _ _ _ W env, prev, ite_eq_left next, after_append, after_append]
      dsimp only at e
      rw [dig, VSt.val_of _ claim] at e
      exact e.trans (congrArg some prot.symm)
    · have last : i + 1 = p.rounds.length := by omega
      rw [ite_eq_right next, split_rows, ite_eq_right next, List.append_nil,
        through_rows _ _ _ _ _ _ env, query_claim, last_claim p I W d' f i last]
      exact claim


private theorem dot_frame (p : Plan) (E : Env) (I : Bytes) (s : VSt) :
    (runV E I (finalDot p (layoutOf p)) s).elts Front.claim = s.elts Front.claim := by
  have away : Front.claim + 24 ≤ (layoutOf p).table ∧
      Front.claim + 24 ≤ sentAt p (layoutOf p) := by
    have hc := claim_separated p
    simp only [layoutOf, OpenSpec.layOf, sentAt, roomOf] at hc ⊢
    omega
  simp only [finalDot, runV_eq, runS_cons, runS_nil, Step.val, Step.val1]
  rw [VSt.put_far _ _ (.inl away.2), VSt.need_elts, left_many _ _ _ _ _ away.1, VSt.need_elts]

/-- Each step of the full opening updates the same claim as its decoded
phase. The initial claim is the element already present at the claim address. -/
theorem folded_claim {p : Plan} {E : Env} {I : Bytes} {s : VSt}
    (env : E.p = p)
    (ok : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).ok)
    (hf : (runV E I (openL p proofAt proofAt rootTable.size Front.claim (layoutOf p)) s).facts)
    (roots : LoadedRoots I) (v : Ext) (hv : s.elts Front.claim = some v) :
    let L := layoutOf p
    let W := words p L I
    Clash p L Front.claim E I s ∨
      (runV E I (openL p proofAt proofAt rootTable.size Front.claim L) s).elts Front.claim =
        some (play p I W (Opening.phases p) s.dig (start W v)).claim := by
  by_cases clash : Clash p (layoutOf p) Front.claim E I s
  · exact .inl clash
  right
  let L := layoutOf p
  let W := words p L I
  let u := play p I W (previous p p.rounds.length) s.dig (start W v)
  let t := runV E I (earlier p L Front.claim p.rounds.length) s
  have h : t.elts Front.claim = some u.claim := all_rounds env ok hf roots clash v hv _ (Nat.le_refl _)
  have dig : t.dig = after p I W (previous p p.rounds.length) s.dig :=
    previous_digest p L Front.claim _ E I s W env
  have phases : Opening.phases p = previous p p.rounds.length ++ (List.range p.fin).map Phase.fin := rfl
  rw [opening_split] at ok ⊢
  have good := runV_append_ok _ _ _ _ _ ok
  rw [run_append, run_append] at good
  rw [run_append, dot_frame, run_append, run_append, phases, play_append, ← dig]
  exact fold_start (p := p) (E := E) (I := I) (i := p.rounds.length) W u h true
    (fun _ => rfl) p.fin good

attribute [local irreducible] runV mainSteps claimState

/-- The end of the emitted opening holds the decoded claim on this same
proof. The sole exceptional branch witnesses a conflict in an actual query. -/
theorem emitted_claim {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans) (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts Front.claim =
        some (ending p cap I).claim := by
  obtain ⟨good, facts, hc, dig⟩ := opening_checked (supported_layout p hp) ok hf
  rcases folded_claim (p := p) (E := envOf p cap false) (I := I) (s := claimState p cap I) rfl
      good facts loaded.roots (OracleView.value p (circuitName p cap) I) hc with clash | h
  · exact .inl clash
  rw [dig] at h
  exact .inr h

/-- A substituted claim differing from the decoded one forces a conflict
on one of the paths opened by the verifier. -/
#tooth changed_folded_claim : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}, p ∈ plans → Installed cap I →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    ∀ y, y ≠ (ending p cap I).claim →
    (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts Front.claim = some y →
    collisionAt p cap I := by
  intro p cap I hp loaded ok hf y ne h
  exact (emitted_claim hp loaded ok hf).resolve_right fun eq => ne (Option.some.inj (h.symm.trans eq))

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.folded_claim SolanaLift.LastProof.OpeningRun.emitted_claim
  SolanaLift.LastProof.OpeningRun.changed_folded_claim
