-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningSelection

/-!
# Which fresh calls suffice for a replay

Expose the actual input for each numbered challenge, with its position
in the compiled call sequence. Each message keeps only the proof fields
already absorbed and the stages committed in that very round.
-/

namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.FiatShamir.Lazy Dsig.Spine.OpeningIop Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

def startInputs (r : Row) (out : Output) (p : S → S) :=
  starts p (tape r out) {}

theorem startCount (r : Row) (hr : r.shapeOk = true) (out : Output) (p : S → S) :
    (startInputs r out p).length = openRounds r := by
  rw [startInputs, starts_length, tape_paid r hr]

theorem start_position (p : S → S) (bs : Tape) (st x : S)
    (h : x ∈ starts p bs st) :
    ∃ j, markedAt bs j = true ∧ (edges p bs st)[j]? = some (x,p x) := by
  induction bs generalizing st with
  | nil => cases h
  | cons a bs ih =>
    obtain ⟨m,w⟩ := a
    have tail (ht : x ∈ starts p bs (p (argument st w))) :
        ∃ j, markedAt ((m,w)::bs) j = true ∧ (edges p ((m,w)::bs) st)[j]? = some (x,p x) := by
      obtain ⟨j,hm,he⟩ := ih _ ht
      exact ⟨j+1,hm,he⟩
    cases m
    · exact tail h
    · rw [starts] at h
      simp only [↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0,rfl,rfl⟩
      · exact tail h

private theorem read_at (r : Row) (p : S → S) (ks : List Bool) (xs : List S)
    (len : xs.length = ks.length + 1) (i : Nat) (hi : i ≤ ks.length) :
    (readCoins r p ks xs).getD i noEntry.2 =
      let x := xs.getD i {}
      if i < ks.length then
        OpCoin.pair (fieldAt (p x) 0, if ks.getD i false then fieldAt (p x) 5 else zero)
      else terminal r p x := by
  induction ks generalizing xs i with
  | nil =>
    have : i = 0 := by simp at hi; omega
    subst i
    cases xs with
    | nil => simp at len
    | cons => rfl
  | cons b ks ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases i with
      | zero => simp [readCoins]
      | succ i =>
        simp only [readCoins, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
        exact ih xs (by simpa using len) i (by simpa using hi)

theorem starts_reply (r : Row) (hr : r.shapeOk = true) (out : Output) (p : S → S)
    (o : Oracles) (i : Nat) (hi : i < openRounds r) :
    reply r i p ((startInputs r out p).getD i {}) = coinAt (fsTx p r out o) i := by
  letI := Permutation.of p
  let cs := actual r out p
  let ks := kinds (commands r out)
  have klen : ks.length = wordVars r + 1 := by
    have h := (shape_facts r hr).1
    unfold ks
    rw [kinds_commands, List.length_append, List.length_replicate, List.length_replicate]
    omega
  have ksAt : ks.getD i false = decide (i ≤ totalFolds r) := by
    have hf : r.folds.sum = totalFolds r := by
      have hs := shape_facts r hr
      omega
    unfold ks
    rw [kinds_commands, hf, List.getD_eq_getElem?_getD]
    by_cases h : i ≤ totalFolds r
    · have lt : i < (List.replicate (totalFolds r + 1) true).length := by simp; omega
      rw [List.getElem?_append_left lt, List.getElem?_eq_getElem lt, List.getElem_replicate]
      simp [h]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.getElem?_replicate, h, decide_false]
      split <;> rfl
  have txCoins : (fsTx p r out o).map Prod.snd = readCoins r p ks (startInputs r out p) := by
    have h := tape_coins r out (commands_ready r out)
    refine Eq.trans ?_ h.symm
    change (fsTxOf out.pf o cs).map Prod.snd =
      ((cs.eta,cs.alpha) :: cs.rs).map OpCoin.pair ++ [.query cs.powWord cs.qIdx]
    simp [fsTxOf, List.map_map, Function.comp_def]
  have get : coinAt (fsTx p r out o) i =
      ((fsTx p r out o).map Prod.snd).getD i noEntry.2 := by
    simp only [coinAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (fsTx p r out o)[i]? <;> rfl
  unfold openRounds at hi
  rw [get, txCoins, read_at r p ks _ (by rw [klen, startCount r hr]; rfl) i (by omega)]
  simp only [reply, fieldCoin, ksAt, klen, decide_eq_true_eq, Nat.lt_succ_iff]

/-- No stage in a message is available to the selector before its
commitment. The verifier only reads stage s from stageRound r s. -/
def visible (r : Row) (t : OpTx) : OpTx :=
  (List.range t.length).map fun i =>
    ((proofAt r t i, fun s j => if stageRound r s = i then (msgAt t i).2 s j else zero),
      coinAt t i)

theorem visible_entry (r : Row) (t : OpTx) (i : Nat) :
    (visible r t).getD i noEntry =
      ((proofAt r t i, fun s j => if stageRound r s = i then (msgAt t i).2 s j else zero),
        coinAt t i) := by
  by_cases h : i < t.length
  · simp only [visible, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h, Option.map_some, Option.getD_some]
  · have e : t[i]? = none := List.getElem?_eq_none (by omega)
    have e' : (visible r t)[i]? = none := List.getElem?_eq_none (by simp [visible]; omega)
    simp [proofAt, msgAt, coinAt, List.getD_eq_getElem?_getD, e, e', noEntry, noOpMsg, emptyProof]

theorem visible_coin (r : Row) (t : OpTx) (i : Nat) :
    coinAt (visible r t) i = coinAt t i := by
  unfold coinAt
  rw [visible_entry]
  rfl

theorem visible_reads (r : Row) (t : OpTx) : readsSame r (visible r t) t := by
  have msg (i : Nat) : (msgAt (visible r t) i).1 = proofAt r t i := by
    unfold msgAt
    rw [visible_entry]
  refine ⟨by simp [visible], by simp only [coinsOf,visible_coin], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext s j
    simp only [mergedOracles, msgAt, visible_entry, ↓reduceIte]
  · simp only [mergedProof, msg, proofAt]
  · apply List.map_congr_left
    intro i _
    simp only [msg, proofAt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i < 1+i by omega)]
  · apply List.map_congr_left
    intro i _
    simp only [msg, proofAt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i < 1+i by omega)]
  · simp [mergedProof,msg,proofAt]
  · simp [mergedProof,msg,proofAt]

def label (r : Row) (A : Strategy Output) (p pinv : S → S) (o : Oracles) (i : Nat) : FieldTrial :=
  let out := (A.run p pinv).1
  let tx := visible r (fsTx p r out o)
  ⟨extracted r A p pinv, out.claims, tx.take i, msgAt tx i⟩

/-- Recover from numbered starts alone. In particular the caller does
not have to supply any equation identifying returned coins. -/
theorem recover (r : Row) (hr : r.shapeOk = true) (A : Strategy Output) (p pinv : S → S)
    (route : Route) (C : Continuation) (o : Oracles)
    (bind :
      let out := (A.run p pinv).1
      let c := actual r out p
      BindsTo r out.pf (extracted r A p pinv) o (c.rs.take (totalFolds r)) c.qIdx)
    (location : ∀ i, i < openRounds r →
      issued route p pinv (label r A p pinv o i)
        ((startInputs r (A.run p pinv).1 p).getD i {}) (finish C A) []) :
    Recovered r route p pinv A C := by
  let out := (A.run p pinv).1
  let tx := visible r (fsTx p r out o)
  have len : tx.length = openRounds r := by
    have hs := (@length_coinsBound_rs (Permutation.of p) (.turboShake r.target.digestBytes)
      r out.pf (@stmtTranscript (Permutation.of p) r out)).trans (shape_facts r hr).1
    simp only [tx, visible, List.length_map, List.length_range, fsTx, length_fsTxOf,
      coinsBoundP, hs, openRounds]
  refine ⟨o,tx,bind,visible_reads _ _,?_⟩
  intro u m c v hu
  change tx = u ++ (m,c)::v at hu
  have hi : u.length < openRounds r := by
    rw [← len, hu, List.length_append, List.length_cons]; omega
  have atU : tx.getD u.length noEntry = (m,c) := by
    rw [hu, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hs := location _ hi
  have eq : label r A p pinv o u.length = ⟨extracted r A p pinv,out.claims,u,m⟩ := by
    change FieldTrial.mk _ _ (tx.take u.length) (msgAt tx u.length) = _
    rw [show tx.take u.length = u by rw [hu,List.take_left], msgAt, atU]
  rw [eq] at hs
  have hc : reply r u.length p ((startInputs r out p).getD u.length {}) = c := by
    rw [starts_reply r hr out p o _ hi, ← visible_coin r]
    exact congrArg Prod.snd atU
  exact issued_to_marked r route p pinv _ c _ _ _ hs hc
where
  issued_to_marked (r : Row) (route : Route) (p pinv : S → S)
      (t : FieldTrial) (c : OpCoin) (x : S) (B : Strategy Output) (l : Log)
      (h : issued route p pinv t x B l) (eq : reply r t.pref.length p x = c) :
      marked r route p pinv t c B l := by
    induction B generalizing l with
    | done => exact False.elim h
    | inv a k ih => exact ih _ _ h
    | fwd a k ih =>
      rw [marked]
      rcases h with ⟨fresh, assigned, rfl⟩ | h
      · exact .inl ⟨fresh,assigned,eq⟩
      · exact .inr (ih _ _ h)

#assert_std_axioms startCount starts_reply visible_reads recover
end Dsig.Spine.OpeningFs.Query.Schedule
