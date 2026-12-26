-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningDuplexCharge

/-!
# Accounting for a replay of the opening

A replay relates the real bound verifier to an oracle transcript. Messages
may omit future proof data, provided the verifier reads the same values.
For each field round locate the fresh forward input that fixed the round.
No state function enters the definition of a replay.

For a false statement, every accepting replay either flips the state in the
last (grinding and query) round, or incurs the field charge. The residual
event retains missing replays and last-round flips explicitly.
-/

namespace Dsig.Spine.OpeningFs
open Dsig.Emit Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.OpeningIop
open Dsig.Spine.OpeningExtract (extract0)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false

/-- A particular round is assigned to a fresh call on this very run.
Inverse queries still update the partial permutation. -/
def located (r : Row) (route : Route) (p pinv : KeccakState → KeccakState)
    (t : FieldTrial) (c : OpCoin) : Strategy Output → Lazy.Log → Prop
  | .done _, _ => False
  | .fwd x k, l =>
    (¬ Lazy.Seen l false x ∧ route l x = some t ∧ fieldCoin r t.pref.length (p x) = c) ∨
      located r route p pinv t c (k (p x)) ((x, p x) :: l)
  | .inv x k, l => located r route p pinv t c (k (pinv x)) ((pinv x, x) :: l)

theorem locate_first (r : Row) (t : FieldTrial) (x : KeccakState) (o : Output)
    (p pinv : KeccakState → KeccakState) :
    located r (fun _ _ => some t) p pinv t (fieldCoin r t.pref.length (p x))
      (.fwd x (fun _ => .done o)) [] ∧
    ¬ located r (fun _ _ => some t) p pinv t (fieldCoin r t.pref.length (p x))
      (.fwd x (fun _ => .done o)) [(x, p x)] := by
  simp [located, Lazy.Seen, Lazy.key]

private theorem locate_flip (r : Row) (St : StateFn) (route : Route)
    (p pinv : KeccakState → KeccakState) (t : FieldTrial) (c : OpCoin)
    (hf : FalseFor r t.x0 t.claims) (hi : t.pref.length ≤ wordVars r)
    (hd : St t.x0 t.claims t.pref = false) (hl : St t.x0 t.claims (t.pref ++ [(t.msg, c)]) = true)
    (A : Strategy Output) (l : Lazy.Log) (h : located r route p pinv t c A l) :
    Lazy.hit (duplexTest r St route) p pinv A l = true := by
  induction A generalizing l with
  | done => exact False.elim h
  | fwd x k ih =>
    rw [Lazy.hit, Bool.or_eq_true]
    rcases h with ⟨fresh, assigned, rfl⟩ | next
    · left
      simp only [Lazy.charge, fresh, ↓reduceIte, duplexTest, fieldTest, Bool.false_eq_true,
        assigned, hf, hi, hd, and_self, hl, Bool.true_or]
    · exact .inr (ih _ _ next)
  | inv x k ih =>
    rw [Lazy.hit, Bool.or_eq_true]
    exact .inr (ih _ _ h)

/-- Proof values inspected by the interactive checks. The roots and
Merkle paths are checked by binding, never copied into an earlier round. -/
def readsSame (r : Row) (a b : OpTx) : Prop :=
  a.length = b.length ∧ coinsOf r a = coinsOf r b ∧ mergedOracles r a = mergedOracles r b ∧
    (mergedProof r a).lanes = (mergedProof r b).lanes ∧
    (mergedProof r a).sumcheck = (mergedProof r b).sumcheck ∧
    (mergedProof r a).terms = (mergedProof r b).terms ∧
    (mergedProof r a).final = (mergedProof r b).final ∧
    (mergedProof r a).nonce = (mergedProof r b).nonce

/-- Retain only the proof fields available at this round. Round zero
has the lanes. Round 1+i has messages through i. The final polynomial
and nonce appear at their own rounds. Oracle values and coins are kept. -/
def proofAt (r : Row) (t : OpTx) (i : Nat) : Proof :=
  let pf := (msgAt t i).1
  { emptyProof with
    lanes := pf.lanes
    sumcheck := pf.sumcheck.take i
    terms := pf.terms.take i
    final := if 1 + totalFolds r ≤ i then pf.final else []
    nonce := if 1 + wordVars r ≤ i then pf.nonce else 0 }

def restrictTx (r : Row) (t : OpTx) : OpTx :=
  (List.range t.length).map fun i => ((proofAt r t i, (msgAt t i).2), coinAt t i)

private theorem restrict_entry (r : Row) (t : OpTx) (i : Nat) :
    (restrictTx r t).getD i noEntry = ((proofAt r t i, (msgAt t i).2), coinAt t i) := by
  by_cases h : i < t.length
  · simp only [restrictTx, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h, Option.map_some, Option.getD_some]
  · have e : t[i]? = none := List.getElem?_eq_none (by omega)
    have e' : (restrictTx r t)[i]? = none :=
      List.getElem?_eq_none (by simp [restrictTx]; omega)
    simp [proofAt, msgAt, coinAt, List.getD_eq_getElem?_getD, e, e', noEntry, noOpMsg, emptyProof]

/-- Future entries and Merkle authentication data can be removed from
each message without changing any read of the interactive verifier. -/
theorem restrict_reads (r : Row) (t : OpTx) : readsSame r (restrictTx r t) t := by
  have coins (i : Nat) : coinAt (restrictTx r t) i = coinAt t i := by
    unfold coinAt
    rw [restrict_entry]
    rfl
  have msg (i : Nat) : msgAt (restrictTx r t) i = (proofAt r t i, (msgAt t i).2) := by
    unfold msgAt
    rw [restrict_entry]
    rfl
  refine ⟨by simp [restrictTx], by simp only [coinsOf, coins], by funext s; simp only [mergedOracles, msg],
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mergedProof, msg, proofAt]
  · apply List.map_congr_left
    intro i _
    simp only [msg, proofAt, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show i < 1 + i by omega)]
  · apply List.map_congr_left
    intro i _
    simp only [msg, proofAt, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show i < 1 + i by omega)]
  · simp [mergedProof, msg, proofAt]
  · simp [mergedProof, msg, proofAt]

private theorem replay_accept (r : Row) (x0 : Nat → GF2_64) (claims : List (Claim E))
    (a b : OpTx) (h : readsSame r a b) :
    iopAccepts r x0 claims a = iopAccepts r x0 claims b := by
  obtain ⟨_, coins, objs, lanes, sc, terms, fin, nonce⟩ := h
  have go (tf i : Nat) (v : E) (xs : List (E × E)) :
      claimGo (mergedProof r a) tf i v xs = claimGo (mergedProof r b) tf i v xs := by
    induction xs generalizing i v with
    | nil => rfl
    | cons x xs ih => rw [claimGo, claimGo, sc, terms, ih]
  have lanesEq : laneEvalsOf (mergedProof r a) = laneEvalsOf (mergedProof r b) := by
    funext i j
    simp only [laneEvalsOf, lanes]
  have hc : colsOk claims (mergedProof r a) = colsOk claims (mergedProof r b) := by
    unfold colsOk
    rw [lanesEq]
  have hs : sumcheckOk r claims (mergedProof r a) (coinsOf r b) =
      sumcheckOk r claims (mergedProof r b) (coinsOf r b) := by
    apply Bool.eq_iff_iff.mpr
    unfold sumcheckOk
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [sigmaOf, lanesEq, go, fin]
  simp only [iopAccepts, coins, objs, lanes, fin, nonce, hc, hs]

theorem restrict_accepts (r : Row) (x0 : Nat → GF2_64) (claims : List (Claim E)) (t : OpTx) :
    iopAccepts r x0 claims (restrictTx r t) = iopAccepts r x0 claims t :=
  replay_accept r x0 claims _ _ (restrict_reads r t)

variable (r : Row) (route : Route) (A : Strategy Output) (p pinv : KeccakState → KeccakState)

def extracted : Nat → GF2_64 :=
  extract0 r.target.digestBytes r (A.run p pinv).2 (A.run p pinv).1.root

def Replay (pref : OpTx) (last : OpMsg × OpCoin) : Prop :=
  let out := (A.run p pinv).1
  let cs := coinsBoundP p (.turboShake r.target.digestBytes) r out.pf
    (@stmtTranscript (Duplex.Permutation.of p) r out)
  (∃ o, BindsTo r out.pf (extracted r A p pinv) o (cs.rs.take (totalFolds r)) cs.qIdx ∧
    readsSame r (pref ++ [last]) (fsTx p r out o)) ∧
  ∀ u m c v, pref = u ++ (m,c) :: v →
    located r route p pinv ⟨extracted r A p pinv, out.claims, u, m⟩ c A []

def residual (St : StateFn) : Prop :=
  let state := St (extracted r A p pinv) (A.run p pinv).1.claims
  FsEvent r A p pinv ∧
    ((¬ ∃ t e, Replay r route A p pinv t e) ∨
      ∃ t e, Replay r route A p pinv t e ∧ state t = false ∧ state (t ++ [e]) = true)

private theorem flip_split (f : OpTx → Bool) (t : OpTx) (h₀ : f [] = false) (h : f t = true) :
    ∃ u m c v, t = u ++ (m,c) :: v ∧ f u = false ∧ f (u ++ [(m,c)]) = true := by
  induction t generalizing f with
  | nil => simp [h₀] at h
  | cons a t ih =>
    by_cases ha : f [a] = true
    · exact ⟨[], a.1, a.2, t, rfl, h₀, ha⟩
    obtain ⟨u,m,c,v,hu,hd,hl⟩ := ih (fun l => f (a::l)) (Bool.eq_false_iff.mpr ha) h
    exact ⟨a::u,m,c,v, by rw [hu]; rfl, hd, hl⟩

/-- Relate the actual acceptance and extracted word to a charged call or
one of the two remaining events. -/
theorem fsEvent_cases (St : StateFn) (err : Nat → Frac) (hr : RbrPremises r St err)
    (hv : r.folds.sum + r.finalVars = wordVars r) (h : FsEvent r A p pinv) :
    Lazy.hit (duplexTest r St route) p pinv A [] = true ∨ residual r route A p pinv St := by
  by_cases rep : ∃ t e, Replay r route A p pinv t e
  · obtain ⟨t, e, hrep⟩ := rep
    obtain ⟨o, hb, hs⟩ := hrep.1
    let out := (A.run p pinv).1
    let x0 := extracted r A p pinv
    have hf : FalseFor r x0 out.claims := h.2
    obtain ⟨len, acc⟩ := accepts_iopAccepts p r hv out x0 o h.1 hb
    have ht := hs.1.trans len
    have live := hr.2.1 x0 out.claims _ ht ((replay_accept r x0 out.claims _ _ hs).trans acc)
    cases hd : St x0 out.claims t with
    | false => exact .inr ⟨h, .inr ⟨t, e, hrep, hd, live⟩⟩
    | true =>
      obtain ⟨u,m,c,v,hu,dead,flip⟩ := flip_split _ t (hr.1 x0 out.claims hf) hd
      have hi : u.length ≤ wordVars r := by
        simp only [hu, List.length_append, List.length_cons, List.length_nil, openRounds] at ht
        omega
      exact .inl (locate_flip r St route p pinv ⟨x0,out.claims,u,m⟩ c hf hi dead flip A []
        (hrep.2 u m c v hu))
  · exact .inr ⟨h, .inl rep⟩

private theorem fraction_union {β : Type} (ws : List β) (hw : 0 < ws.length)
    (a b c : β → Bool) (h : ∀ w, a w → b w || c w) :
    Frac.ofDiv (ws.countP a) ws.length ≤
      Frac.ofDiv (ws.countP b) ws.length + Frac.ofDiv (ws.countP c) ws.length := by
  have le : ws.countP a ≤ ws.countP b + ws.countP c := by
    apply Nat.le_trans (List.countP_mono_left (q := fun w => b w || c w) (fun w _ => h w))
    rw [← Lazy.count_index, ← Lazy.count_index, ← Lazy.count_index]
    exact Dsig.Prelude.CountingGame.countBad_or_le _ _ _ _
  simp only [Frac.ofDiv, hw, ↓reduceDIte]
  change ws.countP a * (ws.length * ws.length) ≤
    (ws.countP b * ws.length + ws.countP c * ws.length) * ws.length
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

/-- A bound on the original event with the unproved part still visible.
No reduction hypothesis is used. The residual must be priced separately
before the transform's trust row can be retired. -/
theorem fs_residual_bound (St : StateFn) (err : Nat → Frac) (hr : RbrPremises r St err)
    (hv : r.folds.sum + r.finalVars = wordVars r) (Q : Nat) (ha : A.Within Q) :
    permFrac (FsEvent r A) ≤
      romEnvelopeAt Q (8 * r.target.digestBytes) (maxErr err (openRounds r)) +
      permFrac (fun p pinv => residual r route A p pinv St) := by
  apply Frac.le_trans _ (Frac.add_le_add (duplex_charge r St err hr route Q A ha)
    (Frac.le_refl _))
  unfold permFrac
  apply fraction_union _ (orderings_pos _)
  intro σ h
  rw [Bool.or_eq_true]
  have dec (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
    @decide_eq_true_eq _ (Classical.propDecidable _)
  rw [dec] at h
  rw [dec, dec]
  exact fsEvent_cases r route A _ _ St err hr hv h

/-- A fixed output uses no strategy queries. The transcript always
contains at least the ring and final rounds, so the strategy log cannot
supply a replay. In this case the residual is exactly the original event. -/
theorem verifier_only (o : Output) (St : StateFn) :
    (Strategy.done o).Within 0 ∧
    Lazy.hit (duplexTest r St route) p pinv (.done o) [] = false ∧
    (∀ t e, ¬ Replay r route (.done o) p pinv t e) ∧
    (residual r route (.done o) p pinv St ↔ FsEvent r (.done o) p pinv) := by
  have none (t : OpTx) (e : OpMsg × OpCoin) : ¬ Replay r route (.done o) p pinv t e := by
    intro h
    cases t with
    | nil =>
      obtain ⟨_, _, view⟩ := h.1
      have len := view.1
      rw [fsTx, length_fsTxOf] at len
      simp only [List.nil_append, List.length_singleton] at len
      omega
    | cons a xs => exact h.2 [] a.1 a.2 xs rfl
  exact ⟨trivial, rfl, none, fun h => h.1, fun h =>
    ⟨h, .inl (fun ⟨t, e, rep⟩ => none t e rep)⟩⟩

#assert_std_axioms restrict_reads restrict_accepts locate_first fsEvent_cases fs_residual_bound verifier_only
end Dsig.Spine.OpeningFs
