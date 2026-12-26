-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Opens
import Dsig.Tooth
import SolanaLift.LastProof.Machine
import SolanaLift.LastProof.RowsSpec
import SolanaLift.LastProof.HashSpec
import SolanaLift.LastProof.WiresSpec

/-!
# The five sum-checks of the emitted verifier

The section specifications are for lists of steps, each starting with certain
values known. Here the lists form a prefix of the actual program, with the
columns transcript present exactly when the room has columns. The output of
one section supplies the next section's inputs. The check of the commitment
opening is separate.
-/

namespace SolanaLift.LastProof.Front

open Dsig.LastProof.Ext Dsig.Piop RowsSpec
open Dsig.LastProof (CoinsH SentH AcceptsH combine valuesH truthsH Fits)
open PanZk.Zkvm.LastProofSteps (pubOf)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

def start (p : Plan) : Begun :=
  ⟨cellsN, cellsN + 24, cellsN + 48, proofAt + capBytes p, cellsN + 72⟩
def claim : Nat := cellsN + 96
def rowN (p : Plan) : Nat := cellsN + 24 * cellsRooms p
def hashN (p : Plan) : Nat := rowN p + 24 * rowsRooms p
/-- The hash body's temporary rooms become available again at the return from `withRooms`. -/
def readN (p : Plan) : Nat := hashN p + 24 * (p.n + 14)
def wireN (p : Plan) : Nat := readN p + 24 * readsRooms p
def rd (p : Plan) (t i : Nat) : Nat := rowsEnd p + 24 * (3 * t + i)
def ws (p : Plan) : Nat := readsAddr p + 48 * (p.k + 5)

def hashSteps (p : Plan) : List Step :=
  .part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p)) ::
    colsL p (hashN p + 24 * p.n)

def steps (p : Plan) (name : List UInt64) : List Step :=
  cellsSteps p name ++ rowsL p (start p) proofAt claim (rowN p) ++ hashSteps p ++
  readsL p proofAt claim (rd p) (readN p) ++
  wiresL p proofAt cellsN claim (rowsR p (rowN p)) (ws p) (wireN p)

/-- The columns' one message is absorbed only when this circuit has columns. -/
def afterHash (p : Plan) (I : Bytes) (d : List UInt8) : List UInt8 :=
  if p.cols.isSome then digCols p I d else digHashed p I d

/-- All challenges in the verifier's order, computed from the input and the circuit name. -/
def coins (p : Plan) (name : List UInt64) (I : Bytes) : CoinsH Ext :=
  let a := digCells p name I
  let b := digRows p I a
  let c := afterHash p I b
  let d := digReads p I c
  ⟨⟨Opening.powPt (zetaC p name I) p.n, betaC p name I, coinsTau p name I, coinsZ p name I, coinsXi a,
    coinsRho p a, coinsRows p I a, muC c, coinsS p I c, nuC d, coinsR2 p I d, coinOf (digWires p I d)⟩,
    coinsLambda b, coinsTauh p b, coinsZh p I b, coinsKappa p I b⟩

/-- All sum-check messages are read from the same proof as the challenges. -/
def sent (p : Plan) (name : List UInt64) (I : Bytes) : SentH Ext :=
  let c := afterHash p I (digRows p I (digCells p name I))
  ⟨⟨sentCells p I, sentRows p I, sentReads p I c (rdRows p I), sentWires p I (digReads p I c) (wReads p I),
    elt I (proofAt + capBytes p), tCells p I, rdRows p I, vRows p I, qRows p I, hRows p I, kapRows p I,
    svRows p I, cpRows p I, cmRows p I, wReads p I, mReads p I, eWires p I⟩,
    sentHash p I, rawRows p I, sentHv p I, sentCol p I⟩

/-- Static bounds for the emitted plan. -/
def Layout (p : Plan) : Prop := 5 ≤ p.k ∧ p.k ≤ 18 ∧ p.nch ≤ 12 ∧
    capBytes p < 2 ^ 32 ∧ proofAt + p.cellsAt + 144 * p.n + 24 + p.bytes < 2 ^ 64 ∧
    rowsAddr p + 24 * (4 * p.k + 20) ≤ 2 ^ 64 ∧ colAddr p + 24 ≤ 2 ^ 64 ∧
    readsAddr p + 24 * (2 * (p.k + 5) + 7) ≤ 2 ^ 64 ∧
    wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch) ≤ 2 ^ 64

private theorem powPt_length (x : Ext) (n : Nat) : (Opening.powPt x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Opening.powPt, ih]

theorem fits (p : Plan) (hp : Layout p) (name : List UInt64) (I : Bytes)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k) :
    Fits p.k p.nch p.cols (coins p name I) := by
  obtain ⟨hk, -, hn, -⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hn, hk, hc⟩ <;>
    simp only [coins, powPt_length, coinsZ, coinsRows, coinsS, coinsR2, coinsZh, coinsKappa, Plan.n,
      List.length_map, List.length_range, Nat.le_refl]

/-- With or without the columns transcript, the rows are left undisturbed through hashing. -/
private theorem hash_keeps (E : Env) (I : Bytes) (p : Plan) (σ : VSt) (d : List UInt8)
    (h1 : σ.elts cellsN = some (natToRing 1)) (h0 : σ.elts (cellsN + 24) = some (natToRing 0))
    (hd : σ.dig = d) (hk : p.k ≤ 18) (hf : colAddr p + 24 ≤ 2 ^ 64)
    (σ' : VSt) (he : runS (Step.val E I) (hashSteps p) σ = σ') :
    HashVals p I d (hashN p) claim σ (Step.val E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p))) σ) ∧
    (σ'.facts → (Step.val E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p))) σ).facts) ∧
    σ'.dig = afterHash p I d ∧
    ∀ x, (x + 24 ≤ claim ∨ claim + 24 ≤ x) → (x + 24 ≤ hashN p ∨ input ≤ x) →
      x < hashAddr p → σ'.elts x = σ.elts x := by
  have := heap_eq
  have := input_eq
  have hN : hashN p = heap + 128 + 24 * (2 * (11 + p.k) + 14) + 24 * (2 * p.k + 89) := rfl
  have hc : claim = heap + 128 + 96 := rfl
  have ho : cellsN = heap + 128 := rfl
  have hr : hashRooms p = p.n + 14 + (p.n + 94) := rfl
  have hn : p.n = 11 + p.k := rfl
  obtain ⟨a,b,c⟩ := hash_section E I p cellsN (cellsN + 24) claim (hashN p) (fParts p) d σ hd h1 h0
    (by unfold Room; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf (by omega)
  subst σ'
  refine ⟨a, ?_⟩
  change ((runV E I (hashSteps p) σ).facts → _) ∧ (runV E I (hashSteps p) σ).dig = _ ∧
    ∀ x, _ → _ → _ → (runV E I (hashSteps p) σ).elts x = _
  unfold hashSteps afterHash
  generalize Step.val E I (.part (fParts p) (hashBodyL p cellsN (cellsN + 24) claim (hashN p))) σ = t at a b c ⊢
  cases hcol : p.cols.isSome with
  | false =>
    rw [c hcol]
    exact ⟨id, a.digest, fun x hx hy hz => a.frame x hx (by omega) hz⟩
  | true =>
    have u := b hcol
    refine ⟨u.facts.mp, u.digest, fun x hx hy hz => ?_⟩
    have := colAddr_eq p
    rw [u.frame x (by omega) (by omega)]
    exact a.frame x hx (by omega) hz

/-- The one equality supplied by the opening. The table is the only free data
besides the plan, commitment and input of the machine. -/
def Opened (p : Plan) (name : List UInt64) (I : Bytes) (T : Nat → Ext) : Prop :=
  let c := coins p name I
  combine c.gamma (valuesH p.nch (pubOf (stmtOf I)) p.cols c (sent p name I)) =
    combine c.gamma (truthsH p.k p.nch T p.cols c)

/-- The opening for this verifier input is the weighted sum over precisely
the table addressed by this plan, using the challenges drawn from its bytes. -/
theorem opened_of_weighted (p : Plan) (hp : Layout p) (name : List UInt64) (I : Bytes) (T : Nat → Ext)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (eq : let c := coins p name I
          Dsig.LastProof.wsum (Dsig.LastProof.weightH p.k p.nch p.cols c) T (2 ^ (11 + p.k)) =
            combine c.gamma (valuesH p.nch (pubOf (stmtOf I)) p.cols c (sent p name I))) :
    Opened p name I T :=
  (Dsig.LastProof.opened_iff (pub := pubOf (stmtOf I)) (sent p name I) (fits p hp name I hc) T).mpr eq.symm

/-- Changing the opened table so that its weighted sum changes invalidates the same opening. -/
#tooth changed_weighted_sum : ∀ (p : Plan) (name : List UInt64) (I : Bytes) (T U : Nat → Ext),
    Layout p → (∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k) →
    Opened p name I T →
    (let w := Dsig.LastProof.weightH p.k p.nch p.cols (coins p name I)
     Dsig.LastProof.wsum w T (2 ^ (11 + p.k)) ≠ Dsig.LastProof.wsum w U (2 ^ (11 + p.k))) →
    ¬ Opened p name I U := by
  intro p name I T U hp hc original changed other
  have eq := Dsig.LastProof.opened_iff (pub := pubOf (stmtOf I)) (sent p name I) (fits p hp name I hc)
  exact changed (((eq T).mp original).symm.trans ((eq U).mp other))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- Running the five sections in order supplies every field except the opening. -/
private theorem sections (p : Plan) (hp : Layout p) (name : List UInt64) (hn : name.length = 4)
    (E : Env) (I : Bytes) (T : Nat → Ext) (ho : Opened p name I T)
    (hf : (runV E I (steps p name) (initV I)).facts) :
    AcceptsH p.k p.nch (pubOf (stmtOf I)) p.cols T (coins p name I) (sent p name I) := by
  obtain ⟨-, hk, hnch, hcap, hf1, hf2, hf3, hf4, hf5⟩ := hp
  have := heap_eq
  have := input_eq
  have hO : cellsN = heap + 128 := rfl
  have hC : claim = cellsN + 96 := rfl
  have hN : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hR : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have ha : input ≤ rowsAddr p := by
    have : proofAt = input + 472 := rfl
    unfold rowsAddr; omega
  have hb : hashAddr p = rowsAddr p + 4 * 24 * p.k + 20 * 24 := by
    unfold hashAddr rowsAddr Plan.hashAt Plan.fe Plan.rowValues; omega
  have hc : input ≤ readsAddr p := by
    have : proofAt = input + 472 := rfl
    unfold readsAddr; omega
  have hw : input ≤ ws p := by unfold ws; omega
  have aO : RoomA cellsN := by unfold RoomA; omega
  have aC : Room claim 24 := by unfold Room; omega
  simp only [steps, runV_eq, runS_append] at hf
  have h1 := cells_vals (flat_val E I) p name cellsN (initV I)
    (runS (Step.val E I) (cellsSteps p name) (initV I)) hn hcap hf1 (Nat.le_refl _) (by change rowN p ≤ input; omega) rfl
  generalize runS (Step.val E I) (cellsSteps p name) (initV I) = s1 at hf h1
  have h2 := rows_vals (flat_val E I) p (start p) (digCells p name I) (betaC p name I) claim (rowN p) s1 _
    (by unfold RoomA; omega) (by unfold rowsRooms; omega) aO
    (by change cellsN + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 24); unfold RoomA; omega)
    (by change cellsN + 24 + 24 ≤ rowN p; omega) (by change RoomA (cellsN + 72); unfold RoomA; omega)
    (by change cellsN + 72 + 24 ≤ rowN p; omega) (by unfold RoomA; omega) (by omega)
    (by change claim ≠ cellsN; omega) (by change claim ≠ cellsN + 24; omega)
    hf2 h1.dig h1.one h1.naught h1.beta rfl
  generalize runS (Step.val E I) (rowsL p (start p) proofAt claim (rowN p)) s1 = s2 at hf h2
  have one2 : s2.elts cellsN = some (natToRing 1) := by
    rw [h2.frame _ (.inl aO) (.inl (by omega)) (by omega) (.inl (by omega))]
    exact h1.one
  have zero2 : s2.elts (cellsN + 24) = some (natToRing 0) := by
    rw [h2.frame _ (.inl (by unfold RoomA; omega)) (.inl (by omega)) (by omega) (.inl (by omega))]
    exact h1.naught
  obtain ⟨h3,f3,d3,x3⟩ := hash_keeps E I p s2 _ one2 zero2 h2.dig hk hf3 _ rfl
  generalize runS (Step.val E I) (hashSteps p) s2 = s3 at hf d3 f3 x3
  have rd3 : ∀ t i, t < 4 → i < 3 → input ≤ rd p t i ∧ s3.elts (rd p t i) = some (rdRows p I t i) := by
    intro t i ht hi
    have e : rd p t i = rowsAddr p + 96 * p.k + 24 * (3 * t + i) := rfl
    refine ⟨by omega, ?_⟩
    rw [x3 _ (by omega) (by omega) (by omega)]
    have z := h2.sent (4 * p.k + (3 * t + i)) (by omega)
    rw [show rowsAddr p + 24 * (4 * p.k + (3 * t + i)) = rd p t i by omega] at z
    exact z
  have h4 := reads_vals (flat_val E I) p _ (rd p) (rdRows p I) (readN p) claim s3 _ hnch hf4 aC
    (by omega) (by unfold readsRooms; omega) rd3 d3 rfl
  generalize runS (Step.val E I) (readsL p proofAt claim (rd p) (readN p)) s3 = s4 at hf h4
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
  have h5 := wires_vals (flat_val E I) p _ (wReads p I) (rowsRC p I (digCells p name I)) cellsN claim
    (rowsR p (rowN p)) (ws p) (wireN p) s4 _ hnch hf5 (by omega) (by omega) (by omega) (by omega)
    (by unfold wiresRooms; omega) hw one4 r4 w4 h4.dig rfl
  obtain ⟨fw, wires⟩ := h5.wires hf
  obtain ⟨fr, reads⟩ := h4.reads fw
  obtain ⟨fh, hash⟩ := h3.hash (f3 fr)
  obtain ⟨fc, rows⟩ := h2.rows fh
  exact ⟨(h1.cells fc).2, rows, reads, wires, hash, ho⟩

/-- The five checks use the very prefix of the verifier whose slices ran. -/
theorem accepts (p : Plan) (hp : Layout p) (cap : ByteArray) (I : Bytes) (T : Nat → Ext)
    (pref : (mainSteps p cap false).take (steps p (circuitName p cap)).length = steps p (circuitName p cap))
    (ho : Opened p (circuitName p cap) I T)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    AcceptsH p.k p.nch (pubOf (stmtOf I)) p.cols T (coins p (circuitName p cap) I) (sent p (circuitName p cap) I) := by
  apply sections p hp (circuitName p cap) (by simp only [circuitName, List.length_map, List.length_range]) (envOf p cap false) I T ho
  have e := List.take_append_drop (steps p (circuitName p cap)).length (mainSteps p cap false)
  rw [pref] at e
  rw [← e] at hf
  exact runV_append_facts _ _ _ _ _ hf

end SolanaLift.LastProof.Front

#assert_std_axioms SolanaLift.LastProof.Front.accepts SolanaLift.LastProof.Front.fits
  SolanaLift.LastProof.Front.opened_of_weighted SolanaLift.LastProof.Front.changed_weighted_sum
