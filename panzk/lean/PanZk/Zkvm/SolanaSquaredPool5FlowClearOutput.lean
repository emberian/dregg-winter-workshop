-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEvidence
import PanZk.Zkvm.SolanaSquaredClosingSound

/-!
# The clearing result at the bound closing lane

Produce the 17 outputs read by the closing and four more words for the
current epoch reference. Compare them with the actual out record. Signed
amounts here are the two exact integers computed by the clearing, including
the fee. The installed epoch reference must still come from the pre-state.
The present closing does not authenticate the last four words.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap SpongeRel)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Pool
open PanZk.Pool.GlobalNullifiers.Located (Edit)

set_option autoImplicit false

/-- Renew, exit, pay and collect already occupy 0 through 3. -/
def clearTag : Word := 4#64

def output (f : Frame) (tx epoch : Dg) (nonce : Word) (o : FlowClearMove.Out) : List Word :=
  [clearTag, BitVec.ofInt 64 o.d0, BitVec.ofInt 64 o.d1] ++ tx.words ++
    [nonce, f.slot] ++ f.account.words ++ f.inst.words ++ epoch.words

theorem output_length (f : Frame) (tx ep : Dg) (nonce : Word) (o : FlowClearMove.Out) :
    (output f tx ep nonce o).length = 21 := rfl

/-- Full equality at the signed word boundary. -/
theorem movement_words {i : FlowClearMove.In} {o : FlowClearMove.Out}
    (h : FlowClearMove.run i = some o) :
    (BitVec.ofInt 64 o.d0).toInt = o.d0 ∧ (BitVec.ofInt 64 o.d1).toInt = o.d1 := by
  have decode : ∀ {x : Int}, x.natAbs < 2^63 → (BitVec.ofInt 64 x).toInt = x :=
    fun h => by rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  have b := FlowClearMove.run_bounds h
  have fee := b.2.2.1
  have size := b.2.2.2.2.2.2
  unfold FlowClearMove.limit at fee size
  rcases Nat.lt_trichotomy i.sold i.bought with lt | eq | gt
  · obtain ⟨p, _, _, paid, amount, _, rfl⟩ := FlowClearMove.run_buy h lt
    unfold FlowClearMove.limit at paid amount
    exact ⟨decode (by dsimp; omega), decode (by dsimp; omega)⟩
  · obtain ⟨_, rfl⟩ := FlowClearMove.run_none h eq.symm
    exact ⟨decode (by dsimp; omega), decode (by change (0 : Int).natAbs < 2^63; decide)⟩
  · obtain ⟨p, _, _, paid, _, rfl⟩ := FlowClearMove.run_sell h gt
    unfold FlowClearMove.limit at paid
    rw [show i.bought - i.sold = 0 by omega, Nat.zero_add] at size
    exact ⟨decode (by dsimp; omega), decode (by dsimp; omega)⟩

def outputCheck (S : Nat → Word) (f : Frame) (tx ep : Dg) (nonce asset : Word)
    (args pre post : Dg) (o : FlowClearMove.Out) : Bool :=
  decide (asset = f.terms.asset ∧ ep ≠ Dg.zero ∧ dgS S (nameWords + preAt) = pre ∧
    dgS S (nameWords + settledAt) = post ∧ dgS S (nameWords + instAt) = args ∧
    (List.range 21).map (fun j => S (nameWords + (outsAt + j))) = output f tx ep nonce o)

variable {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {sponge : SpongeRel}
  {f : Frame} {b : Before} {args pre digest post tx ep : Dg} {rs : List SRec} {edits : List (Edit D50)}
  {l : FlowOrderAdmission.Ladder} {idx : Nat} {paid : Option Nat} {r : Result}
  {s : FlowCurve.FlowStepSchedule} {S : Nat → Word} {nonce asset : Word}

/-- The account leg and the actual outputs of this particular replay. -/
theorem closing_words (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (runs : ∀ row ∈ rs, BookSem spendBook mem sponge row)
    (ok : replayState H P mem f b args pre rs edits l s idx paid = some (digest, post, r))
    (checkedOut : outputCheck S f tx ep nonce asset args pre post r.movement = true) :
    asset = f.terms.asset ∧
    Closing.Gains S pre post (f.terms.commit H) (BitVec.ofInt 64 r.movement.d0) (BitVec.ofInt 64 r.movement.d1) ∧
    Closing.Where S tx f.account f.inst nonce f.slot ∧
    dgS S (nameWords + (outsAt + 17)) = ep ∧ ep ≠ Dg.zero ∧
    (S (nameWords + (outsAt + 1))).toInt = r.movement.d0 ∧
    (S (nameWords + (outsAt + 2))).toInt = r.movement.d1 ∧
    (S (nameWords + (outsAt + 1)) = 0#64 → S (nameWords + (outsAt + 2)) = 0#64 →
      let x := quote l s r.clear (b.reserve.1.toNat, b.reserve.2.toNat) paid
      x.bought = x.sold ∧ x.feeLots = 0) := by
  obtain ⟨terms, _, _, _, _, run, _⟩ := replayState_sound hs hp runs ok
  have move := (checked run).moved
  obtain ⟨assetEq, nz, prev, last, pin, out⟩ := of_decide_eq_true checkedOut
  have w (i : Nat) (lt : i < 21) : S (nameWords + (outsAt + i)) = (output f tx ep nonce r.movement).getD i 0#64 := by
    rw [← out, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [lt]), List.getElem_map, List.getElem_range]
    rfl
  have dg (i : Nat) (lt : i + 3 < 21) :
      dgS S (nameWords + (outsAt + i)) = dgAt (output f tx ep nonce r.movement) i := by
    simp only [dgS, dgAt, Nat.add_assoc]
    rw [w i (by omega), w (i+1) (by omega), w (i+2) (by omega), w (i+3) lt]
  have a : S (nameWords + (outsAt + 1)) = BitVec.ofInt 64 r.movement.d0 := w 1 (by decide)
  have t : S (nameWords + (outsAt + 2)) = BitVec.ofInt 64 r.movement.d1 := w 2 (by decide)
  have da := (congrArg BitVec.toInt a).trans (movement_words move).1
  have dt := (congrArg BitVec.toInt t).trans (movement_words move).2
  refine ⟨assetEq, ⟨prev, last, pin.trans terms.symm, a, t⟩,
    ⟨dg 3 (by decide), w 7 (by decide), w 8 (by decide), dg 9 (by decide), dg 13 (by decide)⟩,
    dg 17 (by decide), nz, da, dt, ?_⟩
  intro za zt
  rw [za] at da
  rw [zt] at dt
  exact FlowClearMove.run_moves_nothing move ⟨da.symm, dt.symm⟩

/-- Check the closing offsets on the nonzero buy residual from
`FlowClearMove.crossing_controls`. The prefix here is a layout fixture. -/
private def layoutTest (delta nonce slot epoch : Word) : Bool :=
  let z := Dg.zero
  let ep : Dg := ⟨42,0,0,0⟩
  let tx : Dg := ⟨8,0,0,0⟩
  let pre : Dg := ⟨14,0,0,0⟩
  let post : Dg := ⟨15,0,0,0⟩
  let f : Frame := ⟨⟨7, z, tx, z, ep, tx⟩, ⟨1,0,0,0⟩, ⟨2,0,0,0⟩, 3, 8, 1, 2⟩
  match FlowClearMove.run ⟨20,100,3,2,1,147,(7,9),some 99⟩ with
  | none => false
  | some o =>
    let record := List.replicate 8 0#64 ++ pre.words ++ [0,0,0] ++ post.words ++ z.words ++
      [4, BitVec.ofInt 64 (-5020), delta] ++ tx.words ++ [nonce,slot] ++ f.account.words ++ f.inst.words ++ [epoch,0,0,0]
    outputCheck (fun i => record.getD i 0) f tx ep 12 7 z pre post o

#guard layoutTest 99 12 3 42
#guard !(layoutTest 0 12 3 42)
#guard !(layoutTest 99 11 3 42)
#guard !(layoutTest 99 12 2 42)
#guard !(layoutTest 99 12 3 0)

#assert_std_axioms output_length movement_words closing_words

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
