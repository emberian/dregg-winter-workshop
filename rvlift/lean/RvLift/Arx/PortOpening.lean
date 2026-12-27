import RvLift.Arx.PortArg
import Dsig.Spine.OpeningReceiver

/-!
# The memory port with two authenticated subcube reads

Count the event on which the two declared segments of every close
table read as the selected host and digits. A different layout is charged separately. A prior batching phase
would require its own reduction. The interactive threshold is the one in PortAccepted.
-/

namespace RvLift.Arx.PortOpening

set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

open Dsig.BinField Dsig.Piop.Twist Dsig.Piop.Twist.Shared
open Dsig.Spine Dsig.Spine.FiatShamir Dsig.Spine.OpeningReceiver
open Dsig.Spine.OpeningFs (RbrFiatShamir fsBound errOf closeWords iopFoldAcc)
open Dsig.Spine.OpeningRounds (FoldRoundSound QueryRoundSound)
open Dsig.Spine.OpeningHonest (deployedFold)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open RvLift RvLift.Isa

private theorem freq_le {n d a b : Nat} (hd : 0 < d) (hb : 0 < b) (h : n * b ≤ a * d) :
    Frac.ofDiv n d ≤ Frac.ofDiv a b := by
  simp only [Frac.ofDiv, dite_eq_left hd, dite_eq_left hb, Frac.le_def]
  exact h

def portReads (M : MemPort E) (P : MProver E) (digSel hostSel : List Bool)
    (t : List E) : List Read :=
  let u := t.take M.inst.a7
  let w := t.take (M.inst.a7 + 6)
  let c := t.drop (M.inst.a7 + 6)
  [⟨wbits M.dig, digSel, M.rowLo u ++ V.r6 M.inst u, P.dig u⟩,
   ⟨wbits M.host, hostSel, c.tail, P.value w (c.headD Dsig.Piop.CommRingOps.zero) c.tail⟩]

/-- If the port has no above-error interactive prover on this host, the
accepted permutations cost at most the layout miss, the opening error
and the port error with its measured challenge concentration. -/
theorem port_share_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) (replay : Replay)
    (node : Nat → E) (e : Elf) (L : PortLayout) (host dig : Nat → Word)
    (P : MProver E) (ds hs : List Bool)
    (low : ¬ PortAccepted bin320 node e L host) :
    let M := L.port bin320 e host dig
    let S := tuples bin320.elems M.len
    permFrac (accepted r A replay S (M.Accepts P node))
      ≤ permFrac (misplaced r A replay (portReads M P ds hs)) +
        (fsBound r Q (errOf r N) (prefixBudget A) +
          (overhead (challenges A replay) S : Frac) * Frac.ofDiv M.errorNumerator bin320.elems.length) := by
  intro M S
  have hpos : 0 < bin320.elems.length := by
    change 0 < BinExt320.elems.length
    rw [BinExt320.length_elems]
    exact Nat.two_pow_pos _
  have hlen : 0 < (tuples bin320.elems M.len).length := by
    rw [length_tuples_eq]; exact Nat.pow_pos hpos
  refine accepted_le r hr hp Q N hfs hrounds A hA replay S hlen _ (portReads M P ds hs)
    (fun t => decide (M.Accepts P node t ∧ M.Opens P t)) _ ?_ ?_
  · intro t _ hc hd
    simp only [portReads, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hd
    exact decide_eq_true ⟨hc, hd.1, hd.2.symm⟩
  · have small : (S.filter (fun t => decide (M.Accepts P node t ∧ M.Opens P t))).length *
        bin320.elems.length ≤ M.errorNumerator * bin320.elems.length ^ M.len :=
      Nat.le_of_not_gt (fun h => low ⟨dig, P, h⟩)
    have len : S.length = bin320.elems.length ^ M.len := length_tuples_eq _ _
    exact freq_le hlen hpos (Nat.le_trans small
      (Nat.le_of_eq (congrArg (Nat.mul M.errorNumerator) len.symm)))

/-- The same count for a checked layout whose host words are not
a memory trace, using the receiver's nodes and its port refinement. -/
theorem invalid_port_share_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) (replay : Replay)
    (e : Elf) (L : PortLayout) (host dig : Nat → Word)
    (P : MProver E) (ds hs : List Bool)
    (hok : L.ok e = true) (bad : ¬ PortValid e (triples (L.ws.map host))) :
    let M := L.port bin320 e host dig
    let S := tuples bin320.elems M.len
    permFrac (accepted r A replay S (M.Accepts P binNode))
      ≤ permFrac (misplaced r A replay (portReads M P ds hs)) +
        (fsBound r Q (errOf r N) (prefixBudget A) +
          (overhead (challenges A replay) S : Frac) * Frac.ofDiv M.errorNumerator bin320.elems.length) := by
  exact port_share_le r hr hp Q N hfs hrounds A hA replay binNode e L host dig P ds hs
    (fun h => bad (portValid_of_accepted nodes_bin320 hok h))

#assert_std_axioms port_share_le invalid_port_share_le
end RvLift.Arx.PortOpening
