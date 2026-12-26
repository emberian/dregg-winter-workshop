import RvLift.Arx.PortArg
import Dsig.Spine.OpeningReceiver

/-!
# The memory port with two authenticated subcube reads

Count the event on which the two declared segments of every close
table read as the selected host and digits. The remaining probability
of a different layout, or a prior batching failure, is outside this
event. The interactive threshold is the one in PortAccepted.
-/

namespace RvLift.Arx.PortOpening

set_option autoImplicit false
set_option maxHeartbeats 600000

open Dsig.BinField Dsig.Piop.Twist Dsig.Piop.Twist.Shared
open Dsig.Spine Dsig.Spine.FiatShamir Dsig.Spine.OpeningReceiver
open Dsig.Spine.OpeningFs (RbrFiatShamir fsBound errOf closeWords iopFoldAcc)
open Dsig.Spine.OpeningRounds (FoldRoundSound QueryRoundSound)
open Dsig.Spine.OpeningHonest (deployedFold)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open RvLift RvLift.Isa

def portReads (M : MemPort E) (P : MProver E) (digSel hostSel : List Bool)
    (t : List E) : List Read :=
  let u := t.take M.inst.a7
  let w := t.take (M.inst.a7 + 6)
  let c := t.drop (M.inst.a7 + 6)
  [⟨wbits M.dig, digSel, M.rowLo u ++ V.r6 M.inst u, P.dig u⟩,
   ⟨wbits M.host, hostSel, c.tail, P.value w (c.headD Dsig.Piop.CommRingOps.zero) c.tail⟩]

theorem port_event (M : MemPort E) (P : MProver E) (node : Nat → E)
    (ds hs : List Bool) (t : List E) :
    (M.Accepts P node t ∧ ∀ d ∈ portReads M P ds hs t, d.value = mle d.tab d.point) ↔
      (M.Accepts P node t ∧ M.Opens P t) := by
  simp only [portReads, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, MemPort.Opens]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

/-- If the port has no above-error interactive prover on this host, the
permutations admitting both checks and placed openings are bounded by
the opening error plus the port error with its challenge concentration. -/
theorem port_share_le (r : Row) (hr : r.shapeOk = true) (hp : r.shape.proximity.isSome = true)
    (Q : Nat) (N : Nat → Nat) (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x).map (deployedFold r))
        (iopFoldAcc r x) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) (f : Challenge) (K : Nat)
    (node : Nat → E) (e : Elf) (L : PortLayout) (host dig : Nat → Word)
    (P : MProver E) (ds hs : List Bool)
    (cap : Balanced f (tuples bin320.elems (L.port bin320 e host dig).len) K)
    (low : ¬ PortAccepted bin320 node e L host) :
    let M := L.port bin320 e host dig
    permFrac (session r A f (tuples bin320.elems M.len) (M.Accepts P node) (portReads M P ds hs))
      ≤ fsBound r Q (errOf r N) (prefixBudget A) +
        (K : Frac) * Frac.ofDiv M.errorNumerator bin320.elems.length := by
  intro M
  have hpos : 0 < bin320.elems.length := by
    change 0 < BinExt320.elems.length
    rw [BinExt320.length_elems]
    exact Nat.two_pow_pos _
  have hlen : 0 < (tuples bin320.elems M.len).length := by
    rw [length_tuples_eq]; exact Nat.pow_pos hpos
  refine session_le r hr hp Q N hfs hrounds A hA f _ hlen K cap _ _
    (fun t => decide (M.Accepts P node t ∧ M.Opens P t)) _ ?_ ?_
  · intro t _ hc hd
    exact decide_eq_true ((port_event M P node ds hs t).mp ⟨hc, hd⟩)
  · rw [Frac.ofDiv, dite_eq_left hlen, Frac.ofDiv, dite_eq_left hpos, Frac.le_def]
    dsimp only
    rw [length_tuples_eq]
    exact Nat.le_of_not_gt (fun h => low ⟨dig, P, h⟩)

#assert_std_axioms port_event port_share_le
end RvLift.Arx.PortOpening
