-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowCompact
import PanZk.Zkvm.MosaicVkRegistry
import Dsig.Piop.PiopSoundGkr

/-! # Checking the binary and sum rows on a common witness -/

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabSum
open PanZk.Pool.SwapClear (Word)
open PanZk.Pool.FlowKeeperSettle PanZk.Pool.FlowCurve
open PanZk.Zkvm.MosaicVkRegistry (checkBaseSat checkBaseSat_eq_true_iff)
open Dsig.Spine.PrimeField Dsig.Piop.Twist

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

namespace PanZk.Pool.FlowOrderAdmission.Compact

def checkSums (w : Nat → Word) (rs : List SumRow) :=
  rs.all fun r => prodsVal w r.prods % order 320 == linsVal w r.lins % order 320

theorem sat_of_sums {w : Nat → Word} {rs : List SumRow} (h : checkSums w rs = true) : Sat w rs := by
  intro r hr
  exact eq_of_beq (List.all_eq_true.mp h r hr)

def checkAdmission (m : Market) (l : Ladder) (cm fee dg : List Word) (a b : Triple) (w : Nat → Word) :=
  checkBaseSat (SlabM.build (pinned (settings m l))) (pubs cm fee dg) w &&
    checkSums w (rows ((pinned (settings m l)).run SlabSt.empty).1 a b)

theorem accepted_of_check {m : Market} {l : Ladder} {cm fee dg : List Word}
    {a b : Triple} {w : Nat → Word} (h : checkAdmission m l cm fee dg a b w = true) :
    Accepted m l cm fee dg a b w := by
  obtain ⟨base, sums⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(checkBaseSat_eq_true_iff _ _ _).mp base, sat_of_sums sums⟩

/-- Recover the port invariant before interpreting either modular sum. -/
theorem valid_of_base {m : Market} {l : Ladder} {pub : List Word} {w : Nat → Word}
    (hm : m.Shaped) (base : checkBaseSat (SlabM.build (pinned (settings m l))) pub w = true) :
    ∃ o, Valid ((pinned (settings m l)).run SlabSt.empty).1 w o := by
  have ln : (settings m l).length = 16 := by simp [settings, hm.venue, hm.money, hm.goods]
  have spec := ports_sound w blocks (cutsFrom 0 4 16 6400) (cutsFrom 400 17 3 6400)
    (cutsFrom 2534 19 3 256) (by simp [cutsFrom]) (by simp [cutsFrom]) (by simp [cutsFrom])
  obtain ⟨_, ⟨o, _, _, valid, _⟩, _⟩ :=
    SlabM.run_sound (pinned_sound spec ln) ((checkBaseSat_eq_true_iff _ _ _).mp base)
  exact ⟨o, valid⟩

/-- Three vectors are sampled independently. Test each coordinate
against the alphabet without enumerating its Cartesian power. -/
theorem draw_of_vectors {q n : Nat} {d : Draw q} {alphabet : List (PField q)}
    (h : ∀ xs ∈ [d.a,d.b,d.c], xs.length = n ∧ ∀ v ∈ xs, v ∈ alphabet) :
    d.inSet (tuples alphabet n) := by
  exact ⟨(Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr (h _ (by simp)),
    (Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr (h _ (by simp)),
    (Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr (h _ (by simp))⟩

#assert_std_axioms sat_of_sums accepted_of_check valid_of_base draw_of_vectors
end PanZk.Pool.FlowOrderAdmission.Compact

namespace PanZk.Zkvm.ShieldedFlowCompact

open PanZk.Pool PanZk.Pool.FlowOrderAdmission PanZk.Pool.FlowOrderAdmission.Compact
open PanZk.Pool.MultiVenueSuperposition

variable {m : Market} {l : Ladder} {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs}
  {S : List (PField q0)} {T : List (PField q1)}

/-- Both sets of rows are specialized to the wire ciphertext of this submission. -/
theorem passed_of_checks {x : Submission} {w : Nat → Word}
    (hc : x.cm.length = 4) (hf : x.fee.length = 4)
    (hu : ∀ i c, (x.u i c).1 < q0 ∧ (x.u i c).2 < q1)
    (hw : ∀ c, (x.w c).1 < q0 ∧ (x.w c).2 < q1)
    (low : ∀ xs ∈ [x.low.a,x.low.b,x.low.c], xs.length = 6656 ∧ ∀ v ∈ xs, v ∈ S)
    (high : ∀ xs ∈ [x.high.a,x.high.b,x.high.c], xs.length = 6656 ∧ ∀ v ∈ xs, v ∈ T)
    (h : checkAdmission m l x.cm x.fee x.dg (x.low.fold (ciphertextRowsQ0 a s pk x.u x.w))
      (x.high.fold (ciphertextRowsQ1 a s pk x.u x.w)) w = true) :
    Passed m l a s pk S T x :=
  ⟨hc, hf, ⟨hu, hw⟩, draw_of_vectors low, draw_of_vectors high, w, accepted_of_check h⟩

theorem resolved_of_regular {ys : List Submission} (hm : m.Shaped) (most : l.most.toNat ≤ 2^30)
    (nd : S.Nodup) (nd' : T.Nodup) (full : S.length = q0) (full' : T.length = q1)
    (pass : ∀ x ∈ ys, Passed m l a s pk S T x)
    (regular : ∀ x ∈ ys, ¬ Exceptional m l a s pk S T x) :
    ∃ rs, Resolved m l a s pk ys rs :=
  (resolve hm most nd nd' full full' ys pass).resolve_right fun ⟨x,hx,bad⟩ => regular x hx bad

/-- Every member of a resolved submission list uses its own encryption. -/
theorem matches_of_resolved {ys : List Submission} {rs : List Witness}
    (r : Resolved m l a s pk ys rs) {p : Witness} (hp : p ∈ rs) :
    p.1.matchesEntry a s pk := r.linked p hp

#assert_std_axioms passed_of_checks resolved_of_regular matches_of_resolved

end PanZk.Zkvm.ShieldedFlowCompact
