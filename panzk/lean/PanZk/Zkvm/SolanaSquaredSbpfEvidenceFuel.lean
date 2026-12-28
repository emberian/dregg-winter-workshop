-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SemBookFuel

/-! For walks whose endpoint is a word pointer, bound the number of
recursive steps using the input fuel of the actual call. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {rid nc : Nat} {name : String}
  {prog : SemM Wire} {P : Nat → RegionPost}

theorem subcall_lt {src : SemSrc} (outer : src ∈ outerSrcs)
    (noLook : src.ops.all SemBookLookFree.sopNoLook = true)
    {r : SRec} {calls : List SRec} (run : SemVmRefine.Runs sbpfEvidenceBook mem sponge r calls)
    (sub : ∀ c ∈ calls, BookSem sbpfEvidenceBook mem sponge c)
    (ok : r.status = 0#64) (idEq : r.region = BitVec.ofNat 64 src.regionId) :
    ∀ c ∈ calls, c.fuelIn.toNat < r.fuelIn.toNat := by
  obtain ⟨s, hs, hr, _, rs, _, _, st, log, _⟩ := run
  have heq := outer_unique outer s hs (hr.trans idEq)
  subst s
  rw [← log] at sub ⊢
  exact SemBookFuel.runs_subcall_fuel_lt (sbpfEvidenceBook_costs src hs) noLook
    (fun c hc => SemBookFuel.bookSem_fuel_le sbpfEvidenceBook_costs (sub c hc)) (st.trans ok)

/-- A walk may take one step at this node, and in each recursive child
the original fuel is an upper bound on the child's fuel plus one. -/
theorem provides_fuel_of_bwp (src : SemM.regionC rid name 1 nc prog ∈ outerSrcs)
    (noLook : (SemM.regionC rid name 1 nc prog).ops.all SemBookLookFree.sopNoLook = true)
    (mono : ∀ {i j a b cs v}, i ≤ j → P i a b cs v → P j a b cs v)
    (body : ∀ {fi : Word} {C : SRec → Prop},
      (∀ c, C c → BookSem sbpfEvidenceBook mem sponge c ∧ c.fuelIn.toNat < fi.toNat) →
      Provides C rid nc (P fi.toNat) → RegionBWP mem sponge C nc prog (P (fi.toNat + 1))) :
    ∀ r, BookSem sbpfEvidenceBook mem sponge r → r.status = 0#64 →
      r.region = BitVec.ofNat 64 rid → r.carry.length = nc →
      P (r.fuelIn.toNat + 1) r.arg0 r.arg1 r.carry r.ret := by
  intro r der
  induction der with
  | mk r calls run sub ih =>
    intro ok idEq arity
    have hid : (SemM.regionC rid name 1 nc prog).regionId = rid := by
      rw [(semRegionC_no_slots rid name 1 nc prog).1]
    have lt := subcall_lt src noLook run sub ok (idEq.trans (congrArg (BitVec.ofNat 64) hid.symm))
    have recCall : Provides (fun c => c ∈ calls) rid nc (P r.fuelIn.toNat) :=
      fun c hc ok' id' len => mono (lt c hc) (ih c hc ok' id' len)
    exact RegionBWP.at_node (body (fi := r.fuelIn) (C := fun c => c ∈ calls)
      (fun c hc => ⟨sub c hc, lt c hc⟩) recCall) src run (fun _ h => h) ok idEq arity

#assert_std_axioms subcall_lt provides_fuel_of_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
