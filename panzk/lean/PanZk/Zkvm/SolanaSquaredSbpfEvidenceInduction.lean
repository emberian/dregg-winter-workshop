-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLift

/-! Interpret one region at a time. A recursive call needs no separate
termination hypothesis. It is a child of the finite book derivation. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {rid nc : Nat} {name : String}
  {prog : SemM Wire} {P : RegionPost} {CallOk : SRec → Prop}

/-- Restrict a proved contract to calls in the caller's log. -/
theorem Provides.restrict {C : SRec → Prop} (h : Provides CallOk rid nc P)
    (incl : ∀ c, C c → CallOk c) : Provides C rid nc P :=
  fun c hc => h c (incl c hc)

/-- At a node of a derivation the only call facts used are those of its actual
children. Also useful for a group of mutually recursive regions. -/
theorem RegionBWP.at_node (body : RegionBWP mem sponge CallOk nc prog P)
    (src : SemM.regionC rid name 1 nc prog ∈ outerSrcs)
    {r : SRec} {calls : List SRec} (run : SemVmRefine.Runs sbpfEvidenceBook mem sponge r calls)
    (sub : ∀ c ∈ calls, CallOk c)
    (ok : r.status = 0#64) (idEq : r.region = BitVec.ofNat 64 rid)
    (arity : r.carry.length = nc) : P r.arg0 r.arg1 r.carry r.ret := by
  obtain ⟨s, hs, hr, _, rs, ret, _, st, log, rep⟩ := run
  have hid : (SemM.regionC rid name 1 nc prog).regionId = rid := by
    rw [(semRegionC_no_slots rid name 1 nc prog).1]
  have heq := outer_unique src s hs (hr.trans (idEq.trans (congrArg (BitVec.ofNat 64) hid.symm)))
  subst s
  have env : ∀ qr ∈ (evalSrc (SemM.regionC rid name 1 nc prog)
      r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge CallOk qr := by
    intro qr hqr
    refine ⟨rep qr hqr, fun c hc => sub c ?_⟩
    rw [← log]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩
  rw [← ret]
  exact (SemM.evalSrcC_wp rid name 1 nc prog r.arg0 r.arg1 r.fuelIn r.carry arity rs
    (fun v l => (∀ qr ∈ l, EnvLogOk mem sponge CallOk qr) → P r.arg0 r.arg1 r.carry v)
    (fun V es h0 h1 hvc _ => ⟨fun len lt bit ag status logOk =>
      (body (es := es) arity h0 h1 hvc).hold len lt bit ag status logOk⟩)
    (st.trans ok)).2 env

/-- Discharge the self call by induction. Other regions can be used through
`Provides.restrict`, or their actual book derivations retained for a later join. -/
theorem provides_of_bwp (src : SemM.regionC rid name 1 nc prog ∈ outerSrcs)
    (body : ∀ {C : SRec → Prop}, (∀ c, C c → BookSem sbpfEvidenceBook mem sponge c) →
      Provides C rid nc P → RegionBWP mem sponge C nc prog P) :
    Provides (BookSem sbpfEvidenceBook mem sponge) rid nc P := by
  intro r der
  induction der with
  | mk r calls run sub ih =>
    exact RegionBWP.at_node (body (C := fun c => c ∈ calls) sub ih) src run (fun _ h => h)

#assert_std_axioms Provides.restrict RegionBWP.at_node provides_of_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
