import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Authmesh
import PanZk.Bushel.CapGraph
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.UmemPcm
import PanZk.Bushel.CoreCalculus
import PanZk.Zkvm.DagPcdAndMegacircuit

/-! # `PanZk.Bushel.CapTpVatMesh` — Zero-Chain P2P CapTP / OCapN & Project Xanadu Multiverse Vat Mesh

Mechanized proofs mirroring `panzk/crates/panzk-zkvm/src/captp_vat.rs` (zero blockchain, zero
global complex):

1. **Positional-to-Epistemic Vat Boundary (`Φ`), Transitive Revocable Membranes (`MembraneId`),
   & 3-Party `WormholeHandoff`:**
   - `transitive_membrane_revocation_severs_all_descendants`: any capability derived across an
     arbitrary chain of boundary exports, pass-through argument wraps, return-value wraps, nested
     membrane wraps, and 3-party CapTP `WormholeHandoff` introductions inherits every enclosing
     `MembraneId`; flipping one boolean in `revokeMembrane reg m` (`O(1)`) severs EVERY descendant
     capability simultaneously (for both invocation and further handoff).
   - `wormhole_handoff_preserves_attenuation_and_targets_c`: 3-party `WormholeHandoff` lets Vat A
     introduce Vat B directly to Vat C (`capBC.hostVat = capAC.hostVat`), preserving grant
     attenuation, `RegionScope` narrowing, and all transitive membranes on both legs.
   - `#tooth tooth_unwrapped_membrane_escapes_revocation`: proves transitive wrapping is necessary
     by constructing a naked capability returned across an unwrapped boundary that remains live and
     invocable after `revokeMembrane`.

2. **1-RTT `ZkPromise` Pipelining (`a <- b() <- c()`) & Capability-Seam Preservation:**
   - `promise_pipelining_preserves_capability_seam`: immediately allocating an unresolved
     `ZkPromise` `p1` and pipelining `p2` onto `p1` over a verified 4-vertex `DagPcd` causal
     diamond preserves `AuthGrant` attenuation, `RegionScope` narrowing, transitive membranes from
     both `capAB` and `capAC`, and authentic `DRGLINK/BUS/v1` port binding (zero port substitution)
     on every collision-free execution log.
   - `#tooth tooth_pipelined_promise_refuses_revoked_membrane`: revoking a membrane on `capAB`
     refuses pipelining `p2` even while `capAC` remains live.

3. **Project Xanadu Content-Addressed Transclusion & `PayWord` Micro-Royalty Chain:**
   - `xanadu_transclusion_shares_root_and_forbids_rw_mutation`: mounting an author's persistent
     `UmemPcm.pcmCore` projection shares the exact `50 B` `Digest50` Merkle root while
     unconditionally refusing every `applyRwTwistStep` write mutation on the transcluded subtree.
   - `payWord_tick_verifies_to_root`: `H^k(H^{maxTicks - k}(seed)) = H^{maxTicks}(seed)` for every
     valid tick `k ≤ maxTicks`.

4. **`O(1)` Multiverse Timeline Fork & `WormholeBorderMembrane` (`ConservationOfMatterFloor`):**
   - `multiverse_wormhole_admits_iff_ancestor_cone_conserves_floor`: exact biconditional (`↔`)
     powered by `DagPcdAndMegacircuit.dag_pcd_causal_cone_sound`: a live `WormholeBorderMembrane`
     admits a timeline tip **iff** EVERY ancestor turn `u` in `tip`'s entire causal cone satisfied
     `ObeysConservationFloor` (`outputMass = inputMass ∧ spawnedMatter = 0`) under
     `conservationFloorDomain`.
   - `#tooth tooth_creative_mode_fork_rejected_at_wormhole`: concrete 3-turn creative-mode +
     laundering timeline (`genesis -> creativeSpawn (+1000) -> honestLaunder (+0)`) is refused at
     the border (`false`), contrasted with a 3-turn honest alternate-timeline craft (`true`).
   - `#tooth tooth_revoked_border_membrane_blocks_honest_crossing`: revoking the border membrane
     in `O(1)` blocks even a `0`-violation conserving timeline. -/

namespace PanZk.Bushel.CapTpVatMesh

open Dsig
open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.UmemPcm
open PanZk.Bushel.CoreCalculus
open PanZk.Zkvm.DagPcdAndMegacircuit

set_option autoImplicit false

/-! ## 1. Positional-to-Epistemic Vat Boundary (`Φ`), Transitive Membranes, & 3-Party Handoff -/

abbrev VatId := Nat
abbrev CellId := Nat
abbrev MembraneId := Nat
abbrev SwissId := Nat

/-- Self-certifying epistemic capability descriptor produced by `Φ` across a Vat boundary. -/
structure SwissCap where
  swissId : SwissId
  hostVat : VatId
  cellId : CellId
  regionScope : RegionScope
  grant : AuthGrant
  membranes : List MembraneId
  deriving DecidableEq, Repr

/-- `O(1)` membrane revocation map (`revoked m = true` severs all capabilities carrying `m`). -/
structure MembraneRegistry where
  revoked : MembraneId → Bool

namespace MembraneRegistry

def empty : MembraneRegistry := ⟨fun _ => false⟩

end MembraneRegistry

/-- **`O(1)` Membrane Revocation:** flips a single membrane bit (`id == m`). -/
def revokeMembrane (reg : MembraneRegistry) (m : MembraneId) : MembraneRegistry where
  revoked := fun id => (id == m) || reg.revoked id

/-- Transitive membrane stack composition (preserves every membrane from both operands). -/
def mergeMembranes (a b : List MembraneId) : List MembraneId := a ++ b

/-- A `SwissCap` is live iff NO membrane in its transitive `membranes` stack is revoked. -/
def capLive (reg : MembraneRegistry) (c : SwissCap) : Bool :=
  c.membranes.all (fun m => !reg.revoked m)

theorem capLive_false_of_mem_revoked (reg : MembraneRegistry) (c : SwissCap) (m : MembraneId)
    (hm : m ∈ c.membranes) (hrev : reg.revoked m = true) :
    capLive reg c = false := by
  cases h : capLive reg c with
  | false => rfl
  | true =>
    have hall := List.all_eq_true.mp h m hm
    simp [hrev] at hall

theorem revokeMembrane_self (reg : MembraneRegistry) (m : MembraneId) :
    (revokeMembrane reg m).revoked m = true := by
  simp [revokeMembrane]

theorem revokeMembrane_mono (reg : MembraneRegistry) (m id : MembraneId)
    (h : reg.revoked id = true) :
    (revokeMembrane reg m).revoked id = true := by
  simp [revokeMembrane, h]

/-- Positional-to-epistemic boundary functor `Φ`: lifts a local positional `CapSlot` into a
membrane-wrapped `SwissCap` iff `attGrant` attenuates `slot.grant` and all membranes are live. -/
def phiExport (hostVat : VatId) (cellId : CellId) (swissId : SwissId)
    (scope : RegionScope) (attGrant : AuthGrant) (membranes : List MembraneId)
    (reg : MembraneRegistry) (slot : CapSlot) : Option SwissCap :=
  if Attenuates attGrant slot.grant ∧ membranes.all (fun m => !reg.revoked m) = true then
    some {
      swissId := swissId
      hostVat := hostVat
      cellId := cellId
      regionScope := scope
      grant := attGrant
      membranes := membranes
    }
  else none

/-- Cross-vat capability invocation enforcing live membranes, operation permission, target scope,
and spatial `PrefixUmem` `RegionScope`. -/
def invokeSwissCap (reg : MembraneRegistry) (c : SwissCap) (t : Target) (p : BitPrefix)
    (bit : Nat) : Option AuthGrant :=
  if capLive reg c = true ∧ c.grant.permits bit = true ∧
      c.grant.scope.covers t = true ∧ c.regionScope.coversRegion t p = true then
    some c.grant
  else none

/-- Wrap capability `c` through additional enclosing membranes `outer` (never stripping existing
membranes!), succeeding only if the merged stack is live. -/
def wrapThroughMembranes (reg : MembraneRegistry) (c : SwissCap) (outer : List MembraneId) :
    Option SwissCap :=
  let ms := mergeMembranes c.membranes outer
  if ms.all (fun m => !reg.revoked m) = true then
    some { c with membranes := ms }
  else none

/-- 3-party CapTP `ThirdPartyHandoff` (`WormholeHandoff`): Vat A holding `capAC` (to Vat C) and
`capAB` (to Vat B) introduces Vat B directly to Vat C with attenuated `(attGrant, attScope)`,
preserving every membrane from BOTH `capAC` and `capAB` plus any `extraMembranes`. -/
def wormholeHandoff (reg : MembraneRegistry) (capAC capAB : SwissCap)
    (newSwissId : SwissId) (attGrant : AuthGrant) (attScope : RegionScope)
    (extraMembranes : List MembraneId) : Option SwissCap :=
  let ms := mergeMembranes (mergeMembranes capAC.membranes capAB.membranes) extraMembranes
  if capLive reg capAC = true ∧ capLive reg capAB = true ∧
      Attenuates attGrant capAC.grant ∧ attScope.narrows capAC.regionScope = true ∧
      ms.all (fun m => !reg.revoked m) = true then
    some {
      swissId := newSwissId
      hostVat := capAC.hostVat
      cellId := capAC.cellId
      regionScope := attScope
      grant := attGrant
      membranes := ms
    }
  else none

/-- Reflexive-transitive capability derivation graph across Mark Miller membranes:
closed under nested membrane wrapping, passing/returning any capability through a wrapped
capability `via`, and 3-party `WormholeHandoff` on either the target (`capAC`) or channel
(`capAB`) leg. -/
inductive TransitiveMembraneDescendant : SwissCap → SwissCap → Prop where
  | refl (c : SwissCap) : TransitiveMembraneDescendant c c
  | wrapStep {root mid child : SwissCap} (h : TransitiveMembraneDescendant root mid)
      (reg : MembraneRegistry) (outer : List MembraneId)
      (hw : wrapThroughMembranes reg mid outer = some child) :
      TransitiveMembraneDescendant root child
  | passOrReturnStep {root via raw child : SwissCap} (h : TransitiveMembraneDescendant root via)
      (reg : MembraneRegistry)
      (hw : wrapThroughMembranes reg raw via.membranes = some child) :
      TransitiveMembraneDescendant root child
  | handoffViaAC {root capAC capAB child : SwissCap} (h : TransitiveMembraneDescendant root capAC)
      (reg : MembraneRegistry) (sid : SwissId) (ag : AuthGrant) (asc : RegionScope)
      (extra : List MembraneId)
      (hh : wormholeHandoff reg capAC capAB sid ag asc extra = some child) :
      TransitiveMembraneDescendant root child
  | handoffViaAB {root capAC capAB child : SwissCap} (h : TransitiveMembraneDescendant root capAB)
      (reg : MembraneRegistry) (sid : SwissId) (ag : AuthGrant) (asc : RegionScope)
      (extra : List MembraneId)
      (hh : wormholeHandoff reg capAC capAB sid ag asc extra = some child) :
      TransitiveMembraneDescendant root child

theorem wrapThroughMembranes_mem_left {reg : MembraneRegistry} {c child : SwissCap}
    {outer : List MembraneId} (h : wrapThroughMembranes reg c outer = some child) :
    ∀ m ∈ c.membranes, m ∈ child.membranes := by
  unfold wrapThroughMembranes at h
  dsimp only at h
  split at h
  · cases h
    intro m hm
    exact List.mem_append_left outer hm
  · cases h

theorem wrapThroughMembranes_mem_right {reg : MembraneRegistry} {c child : SwissCap}
    {outer : List MembraneId} (h : wrapThroughMembranes reg c outer = some child) :
    ∀ m ∈ outer, m ∈ child.membranes := by
  unfold wrapThroughMembranes at h
  dsimp only at h
  split at h
  · cases h
    intro m hm
    exact List.mem_append_right c.membranes hm
  · cases h

theorem wormholeHandoff_eq_some {reg : MembraneRegistry} {capAC capAB child : SwissCap}
    {sid : SwissId} {ag : AuthGrant} {asc : RegionScope} {extra : List MembraneId}
    (h : wormholeHandoff reg capAC capAB sid ag asc extra = some child) :
    capLive reg capAC = true ∧
    capLive reg capAB = true ∧
    Attenuates ag capAC.grant ∧
    asc.narrows capAC.regionScope = true ∧
    child.hostVat = capAC.hostVat ∧
    child.cellId = capAC.cellId ∧
    child.grant = ag ∧
    child.regionScope = asc ∧
    child.membranes = (capAC.membranes ++ capAB.membranes) ++ extra := by
  unfold wormholeHandoff at h
  dsimp only [mergeMembranes] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- Any membrane in `root.membranes` is inherited by EVERY `TransitiveMembraneDescendant`. -/
theorem transitive_descendant_inherits_membrane {root child : SwissCap}
    (hdesc : TransitiveMembraneDescendant root child) :
    ∀ m ∈ root.membranes, m ∈ child.membranes := by
  induction hdesc with
  | refl => intro _ hm; exact hm
  | wrapStep _ _ _ hw ih =>
    intro m hm
    exact wrapThroughMembranes_mem_left hw m (ih m hm)
  | passOrReturnStep _ _ hw ih =>
    intro m hm
    exact wrapThroughMembranes_mem_right hw m (ih m hm)
  | handoffViaAC _ _ _ _ _ _ hh ih =>
    intro m hm
    have hms := (wormholeHandoff_eq_some hh).2.2.2.2.2.2.2.2
    rw [hms]
    exact List.mem_append_left _ (List.mem_append_left _ (ih m hm))
  | handoffViaAB _ _ _ _ _ _ hh ih =>
    intro m hm
    have hms := (wormholeHandoff_eq_some hh).2.2.2.2.2.2.2.2
    rw [hms]
    exact List.mem_append_left _ (List.mem_append_right _ (ih m hm))

/-- **Mark Miller Transitive Membrane Revocation (`transitive_membrane_revocation_severs_all_descendants`):**
Calling `revokeMembrane reg m` (`O(1)` single-bit flip) severs EVERY capability `child` in the
entire transitive capability subgraph derived from any `m`-wrapped `root` (across arbitrary chains
of exports, nested wraps, passed-in arguments, returned capabilities, and 3-party handoffs):
`child` is dead (`capLive = false`), refuses EVERY invocation, and refuses EVERY further handoff. -/
theorem transitive_membrane_revocation_severs_all_descendants
    (reg : MembraneRegistry) (m : MembraneId) (root child : SwissCap)
    (hm : m ∈ root.membranes)
    (hdesc : TransitiveMembraneDescendant root child) :
    m ∈ child.membranes ∧
    capLive (revokeMembrane reg m) child = false ∧
    (∀ t p bit, invokeSwissCap (revokeMembrane reg m) child t p bit = none) ∧
    (∀ capOther sid ag asc extra,
      wormholeHandoff (revokeMembrane reg m) child capOther sid ag asc extra = none ∧
      wormholeHandoff (revokeMembrane reg m) capOther child sid ag asc extra = none) := by
  have hmChild : m ∈ child.membranes := transitive_descendant_inherits_membrane hdesc m hm
  have hdead : capLive (revokeMembrane reg m) child = false :=
    capLive_false_of_mem_revoked (revokeMembrane reg m) child m hmChild
      (revokeMembrane_self reg m)
  refine ⟨hmChild, hdead, ?_, ?_⟩
  · intro t p bit
    simp [invokeSwissCap, hdead]
  · intro capOther sid ag asc extra
    constructor <;> simp [wormholeHandoff, hdead]

/-- **3-Party `WormholeHandoff` Soundness (`wormhole_handoff_preserves_attenuation_and_targets_c`):**
A valid 3-party handoff eliminates the introducer (Vat B invokes `capAC.hostVat` directly),
strictly attenuates authority & spatial scope, and never drops any membrane from either leg. -/
theorem wormhole_handoff_preserves_attenuation_and_targets_c
    (reg : MembraneRegistry) (capAC capAB capBC : SwissCap)
    (sid : SwissId) (ag : AuthGrant) (asc : RegionScope) (extra : List MembraneId)
    (hh : wormholeHandoff reg capAC capAB sid ag asc extra = some capBC) :
    capBC.hostVat = capAC.hostVat ∧
    Attenuates capBC.grant capAC.grant ∧
    capBC.regionScope.narrows capAC.regionScope = true ∧
    (∀ t p bit,
      invokeSwissCap reg capBC t p bit = some capBC.grant →
      capAC.grant.permits bit = true ∧
      capAC.grant.scope.covers t = true ∧
      capAC.regionScope.coversRegion t p = true) ∧
    (∀ m ∈ capAC.membranes, m ∈ capBC.membranes) ∧
    (∀ m ∈ capAB.membranes, m ∈ capBC.membranes) := by
  obtain ⟨_, _, hatt, hnar, hhost, _, hgrant, hscope, hms⟩ := wormholeHandoff_eq_some hh
  refine ⟨hhost, hgrant ▸ hatt, hscope ▸ hnar, ?_, ?_, ?_⟩
  · intro t p bit hinv
    unfold invokeSwissCap at hinv
    split at hinv
    · rename_i hc
      rw [hgrant, hscope] at hc
      exact ⟨hatt.permits bit hc.2.1, hatt.covers t hc.2.2.1,
        RegionScope.coversRegion_of_narrows hnar hc.2.2.2⟩
    · cases hinv
  · intro m hm
    rw [hms]
    exact List.mem_append_left _ (List.mem_append_left _ hm)
  · intro m hm
    rw [hms]
    exact List.mem_append_left _ (List.mem_append_right _ hm)

/-- Deliberately buggy return path that fails to wrap returned capabilities in the caller's
membrane stack (used ONLY in `#tooth tooth_unwrapped_membrane_escapes_revocation`). -/
def buggyReturnWithoutMembraneWrap (raw : SwissCap) : SwissCap := raw

/-- **Negative Tooth 1 (`tooth_unwrapped_membrane_escapes_revocation`):**
If a Vat boundary returns a naked capability `raw` without transitively attaching membrane `m = 7`,
calling `revokeMembrane` severs the outer capability `cRoot` (`capLive = false`) while the escaped
capability `buggyReturnWithoutMembraneWrap raw` remains live (`capLive = true`) and invocable —
proving transitive wrapping is indispensable! -/
#tooth tooth_unwrapped_membrane_escapes_revocation :
    let m : MembraneId := 7
    let g := AuthGrant.self 42#64
    let cRoot : SwissCap := ⟨1, 10, 1, .any, g, [m]⟩
    let cRaw : SwissCap := ⟨2, 10, 2, .any, g, []⟩
    let regAfter := revokeMembrane MembraneRegistry.empty m
    let escaped := buggyReturnWithoutMembraneWrap cRaw
    capLive regAfter cRoot = false ∧
    capLive regAfter escaped = true ∧
    invokeSwissCap regAfter escaped ⟨1#64, 1#400⟩ [false] 0 = some g := by
  decide

/-! ## 2. 1-RTT `ZkPromise` Pipelining (`a <- b() <- c()`) & Capability-Seam Preservation -/

/-- Unresolved or pipelined 1-RTT `ZkPromise` bound to a `DRGLINK/BUS/v1` port `originPort`. -/
structure ZkPromise (D : Type) where
  promiseId : Nat
  originVat : VatId
  resolverVat : VatId
  originPort : D
  promisedGrant : AuthGrant
  promisedScope : RegionScope
  membranes : List MembraneId
  deriving DecidableEq, Repr

/-- A `ZkPromise` is live iff every membrane in its inherited stack is unrevoked. -/
def promiseLive {D : Type} (reg : MembraneRegistry) (p : ZkPromise D) : Bool :=
  p.membranes.all (fun m => !reg.revoked m)

/-- **RTT-0 `send_eventual`:** allocates `p1` immediately without waiting for `capAB.hostVat`. -/
def sendEventual {D : Type} (reg : MembraneRegistry) (pid : Nat) (originVat : VatId)
    (capAB : SwissCap) (reqGrant : AuthGrant) (reqScope : RegionScope) (originPort : D) :
    Option (ZkPromise D) :=
  if capLive reg capAB = true ∧ Attenuates reqGrant capAB.grant ∧
      reqScope.narrows capAB.regionScope = true then
    some {
      promiseId := pid
      originVat := originVat
      resolverVat := capAB.hostVat
      originPort := originPort
      promisedGrant := reqGrant
      promisedScope := reqScope
      membranes := capAB.membranes
    }
  else none

/-- **Same-RTT `pipeline_send`:** wires `p2` to `p1`'s unresolved `DRGLINK/BUS/v1` port
`p1.originPort`, inheriting every membrane from BOTH `p1` and `capAC`! -/
def pipelineSend {D : Type} (reg : MembraneRegistry) (pid2 : Nat) (p1 : ZkPromise D)
    (capAC : SwissCap) (pipeGrant : AuthGrant) (pipeScope : RegionScope) :
    Option (ZkPromise D) :=
  if promiseLive reg p1 = true ∧ capLive reg capAC = true ∧
      Attenuates pipeGrant capAC.grant ∧ pipeScope.narrows capAC.regionScope = true then
    some {
      promiseId := pid2
      originVat := p1.originVat
      resolverVat := capAC.hostVat
      originPort := p1.originPort
      promisedGrant := pipeGrant
      promisedScope := pipeScope
      membranes := mergeMembranes p1.membranes capAC.membranes
    }
  else none

/-- **1-RTT Promise-Pipelining Capability Seam Theorem (`promise_pipelining_preserves_capability_seam`):**
Whenever `sendEventual` allocates `p1`, `pipelineSend` emits `p2` in the same 1 RTT, and the 3-vat
causal diamond `diamondParents` (`0 = vat_a`, `1 = vat_b`, `2 = vat_c_pre`, `3 = vat_c_merge`)
verifies under `DagPcd` over a `LogBusCollisionFree` `DRGLINK/BUS/v1` log:
1. `p2` strictly attenuates `capAC` (`Attenuates` + `RegionScope.narrows`);
2. `p2` inherits EVERY membrane from BOTH `capAB` (via `p1`) and `capAC`, so revoking ANY membrane
   on either leg immediately kills `p2` (`promiseLive = false`);
3. At the folded diamond merge vertex `3` (`vat_c`), the imported `DRGLINK/BUS/v1` openings equal
   the authentic exported openings of `1` (`vat_b`'s resolution of `p1`) and `2` (`vat_c`'s open
   ingress), and every vertex in the 3-vat diamond satisfies compliance `Φ`! -/
theorem promise_pipelining_preserves_capability_seam {M W Salt D : Type}
    (reg : MembraneRegistry) (pid1 pid2 : Nat) (originVat : VatId)
    (capAB capAC : SwissCap)
    (reqGrant pipeGrant : AuthGrant) (reqScope pipeScope : RegionScope)
    (p1 p2 : ZkPromise D)
    (recOf : Fin 4 → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (hfree : LogBusCollisionFree commitFn loggedOpenings)
    (hsend : sendEventual reg pid1 originVat capAB reqGrant reqScope
      (commitFn (recOf ⟨0, by omega⟩).exportOpen) = some p1)
    (hpipe : pipelineSend reg pid2 p1 capAC pipeGrant pipeScope = some p2)
    (hconeVer : ∀ u : Fin 4, InCausalCone diamondParents u ⟨3, by omega⟩ →
      NodeStepVerified diamondParents recOf commitFn loggedOpenings expectedSchema Φ u) :
    Attenuates p2.promisedGrant capAC.grant ∧
    p2.promisedScope.narrows capAC.regionScope = true ∧
    p2.originPort = commitFn (recOf ⟨0, by omega⟩).exportOpen ∧
    (∀ m, (m ∈ capAB.membranes ∨ m ∈ capAC.membranes) →
      m ∈ p2.membranes ∧ promiseLive (revokeMembrane reg m) p2 = false) ∧
    (recOf ⟨3, by omega⟩).imports =
      [(recOf ⟨1, by omega⟩).exportOpen, (recOf ⟨2, by omega⟩).exportOpen] ∧
    (∀ u : Fin 4, InCausalCone diamondParents u ⟨3, by omega⟩ →
      Φ ((diamondParents u).map (fun p => (recOf p).exportOpen.payload))
        (recOf u).localWit (recOf u).exportOpen.payload = true) := by
  unfold sendEventual at hsend
  split at hsend
  · rename_i hsCond
    cases hsend
    unfold pipelineSend at hpipe
    split at hpipe
    · rename_i hpCond
      cases hpipe
      have hsound := dag_pcd_causal_cone_sound diamondParents diamondParents_wf recOf commitFn
        loggedOpenings expectedSchema Φ hfree ⟨3, by omega⟩ hconeVer
      have hroot := hsound ⟨3, by omega⟩ (InCausalCone.refl _)
      refine ⟨hpCond.2.2.1, hpCond.2.2.2, rfl, ?_, ?_, ?_⟩
      · intro m hm
        have hm2 : m ∈ mergeMembranes capAB.membranes capAC.membranes := by
          unfold mergeMembranes
          rcases hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ h2
        refine ⟨hm2, ?_⟩
        cases hpl : promiseLive (revokeMembrane reg m)
            { promiseId := pid2, originVat := originVat, resolverVat := capAC.hostVat,
              originPort := commitFn (recOf ⟨0, by omega⟩).exportOpen,
              promisedGrant := pipeGrant, promisedScope := pipeScope,
              membranes := mergeMembranes capAB.membranes capAC.membranes } with
        | false => rfl
        | true =>
          have hall := List.all_eq_true.mp hpl m hm2
          simp [revokeMembrane] at hall
      · simpa [diamondParents] using hroot.2.2
      · intro u hu
        exact (hsound u hu).1
    · cases hpipe
  · cases hsend

/-- **Negative Tooth 2 (`tooth_pipelined_promise_refuses_revoked_membrane`):**
Once membrane `m = 11` wrapping `capAB` is revoked, `pipelineSend` unconditionally returns `none`
even though `capAC` is completely unrevoked! -/
#tooth tooth_pipelined_promise_refuses_revoked_membrane :
    let mAB : MembraneId := 11
    let g := AuthGrant.self 99#64
    let capAB : SwissCap := ⟨1, 2, 1, .any, g, [mAB]⟩
    let capAC : SwissCap := ⟨2, 3, 1, .any, g, []⟩
    let p1 : ZkPromise Nat := ⟨1, 1, 2, 777, g, .any, [mAB]⟩
    let regRev := revokeMembrane MembraneRegistry.empty mAB
    capLive regRev capAB = false ∧
    capLive regRev capAC = true ∧
    pipelineSend regRev 2 p1 capAC g .any = none := by
  decide

/-! ## 3. Project Xanadu Content-Addressed Transclusion & `PayWord` Micro-Royalties -/

/-- Mount an author's subtree into `cellTree` at `mountPfx` via `UmemPcm.pcmCore` (`50 B` root-
preserving KeyKOS transitive `Sensory` projection). -/
def mountXanaduTransclusion (H : UmemHash) (cellTree authorSubtree : UmemTree)
    (mountPfx : BitPrefix) : Option UmemTree :=
  cellTree.setAt mountPfx (pcmCore H authorSubtree)

/-- **Project Xanadu Transclusion Theorem (`xanadu_transclusion_shares_root_and_forbids_rw_mutation`):**
Mounting a transcluded subtree preserves the author's exact `50 B` `Digest50` root commitment AND
unconditionally forbids every `applyRwTwistStep` write mutation anywhere inside the transcluded
subtree (directly reusing `UmemPcm.pcmCore_root_eq` and `persistent_refuses_all_rwTwist_steps`). -/
theorem xanadu_transclusion_shares_root_and_forbids_rw_mutation (H : UmemHash)
    (cellTree authorSubtree cell' : UmemTree) (mountPfx : BitPrefix)
    (hmount : mountXanaduTransclusion H cellTree authorSubtree mountPfx = some cell') :
    ∃ mounted : UmemTree,
      cell'.getAt mountPfx = some mounted ∧
      mounted.root H = authorSubtree.root H ∧
      ∀ (p : BitPrefix) (lw : Nat) (cOld cNew : Digest50),
        applyRwTwistStep mounted p lw cOld cNew = none := by
  refine ⟨pcmCore H authorSubtree, UmemTree.getAt_setAt_same hmount, pcmCore_root_eq H authorSubtree, ?_⟩
  intro p lw cOld cNew
  exact persistent_refuses_all_rwTwist_steps H (pcmCore H authorSubtree)
    (pcmCore_idempotent H authorSubtree) p lw cOld cNew

/-- `k`-fold iteration of a `TurboSHAKE12` `PayWord` hash step `step`. -/
def payWordIter {D : Type} (step : D → D) : Nat → D → D
  | 0, x => x
  | n + 1, x => step (payWordIter step n x)

theorem payWordIter_add {D : Type} (step : D → D) (a b : Nat) (x : D) :
    payWordIter step b (payWordIter step a x) = payWordIter step (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [payWordIter, ih]
    rfl

/-- **PayWord Micro-Royalty Tick Completeness (`payWord_tick_verifies_to_root`):**
For any `k ≤ maxTicks`, applying `k` steps of `step` to tick preimage `H^{maxTicks - k}(seed)`
recovers the exact committed `payRoot = H^{maxTicks}(seed)`. -/
theorem payWord_tick_verifies_to_root {D : Type} (step : D → D) (seed : D)
    (maxTicks k : Nat) (hk : k ≤ maxTicks) :
    payWordIter step k (payWordIter step (maxTicks - k) seed) =
      payWordIter step maxTicks seed := by
  rw [payWordIter_add, Nat.sub_add_cancel hk]

/-! ## 4. `O(1)` Multiverse Timeline Fork & `WormholeBorderMembrane` (`ConservationOfMatterFloor`) -/

/-- Physics domain tag for timelines obeying `ConservationOfMatterFloor`. -/
def conservationFloorDomain : Nat := 0x31565245534E4F43

/-- Physics domain tag for creative-mode infinite-spawn timelines. -/
def creativeSpawnDomain : Nat := 0x3156495441455243

/-- Public `DRGLINK/BUS/v1` payload propagated along every vertex of a multiverse timeline DAG. -/
structure MatterPayload where
  physicsDomain : Nat
  cumulativeViolation : Nat
  itemCommit : Nat
  deriving DecidableEq, Repr

/-- Local matter-accounting witness checked at every timeline turn. -/
structure TurnConservationWit where
  inputMass : Nat
  outputMass : Nat
  spawnedMatter : Nat
  deriving DecidableEq, Repr

/-- A timeline turn obeys `ConservationOfMatterFloor` iff zero matter was created out of thin air
(`outputMass = inputMass` and `spawnedMatter = 0`). -/
def ObeysConservationFloor (w : TurnConservationWit) : Prop :=
  w.outputMass = w.inputMass ∧ w.spawnedMatter = 0

/-- Sum of `cumulativeViolation` across all parent payloads (`dag_pcd_node.sembook` parent sum). -/
def sumViolations : List MatterPayload → Nat
  | [] => 0
  | p :: ps => p.cumulativeViolation + sumViolations ps

theorem sumViolations_eq_zero_iff (ps : List MatterPayload) :
    sumViolations ps = 0 ↔ ∀ p ∈ ps, p.cumulativeViolation = 0 := by
  induction ps with
  | nil => simp [sumViolations]
  | cons p rest ih =>
    simp only [sumViolations, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨hp, hrest⟩ q (rfl | hq)
      · exact hp
      · exact hrest q hq
    · intro hall
      exact ⟨hall p (Or.inl rfl), fun q hq => hall q (Or.inr hq)⟩

/-- Local `DagPcd` compliance predicate `Φ` enforced at every vertex of a multiverse timeline:
1. Exact mass accounting `inputMass + spawnedMatter = outputMass` (any excess output mass MUST be
   booked into `spawnedMatter > 0`!);
2. Monotonic violation accumulation `out.cumulativeViolation = sumViolations parents + spawnedMatter`;
3. Pinned `conservationFloorDomain` physics tag. -/
def conservationCompliancePhi (parents : List MatterPayload) (w : TurnConservationWit)
    (out : MatterPayload) : Bool :=
  decide (w.inputMass + w.spawnedMatter = w.outputMass) &&
  decide (out.cumulativeViolation = sumViolations parents + w.spawnedMatter) &&
  decide (out.physicsDomain = conservationFloorDomain)

/-- `WormholeBorderMembrane` admission gate: admits a timeline tip into `Universe_A` iff the border
membrane is live, the tip runs under `conservationFloorDomain`, and `cumulativeViolation = 0`. -/
def wormholeBorderAdmits (reg : MembraneRegistry) (borderMembrane : MembraneId)
    (tipPayload : MatterPayload) : Bool :=
  (!reg.revoked borderMembrane) &&
  decide (tipPayload.physicsDomain = conservationFloorDomain) &&
  decide (tipPayload.cumulativeViolation = 0)

private theorem cone_zero_violation_implies_all_conserve {V Salt : Type}
    (parents : V → List V)
    (hwf : WellFounded (fun p v => p ∈ parents v))
    (recOf : V → DagNodeRecord MatterPayload TurnConservationWit Salt)
    (root : V)
    (hphiCone : ∀ u, InCausalCone parents u root →
      conservationCompliancePhi
        ((parents u).map (fun p => (recOf p).exportOpen.payload))
        (recOf u).localWit (recOf u).exportOpen.payload = true) :
    ∀ v, InCausalCone parents v root →
      (recOf v).exportOpen.payload.cumulativeViolation = 0 →
      ∀ u, InCausalCone parents u v →
        ObeysConservationFloor (recOf u).localWit ∧
        (recOf u).exportOpen.payload.physicsDomain = conservationFloorDomain := by
  intro v
  refine @WellFounded.induction _ _ hwf
    (fun x => InCausalCone parents x root →
      (recOf x).exportOpen.payload.cumulativeViolation = 0 →
      ∀ u, InCausalCone parents u x →
        ObeysConservationFloor (recOf u).localWit ∧
        (recOf u).exportOpen.payload.physicsDomain = conservationFloorDomain)
    v ?_
  intro x ih hxCone hxZero u huInX
  have hxPhi := hphiCone x hxCone
  simp only [conservationCompliancePhi, Bool.and_eq_true, decide_eq_true_eq] at hxPhi
  obtain ⟨⟨hbal, hcum⟩, hdom⟩ := hxPhi
  have hsumZero : sumViolations ((parents x).map (fun p => (recOf p).exportOpen.payload)) = 0 ∧
      (recOf x).localWit.spawnedMatter = 0 := by
    omega
  cases huInX with
  | refl =>
    exact ⟨⟨by omega, hsumZero.2⟩, hdom⟩
  | step hp hanc =>
    have hpCone : InCausalCone parents _ root :=
      inCausalCone_trans (inCausalCone_parent hp) hxCone
    have hpZero : (recOf _).exportOpen.payload.cumulativeViolation = 0 :=
      (sumViolations_eq_zero_iff _).mp hsumZero.1 _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
    exact ih _ hp hpCone hpZero u hanc

private theorem all_conserve_implies_cone_zero_violation {V Salt : Type}
    (parents : V → List V)
    (hwf : WellFounded (fun p v => p ∈ parents v))
    (recOf : V → DagNodeRecord MatterPayload TurnConservationWit Salt)
    (root : V)
    (hphiCone : ∀ u, InCausalCone parents u root →
      conservationCompliancePhi
        ((parents u).map (fun p => (recOf p).exportOpen.payload))
        (recOf u).localWit (recOf u).exportOpen.payload = true) :
    ∀ v, InCausalCone parents v root →
      (∀ u, InCausalCone parents u v → ObeysConservationFloor (recOf u).localWit) →
      (recOf v).exportOpen.payload.cumulativeViolation = 0 := by
  intro v
  refine @WellFounded.induction _ _ hwf
    (fun x => InCausalCone parents x root →
      (∀ u, InCausalCone parents u x → ObeysConservationFloor (recOf u).localWit) →
      (recOf x).exportOpen.payload.cumulativeViolation = 0)
    v ?_
  intro x ih hxCone hAll
  have hxPhi := hphiCone x hxCone
  simp only [conservationCompliancePhi, Bool.and_eq_true, decide_eq_true_eq] at hxPhi
  obtain ⟨⟨_, hcum⟩, _⟩ := hxPhi
  have hxSpawn : (recOf x).localWit.spawnedMatter = 0 := (hAll x (InCausalCone.refl x)).2
  have hParentsZero : sumViolations ((parents x).map (fun p => (recOf p).exportOpen.payload)) = 0 := by
    apply (sumViolations_eq_zero_iff _).mpr
    intro pay hpay
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpay
    have hpCone : InCausalCone parents p root :=
      inCausalCone_trans (inCausalCone_parent hp) hxCone
    have hpAll : ∀ u, InCausalCone parents u p → ObeysConservationFloor (recOf u).localWit :=
      fun u hu => hAll u (InCausalCone.step hp hu)
    exact ih p hp hpCone hpAll
  omega

/-- **Multiverse Wormhole Conservation Biconditional (`multiverse_wormhole_admits_iff_ancestor_cone_conserves_floor`):**
Across ANY acyclic causal-cone timeline DAG verified via `DagPcd` over a collision-free
`DRGLINK/BUS/v1` log, a live `WormholeBorderMembrane` admits `tip` **if and only if** EVERY
ancestor turn `u` in `tip`'s entire causal cone obeyed `ConservationOfMatterFloor`
(`outputMass = inputMass ∧ spawnedMatter = 0`) under `conservationFloorDomain`! -/
theorem multiverse_wormhole_admits_iff_ancestor_cone_conserves_floor {V Salt D : Type}
    (parents : V → List V)
    (hwf : WellFounded (fun p v => p ∈ parents v))
    (recOf : V → DagNodeRecord MatterPayload TurnConservationWit Salt)
    (commitFn : BusOpening MatterPayload Salt → D)
    (loggedOpenings : List (BusOpening MatterPayload Salt))
    (expectedSchema : Nat)
    (hfree : LogBusCollisionFree commitFn loggedOpenings)
    (reg : MembraneRegistry)
    (borderMembrane : MembraneId)
    (hLive : reg.revoked borderMembrane = false)
    (tip : V)
    (hconeVer : ∀ u, InCausalCone parents u tip →
      NodeStepVerified parents recOf commitFn loggedOpenings expectedSchema
        conservationCompliancePhi u) :
    wormholeBorderAdmits reg borderMembrane (recOf tip).exportOpen.payload = true ↔
      ∀ u, InCausalCone parents u tip →
        ObeysConservationFloor (recOf u).localWit ∧
        (recOf u).exportOpen.payload.physicsDomain = conservationFloorDomain := by
  have hsound := dag_pcd_causal_cone_sound parents hwf recOf commitFn loggedOpenings expectedSchema
    conservationCompliancePhi hfree tip hconeVer
  have hphiCone : ∀ u, InCausalCone parents u tip →
      conservationCompliancePhi
        ((parents u).map (fun p => (recOf p).exportOpen.payload))
        (recOf u).localWit (recOf u).exportOpen.payload = true :=
    fun u hu => (hsound u hu).1
  constructor
  · intro hadmit u hu
    simp only [wormholeBorderAdmits, hLive, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hadmit
    exact cone_zero_violation_implies_all_conserve (Salt := Salt) parents hwf recOf tip
      hphiCone tip (InCausalCone.refl tip) hadmit.2 u hu
  · intro hall
    have htipZero : (recOf tip).exportOpen.payload.cumulativeViolation = 0 :=
      all_conserve_implies_cone_zero_violation (Salt := Salt) parents hwf recOf tip
        hphiCone tip (InCausalCone.refl tip) (fun u hu => (hall u hu).1)
    have htipDom : (recOf tip).exportOpen.payload.physicsDomain = conservationFloorDomain :=
      (hall tip (InCausalCone.refl tip)).2
    simp [wormholeBorderAdmits, hLive, htipZero, htipDom]

/-- **Negative Tooth 3 (`tooth_creative_mode_fork_rejected_at_wormhole`):**
Concrete 3-turn multiverse witness:
1. A creative-mode infinite-spawn fork (`genesis -> spawn +1000 mass -> honest 1000->1000 craft`)
   still carries `cumulativeViolation = 1000 ≠ 0` after attempting to launder the item through a
   conserving craft, so `wormholeBorderAdmits` returns `false`!
2. A foreign `creativeSpawnDomain` timeline tip with `cumulativeViolation = 0` is ALSO rejected!
3. A legitimate 3-turn alternate-timeline craft (`genesis -> mine 40->40 -> craft 40->40`) passes
   all three compliance steps and is admitted (`wormholeBorderAdmits = true`)! -/
#tooth tooth_creative_mode_fork_rejected_at_wormhole :
    let reg := MembraneRegistry.empty
    let borderM : MembraneId := 7777
    -- Step 0 (shared genesis)
    let pGen : MatterPayload := ⟨conservationFloorDomain, 0, 1⟩
    let wGen : TurnConservationWit := ⟨0, 0, 0⟩
    -- Creative-mode fork + laundering craft attempt:
    let pSpawn : MatterPayload := ⟨conservationFloorDomain, 1000, 2⟩
    let wSpawn : TurnConservationWit := ⟨0, 1000, 1000⟩
    let pLaunder : MatterPayload := ⟨conservationFloorDomain, 1000, 3⟩
    let wLaunder : TurnConservationWit := ⟨1000, 1000, 0⟩
    -- Foreign physics domain attempt:
    let pForeign : MatterPayload := ⟨creativeSpawnDomain, 0, 4⟩
    -- Honest alternate-timeline craft:
    let pMine : MatterPayload := ⟨conservationFloorDomain, 0, 5⟩
    let wMine : TurnConservationWit := ⟨40, 40, 0⟩
    let pCraft : MatterPayload := ⟨conservationFloorDomain, 0, 6⟩
    let wCraft : TurnConservationWit := ⟨40, 40, 0⟩
    conservationCompliancePhi [] wGen pGen = true ∧
    conservationCompliancePhi [pGen] wSpawn pSpawn = true ∧
    conservationCompliancePhi [pSpawn] wLaunder pLaunder = true ∧
    wormholeBorderAdmits reg borderM pLaunder = false ∧
    wormholeBorderAdmits reg borderM pForeign = false ∧
    conservationCompliancePhi [pGen] wMine pMine = true ∧
    conservationCompliancePhi [pMine] wCraft pCraft = true ∧
    wormholeBorderAdmits reg borderM pCraft = true := by
  decide

/-- **Negative Tooth 4 (`tooth_revoked_border_membrane_blocks_honest_crossing`):**
Revoking `borderM` in `O(1)` shuts the wormhole border even against an honest `0`-violation item. -/
#tooth tooth_revoked_border_membrane_blocks_honest_crossing :
    let borderM : MembraneId := 7777
    let pHonest : MatterPayload := ⟨conservationFloorDomain, 0, 6⟩
    wormholeBorderAdmits (revokeMembrane MembraneRegistry.empty borderM) borderM pHonest = false := by
  decide

/-! ## 5. Standard-Axiom Audit Gate (`#assert_std_axioms`) -/

#assert_std_axioms
  capLive_false_of_mem_revoked
  revokeMembrane_self
  revokeMembrane_mono
  wrapThroughMembranes_mem_left
  wrapThroughMembranes_mem_right
  wormholeHandoff_eq_some
  transitive_descendant_inherits_membrane
  transitive_membrane_revocation_severs_all_descendants
  wormhole_handoff_preserves_attenuation_and_targets_c
  tooth_unwrapped_membrane_escapes_revocation
  promise_pipelining_preserves_capability_seam
  tooth_pipelined_promise_refuses_revoked_membrane
  xanadu_transclusion_shares_root_and_forbids_rw_mutation
  payWordIter_add
  payWord_tick_verifies_to_root
  sumViolations_eq_zero_iff
  multiverse_wormhole_admits_iff_ancestor_cone_conserves_floor
  tooth_creative_mode_fork_rejected_at_wormhole
  tooth_revoked_border_membrane_blocks_honest_crossing

end PanZk.Bushel.CapTpVatMesh
