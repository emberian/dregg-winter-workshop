-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverPorts

/-! Check the decoded active groups and the registered wire projections.
The read-only lookup computes its word index from the byte address. The
equality checked afterwards excludes misalignment and addresses below base. -/
namespace SolanaLift.Cfg.Receiver
open Trjitt.Sbpf
set_option autoImplicit false

def checkGroups (k : Codec.Key) (w : Codec.Witness) : Bool :=
  decide (w.key = k.encode ∧ (w.groups.toList.map (·.id)).Nodup ∧
    ∀ g ∈ w.groups.toList, (k.regions[g.id]?).map (·.id) = some g.id ∧
      ∀ ws ∈ g.lanes.toList, ws.size = g.nWires)

theorem checkGroups_sound {k : Codec.Key} {w : Codec.Witness}
    (h : checkGroups k w = true) : Groups k w := by
  unfold checkGroups at h
  obtain ⟨key, ids, checked⟩ := of_decide_eq_true h
  refine ⟨key, ids, fun g hg => ?_⟩
  obtain ⟨pos, widths⟩ := checked g hg
  obtain ⟨r, atId, idEq⟩ := Option.map_eq_some_iff.mp pos
  exact ⟨r, atId, idEq, widths⟩

local instance (a : Visit) : Decidable a.Positioned := by
  unfold Visit.Positioned Visit.tableOK Visit.widthOK
  infer_instance

private def roIndex (k : Codec.Key) (r : Port) : Nat :=
  ((field r 1).toNat - k.rodataVaddr.toNat) / 8

def checkPorts (a : Visit) (k : Codec.Key) (w : Codec.Witness) : Bool :=
  decide (a.Positioned ∧
    field a.src 0 = 1 ∧
    a.region.kind ≤ 2 ∧
    (a.region.kind ≠ 1 → field a.src 5 = a.region.pc) ∧
    mode a.src = (if a.region.kind = 2 then 0 else 1) ∧
    a.wire a.region.haltWire ≤ 1 ∧
    field a.out 0 = (if a.halt then 0 else 1) ∧
    stamp a.out = stamp a.src + 1 ∧
    (a.halt = false → mode a.src ≤ mode a.out ∧ mode a.out ≤ 1) ∧
    (∀ t ∈ a.text, k.text[t.1.toNat]? = some t.2) ∧
    (∀ r ∈ a.enabled a.region.ro,
      (field r 1).toNat = k.rodataVaddr.toNat + 8 * roIndex k r ∧
      8 * roIndex k r < k.rodata.size ∧
      field r 2 = readU64LE k.rodata (8 * roIndex k r)) ∧
    (ramPos a.src ≤ ramPos a.out ∧ ramPos a.out ≤ w.memory.size ∧
      a.memory.Perm (((w.memory.toList.drop (ramPos a.src)).take (ramPos a.out - ramPos a.src)).zipIdx
        (ramPos a.src) |>.map fun z => Visit.ramRow z.2 z.1)) ∧
    (callPos a.src ≤ callPos a.out ∧ callPos a.out ≤ w.calls.size ∧
      (a.enabled a.region.call).Perm (((a.calls w).zipIdx (callPos a.src)).map fun z =>
        Visit.callRow z.2 z.1)) ∧
    (a.halt = true → ramPos a.out = w.memory.size ∧ callPos a.out = w.calls.size ∧
      field a.out 6 = 0 ∧ a.wire a.region.exitWire = w.exitCode ∧
      (field a.out 7).toNat + w.used.toNat = w.budget.toNat))

theorem checkPorts_sound {a : Visit} {k : Codec.Key} {w : Codec.Witness}
    (h : checkPorts a k w = true) : a.Ports k w := by
  unfold checkPorts at h
  obtain ⟨bounds, live, kind, start, tier, stop, forward, step, once, code, ro, ram, sys, terminal⟩ :=
    of_decide_eq_true h
  exact ⟨bounds, live, kind, start, tier, stop, forward, step, once, code,
    fun r hr => ⟨roIndex k r, ro r hr⟩, ram, sys, terminal⟩

#assert_std_axioms checkGroups_sound checkPorts_sound
end SolanaLift.Cfg.Receiver
