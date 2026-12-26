-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.AnonymousGuardianRecovery
import PanZk.Bushel.SilentPreOnboarding
import PanZk.Bushel.Spec

/-! A seat's five wire fields give the same schedule in onboarding and in recovery.
A wallet with bounded device count needs no extra bound on its thresholds. -/

namespace PanZk.Bushel

open PqSmartWallet (Bytes Keyset le)
open GuardedWallet (num num_lt)
open SilentPreOnboarding (ScheduleCommit56)

set_option autoImplicit false

/-- The five consecutive fields of a 56-byte schedule commitment. -/
structure ScheduleBytes where
  member : Vector UInt8 4
  chainId : Vector UInt8 8
  epoch : Vector UInt8 8
  count : Vector UInt8 4
  root : Vector UInt8 32

def ScheduleBytes.read (w : ScheduleBytes) : ScheduleCommit56 :=
  ⟨num w.member.toList, num w.chainId.toList, num w.epoch.toList,
    num w.count.toList, num w.root.toList⟩

private theorem field_fits {n : Nat} (v : Vector UInt8 n) : num v.toList < 256 ^ n := by
  simpa only [Vector.length_toList] using num_lt v.toList

theorem ScheduleBytes.read_fits (w : ScheduleBytes) : w.read.Fits :=
  ⟨field_fits w.member, field_fits w.chainId, field_fits w.epoch,
    field_fits w.count, field_fits w.root⟩

theorem ScheduleBytes.guardian_fits (w : ScheduleBytes) :
    GuardedWallet.GuardianFits w.read.toGuardianRec :=
  w.read_fits

private theorem encode_num (bs : Bytes) : le bs.length (num bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, le, num, List.cons.injEq]
    constructor
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      omega
    · rw [show (b.toNat + 256 * num bs) / 256 = num bs by omega]
      exact ih

private theorem field_bytes {n : Nat} (v : Vector UInt8 n) :
    le n (num v.toList) = v.toList := by
  simpa only [Vector.length_toList] using encode_num v.toList

/-- Both readers recover every byte, including leading zeroes of each field. -/
theorem ScheduleBytes.roundtrip (w : ScheduleBytes) :
    w.read.encode = w.member.toList ++ w.chainId.toList ++ w.epoch.toList ++
      w.count.toList ++ w.root.toList ∧
    GuardedWallet.encGuardian w.read.toGuardianRec = w.read.encode := by
  constructor
  · simp only [ScheduleCommit56.encode, ScheduleBytes.read, field_bytes]
  · simp only [GuardedWallet.encGuardian, ScheduleCommit56.toGuardianRec, ScheduleCommit56.encode, List.append_assoc]

/-- Hiding the recovery policy in the charter leaves each public clock seat
at its original index, with its exact onboarding commitment. -/
theorem ScheduleBytes.public_clock (P : AnonymousGuardianRecovery.AnonCharter)
    (seats : List ScheduleBytes) (i : Nat) (g : PqSmartWallet.GuardianRec)
    (atSeat : ({ P with clocks := seats.map (fun w => w.read.toGuardianRec) } :
        AnonymousGuardianRecovery.AnonCharter).publicView.clocks[i]? = some g) :
    ∃ w, seats[i]? = some w ∧ GuardedWallet.GuardianFits g ∧
      GuardedWallet.encGuardian g = w.read.encode := by
  change (seats.map (fun w => w.read.toGuardianRec))[i]? = some g at atSeat
  rw [List.getElem?_map, Option.map_eq_some_iff] at atSeat
  obtain ⟨w, hw, rfl⟩ := atSeat
  exact ⟨w, hw, w.guardian_fits, w.roundtrip.2⟩

/-- An unbounded slot count cannot be serialized by relying on the length alone. -/
#tooth count_overflow :
    let good : ScheduleCommit56 := ⟨1, 2, 3, 1, 5⟩
    let bad := { good with count := 256 ^ 4 + 1 }
    good.Fits ∧ ¬ bad.Fits ∧ good.encode = bad.encode := by decide

theorem GuardedWallet.keyset_fits_of_well_formed (ks : Keyset) (width : Nat)
    (ok : ks.wellFormed = true) (n : ks.devices.length < 256 ^ 8)
    (size : ∀ d ∈ ks.devices, d.length = width) : GuardedWallet.KeysetFits ks width := by
  simp only [Keyset.wellFormed, decide_eq_true_eq] at ok
  exact ⟨Nat.lt_of_le_of_lt ok.2.1 n, Nat.lt_of_le_of_lt ok.2.2.2 n, n, size⟩

/-- The binding theorem specialized to a mismatched payload. The witness is confined
to the two canonical ports' queries, even when their schema and salt also differ. -/
theorem DrgLinkPort.changed_payload (H : Sponge64) (d e : DrgLinkPortDir)
    (i j : BitVec 64) (p s q t : Hash256)
    (eq : (DrgLinkPort.mkCanonical H d i p s).commit50 = (DrgLinkPort.mkCanonical H e j q t).commit50)
    (changed : p ≠ q) :
    CollisionAmong H (fun b => b ∈ drglinkBusCommit48Blocks H i p s ∨
      b ∈ drglinkBusCommit48Blocks H j q t) :=
  (DrgLinkPort.mkCanonical_commit50_binding_or_collision H d e i j p s q t eq).resolve_right
    (fun same => changed same.2.1)

#assert_std_axioms ScheduleBytes.read_fits ScheduleBytes.guardian_fits ScheduleBytes.roundtrip
  ScheduleBytes.public_clock count_overflow GuardedWallet.keyset_fits_of_well_formed DrgLinkPort.changed_payload

end PanZk.Bushel
