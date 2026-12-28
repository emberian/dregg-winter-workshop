-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLegConservation
import PanZk.Zkvm.BankedSpendReceiver

/-!
# The registered MASP receiver

The verifier and the spend circuit are selected by the registration.
An accepted inner leg either accounts for the notes, has conflicting terms
or descriptor openings, lacks a table opening both claims, or has a
receiver failure for every such table on the returned streams. This
statement assigns no probabilities to the alternatives.
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child IsProof nameOf readBy)
open PanZk.Zkvm.TransparentHidingSound (HidingVerified)
open PanZk.Zkvm.BankedSpendReceiver (register registered_of_register plan Opens Failure banked_or_failure)
open PanZk.Pool.NoteLedger (total)
open PanZk.Pool.PoolBanked (pool5SpendBanked pool5SpendBanked_sat)
open PanZk.Pool.MultiAssetPoolConservation (noteAsset)

set_option autoImplicit false

def registeredTerms (vk : Dg) (D : List Word) : MaspTerms :=
  ⟨vk, dgAt (nameOf 12 D) 0, d12Only⟩

def observedTerms (mem : Heap) : MaspTerms :=
  ⟨recAt mem 28#64, recAt mem 14#64, recAt mem 30#64⟩

/-- The third alternative refers only to the streams read by this receipt. -/
def ReceiverException (mem : Heap) (vk : Dg) (D : List Word)
    (c : TransparentHiding.Circuit) (child : Child) : Prop :=
  (observedTerms mem ≠ registeredTerms vk D ∧
    (observedTerms mem).commit compression = (registeredTerms vk D).commit compression) ∨
  (readBy mem (mem 9#64).1.toNat ≠ D ∧
    nameOf 12 (readBy mem (mem 9#64).1.toNat) = nameOf 12 D) ∨
  ∃ S : TransparentRun.Streams, IsProof child S ∧
    HidingVerified c plan ((publicWords mem ++ binding (keccakPerm 12) mem).map BitVec.toNat) S ∧
    ((¬ ∃ t, Opens c S t) ∨ ((∃ t, Opens c S t) ∧ Failure c S (publicWords mem)))

theorem registered_accounting {mem : Heap} {r : SRec} {vk : Dg} {D : List Word}
    {c : TransparentHiding.Circuit} {child : Child}
    (run : BookSem book mem (realSponge 12 0x1f) r) (id : r.region = 9#64) (ok : r.status = 0#64)
    (pin : dgAt r.carry 4 = (registeredTerms vk D).commit compression)
    (checked : register D c = some child) :
    Published mem 0 0 [] r.ret ∧
      ((∃ w o leg, (pool5SpendBanked 12).Sat (publicWords mem) w ∧
        Accounted (d := 12) (keccakPerm 12) mem o leg ∧
        (∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] =
          changeOf (keccakPerm 12) mem a) ∧
        (mem 16#64).1.toNat + 3 < 4 ^ initialDepth) ∨ ReceiverException mem vk D c child) := by
  obtain ⟨pub, v⟩ := machine_entry_sound machine_compression run id ok
  refine ⟨pub, ?_⟩
  by_cases eq : observedTerms mem = registeredTerms vk D
  · have name : recAt mem 14#64 = dgAt (nameOf 12 D) 0 := congrArg MaspTerms.pool5Desc eq
    have disabled : recAt mem 30#64 = d12Only := congrArg MaspTerms.wideDesc eq
    have room := (v.d12 disabled).2
    have reg := registered_of_register checked
    rcases small_child run id ok (by omega) name reg.desc reg.pub reg.ctx reg.hc reg.wf reg.sh with
      collision | ⟨S, proof, hv⟩
    · exact .inr (.inr (.inl collision))
    obtain ⟨len, _, repeated⟩ := v.public_layout
    rcases banked_or_failure reg hv len repeated with ⟨w, sat⟩ | failed
    · obtain ⟨_, o, leg, h, _, _⟩ := banked_entry run id ok sat
      exact .inl ⟨w, o, leg, sat, h, h.balance, room⟩
    · refine .inr (.inr (.inr ⟨S, proof, hv, ?_⟩))
      by_cases opened : ∃ t, Opens c S t
      · exact .inr ⟨opened, failed⟩
      · exact .inl opened
  · exact .inr (.inl ⟨eq, v.termsCommit.trans pin⟩)

/-- A registered inner RightPay with the signed rights receipt for the
same transaction. Both the note balance and the rights debit use the
actual amount in the entry. The receipt fixes the owner index and cells.
The final two alternatives retain the precise failures from each check. -/
theorem registered_right_pay {mem rm : Heap} {r rr : SRec} {vk : Dg} {D : List Word}
    {c : TransparentHiding.Circuit} {child : Child}
    (run : BookSem book mem (realSponge 12 0x1f) r) (id : r.region = 9#64) (ok : r.status = 0#64)
    (pin : dgAt r.carry 4 = (registeredTerms vk D).commit compression)
    (checked : register D c = some child) (op : (mem 7#64).1 = 3#64)
    (rights : BookSem rightsBook rm (realSponge 12 0x1f) rr)
    (rid : rr.region = 0#64) (rok : rr.status = 0#64)
    (same : (List.range 5).map (spineWord rm (rm rr.ret).2) = 0#64 :: (recAt mem 0#64).words) :
    Published mem 0 0 [] r.ret ∧
    ((∃ o leg, Accounted (d := 12) (keccakPerm 12) mem o leg ∧
       ownerOf (signedOwners rm) (ownerIdx mem) = recAt mem 2#64 ∧
       ownerChange (ownerIdx mem) (home mem) (kind mem) (allRows rm) = -((mem 8#64).1.toNat : Int) ∧
       ((allRows rm).map fun t => if t.home = home mem ∧ t.kind = kind mem ∧ t.who ≠ ownerIdx mem
         then t.after.toInt - t.before.toInt else 0).sum = ((mem 8#64).1.toNat : Int) ∧
       ∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] =
         if a = noteAsset (rightVk (keccakPerm 12) (home mem) (kind mem)).a
         then -((mem 8#64).1.toNat : Int) else 0) ∨
      Book.Broken compression (fun a b => (a,b) ∈ receiptInputs compression (keccakPerm 12) mem rm) ∨
      ReceiverException mem vk D c child) := by
  obtain ⟨pub, result⟩ := registered_accounting run id ok pin checked
  refine ⟨pub, ?_⟩
  rcases result with ⟨w, _, _, sat, _⟩ | bad
  · obtain ⟨_, o, leg, h, _, matchResult⟩ :=
      book_right_pay machine_compression (isPerm_real 12 0x1f) Pool5Leg.emptyTable_valid
        run id ok op (d := 12) (by decide) (pool5SpendBanked_sat 12 _ w sat) rights rid rok same
    rcases matchResult with ⟨own, _, changes, credit, byAsset⟩ | clash
    · have debitEq : ownerChange (ownerIdx mem) (home mem) (kind mem) (allRows rm) =
          -((mem 8#64).1.toNat : Int) := by simpa using changes (home mem) (kind mem)
      exact .inl ⟨o, leg, h, own, debitEq, credit, fun a => by rw [byAsset a, debitEq]⟩
    · exact .inr (.inl clash)
  · exact .inr (.inr bad)

#assert_std_axioms registered_accounting registered_right_pay

end PanZk.Zkvm.SolanaSquared.MaspLeg
