-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonBefore

/-! # The first selected token is preceded by the checked literal field and colon -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp Dg recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes jsonLex ser)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}

variable {key seen : Bytes} {big : SemBook} {H : Comp} {Q : Asked}

variable {a : Json.Action} {l : Bytes}

variable {r : SRec} {base p count room len : Word} {acc : Dg}

private theorem beforePath (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (seg : SegAt m p (.key key))
    (pre : ReadPath big m sp (fun a => selects m a = false) r x l)
    (fresh : cur x 10 = 0#64) : (cur x 1).toNat < 8 ∧ Before m x key l := by
  have init : cur r 1 = 0#64 ∧ cur r 3 = 0#64 ∧ cur r 4 = 0#64 ∧
      cur r 5 = p ∧ cur r 6 = 1#64 := by
    unfold cur; rw [args]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨state, depth, md, ptr, len'⟩ := init
  induction pre with
  | here =>
    refine ⟨by rw [state]; decide, .scanning ⟨?_, ?_⟩ md ⟨?_⟩⟩
    · rw [depth]; exact .root _
    · rw [depth]; exact Nat.zero_le _
    · intro h; rw [state] at h; contradiction
  | @step u v bs pre e miss ih =>
    obtain ⟨V,w⟩ := e.wiring hb
    have f := (w.fresh fresh).1
    obtain ⟨sm, before⟩ := ih f
    obtain ⟨a, mv⟩ := w.move sm
    obtain ⟨b, pos, _, head⟩ := pre.bytes hb bound
    have path : cur u 5 = p := (show cur u 5 = cur r 5 from
      congrArg (fun t => t.2.2.1) head).trans ptr
    have n : cur u 6 = 1#64 := (show cur u 6 = cur r 6 from
      congrArg (fun t => t.2.2.2.1) head).trans len'
    exact ⟨mv.small sm, before.advance hb hs e w mv (path.symm ▸ seg) n f miss (by omega) b⟩

/-- The literal field in the bytes before the first capture. The gap is
read by the existing lexer from outside a string and yields one colon. -/
def LiteralField (key before : Bytes) : Prop :=
  ∃ earlier gap : Bytes, before = earlier ++ (34 :: key ++ [34]) ++ gap ∧
    jsonLex (34 :: key ++ [34]) = some (ser (.str key)) ∧ KeyGap 0#64 gap

theorem literalFieldOfStart (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (seg : SegAt m p (.key key))
    {t : Bytes} (body : remaining m r = l ++ t)
    (start : StartWitness (AtToken m (OnRun big m sp r))
      (r.arg1, base, p, 1#64, room, len) (r.arg0.toNat + l.length)) :
    LiteralField key l := by
  obtain ⟨x, f, pre, head, _, yes, _, _, _⟩ := start.firstRead hb hs bound body
  have n : cur x 6 = 1#64 := congrArg (fun t => t.2.2.2.1) head
  simp only [selects, atState, activeAt, selected, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨_, state⟩, ⟨_, matchDepth⟩, fresh⟩ := yes
  obtain ⟨_, before⟩ := beforePath hb hs args bound seg pre fresh
  cases before with
  | scanning _ zero _ => rw [zero, n] at matchDepth; contradiction
  | matched found =>
    have field := found.field
    rw [state] at field
    exact field

/-- Shared single-segment theorem with the real length query and quota,
including the agent's zero-quota case. -/
theorem literalFieldReceipt (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big m sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (seg : SegAt m p (.key key))
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw before after : Bytes,
      streamBytes m base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = before ++ raw ++ after ∧
      raw ≠ [] ∧ LiteralField key before ∧
      StartWitness (AtToken m (OnRun big m sp r))
        (r.arg1, base, p, 1#64, room, len) (r.arg0.toNat + before.length) ∧
      Captured H Q len room (recAt m (BitVec.ofNat 64 cell)) raw := by
  obtain ⟨raw, before, after, eq, ne, start, cap⟩ := traced_of_run hb hs hd hr ok args bound hc ha
  refine ⟨raw, before, after, eq, ne, ?_, start, cap⟩
  apply literalFieldOfStart hb hs args bound seg (t := raw ++ after) _ start
  have h : cur r 0 = base := by unfold cur; rw [args]; rfl
  rw [remaining, h, eq, List.append_assoc]

#assert_std_axioms literalFieldOfStart literalFieldReceipt
#print axioms literalFieldOfStart
#print axioms literalFieldReceipt
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
