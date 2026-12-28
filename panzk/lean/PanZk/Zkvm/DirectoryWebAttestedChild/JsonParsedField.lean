-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootSuffix

/-! # First-field lookup and exact strict lexical output for the actual captured interval -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp Dg)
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

open PanZk.WitnessedCall (JObj JVal readJson)
variable {ks next : Shape} {raw : Bytes}

/-- Before the receipt's start the scan can pass only different names.
Starting with the selected byte, the capture count is the number of
bytes consumed up to completion of precisely this value. The rest of
the document must parse as well, and later duplicates leave the first
lookup unchanged. -/
theorem strictSelected (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} {base p count room len : Word} {acc : Dg} {before raw after : Bytes}
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt m p (.key key))
    (body : streamBytes m base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) =
      before ++ raw ++ after)
    (size : raw.length = len.toNat)
    (start : StartWitness (AtToken m (OnRun big m sp r))
      (r.arg1, base, p, 1#64, room, len) (r.arg0.toNat + before.length)) :
    ∃ obj : JObj, ∃ value : JVal, FirstField key value obj ∧ obj.NumsOk ∧
      jsonLex (before ++ raw ++ after) = some (ser (.obj obj)) ∧
      jsonLex raw = some (ser value) := by
  have input : remaining m r = before ++ (raw ++ after) := by
    have ptr : cur r 0 = base := by unfold cur; rw [args]; rfl
    rw [remaining,ptr,body,List.append_assoc]
  obtain ⟨x,f,pre,head,count',yes,post,_,checked⟩ := start.firstRead hb hs bound input
  obtain ⟨init,q,put,ord,lex⟩ := rootPrefix hb hs args bound small seg pre yes
  have zero : cur x 12 = 0#64 := by rw [count']; unfold cur; rw [args]; rfl
  have length : cur x 16 = len := congrArg (fun t => t.2.2.2.2.2) head
  have pos := (pre.bytes hb bound).2.1
  obtain ⟨ks,valid,h⟩ := validInduction hb init post
    (fun ks y bs => Suffix m key before len q y ks bs) (.start yes zero length) (by
      intro u v old new W action bs s s' e w mv st _ idx suffix
      exact suffix.advance hb hs e w mv st s s' ord lex (by rw [List.length_append]; omega))
  obtain ⟨obj,value,first,ok,whole,piece⟩ := h.finish valid checked
  rw [List.append_assoc]
  exact ⟨obj,value,first,ok,whole,piece.exactBytes rfl size⟩

#assert_std_axioms strictSelected
#print axioms strictSelected
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
