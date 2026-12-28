-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonPacket

/-! # Closing the current slot or advancing to its next sibling -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


open PanZk.WitnessedCall (Bytes JVal JObj JList ser serMembers serTail jsonLex readJson)
variable {base ks next : Shape} {l q : Bytes} {a : Action}
  {big : SemBook} {H : Comp} {Q : Asked}

theorem CompleteValue.endObject (h : CompleteValue base (.object :: next) l)
    (inside : .object :: next ≠ base) : CompleteValue base next (l ++ [125]) := by
  obtain ⟨q,v,word,slot,lex,num⟩ := h
  cases slot with
  | root => contradiction
  | @member _ p q put parent earlier key =>
    obtain ⟨ok,eq⟩ := earlier.close key num
    have out := lex.punct (b := 125) (by decide)
    rw [eq] at out
    exact ⟨p, .obj (put (.cons key v .nil)), false, parent, out, ok⟩

theorem CompleteValue.endArray {t : FrameTag} (h : CompleteValue base (t :: next) l)
    (array : isArray t) (inside : t :: next ≠ base) : CompleteValue base next (l ++ [93]) := by
  obtain ⟨q,v,word,slot,lex,num⟩ := h
  have out := lex.punct (b := 93) (by decide)
  cases slot with
  | root => contradiction
  | member => exact False.elim array
  | @first _ p parent =>
    obtain ⟨ok,eq⟩ := (ArrayHole.begin p).close num
    rw [eq] at out
    exact ⟨p, .arr (.cons v .nil), false, parent, out, ok⟩
  | @later _ p q put parent earlier =>
    obtain ⟨ok,eq⟩ := earlier.close num
    rw [eq] at out
    exact ⟨p, .arr (put (.cons v .nil)), false, parent, out, ok⟩

theorem CompleteValue.nextMember (h : CompleteValue base (.object :: next) l)
    (inside : .object :: next ≠ base) :
    Packet base (.object :: next) y (l ++ [44]) 7 := by
  obtain ⟨q,v,word,slot,lex,num⟩ := h
  cases slot with
  | root => contradiction
  | member parent earlier key =>
    exact ⟨_, ⟨_,_,_,rfl,parent,earlier.comma key num⟩, lex.punct (b := 44) (by decide)⟩

theorem CompleteValue.nextElement {t : FrameTag} (h : CompleteValue base (t :: next) l)
    (array : isArray t) (inside : t :: next ≠ base) :
    Packet base (.array :: next) y (l ++ [44]) 2 := by
  obtain ⟨q,v,word,slot,lex,num⟩ := h
  have out := lex.punct (b := 44) (by decide)
  cases slot with
  | root => contradiction
  | member => exact False.elim array
  | @first _ p parent =>
    exact ⟨_, Or.inr ⟨_,_,_,rfl,parent,(ArrayHole.begin p).comma num⟩, out⟩
  | later parent earlier =>
    exact ⟨_, Or.inr ⟨_,_,_,rfl,parent,earlier.comma num⟩, out⟩

theorem CompleteValue.comma (h : CompleteValue base ks l) (st : StackMove (V 283) ks next .comma)
    (inside : ks ≠ base) : Packet base next y (l ++ [44]) (Action.comma.pc (cur x 1) (V 283)).toNat := by
  rcases st with ⟨k,rfl,tail,rfl⟩|⟨k,t,tail,rfl,arr,rfl⟩
  · rw [k]; exact h.nextMember inside
  · rw [k]; exact h.nextElement arr inside

theorem Packet.emptyObject (h : Packet base (.object :: next) x l 1) :
    CompleteValue base next (l ++ [125]) := by
  obtain ⟨tail,p,eq,parent,lex⟩ := h
  cases eq
  refine ⟨p, .obj .nil, false, parent, ?_, trivial⟩
  simpa [ser, List.append_assoc] using lex.punct (b := 125) (by decide)

theorem Packet.emptyArray (h : Packet base (.emptyArray :: next) x l 2) :
    CompleteValue base next (l ++ [93]) := by
  obtain ⟨q,arr,lex⟩ := h
  rcases arr with ⟨tail,p,eq,parent,rfl⟩|⟨_,_,_,eq,_⟩
  · cases eq
    refine ⟨p, .arr .nil, false, parent, ?_, trivial⟩
    simpa [ser, List.append_assoc] using lex.punct (b := 93) (by decide)
  · cases eq

theorem Packet.element (h : Packet base ks x l 2) : Packet base ks y l 0 := by
  obtain ⟨q,arr,lex⟩ := h
  rcases arr with ⟨_,_,rfl,parent,rfl⟩|⟨_,_,_,rfl,parent,earlier⟩
  · exact ⟨_, .first parent, lex⟩
  · exact ⟨_, .later parent earlier, lex⟩

#assert_std_axioms CompleteValue.endObject CompleteValue.endArray CompleteValue.comma Packet.emptyArray Packet.element
#print axioms CompleteValue.endObject
#print axioms CompleteValue.endArray
#print axioms CompleteValue.comma
#print axioms Packet.emptyArray
#print axioms Packet.element
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
