-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonCaptureLength

/-! # Complete the selected member and its object through checked EOF -/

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

variable {focus : Option JVal} {name q : Bytes} {put : JObj → JObj} {v : JVal} {word : Bool}

variable {len : Word} {bs : Bytes}

private theorem delimiter (mv : Move m x y V a) (pc : cur x 1 = 5#64) :
    a = .space ∨ a.pop = true ∨ a = .comma := by
  cases mv.enabled <;> simp [Json.Action.pop] <;> grind only

theorem Suffix.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (st : StackMove (V 283) ks next a) (s : ValidScan m key x ks)
    (sy : ValidScan m key y next) (ord : Ordered key none q put)
    (lex : Outside l (q ++ memberBytes key) false) (bound : (l ++ bs).length ≤ x.arg0.toNat)
    (h : Suffix m key l len q x ks bs) : Suffix m key l len q y next (bs ++ consumed m x) := by
  cases h with
  | start on' zero length =>
    have pc : cur x 1 = 0#64 := by
      simp only [selects,atState,activeAt,Bool.and_eq_true,decide_eq_true_eq] at on'
      exact on'.1.2
    have ne : a ≠ .space := by
      rintro rfl
      cases mv.enabled with
      | space skip => simp [selects,atState,activeAt,skip] at on'
    obtain ⟨_,begin',bytes,_⟩ := activeValue w mv pc ne
    refine .active (by simp [bytes]) (Busy.start s w mv on' zero length) ?_
    exact (Parsed.start (base := [.object]) pc).advance hb hs e w mv st (by
      intro r
      rcases resetOf mv r with rfl|rfl|rfl|rfl|rfl <;> contradiction)
  | @active ks bs ne busy inner =>
    have parsed := activeParsed hb hs e w mv st s inner busy
    have nonempty : bs ++ consumed m x ≠ [] := by
      intro h'; exact ne (List.append_eq_nil_iff.mp h').1
    rcases busy.step s w mv with more|⟨end',size⟩
    · exact .active nonempty more parsed
    · exact closePiece sy lex end' nonempty parsed size
  | @parent bs v word pc ok piece out =>
    rcases delimiter mv pc with rfl|reset
    · change next = [.object] at st; subst next
      cases mv.enabled with
      | space ws =>
        rw [skipSpace, Bool.and_eq_true] at ws
        refine .parent (word := word) (mv.state.trans pc) ok (piece.append _) ?_
        rw [← List.append_assoc, mv.bytes]
        exact out.space ws.2
    · refine .later (piece.append _) ?_
      rw [← List.append_assoc]
      exact (ord.hit _).reduce ok out mv st reset pc (by intro h'; contradiction)
  | later piece done =>
    refine .later (piece.append _) ?_
    rw [← List.append_assoc]
    exact done.advance hb hs e w mv st s (by intro h'; contradiction) bound

private theorem relativeEnd (inner : Parsed [.object] [] x bs)
    (pc : cur x 1 = 5#64 ∨ cur x 1 = 4#64) : False := by
  unfold Parsed at inner
  rcases pc with st|st <;> rw [st] at inner
  · obtain ⟨_,_,_,slot,_⟩ := inner
    have le := slot.extendsBase; simp at le
  · obtain ⟨_,_,_,slot,_⟩ := inner
    have le := slot.extendsBase; simp at le

theorem Suffix.finish {want : Dg} (s : ValidScan m key x ks) (end' : endAt H Q want x.carry)
    (h : Suffix m key l len q x ks bs) :
    ∃ obj : JObj, ∃ v : JVal, FirstField key v obj ∧ obj.NumsOk ∧
      jsonLex (l ++ bs) = some (ser (.obj obj)) ∧ Piece len v bs := by
  have d : cur x 3 = 0#64 := end'.empty
  have nil : ks = [] := List.length_eq_zero_iff.mp (s.safe.depth.symm.trans (congrArg BitVec.toNat d))
  have pc : cur x 1 = 5#64 ∨ cur x 1 = 4#64 := end'.complete
  subst ks
  cases h with
  | active _ _ inner => exact (relativeEnd inner pc).elim
  | later piece done =>
    generalize l ++ bs = body at done ⊢
    cases done with
    | done eq _ hit ok out =>
      cases eq
      exact ⟨_,_,hit,ok,out.lex,piece⟩
    | child _ _ _ _ inner _ => exact (relativeEnd inner pc).elim

#assert_std_axioms Suffix.advance Suffix.finish
#print axioms Suffix.advance
#print axioms Suffix.finish
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
