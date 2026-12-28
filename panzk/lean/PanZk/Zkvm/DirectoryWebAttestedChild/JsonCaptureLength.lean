-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonCaptureStep

/-! # A selected value finishes at the same boundary as the length trap -/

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

theorem activeParsed (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (st : StackMove (V 283) ks next a) (s : ValidScan m key x ks)
    (h : Parsed [.object] ks x bs) (busy : Busy x bs len) :
    Parsed [.object] next y (bs ++ consumed m x) := by
  refine h.advance hb hs e w mv st ?_
  rintro reset rfl
  have depth : cur x 3 = 1#64 := BitVec.toNat_inj.mp s.safe.depth
  exact busy.more ⟨baseReset mv st h reset,depth⟩

def Piece (len : Word) (v : JVal) (bs : Bytes) : Prop :=
  ∃ chunk rest : Bytes, bs = chunk ++ rest ∧ chunk.length = len.toNat ∧ jsonLex chunk = some (ser v)

theorem Piece.append (p : Piece len v bs) (more : Bytes) : Piece len v (bs ++ more) := by
  obtain ⟨chunk,rest,rfl,size,lex⟩ := p
  exact ⟨_,rest ++ more,List.append_assoc _ _ _,size,lex⟩

theorem Piece.exactBytes (p : Piece len v bs) {tail : Bytes} (eq : bs = raw ++ tail)
    (size : raw.length = len.toNat) : jsonLex raw = some (ser v) := by
  obtain ⟨chunk,rest,rfl,sz,lex⟩ := p
  rwa [← List.append_inj_left eq (sz.trans size.symm)]

/-- Before the first byte, inside this value, at its parent delimiter,
or among later fields. Only the last phase permits EOF. -/
inductive Suffix (m : Heap) (key before : Bytes) (len : Word) (q : Bytes) (x : SRec) : Shape → Bytes → Prop where
  | start (on' : selects m x = true) (zero : cur x 12 = 0#64) (length : cur x 16 = len) :
      Suffix m key before len q x [.object] []
  | active {ks : Shape} {bs : Bytes} (ne : bs ≠ []) (busy : Busy x bs len) (inner : Parsed [.object] ks x bs) :
      Suffix m key before len q x ks bs
  | parent {bs : Bytes} {v : JVal} {word : Bool} (pc : cur x 1 = 5#64) (ok : v.NumsOk) (piece : Piece len v bs)
      (lex : Outside (before ++ bs) (q ++ memberBytes key ++ ser v) word) :
      Suffix m key before len q x [.object] bs
  | later {bs : Bytes} {v : JVal} {ks : Shape} (piece : Piece len v bs) (done : RootStage key (some v) x ks (before ++ bs)) :
      Suffix m key before len q x ks bs

theorem closePiece (s : ValidScan m key x ks) (lex : Outside l (q ++ memberBytes key) false)
    (pc : landedValue x) (ne : bs ≠ []) (parsed : Parsed [.object] ks x bs)
    (size : bs.length = len.toNat) : Suffix m key l len q x ks bs := by
  have n : ks.length = 1 := by rw [← s.safe.depth,pc.2]; rfl
  unfold Parsed at parsed
  rw [pc.1] at parsed
  obtain ⟨p,v,word,slot,out,ok⟩ := parsed
  obtain ⟨rfl,rfl⟩ := slot.atBase (by rw [n]; exact Nat.le_refl _)
  exact .parent pc.1 ok ⟨bs,[],(List.append_nil _).symm,size,out.lex⟩ (outsideJoin lex out ne)

#assert_std_axioms activeParsed Piece.exactBytes closePiece
#print axioms activeParsed
#print axioms Piece.exactBytes
#print axioms closePiece
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
