-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonStackMove
import PanZk.Zkvm.PublicHttpsJsonAdvance

/-! # A complete bounded run reads one strict document, including the last byte -/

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

open PanZk.WitnessedCall (JVal readJson)
variable {r : SRec} {ks next : Shape} {base p count room len : Word} {acc : Dg}
  {allow : SRec → Prop}

structure ValidScan (m : Heap) (key : Bytes) (x : SRec) (ks : Shape) : Prop where
  safe : Safe m x ks
  state : (cur x 1).toNat < 8
  path : SegAt m (cur x 5) (.key key)
  one : cur x 6 = 1#64
  bound : x.arg0.toNat ≤ x.arg1.toNat
  small : x.arg1.toNat < 2^32

theorem ValidScan.start (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt m p (.key key)) : ValidScan m key r [] := by
  refine ⟨⟨.nil _, ?_, Nat.zero_le _, .inl ?_⟩, ?_, ?_, ?_, bound, small⟩
  all_goals unfold cur; rw [args]
  · rfl
  · rfl
  · exact (by decide : (0#64).toNat < 8)
  · exact seg
  · rfl

theorem ValidScan.successor (s : ValidScan m key x ks) (w : Wiring cell m sp x y V)
    (mv : Move m x y V a) :
    ∃ next, ValidScan m key y next ∧ StackMove (V 283) ks next a := by
  obtain ⟨ns, safe, step⟩ := s.safe.advance w mv s.path s.one s.small s.bound
  have path : cur y 5 = cur x 5 := congrArg (fun t => t.2.2.1) w.header
  have count' : cur y 6 = cur x 6 := congrArg (fun t => t.2.2.2.1) w.header
  have last : y.arg1 = x.arg1 := w.last.trans w.lim
  exact ⟨ns, ⟨safe,mv.small s.state,path.symm ▸ s.path,count'.trans s.one,
    (w.consumed s.bound).1,by rw [last]; exact s.small⟩, step⟩

theorem validInduction (hb : HasPublicHttps big cell) (init : ValidScan m key r ks)
    (run : ReadPath big m sp allow r x l) (P : Shape → SRec → Bytes → Prop)
    (start : P ks r [])
    (step : ∀ {u v : SRec} {old new : Shape} {W : Val} {action : Json.Action} {bs : Bytes},
      ValidScan m key u old → ValidScan m key v new → Edge big m sp u v →
      Wiring cell m sp u v W → Move m u v W action → StackMove (W 283) old new action →
      allow u → u.arg0.toNat = r.arg0.toNat + bs.length → P old u bs →
      P new v (bs ++ consumed m u)) :
    ∃ shape, ValidScan m key x shape ∧ P shape x l := by
  induction run with
  | here => exact ⟨ks,init,start⟩
  | step prev e permit ih =>
    obtain ⟨old, s, before⟩ := ih
    obtain ⟨V,w⟩ := e.wiring hb
    obtain ⟨a, mv⟩ := w.move s.state
    obtain ⟨new,s',st⟩ := s.successor w mv
    exact ⟨new,s',step s s' e w mv st permit (prev.bytes hb init.bound).2.1 before⟩

theorem ValidScan.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (s : ValidScan m key x ks) (e : Edge big m sp x y)
    (w : Wiring cell m sp x y V) (mv : Move m x y V a) (st : StackMove (V 283) ks next a)
    (prev : Parsed [] ks x l) : Parsed [] next y (l ++ consumed m x) := by
  apply prev.advance hb hs e w mv st
  intro reset eq
  have d := s.safe.depth
  rw [eq] at d
  exact mv.reset w reset (BitVec.toNat_inj.mp d)

theorem ValidScan.parsed (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (init : ValidScan m key r []) (state : cur r 1 = 0#64) (run : ReadPath big m sp allow r x l) :
    ∃ shape, ValidScan m key x shape ∧ Parsed [] shape x l := by
  refine validInduction hb init run (fun k a bs => Parsed [] k a bs) (Parsed.start state) ?_
  intro _ _ _ _ _ _ _ s _ e w mv st _ _ prev
  exact s.advance hb hs e w mv st prev

theorem ValidScan.document (s : ValidScan m key x ks) (parsed : Parsed [] ks x l)
    {want : Dg} (end' : endAt H Q want x.carry) :
    ∃ v : JVal, v.NumsOk ∧ jsonLex l = some (ser v) ∧ readJson l = some v := by
  have le : ks.length ≤ ([] : Shape).length := by
    have depth : cur x 3 = 0#64 := end'.empty
    rw [← s.safe.depth, depth]; exact Nat.le_refl _
  have st : cur x 1 = 5#64 ∨ cur x 1 = 4#64 := end'.complete
  unfold Parsed at parsed
  rcases st with done|scalar
  · rw [done] at parsed
    exact (CompleteValue.atBase parsed le).2
  · rw [scalar] at parsed
    have ok : accepting (cur x 21) = true := end'.scalar scalar
    have eq : accepting (cur x 21) = accepts (cur x 21).toNat := by
      simp only [accepting, accepts, ← BitVec.toNat_inj]; rfl
    exact ((ReadingScalar.finish parsed (eq.symm.trans ok)).atBase le).2

/-- No digest, parse, or key membership assumption. The exact input is
the response body from the initial position up to the scanner's limit. -/
theorem strictDocument (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big m sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (args : r.carry = initialCarry base p 1#64 count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat) (small : r.arg1.toNat < 2^32)
    (seg : SegAt m p (.key key)) :
    let body := streamBytes m base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)
    ∃ v : JVal, v.NumsOk ∧ jsonLex body = some (ser v) ∧ readJson body = some v := by
  obtain ⟨f,path,last,checked⟩ := completeFrom hb hs hd hr ok
  have init := ValidScan.start args bound small seg
  have state : cur r 1 = 0#64 := by unfold cur; rw [args]; rfl
  obtain ⟨_,valid,parsed⟩ := init.parsed hb hs state (path.readAll hb bound last)
  have ptr : cur r 0 = base := by unfold cur; rw [args]; rfl
  have out := valid.document parsed checked
  rw [remaining, ptr] at out
  exact out

#assert_std_axioms validInduction ValidScan.parsed strictDocument
#print axioms validInduction
#print axioms ValidScan.parsed
#print axioms strictDocument
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
