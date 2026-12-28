-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootAtoms

/-! # The ordered root invariant across all actions in a member -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp)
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

private theorem spaceStep (mv : Move m x y V .space) :
    cur y 1 = cur x 1 ∧ cur y 4 = cur x 4 ∧ consumed m x = [currentByte m x] ∧
    white (currentByte m x) = true := by
  cases mv.enabled with
  | space ws =>
    rw [skipSpace, Bool.and_eq_true] at ws
    exact ⟨mv.state, by simp [mv.matched,Json.Action.pop], by rw [mv.bytes]; rfl, ws.2⟩

private theorem firstAct (mv : Move m x y V a) (pc : cur x 1 = 1#64 ∨ cur x 1 = 7#64)
    (st : StackMove (V 283) [.object] next a) (inside : cur x 1 = 1#64 → InRoot next) :
    a = .space ∨ a = .key := by
  cases mv.enabled with
  | emptyObj p _ =>
    change [.object] = .object :: next at st
    cases st; have h := inside p; contradiction
  | _ => grind only

private theorem colonAct (mv : Move m x y V a) (pc : cur x 1 = 6#64) :
    a = .space ∨ a = .colon := by cases mv.enabled <;> grind only

theorem valueAct (mv : Move m x y V a) (pc : cur x 1 = 0#64) :
    a = .space ∨ a = .obj ∨ a = .arr ∨ a = .str ∨ a = .scalar := by
  cases mv.enabled <;> grind only

theorem activeValue (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (pc : cur x 1 = 0#64) (ne : a ≠ .space) :
    skipSpace (cur x 1) (currentByte m x) = false ∧ a.beginValue = true ∧
    consumed m x = [currentByte m x] ∧ cur y 1 ≠ 0#64 := by
  have eq : bit V 293 = decide (a = .space) := congrArg (fun bs => bs.getD 0 false) mv.flags
  rw [w.branches.space] at eq
  refine ⟨by simp [eq,ne], ?_⟩
  rw [mv.bytes, mv.state]
  rcases valueAct mv pc with rfl|rfl|rfl|rfl|rfl <;>
    first | contradiction | exact ⟨rfl,rfl,by simp [Json.Action.pc]⟩

theorem RootStage.advance (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (e : Edge big m sp x y) (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (st : StackMove (V 283) ks next a) (s : ValidScan m key x ks)
    (pre : focus = none → Before m x key l ∧ cur x 10 = 0#64 ∧
      selects m x = false ∧ InRoot next)
    (size : l.length ≤ x.arg0.toNat) (h : RootStage key focus x ks l) :
    RootStage key focus y next (l ++ consumed m x) := by
  cases h with
  | first none pc lex =>
    subst focus
    rcases firstAct mv (.inl pc) st (fun _ => (pre rfl).2.2.2) with rfl|rfl
    · obtain ⟨sp,_,bs,ws⟩ := spaceStep mv
      change next = [.object] at st; subst next
      rw [bs]
      exact .first rfl (sp.trans pc) (lex.space ws)
    · exact quoteAdvance mv st (Ordered.empty key) lex (fun eq => (pre eq).1)
  | more pc obj lex =>
    rcases firstAct mv (.inr pc) st (by intro p; rw [p] at pc; contradiction) with rfl|rfl
    · obtain ⟨sp,_,bs,ws⟩ := spaceStep mv
      change next = [.object] at st; subst next
      rw [bs]
      exact .more (sp.trans pc) obj (lex.space ws)
    · exact quoteAdvance mv st obj lex (fun eq => (pre eq).1)
  | name pc obj lex mode str cmp =>
    exact nameAdvance hb hs e w mv st s pc obj lex mode str cmp size
  | @colon bs q name put pc obj lex agree =>
    rcases colonAct mv pc with rfl|rfl
    · obtain ⟨sp,md,bs,ws⟩ := spaceStep mv
      change next = [.object] at st; subst next
      rw [bs]
      exact .colon (sp.trans pc) obj (lex.space ws) (fun eq => md.trans (agree eq))
    · cases mv.enabled with
      | colon _ b =>
        change next = [.object] at st; subst next
        rw [mv.bytes,b]
        refine .value (name := name) mv.state obj ?_ (fun eq => ?_)
        · simpa [memberBytes,List.append_assoc,Json.Action.retry] using lex.punct (b := 58) (by decide)
        · simpa [mv.matched,Json.Action.pop] using agree eq
  | @value bs q name put pc obj lex agree =>
    by_cases space : a = .space
    · subst a
      obtain ⟨sp,md,b,ws⟩ := spaceStep mv
      change next = [.object] at st; subst next
      rw [b]
      exact .value (sp.trans pc) obj (lex.space ws) (fun eq => md.trans (agree eq))
    · obtain ⟨nw,begin',bytes,newPc⟩ := activeValue w mv pc space
      refine .child obj lex ?_ (by rw [bytes]; simp) ?_ (fun _ => newPc)
      · intro before
        subst focus
        exact selectedName s pc (pre rfl).2.1 (pre rfl).2.2.1 nw agree
      · have go := Parsed.advance hb hs e w mv st
          (Parsed.start (base := [.object]) pc) (by
            intro reset
            rcases resetOf mv reset with rfl|rfl|rfl|rfl|rfl <;> contradiction)
        exact go
  | child obj lex diff ne inner begun =>
    exact subAdvance hb hs e w mv st obj lex diff ne inner begun (fun eq => (pre eq).2.2.2)
  | done post pc first ok lex =>
    have skip : a = .space := by
      have none : cur x 3 = 0#64 := BitVec.toNat_inj.mp s.safe.depth
      have test : atState m x 5#64 ≠ true := fun h => w.guards.stack h none
      have ws : skipSpace (cur x 1) (currentByte m x) = true := by
        unfold atState activeAt at test
        cases z : skipSpace (cur x 1) (currentByte m x)
        · rw [z,pc] at test; contradiction
        · rfl
      have eq : bit V 293 = decide (a = .space) := congrArg (fun bs => bs.getD 0 false) mv.flags
      exact of_decide_eq_true (eq.symm.trans (w.branches.space.trans ws))
    subst a
    obtain ⟨sp,_,bs,ws⟩ := spaceStep mv
    change next = [] at st; subst next
    rw [bs]
    exact .done post (sp.trans pc) first ok (lex.space ws)

#assert_std_axioms activeValue RootStage.advance
#print axioms activeValue
#print axioms RootStage.advance
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
