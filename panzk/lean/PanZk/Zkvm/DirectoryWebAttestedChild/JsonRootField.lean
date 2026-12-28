-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootScope

/-! # Field-order obligations before and after the selected member -/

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

variable {focus : Option JVal} {name q : Bytes} {put : JObj → JObj}

/-- Before selection, earlier members may be skipped for a future
first-field lookup. After selection, no future member can change it. -/
structure Ordered (key : Bytes) (focus : Option JVal) (q : Bytes) (put : JObj → JObj) : Prop where
  obj : ObjectHole [] q put
  earlier : focus = none → ∀ v tail, FirstField key v tail → FirstField key v (put tail)
  later : ∀ v, focus = some v → ∀ tail, FirstField key v (put tail)

theorem Ordered.empty (key : Bytes) : Ordered key none [123] id :=
  ⟨ObjectHole.begin [], fun _ _ _ h => h, by intro _ eq; contradiction⟩

/-- The field just parsed is the selected one, or the root object was
already constrained before reading this value. -/
structure Member (key : Bytes) (focus : Option JVal) (q : Bytes) (put : JObj → JObj)
    (name : Bytes) (value : JVal) : Prop where
  obj : ObjectHole [] q put
  earlier : focus = none → ∀ v tail, FirstField key v tail →
    FirstField key v (put (.cons name value tail))
  later : ∀ v, focus = some v → ∀ tail, FirstField key v (put (.cons name value tail))

theorem Ordered.skip (o : Ordered key focus q put) (different : focus = none → key ≠ name)
    (v : JVal) : Member key focus q put name v :=
  ⟨o.obj, fun h _ _ hit => o.earlier h _ _ (.skip (different h) hit),
    fun _ h _ => o.later _ h _⟩

theorem Ordered.hit (o : Ordered key none q put) (v : JVal) : Member key (some v) q put key v := by
  refine ⟨o.obj, by intro e; contradiction, ?_⟩
  intro v' h tail
  cases h
  exact o.earlier rfl _ _ (.here tail)

theorem Member.nextField {v : JVal} (mbr : Member key focus q put name v)
    (ok : v.NumsOk) :
    Ordered key focus (q ++ memberBytes name ++ ser v ++ [44]) (fun t => put (.cons name v t)) :=
  ⟨mbr.obj.comma name ok, mbr.earlier, mbr.later⟩

def SelectedDoc (key : Bytes) (v : JVal) (bs : Bytes) : Prop :=
  ∃ obj : JObj, FirstField key v obj ∧ obj.NumsOk ∧ jsonLex bs = some (ser (.obj obj))

/-- Key bytes and comparator state at the same prefix. -/
def Compare (focus : Option JVal) (key seen : Bytes) (x : SRec) : Prop :=
  focus = none → cur x 4 = 0#64 ∧ (cur x 7).toNat = seen.length ∧
    KeyPrefix key seen (cur x 8)

def MatchName (focus : Option JVal) (key name : Bytes) (x : SRec) : Prop :=
  focus = none → cur x 4 = if name = key then 1#64 else 0#64

/-- Spaces and the colon preserve the result of the closing quote. -/
theorem MatchName.preserve (agree : MatchName focus key name x) (md : cur y 4 = cur x 4) :
    MatchName focus key name y :=
  fun pre => md.trans (agree pre)

/-- Before capture the match bit means equality of the entire key.
A proper prefix cannot count as a match. -/
theorem MatchName.hit_iff (agree : MatchName none key name x) :
    cur x 4 = 1#64 ↔ name = key := by
  by_cases eq : name = key <;> simp [agree rfl, eq]

/-- Only the outer object requires an order invariant. Nested values
are checked by the same strict subdocument proof at relative depth one. -/
inductive RootStage (key : Bytes) (focus : Option JVal) (x : SRec) : Shape → Bytes → Prop where
  | first {l : Bytes} (pre : focus = none) (pc : cur x 1 = 1#64)
      (lex : Outside l [123] false) : RootStage key focus x [.object] l
  | more {l q : Bytes} {put : JObj → JObj} (pc : cur x 1 = 7#64) (obj : Ordered key focus q put)
      (lex : Outside l q false) : RootStage key focus x [.object] l
  | name {l q seen : Bytes} {put : JObj → JObj} (pc : cur x 1 = 3#64) (obj : Ordered key focus q put)
      (lex : Outside l q false) (mode : cur x 9 = 1#64) (str : InString seen seen false)
      (compare : Compare focus key seen x) :
      RootStage key focus x [.object] (l ++ (34 :: seen))
  | colon {l q name : Bytes} {put : JObj → JObj} (pc : cur x 1 = 6#64) (obj : Ordered key focus q put)
      (lex : Outside l (q ++ ser (.str name)) false) (agree : MatchName focus key name x) :
      RootStage key focus x [.object] l
  | value {l q name : Bytes} {put : JObj → JObj} (pc : cur x 1 = 0#64) (obj : Ordered key focus q put)
      (lex : Outside l (q ++ memberBytes name) false) (agree : MatchName focus key name x) :
      RootStage key focus x [.object] l
  | child {l q name bs : Bytes} {put : JObj → JObj} {ks : Shape} (obj : Ordered key focus q put)
      (lex : Outside l (q ++ memberBytes name) false) (different : focus = none → key ≠ name)
      (ne : bs ≠ []) (inner : Parsed [.object] ks x bs)
      (begun : ks = [.object] → cur x 1 ≠ 0#64) : RootStage key focus x ks (l ++ bs)
  | done {l : Bytes} {v : JVal} {obj : JObj} (post : focus = some v) (pc : cur x 1 = 5#64)
      (first : FirstField key v obj) (ok : obj.NumsOk) (lex : Outside l (ser (.obj obj)) false) :
      RootStage key focus x [] l

theorem RootStage.selected (h : RootStage key none x [.object] l)
    (state : cur x 1 = 0#64) (md : cur x 4 = 1#64) :
    ∃ q put, Ordered key none q put ∧ Outside l (q ++ memberBytes key) false := by
  cases h with
  | value pc obj lex same =>
    rw [same.hit_iff.mp md] at lex
    exact ⟨_, _, obj, lex⟩
  | child _ _ _ _ _ begun => exact (begun rfl state).elim
  | first _ pc | more pc | name pc | colon pc => rw [state] at pc; contradiction

#assert_std_axioms Ordered.skip Ordered.hit Member.nextField MatchName.preserve MatchName.hit_iff RootStage.selected
#print axioms Ordered.skip
#print axioms Ordered.hit
#print axioms Member.nextField
#print axioms RootStage.selected
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
