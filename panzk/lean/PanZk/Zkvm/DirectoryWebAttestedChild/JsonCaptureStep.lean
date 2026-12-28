-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonRootPrefix

/-! # Exact capture count up to the delimiter of the selected value -/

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

private theorem emission (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (busy : cur x 10 = 1#64) : bit V 624 = !a.retry := by
  have f := mv.flags
  simp only [signals, Json.Action.signals, List.cons.injEq, and_true] at f
  obtain ⟨spc,obj,arr,str,sca,_,openKey,_,_,ck,cv,ch,_,cont,comma,_,_,colon⟩ := f
  have p := w.branches
  have u := w.stringBits
  have no : bit V 305 = false := by simp [p.start, selected, busy]
  have value : bit V 296 = ((bit V 307 || bit V 308) || (bit V 309 || bit V 310)) := by
    rw [p.value,p.obj,p.arr,p.str,p.scalar]
    cases h : atState m x 0
    · rfl
    · have d := w.guards.value h
      simp [atByte]; grind only
  have string : bit V 371 = ((bit V 409 || bit V 411) || bit V 415) := by
    rw [u.endKey, u.endValue, u.char]
    have sub : bit V 408 = true → bit V 371 = true := by
      simp only [p.close, p.string, Bool.and_eq_true]; grind only
    cases k : bit V 372 <;> cases c : bit V 408 <;> cases m' : bit V 371 <;>
      first | rfl | exact (Bool.false_ne_true (m'.symm.trans (sub c))).elim
  rw [w.count.emit, no, busy, value, otherByte, mv.pop, string, spc, obj, arr, str, sca,
    openKey, ck, cv, ch, cont, comma, colon]
  cases a <;> rfl

def landedValue (x : SRec) := cur x 1 = 5#64 ∧ cur x 3 = 1#64

theorem captureEnd (w : Wiring cell m sp x y V) (mv : Move m x y V a)
    (busy : cur x 10 = 1#64) (depth : cur x 11 = 1#64)
    (prior : ¬landedValue x) : bit V 674 = true ↔ landedValue y := by
  simp only [w.count.finish, busy, decide_true, Bool.true_and, endsHere, mv.pop, mv.endValue,
    mv.finishScalar, depth, landedValue, mv.state, mv.depth]
  unfold landedValue at prior
  cases a <;> simp [Json.Action.pop, Json.Action.push, Json.Action.pc, prior]
  all_goals split <;> simp

structure Busy (x : SRec) (raw : Bytes) (len : Word) : Prop where
  bound : raw.length ≤ x.arg0.toNat
  found : cur x 10 = 1#64
  depth : cur x 11 = 1#64
  count : (cur x 12).toNat = raw.length
  length : cur x 16 = len
  more : ¬landedValue x

variable {len : Word}

theorem Busy.start (s : ValidScan m key x [.object]) (w : Wiring cell m sp x y V)
    (mv : Move m x y V a) (yes : selects m x = true)
    (zero : cur x 12 = 0#64) (length : cur x 16 = len) :
    Busy y (consumed m x) len := by
  have start : bit V 305 = true := w.branches.start.trans yes
  have on : bit V 624 = true := by rw [w.count.emit, start]; rfl
  simp only [selects,atState,activeAt,selected,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨active,pc⟩,⟨d,_⟩,f⟩ := yes
  have ne : a ≠ .space := by
    rintro rfl; cases mv.enabled with | space ws => simp [ws] at active
  have bytes := (activeValue w mv pc ne).2.2.1
  have stop : bit V 674 = false := by simp [w.count.finish,f]
  have pos := (w.consumed s.bound).2.1
  have size : cur y 16 = cur x 16 := congrArg (fun t => t.2.2.2.2.2) w.header
  refine ⟨by omega, by rw [w.count.found, stop, start]; rfl,
    by rw [w.count.saved,start,d,s.one]; rfl, ?_,size.trans length,?_⟩
  · rw [w.count.count,on,zero,bytes]; rfl
  · unfold landedValue; rw [mv.state]
    rcases valueAct mv pc with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | simp [Json.Action.pc]

theorem Busy.step (h : Busy x raw len) (s : ValidScan m key x ks)
    (w : Wiring cell m sp x y V) (mv : Move m x y V a) :
    Busy y (raw ++ consumed m x) len ∨
      (landedValue y ∧ (raw ++ consumed m x).length = len.toNat) := by
  have start : bit V 305 = false := by simp [w.branches.start, selected, h.found]
  have count : (cur y 12).toNat = (raw ++ consumed m x).length := by
    have lt : x.arg0.toNat < x.arg1.toNat :=
      Nat.lt_of_le_of_ne s.bound (fun eq => w.nonend (BitVec.toNat_inj.mp eq))
    have b := h.bound
    rw [w.count.count, emission w mv h.found, List.length_append, mv.bytes]
    cases a.retry
    · change (cur x 12 + 1#64).toNat = raw.length + 1
      rw [BitVec.toNat_add,h.count]
      exact Nat.mod_eq_of_lt (by change raw.length + 1 < 2^64; omega)
    · exact h.count
  have last := captureEnd w mv h.found h.depth h.more
  cases end' : bit V 674
  · left
    have pos := (w.consumed s.bound).2.1
    have b := h.bound
    have length : cur y 16 = cur x 16 := congrArg (fun t => t.2.2.2.2.2) w.header
    exact ⟨by rw [List.length_append]; omega, by rw [w.count.found,end',start,h.found]; rfl,
      by rw [w.count.saved,start,h.depth]; rfl, count,length.trans h.length,
      fun done => Bool.false_ne_true (end'.symm.trans (last.mpr done))⟩
  · exact .inr ⟨last.mp end', by rw [← count, w.count.exactLen end', h.length]⟩

#assert_std_axioms captureEnd Busy.start Busy.step
#print axioms captureEnd
#print axioms Busy.start
#print axioms Busy.step
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
