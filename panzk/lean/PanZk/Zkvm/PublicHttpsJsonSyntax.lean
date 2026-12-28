-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMove

/-! # Ordered partial objects and arrays in the existing canonical serialization -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


open PanZk.WitnessedCall (Bytes JVal JObj JList ser serTail serMembers)

def memberBytes (name : Bytes) := ser (.str name) ++ [58]

/-- An object opened at canonical prefix p. At q the scanner expects a
member. Filling the hole preserves the order of every previous pair. -/
structure ObjectHole (p q : Bytes) (put : JObj → JObj) : Prop where
  values : ∀ (k : Bytes) (v : JVal) (tail : JObj),
    q ++ memberBytes k ++ ser v ++ serMembers tail = p ++ ser (.obj (put (.cons k v tail)))
  numbers : ∀ tail : JObj, tail.NumsOk → (put tail).NumsOk

/-- The analogous hole immediately before the next array element. -/
structure ArrayHole (p q : Bytes) (put : JList → JList) : Prop where
  values : ∀ (v : JVal) (tail : JList),
    q ++ ser v ++ serTail tail = p ++ ser (.arr (put (.cons v tail)))
  numbers : ∀ tail : JList, tail.NumsOk → (put tail).NumsOk

variable {p q : Bytes} {k : Bytes} {v : JVal} {o : JObj → JObj} {l : JList → JList}

theorem ObjectHole.begin (p : Bytes) : ObjectHole p (p ++ [123]) id := by
  refine ⟨?_, fun _ h => h⟩
  intro k v tail
  simp [memberBytes, ser, List.append_assoc]

theorem ArrayHole.begin (p : Bytes) : ArrayHole p (p ++ [91]) id := by
  refine ⟨?_, fun _ h => h⟩
  intro v tail
  simp [ser, List.append_assoc]

theorem ObjectHole.comma (h : ObjectHole p q o) (k : Bytes) (ok : v.NumsOk) :
    ObjectHole p (q ++ memberBytes k ++ ser v ++ [44]) (fun tail => o (.cons k v tail)) := by
  refine ⟨?_, fun tail ht => h.numbers _ (show v.NumsOk ∧ tail.NumsOk from ⟨ok, ht⟩)⟩
  intro name value tail
  rw [← h.values k v (.cons name value tail)]
  simp [memberBytes, ser, serMembers, List.append_assoc]

theorem ArrayHole.comma (h : ArrayHole p q l) (ok : v.NumsOk) :
    ArrayHole p (q ++ ser v ++ [44]) (fun tail => l (.cons v tail)) := by
  refine ⟨?_, fun tail ht => h.numbers _ (show v.NumsOk ∧ tail.NumsOk from ⟨ok, ht⟩)⟩
  intro value tail
  rw [← h.values v (.cons value tail)]
  simp [serTail, List.append_assoc]

theorem ObjectHole.close (h : ObjectHole p q o) (k : Bytes) (ok : v.NumsOk) :
    (o (.cons k v .nil)).NumsOk ∧
    q ++ memberBytes k ++ ser v ++ [125] = p ++ ser (.obj (o (.cons k v .nil))) := by
  exact ⟨h.numbers _ (show v.NumsOk ∧ True from ⟨ok, trivial⟩), h.values k v .nil⟩

theorem ArrayHole.close (h : ArrayHole p q l) (ok : v.NumsOk) :
    (l (.cons v .nil)).NumsOk ∧ q ++ ser v ++ [93] = p ++ ser (.arr (l (.cons v .nil))) := by
  exact ⟨h.numbers _ (show v.NumsOk ∧ True from ⟨ok, trivial⟩), h.values v .nil⟩

#assert_std_axioms ObjectHole.begin ObjectHole.comma ObjectHole.close ArrayHole.begin ArrayHole.comma ArrayHole.close
#print axioms ObjectHole.begin
#print axioms ObjectHole.comma
#print axioms ObjectHole.close
#print axioms ArrayHole.begin
#print axioms ArrayHole.comma
#print axioms ArrayHole.close
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
