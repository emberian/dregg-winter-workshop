-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonContext
import PanZk.Zkvm.PublicHttpsJsonLexAtoms

/-! # Canonical prefixes at every scanner state -/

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

def AtObject (base ks : Shape) (q : Bytes) : Prop :=
  ∃ tail p put, ks = .object :: tail ∧ Slot base tail p ∧ ObjectHole p q put

def AtArray (base ks : Shape) (q : Bytes) : Prop :=
  (∃ tail p, ks = .emptyArray :: tail ∧ Slot base tail p ∧ q = p ++ [91]) ∨
  (∃ tail p put, ks = .array :: tail ∧ Slot base tail p ∧ ArrayHole p q put)

def ReadingKey (base ks : Shape) (x : SRec) (l : Bytes) : Prop :=
  cur x 9 = 1#64 ∧ ∃ raw seen q, AtObject base ks q ∧ Outside raw q false ∧
    l = raw ++ (34 :: seen) ∧ InString seen seen false

def ReadingString (base ks : Shape) (x : SRec) (l : Bytes) : Prop :=
  ∃ raw seen decoded q, Slot base ks q ∧ Outside raw q false ∧
    l = raw ++ (34 :: seen) ∧ ValueString x seen decoded

def ReadingScalar (base ks : Shape) (x : SRec) (l : Bytes) : Prop :=
  ∃ raw seen q, Slot base ks q ∧ Outside raw q false ∧ l = raw ++ seen ∧
    ScalarPrefix (cur x 21).toNat seen

def CompleteValue (base ks : Shape) (l : Bytes) : Prop :=
  ∃ q v word, Slot base ks q ∧ Outside l (q ++ ser v) word ∧ v.NumsOk

/-- The current state indexes the evidence about the strict lexer.
The prefix can start at the document or at an individual value slot. -/
def Packet (base ks : Shape) (x : SRec) (l : Bytes) : Nat → Prop
  | 0 => ∃ q, Slot base ks q ∧ Outside l q false
  | 1 => ∃ tail p, ks = .object :: tail ∧ Slot base tail p ∧ Outside l (p ++ [123]) false
  | 2 => ∃ q, AtArray base ks q ∧ Outside l q false
  | 3 => ReadingKey base ks x l ∨ ReadingString base ks x l
  | 4 => ReadingScalar base ks x l
  | 5 => CompleteValue base ks l
  | 6 => ∃ q k, AtObject base ks q ∧ Outside l (q ++ ser (.str k)) false
  | 7 => ∃ q, AtObject base ks q ∧ Outside l q false
  | _ => False

def Parsed (base ks : Shape) (x : SRec) (l : Bytes) :=
  Packet base ks x l (cur x 1).toNat

theorem Parsed.start (st : cur x 1 = 0#64) : Parsed base base x [] := by
  unfold Parsed; rw [st]
  exact ⟨[], .root, Outside.start⟩

/-- The first digit, minus sign or literal byte starts a scalar at the
current slot, after exactly the prefix already read by the outer lexer. -/
theorem ReadingScalar.start (mv : Move m x y V .scalar) (h : Packet base ks x l 0) :
    ReadingScalar base ks y (l ++ consumed m x) := by
  obtain ⟨p, slot, lex⟩ := h
  exact ⟨l, _, p, slot, lex, rfl, mv.beginScalar⟩

/-- A continuation preserves the outer slot and extends only the
lexeme, using the DFA output of the same checked transition. -/
theorem ReadingScalar.step (w : Wiring cell m sp x y V) (mv : Move m x y V .continueScalar)
    (h : ReadingScalar base ks x l) : ReadingScalar base ks y (l ++ consumed m x) := by
  obtain ⟨raw, seen, p, slot, lex, rfl, pref⟩ := h
  exact ⟨raw, _, p, slot, lex, List.append_assoc _ _ _, mv.moreScalar w pref⟩

theorem ReadingScalar.finish (h : ReadingScalar base ks x l)
    (ok : accepts (cur x 21).toNat = true) : CompleteValue base ks l := by
  obtain ⟨raw,seen,p,slot,lex,eq,pref⟩ := h
  obtain ⟨v,num,same⟩ := pref.canonical ok
  subst seen l
  exact ⟨p, v, _, slot, lex.value num pref.nonempty, num⟩

theorem CompleteValue.atBase (h : CompleteValue base ks l) (le : ks.length ≤ base.length) :
    ks = base ∧ ∃ v : JVal, v.NumsOk ∧ jsonLex l = some (ser v) ∧ readJson l = some v := by
  obtain ⟨q,v,word,slot,lex,num⟩ := h
  obtain ⟨rfl,rfl⟩ := slot.atBase le
  exact ⟨rfl, v, num, lex.lex, lex.read num⟩

theorem Packet.whiteSpace {s : Word} {b : Nat} (h : Packet base ks x l s.toNat)
    (skip : skipSpace s b = true) : Packet base ks y (l ++ [b]) s.toNat := by
  simp only [skipSpace, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at skip
  obtain ⟨states,ws⟩ := skip
  rcases states with ((rfl|rfl)|(rfl|rfl))|(rfl|rfl)
  · obtain ⟨q,slot,lex⟩ := h; exact ⟨q,slot,lex.space ws⟩
  · obtain ⟨t,p,eq,slot,lex⟩ := h; exact ⟨t,p,eq,slot,lex.space ws⟩
  · obtain ⟨q,arr,lex⟩ := h; exact ⟨q,arr,lex.space ws⟩
  · obtain ⟨q,v,word,slot,lex,num⟩ := h; exact ⟨q,v,word,slot,lex.space ws,num⟩
  · obtain ⟨q,k,obj,lex⟩ := h; exact ⟨q,k,obj,lex.space ws⟩
  · obtain ⟨q,obj,lex⟩ := h; exact ⟨q,obj,lex.space ws⟩

#assert_std_axioms ReadingScalar.start ReadingScalar.step
#print axioms ReadingScalar.start
#print axioms ReadingScalar.step
#assert_std_axioms Parsed.start ReadingScalar.finish CompleteValue.atBase Packet.whiteSpace
#print axioms Parsed.start
#print axioms ReadingScalar.finish
#print axioms CompleteValue.atBase
#print axioms Packet.whiteSpace
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
