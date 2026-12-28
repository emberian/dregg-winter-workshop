-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMove
import PanZk.Zkvm.PublicHttpsJsonString

/-! # Composing actual value, string and delimiter reads in the strict response lexer -/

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


open PanZk.WitnessedCall (Bytes JVal lexGo lexGo_append lexStep ser esc endsWord lexGo_ser
  jsonLex isWs isStruct readJson readJson_ser)

variable {raw canon seen decoded : Bytes} {word : Bool} {b : Nat} {v : JVal}

def Outside (raw canon : Bytes) (word : Bool) : Prop :=
  ∃ gap : Bool, lexGo (.out false false) raw = some (canon, .out word gap)

theorem Outside.start : Outside [] [] false := ⟨false, rfl⟩

theorem Outside.lex (h : Outside raw canon word) : jsonLex raw = some canon := by
  obtain ⟨gap, eq⟩ := h
  simp [jsonLex, eq]

theorem Outside.space (h : Outside raw canon word) (ws : white b = true) :
    Outside (raw ++ [b]) canon word := by
  have w : isWs b = true := by
    simpa only [white, isWs, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using ws
  obtain ⟨gap, eq⟩ := h
  exact ⟨true, by rw [lexGo_append, eq]; simp [lexGo, lexStep, w]⟩

theorem Outside.punct (h : Outside raw canon word)
    (sep : b = 123 ∨ b = 125 ∨ b = 91 ∨ b = 93 ∨ b = 58 ∨ b = 44) :
    Outside (raw ++ [b]) (canon ++ [b]) false := by
  obtain ⟨gap, eq⟩ := h
  refine ⟨false, ?_⟩
  rw [lexGo_append, eq]
  rcases sep with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Outside.quoted (h : Outside raw canon false) (str : InString seen decoded false) :
    Outside (raw ++ (34 :: seen ++ [34])) (canon ++ ser (.str decoded)) false := by
  obtain ⟨gap, eq⟩ := h
  change lexGo .str seen = some (esc decoded, .str) at str
  have start : lexStep (.out false gap) 34 = some (.str, [34]) := rfl
  have close : lexGo .str [34] = some ([34], .out false false) := rfl
  refine ⟨false, ?_⟩
  rw [lexGo_append, eq]
  simp only [Option.bind_some, List.cons_append]
  rw [lexGo, start]
  simp only [lexGo_append, str, close, Option.bind_some, Option.map_some, ser]
  <;> rfl

private theorem ignoreGap (bs : Bytes) (gap : Bool) (nonempty : bs ≠ []) :
    lexGo (.out false gap) bs = lexGo (.out false false) bs := by
  cases bs with
  | nil => contradiction
  | cons c cs =>
    have same : lexStep (.out false gap) c = lexStep (.out false false) c := by
      simp [lexStep]
    rw [lexGo, same, ← lexGo]

theorem Outside.value (h : Outside raw canon false) (ok : v.NumsOk)
    (nonempty : ser v ≠ []) :
    Outside (raw ++ ser v) (canon ++ ser v) (endsWord v) := by
  obtain ⟨gap, eq⟩ := h
  have read := lexGo_ser v false [] ok
  simp only [List.append_nil, lexGo, Option.map_some] at read
  refine ⟨false, ?_⟩
  rw [lexGo_append, eq]
  change (lexGo (.out false gap) (ser v)).map _ = _
  rw [ignoreGap _ gap nonempty, read]
  rfl

theorem Outside.read (h : Outside raw (ser v) word) (ok : v.NumsOk) :
    readJson raw = some v := by
  have eq := readJson_ser v ok
  rw [readJson, PanZk.WitnessedCall.jsonLex_ser v ok] at eq
  rw [readJson, h.lex]
  exact eq

theorem ScalarPrefix.nonempty {k : Nat} (h : ScalarPrefix k seen) : seen ≠ [] := by
  cases h with
  | @number l s bounds bytes run =>
    intro e; rw [e, List.foldl_nil] at run; omega
  | _ => simp

#assert_std_axioms Outside.quoted Outside.value Outside.read ScalarPrefix.nonempty
#print axioms Outside.quoted
#print axioms Outside.value
#print axioms Outside.read
#print axioms ScalarPrefix.nonempty
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
