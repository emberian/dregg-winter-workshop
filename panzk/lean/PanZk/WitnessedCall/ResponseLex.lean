import PanZk.WitnessedCall.JsonRead
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.ResponseLex` — the JSON lexer one lane at a time

The relation reads an event's JSON with `readJson` (`JsonRead`): `jsonLex` rewrites the
provider's text into canonical form and `parse` reads that. The response regions parse canonical
text. The lexer region `json_lex` connects the two in lockstep over the event's raw data line (in
the body stream) and a canonical stream `C` the prover lays: one lane consumes at most one raw byte
and lays at most one canonical byte, so `json_val` and the tree regions run on `C` unchanged.

A lane's state is where the lexer is (`LexSt`) and the canonical bytes `lexStep` wrote that are not
laid yet (`pend`, at most six: `lexStep_out_length`). A lane with bytes pending lays the first and
reads nothing; a lane with none reads one raw byte, steps the lexer and lays the first byte it
writes, if any (`lexLane`). At the end of the raw run nothing is pending and the lexer is outside
a string.

`LexFrom l raw C` is what the region's contract says of a lane `l` at raw run `raw`: the lexer from
`l.st` reads `raw` to some output `o` ending outside a string, and `C` is `l.pend ++ o`. Its three
step lemmas are the region's induction, one per kind of lane (`lexFrom_lay`, `lexFrom_read`,
`lexFrom_end`), and `jsonLex_of_lexFrom` turns the first lane's into the relation's `jsonLex raw =
some C`. -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-! ## 1. Output sizes -/

theorem escByte_length_le (b : Nat) : (escByte b).length ≤ 6 := by
  unfold escByte
  repeat' split
  all_goals simp

theorem utf8Enc_length_le (cp : Nat) : (utf8Enc cp).length ≤ 4 := by
  unfold utf8Enc
  repeat' split
  all_goals simp

theorem cpCanon_length_le (cp : Nat) : (cpCanon cp).length ≤ 6 := by
  unfold cpCanon
  split
  · exact escByte_length_le cp
  · exact Nat.le_trans (utf8Enc_length_le cp) (by decide)

theorem hexDone_length_le (hi : Option Nat) (cu : Nat) (st : LexSt) (o : Bytes)
    (h : hexDone hi cu = some (st, o)) : o.length ≤ 6 := by
  unfold hexDone at h
  cases hi with
  | none =>
    simp only at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · cases h; exact cpCanon_length_le cu
  | some hh =>
    simp only at h
    split at h
    · cases h; exact Nat.le_trans (utf8Enc_length_le _) (by decide)
    · cases h

/-- **One raw byte writes at most six canonical bytes**, so a lane's pending bytes fit six. -/
theorem lexStep_out_length (st : LexSt) (b : Nat) (st' : LexSt) (o : Bytes)
    (h : lexStep st b = some (st', o)) : o.length ≤ 6 := by
  cases st with
  | out w g =>
    simp only [lexStep] at h
    repeat' split at h
    all_goals (cases h; try simp)
  | str =>
    simp only [lexStep] at h
    repeat' split at h
    all_goals (cases h; try simp)
  | bs =>
    simp only [lexStep] at h
    repeat' split at h
    all_goals (cases h; try simp)
  | hex k acc hi =>
    simp only [lexStep] at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · exact hexDone_length_le hi _ st' o h
  | lowBs hh =>
    simp only [lexStep] at h
    split at h
    · cases h; simp
    · cases h
  | lowU hh =>
    simp only [lexStep] at h
    split at h
    · cases h; simp
    · cases h

/-! ## 2. A lane -/

/-- A lane of `json_lex`: where the lexer is, and the canonical bytes written but not laid. -/
structure LexLane where
  st : LexSt
  pend : Bytes

/-- **One lane**, given the next raw byte if the run has one: lay the first pending byte and read
nothing, or (nothing pending) read the byte, step the lexer and lay the first byte it writes. The
result: the next lane, whether a raw byte was read, and the byte laid. -/
def lexLane (l : LexLane) (b : Option Nat) : Option (LexLane × Bool × Option Nat) :=
  match l.pend with
  | c :: rest => some (⟨l.st, rest⟩, false, some c)
  | [] =>
    match b with
    | none => none
    | some x => (lexStep l.st x).map fun p => (⟨p.1, p.2.tail⟩, true, p.2.head?)

/-- The lexer from lane `l` reads the raw run `raw` to an output ending outside a string, and the
canonical bytes from here are `C`: the pending bytes, then that output. -/
def LexFrom (l : LexLane) (raw C : Bytes) : Prop :=
  ∃ o w g, lexGo l.st raw = some (o, .out w g) ∧ C = l.pend ++ o

/-- A lane that lays a pending byte `c`. -/
theorem lexFrom_lay (st : LexSt) (c : Nat) (rest raw C : Bytes) (h : LexFrom ⟨st, rest⟩ raw C) :
    LexFrom ⟨st, c :: rest⟩ raw (c :: C) := by
  obtain ⟨o, w, g, hgo, rfl⟩ := h
  exact ⟨o, w, g, hgo, rfl⟩

/-- A lane with nothing pending that reads the raw byte `b`: the lexer writes `o` from `st`; the
next lane holds `o`'s tail and this lane lays its head (if any). -/
theorem lexFrom_read (st st' : LexSt) (b : Nat) (o raw C : Bytes) (hstep : lexStep st b = some (st', o))
    (h : LexFrom ⟨st', o.tail⟩ raw C) :
    LexFrom ⟨st, []⟩ (b :: raw) (o.head?.toList ++ C) := by
  obtain ⟨o', w, g, hgo, rfl⟩ := h
  refine ⟨o ++ o', w, g, ?_, ?_⟩
  · simp [lexGo, hstep, hgo]
  · cases o <;> simp

/-- The last lane: nothing pending, the run read, the lexer outside a string. -/
theorem lexFrom_end (w g : Bool) : LexFrom ⟨.out w g, []⟩ [] [] := ⟨[], w, g, rfl, rfl⟩

/-- **The first lane's fact is the relation's reading**: from the start state with nothing
pending, `C` is the canonical form of `raw`. -/
theorem jsonLex_of_lexFrom (raw C : Bytes) (h : LexFrom ⟨.out false false, []⟩ raw C) :
    jsonLex raw = some C := by
  obtain ⟨o, w, g, hgo, rfl⟩ := h
  simp [jsonLex, hgo]

/-- And back: a text the lexer reads has the first lane's fact, so the honest prover's lanes exist. -/
theorem lexFrom_of_jsonLex (raw C : Bytes) (h : jsonLex raw = some C) :
    LexFrom ⟨.out false false, []⟩ raw C := by
  unfold jsonLex at h
  cases hgo : lexGo (.out false false) raw with
  | none => rw [hgo] at h; cases h
  | some p =>
    obtain ⟨c, st⟩ := p
    rw [hgo] at h
    cases st with
    | out w g => exact ⟨c, w, g, hgo, by simp at h; simp [h]⟩
    | _ => cases h

/-- `lexLane` takes the steps the three lemmas name: laying a pending byte, or reading one. -/
theorem lexLane_lay (st : LexSt) (c : Nat) (rest : Bytes) (b : Option Nat) :
    lexLane ⟨st, c :: rest⟩ b = some (⟨st, rest⟩, false, some c) := rfl

theorem lexLane_read (st st' : LexSt) (x : Nat) (o : Bytes) (h : lexStep st x = some (st', o)) :
    lexLane ⟨st, []⟩ (some x) = some (⟨st', o.tail⟩, true, o.head?) := by
  simp [lexLane, h]

/-- A provider's `{"type": "ping"}` is laid as `{"type":"ping"}`: the space is read and lays
nothing. -/
example : jsonLex [123, 34, 116, 121, 112, 101, 34, 58, 32, 34, 112, 105, 110, 103, 34, 125] =
    some [123, 34, 116, 121, 112, 101, 34, 58, 34, 112, 105, 110, 103, 34, 125] := by decide

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.lexStep_out_length PanZk.WitnessedCall.lexFrom_read
  PanZk.WitnessedCall.jsonLex_of_lexFrom PanZk.WitnessedCall.lexFrom_of_jsonLex
