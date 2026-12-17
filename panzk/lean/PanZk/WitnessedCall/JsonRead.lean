import PanZk.WitnessedCall.Json
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.JsonRead` — reading every RFC 8259 document a provider sends

A response is the provider's bytes, not ours: its JSON may have insignificant whitespace and any
escape RFC 8259 allows (`\/`, `\u00e9`, upper-case hex, surrogate pairs), where `parse` reads only
the canonical form (RFC 8785 escaping, no whitespace) that the request side renders and that
commitments are taken over. `readJson` reads the provider's form in two steps:

1. `jsonLex` rewrites the text token by token into canonical form: whitespace between tokens is
   dropped, and every string is decoded and written again as `esc` of its value (a `\u` escape
   below `0x80` becomes its canonical escape or byte, one above becomes the code point's UTF-8
   bytes, a surrogate pair its four bytes; raw bytes stay). Whitespace is refused where dropping
   it would join two tokens (`1 2`, `tr ue`): between two bytes that are neither whitespace, a
   structural character nor a quote. Everywhere else RFC 8259 §2 allows whitespace only beside a
   structural character or at the ends of the text, and a run of non-structural tokens left
   adjacent by dropping it is refused by `parse` as it is by the RFC's grammar. A lone surrogate
   escape, a raw control byte in a string or an unknown escape is refused.
2. `parse` reads the canonical text.

So a string's value is the decoded byte string, whatever escapes the provider chose, and a
reveal or commitment over it is over that value (`esc` of it, as a request hole commits).

* `readJson_ser`: on a canonical document `ser v` the reader returns `v`, as `parse` does
  (`parse_ser`): the two readers agree on every document `parse` reads back from its
  serialization.
* `lexGo_esc`: inside a string the lexer writes a canonically escaped run back unchanged.

Raw bytes of a string are passed through without a UTF-8 check, as `parse` does; the circuits
that check a response's strings require UTF-8 of every string they accept. -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-- RFC 8259 §2 insignificant whitespace. -/
def isWs (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13

/-- The six structural characters `[ ] { } : ,`. -/
def isStruct (c : Nat) : Bool := c == 91 || c == 93 || c == 123 || c == 125 || c == 58 || c == 44

/-- A byte of a number or a literal name outside strings: anything but whitespace, a structural
character or a quote. -/
def isWord (c : Nat) : Bool := !(isWs c || isStruct c || c == 34)

/-- Value of a hexadecimal digit of either case. -/
def hexAny (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- UTF-8 encoding of a code point (RFC 3629 §3). -/
def utf8Enc (cp : Nat) : Bytes :=
  if cp < 0x80 then [cp]
  else if cp < 0x800 then [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp < 0x10000 then [0xE0 + cp / 4096, 0x80 + cp / 64 % 64, 0x80 + cp % 64]
  else [0xF0 + cp / 262144, 0x80 + cp / 4096 % 64, 0x80 + cp / 64 % 64, 0x80 + cp % 64]

/-- A code point as a canonical string writes it: its escape or byte below `0x80`, else its UTF-8
bytes. -/
def cpCanon (cp : Nat) : Bytes := if cp < 0x80 then escByte cp else utf8Enc cp

/-- Where the lexer is between two bytes. -/
inductive LexSt where
  /-- Outside strings: whether the last byte kept was a word byte, and whether whitespace was
  dropped since. -/
  | out (word gap : Bool)
  /-- Inside a string. -/
  | str
  /-- After a backslash in a string. -/
  | bs
  /-- `k` hexadecimal digits of a `\u` escape read, of value `acc`, after the high surrogate
  `hi` when this escape must be its low half. -/
  | hex (k acc : Nat) (hi : Option Nat)
  /-- After the high surrogate `hi`: its low half's backslash is due. -/
  | lowBs (hi : Nat)
  /-- After the high surrogate `hi` and a backslash: the `u` is due. -/
  | lowU (hi : Nat)
  deriving DecidableEq

/-- The end of a `\u` escape of code unit `cu`. -/
def hexDone (hi : Option Nat) (cu : Nat) : Option (LexSt × Bytes) :=
  match hi with
  | none =>
    if 0xD800 ≤ cu ∧ cu < 0xDC00 then some (.lowBs cu, [])
    else if 0xDC00 ≤ cu ∧ cu < 0xE000 then none
    else some (.str, cpCanon cu)
  | some h =>
    if 0xDC00 ≤ cu ∧ cu < 0xE000 then
      some (.str, utf8Enc (0x10000 + (h - 0xD800) * 1024 + (cu - 0xDC00)))
    else none

/-- One byte: the next state and the canonical bytes it writes. -/
def lexStep : LexSt → Nat → Option (LexSt × Bytes)
  | .out word gap, c =>
    if isWs c then some (.out word true, [])
    else if c = 34 then some (.str, [34])
    else if isStruct c then some (.out false false, [c])
    else if word && gap then none
    else some (.out true false, [c])
  | .str, c =>
    if c = 34 then some (.out false false, [34])
    else if c = 92 then some (.bs, [])
    else if c < 32 then none
    else some (.str, [c])
  | .bs, c =>
    if c = 117 then some (.hex 0 0 none, [])
    else if c = 47 then some (.str, [47])
    else if c = 34 ∨ c = 92 ∨ c = 98 ∨ c = 102 ∨ c = 110 ∨ c = 114 ∨ c = 116 then some (.str, [92, c])
    else none
  | .hex k acc hi, c =>
    match hexAny c with
    | none => none
    | some d => if k < 3 then some (.hex (k + 1) (16 * acc + d) hi, []) else hexDone hi (16 * acc + d)
  | .lowBs h, c => if c = 92 then some (.lowU h, []) else none
  | .lowU h, c => if c = 117 then some (.hex 0 0 (some h), []) else none

/-- The lexer over a run of bytes: what it writes and where it ends. -/
def lexGo : LexSt → Bytes → Option (Bytes × LexSt)
  | st, [] => some ([], st)
  | st, c :: r =>
    match lexStep st c with
    | none => none
    | some (st', o) => (lexGo st' r).map fun p => (o ++ p.1, p.2)

/-- A JSON text in canonical form: the text rewritten token by token, ending outside a string. -/
def jsonLex (b : Bytes) : Option Bytes :=
  match lexGo (.out false false) b with
  | some (c, .out _ _) => some c
  | _ => none

/-- **The response's JSON reader**: RFC 8259 text, read through its canonical form. -/
def readJson (b : Bytes) : Option JVal := (jsonLex b).bind parse

theorem lexGo_append (st : LexSt) (a b : Bytes) :
    lexGo st (a ++ b) = (lexGo st a).bind fun p =>
      (lexGo p.2 b).map fun q => (p.1 ++ q.1, q.2) := by
  induction a generalizing st with
  | nil => simp [lexGo]
  | cons c a ih =>
    simp only [List.cons_append, lexGo]
    cases lexStep st c with
    | none => rfl
    | some x =>
      simp only [ih]
      cases lexGo x.1 a with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.bind_some]
        cases lexGo p.2 b <;> simp

/-- Inside a string the escaped form of a byte is written back as it is. -/
theorem lexGo_escByte_fin : ∀ b < 256, lexGo .str (escByte b) = some (escByte b, .str) := by
  decide +kernel

theorem lexGo_escByte (b : Nat) : lexGo .str (escByte b) = some (escByte b, .str) := by
  by_cases hb : b < 256
  · exact lexGo_escByte_fin b hb
  · have he : escByte b = [b] := by
      simp [escByte, show b ≠ 34 by omega, show b ≠ 92 by omega, show b ≠ 8 by omega,
        show b ≠ 9 by omega, show b ≠ 10 by omega, show b ≠ 12 by omega, show b ≠ 13 by omega,
        show ¬ b < 32 by omega]
    rw [he]
    simp [lexGo, lexStep, show b ≠ 34 by omega, show b ≠ 92 by omega, show ¬ b < 32 by omega]

/-- **A canonically escaped run is written back unchanged.** -/
theorem lexGo_esc (s r : Bytes) :
    lexGo .str (esc s ++ r) = (lexGo .str r).map fun p => (esc s ++ p.1, p.2) := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [esc_cons, List.append_assoc, lexGo_append, lexGo_escByte]
    simp only [Option.bind_some, ih, Option.map_map]
    cases lexGo .str r <;> simp [Function.comp_def]

/-- Which state a value's serialization leaves the lexer in. -/
def endsWord : JVal → Bool
  | .null | .bool _ | .num _ => true
  | _ => false

theorem lexGo_words (w : Bool) (l : Bytes) (hl : ∀ c ∈ l, isWord c = true) (hne : l ≠ []) :
    lexGo (.out w false) l = some (l, .out true false) := by
  induction l generalizing w with
  | nil => exact absurd rfl hne
  | cons c l ih =>
    have hc := hl c (by simp)
    simp only [isWord, Bool.not_eq_true', Bool.or_eq_false_iff] at hc
    obtain ⟨⟨hws, hst⟩, hq⟩ := hc
    have hq' : c ≠ 34 := by simpa using hq
    simp only [lexGo, lexStep, hws, hst, hq', Bool.false_eq_true, if_false, Bool.and_false]
    cases l with
    | nil => rfl
    | cons d l => rw [ih true (fun x hx => hl x (by simp [hx])) (by simp)]; rfl

theorem isWord_of_isNumByte (c : Nat) (h : isNumByte c = true) : isWord c = true := by
  simp only [isNumByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [isWord, isWs, isStruct, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

theorem lexGo_sep (w : Bool) (c : Nat) (hc : isStruct c = true) (r : Bytes) :
    lexGo (.out w false) (c :: r) = (lexGo (.out false false) r).map fun p => (c :: p.1, p.2) := by
  have hws : isWs c = false := by
    simp only [isStruct, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  have hq : c ≠ 34 := by simp only [isStruct, Bool.or_eq_true, beq_iff_eq] at hc; omega
  simp [lexGo, lexStep, hws, hq, hc]

theorem lexGo_quoted (w : Bool) (s r : Bytes) :
    lexGo (.out w false) (34 :: (esc s ++ 34 :: r)) =
      (lexGo (.out false false) r).map fun p => (34 :: (esc s ++ 34 :: p.1), p.2) := by
  have h1 : lexStep (.out w false) 34 = some (.str, [34]) := by cases w <;> rfl
  have h2 : lexStep .str 34 = some (.out false false, [34]) := rfl
  rw [lexGo, h1]
  simp only
  rw [show esc s ++ 34 :: r = esc s ++ [34] ++ r by simp, List.append_assoc, lexGo_esc]
  rw [List.singleton_append, lexGo, h2]
  cases h : lexGo (.out false false) r <;> simp [h]

mutual
theorem lexGo_ser : ∀ (v : JVal) (w : Bool) (r : Bytes), v.NumsOk →
    lexGo (.out w false) (ser v ++ r) =
      (lexGo (.out (endsWord v) false) r).map fun p => (ser v ++ p.1, p.2)
  | .null, w, r, _ => by
    rw [lexGo_append]; cases w <;> (simp only [ser, endsWord]; rfl) <;> (cases lexGo _ r <;> rfl)
  | .bool true, w, r, _ => by
    rw [lexGo_append]; cases w <;> (simp only [ser, endsWord]; rfl) <;> (cases lexGo _ r <;> rfl)
  | .bool false, w, r, _ => by
    rw [lexGo_append]; cases w <;> (simp only [ser, endsWord]; rfl) <;> (cases lexGo _ r <;> rfl)
  | .num l, w, r, hok => by
    simp only [JVal.NumsOk] at hok
    have hall : ∀ c ∈ l, isWord c = true := by
      unfold numLexOk at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      exact fun c hc => isWord_of_isNumByte c (hok.1 c hc)
    simp only [ser, endsWord]
    rw [lexGo_append, lexGo_words w l hall (numLexOk_ne_nil hok)]
    simp
  | .str s, w, r, _ => by
    simp only [ser, endsWord, List.cons_append, List.append_assoc, List.nil_append]
    rw [lexGo_quoted]
  | .arr .nil, w, r, _ => by
    simp only [ser, endsWord, List.cons_append, List.nil_append]
    rw [lexGo_sep w 91 rfl, lexGo_sep false 93 rfl]
    simp [Function.comp_def]
  | .arr (.cons v rest), w, r, hok => by
    simp only [JVal.NumsOk, JList.NumsOk] at hok
    simp only [ser, endsWord, List.cons_append, List.append_assoc]
    rw [lexGo_sep w 91 rfl, lexGo_ser v false _ hok.1, Option.map_map]
    rw [lexGo_serTail rest (endsWord v) r hok.2, Option.map_map]
    simp [Function.comp_def]
  | .obj .nil, w, r, _ => by
    simp only [ser, endsWord, List.cons_append, List.nil_append]
    rw [lexGo_sep w 123 rfl, lexGo_sep false 125 rfl]
    simp [Function.comp_def]
  | .obj (.cons k v rest), w, r, hok => by
    simp only [JVal.NumsOk, JObj.NumsOk] at hok
    simp only [ser, endsWord, List.cons_append, List.append_assoc]
    rw [lexGo_sep w 123 rfl, lexGo_quoted, Option.map_map, lexGo_sep false 58 rfl, Option.map_map,
      lexGo_ser v false _ hok.1, Option.map_map, lexGo_serMembers rest (endsWord v) r hok.2,
      Option.map_map]
    simp [Function.comp_def]
theorem lexGo_serTail : ∀ (xs : JList) (w : Bool) (r : Bytes), xs.NumsOk →
    lexGo (.out w false) (serTail xs ++ r) =
      (lexGo (.out false false) r).map fun p => (serTail xs ++ p.1, p.2)
  | .nil, w, r, _ => by
    simp only [serTail, List.cons_append, List.nil_append]
    rw [lexGo_sep w 93 rfl]
  | .cons v rest, w, r, hok => by
    simp only [JList.NumsOk] at hok
    simp only [serTail, List.cons_append, List.append_assoc]
    rw [lexGo_sep w 44 rfl, lexGo_ser v false _ hok.1, Option.map_map,
      lexGo_serTail rest (endsWord v) r hok.2, Option.map_map]
    simp [Function.comp_def]
theorem lexGo_serMembers : ∀ (ms : JObj) (w : Bool) (r : Bytes), ms.NumsOk →
    lexGo (.out w false) (serMembers ms ++ r) =
      (lexGo (.out false false) r).map fun p => (serMembers ms ++ p.1, p.2)
  | .nil, w, r, _ => by
    simp only [serMembers, List.cons_append, List.nil_append]
    rw [lexGo_sep w 125 rfl]
  | .cons k v rest, w, r, hok => by
    simp only [JObj.NumsOk] at hok
    simp only [serMembers, List.cons_append, List.append_assoc]
    rw [lexGo_sep w 44 rfl, lexGo_quoted, Option.map_map, lexGo_sep false 58 rfl, Option.map_map,
      lexGo_ser v false _ hok.1, Option.map_map, lexGo_serMembers rest (endsWord v) r hok.2,
      Option.map_map]
    simp [Function.comp_def]
end

/-- A canonical document is its own canonical form. -/
theorem jsonLex_ser (v : JVal) (hv : v.NumsOk) : jsonLex (ser v) = some (ser v) := by
  have h := lexGo_ser v false [] hv
  simp only [List.append_nil, lexGo, Option.map_some] at h
  simp [jsonLex, h]

/-- **The response reader agrees with `parse` on canonical documents**: both read `ser v` as
`v`. -/
theorem readJson_ser (v : JVal) (hv : v.NumsOk) : readJson (ser v) = some v := by
  simp [readJson, jsonLex_ser v hv, parse_ser v hv]

/-- A provider's whitespace and escapes: `{"type": "ping", "t":"\u00E9\/\ud83d\ude00"}` reads as
the canonical `{"type":"ping","t":"é/😀"}`; whitespace inside a token, a lone surrogate and a raw
line feed in a string are refused. -/
private def bs (s : String) : Bytes := s.toUTF8.toList.map (·.toNat)

#guard ((readJson (bs "{\"type\": \"ping\", \"t\":\"\\u00E9\\/\\ud83d\\ude00\"}")).map ser) ==
  some ([123, 34, 116, 121, 112, 101, 34, 58, 34, 112, 105, 110, 103, 34, 44, 34, 116, 34, 58, 34,
    0xC3, 0xA9, 47, 0xF0, 0x9F, 0x98, 0x80, 34, 125])
#guard ((readJson (bs " [ 1 , true ]\n")).map ser) == some (bs "[1,true]")
#guard (readJson (bs "[1 2]")).isNone
#guard (readJson (bs "[tr ue]")).isNone
#guard (readJson (bs "\"\\ud83d\"")).isNone
#guard (readJson (bs "\"a\nb\"")).isNone

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.readJson_ser PanZk.WitnessedCall.lexGo_esc
