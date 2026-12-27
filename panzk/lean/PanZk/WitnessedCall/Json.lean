/-! # `PanZk.WitnessedCall.Json` — a request body assembled from a template, and nothing else

The body of a model call is a JSON document. A *template* is that document with some string
values (or parts of string values) left as numbered holes: the system prompt, the user's
message, an earlier answer carried forward. A body is *assembled from the template* when it is
the canonical serialization of the template with every hole filled by a string.

What makes this safe for arbitrary text is that a filled value is a string, and a string is
written by one escaping function (`esc`, the string rule of RFC 8785 §3.2.2.2): `"`, `\` and
the control bytes become escape sequences, every other byte stays. There is no byte class a
value is confined to. A value may hold quotes, backslashes, newlines, any Unicode; it is the
escaped bytes that go in the body, and an escaped value never ends the string it sits in.

* `strBody_esc`: the string scanner reads `esc s` followed by a closing quote back as exactly
  `s`, and stops at that quote.
* `esc_of_strBody`: the scanner accepts only canonical escapes, so every byte run it reads up
  to a quote is `esc` of what it returns. Together: a hidden run of bytes is a canonically
  escaped string iff `strBody` accepts it, and then the value is determined (`esc_injective`).
* `ser_fill`: serializing a filled template is the template's literal byte chunks with the
  escaped hole values between them (`render`). This is what a circuit checks against the
  decrypted request.
* `parse_ser`: the parser reads the serialization of any value back as that value with nothing
  left over. With `ser_fill`, `parse_render`: whatever strings fill the holes, the body bytes
  parse to the template's document with those strings in its holes: the template's keys, its
  nesting, its numbers, its literals, and no other field.
* `utf8Run_esc`: escaping changes no byte at or above `0x80` and keeps the UTF-8 automaton's
  state, so the body is valid UTF-8 exactly when every filled value is.

Bytes are natural numbers here (`Bytes := List Nat`); `ByteRange` says each is below 256. The
parser (`parse`) is the RFC 8259 grammar without insignificant whitespace and with strings in
canonical escaping only. On a canonical body every RFC 8259 parser returns the same document as
`parse` provided object keys are distinct (`TVal.KeysDistinct`), since the RFC leaves duplicate
keys to the implementation; that agreement is by reading the RFC, not a theorem.
-/

namespace PanZk.WitnessedCall

set_option autoImplicit false

abbrev Bytes := List Nat

private theorem iteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]
private theorem iteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Every element is a byte. -/
def ByteRange (s : Bytes) : Prop := ∀ b ∈ s, b < 256

/-! ## 1. Canonical escaping of a string value -/

/-- Lowercase hexadecimal digit of `n < 16`. -/
def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- Value of a lowercase hexadecimal digit. -/
def hexVal (h : Nat) : Option Nat :=
  if 48 ≤ h ∧ h ≤ 57 then some (h - 48)
  else if 97 ≤ h ∧ h ≤ 102 then some (h - 87)
  else none

theorem hexVal_hexDigit (n : Nat) (hn : n < 16) : hexVal (hexDigit n) = some n := by
  unfold hexDigit hexVal
  by_cases h : n < 10
  · simp only [h, ite_true]
    rw [iteT (by omega)]
    congr 1; omega
  · simp only [h, ite_false]
    rw [iteF (by omega), iteT (by omega)]
    congr 1; omega

/-- A control byte with a two-character escape (`\b \t \n \f \r`). -/
def shortEsc (b : Nat) : Bool := b == 8 || b == 9 || b == 10 || b == 12 || b == 13

/-- RFC 8785 §3.2.2.2: one byte of a string value as it is written inside the quotes. -/
def escByte (b : Nat) : Bytes :=
  if b = 34 then [92, 34]
  else if b = 92 then [92, 92]
  else if b = 8 then [92, 98]
  else if b = 9 then [92, 116]
  else if b = 10 then [92, 110]
  else if b = 12 then [92, 102]
  else if b = 13 then [92, 114]
  else if b < 32 then [92, 117, 48, 48, hexDigit (b / 16), hexDigit (b % 16)]
  else [b]

/-- A string value as it is written inside the quotes. -/
def esc (s : Bytes) : Bytes := s.flatMap escByte

@[simp] theorem esc_nil : esc [] = [] := rfl
@[simp] theorem esc_cons (b : Nat) (s : Bytes) : esc (b :: s) = escByte b ++ esc s := by
  simp [esc, List.flatMap_cons]
@[simp] theorem esc_append (s t : Bytes) : esc (s ++ t) = esc s ++ esc t := by
  simp [esc, List.flatMap_append]

/-- Decode `\u00XY` after the `u`: lowercase hex, a control byte without a short form. -/
def hexEsc : Bytes → Option (Nat × Bytes)
  | a :: b :: h1 :: h2 :: r =>
    if a = 48 ∧ b = 48 then
      match hexVal h1, hexVal h2 with
      | some x, some y =>
        if x * 16 + y < 32 ∧ shortEsc (x * 16 + y) = false then some (x * 16 + y, r) else none
      | _, _ => none
    else none
  | _ => none

/-- Decode the escape `\c ...` whose `c` and following bytes are given: the decoded byte and
what follows the escape. Only the canonical escapes of `escByte` are accepted. -/
def escDecode : Bytes → Option (Nat × Bytes)
  | [] => none
  | c :: r =>
    if c = 34 then some (34, r)
    else if c = 92 then some (92, r)
    else if c = 98 then some (8, r)
    else if c = 116 then some (9, r)
    else if c = 110 then some (10, r)
    else if c = 102 then some (12, r)
    else if c = 114 then some (13, r)
    else if c = 117 then hexEsc r
    else none

theorem hexDigit_of_hexVal {h a : Nat} (hv : hexVal h = some a) : hexDigit a = h ∧ a < 16 := by
  unfold hexVal at hv
  by_cases h1 : 48 ≤ h ∧ h ≤ 57
  · rw [iteT h1] at hv
    cases hv
    unfold hexDigit; rw [iteT (by omega)]; omega
  · rw [iteF h1] at hv
    by_cases h2 : 97 ≤ h ∧ h ≤ 102
    · rw [iteT h2] at hv
      cases hv
      unfold hexDigit; rw [iteF (by omega)]; omega
    · rw [iteF h2] at hv; cases hv

theorem hexEsc_sound {l r' : Bytes} {d : Nat} (h : hexEsc l = some (d, r')) :
    ∃ pre, l = pre ++ r' ∧ escByte d = 92 :: 117 :: pre := by
  match l, h with
  | [], h => simp [hexEsc] at h
  | [_], h => simp [hexEsc] at h
  | [_, _], h => simp [hexEsc] at h
  | [_, _, _], h => simp [hexEsc] at h
  | a :: b :: h1 :: h2 :: r0, h =>
    simp only [hexEsc] at h
    by_cases hab : a = 48 ∧ b = 48
    · rw [iteT hab] at h
      obtain ⟨rfl, rfl⟩ := hab
      cases ha : hexVal h1 with
      | none => simp [ha] at h
      | some x =>
        cases hc : hexVal h2 with
        | none => simp [ha, hc] at h
        | some y =>
          simp only [ha, hc] at h
          obtain ⟨ea, ha16⟩ := hexDigit_of_hexVal ha
          obtain ⟨ec, hc16⟩ := hexDigit_of_hexVal hc
          by_cases hd : x * 16 + y < 32 ∧ shortEsc (x * 16 + y) = false
          · rw [iteT hd] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨[48, 48, h1, h2], rfl, ?_⟩
            obtain ⟨hlt, hs⟩ := hd
            simp only [shortEsc, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
            obtain ⟨⟨⟨⟨h8, h9⟩, h10⟩, h12⟩, h13⟩ := hs
            unfold escByte
            rw [iteF (by omega), iteF (by omega), iteF h8, iteF h9, iteF h10, iteF h12,
              iteF h13, iteT hlt]
            have q1 : (x * 16 + y) / 16 = x := by omega
            have q2 : (x * 16 + y) % 16 = y := by omega
            rw [q1, q2, ea, ec]
          · rw [iteF hd] at h; cases h
    · rw [iteF hab] at h; cases h

theorem escDecode_sound {r : Bytes} {d : Nat} {r' : Bytes} (h : escDecode r = some (d, r')) :
    ∃ pre, r = pre ++ r' ∧ escByte d = 92 :: pre := by
  match r, h with
  | [], h => simp [escDecode] at h
  | c :: r, h =>
    simp only [escDecode] at h
    by_cases c34 : c = 34
    · subst c34; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[34], rfl, by simp [escByte]⟩
    rw [iteF c34] at h
    by_cases c92 : c = 92
    · subst c92; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[92], rfl, by simp [escByte]⟩
    rw [iteF c92] at h
    by_cases c98 : c = 98
    · subst c98; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[98], rfl, by simp [escByte]⟩
    rw [iteF c98] at h
    by_cases c116 : c = 116
    · subst c116; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[116], rfl, by simp [escByte]⟩
    rw [iteF c116] at h
    by_cases c110 : c = 110
    · subst c110; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[110], rfl, by simp [escByte]⟩
    rw [iteF c110] at h
    by_cases c102 : c = 102
    · subst c102; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[102], rfl, by simp [escByte]⟩
    rw [iteF c102] at h
    by_cases c114 : c = 114
    · subst c114; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[114], rfl, by simp [escByte]⟩
    rw [iteF c114] at h
    by_cases c117 : c = 117
    · subst c117
      rw [iteT rfl] at h
      obtain ⟨pre, hr, he⟩ := hexEsc_sound h
      exact ⟨117 :: pre, by simp [hr], he⟩
    rw [iteF c117] at h; cases h

/-- Read a string body up to its closing quote: the decoded value and the bytes after the
quote. Raw control bytes are refused, and a backslash must start a canonical escape. -/
def strBody : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r =>
    if b = 34 then some ([], r)
    else if b = 92 then
      match h : escDecode r with
      | some (d, r') =>
        have : r'.length < r.length + 1 := by
          obtain ⟨pre, hr, _⟩ := escDecode_sound h
          subst hr; simp; omega
        (strBody r').map fun p => (d :: p.1, p.2)
      | none => none
    else if b < 32 then none
    else (strBody r).map fun p => (b :: p.1, p.2)
termination_by l => l.length

theorem escDecode_escByte (b : Nat) (r : Bytes) :
    b = 92 ∨ b = 34 ∨ b < 32 → ∃ c rest, escByte b = 92 :: c :: rest ∧ escDecode (c :: rest ++ r) = some (b, r) := by
  intro hb
  unfold escByte
  by_cases e34 : b = 34
  · subst e34; exact ⟨34, [], by simp, by simp [escDecode]⟩
  by_cases e92 : b = 92
  · subst e92; exact ⟨92, [], by simp, by simp [escDecode]⟩
  have hlt : b < 32 := by omega
  by_cases e8 : b = 8
  · subst e8; exact ⟨98, [], by simp, by simp [escDecode]⟩
  by_cases e9 : b = 9
  · subst e9; exact ⟨116, [], by simp, by simp [escDecode]⟩
  by_cases e10 : b = 10
  · subst e10; exact ⟨110, [], by simp, by simp [escDecode]⟩
  by_cases e12 : b = 12
  · subst e12; exact ⟨102, [], by simp, by simp [escDecode]⟩
  by_cases e13 : b = 13
  · subst e13; exact ⟨114, [], by simp, by simp [escDecode]⟩
  refine ⟨117, [48, 48, hexDigit (b / 16), hexDigit (b % 16)], ?_, ?_⟩
  · simp [e34, e92, e8, e9, e10, e12, e13, hlt]
  · have h1 := hexVal_hexDigit (b / 16) (by omega)
    have h2 := hexVal_hexDigit (b % 16) (by omega)
    have hd : b / 16 * 16 + b % 16 = b := by omega
    have hs : shortEsc b = false := by simp [shortEsc]; omega
    simp (config := { decide := true }) only [List.cons_append, escDecode, hexEsc, h1, h2, hd, hs,
      hlt, and_self, ↓reduceIte, List.nil_append]

/-- **The scanner reads an escaped value back.** For every value `s`, `strBody` reads
`esc s` and a closing quote as exactly `s`, and leaves what follows the quote. -/
theorem strBody_esc (s r : Bytes) : strBody (esc s ++ 34 :: r) = some (s, r) := by
  induction s with
  | nil => simp [strBody]
  | cons b s ih =>
    rw [esc_cons, List.append_assoc]
    by_cases hspec : b = 92 ∨ b = 34 ∨ b < 32
    · obtain ⟨c, rest, he, hd⟩ := escDecode_escByte b (esc s ++ 34 :: r) hspec
      rw [he]
      simp only [List.cons_append] at hd ⊢
      rw [strBody]
      simp only [show (92 : Nat) ≠ 34 by decide, ite_false, ite_true]
      split
      · rename_i d r' hm
        rw [hd] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        rw [ih]; rfl
      · rename_i hm; rw [hd] at hm; cases hm
    · have he : escByte b = [b] := by
        unfold escByte
        rw [iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega),
          iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega)]
      rw [he, List.singleton_append, strBody]
      rw [iteF (by omega), iteF (by omega), iteF (by omega), ih]
      rfl

theorem esc_of_strBody_aux : ∀ (n : Nat) (b : Bytes), b.length ≤ n → ∀ {s r : Bytes},
    strBody b = some (s, r) → b = esc s ++ 34 :: r
  | _, [], _, _, _, h => by simp [strBody] at h
  | 0, _ :: _, hl, _, _, _ => by simp at hl
  | n + 1, x :: rest, hl, s, r, h => by
    rw [strBody] at h
    by_cases h34 : x = 34
    · subst h34; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
    rw [iteF h34] at h
    by_cases h92 : x = 92
    · subst h92
      rw [iteT rfl] at h
      split at h
      · rename_i d r' hd
        cases hs : strBody r' with
        | none => rw [hs] at h; cases h
        | some p =>
          rw [hs] at h
          simp only [Option.map_some, Option.some.injEq] at h
          obtain ⟨pre, hr, he⟩ := escDecode_sound hd
          have hlen : r'.length ≤ n := by subst hr; simp at hl; omega
          have := esc_of_strBody_aux n r' hlen hs
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hr, this, esc_cons, he]; simp
      · cases h
    rw [iteF h92] at h
    by_cases hlt : x < 32
    · rw [iteT hlt] at h; cases h
    rw [iteF hlt] at h
    cases hs : strBody rest with
    | none => rw [hs] at h; cases h
    | some p =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have := esc_of_strBody_aux n rest (by simp at hl; omega) hs
      have he : escByte x = [x] := by
        unfold escByte
        rw [iteF h34, iteF h92, iteF (by omega), iteF (by omega), iteF (by omega),
          iteF (by omega), iteF (by omega), iteF hlt]
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [this, esc_cons, he]; rfl

/-- **The scanner accepts only canonical escapes.** Whatever bytes `strBody` reads up to a
closing quote are `esc` of the value it returns. -/
theorem esc_of_strBody (b : Bytes) {s r : Bytes} (h : strBody b = some (s, r)) :
    b = esc s ++ 34 :: r :=
  esc_of_strBody_aux b.length b (Nat.le_refl _) h

/-- Escaping is injective: an escaped run determines the value. -/
theorem esc_injective {s t : Bytes} (h : esc s = esc t) : s = t := by
  have hs := strBody_esc s []
  rw [h, strBody_esc t []] at hs
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hs
  exact hs.symm

/-! ## 2. UTF-8 well-formedness is unchanged by escaping -/

/-- RFC 3629 §4 as an automaton. State 0: at a character boundary; 1, 2, 3: that many
continuation bytes still due; 4: after `E0` (next `A0..BF`); 5: after `ED` (next `80..9F`);
6: after `F0` (next `90..BF`); 7: after `F4` (next `80..8F`); 8: refused (absorbing). -/
def utf8Step (st b : Nat) : Nat :=
  match st with
  | 0 =>
    if b < 128 then 0
    else if 194 ≤ b ∧ b ≤ 223 then 1
    else if b = 224 then 4
    else if (225 ≤ b ∧ b ≤ 236) ∨ b = 238 ∨ b = 239 then 2
    else if b = 237 then 5
    else if b = 240 then 6
    else if 241 ≤ b ∧ b ≤ 243 then 3
    else if b = 244 then 7
    else 8
  | 1 => if 128 ≤ b ∧ b ≤ 191 then 0 else 8
  | 2 => if 128 ≤ b ∧ b ≤ 191 then 1 else 8
  | 3 => if 128 ≤ b ∧ b ≤ 191 then 2 else 8
  | 4 => if 160 ≤ b ∧ b ≤ 191 then 1 else 8
  | 5 => if 128 ≤ b ∧ b ≤ 159 then 1 else 8
  | 6 => if 144 ≤ b ∧ b ≤ 191 then 2 else 8
  | 7 => if 128 ≤ b ∧ b ≤ 143 then 2 else 8
  | _ => 8

def utf8Run (st : Nat) (s : Bytes) : Nat := s.foldl utf8Step st

/-- Valid UTF-8: the automaton ends at a character boundary. -/
def Utf8 (s : Bytes) : Prop := utf8Run 0 s = 0

instance (s : Bytes) : Decidable (Utf8 s) := inferInstanceAs (Decidable (_ = _))

theorem utf8Step_ascii (st b : Nat) (hb : b < 128) : utf8Step st b = if st = 0 then 0 else 8 := by
  unfold utf8Step
  split <;> simp_all <;> omega

theorem utf8Run_ascii (st : Nat) (s : Bytes) (hs : ∀ b ∈ s, b < 128) (hne : s ≠ []) :
    utf8Run st s = if st = 0 then 0 else 8 := by
  induction s generalizing st with
  | nil => exact absurd rfl hne
  | cons b s ih =>
    simp only [utf8Run, List.foldl_cons] at ih ⊢
    rw [utf8Step_ascii st b (hs b (by simp))]
    cases s with
    | nil => rfl
    | cons c s' =>
      rw [ih _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (by simp)]
      split <;> simp

theorem hexDigit_lt (n : Nat) (h : n < 16) : hexDigit n < 128 := by
  unfold hexDigit; split <;> omega

theorem escByte_ascii (b : Nat) (hb : b < 128) : ∀ x ∈ escByte b, x < 128 := by
  have h1 := hexDigit_lt (b % 16) (Nat.mod_lt _ (by decide))
  have h2 : b < 32 → hexDigit (b / 16) < 128 := fun h => hexDigit_lt _ (by omega)
  intro x hx
  unfold escByte at hx
  repeat' (split at hx)
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals omega

theorem escByte_ne_nil (b : Nat) : escByte b ≠ [] := by
  unfold escByte; repeat' split
  all_goals simp

theorem utf8Run_escByte (st b : Nat) : utf8Run st (escByte b) = utf8Step st b := by
  by_cases hspec : b = 92 ∨ b = 34 ∨ b < 32
  · have hb : b < 128 := by omega
    rw [utf8Step_ascii st b hb]
    exact utf8Run_ascii _ _ (escByte_ascii b hb) (escByte_ne_nil b)
  · have he : escByte b = [b] := by
      unfold escByte
      rw [iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega),
        iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega)]
    rw [he]; rfl

/-- Escaping keeps the UTF-8 automaton's state, from every state. -/
theorem utf8Run_esc (st : Nat) (s : Bytes) : utf8Run st (esc s) = utf8Run st s := by
  induction s generalizing st with
  | nil => rfl
  | cons b s ih =>
    rw [esc_cons]
    simp only [utf8Run, List.foldl_append, List.foldl_cons] at ih ⊢
    have := utf8Run_escByte st b
    simp only [utf8Run] at this
    rw [this, ih]

theorem utf8_esc_iff (s : Bytes) : Utf8 (esc s) ↔ Utf8 s := by
  unfold Utf8; rw [utf8Run_esc]

/-! ## 3. JSON documents, their canonical serialization and the parser -/

mutual
/-- A JSON value. Numbers keep their lexeme; strings are byte strings; object members keep
their order. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (lexeme : Bytes)
  | str (s : Bytes)
  | arr (xs : JList)
  | obj (ms : JObj)
inductive JList where
  | nil
  | cons (v : JVal) (rest : JList)
inductive JObj where
  | nil
  | cons (key : Bytes) (v : JVal) (rest : JObj)
end

/-- Bytes a number lexeme is made of. -/
def isNumByte (b : Nat) : Bool := (48 ≤ b && b ≤ 57) || b == 45 || b == 43 || b == 46 || b == 101 || b == 69

/-- RFC 8259 §6 number grammar as an automaton: 0 start, 1 after `-`, 2 after a leading `0`,
3 integer digits, 4 after `.`, 5 fraction digits, 6 after `e`, 7 after the exponent sign,
8 exponent digits, 9 refused. Accepting: 2, 3, 5, 8. -/
def numStep (st b : Nat) : Nat :=
  let digit := 48 ≤ b ∧ b ≤ 57
  match st with
  | 0 => if b = 45 then 1 else if b = 48 then 2 else if digit then 3 else 9
  | 1 => if b = 48 then 2 else if digit then 3 else 9
  | 2 => if b = 46 then 4 else if b = 101 ∨ b = 69 then 6 else 9
  | 3 => if digit then 3 else if b = 46 then 4 else if b = 101 ∨ b = 69 then 6 else 9
  | 4 => if digit then 5 else 9
  | 5 => if digit then 5 else if b = 101 ∨ b = 69 then 6 else 9
  | 6 => if b = 43 ∨ b = 45 then 7 else if digit then 8 else 9
  | 7 => if digit then 8 else 9
  | 8 => if digit then 8 else 9
  | _ => 9

/-- A number lexeme of RFC 8259 §6. -/
def numLexOk (l : Bytes) : Bool :=
  l.all isNumByte && (let st := l.foldl numStep 0; st == 2 || st == 3 || st == 5 || st == 8)

theorem numLexOk_ne_nil {l : Bytes} (h : numLexOk l = true) : l ≠ [] := by
  rintro rfl; simp [numLexOk] at h

theorem numLexOk_head {b : Nat} {l : Bytes} (h : numLexOk (b :: l) = true) :
    b = 45 ∨ (48 ≤ b ∧ b ≤ 57) := by
  unfold numLexOk at h
  simp only [Bool.and_eq_true, List.all_cons, List.foldl_cons] at h
  obtain ⟨_, hst⟩ := h
  by_cases hb : b = 45 ∨ (48 ≤ b ∧ b ≤ 57)
  · exact hb
  exfalso
  have h9 : numStep 0 b = 9 := by
    simp only [numStep]
    rw [iteF (by omega), iteF (by omega), iteF (by omega)]
  rw [h9] at hst
  have : ∀ (l : Bytes), l.foldl numStep 9 = 9 := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.foldl_cons]; exact ih
  rw [this] at hst
  simp at hst

/-- Split off the longest prefix of number bytes. -/
def takeNum : Bytes → Bytes × Bytes
  | [] => ([], [])
  | b :: r => if isNumByte b then let p := takeNum r; (b :: p.1, p.2) else ([], b :: r)

/-- What may follow a number in a document: nothing, or a byte that cannot extend it. -/
def NumStop (r : Bytes) : Prop := ∀ b r', r = b :: r' → isNumByte b = false

/-- Executable check for `NumStop`. -/
def checkNumStop : Bytes → Bool
  | [] => true
  | b :: _ => !isNumByte b

theorem checkNumStop_ok {r : Bytes} (h : checkNumStop r = true) : NumStop r := by
  intro b r' heq
  subst heq
  simp only [checkNumStop, Bool.not_eq_true'] at h
  exact h

theorem takeNum_append (l r : Bytes) (hl : l.all isNumByte = true) (hr : NumStop r) :
    takeNum (l ++ r) = (l, r) := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r' => simp [takeNum, hr b r' rfl]
  | cons b l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp [takeNum, hl.1, ih hl.2]

theorem takeNum_append_of_check (l r : Bytes) (hl : l.all isNumByte = true) (hr : checkNumStop r = true) :
    takeNum (l ++ r) = (l, r) :=
  takeNum_append l r hl (checkNumStop_ok hr)

mutual
/-- Canonical serialization (RFC 8785 for the strings and the layout; numbers as written). -/
def ser : JVal → Bytes
  | .null => [110, 117, 108, 108]
  | .bool true => [116, 114, 117, 101]
  | .bool false => [102, 97, 108, 115, 101]
  | .num l => l
  | .str s => 34 :: esc s ++ [34]
  | .arr .nil => [91, 93]
  | .arr (.cons v rest) => 91 :: ser v ++ serTail rest
  | .obj .nil => [123, 125]
  | .obj (.cons k v rest) => 123 :: 34 :: esc k ++ 34 :: 58 :: ser v ++ serMembers rest
/-- The rest of an array after its first element, through `]`. -/
def serTail : JList → Bytes
  | .nil => [93]
  | .cons v rest => 44 :: ser v ++ serTail rest
/-- The rest of an object after its first member, through `}`. -/
def serMembers : JObj → Bytes
  | .nil => [125]
  | .cons k v rest => 44 :: 34 :: esc k ++ 34 :: 58 :: ser v ++ serMembers rest
end

mutual
/-- Parse one value; `n` is fuel. -/
def pVal : Nat → Bytes → Option (JVal × Bytes)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, b :: r =>
    if b = 34 then (strBody r).map fun p => (.str p.1, p.2)
    else if b = 91 then
      match r with
      | 93 :: r' => some (.arr .nil, r')
      | _ =>
        match pVal n r with
        | some (v, r1) => (pTail n r1).map fun p => (.arr (.cons v p.1), p.2)
        | none => none
    else if b = 123 then
      match r with
      | 125 :: r' => some (.obj .nil, r')
      | 34 :: r' =>
        match strBody r' with
        | some (k, 58 :: r1) =>
          match pVal n r1 with
          | some (v, r2) => (pMembers n r2).map fun p => (.obj (.cons k v p.1), p.2)
          | none => none
        | _ => none
      | _ => none
    else if b = 110 then
      match r with
      | 117 :: 108 :: 108 :: r' => some (.null, r')
      | _ => none
    else if b = 116 then
      match r with
      | 114 :: 117 :: 101 :: r' => some (.bool true, r')
      | _ => none
    else if b = 102 then
      match r with
      | 97 :: 108 :: 115 :: 101 :: r' => some (.bool false, r')
      | _ => none
    else
      let p := takeNum (b :: r)
      if numLexOk p.1 then some (.num p.1, p.2) else none
/-- Parse the rest of an array after an element. -/
def pTail : Nat → Bytes → Option (JList × Bytes)
  | 0, _ => none
  | _ + 1, 93 :: r => some (.nil, r)
  | n + 1, 44 :: r =>
    match pVal n r with
    | some (v, r1) => (pTail n r1).map fun p => (.cons v p.1, p.2)
    | none => none
  | _ + 1, _ => none
/-- Parse the rest of an object after a member. -/
def pMembers : Nat → Bytes → Option (JObj × Bytes)
  | 0, _ => none
  | _ + 1, 125 :: r => some (.nil, r)
  | n + 1, 44 :: 34 :: r =>
    match strBody r with
    | some (k, 58 :: r1) =>
      match pVal n r1 with
      | some (v, r2) => (pMembers n r2).map fun p => (.cons k v p.1, p.2)
      | none => none
    | _ => none
  | _ + 1, _ => none
end

/-- Parse a whole document: one value and nothing after it. -/
def parse (b : Bytes) : Option JVal :=
  match pVal (2 * b.length + 1) b with
  | some (v, []) => some v
  | _ => none

mutual
/-- Every number in the value is an RFC 8259 lexeme. -/
def JVal.NumsOk : JVal → Prop
  | .num l => numLexOk l = true
  | .arr xs => xs.NumsOk
  | .obj ms => ms.NumsOk
  | _ => True
def JList.NumsOk : JList → Prop
  | .nil => True
  | .cons v rest => v.NumsOk ∧ rest.NumsOk
def JObj.NumsOk : JObj → Prop
  | .nil => True
  | .cons _ v rest => v.NumsOk ∧ rest.NumsOk
end

mutual
/-- Executable RFC 8259 number check on JSON values, arrays, and objects. -/
def checkJValNumsOk : JVal → Bool
  | .num l => numLexOk l
  | .arr xs => checkJListNumsOk xs
  | .obj ms => checkJObjNumsOk ms
  | _ => true
def checkJListNumsOk : JList → Bool
  | .nil => true
  | .cons v rest => checkJValNumsOk v && checkJListNumsOk rest
def checkJObjNumsOk : JObj → Bool
  | .nil => true
  | .cons _ v rest => checkJValNumsOk v && checkJObjNumsOk rest
end

mutual
theorem checkJValNumsOk_ok : ∀ (v : JVal), checkJValNumsOk v = true → v.NumsOk
  | .null, _ => trivial
  | .bool _, _ => trivial
  | .num _, h => h
  | .str _, _ => trivial
  | .arr xs, h => checkJListNumsOk_ok xs h
  | .obj ms, h => checkJObjNumsOk_ok ms h
theorem checkJListNumsOk_ok : ∀ (xs : JList), checkJListNumsOk xs = true → xs.NumsOk
  | .nil, _ => trivial
  | .cons v rest, h => by
    simp only [checkJListNumsOk, Bool.and_eq_true] at h
    exact ⟨checkJValNumsOk_ok v h.1, checkJListNumsOk_ok rest h.2⟩
theorem checkJObjNumsOk_ok : ∀ (ms : JObj), checkJObjNumsOk ms = true → ms.NumsOk
  | .nil, _ => trivial
  | .cons _ v rest, h => by
    simp only [checkJObjNumsOk, Bool.and_eq_true] at h
    exact ⟨checkJValNumsOk_ok v h.1, checkJObjNumsOk_ok rest h.2⟩
end

mutual
/-- Structural boolean equality on `JVal`, `JList`, and `JObj`. -/
def jvalEqb : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .arr a, .arr b => jlistEqb a b
  | .obj a, .obj b => jobjEqb a b
  | _, _ => false
def jlistEqb : JList → JList → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => jvalEqb a b && jlistEqb as bs
  | _, _ => false
def jobjEqb : JObj → JObj → Bool
  | .nil, .nil => true
  | .cons k1 v1 r1, .cons k2 v2 r2 => decide (k1 = k2) && jvalEqb v1 v2 && jobjEqb r1 r2
  | _, _ => false
end

mutual
theorem jvalEqb_eq : ∀ {a b : JVal}, jvalEqb a b = true → a = b
  | .null, .null, _ => rfl
  | .bool a, .bool b, h => by cases a <;> cases b <;> simp [jvalEqb] at h ⊢
  | .num a, .num b, h => by simp only [jvalEqb, decide_eq_true_eq] at h; rw [h]
  | .str a, .str b, h => by simp only [jvalEqb, decide_eq_true_eq] at h; rw [h]
  | .arr a, .arr b, h => congrArg JVal.arr (jlistEqb_eq h)
  | .obj a, .obj b, h => congrArg JVal.obj (jobjEqb_eq h)
  | .null, .bool _, h | .null, .num _, h | .null, .str _, h | .null, .arr _, h | .null, .obj _, h
  | .bool _, .null, h | .bool _, .num _, h | .bool _, .str _, h | .bool _, .arr _, h | .bool _, .obj _, h
  | .num _, .null, h | .num _, .bool _, h | .num _, .str _, h | .num _, .arr _, h | .num _, .obj _, h
  | .str _, .null, h | .str _, .bool _, h | .str _, .num _, h | .str _, .arr _, h | .str _, .obj _, h
  | .arr _, .null, h | .arr _, .bool _, h | .arr _, .num _, h | .arr _, .str _, h | .arr _, .obj _, h
  | .obj _, .null, h | .obj _, .bool _, h | .obj _, .num _, h | .obj _, .str _, h | .obj _, .arr _, h => by
    simp [jvalEqb] at h
theorem jlistEqb_eq : ∀ {a b : JList}, jlistEqb a b = true → a = b
  | .nil, .nil, _ => rfl
  | .cons a as, .cons b bs, h => by
    simp only [jlistEqb, Bool.and_eq_true] at h
    rw [jvalEqb_eq h.1, jlistEqb_eq h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [jlistEqb] at h
theorem jobjEqb_eq : ∀ {a b : JObj}, jobjEqb a b = true → a = b
  | .nil, .nil, _ => rfl
  | .cons k1 v1 r1, .cons k2 v2 r2, h => by
    simp only [jobjEqb, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, jvalEqb_eq h.1.2, jobjEqb_eq h.2]
  | .nil, .cons _ _ _, h | .cons _ _ _, .nil, h => by simp [jobjEqb] at h
end

mutual
/-- Fuel the parser needs for a value. -/
def JVal.sz : JVal → Nat
  | .arr xs => xs.sz + 1
  | .obj ms => ms.sz + 1
  | _ => 1
def JList.sz : JList → Nat
  | .nil => 1
  | .cons v rest => v.sz + rest.sz + 1
def JObj.sz : JObj → Nat
  | .nil => 1
  | .cons _ v rest => v.sz + rest.sz + 1
end

theorem strBody_esc' (s r : Bytes) : strBody (esc s ++ [34] ++ r) = some (s, r) := by
  rw [List.append_assoc, List.singleton_append]; exact strBody_esc s r

/-- A serialized value starts with a byte that opens a value: never `]`, `}` or `,`. -/
theorem ser_head (v : JVal) (hv : v.NumsOk) :
    ∃ c t, ser v = c :: t ∧ (c = 110 ∨ c = 116 ∨ c = 102 ∨ c = 34 ∨ c = 91 ∨ c = 123 ∨
      c = 45 ∨ (48 ≤ c ∧ c ≤ 57)) := by
  match v with
  | .null => exact ⟨_, _, rfl, by omega⟩
  | .bool true => exact ⟨_, _, rfl, by omega⟩
  | .bool false => exact ⟨_, _, rfl, by omega⟩
  | .str _ => exact ⟨_, _, rfl, by omega⟩
  | .arr .nil => exact ⟨_, _, rfl, by omega⟩
  | .arr (.cons _ _) => exact ⟨_, _, rfl, by omega⟩
  | .obj .nil => exact ⟨_, _, rfl, by omega⟩
  | .obj (.cons _ _ _) => exact ⟨_, _, rfl, by omega⟩
  | .num [] => simp [JVal.NumsOk, numLexOk] at hv
  | .num (c :: t) =>
    have := numLexOk_head (show numLexOk (c :: t) = true from hv)
    exact ⟨c, t, rfl, by omega⟩

mutual
theorem pVal_ser : ∀ (v : JVal) (n : Nat) (r : Bytes), v.NumsOk → v.sz ≤ n → NumStop r →
    pVal n (ser v ++ r) = some (v, r)
  | .null, n + 1, r, _, _, _ => by simp [ser, pVal]
  | .bool true, n + 1, r, _, _, _ => by simp [ser, pVal]
  | .bool false, n + 1, r, _, _, _ => by simp [ser, pVal]
  | .num l, n + 1, r, hok, _, hr => by
    simp only [JVal.NumsOk] at hok
    obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
      cases l with
      | nil => exact absurd rfl (numLexOk_ne_nil hok)
      | cons b l' => exact ⟨b, l', rfl⟩
    have hb := numLexOk_head hok
    simp only [ser, List.cons_append, pVal]
    rw [iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega),
      iteF (by omega), iteF (by omega)]
    have hall : (b :: l').all isNumByte = true := by
      unfold numLexOk at hok; simp only [Bool.and_eq_true] at hok; exact hok.1
    have ht := takeNum_append (b :: l') r hall hr
    simp only [List.cons_append] at ht
    simp [ht, hok]
  | .str s, n + 1, r, _, _, _ => by
    simp only [ser, List.cons_append, pVal, ite_true]
    rw [strBody_esc']; rfl
  | .arr .nil, n + 1, r, _, _, _ => by simp [ser, pVal]
  | .arr (.cons v rest), n + 1, r, hok, hsz, hr => by
    simp only [JVal.NumsOk, JList.NumsOk] at hok
    simp only [JVal.sz, JList.sz] at hsz
    simp (config := { decide := true }) only [ser, List.cons_append, List.append_assoc, pVal, ↓reduceIte]
    have hstop : NumStop (serTail rest ++ r) := by
      intro b r' h; cases rest <;> simp [serTail] at h <;> rw [← h.1] <;> rfl
    have hv := pVal_ser v n (serTail rest ++ r) hok.1 (by omega) hstop
    obtain ⟨c, t, hct, hc⟩ := ser_head v hok.1
    rw [hct] at hv ⊢
    simp only [List.cons_append] at hv ⊢
    have hc93 : c ≠ 93 := by omega
    split
    · rename_i r'' heq; simp at heq; exact absurd heq.1 hc93
    · rw [hv]
      simp only
      rw [pTail_serTail rest n r hok.2 (by omega) hr]; rfl
  | .obj .nil, n + 1, r, _, _, _ => by simp [ser, pVal]
  | .obj (.cons k v rest), n + 1, r, hok, hsz, hr => by
    simp only [JVal.NumsOk, JObj.NumsOk] at hok
    simp only [JVal.sz, JObj.sz] at hsz
    simp (config := { decide := true }) only [ser, List.cons_append, List.append_assoc, pVal, ↓reduceIte]
    rw [strBody_esc]
    simp only
    have hstop : NumStop (serMembers rest ++ r) := by
      intro b r' h; cases rest <;> simp [serMembers] at h <;> rw [← h.1] <;> rfl
    rw [pVal_ser v n (serMembers rest ++ r) hok.1 (by omega) hstop]
    simp only
    rw [pMembers_serMembers rest n r hok.2 (by omega) hr]; rfl
  | .null, 0, _, _, h, _ => by simp [JVal.sz] at h
  | .bool _, 0, _, _, h, _ => by simp [JVal.sz] at h
  | .num _, 0, _, _, h, _ => by simp [JVal.sz] at h
  | .str _, 0, _, _, h, _ => by simp [JVal.sz] at h
  | .arr _, 0, _, _, h, _ => by simp [JVal.sz] at h
  | .obj _, 0, _, _, h, _ => by simp [JVal.sz] at h
theorem pTail_serTail : ∀ (xs : JList) (n : Nat) (r : Bytes), xs.NumsOk → xs.sz ≤ n → NumStop r →
    pTail n (serTail xs ++ r) = some (xs, r)
  | .nil, n + 1, r, _, _, _ => by simp [serTail, pTail]
  | .cons v rest, n + 1, r, hok, hsz, hr => by
    simp only [JList.NumsOk] at hok
    simp only [JList.sz] at hsz
    simp only [serTail, List.cons_append, List.append_assoc, pTail]
    have hstop : NumStop (serTail rest ++ r) := by
      intro b r' h; cases rest <;> simp [serTail] at h <;> rw [← h.1] <;> rfl
    rw [pVal_ser v n (serTail rest ++ r) hok.1 (by omega) hstop]
    simp only
    rw [pTail_serTail rest n r hok.2 (by omega) hr]; rfl
  | .nil, 0, _, _, h, _ => by simp [JList.sz] at h
  | .cons _ _, 0, _, _, h, _ => by simp [JList.sz] at h
theorem pMembers_serMembers : ∀ (ms : JObj) (n : Nat) (r : Bytes), ms.NumsOk → ms.sz ≤ n → NumStop r →
    pMembers n (serMembers ms ++ r) = some (ms, r)
  | .nil, n + 1, r, _, _, _ => by simp [serMembers, pMembers]
  | .cons k v rest, n + 1, r, hok, hsz, hr => by
    simp only [JObj.NumsOk] at hok
    simp only [JObj.sz] at hsz
    simp only [serMembers, List.cons_append, List.append_assoc, pMembers]
    rw [strBody_esc]
    simp only
    have hstop : NumStop (serMembers rest ++ r) := by
      intro b r' h; cases rest <;> simp [serMembers] at h <;> rw [← h.1] <;> rfl
    rw [pVal_ser v n (serMembers rest ++ r) hok.1 (by omega) hstop]
    simp only
    rw [pMembers_serMembers rest n r hok.2 (by omega) hr]; rfl
  | .nil, 0, _, _, h, _ => by simp [JObj.sz] at h
  | .cons _ _ _, 0, _, _, h, _ => by simp [JObj.sz] at h
end

mutual
theorem sz_le_ser : ∀ (v : JVal), v.NumsOk → v.sz ≤ 2 * (ser v).length
  | .null, _ => by simp [JVal.sz, ser]
  | .bool true, _ => by simp [JVal.sz, ser]
  | .bool false, _ => by simp [JVal.sz, ser]
  | .num l, h => by
    simp only [JVal.NumsOk] at h
    have := numLexOk_ne_nil h
    cases l with
    | nil => exact absurd rfl this
    | cons _ _ => simp [JVal.sz, ser]; omega
  | .str s, _ => by simp [JVal.sz, ser]; omega
  | .arr .nil, _ => by simp [JVal.sz, JList.sz, ser]
  | .arr (.cons v rest), h => by
    simp only [JVal.NumsOk, JList.NumsOk] at h
    have h1 := sz_le_ser v h.1
    have h2 := sz_le_serTail rest h.2
    simp only [JVal.sz, JList.sz, ser, List.length_cons, List.length_append]
    omega
  | .obj .nil, _ => by simp [JVal.sz, JObj.sz, ser]
  | .obj (.cons k v rest), h => by
    simp only [JVal.NumsOk, JObj.NumsOk] at h
    have h1 := sz_le_ser v h.1
    have h2 := sz_le_serMembers rest h.2
    simp only [JVal.sz, JObj.sz, ser, List.length_cons, List.length_append]
    omega
theorem sz_le_serTail : ∀ (xs : JList), xs.NumsOk → xs.sz ≤ 2 * (serTail xs).length
  | .nil, _ => by simp [JList.sz, serTail]
  | .cons v rest, h => by
    simp only [JList.NumsOk] at h
    have h1 := sz_le_ser v h.1
    have h2 := sz_le_serTail rest h.2
    simp only [JList.sz, serTail, List.length_cons, List.length_append]
    omega
theorem sz_le_serMembers : ∀ (ms : JObj), ms.NumsOk → ms.sz ≤ 2 * (serMembers ms).length
  | .nil, _ => by simp [JObj.sz, serMembers]
  | .cons k v rest, h => by
    simp only [JObj.NumsOk] at h
    have h1 := sz_le_ser v h.1
    have h2 := sz_le_serMembers rest h.2
    simp only [JObj.sz, serMembers, List.length_cons, List.length_append]
    omega
end

/-- **The parser reads the serialization back.** For every value whose numbers are lexemes,
`parse (ser v) = some v`. -/
theorem parse_ser (v : JVal) (hv : v.NumsOk) : parse (ser v) = some v := by
  have h := pVal_ser v (2 * (ser v).length + 1) [] hv (by have := sz_le_ser v hv; omega)
    (by intro b r' h; cases h)
  rw [List.append_nil] at h
  simp [parse, h]

/-! ## 4. Templates -/

/-- A piece of a template string: literal bytes, or hole `i`. -/
inductive Piece where
  | lit (s : Bytes)
  | hole (i : Nat)
  deriving DecidableEq, Repr

mutual
/-- A JSON document with holes inside string values. Keys are literal. -/
inductive TVal where
  | null
  | bool (b : Bool)
  | num (lexeme : Bytes)
  | str (ps : List Piece)
  | arr (xs : TList)
  | obj (ms : TObj)
inductive TList where
  | nil
  | cons (v : TVal) (rest : TList)
inductive TObj where
  | nil
  | cons (key : Bytes) (v : TVal) (rest : TObj)
end

/-- A template string with its holes filled. -/
def fillStr (σ : Nat → Bytes) : List Piece → Bytes
  | [] => []
  | .lit s :: ps => s ++ fillStr σ ps
  | .hole i :: ps => σ i ++ fillStr σ ps

mutual
/-- The document a template becomes when hole `i` holds the string `σ i`. -/
def TVal.fill (σ : Nat → Bytes) : TVal → JVal
  | .null => .null
  | .bool b => .bool b
  | .num l => .num l
  | .str ps => .str (fillStr σ ps)
  | .arr xs => .arr (xs.fill σ)
  | .obj ms => .obj (ms.fill σ)
def TList.fill (σ : Nat → Bytes) : TList → JList
  | .nil => .nil
  | .cons v rest => .cons (v.fill σ) (rest.fill σ)
def TObj.fill (σ : Nat → Bytes) : TObj → JObj
  | .nil => .nil
  | .cons k v rest => .cons k (v.fill σ) (rest.fill σ)
end

/-- A template string's pieces as they are written: literals escaped, holes kept. -/
def escPieces : List Piece → List Piece
  | [] => []
  | .lit s :: ps => .lit (esc s) :: escPieces ps
  | .hole i :: ps => .hole i :: escPieces ps

mutual
/-- **The skeleton**: the bytes of the serialized template, in order, as literal chunks with the
holes between them. A verifier computes it from the template alone. -/
def TVal.skel : TVal → List Piece
  | .null => [.lit [110, 117, 108, 108]]
  | .bool true => [.lit [116, 114, 117, 101]]
  | .bool false => [.lit [102, 97, 108, 115, 101]]
  | .num l => [.lit l]
  | .str ps => .lit [34] :: escPieces ps ++ [.lit [34]]
  | .arr .nil => [.lit [91, 93]]
  | .arr (.cons v rest) => .lit [91] :: v.skel ++ rest.skelTail
  | .obj .nil => [.lit [123, 125]]
  | .obj (.cons k v rest) => .lit (123 :: 34 :: esc k ++ [34, 58]) :: v.skel ++ rest.skelMembers
def TList.skelTail : TList → List Piece
  | .nil => [.lit [93]]
  | .cons v rest => .lit [44] :: v.skel ++ rest.skelTail
def TObj.skelMembers : TObj → List Piece
  | .nil => [.lit [125]]
  | .cons k v rest => .lit (44 :: 34 :: esc k ++ [34, 58]) :: v.skel ++ rest.skelMembers
end

/-- The skeleton with hole `i` written as `esc (σ i)`: the body bytes. -/
def render (σ : Nat → Bytes) (ps : List Piece) : Bytes :=
  ps.flatMap fun
    | .lit s => s
    | .hole i => esc (σ i)

theorem render_nil (σ : Nat → Bytes) : render σ [] = [] := rfl
theorem render_cons (σ : Nat → Bytes) (p : Piece) (ps : List Piece) :
    render σ (p :: ps) = render σ [p] ++ render σ ps := by
  simp [render, List.flatMap_cons]
@[simp] theorem render_cons_lit (σ : Nat → Bytes) (s : Bytes) (ps : List Piece) :
    render σ (.lit s :: ps) = s ++ render σ ps := by
  simp [render, List.flatMap_cons]
@[simp] theorem render_cons_hole (σ : Nat → Bytes) (i : Nat) (ps : List Piece) :
    render σ (.hole i :: ps) = esc (σ i) ++ render σ ps := by
  simp [render, List.flatMap_cons]
theorem render_append (σ : Nat → Bytes) (ps qs : List Piece) :
    render σ (ps ++ qs) = render σ ps ++ render σ qs := by
  simp [render, List.flatMap_append]

theorem render_escPieces (σ : Nat → Bytes) (ps : List Piece) :
    render σ (escPieces ps) = esc (fillStr σ ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [escPieces, fillStr, render_cons_lit, render_cons_hole, ih, esc_append]

mutual
/-- **Serializing a filled template is rendering its skeleton.** -/
theorem ser_fill (σ : Nat → Bytes) : ∀ (t : TVal), ser (t.fill σ) = render σ t.skel
  | .null => rfl
  | .bool true => rfl
  | .bool false => rfl
  | .num l => by simp [TVal.fill, TVal.skel, ser, render]
  | .str ps => by
    simp [TVal.fill, TVal.skel, ser, render_append, render_escPieces, render_nil]
  | .arr .nil => by simp [TVal.fill, TList.fill, TVal.skel, ser, render_nil]
  | .arr (.cons v rest) => by
    simp [TVal.fill, TList.fill, TVal.skel, ser, render_append, ser_fill σ v, serTail_fill σ rest]
  | .obj .nil => by simp [TVal.fill, TObj.fill, TVal.skel, ser, render_nil]
  | .obj (.cons k v rest) => by
    simp [TVal.fill, TObj.fill, TVal.skel, ser, render_append, ser_fill σ v, serMembers_fill σ rest]
theorem serTail_fill (σ : Nat → Bytes) : ∀ (xs : TList), serTail (xs.fill σ) = render σ xs.skelTail
  | .nil => by simp [TList.fill, TList.skelTail, serTail, render_nil]
  | .cons v rest => by
    simp [TList.fill, TList.skelTail, serTail, render_append, ser_fill σ v, serTail_fill σ rest]
theorem serMembers_fill (σ : Nat → Bytes) : ∀ (ms : TObj), serMembers (ms.fill σ) = render σ ms.skelMembers
  | .nil => by simp [TObj.fill, TObj.skelMembers, serMembers, render_nil]
  | .cons k v rest => by
    simp [TObj.fill, TObj.skelMembers, serMembers, render_append, ser_fill σ v, serMembers_fill σ rest]
end

mutual
/-- Every number in the template is an RFC 8259 lexeme. -/
def TVal.NumsOk : TVal → Prop
  | .num l => numLexOk l = true
  | .arr xs => xs.NumsOk
  | .obj ms => ms.NumsOk
  | _ => True
def TList.NumsOk : TList → Prop
  | .nil => True
  | .cons v rest => v.NumsOk ∧ rest.NumsOk
def TObj.NumsOk : TObj → Prop
  | .nil => True
  | .cons _ v rest => v.NumsOk ∧ rest.NumsOk
end

mutual
theorem fill_numsOk (σ : Nat → Bytes) : ∀ (t : TVal), t.NumsOk → (t.fill σ).NumsOk
  | .null, _ => trivial
  | .bool _, _ => trivial
  | .num _, h => h
  | .str _, _ => trivial
  | .arr xs, h => fillL_numsOk σ xs h
  | .obj ms, h => fillO_numsOk σ ms h
theorem fillL_numsOk (σ : Nat → Bytes) : ∀ (xs : TList), xs.NumsOk → (xs.fill σ).NumsOk
  | .nil, _ => trivial
  | .cons v rest, h => ⟨fill_numsOk σ v h.1, fillL_numsOk σ rest h.2⟩
theorem fillO_numsOk (σ : Nat → Bytes) : ∀ (ms : TObj), ms.NumsOk → (ms.fill σ).NumsOk
  | .nil, _ => trivial
  | .cons _ v rest, h => ⟨fill_numsOk σ v h.1, fillO_numsOk σ rest h.2⟩
end

/-- **Confinement.** For every template whose numbers are lexemes and every filling of its
holes by arbitrary byte strings, the rendered body parses to exactly the filled template. No
value can close its string, add a member, or change the document's shape. -/
theorem parse_render (σ : Nat → Bytes) (t : TVal) (ht : t.NumsOk) :
    parse (render σ t.skel) = some (t.fill σ) := by
  rw [← ser_fill]; exact parse_ser _ (fill_numsOk σ t ht)

/-- Two fillings that render to the same body agree on the document they make. -/
theorem render_determines_fill (σ τ : Nat → Bytes) (t : TVal) (ht : t.NumsOk)
    (h : render σ t.skel = render τ t.skel) : t.fill σ = t.fill τ := by
  have h1 := parse_render σ t ht
  rw [h, parse_render τ t ht] at h1
  exact (Option.some.inj h1).symm

mutual
/-- No object of the template has two members with one key: what RFC 8259 leaves to the
implementation. -/
def TVal.KeysDistinct : TVal → Prop
  | .arr xs => xs.KeysDistinct
  | .obj ms => ms.keys.Nodup ∧ ms.KeysDistinct
  | _ => True
def TList.KeysDistinct : TList → Prop
  | .nil => True
  | .cons v rest => v.KeysDistinct ∧ rest.KeysDistinct
def TObj.KeysDistinct : TObj → Prop
  | .nil => True
  | .cons _ v rest => v.KeysDistinct ∧ rest.KeysDistinct
def TObj.keys : TObj → List Bytes
  | .nil => []
  | .cons k _ rest => k :: rest.keys
end

mutual
/-- Executable RFC 8259 number check on template values, lists, and objects. -/
def checkTValNumsOk : TVal → Bool
  | .num l => numLexOk l
  | .arr xs => checkTListNumsOk xs
  | .obj ms => checkTObjNumsOk ms
  | _ => true
def checkTListNumsOk : TList → Bool
  | .nil => true
  | .cons v rest => checkTValNumsOk v && checkTListNumsOk rest
def checkTObjNumsOk : TObj → Bool
  | .nil => true
  | .cons _ v rest => checkTValNumsOk v && checkTObjNumsOk rest
end

mutual
theorem checkTValNumsOk_ok : ∀ (t : TVal), checkTValNumsOk t = true → t.NumsOk
  | .null, _ => trivial
  | .bool _, _ => trivial
  | .num _, h => h
  | .str _, _ => trivial
  | .arr xs, h => checkTListNumsOk_ok xs h
  | .obj ms, h => checkTObjNumsOk_ok ms h
theorem checkTListNumsOk_ok : ∀ (xs : TList), checkTListNumsOk xs = true → xs.NumsOk
  | .nil, _ => trivial
  | .cons v rest, h => by
    simp only [checkTListNumsOk, Bool.and_eq_true] at h
    exact ⟨checkTValNumsOk_ok v h.1, checkTListNumsOk_ok rest h.2⟩
theorem checkTObjNumsOk_ok : ∀ (ms : TObj), checkTObjNumsOk ms = true → ms.NumsOk
  | .nil, _ => trivial
  | .cons _ v rest, h => by
    simp only [checkTObjNumsOk, Bool.and_eq_true] at h
    exact ⟨checkTValNumsOk_ok v h.1, checkTObjNumsOk_ok rest h.2⟩
end

theorem sz_le_serMembers_of_check (ms : JObj) (h : checkJObjNumsOk ms = true) :
    ms.sz ≤ 2 * (serMembers ms).length :=
  sz_le_serMembers ms (checkJObjNumsOk_ok ms h)

theorem parse_render_of_check (σ : Nat → Bytes) (t : TVal) (ht : checkTValNumsOk t = true) :
    parse (render σ t.skel) = some (t.fill σ) :=
  parse_render σ t (checkTValNumsOk_ok t ht)

theorem fillL_numsOk_of_check (σ : Nat → Bytes) (xs : TList) (h : checkTListNumsOk xs = true) :
    (xs.fill σ).NumsOk :=
  fillL_numsOk σ xs (checkTListNumsOk_ok xs h)

theorem fillO_numsOk_of_check (σ : Nat → Bytes) (ms : TObj) (h : checkTObjNumsOk ms = true) :
    (ms.fill σ).NumsOk :=
  fillO_numsOk σ ms (checkTObjNumsOk_ok ms h)

mutual
/-- Executable distinct-key check on template values, lists, and objects. -/
def checkTValKeysDistinct : TVal → Bool
  | .arr xs => checkTListKeysDistinct xs
  | .obj ms => decide ms.keys.Nodup && checkTObjKeysDistinct ms
  | _ => true
def checkTListKeysDistinct : TList → Bool
  | .nil => true
  | .cons v rest => checkTValKeysDistinct v && checkTListKeysDistinct rest
def checkTObjKeysDistinct : TObj → Bool
  | .nil => true
  | .cons _ v rest => checkTValKeysDistinct v && checkTObjKeysDistinct rest
end

mutual
theorem checkTValKeysDistinct_ok : ∀ (t : TVal), checkTValKeysDistinct t = true → t.KeysDistinct
  | .null, _ => trivial
  | .bool _, _ => trivial
  | .num _, _ => trivial
  | .str _, _ => trivial
  | .arr xs, h => checkTListKeysDistinct_ok xs h
  | .obj ms, h => by
    simp only [checkTValKeysDistinct, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, checkTObjKeysDistinct_ok ms h.2⟩
theorem checkTListKeysDistinct_ok : ∀ (xs : TList), checkTListKeysDistinct xs = true → xs.KeysDistinct
  | .nil, _ => trivial
  | .cons v rest, h => by
    simp only [checkTListKeysDistinct, Bool.and_eq_true] at h
    exact ⟨checkTValKeysDistinct_ok v h.1, checkTListKeysDistinct_ok rest h.2⟩
theorem checkTObjKeysDistinct_ok : ∀ (ms : TObj), checkTObjKeysDistinct ms = true → ms.KeysDistinct
  | .nil, _ => trivial
  | .cons _ v rest, h => by
    simp only [checkTObjKeysDistinct, Bool.and_eq_true] at h
    exact ⟨checkTValKeysDistinct_ok v h.1, checkTObjKeysDistinct_ok rest h.2⟩
end

end PanZk.WitnessedCall
