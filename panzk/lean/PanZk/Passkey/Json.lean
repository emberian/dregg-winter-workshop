/-! # JSON texts (RFC 8259), as the WebAuthn relation reads them

`parse` is a recursive-descent reading of the RFC 8259 grammar over bytes. It is the
specification side of the clientDataJSON parser: the relation of `PanZk.Passkey.Relation` is
stated with it, and the automaton the prover runs is proved against it.

* A JSON text is UTF-8 (RFC 8259 §8.1). Raw bytes inside a string are decoded by RFC 3629 §4
  (no overlong forms, no surrogates, nothing above `U+10FFFF`); everything outside a string is
  ASCII by the grammar.
* A string value is its sequence of UTF-16 code units, which is what an ECMAScript
  `JSON.parse` produces: a raw scalar above `U+FFFF` becomes a surrogate pair, an escape
  `\uXXXX` is the one unit `XXXX` (paired or not).
* A number keeps its text: the relation never reads a number's value.
* An object keeps every member in order, duplicates included. What a duplicate means differs
  between parsers (first wins, last wins, error), so the relation asks for the members it reads
  to occur exactly once, which every one of those readings agrees on.

`fuel` bounds the nesting depth and the length of a string; `parse` gives the input length plus
one, which is enough (every level and every string step consumes a byte). -/

namespace PanZk.Passkey.Json

set_option autoImplicit false

inductive Value where
  | null
  | bool (b : Bool)
  | num (text : List UInt8)
  | str (units : List Nat)
  | arr (xs : List Value)
  | obj (ms : List (List Nat × Value))
  deriving Repr, Inhabited

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def isWs (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

def skipWs : List UInt8 → List UInt8
  | [] => []
  | b :: r => if isWs b then skipWs r else b :: r

def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- `UTF8-tail = %x80-BF`. -/
def isTail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- One UTF-8 encoded scalar value (RFC 3629 §4, `UTF8-char`): the scalar and the rest. -/
def utf8Char : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b0 :: r =>
    let c0 := b0.toNat
    if b0 < 0x80 then some (c0, r)
    else
      -- the number of tail bytes, the range of the first tail byte, and the lead's payload bits
      let lead : Option (Nat × UInt8 × UInt8 × Nat) :=
        if 0xC2 ≤ b0 && b0 ≤ 0xDF then some (1, 0x80, 0xBF, c0 - 0xC0)
        else if b0 == 0xE0 then some (2, 0xA0, 0xBF, 0)
        else if (0xE1 ≤ b0 && b0 ≤ 0xEC) || b0 == 0xEE || b0 == 0xEF then some (2, 0x80, 0xBF, c0 - 0xE0)
        else if b0 == 0xED then some (2, 0x80, 0x9F, 0xD)
        else if b0 == 0xF0 then some (3, 0x90, 0xBF, 0)
        else if 0xF1 ≤ b0 && b0 ≤ 0xF3 then some (3, 0x80, 0xBF, c0 - 0xF0)
        else if b0 == 0xF4 then some (3, 0x80, 0x8F, 4)
        else none
      match lead, r with
      | some (1, lo, hi, v), b1 :: r =>
        if lo ≤ b1 && b1 ≤ hi then some (v * 64 + (b1.toNat - 0x80), r) else none
      | some (2, lo, hi, v), b1 :: b2 :: r =>
        if lo ≤ b1 && b1 ≤ hi && isTail b2 then
          some ((v * 64 + (b1.toNat - 0x80)) * 64 + (b2.toNat - 0x80), r)
        else none
      | some (3, lo, hi, v), b1 :: b2 :: b3 :: r =>
        if lo ≤ b1 && b1 ≤ hi && isTail b2 && isTail b3 then
          some (((v * 64 + (b1.toNat - 0x80)) * 64 + (b2.toNat - 0x80)) * 64 + (b3.toNat - 0x80), r)
        else none
      | _, _ => none

/-- The UTF-16 code units of a scalar value. -/
def utf16 (c : Nat) : List Nat :=
  if c < 0x10000 then [c]
  else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- The unit of a one-character escape `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`. -/
def shortEscape (b : UInt8) : Option Nat :=
  if b == 0x22 then some 0x22 else if b == 0x5C then some 0x5C else if b == 0x2F then some 0x2F
  else if b == 0x62 then some 0x08 else if b == 0x66 then some 0x0C else if b == 0x6E then some 0x0A
  else if b == 0x72 then some 0x0D else if b == 0x74 then some 0x09 else none

/-- The characters of a string after its opening quote, up to and including the closing one:
the units and the rest. Unescaped characters are `%x20-21 / %x23-5B / %x5D-10FFFF`. -/
def strBody : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, b :: r =>
    if b == 0x22 then some ([], r)
    else if b == 0x5C then
      match r with
      | [] => none
      | e :: r' =>
        match shortEscape e with
        | some u => (strBody f r').map fun (us, r'') => (u :: us, r'')
        | none =>
          if e == 0x75 then
            match r' with
            | h0 :: h1 :: h2 :: h3 :: r'' =>
              match hexVal h0, hexVal h1, hexVal h2, hexVal h3 with
              | some a, some b, some c, some d =>
                (strBody f r'').map fun (us, r3) => ((((a * 16 + b) * 16 + c) * 16 + d) :: us, r3)
              | _, _, _, _ => none
            | _ => none
          else none
    else if b < 0x20 then none
    else
      match utf8Char (b :: r) with
      | none => none
      | some (c, r') => (strBody f r').map fun (us, r'') => (utf16 c ++ us, r'')

/-- `*DIGIT`: the digits and the rest. -/
def digits : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: r => if isDigit b then let (d, r') := digits r; (b :: d, r') else ([], b :: r)

/-- `number = [ minus ] int [ frac ] [ exp ]`: its text and the rest. -/
def number (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let (sign, r0) := match bs with
    | 0x2D :: r => ([(0x2D : UInt8)], r)
    | _ => ([], bs)
  let intPart : Option (List UInt8 × List UInt8) := match r0 with
    | 0x30 :: r => some ([0x30], r)
    | b :: r => if 0x31 ≤ b && b ≤ 0x39 then let (d, r') := digits r; some (b :: d, r') else none
    | [] => none
  match intPart with
  | none => none
  | some (ip, r1) =>
    let frac : Option (List UInt8 × List UInt8) := match r1 with
      | 0x2E :: r => match digits r with
        | ([], _) => none
        | (d, r') => some (0x2E :: d, r')
      | _ => some ([], r1)
    match frac with
    | none => none
    | some (fp, r2) =>
      let expo : Option (List UInt8 × List UInt8) := match r2 with
        | e :: r =>
          if e == 0x65 || e == 0x45 then
            let (sg, r') := match r with
              | 0x2B :: r'' => ([(0x2B : UInt8)], r'')
              | 0x2D :: r'' => ([(0x2D : UInt8)], r'')
              | _ => ([], r)
            match digits r' with
            | ([], _) => none
            | (d, r'') => some (e :: sg ++ d, r'')
          else some ([], r2)
        | [] => some ([], [])
      expo.map fun (ep, r3) => (sign ++ ip ++ fp ++ ep, r3)

mutual
/-- A value with no leading whitespace: the value and the rest. -/
def value : Nat → List UInt8 → Option (Value × List UInt8)
  | 0, _ => none
  | f + 1, bs =>
    match bs with
    | 0x7B :: r =>
      match skipWs r with
      | 0x7D :: r' => some (.obj [], r')
      | r' => (members f r').map fun (ms, r'') => (.obj ms, r'')
    | 0x5B :: r =>
      match skipWs r with
      | 0x5D :: r' => some (.arr [], r')
      | r' => (elements f r').map fun (xs, r'') => (.arr xs, r'')
    | 0x22 :: r => (strBody (f + 1) r).map fun (us, r') => (.str us, r')
    | 0x74 :: 0x72 :: 0x75 :: 0x65 :: r => some (.bool true, r)
    | 0x66 :: 0x61 :: 0x6C :: 0x73 :: 0x65 :: r => some (.bool false, r)
    | 0x6E :: 0x75 :: 0x6C :: 0x6C :: r => some (.null, r)
    | _ => (number bs).map fun (t, r) => (.num t, r)

/-- `member *( value-separator member ) end-object`, at the first member's key. -/
def members : Nat → List UInt8 → Option (List (List Nat × Value) × List UInt8)
  | 0, _ => none
  | f + 1, 0x22 :: r =>
    match strBody (f + 1) r with
    | none => none
    | some (k, r1) =>
      match skipWs r1 with
      | 0x3A :: r2 =>
        match value f (skipWs r2) with
        | none => none
        | some (v, r3) =>
          match skipWs r3 with
          | 0x2C :: r4 => (members f (skipWs r4)).map fun (ms, r5) => ((k, v) :: ms, r5)
          | 0x7D :: r4 => some ([(k, v)], r4)
          | _ => none
      | _ => none
  | _ + 1, _ => none

/-- `value *( value-separator value ) end-array`, at the first value. -/
def elements : Nat → List UInt8 → Option (List Value × List UInt8)
  | 0, _ => none
  | f + 1, bs =>
    match value f bs with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | 0x2C :: r' => (elements f (skipWs r')).map fun (xs, r'') => (v :: xs, r'')
      | 0x5D :: r' => some ([v], r')
      | _ => none
end

/-- `JSON-text = ws value ws`. -/
def parse (bs : List UInt8) : Option Value :=
  match value (bs.length + 1) (skipWs bs) with
  | some (v, r) => if skipWs r = [] then some v else none
  | none => none

/-- The UTF-16 units of an ASCII string literal, for naming keys. -/
def key (s : String) : List Nat := s.toList.map Char.toNat

/-- The members of `ms` named `k`. -/
def named (ms : List (List Nat × Value)) (k : List Nat) : List Value :=
  (ms.filter fun m => m.1 == k).map Prod.snd

/-- `ms` has exactly one member named `k`, and it is the string `u`. -/
def uniqueStr (ms : List (List Nat × Value)) (k u : List Nat) : Bool :=
  match named ms k with
  | [.str u'] => u' == u
  | _ => false

/-- `ms` has exactly one member named `k`, and it is the boolean `b`. -/
def uniqueBool (ms : List (List Nat × Value)) (k : List Nat) (b : Bool) : Bool :=
  match named ms k with
  | [.bool b'] => b' == b
  | _ => false

/-- `ms` has no member named `k`. -/
def absent (ms : List (List Nat × Value)) (k : List Nat) : Bool := (named ms k).isEmpty

/-! ## Known answers -/

private def accepts (s : String) : Bool := (parse s.toUTF8.toList).isSome

#guard accepts "{\"a\":1}"
#guard accepts " { \"a\" : [1, 2.5e-3, true, null, {\"b\":\"x\\u00e9\"}] } "
#guard accepts "-0.0E+1"
#guard !accepts "{\"a\":}"
#guard !accepts "{\"a\":1,}"
#guard !accepts "{\"a\":01}"
#guard !accepts "[1 2]"
#guard !accepts "{\"a\":\"\\q\"}"
-- a raw scalar above `U+FFFF` and its escaped surrogate pair are the same units
#guard (match parse "\"😀\"".toUTF8.toList with | some (.str u) => u | _ => []) == [0xD83D, 0xDE00]
#guard (match parse "\"\\ud83d\\ude00\"".toUTF8.toList with | some (.str u) => u | _ => []) == [0xD83D, 0xDE00]
-- RFC 3629: an encoded surrogate and an overlong `/` are not UTF-8
#guard (parse [0x22, 0xED, 0xA0, 0x80, 0x22]).isNone
#guard (parse [0x22, 0xC0, 0xAF, 0x22]).isNone
-- a raw control character inside a string
#guard (parse [0x22, 0x0A, 0x22]).isNone

end PanZk.Passkey.Json
